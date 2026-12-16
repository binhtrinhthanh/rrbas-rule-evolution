from dataclasses import dataclass, replace
from itertools import product, combinations
from functools import cache
import json

# Flow is normalized: 0 = zero, 1 = positive KVO, 2 = other positive.
@dataclass(frozen=True)
class Input:
    on: bool
    configured: bool
    alarm: int
    alternate: bool

@dataclass(frozen=True)
class Output:
    mode: int
    flow: int

@dataclass(frozen=True)
class Rule:
    name: str
    priority: int
    rows: tuple

INPUTS = tuple(Input(*x) for x in product((False, True), (False, True), (0, 3, 4), (False, True)))
OUTPUTS = tuple(Output(*x) for x in product((0, 1, 2), (0, 1, 2)))

def violations(i, o):
    requirements = {
        'G1_2': o.mode != 0 or o.flow == 0,
        'G1_3': o.mode != 1 or o.flow == 0,
        'G4': i.on or o.mode == 0,
        'G6': not i.on or i.alarm != 4 or o.flow == 0,
        'G7': not i.on or i.alarm != 3 or o.flow == 1,
        'G11': not i.on or i.configured or o.mode == 1,
    }
    return tuple(k for k, v in requirements.items() if not v)

def rule(name, priority, guard, output):
    return Rule(name, priority, tuple((i, output) for i in INPUTS if guard(i)))

def local(r):
    return [(i, o, violations(i, o)) for i, o in r.rows if violations(i, o)]

def pair(a, b):
    if a.priority == b.priority:
        return 'priority'
    other = dict(b.rows)
    overlap = [(o, other[i]) for i, o in a.rows if i in other]
    if any(x != y for x, y in overlap):
        return 'conflict'
    if a.rows and b.rows and len(overlap) in (len(a.rows), len(b.rows)):
        return 'redundancy'
    return None

def jobs(rules):
    for r in rules:
        yield (local, (r,))
    for a, b in combinations(sorted(rules, key=lambda r: r.name), 2):
        yield (pair, (a, b))

def checked(func, args):
    return func(*args)

reuse = cache(checked)

def validate(rules, checker):
    failures = []
    for func, args in jobs(rules):
        result = checker(func, args)
        if result:
            failures.append((func.__name__, [r.name for r in args], result))
    return failures

def select(rules, frame):
    matches = [(r, dict(r.rows)[frame]) for r in rules if frame in dict(r.rows)]
    return max(matches, key=lambda pair: pair[0].priority, default=None)

off = rule('off', 10, lambda i: not i.on, Output(0, 0))
idle = rule('idle', 20, lambda i: i.on and not i.configured and i.alarm != 3, Output(1, 0))
stop = rule('stop', 30, lambda i: i.on and i.configured and i.alarm == 4, Output(2, 0))
kvo = rule('kvo', 40, lambda i: i.on and i.configured and i.alarm == 3, Output(2, 1))
normal = rule('normal', 50, lambda i: i.on and i.configured and i.alarm == 0 and not i.alternate, Output(2, 2))
baseline = (off, idle, stop, kvo, normal)

# Static test expectations were assigned from the source predicates and guards.
add = rule('optional', 60, lambda i: i.on and i.configured and i.alarm == 0 and i.alternate, Output(2, 2))
normal_low = rule('normal-low', 50, lambda i: i.on and i.configured and i.alarm == 0 and not i.alternate, Output(2, 1))
idle_unsafe = rule('idle-with-flow', 20, lambda i: i.on and not i.configured and i.alarm != 3, Output(1, 1))
idle_broad = rule('idle-broad', 20, lambda i: i.on and not i.configured, Output(1, 0))
conflict = replace(normal_low, name='competing', priority=60)
duplicate = replace(normal, name='duplicate', priority=60)
priority = replace(normal_low, name='priority-tie', priority=10)

def update(rules, remove, add):
    return tuple(r for r in rules if r.name != remove) + ((add,) if add else ())

def replay(label, specifications):
    rules = baseline
    reuse.cache_clear()
    assert not validate(rules, reuse)
    records = []
    for name, removed, added, expected in specifications:
        proposed = update(rules, removed, added)
        start = reuse.cache_info()
        local_result = validate(proposed, reuse)
        end = reuse.cache_info()
        fresh_result = validate(proposed, checked)
        assert local_result == fresh_result
        accepted = not local_result
        assert accepted == expected, (name, local_result)
        before = [r.name for r in rules]
        if accepted:
            rules = proposed
        after = [r.name for r in rules]
        assert accepted or before == after
        choices = [select(rules, frame) for frame in INPUTS]
        assert all(not violations(frame, selected[1]) for frame, selected in zip(INPUTS, choices) if selected)
        records.append(dict(case=name, accepted=accepted, before=before, after=after,
                            reused=end.hits-start.hits, recomputed=end.misses-start.misses,
                            failures=local_result, selected=[choice[0].name if choice else None for choice in choices]))
    return dict(sequence=label, rows=records)

def main():
    scenarios = [
        ('add alternate-branch rule', None, add, True),
        ('modify normal output', 'normal', normal_low, True),
        ('remove alternate-branch rule', 'optional', None, True),
        ('reprioritize alarm stop', 'stop', replace(stop, priority=35), True),
        ('unsafe idle action', 'idle', idle_unsafe, False),
        ('broaden idle guard into G7/G11 conflict', 'idle', idle_broad, False),
        ('overlapping inconsistent action', None, conflict, False),
        ('redundant normal rule', None, duplicate, False),
        ('priority collision', None, priority, False),
    ]
    individual = [replay('independent', [case]) for case in scenarios if case[0] != 'remove alternate-branch rule']
    individual.append(replay('add/remove', [scenarios[0], scenarios[2]]))
    sequences = [
        replay('accepted sequence', [scenarios[x] for x in (0, 1, 2, 3)]),
        replay('rejection between accepted updates', [scenarios[x] for x in (3, 4, 1, 5)]),
    ]
    impossible = [i for i in INPUTS if all(violations(i, o) for o in OUTPUTS)]
    assert impossible == [Input(True, False, 3, False), Input(True, False, 3, True)]
    print(json.dumps(dict(inputs=INPUTS, outputs=OUTPUTS, impossible=impossible, independent=individual,
                          sequences=sequences), default=vars, indent=2))

if __name__ == '__main__':
    main()
