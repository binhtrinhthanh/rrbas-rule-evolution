"""Closed Event-B finite certificates decomposed by exact frame partitions."""
from generate_and_check import ROOT,R,G,T,E,safe,D,settled,states,frames,C0,R0,rank0,initial,select,safe_rules
import json,xml.etree.ElementTree as ET
P='org.eventb.core.'
project=ROOT/'GPCA-PartitionedCertificates';project.mkdir(exist_ok=True)
ctx=ET.Element(P+'contextFile',{P+'configuration':P+'fwd','version':'3'})
def st(x):return '{'+','.join(map(str,sorted(x)))+'}' if x else '∅'
def partition(xs):
    return {f:{s for s in xs if states[s][0]==f} for f in frames}
evidence=[]
def thm(label,pred):
    ET.SubElement(ctx,P+'axiom',{'name':'n'+str(len(ctx)),P+'label':label,P+'predicate':pred,P+'theorem':'true'})
def incl(label,a,b):
    pa,pb=partition(a),partition(b)
    assert set().union(*pa.values())==a
    assert set().union(*pb.values())==b
    # Both partitions are exact slices by the same frame. For each nonempty
    # source cell, prove the complete cell is included in the independently
    # specified target cell. This is logically equivalent to a ⊆ b.
    chunks=[]
    for f in frames:
        if not pa[f]:continue
        chunks.append((f,sorted(pa[f]),sorted(pb[f])))
        thm(f'{label}_frame_{f}',f'{st(pa[f])} ⊆ {st(pb[f])}')
    evidence.append(dict(name=label,source_count=len(a),target_count=len(b),partitions=chunks))
for r in sorted(R):
    image={T[r,s] for rr,s in G if rr==r and s in safe}
    if r in safe_rules:
        incl(f'cert_rule_{r}',image,safe)
    else:
        source=next(s for rr,s in sorted(G) if rr==r and s in safe and T[r,s] not in safe)
        target=T[r,source];target_slice=partition(safe)[states[target][0]]
        thm(f'unsafe_rule_{r}_witness',f'{target} ∉ {st(target_slice)}')
        evidence.append(dict(name=f'unsafe_rule_{r}_witness',source=source,target=target,safe_target_slice=sorted(target_slice)))
incl('environment_closure',{t for s,t in E if s in safe},safe)
incl('initial_state_safety',initial,safe)
incl('initial_coverage',D,{s for r,s in G if r in R0})
incl('initial_response',{T[select(R0,rank0,s),s] for s in D},settled)
ET.indent(ctx);ET.ElementTree(ctx).write(project/'PartitionedCertificates.buc',xml_declaration=True,encoding='UTF-8')
(project/'.project').write_text('''<?xml version="1.0" encoding="UTF-8"?>
<projectDescription><name>GPCA-PartitionedCertificates</name><comment></comment><projects></projects><buildSpec><buildCommand><name>org.rodinp.core.rodinbuilder</name><arguments></arguments></buildCommand></buildSpec><natures><nature>org.rodinp.core.rodinnature</nature></natures></projectDescription>''')
(ROOT/'partition-evidence.json').write_text(json.dumps(evidence,indent=2)+'\n')
print('Closed partition obligations:',len(ctx))
