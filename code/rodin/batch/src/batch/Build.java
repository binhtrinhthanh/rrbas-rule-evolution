package batch;

import java.nio.file.Path;
import java.util.Arrays;
import org.eclipse.core.resources.*;
import org.eclipse.core.runtime.*;
import org.eclipse.core.runtime.jobs.Job;
import org.eclipse.equinox.app.IApplication;
import org.eventb.core.*;
import org.eventb.core.seqprover.IConfidence;
import org.rodinp.core.RodinCore;
import java.util.LinkedHashSet;
import java.util.Set;
import java.util.ArrayList;
import java.util.List;
import org.eclipse.equinox.app.IApplicationContext;

public final class Build implements IApplication {
    @Override public Object start(IApplicationContext context) throws Exception {
        String[] arguments = (String[]) context.getArguments().get(IApplicationContext.APPLICATION_ARGS);
        IWorkspace workspace = ResourcesPlugin.getWorkspace();
        boolean auto = !Boolean.getBoolean("rrb.noAuto");
        Object pref = EventBPlugin.getAutoPostTacticManager().getAutoTacticPreference();
        if (System.getProperty("rrb.inspect") != null) {
            System.out.println("PREF " + pref.getClass());
            for (var m: pref.getClass().getMethods()) System.out.println("PREFMETHOD "+m);
            for (var m: org.eventb.core.seqprover.SequentProver.class.getMethods()) System.out.println("SEQ "+m);
            for (var m: org.eventb.core.seqprover.IAutoTacticRegistry.class.getMethods()) System.out.println("REG "+m);
            for (var m: EventBPlugin.getAutoPostTacticManager().getClass().getMethods()) System.out.println("MANAGERMETHOD "+m);
        }
        if (System.getProperty("rrb.autoTactic") != null) {
            var registry = org.eventb.core.seqprover.SequentProver.getAutoTacticRegistry();
            var desc = registry.getTacticDescriptor(System.getProperty("rrb.autoTactic"));
            EventBPlugin.getAutoPostTacticManager().getAutoTacticPreference().setSelectedDescriptor(desc);
            System.out.println("AUTO PROFILE: "+System.getProperty("rrb.autoTactic"));
        }
        EventBPlugin.getAutoPostTacticManager().getAutoTacticPreference().setEnabled(auto);
        EventBPlugin.getAutoPostTacticManager().getPostTacticPreference().setEnabled(auto);
        IWorkspaceDescription settings = workspace.getDescription();
        settings.setAutoBuilding(false);
        workspace.setDescription(settings);
        for (int i = 0; i < arguments.length; i += 2) {
            Path source = Path.of(arguments[i]).toAbsolutePath();
            IProject project = workspace.getRoot().getProject(arguments[i + 1]);
            if (!project.exists()) {
                IProjectDescription description = java.nio.file.Files.exists(source.resolve(".project"))
                    ? workspace.loadProjectDescription(new org.eclipse.core.runtime.Path(source.resolve(".project").toString()))
                    : workspace.newProjectDescription(project.getName());
                description.setName(project.getName());
                description.setLocationURI(source.toUri());
                description.setNatureIds(new String[]{"org.rodinp.core.rodinnature"});
                ICommand builder = description.newCommand();
                builder.setBuilderName("org.rodinp.core.rodinbuilder");
                description.setBuildSpec(new ICommand[]{builder});
                project.create(description, null);
            }
            if (!project.isOpen()) project.open(null);
            project.refreshLocal(IResource.DEPTH_INFINITE, null);
            System.out.println("BUILD " + project.getName() + " " + Arrays.toString(project.getDescription().getBuildSpec()));
            project.build(IncrementalProjectBuilder.FULL_BUILD, null);
            Job.getJobManager().join(ResourcesPlugin.FAMILY_MANUAL_BUILD, null);
            if (auto) provePending(project);
            if(Boolean.getBoolean("rrb.scriptMax")) scriptMax(project);
            if(Boolean.getBoolean("rrb.scriptMachine")) scriptMachine(project);
            for (IMarker marker : project.findMarkers(null, true, IResource.DEPTH_INFINITE)) {
                Object message = marker.getAttribute(IMarker.MESSAGE);
                if (message != null)
                    System.out.println("MARKER " + marker.getResource().getName() + " " +
                        marker.getAttribute(IMarker.SEVERITY) + " " + message);
            }
        }
        workspace.save(false, null);
        return IApplication.EXIT_OK;
    }
    private static org.eventb.core.seqprover.IProofMonitor proofMonitor(){
        return (org.eventb.core.seqprover.IProofMonitor)java.lang.reflect.Proxy.newProxyInstance(org.eventb.core.seqprover.IProofMonitor.class.getClassLoader(),new Class<?>[]{org.eventb.core.seqprover.IProofMonitor.class},(o,m,a)->{
            if(m.getReturnType()==boolean.class)return false;
            if(m.getReturnType()==int.class)return 0;
            if(m.getReturnType()==long.class)return 0L;
            return null;
        });
    }
    static final String E="(rules ∩ guard∼[{s}])";
    private static org.eventb.core.seqprover.IProofTreeNode cut(org.eventb.core.seqprover.IProofTreeNode n,String expr,org.eventb.core.seqprover.IProofMonitor mon,org.eventb.core.seqprover.ITactic auto){
        System.out.println("CUT "+expr+" : "+org.eventb.core.seqprover.eventbExtensions.Tactics.lemma(expr).apply(n,mon));
        var leaves=n.getOpenDescendants();
        if(leaves.length<2) return n;
        for(int i=0;i<leaves.length-1;i++) {
            System.out.println("CUT GOAL "+leaves[i].getSequent().goal());
            auto.apply(leaves[i],mon);
            for(var rem:leaves[i].getOpenDescendants())System.out.println("CUT RESIDUAL "+rem.getSequent().goal());
        }
        return leaves[leaves.length-1];
    }
    private static void instantiate(org.eventb.core.seqprover.IProofTreeNode n,String fragment,String[] terms,org.eventb.core.seqprover.IProofMonitor mon){
        for(var hyp:n.getSequent().hypIterable()) if(hyp.toString().contains(fragment)){
            System.out.println("INST "+hyp+" USING "+java.util.Arrays.toString(terms));
            System.out.println("RESULT "+org.eventb.core.seqprover.eventbExtensions.Tactics.allD(hyp,terms).apply(n,mon));
            return;
        }
        System.out.println("NO MATCH "+fragment);
    }
    private static void scriptMachine(IProject project) throws Exception {
        var rodin=RodinCore.valueOf(project);
        var root=java.util.Arrays.stream(rodin.getRootElementsOfType(IMachineRoot.ELEMENT_TYPE)).filter(r->r.getComponentName().equals("ResponsePreservingController")).findFirst().orElseThrow();
        var comp=EventBPlugin.getProofManager().getProofComponent(root);
        var attempt=comp.createProofAttempt("availability/THM","rrbas-script",new NullProgressMonitor());
        var tree=attempt.getProofTree();var node=tree.getRoot();
        if(node.hasChildren())node.pruneChildren();
        var mon=proofMonitor();
        var auto=EventBPlugin.getAutoPostTacticManager().getAutoTacticPreference().getSelectedComposedTactic();
        org.eventb.core.seqprover.eventbExtensions.Tactics.allI().apply(node,mon);
        node=tree.getRoot().getFirstOpenDescendant();
        org.eventb.core.seqprover.eventbExtensions.Tactics.impI().apply(node,mon);
        node=tree.getRoot().getFirstOpenDescendant();
        System.out.println("CASE "+org.eventb.core.seqprover.eventbExtensions.Tactics.doCase("s∈D").apply(node,mon));
        var cases=node.getOpenDescendants();
        for(int i=0;i<cases.length;i++) System.out.println("BRANCH "+i+" "+cases[i].getSequent());
        // The first case proof is developed with explicit maximum lemma instantiation.
        var n=cases[cases.length-2];
        auto.apply(cases[0],mon);
        instantiate(n,"∀s·s∈D⇒(∃r·r∈rules",new String[]{"s"},mon);
        var inst=n.getOpenDescendants();
        for(int j=0;j<inst.length-1;j++) auto.apply(inst[j],mon);
        n=inst[inst.length-1];
        n=cut(n,E+" ≠ ∅",mon,auto);
        n=cut(n,E+" ⊆ RULE",mon,auto);
        n=cut(n,"finite("+E+")",mon,auto);
        n=cut(n,"("+E+" ◁ priority) ∈ "+E+" ↣ ℕ",mon,auto);
        instantiate(n,"∀f,t·t⊆RULE∧f∈t ↣ ℕ∧finite(t)∧t≠∅⇒(∃r",new String[]{E+" ◁ priority",E},mon);
        for (var z:n.getOpenDescendants()) auto.apply(z,mon);
        System.out.println("AFTER COVERAGE BRANCH");
        var resp=cases[cases.length-1];
        resp=cut(resp,"s ∈ union(Pre[requirements]) ∩ SafeStates",mon,auto);
        resp=cut(resp,"∃d · d ∈ requirements ∧ s ∈ Pre(d)",mon,auto);
        for(var h:resp.getSequent().hypIterable()){
            if(h.toString().equals("∃d·d∈requirements∧s∈Pre(d)")){
                System.out.println("EXF RESPONSE "+org.eventb.core.seqprover.eventbExtensions.Tactics.exF(h).apply(resp,mon));break;
            }
        }
        var ro=resp.getOpenDescendants();
        for(int j=0;j<ro.length-1;j++)auto.apply(ro[j],mon);
        resp=ro[ro.length-1];
        instantiate(resp,"∀d,s·d∈requirements∧s∈Pre(d)∩SafeStates⇒(∃r·r∈rules",new String[]{"d","s"},mon);
        for(var z:resp.getOpenDescendants())auto.apply(z,mon);
        if(!tree.isClosed()){
            for(var z:tree.getRoot().getOpenDescendants()){
                if(z.getSequent().goal().toString().equals("finite(rules∩guard∼[{s}])")){
                    System.out.println("FINITE INTER "+org.eventb.core.seqprover.eventbExtensions.Tactics.finiteInter().apply(z,mon));
                    for(var y:z.getOpenDescendants())auto.apply(y,mon);
                }
            }
        }
        if(!tree.isClosed()){
            var registry=org.eventb.core.seqprover.SequentProver.getAutoTacticRegistry();
            var pref=EventBPlugin.getAutoPostTacticManager().getAutoTacticPreference();
            for(String id:new String[]{"com.clearsy.atelierb.provers.core.pp","com.clearsy.atelierb.provers.core.p0","com.clearsy.atelierb.provers.core.p1","com.clearsy.atelierb.provers.core.ml","org.eventb.smt.core.autoTactic"}){
                pref.setSelectedDescriptor(registry.getTacticDescriptor(id));
                for(var y:tree.getRoot().getOpenDescendants())pref.getSelectedComposedTactic().apply(y,mon);
                if(tree.isClosed())break;
            }
            pref.setSelectedDescriptor(registry.getTacticDescriptor("com.clearsy.atelierb.provers.core.pp"));
        }
        System.out.println("CLOSED "+tree.isClosed());
        if(tree.isClosed()){attempt.commit(true,new NullProgressMonitor());comp.save(new NullProgressMonitor(),true);System.out.println("COMMITTED");}
        for(var z:tree.getRoot().getOpenDescendants())System.out.println("OPEN "+z.getSequent());
        attempt.dispose();
    }

    private static void scriptMax(IProject project) throws Exception {
        var rodin=RodinCore.valueOf(project);
        var root=java.util.Arrays.stream(rodin.getRootElementsOfType(IContextRoot.ELEMENT_TYPE)).filter(r->r.getComponentName().equals("DynamicRuleDomain")).findFirst().orElseThrow();
        var comp=EventBPlugin.getProofManager().getProofComponent(root);
        var attempt=comp.createProofAttempt("max_rule/THM","rrbas-script",new NullProgressMonitor());
        var tree=attempt.getProofTree();var n=tree.getRoot();
        if(n.hasChildren())n.pruneChildren();
        var mon=proofMonitor();
        var pref=EventBPlugin.getAutoPostTacticManager().getAutoTacticPreference();
        var registry=org.eventb.core.seqprover.SequentProver.getAutoTacticRegistry();
        var auto=pref.getSelectedComposedTactic();
        org.eventb.core.seqprover.eventbExtensions.Tactics.allI().apply(n,mon);n=tree.getRoot().getFirstOpenDescendant();
        org.eventb.core.seqprover.eventbExtensions.Tactics.impI().apply(n,mon);n=tree.getRoot().getFirstOpenDescendant();
        for(String expr:new String[]{"finite(ran(f))","ran(f) ≠ ∅","max(ran(f)) ∈ ran(f)","∀k · k ∈ ran(f) ⇒ k ≤ max(ran(f))","∃r · r∈t ∧ r ↦ max(ran(f)) ∈ f"})n=cut(n,expr,mon,auto);
        for(var h:n.getSequent().hypIterable())if(h.toString().equals("∃r·r∈t∧r ↦ max(ran(f))∈f")){
            org.eventb.core.seqprover.eventbExtensions.Tactics.exF(h).apply(n,mon);break;
        }
        n=tree.getRoot().getFirstOpenDescendant();
        org.eventb.core.seqprover.eventbExtensions.Tactics.exI(new String[]{"r"}).apply(n,mon);
        for(var z:tree.getRoot().getOpenDescendants())auto.apply(z,mon);
        n=tree.getRoot().getFirstOpenDescendant();
        if(n!=null&&!tree.isClosed()) {
            for(String expr:new String[]{"f(r)=max(ran(f))","f(q)∈ran(f)","f(q)≤max(ran(f))","f(r)≠f(q)"})n=cut(n,expr,mon,auto);
            auto.apply(n,mon);
        }
        if(!tree.isClosed()){
            n=tree.getRoot().getFirstOpenDescendant();
            org.eventb.core.seqprover.eventbExtensions.Tactics.lemma("r ↦ f(r) ∈ f").apply(n,mon);
            for(var z:n.getOpenDescendants())auto.apply(z,mon);
        }
        if(!tree.isClosed()){
            for(String id:new String[]{"com.clearsy.atelierb.provers.core.p0","com.clearsy.atelierb.provers.core.p1","com.clearsy.atelierb.provers.core.ml","org.eventb.smt.core.autoTactic"}){
                pref.setSelectedDescriptor(registry.getTacticDescriptor(id));
                for(var z:tree.getRoot().getOpenDescendants())pref.getSelectedComposedTactic().apply(z,mon);
                if(tree.isClosed())break;
            }
        }
        pref.setSelectedDescriptor(registry.getTacticDescriptor("com.clearsy.atelierb.provers.core.pp"));
        System.out.println("MAX CLOSED "+tree.isClosed());
        for(var z:tree.getRoot().getOpenDescendants())System.out.println("MAX OPEN "+z.getSequent());
        if(tree.isClosed()){attempt.commit(true,new NullProgressMonitor());comp.save(new NullProgressMonitor(),true);System.out.println("MAX COMMITTED");}
        attempt.dispose();
        if(!tree.isClosed())throw new IllegalStateException("max lemma proof failed");
    }

    private static void provePending(IProject project) throws Exception {
        var rodin = RodinCore.valueOf(project);
        List<IEventBRoot> roots = new ArrayList<>();
        roots.addAll(Arrays.asList(rodin.getRootElementsOfType(IMachineRoot.ELEMENT_TYPE)));
        roots.addAll(Arrays.asList(rodin.getRootElementsOfType(IContextRoot.ELEMENT_TYPE)));
        for (IEventBRoot root : roots) {
            IPSRoot statuses = root.getPSRoot();
            if (!statuses.exists()) continue;
            Set<IPSStatus> pending = new LinkedHashSet<>();
            Set<IPSStatus> broken = new LinkedHashSet<>();
            for (IPSStatus status : statuses.getStatuses()) {
                if (status.isBroken()) broken.add(status);
                else if (status.getConfidence() <= IConfidence.PENDING) pending.add(status);
            }
            System.out.println("PROVER " + root.getComponentName() + " pending=" + pending.size() + " broken=" + broken.size());
            if (!broken.isEmpty()) EventBPlugin.recalculateAutoStatus(broken, new NullProgressMonitor());
            if (!pending.isEmpty()) EventBPlugin.runAutoProver(pending, new NullProgressMonitor());
        }
    }

    @Override public void stop() {}
}
