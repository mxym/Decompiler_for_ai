#!/usr/bin/env python3
"""Audit a frozen inventory of independent traversals in the native core.

A unit is a private graph construction, transfer or proof walk with its own
state, predecessors or work list. A query, cache, output adapter, renderer
or data record alone is not a unit. This refines the earlier 52+ estimate.
The inventory is deliberately explicit. It is neither an AST classifier
nor a claim that the entire repository has no other traversals.

For every migration review both sides of the diff, record removal of the
old traversal and the new consumer. A mere rename is a moved anchor, never
a retirement. Count shared machinery separately. Run after staging new
files so git's line counts include them.
"""

import argparse
import collections
import io
import json
from pathlib import Path
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = "8b815252a205b2695cff25fe862ea917fd468f5a"
INVENTORY = """
# Graph construction and dispatch recovery.
graph flow listing-graph Graph(const Code &c,OriginCache &cache)
graph function_transfers dispatch-predecessors struct LocalPredecessors : CallPredecessors {
graph scalar_ssa scalar-graph struct Graph {
graph schedule region-schedule struct Graph {
graph rejoin join-regions class Joins {
graph switch table-selector std::optional<SwitchTable> resolve(
graph switch relative-roots relative_roots(
graph switch adjacent-table adjacent_table(
graph switch_bounds index-bounds struct ExtendedState
graph byte_dispatch byte-dispatch threaded_table(
graph state_dispatch state-dispatch struct Recovery {
graph resume resume-state class ResumeWalk {
graph dispatch_targets indirect-arguments struct FactoryTrace {
graph flow guard-history constrained_history(
graph flow branch-writers struct Visit { unsigned block; ZyanU32 flags; std::uint32_t states; };
graph function cleanup-control struct CleanupWalk {
graph exception action-state struct StateMap {
graph noreturn termination class ClosedJoins {
graph xref_flow address-proofs struct AddressPath {
# Register and value flow. Distinct traversals can live in the same file.
value scalar_ssa register-ssa struct Builder {
value local returns std::optional<NativeAnswer> conditional_returns(
value local call-history CallEffect call_effect(
value constant backwards-constants struct Constants {
value constant predecessor-constants for (auto p=it;need && p!=begin && probes && remaining;)
value leaf scalar-leaf struct State {
value leaf floating-leaf struct FloatState {
value leaf ordered-scalars struct OrderedScalars {
value leaf fixed-read struct FixedStackTrace {
value leaf scalar-slots struct ScalarSlots {
value local stack-joins static std::optional<StackOrigin> stack_walk(
value local stack-path for (const auto pc:path.subspan(parts[count-1].pos+1))
value local stack-history std::array<Write,128> writes;
value local arithmetic-returns std::optional<NativeAnswer> arithmetic_return(
value local vector-origin class XmmTrace
value local callee-writes bool LeafWrites::prove(
value local returned-effects bool preserved_on_returns(
value flow register-joins Definitions reaching_definitions(
value flow register-loops loop_origin(
value flow stack-predecessors std::unordered_map<unsigned,unsigned> compact{{first,0}};
value flow vector-joins struct Work { unsigned block; XmmPart part; };
value use register-liveness dead_in_graph(
value integer_select integer-select void compact_integer_selects(
value stride prefix-graph struct PrefixGraph {
value stride iteration-inputs struct Inputs {
value frame frame-access std::optional<FixedFrame> checked_frame(
value stack_amount.hpp probed-allocation class ProbedAllocation {
value slot_writes.hpp stored-width struct WinSlotWrites {
value choices.hpp integer-choices struct IntegerChoices {
value return exit-values struct ExitValues {
value pointer_returns returned-base struct Path {
# ABI, call and object propagation.
abi sysv sysv-contracts bool solve()
abi sysv sysv-preparation struct Prepared {
abi sysv_variadic.hpp sysv-variadic class VariadicPath {
abi stack_reads input-bank std::vector<BankStep> queue{{out.links,remaining,0,integer}};
abi stack_reads owner-bank std::vector<BankStep> queue{{out.links,out.through,0,integer}};
abi stack_reads forwarded-reads void relay_reads(
abi stack_reads read-paths struct Audit {
abi stack_calls outgoing-stack struct Caller {
abi stack_calls saved-frame-result bool saved_output_only(
abi register_calls register-arguments WinRegisterUse win64_register_use(
abi call_inputs nested-inputs struct Probe {
abi call_inputs constant-paths CallInputs check_constant_paths(
abi callsite definitions class CallDefinitions {
abi callsite object-arguments struct ObjectInputs {
abi call_peers sibling-calls PeerEvidence nearby(
abi callback_writes callback-outputs void walk(const Image &image,FilePointers &slots,
abi receiver_path receiver struct Receiver {
abi layout pointer-joins struct JoinedBases {
abi layout fields class FieldAssignments {
abi layout stack-transfers class WinStackTransfers {
abi layout object-transfers class WinObjectTransfers {
abi layout returned-objects class WinReturnedObjects {
abi layout loop-inputs class LoopInputs {
abi layout stack-inputs bool meet(const Values &other) {
"""

# The original consumer must use the shared implementation and lose
# its private traversal. These are review witnesses, not string scores.
FOLDS = {
    "listing-graph": ("FunctionCFG", "std::make_shared<FunctionCFG>(fn.code,"),
    "scalar-graph": ("FunctionCFG", "const auto &cfg=function_cfg(image,code);"),
    "predecessor-constants": ("FunctionCFG", "const auto parents=cfg.predecessors(block);",
                              "integer_work(function_cfg(image,code),scope)"),
    "sysv-contracts": ("AbiEquation", "solve_abi(*root,work,update)"),
    "input-bank": ("AbiEquation", "solve_abi(root,budget,BankProof::update)"),
    "owner-bank": ("AbiEquation", "unused_bank(image,owner,out,out.through,integer,work,Scope::Site)"),
    "register-joins": ("BraunSSA", "origin_definitions(*g.cfg,g.origin,image,"),
    "vector-joins": ("BraunSSA", "BraunSSA ssa(cfg,entry,before,remaining,image,reg,"),
    "branch-writers": ("BraunSSA", "values.project(states,left,constrain,collect)"),
    "backwards-constants": ("BraunSSA", "return known_register(image,code,ip,reg,scope,remaining);"),
    "saved-frame-result": ("AbiEquation", "proof.returns.result(image,ip,ins,frame_sources,proof.return_work,"),
    "stack-history": ("MemoryTrace", "const auto hit=writes.reaching(pos,{start,bits,epoch});"),
    "stack-joins": ("MemorySSA", "const MemorySSA ssa(projection,remaining,use,"),
    "stack-predecessors": ("MemorySSA", "stack_origin(image,*g.cfg,entry,ip,read,remaining,g.origin)"),
    "loop-inputs": ("FunctionCFG", "graph.first_iteration(*cfg,slots ? &repeats : nullptr)"),
    "stack-path": ("MemoryTrace", "history.writes.cover(last+1,use,consume)"),
    "forwarded-reads": ("AbiEquation", "solve_abi(root,budget,Demand::update)"),
    "dispatch-predecessors": ("FunctionCFG", "CFGCursor cursor(index,ops);"),
    "prefix-graph": ("FunctionCFG", "BraunSSA::Point::Fallthrough"),
    "iteration-inputs": ("BraunSSA", "BraunSSA ssa(cfg,code.ops.begin()->first,before,work,transfer,"),
    "stack-inputs": ("InputSSA", "identities.read({pos,Bank::Stack,rules[pos].load},*this,remaining)"),
    "guard-history": ("KnownFacts", "describe_decision(decision,known_path(image,g.code,cfg,entry,use,left))"),
    "register-loops": ("BraunSSA", "induction_effect(image,*g.cfg,entry,header,reg,budget)"),
    "object-arguments": ("AbiEquation", "return abi_inputs(cfg,0,count,start,budget,transfer);"),
    "scalar-slots": ("MemorySSA", "if (!program.lower(image,code,frame)) return {};"),
    "sysv-preparation": ("AbiEquation", "return abi_blocks<AbiDirection::Backward,Demand>(cfg,unsigned(cfg.blocks.size()),budget.remaining,update);"),
    "register-liveness": ("LiveInput", "return unused_bits(cfg,cfg.index_at(first),UINT64_MAX,steps,graph,transfer);"),
    "termination": ("CFGOrder", "bool covers=normal.prepare(cfg,root,cuts);"),
    "outgoing-stack": ("AbiEquation", "return abi_inputs<State>(cfg,0,unsigned(cfg.blocks.size()),State{},ordinary.remaining,advance,"),
    "register-ssa": ("BraunSSA", "if (!g.graph.schedule(program,g.code.back_edge,!g.types && !g.has_call)) return false;"),
    "cleanup-control": ("CFGProtectedCalls", "if (!pads.seed([&](const CFGExceptionEdges::Edge &edge) {"),
    "fixed-read": ("LiveInput", "const auto pair=incoming_observations("),
    "sysv-variadic": ("FunctionCFG", "if (!cfg.project(entry,remaining,[&](const auto &op) {"),
    "floating-leaf": ("FloatingProjection", "const auto *plan=floating_projection(image,code,entry,result,work);"),
    "ordered-scalars": ("FloatingProjection", "const auto *plan=floating_projection(image,code,start,result,work);"),
    "index-bounds": ("KnownFacts", "auto fact=fixed_width::written_gpr(op,access,read,load,true,true);"),
    "read-paths": ("AbiEquation", "abi_inputs<Entry>(cfg,cfg.block_at(first),unsigned(cfg.blocks.size()),start,credit,"),
    "returns": ("ScalarCoverage", "ReturnProjection returns(function_cfg(image,code),work);"),
    "callee-writes": ("AbiEquation", "if (!abi_inputs(cfg,0,count,initial,work.remaining,run)) {"),
    "returned-effects": ("AbiEquation", "} else if (!abi_inputs(cfg,0,count,Depth{},credit,run)) return {};",
                         "return abi_inputs(cfg,0,count,initial,credit,run) && visited==count;"),
    "adjacent-table": ("FunctionCFG", "const auto live=cfg.reaching(cfg.block_at(uses));"),
    "relative-roots": ("CFGIncoming", "incoming.build(after,stream.code.ops,{},{});"),
    "probed-allocation": ("InputValues", "r={.zero=r.zero,.checked=exact};"),
    "stored-width": ("AbiInputs", "abi_inputs(cfg,0,unsigned(cfg.blocks.size())"),
    "returned-objects": ("PointerEffects", "pointers.project(image,target,work).returned"),
    "call-history": ("CallFootprint", "if (!joined(cfg,credit,SavedInput::Addresses{})) saved->prefix(decoder,cfg.instructions);"),
    "constant-paths": ("AbiAlternatives", "variants.delay(other,held,capacity())"),
    "register-arguments": ("RegisterProjection", "if (!proof.resolve(r,&request)) return {};"),
}
MOVED = {
    "nested-inputs": ("call_inputs", "AbiAlternatives<State> variants;"),
    # The dense walk used a vector between the fixed array and MemoryTrace.
    "stack-history": ("local", "std::vector<Write> writes;"),
}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def filename(unit):
    return "src/core/native_" + unit + ("" if "." in unit else ".cpp")


def sources(revision):
    if not revision:
        return {path.relative_to(ROOT).as_posix(): path.read_text(encoding="utf8")
                for path in (ROOT / "src/core").glob("native_*")
                if path.suffix in {".cpp", ".hpp"}}
    with tarfile.open(fileobj=io.BytesIO(git("archive", revision, "src/core"))) as archive:
        return {f.name: archive.extractfile(f).read().decode("utf8") for f in archive
                if f.isfile() and f.name.endswith((".cpp", ".hpp"))}


def joint_consumers(data):
    """Verify migrations where one marker alone cannot identify the owner."""
    shared = {}
    # CallDefinitions retains the call-site API. Keep counting it until
    # both the independent sources and all recursive setup walks are gone.
    calls = data.get(filename("callsite"), "")
    old = ("bool before(Iter ", "bool path(Iter ", "int through(Iter ", "clear_predecessors(",
           "sources_before(", "self(self,", "auto &self,Iter", "struct Check { Visit visit;")
    consumers = ("class CallDefinitions {", "return BraunSSA(view,work,", "InputSSA{}.read(start,query,work)",
                 "defined(call,{0,Bank::Register,root,", "defined(store,{0,Bank::Register,",
                 "defined(call,{0,Bank::Register,ZYDIS_REGISTER_XMM0+slot,",
                 "solve_live_rows(key(target,left),", "solve_live_rows(cfg.owner[pos],",
                 "solve_liveness(cfg,cfg.index_at(next->first),", "solve_live_rows(Point{call,left,initial},",
                 "all_inputs(call,Setup{},", "all_inputs(at,Empty{},", "all_inputs(at,initial,")
    if (not any(w in calls for w in old) and all(w in calls for w in consumers) and
            "return solve_abi(root,graph,Row::update);" in data.get(filename("liveness.hpp"), "")):
        shared["definitions"] = "InputSSA"
    # A conditional input proof must replay both arms. A single user
    # of the split scheduler still counts as an independent traversal.
    inputs = data.get(filename("call_inputs"), "")
    engine = data.get(filename("abi_inputs.hpp"), "")
    arm = data.get(filename("abi_arm.hpp"), "")
    arrivals = ("AbiArrivals<State,true> arrivals;", "arrivals.offer(points[at],",
                "arrivals.project(*graph,*this)", "delayed.emplace_back(other,held)",
                "*budget.guarded=conclude();")
    transfer = ("return publish(domain,", "return offer(domain.points[at]", "abi_work(rows,visit,",
                "cfg.project_from(at,work,", "abi_phases(", "arrivals.publish(transfer,",
                "arrivals.offer(user->value,", "arrivals.apply(arrivals.rows[")
    if ("CallInputs check_constant_paths(" not in inputs and "class AbiAlternatives" not in engine and
            all(w in inputs for w in arrivals) and all(w in engine for w in transfer)):
        shared["constant-paths"] = "AbiArrivals"
        if ("struct Probe {" not in inputs and "AbiAlternatives<State>" not in inputs and
                "AbiArrivals<State,true,12> paths;" in arm and "paths.add(cfg.blocks[" in arm and
                "search.paths.project(cfg,search);" in arm and "std::array<Path,12>" not in arm and
                "return abi_sibling(" in calls and "return abi_sibling(" in data.get(filename("stack_calls"), "")):
            shared["nested-inputs"] = "AbiArrivals"
    # The peer sampler is an index, not a second source of setup facts.
    # Both near and distant queries must consult the same projection.
    peers = data.get(filename("call_peers"), "")
    stack = data.get(filename("stack_calls"), "")
    setup = data.get(filename("stack_calls.hpp"), "")
    private = ("PeerEvidence nearby(", "steps<32 && it!=code.ops.begin()",
               "observe(image,*listing,pc,target,")
    paths = ("Win64Setup::before(image,cfg,index,", "Win64Setup::store(ins,ops)",
             "confirm_forwarded_peer(image,owner.graph(code)", "confirm_stack_peer(image,owner.graph(code)",
             "confirm_register_peer(image,group.graph(*listing)", "cached_peers(image,target,&trial,window)",
             "sites=slot.sites;", "slot.window==window && slot.target==target",
             "for (const auto &item:std::span(sites.owners).first(sites.count))",
             "result.repeated|=result.counts&group.counts;", "at->flow==Flow::Call && at->target==target;")
    proofs = ("Win64Setup::before(image,cfg,call,", "Win64Setup::store(ins,ops)",
              "local.project({image,code,window,entry}", "saved->project({image,empty,nullptr,")
    recursive = ("project_peer(image,*listing->graph,false,body);", "source=external ? *body : *snapshot;",
                 "for (const auto ip:source.self_sites)", "source.submissions.find(ip)",
                 "proof.integer_group(state,Binding::IntegerGroup::Recursion)")
    proofs += recursive if "IntegerGroup::Recursion" in stack else ("self_sites=snapshot->self_sites",)
    if (not any(w in peers for w in private) and "n<8 && register_work && at!=code.ops.begin()" not in stack and
            all(w in peers for w in paths) and all(w in stack for w in proofs) and
            "struct Win64Setup {" in setup and "cfg.micro_ir().read(image,line.ip,line.length)" in setup):
        shared["sibling-calls"] = "Win64Setup"
    # Both the local and recursive frame consumers used to schedule
    # their own walks. The fixed-frame entry still exposes its old API.
    frames = data.get(filename("frame"), "")
    prefix = data.get(filename("import"), "")
    old_frame = ("std::vector<It> pending{entry}", "std::map<U32,Frame> joins;",
                 "bool closing=false,returned=false,calls=false;", "std::array<Op,10> proof;",
                 "bool plain_recursion(", "unsigned recursive_input(")
    frame_uses = ("struct FrameInput : Frame", "const auto &cfg=function_cfg(image,code);",
                  "Frame::operator==(other)", "switch (visit(it,state,replay))",
                  "abi_inputs(cfg,0,n,initial,unsigned(code.ops.size()),transfer) && visited==n",
                  "frame_paths(image,code,recursive.pointer,visit)", "frame_paths(image,code,0,visit)",
                  "Win64Prologue proof;", "proof.allocate(next-entry,n)")
    prefix_uses = ("switch (read_prefix(image,begin,end,code,use,p))",
                   "read_prefix(image,begin,end,&code,PrefixUse::Preparation,p)",
                   "read_prefix(image,begin,end,code,use,p)!=PrefixKind::Pointer")
    if (not any(w in frames for w in old_frame) and all(w in frames for w in frame_uses) and
            all(w in prefix for w in prefix_uses) and "struct Win64Prologue {" in data.get(filename("frame.hpp"), "") and
            "return win64_prepared_saves(image,code,entry,ip+op.ins.length);" in calls):
        shared["frame-access"] = "AbiArrivals"
    # The result formatter survives. Source discovery must reach the
    # same CFG-backed setup walk as the register handoffs.
    layout = data.get(filename("layout"), "")
    separate = ("WinObjectTransfers", "WinStackTransfers", "static U32 clean_since(")
    census = ("FieldTransfers transfers{", "transfers.observe(current,state,saved,",
              "transfers.append(false);", "transfers.append(true);",
              "if (site.registers || !site.stack.empty()) sites.push_back(std::move(site));")
    handoff = layout.partition("struct FieldTransfers")[2].partition("\n};")[0]
    if handoff and not any(w in layout for w in separate) and all(w in layout for w in census):
        caller = layout.partition("struct FieldCaller {")[2].partition("\n};")[0]
        if caller:
            field = data.get(filename("field_writes.hpp"), "")
            owners = ("Win64Setup::before(image,cfg,before,", "micro_op(image,code,step.flow.ip,op)",
                      "visit(step.flow.ip,op,micro.operands)")
            use = ("WinFieldWrite::source(caller,field.first_write,", "assignments.append(transfers,field,")
            stores = ("caller.setup(ip,24,budget,", "write.alias(use)", "win64_abi.ordinal(")
            registered = ("setup(call.ip,steps,steps,", "!bind_registers(site,call)")
            active = all(w in caller for w in owners) and handoff.startswith(" : FieldCaller {")
            if (active and all(w in layout for w in use) and all(w in field for w in stores) and
                    "n<24 && budget" not in field and "data_operands(image,pc,op,tmp)" not in field):
                shared["fields"] = "Win64Setup"
        else:
            active = True
            registered = ("Win64Setup::before(image,cfg,cfg.index_at(call.ip),",
                          "micro_op(image,code,row.flow.ip,op)", "!bind_registers(site,call)")
        if active and all(w in handoff for w in registered):
            shared["object-transfers"] = "Win64Setup"
        if all(w in handoff for w in ("const BraunSSA source(cfg,entry,to,steps,",
                                      "source[source.root()].kind==BraunSSA::Kind::Write",
                                      "carried(value,call.ip)", "!bind_stack(site,call)")):
            shared["stack-transfers"] = "BraunSSA"
    # JoinedBases still records alternatives and CMOV labels. Check the
    # field walker for private edge counting and loop propagation.
    old_edges = ("struct Edge { State state", "void arrive(Edge &", "forward_order(",
                 "indirect_edges(", "State stable_inputs(", "edge.arrivals!=edge.expected")
    joins = ("loops.arrange(image,code,entry,", "loops.join(code,entry,ip,n,", "loops.stable(image,code,entry,ip,",
             "cfg->successors(from,", "for (const auto src:cfg->predecessors(id))",
             "count_extra(cfg->switch_edges[i].second,count-1)", "result.external=cfg->external(id)",
             "cfg->call_entry(id,entry)", "result.count!=op.incoming", "loops.local_call(ip,op,state,paths)",
             "writes[id]|=active&decoded.gprs().written", "changes[user->order]|=value",
             "abi_blocks<AbiDirection::Forward,unsigned>(*cfg,count,fuel.remaining,advance)")
    if not any(w in layout for w in old_edges) and all(w in layout for w in joins):
        shared["pointer-joins"] = "FunctionCFG"
    # Recovery still groups visible rows. Physical successor selection,
    # including the conditional pair, must go through the charged CFG.
    state = data.get(filename("state_dispatch"), "")
    old = ("struct Anchor {", "code.ops.find(", "lower_bound(anchors,", "intel_decoder().read_data(")
    paths = ("cfg=&function_cfg(image,code)", "cfg.project_from(first,budget,",
             "cfg->project_from(head+1,budget,", "cfg->project_from(first,budget,",
             "cfg->project_from(pos,hops,visit)", "branch.read(*cfg,sites,pos,budget)",
             "if (!preserve_select(n,values,", "const auto target=table(n,values,route.removed)",
             "cfg->closed_target(code,ip,values.registers[t.subscript])", "ir.read(image,ip)",
             "!cfg->external(cfg->owner[pos])")
    cfg_source = data.get(filename("function_cfg"), "")
    if (not any(w in state for w in old) and all(w in state for w in paths)
            and "table_slots(code,from,to)" in cfg_source and "t.indexed_cases()" in cfg_source
            and "out.case_order=view==SwitchView::Cases" in data.get(filename("switch"), "")
            and "cfg.table_slots(code,pred,id)" in calls):
        shared["state-dispatch"] = "FunctionCFG"
    # A register-adjusted receiver and a member reached through
    # a saved object must share predecessor traversal and stack kills.
    origins = data.get(filename("receiver_path"), "")
    targets = data.get(filename("dispatch_targets"), "")
    taps = ("Value through(Point point,", "Value before(Point point,", "through(point,depth+1)",
            "paths.predecessors(ip,visit)", "paths.incoming(image,ip,taken,test,args,path)",
            "Origins trace{image,paths,fn.first,fn.second}", "Origins trace{image,paths,entry}",
            "trace.memory({site,0},src,0)", "trace.operand({site,0},src,0)", "return FieldSource{")
    if ("struct Receiver {" not in origins and "std::optional<FieldSource> field_source(" not in targets
            and "field_source(image,fn,site,paths,abi)" in targets
            and "field_source(image,fn,info.site,paths,abi)" in targets
            and "paths.incoming(image,pc,taken,ins,v,history)" in targets and all(w in origins for w in taps)):
        shared["receiver"] = "Origins"
    # Physical table recovery and conditional projections both need the
    # last definition in exactly their suffix. Check the shared input
    # history and the users of real register, store and branch effects.
    selector = data.get(filename("switch"), "")
    old = ("int writer(Window ", "variable_selector(", "earlier_index(", "entry_base(")
    users = ("SelectorInputs source{image,ips,start}", "resolve(source,window,end,view,known,",
             "fallback{image,local,ips,{start,end},view,known,source}", "fallback.relative()", "fallback.pointers()",
             "source.boundary=source.read(ip,row)", "defs.observe(i,source.boundary)", "op.gprs().written",
             "op.memory().writes", "w.last(compare,w.defs.stores)", "w.last(load,w.defs.ranges)",
             "last(before,defs.gprs[id])", "w.writer(before-w.offset,input)", "inputs.read(ip,row)",
             "source.base(w[p.before].ip,p.reg)", "source.base(selector_begin,base,0,&entries)",
             "q.read==lookup", "lookup.recheck(", "physical.recheck(", "relative_suffix({{sequence.data(),n+1u}",
             "relative_suffix({{sequence.data(),i+1}")
    if not any(w in selector for w in old) and all(w in selector for w in users):
        shared["table-selector"] = "SelectorInputs"
    # Neither domain can spend the same migration twice. Both have to
    # hand over their worklist, actual joins, visits and successor edges.
    slots = data.get(filename("transfer_frontier.hpp"), "")
    walk = data.get(filename("transfer_walk.hpp"), "") + slots
    byte = data.get(filename("byte_dispatch"), "")
    stores = data.get(filename("callback_writes"), "")
    frontier = ("AbiArrivals<State>", "arrivals.offer(slot,ip,s,domain,capacity)",
                "decoded->read(ip,image.at(ip,true),scratch)", "domain.step(ip,ins,at->ops,state)",
                "offer(U32(to),state,true)", "offer(next,state)", "domain.visit(ip)",
                "transfer_dispatch(domain,ip,*at,state,offer)",
                "return domain.dispatch(ip,at.ins,at.ops,state,offer)")
    split_jobs = "class TransferFrontier {" in walk
    if split_jobs:
        frontier += ("TransferFrontier<unsigned> work;", "work.schedule(slot.first)",
                     "return work.run(image,decoded,[&](unsigned id)", "const auto site=locate(active);",
                     "arrivals.apply(arrivals.rows[work.active],project)")
        if slots:
            frontier += ("return apply(ip,at);", "const auto step=advance(first);",
                         "first=step==TransferStep::Done;", "if (first && !resume()) return true;")
        else:
            frontier += ("const auto step=apply(ip,at);", "step==TransferStep::Done && !resume()")
    else:
        frontier += ("arrivals.apply(arrivals.rows[id],project)", "trace(ip,state,offer)")
    byte_use = ("graph.run(cache->sites,decode)", "transfer_walk(image,start,end,State{},*this,65536,&decode)",
                "op.gprs().written", "unsigned *slot(U32 ip,bool branch)", "if (!group.visited) return false;")
    store_use = ("collect_writes(image,slots,entry,end,left,*result,!range)", "return &nodes[ip].index;",
                 "++visits>4096", "flow.selector_arms()", "std::next(it)->first<n.end", "n.selector={};")
    registers = data.get(filename("dispatch_registers.hpp"), "")
    if registers:
        store_use += ("transfer_walk(image,entry,end,dispatch_inputs(),flow)", "bool merge(DispatchRegisters &dst,",
                      "v.id!=src[i].id", "transfer({image,ip,ins,v,regs},slots,n.write)", "op.apply(load,")
    else:
        store_use += ("transfer_walk(image,entry,end,inputs,flow)", "return intersect(dst,src);",
                      "transfer(image,slots,ip,ins,v,regs,n.write)")
    if (all(w in walk for w in frontier) and all(w in byte for w in byte_use) and all(w in stores for w in store_use)
            and not any(w in byte for w in ("struct Point {", "while (!work.empty())", "bool push(U32 ip,const State &s"))
            and not any(w in stores for w in ("void walk(const Image", "node.queued", "pending.push_back", "node.in=regs"))):
        shared["byte-dispatch"] = shared["callback-outputs"] = "transfer_walk"
    pointer = data.get(filename("pointer_returns"), "")
    split = ("TransferFrontier<Path> work;", "auto &p=work.active;", "auto &other=work.schedule(p);",
             "work.run<128>(image,nullptr,locate,", "TransferSite{state.pc,frame.begin,frame.end}",
             "step(at,p.frames[level-1],row->ins,row->ops)", "p.skip_unknown(image,")
    old = ("std::vector<Path> pending", "while (budget--)", "pending.back()", "intel_decoder().read_data(")
    if (split_jobs and "byte-dispatch" in shared and all(w in pointer for w in split)
            and not any(w in pointer for w in old)):
        shared["returned-base"] = "TransferFrontier"
    straight = "work.run(image,decoded,locate," if split_jobs else "trace(entry,state,nullptr)"
    lane_uses = ("struct DispatchStep {", "callback_lane(ins,i)", "regs[i]=!j && dst.size>=64",
                 "regs[i+1]=!j && dst.size==128", "read(lane_operand(v,*from),load)", "store(j,dst,value)")
    factory = ("InstallSources trace{image,slots,catalog,entry,span->second,fuel}",
               "InstallSources trace{image,slots,catalog,fn.first,fn.second,fuel}",
               "transfer_walk<TransferView::Fallthrough>(image,entry,end,dispatch_inputs(),*this)",
               "op.apply(load,", "ip-entry>=1024 || !fuel", "guards.push_back(", "stores.push_back(")
    joined_stores = True
    # The full factory path and caller-side installation share dispatch
    # transfers. Both object writers must use the same overlap rule.
    if "struct DispatchStore {" in registers:
        factory_code = data.get(filename("factory"), "")
        lane_uses = ("struct DispatchStep {", "callback_lane(ins,i)", "regs[i]=!j && dst.size>=64",
                     "regs[i+1]=!j && dst.size>=128", "read(lane_operand(v,*from),load)", "store(j,v[j],value)",
                     "std::min(2u,bytes/8)", "address.off==DispatchValue::unknown")
        joined_stores = (all(w in factory_code for w in ("DispatchStep<Pointer> op{", "op.apply(load,", "op.adjusted()"))
                and "callback_lane(" not in factory_code and "Pointer address(" not in factory_code
                and "dispatch_store(op,Value::Pointer,j,dst,value)" in targets and "w.overlaps(s.base,s.off)" in targets
                and "dispatch_store(op,Value::Object,j,dst,value)" in stores and "after.write.overlaps(w.base,at)" in stores)
    if (joined_stores and "callback-outputs" in shared and "struct FactoryTrace {" not in targets
            and "for (auto pc=entry;pc<end && pc-entry<1024 && fuel;)" not in targets
            and all(w in targets for w in factory) and targets.count("trace.collect();") >= 2
            and all(w in registers for w in lane_uses) and straight in walk):
        shared["indirect-arguments"] = "DispatchStep"
    # The full and near-use stack proofs now project through the same
    # predecessor closure. The legacy dense consumer remains mandatory.
    local = data.get(filename("local"), "")
    flow = data.get(filename("flow"), "")
    graph = data.get(filename("function_cfg"), "")
    edges = data.get(filename("function_cfg.hpp"), "")
    stack_use = ("FunctionCFG::reaching(FunctionCFG::absent,rows,seen,parents,edge)",
                 "FunctionCFG::reaching(region.use,nodes,seen,parents,", "if (!abi_work(pending,visit,",
                 "inputs.offer(slot,i,state,*this,unsigned(nodes.size()))", "StackPlan::nearby(image,Decoder(",
                 "writes.reaching(unsigned(code.size()),{at,read.bits,frame.epoch})",
                 "StackPlan::charge(remaining,active.front().plan.cost)", "!cfg.has_extra_entry(entry)")
    if ("nearby_stack_stores(" not in flow and "StackOrigin::preceding(" not in local
            and "stack_origin(image,*g.cfg,entry,ip,read,work.primary,g.origin,closed ? &work.nearby : nullptr)" in flow
            and "reaching(sink,pending,seen," in graph and "if (!edge(add(id),i))" in edges
            and all(w in local for w in stack_use)):
        shared["stack-predecessors"] = "MemorySSA"
    # Return evidence uses both directions of the shared machinery.
    # Reject a facade that merely renames the exit queue or the join list.
    returns = data.get(filename("return"), "")
    required = ("abi_inputs(cfg,start,unsigned(cfg.blocks.size()),Width{},work.remaining,visit)",
                "near_return(code,cfg,i,width,fp)", "cfg.project_from(call,steps,",
                "const BraunSSA result(cfg,code.ops.begin()->first,cfg.index_at(r.rva),work,",
                "const auto defs=result.sources();", "for (auto pos:defs.writers) if (!take(",
                "const BraunSSA prior(cfg,code.ops.begin()->first,cfg.index_at(at->first),work,image,",
                "ResultEvidence values{image,code,function_cfg(image,code)};")
    old = ("struct ExitValues {", "bool trace_guard(Iter edge)", "std::array<Iter,16> joins",
           "pending.emplace_back(entry,0)", "pending.emplace_back(code.ops.find(*op.direct),bits)")
    if all(w in returns for w in required) and not any(w in returns for w in old):
        shared["exit-values"] = "BraunSSA"
    # Graph and Joins still own layout choices. Require the same
    # predecessor and loop primitives for physical and rendered regions.
    layout = data.get(filename("schedule"), "")
    rejoin = data.get(filename("rejoin"), "")
    scalar = data.get(filename("scalar_ssa"), "")
    projection = (all(w in graph for w in ("predecessor_slots(offsets,parents)", "predecessor_slots(ends,reverse.edges)",
                                           "void CFGOrder::latches(", "dominance.emplace(0,offsets,edges,"))
                  and all(w in edges for w in ("visit_components(i,mark,next,close,", "FunctionCFG::reaching(head,nodes,member,",
                                               "dest!=id && marks[dest].ancestor && !back(dest,id)")))
    schedule = ("flow.regions(parents,dom)", "b.pred=parents.successors(i)", "flow.traverse(0,true)",
                "parents.latches(*dom,v,tails)", "parents.natural_loop(v,tails,members,inside,")
    old = ("unsigned> offsets,edges,parents,order", "parents.resize(edges.size())", "auto cursor=offsets;",
           "stack.push_back(u);", "dom.emplace(0,offsets,edges,")
    if (projection and all(w in layout for w in schedule) and not any(w in layout for w in old)
            and "forward.regions(incoming,dominance)" in scalar and "incoming.natural_loop(head,tails,h.loop," in scalar
            and "std::vector<std::vector<unsigned>> latches" not in scalar and "auto cursors=reverse;" not in scalar):
        shared["region-schedule"] = "CFGOrder"
    loops = ("forward.transpose(parents,true)", "forward.traverse(0,false,", "ring(head,tail,parents,local,fuel)",
             "parents.successors(i)", "FunctionCFG::reaching(head,names,local,incoming,admit)")
    old = ("struct Arc {", "parents(nodes.size(),none)", "arcs.push_back(", "seen[v]++", "path.push_back(next)")
    if projection and all(w in rejoin for w in loops) and not any(w in rejoin for w in old):
        shared["join-regions"] = "CFGOrder"
    # Grouped CMP rows and two-guard SSA rewrites must use the same
    # circular interval sweep, including the signed cut and complements.
    choices = data.get(filename("choices.hpp"), "")
    guards = data.get(filename("guard_range.hpp"), "")
    cases = data.get(filename("conditions.hpp"), "")
    bounds = data.get(filename("value_bits.hpp"), "")
    required = ("guard_range::interval({j,value},mask)", "using Node=guard_range::Split;",
                "return guard_range::partition(mask,tests,count,nodes,size,cuts,outcomes);")
    old = ("enum Relation {", "unsigned outcome(U ", "unsigned equality_chain(", "bool taken(U ")
    if (not any(w in choices for w in old) and all(w in choices for w in required)
            and "const auto r=ordered_range(cc,value,mask)" in guards
            and "partition(mask,std::array{*x,*y},2,nodes,2,cuts,targets)" in guards
            and "active^=events[i++].toggle" in guards and "guard_range::merge(" in scalar
            and "xref::conditions::ordered_range(cc,rhs,natural.last)" in bounds
            and "switch (comparison_set(cc))" in cases and "const auto bits=condition_set(cc)" in cases
            and "tree.partition(cuts,outcomes)" in layout):
        shared["integer-choices"] = "KnownFacts"
    # Selection has two responsibilities. Require the actual arithmetic
    # consumer and the shared row/evidence writer, including the folding
    # passes that can precede or follow the conditional expression.
    selects = data.get(filename("integer_select"), "")
    display = data.get(filename("function"), "")
    rows = data.get(filename("compact_rows.hpp"), "")
    required = ("micro::shift_write(op.ins,op.ops)", "fixed_width::unary<V>", "V::arithmetic(",
                "using V=fixed_width::Facts;", "output.run([&]", "output.sources(merged,i+kept,",
                "output.emit(std::move(pair->branch))")
    old = ("switch (m)", "std::iota(ids.begin()", "ids.resize(kept)", "v+=b; break;")
    if (not any(w in selects for w in old) and all(w in selects for w in required)
            and "if (const auto n=rewrite(i,id,body.compact_at(id)))" in rows
            and "body.include_source(row,id)" in rows and "ids.resize(kept)" in rows
            and "rows.sources(*choice,i,used)" in display and "rows.replace(i+distance," in display
            and "pass.sources(body.alternatives.back(),i,n,true)" in display
            and "rows.sources(body.alternatives.back(),i,2,true)" in display
            and display.count("rows.run([&]") >= 3 and "inherit_move_sources(" not in display):
        shared["integer-select"] = "KnownFacts+CompactRows"
    # A multiply/shift provenance query consumes the same SSA operand
    # definitions as a scalar leaf. The local code only selects a
    # printable domain and replays live definitions in evidence order.
    leaf = data.get(filename("leaf"), "")
    core = local.partition("std::optional<NativeAnswer> arithmetic_return(")[2].partition("std::string register_ranges(")[0]
    old = ("struct Step {", "step.high&=", "steps[--i].written", "decoder.read(", "live&~step.written")
    required = ("code.cfg=graph;", "row=graph->micro_ir().read(", "decoder.format(op,")
    product = leaf.partition("std::optional<ProductExpression> product_expression(")[2].partition(
        "std::optional<std::string> leaf_return(")[0]
    live = ("plan.lower(image,code,", "proof.walk(plan.result()+1,", "const auto owner=step.inputs[lane]",
            "pending.push_back(owner+1)", "proof.seen[i+1]")
    if product:
        required += ("product_expression(image,code)", "result->retained>>i", "result->high>>i")
        live += ("regs.written&~abi.volatile_gpr", "out.retained|=", "evaluate(code,0,", "~out.retained)")
        used = ("product_expression(*image,code)" in leaf and "(omit>>i)&1" in leaf
                and "if (omit&1) continue;" in leaf and all(w in product for w in live))
    else:
        # Earlier revisions projected the same operands in the origin query.
        used = "leaf_return(code,entry," in core and all(w in core for w in live)
    if (not any(w in core for w in old) and all(w in core for w in required) and used
            and "source.complete_return=g.cfg;" in flow and "program.lower(image,code,frame)" in leaf
            and "trace.walk(root," in leaf and "bool ScalarOperands::lower(" in scalar
            and "program.bind(reg_count,end," in scalar and "if (writer.op==Op::Entry) input=entry;" in scalar):
        shared["arithmetic-returns"] = "ScalarOperands"
    # The leaf domain evaluates expressions, but the shared CFG owns
    # instruction visits, validated successors, joins and fuel.
    call = data.get(filename("call"), "")
    core = leaf.partition("std::optional<std::string> evaluate(")[2].partition("struct Scalar {")[0]
    old = ("while (fuel)", "ip = *op.direct", "s.backward_count", "evaluate(code,next,", "--fuel")
    required = ("cfg.project_from(start,fuel,", "const auto taken=cfg.blocks[block.taken].first;",
                "const auto fall=cfg.blocks[block.fall].first;", "evaluate(code,taken,", "evaluate(code,fall,",
                "resume=cfg.index_at(end);", "if (sources) sources->path.push_back(next);")
    gprs = "sysv ? sysv64_abi.gprs : win64_abi.gprs;"
    if (not any(w in core for w in old) and all(w in core for w in required)
            and "sysv_slots[]" not in leaf and "constexpr Reg windows[]" not in call
            and "function_cfg(image,code).index_at(frame.first)" in leaf
            and "const auto &cfg=image ? function_cfg(*image,code) : *code.cfg;" in leaf
            and "regs[*logical_gpr(args[i])]" in leaf and gprs in leaf and gprs in call
            and "evaluate_call_tail(code,frame,image,rows)" in call):
        shared["scalar-leaf"] = "FunctionCFG+AbiDescriptor"
    # AddressPath is still the expression payload. Queueing, masked
    # arrivals, edge order, decode and flag transfer must all be shared.
    reverse = data.get(filename("xref_flow"), "")
    consumers = [reverse.partition(start)[2].partition(stop)[0] for start, stop in (
        ("TransferPaths::table_inputs(", "TransferPaths::successor_rows("),
        ("TransferPaths::stores(", "TransferPaths::stack_inputs("),
        ("TransferTargets TransferPaths::resolve(", "} // namespace dfa::native::xref"))]
    cap = "if (size==limit || rank>=PerIP) return false;" if slots else "if (size==limit) return false;"
    arrival = ("class ProofQueue {", "flags&=~p.flags;", cap,
               "TransferPaths::proof_inputs(", "paths_to(image,point.ip,out,*guards,visit)",
               "step(ProofEdge{", "flags=forget(flags,changed);", "TransferDecode::once(bytes,local)")
    obsolete = ("class TraceQueue", "std::vector<Point> queue;", "std::array<Point,160> queue;",
                "const auto &[at,required,wanted,current,link]=queue[cursor]")
    if (all(w in reverse + slots for w in arrival) and not any(w in reverse for w in obsolete)
            and all(all(w in body for w in ("ProofQueue<", "queue.offer(", "queue.next()", "proof_inputs(image,"))
                    and "written_flags(image," not in body for body in consumers)):
        shared["address-proofs"] = "ProofQueue+TransferPaths"
    # A coroutine frame has its own semantic projection. Its former page
    # allocator, visited chain, priority stacks and trace loop must be gone.
    resume = data.get(filename("resume"), "")
    retired = ("unsigned queued=", "std::array<const Point *", "pages[queued/", "while (active && left",
               "std::countr_zero(active)", "while (left && budget)")
    ranked = ("points.reset();", "points.admit<64>", "return p.frame==f;", "work.schedule(points.size,",
              "work.drive([&](bool first)", "const auto &point=points[work.active];", "f=point.frame;")
    if (slots and "address-proofs" in shared and "returned-base" in shared
            and "pending[Levels==1 ? 0 : std::countr_zero(ready)]" in slots
            and all(w in resume for w in ranked) and not any(w in resume for w in retired)):
        shared["resume-state"] = "ProofQueue+TransferFrontier"
    # The PC table projects metadata ranges. No private walk of the
    # unwind tree, nested return states or second FH4 witness sort.
    eh = data.get(filename("exception"), "")
    dom = data.get(filename("dominance.hpp"), "")
    old = ("std::vector<ExitState> pending", "struct StateHash", "unordered_set<ExitState",
           "tree[i].sibling", "tree[i].begin=rank++", "active.push_back(state-1)")
    actions = ("index_subtrees(0,", "return steps[v-1].parent;", "TreeSlots{tree[v].begin,tree[v].size}",
               "map.describe(path,node.begin,node.begin+node.size)", "map.state_order(fn.entry_end)",
               "map.state_order(end)", "map.ranks.begin()", "ProofQueue<ExitState,", "visited.admit(s.ip,",
               "return state<steps.size() ? tree[state+1].begin : UINT32_MAX;",
               "if (visited.size==before) return xref::TransferSite{};",
               "v.continuation==s.continuation && v.zero==s.zero", "TransferFrontier<ExitState> work",
               "work.schedule({pc,0,0})", "work.schedule({*direct,continuation,", "work.run(im,nullptr,locate,apply)")
    if ("resume-state" in shared and all(w in eh for w in actions) and not any(w in eh for w in old)
            and "index_subtrees(1," in dom and "up.size+=node.size;" in dom
            and "at(v).first+=at(parent(v)).first" in dom):
        shared["action-state"] = "ProofQueue+TransferFrontier+index_subtrees"
    # The vector projection owns annotations and memory events, not a
    # separate backwards scan, lane bitmap or register writer enumerator.
    registers = data.get(filename("register_ssa"), "")
    prefix = data.get(filename("register_ssa.hpp"), "")
    simd = data.get(filename("xmm.hpp"), "")
    micro = data.get(filename("micro_ir"), "")
    old = ("std::array<unsigned,32> live{};", "previous_write(unsigned &pos", "while (pos && mask_work)",
           "pos && (active || !spills.empty())", "for (auto it=spills.begin();it!=spills.end();)")
    # A write trace on a different analysis path cannot witness the
    # vector spill. Check the producer, lookup and use in their own bodies.
    def owner(start):
        return local.partition(start)[2].partition("\n};")[0]
    vector = owner("class XmmTrace {")
    fields, _, methods = vector.partition("void spill(Spill value)")
    def member(start):
        return methods.partition(start)[2].partition("\n    }")[0]
    spill = member("bool stack_source(")
    restore = member("void spill_inputs(")
    run = member("NativeAnswer run(XmmPart ")
    lookup = owner("struct StackPath : StackPrefix {").partition("Definition find(")[2]
    parts = local.partition("bool register_parts(")[2].partition("\n}")[0]
    uses = ("BraunSSA::project_registers(path,[&]{return live || !spills.empty();},visit)",
            "live.active&defs.written", "writer(pos,op,id==defs.primary,id)", "live.clear_low()",
            "spill_inputs(pos,nullptr);", "spill_inputs(pos,&op);")
    trace = owner("struct StackPrefix {")
    if (all(w in run for w in uses) and not any(w in local for w in old)
            and "std::optional<StackPath> stack;" in fields and "RegisterSet<std::uint8_t> live;" in fields
            and "BraunSSA::prefix(0,pos,mask_work," in methods and "micro.gpr(wanted)" in methods
            and "spills.back().pos!=pos" in restore and "live.need(id,value.lanes)" in restore
            and "spill({static_cast<unsigned>(def.index)," in spill
            and "MemoryTrace writes;" in trace and "transfer(decoder,image,code,tail,writes,options,false,this)" in trace
            and "writes.reaching(pos,{start,bits,epoch})" in lookup and "writes[hit.position]" in lookup
            and "stack->find(pos,at,length*8," in spill and "stack->writes[def.index]" in spill
            and "BraunSSA::project_registers(path,[&]{return bool(live);},visit)" in parts
            and "row.changed=micro.vectors().written" in owner("struct SavedInput {")
            and "const auto vectors=micro.vectors().written" in owner("struct CallFootprint {")
            and "WinVectorInputs : RegisterSet<std::uint16_t>" in simd and "MicroVectors MicroOp::vectors()" in micro
            and "return pending() ? Step::Pass : Step::Write;" in prefix
            and "const auto step=transfer(--before);" in prefix and "prefix(first,pos,work,transfer,&exhausted)" in registers
            and "SSARegister::Bank::LowVector,part.id,part.lanes" in flow and "BraunSSA ssa(cfg,entry,before,remaining,image,reg," in flow):
        shared["vector-origin"] = "BraunSSA+MicroOp+RegisterSet+MemoryTrace"
    return shared


def inventory(revision):
    data = sources(revision)
    shared = joint_consumers(data)
    groups = collections.defaultdict(list)
    retired, missing = {}, []
    known = set()
    for row in INVENTORY.splitlines():
        if not row or row[0] == "#":
            continue
        group, unit, name, marker = row.split(" ", 3)
        if name in known:
            raise ValueError("duplicate audit unit " + name)
        known.add(name)
        current = data.get(filename(unit), "")
        if name in shared:
            retired[name] = shared[name]
        elif marker in current:
            groups[group].append(name)
        elif name in MOVED and MOVED[name][1] in data.get(filename(MOVED[name][0]), ""):
            groups[group].append(name)
        elif name == "nested-inputs" and "AbiArrivals<State,true> arrivals;" in current:
            groups[group].append(name)
        elif name in FOLDS and any(w in current for w in FOLDS[name][1:]):
            retired[name] = FOLDS[name][0]
        else:
            # Unreviewed changes neither decrease the count nor pass CI.
            groups[group].append(name)
            missing.append(name)
    if unknown := (set(FOLDS) | set(MOVED) | set(shared)) - known:
        raise ValueError(f"unrecognised audit units {unknown}")
    return dict(total=len(known), private=len(known)-len(retired), remaining=dict(groups),
                folded=retired, shared=sorted(set(retired.values())), unreviewed=missing)


def diffstat(start, end):
    totals = collections.defaultdict(lambda: [0, 0])
    args = ["diff", "--numstat", "--no-renames", start]
    for row in git(*args, *([end] if end else []), "--").decode("utf8").splitlines():
        a, d, path = row.split("\t", 2)
        if a == "-":
            continue
        category = path.partition("/")[0]
        totals[category][0] += int(a)
        totals[category][1] += int(d)
    return {k: dict(added=a, removed=d, net=a-d) for k,(a,d) in totals.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", help="target git revision, default working copy")
    parser.add_argument("--since", default=REFERENCE)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--list", action="store_true", help="list surviving private walks")
    parser.add_argument("--require-drop", action="store_true")
    args = parser.parse_args()
    first, last = inventory(args.since), inventory(args.revision)
    dropped = sorted(last["folded"].keys() - first["folded"].keys())
    revived = sorted(first["folded"].keys() - last["folded"].keys())
    changes = diffstat(args.since, args.revision)
    errors = sorted(set(first["unreviewed"] + last["unreviewed"]))
    if args.json:
        print(json.dumps(dict(before=first, after=last, dropped=dropped, revived=revived,
                              lines=changes), indent=2))
    else:
        print("Private traversals", first["private"], "->", last["private"])
        for k in dropped:
            print(" ", k, "->", last["folded"][k])
        for k, v in changes.items():
            print(k, "+{added}/-{removed} ({net:+})".format(**v))
        if args.list:
            for k, names in last["remaining"].items():
                print(k, len(names), ", ".join(names))
        if errors or revived:
            print("Unreviewed", errors, "reintroduced", revived)
    return int(bool(errors or revived or (args.require_drop and not dropped)))


if __name__ == "__main__":
    raise SystemExit(main())
