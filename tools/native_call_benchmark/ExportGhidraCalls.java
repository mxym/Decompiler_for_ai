import com.google.gson.Gson;
import ghidra.app.decompiler.ClangFuncNameToken;
import ghidra.app.decompiler.ClangNode;
import ghidra.app.decompiler.ClangToken;
import ghidra.app.decompiler.DecompInterface;
import ghidra.app.script.GhidraScript;
import ghidra.framework.Application;
import ghidra.program.model.address.Address;
import ghidra.program.model.pcode.PcodeOp;

import java.io.BufferedWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.LinkedHashMap;

public class ExportGhidraCalls extends GhidraScript {
    private static Long target(PcodeOp op, Address base) {
        var address = op.getInput(0).getAddress();
        if (op.getOpcode() == PcodeOp.CALL && address.isMemoryAddress()) {
            return address.subtract(base);
        }
        return null;
    }

    private static boolean isCall(PcodeOp op) {
        return op != null && (op.getOpcode() == PcodeOp.CALL || op.getOpcode() == PcodeOp.CALLIND);
    }

    private static String tokenText(ClangNode node) {
        return node instanceof ClangToken token ? token.getText() : "";
    }

    private static String invocation(List<ClangNode> tokens, int start) {
        StringBuilder result = new StringBuilder(tokenText(tokens.get(start)));
        boolean open = false;
        int depth = 0;
        for (int i = start + 1; i < tokens.size(); i++) {
            String text = tokenText(tokens.get(i));
            if (!open && text.isBlank()) {
                continue;
            }
            if (!open && !text.equals("(")) {
                return "";
            }
            result.append(text);
            if (text.equals("(")) {
                open = true;
                depth++;
            } else if (text.equals(")") && --depth == 0) {
                return result.toString();
            }
        }
        return "";
    }

    // The optional probes run after decompilation. Only public PE entries,
    // user query addresses and literal search requests enter this process.
    private static class Plan {
        long[] asm;
        long rva, size;
        String[] words;
    }

    private void probes(Path work, String stem, long[] entries, Address base,
                        Map<String, Object> metrics, Gson json) throws Exception {
        Plan plan = json.fromJson(Files.readString(work.resolve(stem + ".probes.json")), Plan.class);
        var listing = currentProgram.getListing();
        var funcs = currentProgram.getFunctionManager();
        var refs = currentProgram.getReferenceManager();
        var memory = currentProgram.getMemory();
        List<long[]> lengths = new ArrayList<>(), edges = new ArrayList<>(), calls = new ArrayList<>();
        List<long[]> reverse = new ArrayList<>(), hits = new ArrayList<>();
        for (long pc : plan.asm) {
            var ins = listing.getInstructionAt(base.add(pc));
            if (ins != null) lengths.add(new long[] {pc, ins.getLength()});
        }
        for (long entry : entries) {
            monitor.checkCancelled();
            var func = funcs.getFunctionAt(base.add(entry));
            if (func == null) continue;
            var instructions = listing.getInstructions(func.getBody(), true);
            while (instructions.hasNext()) {
                var ins = instructions.next();
                var type = ins.getFlowType();
                if (!type.isCall() && !type.isJump()) continue;
                var src = ins.getAddress();
                if (type.isCall() && (ins.getLength() != 5 || (memory.getByte(ins.getAddress()) & 255) != 0xe8)) continue;
                for (var dest : ins.getFlows()) {
                    if (!dest.getAddressSpace().equals(base.getAddressSpace())) continue;
                    (type.isCall() ? calls : edges).add(
                        new long[] {entry, src.subtract(base), dest.subtract(base)});
                }
            }
        }
        for (long target : entries) {
            var it = refs.getReferencesTo(base.add(target));
            while (it.hasNext()) {
                var ref = it.next();
                if (!ref.getReferenceType().isCall()) continue;
                var ins = listing.getInstructionAt(ref.getFromAddress());
                if (ins != null && ins.getLength() == 5 && (memory.getByte(ins.getAddress()) & 255) == 0xe8)
                    reverse.add(new long[] {ins.getAddress().subtract(base), target});
            }
        }
        Address start = base.add(plan.rva);
        for (int i = 0; i < plan.words.length; i++) {
            int enc = 0;
            for (var encoding : List.of(StandardCharsets.US_ASCII, StandardCharsets.UTF_16LE)) {
                byte[] value = plan.words[i].getBytes(encoding);
                Address cursor = start, last = start.add(plan.size - 1);
                while (cursor.compareTo(last) <= 0) {
                    Address hit = memory.findBytes(cursor, last, value, null, true, monitor);
                    if (hit == null || hit.subtract(start) + value.length > plan.size) break;
                    hits.add(new long[] {i, enc, hit.subtract(start)});
                    cursor = hit.add(1);
                }
                enc++;
            }
        }
        metrics.put("asm", lengths);
        metrics.put("calls", calls);
        metrics.put("jumps", edges);
        metrics.put("xref", reverse);
        metrics.put("search", hits);
        metrics.put("version", Application.getApplicationVersion());
        Files.writeString(work.resolve(stem + ".ghidra.metrics.json"), json.toJson(metrics));
    }

    @Override
    public void run() throws Exception {
        Path work = Path.of(getScriptArgs()[0]);
        String stem = currentProgram.getName().replaceFirst("\\.dll$", "");
        Gson json = new Gson();
        Address base = currentProgram.getImageBase();
        var functions = currentProgram.getFunctionManager();
        var compiler = currentProgram.getCompilerSpec();
        println("Benchmark compiler profile " + compiler.getCompilerSpecID());
        var entries = json.fromJson(Files.readString(work.resolve(stem + ".entries")), long[].class);
        boolean measure = getScriptArgs().length > 1 && getScriptArgs()[1].equals("modules");
        Map<String, Object> metrics = new LinkedHashMap<>();
        List<long[]> reads = new ArrayList<>();
        DecompInterface decompiler = new DecompInterface();
        if (!decompiler.openProgram(currentProgram)) {
            throw new IllegalStateException(decompiler.getLastMessage());
        }
        Path temporary = work.resolve(stem + ".ghidra.tmp");
        try (BufferedWriter output = Files.newBufferedWriter(temporary, StandardCharsets.UTF_8)) {
            for (long entry : entries) {
                monitor.checkCancelled();
                long begin = System.nanoTime();
                var function = functions.getFunctionAt(base.add(entry));
                String state = "unidentified";
                String text = "";
                List<Object[]> calls = new ArrayList<>();
                List<Object[]> rendered = new ArrayList<>();
                if (function != null) {
                    var result = decompiler.decompileFunction(function, 35, monitor);
                    state = "failed";
                    if (result.decompileCompleted() && result.getHighFunction() != null
                            && result.getCCodeMarkup() != null) {
                        state = "ok";
                        text = result.getDecompiledFunction().getC();
                        if (measure) {
                            reads.add(new long[] {entry, System.nanoTime() - begin});
                            metrics.putIfAbsent("first_ms", System.currentTimeMillis());
                        }
                        var ops = result.getHighFunction().getPcodeOps();
                        while (ops.hasNext()) {
                            var op = ops.next();
                            if (isCall(op)) {
                                calls.add(new Object[] {op.getSeqnum().getTarget().subtract(base),
                                    target(op, base), op.getNumInputs() - 1});
                            }
                        }
                        List<ClangNode> tokens = new ArrayList<>();
                        result.getCCodeMarkup().flatten(tokens);
                        for (int i = 0; i < tokens.size(); i++) {
                            if (tokens.get(i) instanceof ClangFuncNameToken name) {
                                var op = name.getPcodeOp();
                                if (isCall(op)) {
                                    rendered.add(new Object[] {op.getSeqnum().getTarget().subtract(base),
                                        target(op, base), op.getNumInputs() - 1, invocation(tokens, i)});
                                }
                            }
                        }
                    } else {
                        text = result.getErrorMessage();
                    }
                }
                output.write(json.toJson(new Object[] {entry, state, calls, text, rendered}));
                output.newLine();
            }
        } finally {
            decompiler.dispose();
        }
        Files.move(temporary, work.resolve(stem + ".ghidra.jsonl"), StandardCopyOption.REPLACE_EXISTING);
        if (measure) {
            metrics.put("read_ns", reads);
            probes(work, stem, entries, base, metrics, json);
        }
    }
}
