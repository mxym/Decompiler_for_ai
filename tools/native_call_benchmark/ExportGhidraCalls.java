import com.google.gson.Gson;
import ghidra.app.decompiler.ClangFuncNameToken;
import ghidra.app.decompiler.ClangNode;
import ghidra.app.decompiler.ClangToken;
import ghidra.app.decompiler.DecompInterface;
import ghidra.app.script.GhidraScript;
import ghidra.program.model.address.Address;
import ghidra.program.model.pcode.PcodeOp;

import java.io.BufferedWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.util.ArrayList;
import java.util.List;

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
        DecompInterface decompiler = new DecompInterface();
        if (!decompiler.openProgram(currentProgram)) {
            throw new IllegalStateException(decompiler.getLastMessage());
        }
        Path temporary = work.resolve(stem + ".ghidra.tmp");
        try (BufferedWriter output = Files.newBufferedWriter(temporary, StandardCharsets.UTF_8)) {
            for (long entry : entries) {
                monitor.checkCancelled();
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
    }
}
