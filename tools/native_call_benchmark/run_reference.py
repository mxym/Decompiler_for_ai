"""Run the reference decompilers on the stripped PE images."""

import argparse
import json
from pathlib import Path
import subprocess


def run_ida(executable, output, images, *, modules=False):
    script = Path(__file__).with_name("export_ida_calls.py").resolve()
    for image in images:
        database = output / (image.stem + ".i64")
        log = output / (image.stem + ".ida.log")
        if database.exists():
            raise FileExistsError(database)
        extra = " modules" if modules else ""
        command = [str(executable), "-A", "-c", f"-L{log}", f"-o{database}",
                   f'-S"{script}" "{output}" ms{extra}', str(image)]
        subprocess.run(command, check=True)
        check_records(output, image.stem, "ida")


def run_ghidra(executable, output, images, *, modules=False):
    scripts = Path(__file__).resolve().parent
    project = output / "ghidra"
    project.mkdir(exist_ok=True)
    if (project / "calls.gpr").exists():
        raise FileExistsError(project / "calls.gpr")
    log = output / "ghidra.log"
    command = [str(executable), str(project), "calls", "-import", *map(str, images),
               "-processor", "x86:LE:64:default", "-cspec", "windows",
               "-scriptPath", str(scripts), "-postScript", "ExportGhidraCalls.java", str(output),
               *(["modules"] if modules else []), "-analysisTimeoutPerFile", "300", "-log", str(log)]
    with (output / "ghidra.stdout.log").open("wb") as stdout:
        subprocess.run(command, check=True, stdout=stdout, stderr=subprocess.STDOUT)
    for image in images:
        check_records(output, image.stem, "ghidra")


def check_records(output, stem, tool):
    entries = json.loads((output / f"{stem}.entries").read_text(encoding="utf-8"))
    with (output / f"{stem}.{tool}.jsonl").open(encoding="utf-8") as handle:
        records = list(map(json.loads, handle))
    if [record[0] for record in records] != entries:
        raise RuntimeError(f"{stem} {tool} did not return every requested function")
    print(tool, stem, len(records), flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("tool", choices=("ida", "ghidra"))
    cli.add_argument("executable", type=Path)
    cli.add_argument("output", type=Path, help="Directory containing prepared .entries files")
    cli.add_argument("images", type=Path, nargs="+")
    args = cli.parse_args()
    run = run_ida if args.tool == "ida" else run_ghidra
    run(args.executable.resolve(strict=True), args.output.resolve(strict=True),
        [image.resolve(strict=True) for image in args.images])


if __name__ == "__main__":
    main()
