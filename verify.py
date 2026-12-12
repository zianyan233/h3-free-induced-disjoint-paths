#!/usr/bin/env python3
"""Offline clean replay. Needs Lean v4.33.1 and the Mathlib environment."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

if not __debug__ or sys.version_info < (3,10):
    raise SystemExit("Use Python >=3.10 without -O")
home=Path(__file__).resolve().parent
checks=home/"verification"
modules="H3Ports H3Shape H3Lock H3Tail H3Variable H3Rows H3Check".split()

def require(ok,msg):
    if not ok:
        raise SystemExit(msg)

def run(argv,cwd,env):
    p=subprocess.run(argv,cwd=cwd,env=env,capture_output=True,text=True)
    if p.returncode or p.stderr:
        raise SystemExit(p.stdout + p.stderr + "\nfailed: " + Path(argv[0]).name)
    return p.stdout

def lean_check():
    env=os.environ.copy()
    lean=shutil.which("lean")
    require(lean is not None, "Missing Lean on PATH")
    # Resolve relative LEAN_PATH entries before moving to an empty directory.
    path=[str(Path(s).resolve()) for s in env.get("LEAN_PATH","").split(os.pathsep) if s]
    require(path,"Run from within a Mathlib environment (see README)")
    require(set((home/'lean').glob('*.lean')) == {home/'lean'/(m+'.lean') for m in modules},
            "Unexpected or missing Lean module")
    allowed={"propext","Classical.choice","Quot.sound"}
    names=set()
    seen=set()
    with tempfile.TemporaryDirectory() as tmp:
        env["LEAN_PATH"]=os.pathsep.join([tmp]+path)
        toolchain=(home/"lean"/"lean-toolchain").read_text().strip()
        env["ELAN_TOOLCHAIN"]=toolchain
        ver=run([lean,"--version"],tmp,env)
        require("version 4.33.1," in ver,"Wrong Lean version: "+ver)
        print("Lean 4.33.1; clean local build; warnings are errors",flush=True)
        for module in modules+["Test"]:
            src=(checks if module=="Test" else home/"lean")/(module+".lean")
            data=src.read_text()
            require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|partial)\b",data),
                    "Disallowed token in "+src.name)
            expected=data.count("#print axioms ")
            require((expected>0)==(module=="Test"), "Unexpected probes: "+src.name)
            shutil.copyfile(src,Path(tmp)/src.name)
            out=run([lean,"-DwarningAsError=true","-o",module+".olean",src.name],tmp,env)
            got=0
            for line in out.splitlines():
                if not line.strip():
                    continue
                m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
                require(m is not None, "Unexpected Lean output: "+line)
                name=m.group(1)
                used={a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
                require(name not in names and used <= allowed, "Duplicate or invalid report: "+line)
                names.add(name)
                seen.update(used)
                got+=1
            require(got==expected,"Missing Lean reports: "+src.name)
            print(src.name, "OK", got, flush=True)
            if out.strip(): print(out.strip(),flush=True)
    declared={"H3."+n for m in modules for n in re.findall(r"^theorem (\S+)",(home/"lean"/(m+".lean")).read_text(),re.MULTILINE)}
    require(declared==names,"Missing theorem probes")
    require(seen==allowed, "Axiom audit mismatch")
    print(len(modules),"modules + Test;",len(names),"distinct reports;",
          "axioms:",", ".join(sorted(seen)),flush=True)

def python_check(name,expected,args=()):
    out=run([sys.executable,"-B",str(checks/name),*map(str,args)],checks,os.environ.copy())
    result=json.loads(out)
    ref=(checks/expected).read_bytes()
    require(result==json.loads(ref), "Python regression mismatch: "+name)
    print(name,"OK:",hashlib.sha256(ref).hexdigest(),flush=True)

if __name__=="__main__":
    lean_check()
    python_check("rail_audit.py","rail_audit.json")
    python_check("folded.py","folded.json")
    print("PASS")
