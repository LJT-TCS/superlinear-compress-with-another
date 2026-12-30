"""Build the whole proof, check the exact negated target and corank-one theorems/axioms, and replay the kernel."""
from pathlib import Path
import argparse, hashlib, json, re, subprocess

ROOT = Path(__file__).resolve().parents[1]

FORBIDDEN_TOKENS = ("sorry", "sorryAx", "admit", "native_decide", "unsafe ")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--skip-replay", action="store_true")
    parser.add_argument("--no-fresh", action="store_true", help="Run leanchecker without --fresh Init/Std replay")
    args = parser.parse_args()

    spec = json.loads((ROOT / "proof-manifest.json").read_text(encoding="utf-8"))
    out = ROOT / "verification"
    out.mkdir(exist_ok=True)

    lean_paths = [ROOT / "Research.lean", *sorted((ROOT / "Research").rglob("*.lean"))]
    source_hashes = {
        p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in lean_paths
    }
    assert source_hashes == spec["source_sha256"], "Source hash mismatch against proof-manifest.json"

    for p in lean_paths:
        txt = p.read_text(encoding="utf-8")
        assert not re.search(r"^\s*import\s+Mathlib\b", txt, re.M), f"Mathlib import in {p}"
        assert not re.search(r"^\s*axiom\s+", txt, re.M), f"Custom axiom in {p}"
        for tok in ("sorry", "sorryAx", "native_decide"):
            assert not re.search(r"\b" + tok + r"\b", txt), f"Forbidden token {tok} in {p}"

    extra = [
        "Research.M_d_star_stronglyConnected",
        "Research.M_d_star_synchronizing",
        "Research.Psi_inv_step",
        "Research.not_mergesWithAnother_P_lt_muP",
        "Research.trimmed_funnel_finite_d_domination",
        "Research.maxCorankOne_image_word_ge",
        "Research.A0245_Epoch9TabuCountermodels61To70.maxCorankOne_cwa_quarter_square",
        "Research.A0245_Epoch9TabuCountermodels61To70.corankOne_cwa_quarter_square",
        "Research.A0245_Epoch9TabuCountermodels61To70.tabu70_two_scale_clock_linear_collapse",
        "Research.A0245_Epoch9TabuCountermodels61To70.epoch9_master_settlement",
    ]

    steps = []
    def run(command, name):
        p = subprocess.run(command, cwd=ROOT, text=True, encoding="utf-8", errors="replace", capture_output=True)
        (out / name).write_text(p.stdout + p.stderr, encoding="utf-8")
        steps.append({"command": command, "exit_code": p.returncode, "log": name})
        if p.returncode:
            raise RuntimeError(f"{command} failed; see verification/{name}")
        return p.stdout + p.stderr

    run(["lake", "build"], "build.log")

    audit = out / "ExactTarget.lean"
    lines = [
        "import Research",
        "import Lean",
        "set_option autoImplicit false",
        f"example : ¬ _root_.Research.Question := _root_.{spec['declaration']}",
        "example : ¬ _root_.Research.LinearCompressWithAnotherConjecture := fun h =>",
        f"  _root_.{spec['declaration']} (_root_.Research.question_iff_source_statement.mpr h)",
        "example (n k : Nat) (hn : 2 ≤ n) (M : Research.Automaton n k)",
        "    (hsc : Research.StronglyConnected M) (hsync : Research.Synchronizing M)",
        "    (hcor : Research.CorankOneLetters M) (q : Fin n) :",
        "    ∃ w : List (Fin k), w.length ≤ (n * n) / 4 ∧ Research.MergesWithAnother M q w :=",
        f"  _root_.{spec['corank_one_declaration']} hn M hsc hsync hcor q",
        "run_elab do",
        f"  for nm in [`{spec['declaration']}, `{spec['corank_one_declaration']}, `{spec['max_corank_one_declaration']}] do",
        "    match ← Lean.getConstInfo nm with",
        "    | .thmInfo _ => pure ()",
        '    | _ => throwError "Expected a theorem declaration"',
        f"#print axioms {spec['declaration']}",
    ]
    for name in extra:
        lines.append(f"#check {name}")
        lines.append(f"#print axioms {name}")
    audit.write_text("\n".join(lines) + "\n", encoding="utf-8")

    text = run(["lake", "env", "lean", "verification/ExactTarget.lean"], "exact-target.log")
    groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text, re.S)
    axioms = {x.strip() for g in groups for x in g.split(",") if x.strip()}
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in [spec["declaration"], *extra]:
        assert re.search("'" + re.escape(name) + r"'\s+(?:depends on axioms:|does not depend on any axioms)", text), name
    assert axioms <= allowed, f"Unexpected axioms: {axioms - allowed}"
    assert "declaration uses 'sorry'" not in text

    if not args.skip_replay:
        cmd = ["lake", "env", "leanchecker"]
        if not args.no_fresh:
            cmd.append("--fresh")
        cmd.extend(["--verbose", "Research"])
        run(cmd, "kernel-replay.log")

    result = {
        "accepted": True,
        "exact_target": "Research.Question",
        "target_resolution": "negated",
        "declaration": spec["declaration"],
        "corank_one_declaration": spec["corank_one_declaration"],
        "max_corank_one_declaration": spec["max_corank_one_declaration"],
        "theorem_declarations_checked": True,
        "axioms": sorted(axioms),
        "allowed_axioms": sorted(allowed),
        "fresh_kernel_replay": (not args.skip_replay) and (not args.no_fresh),
        "kernel_replay_executed": not args.skip_replay,
        "lean_module_count": len(lean_paths),
        "source_sha256": source_hashes,
        "steps": steps,
    }
    (out / "result.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print("Verification passed:", json.dumps({k: result[k] for k in ("accepted", "declaration", "axioms", "lean_module_count")}))

if __name__ == "__main__":
    main()
