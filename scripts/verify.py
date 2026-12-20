"""Rebuild Boyd from sources, inspect all declarations and replay the compiled modules."""

from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# Scan comments as well as commands. Reject all variants of placeholder
# identifiers and commands that could extend or bypass the trusted kernel.
FORBIDDEN = re.compile(
    r"\b(?:sorr\w*|admit\w*|axiom|opaque|unsafe|native_decide|extern|implemented_by|"
    r"run_tac|run_elab|run_cmd|setEnv|addDecl|elab|initialize|macro_rules|skipKernelTC|"
    r"trustCompiler|ofReduceBool|ofReduceNat)\b",
    re.IGNORECASE,
)
IMPORT = re.compile(r"^(?:public )?import (\S+)$", re.MULTILINE)
# The comparison targets are elaborated in a separate Mathlib-only environment.
SPECIFICATION = """\
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.Topology.DerivedSet

open scoped Polynomial
namespace BoydAudit

def expected : Prop :=
  IsLeast (derivedSet {r : ℝ | ∃ p : ℤ[X],
    (Irreducible p ∧ p.coeff 0 ≠ 0 ∧ p.reverse ≠ p ∧ p.reverse ≠ -p) ∧
    (p.map (Int.castRingHom ℂ)).mahlerMeasure = r})
    (Real.exp (Real.circleAverage (fun z : ℂ =>
      Real.circleAverage (fun w : ℂ => Real.log ‖1 + z + w‖) 0 1) 0 1))

def accumulation (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : ℤ[X],
    Irreducible p ∧ p.eval 0 ≠ 0 ∧
    (∃ i ≤ p.natDegree, p.coeff (p.natDegree - i) ≠ p.coeff i) ∧
    (∃ j ≤ p.natDegree, p.coeff (p.natDegree - j) ≠ -p.coeff j) ∧
    let f := p.map (Int.castRingHom ℂ)
    let value := ‖f.leadingCoeff‖ * (f.roots.map (fun a => max 1 ‖a‖)).prod
    0 < |value - x| ∧ |value - x| < ε

def byCoefficients : Prop :=
  let tau := 2 * Real.pi
  let r := Real.exp (tau⁻¹ * ∫ u in (0 : ℝ)..tau, tau⁻¹ * ∫ v in (0 : ℝ)..tau,
    Real.log ‖1 + Complex.exp (u * Complex.I) + Complex.exp (v * Complex.I)‖)
  accumulation r ∧ ∀ x : ℝ, accumulation x → r ≤ x

end BoydAudit
"""
AUDIT = """\
import Lean
import Boyd.AuditTarget
import Boyd

example : BoydAudit.expected := FirstLimit.first_limit
example : BoydAudit.byCoefficients := FirstLimit.irreducible_boyd

#check FirstLimit.statement_check
open Polynomial in
example : FirstLimit.spectrum = {x : ℝ | ∃ P : Polynomial ℤ,
    Irreducible P ∧ P.coeff 0 ≠ 0 ∧ P.reverse ≠ P ∧ P.reverse ≠ -P ∧
      (P.map (Int.castRingHom ℂ)).mahlerMeasure = x} := by
  ext x
  simp only [FirstLimit.spectrum, FirstLimit.eligible, FirstLimit.M, Set.mem_ofPred_eq]
  tauto

example : FirstLimit.rho = Real.exp (Real.circleAverage (fun x : ℂ =>
    Real.circleAverage (fun y : ℂ => Real.log ‖1 + x + y‖) 0 1) 0 1) := rfl

#print axioms Manuscript.D23.sparse
#print axioms Manuscript.D26.boyd_lawton
#print axioms Manuscript.D26.dobrowolski_lower_bound
#print axioms Manuscript.D26.finite_relations_for_bivariate_resultant
#print axioms Manuscript.D26.bounded_exponent_of_height_degree
#print axioms Manuscript.D26.finrank_le_bivariate_bezout_off_common_components
#print axioms Manuscript.D26.planePolynomial_zero_iff
#print axioms Manuscript.D26.finite_perpendicular_relations
#print axioms Manuscript.D26.exponent_difference_mul_height_le
#print axioms Manuscript.D26.height_bound_or_translated_common_zeros
#print axioms Manuscript.D26.large_exponent_section_or_translate
#print axioms Manuscript.D26.coprime_equations_of_slices
#print axioms Manuscript.D26.finite_relations_of_common_translate
#print axioms Manuscript.D26.section_outside_translates
#print axioms Manuscript.D26.number_field_of_specialization
#print axioms Manuscript.D26.pairRelations_of_primitive
#print axioms Manuscript.D26.pairRelations_zero
#print axioms Manuscript.D26.pairRelations_one
#print axioms Manuscript.D26.pairRelations_two
#print axioms Manuscript.D26.finite_relations_of_common_curve_relations
#print axioms FirstLimit.eligible_toLaurent_relPrime
#print axioms FirstLimit.Sparse.specialize_reduced_forms
#print axioms FirstLimit.Sparse.primitive_common_factor
#print axioms FirstLimit.Sparse.specialization_log_measure
#print axioms FirstLimit.Sparse.specialization_measure_limit
#print axioms FirstLimit.Sparse.ordinary_sparse_quotient
#print axioms FirstLimit.Sparse.bounded_words_subsequence
#print axioms Manuscript.D26.small_rank_eventually_constant
#print axioms FirstLimit.multivariate_lower_bound

#check Manuscript.D26.finite_relation_bound
#print axioms FirstLimit.torsion_specialization_of_finite_relations
#print axioms FirstLimit.lower_bound_of_torsion_specialization

open Polynomial Real
open scoped Polynomial
#check FirstLimit.first_limit
example : FirstLimit.FirstLimitStatement := FirstLimit.first_limit
#print axioms Manuscript.D26.ax_theorem_powerSeries
#print axioms Manuscript.D26.common_curve_relations
#print axioms Manuscript.D26.finite_relation_bound
#print axioms FirstLimit.rho_mem_derivedSet
#print axioms FirstLimit.rho_le_of_mem_derivedSet
#print axioms FirstLimit.first_limit
#print axioms FirstLimit.first_limit_by_roots
#check FirstLimit.irreducible_boyd
#print axioms FirstLimit.irreducible_boyd
#print axioms FirstLimit.inner_integrable
#print axioms FirstLimit.outer_integrable
#print axioms Manuscript.D26.section_arc_of_component
#print axioms Manuscript.D26.finite_relations_for_section_arcs
#print axioms Manuscript.D26.rosenlicht_exact_log
#print axioms Manuscript.D26.trdeg_le_of_vanish_coprime
#print axioms Manuscript.D26.generic_plane_point
#print axioms Manuscript.D26.translate_of_constant_slope
#print axioms Manuscript.D26.section_arc_sequence

example : FirstLimit.clusterByRoots FirstLimit.rho ∧
    ∀ x : ℝ, FirstLimit.clusterByRoots x → FirstLimit.rho ≤ x :=
  FirstLimit.first_limit_by_roots

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules : List Name := [MODULE_LIST]
  for mod in modules do
    unless env.header.moduleNames.contains mod do
      throwError "Module missing from the root import {mod}"
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    if (env.getModuleIdxFor? name).any (fun i => modules.contains env.header.moduleNames[i]!)
    then names.push name
    else names
  if declarations.isEmpty then
    throwError "No project declarations found"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in declarations do
    match env.find? decl with
    | some (.axiomInfo _) => throwError "Project axiom {decl}"
    | none => throwError "Missing declaration {decl}"
    | _ => pure ()
    let found ← Lean.collectAxioms decl
    for ax in found do
      unless allowed.contains ax do
        throwError "Unexpected dependency {ax} in {decl}"
  logInfo m!"Standard axiom whitelist checked for {declarations.size} declarations."
"""


def source_path(module):
    return Path(*module.split(".")).with_suffix(".lean")


def files_in_order():
    """Resolve the complete project import graph, rejecting orphan files."""
    folders = [d for d in ROOT.iterdir() if d.is_dir() and d.name not in {".git", ".lake"}]
    files = list(ROOT.glob("*.lean"))
    for folder in folders:
        files.extend(folder.rglob("*.lean"))
    sources = {".".join(p.relative_to(ROOT).with_suffix("").parts): p.read_bytes()
               for p in files}
    visiting = set()
    order = []

    def visit(module):
        if module in order:
            return
        if module in visiting:
            raise SystemExit(f"Cyclic import at {module}")
        if module not in sources:
            raise SystemExit(f"Unexpected import {module}")
        visiting.add(module)
        source = sources[module].decode("utf-8-sig")
        match = FORBIDDEN.search(source)
        if match:
            raise SystemExit(f"Forbidden token {match.group()} in {module}")
        for dependency in IMPORT.findall(source):
            if not dependency.startswith("Mathlib."):
                visit(dependency)
        visiting.remove(module)
        order.append(module)

    visit("Boyd")
    extra = set(sources) - set(order)
    if extra:
        raise SystemExit(f"Modules outside the Boyd import graph: {sorted(extra)}")
    return {name: sources[name] for name in order}


def check_sources():
    lock = json.loads((ROOT / "verification/sources.json").read_text(encoding="utf-8-sig"))
    for name, expected in lock.items():
        path = ROOT / "manuscript/en" / name
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Manuscript changed: {name}")
    print(f"Checked manuscript hashes for {len(lock)} files.")
    sources = files_in_order()
    print(f"Source scan passed for {len(sources)} Lean files.")
    return sources


def check():
    sources = check_sources()
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = ROOT / manifest["packagesDir"]
    # A Lake workspace may already share a local checkout of the pinned
    # dependencies. Apply the same revision check to those directories.
    overrides = ROOT / ".lake/package-overrides.json"
    local = {}
    if overrides.is_file():
        entries = json.loads(overrides.read_text(encoding="utf-8"))["packages"]
        local = {p["name"]: ROOT / p["dir"] for p in entries if p["type"] == "path"}
    libraries = []
    # Only dependencies and the toolchain are admitted to the search path.
    # In particular the project's own .lake/build is never used here.
    for pkg in manifest["packages"]:
        package = local.get(pkg["name"], packages / pkg["name"]).resolve()
        if not package.is_dir():
            raise SystemExit("Fetch dependencies first with lake exe cache get.")
        rev = subprocess.check_output(
            ["git", "-C", str(package), "rev-parse", "HEAD"], text=True
        ).strip()
        if rev != pkg["rev"]:
            raise SystemExit(f"Revision mismatch for {pkg['name']}: {rev}")
        if subprocess.run(["git", "-C", str(package), "diff", "--quiet", "HEAD", "--"]).returncode:
            raise SystemExit(f"Cannot confirm a clean checkout for {pkg['name']}")
        libraries.append((package / ".lake/build/lib/lean").resolve())
        if pkg["name"] == "mathlib":
            print(f"Mathlib {rev}")
    print(f"Checked {len(libraries)} package revisions.")

    prefix = subprocess.check_output(
        ["lean", "--print-prefix"], cwd=ROOT, text=True, encoding="utf-8"
    ).strip()
    sysroot = Path(prefix).resolve()
    pin = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    suffix = ".exe" if os.name == "nt" else ""
    with tempfile.TemporaryDirectory(prefix="boyd-verification-") as tmp:
        root = Path(tmp)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [root, *libraries, sysroot / "lib/lean"]))
        env["PATH"] = str(sysroot / "bin") + os.pathsep + env["PATH"]
        env["LEAN_NUM_THREADS"] = "3"

        def run(tool, *args):
            result = subprocess.run(
                [str(sysroot / "bin" / (tool + suffix)), *args],
                cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                encoding="utf-8", errors="replace",
            )
            if result.returncode or "warning:" in result.stdout or "error:" in result.stdout:
                raise SystemExit(result.stdout or f"{tool} exited with {result.returncode}")
            return result.stdout

        def compile_source(module, data):
            src = source_path(module)
            (root / src).parent.mkdir(parents=True, exist_ok=True)
            (root / src).write_bytes(data)
            return run("lean", "-j3", "-DwarningAsError=true", "-o",
                       str(src.with_suffix(".olean")), str(src))

        version = run("lean", "--version").strip()
        if f"version {pin}," not in version:
            raise SystemExit(f"Unexpected Lean version: {version}")
        print(version, flush=True)
        compile_source("Boyd.AuditTarget", SPECIFICATION.encode("utf-8"))
        print("Elaborated both statements using Mathlib alone.")
        for module, data in sources.items():
            compile_source(module, data)
            digest = hashlib.sha256(data).hexdigest()
            print(f"Built {module} {digest}", flush=True)

        # The audit module is generated only after all proof files have
        # compiled. No mathematical declaration can depend on its commands.
        names = ", ".join("`" + name for name in sources)
        audit = AUDIT.replace("MODULE_LIST", names).encode("utf-8")
        audit_output = compile_source("Boyd.Audit", audit)
        if "Standard axiom whitelist checked" not in audit_output:
            raise SystemExit("Missing declaration audit")
        print("Both theorem types match the independent statements by definitional equality.")
        print(audit_output, end="", flush=True)

        # Use the stock Lean checker. A single worker bounds peak memory.
        env["LEAN_NUM_THREADS"] = "1"
        replay = run("leanchecker", "-v", "Boyd")
        replayed = [line.removeprefix("replaying ") for line in replay.splitlines()
                    if line.startswith("replaying ")]
        if Counter(replayed) != Counter([*sources, "Boyd.AuditTarget", "Boyd.Audit"]):
            raise SystemExit(replay or "Incomplete kernel replay")
        for name in sorted(replayed):
            print(f"Replayed {name}")
        print(f"Kernel replay passed for all {len(sources)} project modules and both audit modules.")
        print("Verified the unconditional theorem, root-product form and explicit statement.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    check()
