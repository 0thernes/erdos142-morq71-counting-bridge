# Every-N Container-Counting Bridge, Dyadic Defect Conservation, and Bad-Scale Barriers (Morris–Ortega–Rué Question 7.1)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Email:** `0_0@0thernes.art` · **GitHub:** [`https://github.com/0thernes`](https://github.com/0thernes)
- **Persistent Identifiers:** Zenodo DOI [`10.5281/zenodo.25246094`](https://doi.org/10.5281/zenodo.25246094) (Concept `10.5281/zenodo.25246093`) · SWHID `swh:1:snp:a00a3dfa5823176769a917209cb20c967b14c84f`
- **Epistemic Status:** Unrefereed research preprint and formalization; AI-assisted formalization and typesetting disclosed. Erdős Problem #142 and the unconditional every-$N$ case of Morris–Ortega–Rué Question 7.1 (`arXiv:2607.17746`) remain **open**.

## Repository Structure & Formal Scope

- `MORQ71CountingBridge.lean` — Core zero-Mathlib Lean `v4.35.0` formalization (bitmask soundness `maskFree_iff_KAPFree`, hereditary lower bound, multi-extremizer excess, finite container-cover ceiling, subadditivity, dyadic defect telescoping, uniform doubling defect caps, Multiplicative Bad-Scale Counting Theorem, scale-stability defect annihilation, and finite census $k=3, N=1..7$ & $k=4, N=1..6$).
- `Challenge.lean` — Self-contained zero-import Palomar Comparator statement file containing **5 `sorry` placeholders** defining the exact target signatures compared by `comparator.json`.
- `Solution.lean` — Proves all 5 targets from `Challenge.lean` with **zero `sorry`**, zero `admit`, zero `native_decide`, zero `bv_decide`, and zero custom axioms.
- `VerifyAxioms.lean` & `AXIOMS.txt` — Exact `#print axioms` audit of all 5 compared targets plus 7 core/census declarations:
  - `MORQ71.Palomar.target_hereditary_lower`: `[propext, Classical.choice, Quot.sound]`
  - `MORQ71.Palomar.target_dyadic_telescope`: `[propext, Quot.sound]` (choice-free)
  - `MORQ71.Palomar.target_bad_scale_barrier`: `[propext, Quot.sound]` (choice-free)
  - `MORQ71.Palomar.target_scale_stability_kills_defect`: `[propext, Quot.sound]` (choice-free)
  - `MORQ71.Palomar.target_container_coupling`: `[propext, Classical.choice, Quot.sound]`
- `paper/paper.tex`, `paper/paper.pdf`, `paper/arxiv_submission.tar.gz` — Companion 4-page AMS-LaTeX preprint.
- `verify_mor_q71.py` & `oracle_receipt.json` — Separate Python exact oracle (`python verify_mor_q71.py --controls`: $k=3, N=1..18$; $k=4, N=1..14$; 3/3 adversarial false controls rejected).

## Verification Boundary (Palomar vs. Separate Local Checks)

- **Recorded Palomar check:** Palomar Registry runs its own Comparator verification (`comparator.json` comparing `Challenge` against `Solution`) independently upon submission.
- **Separate author-reported local checks:** Outside Palomar, this repository was built in GitHub Actions (`verify.yml`: `lake build`, `VerifyAxioms.lean` with `-DwarningAsError=true`, `lake env leanchecker --fresh MORQ71CountingBridge`, `lake env leanchecker --fresh Solution`) and locally exported via `leanexport` to external checkers `con-leche`, `con-ron`, and `nanoda_bin` (alongside reference-toolchain checkers `leanchecker` and `leanchecker-paranoid`; see `audit_artifacts/six_kernel_report.json`; `lean4lean` was not run due to a Lean 4.35.0 `.olean` header mismatch).
- **Mathematical boundary:** Asymptotic Balogh–Morris–Samotij hypergraph container existence (used in log-density-1 bounds such as Yang, `arXiv:2611.39808`) is not formalized here; `target_container_coupling` takes any finite container cover explicitly as a hypothesis.
