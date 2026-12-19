# Trees whose LL-domination game number equals their order (Problem 6.6 of Brešar et al.)

Zenodo (permanent record of the note): [doi.org/10.5281/zenodo.25424147](https://doi.org/10.5281/zenodo.25424147)

Note: [PDF](paper/Fong-Bresar-Problem-6.6.pdf). Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026.

**Source.** B. Brešar et al., *The variety of domination games*, arXiv:1807.02695, Problem 6.6.

`P032.main_theorem`: for a tree T on n ≥ 2 vertices, the LL-domination game number γ_LLg(T) equals n if and only if T is a subdivided double star, that is, obtained from an edge xy by attaching any number of leaves at each end (zero allowed) and subdividing every edge exactly once. This is a full characterization.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P032.lean` against a pinned Mathlib, confirms that it contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P032.main_theorem` uses only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proof with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/ll-domination-game-trees
cd ll-domination-game-trees
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorem is machine-checked.
