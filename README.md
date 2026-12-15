![Mathematical Research · NeuronaBens](mathematical-research.png)

A collection of mathematical investigations. Each project brings together the question, the argument, the evidence and the problems that remain open.

## Indicios 02 · Where are the pieces?

**[Leer el ensayo visual en español · ¿Dónde están las piezas?](indicios-02/Indicios-02-Donde-estan-las-piezas.pdf)** &nbsp; · &nbsp; [Technical overview](indicios-02/) &nbsp; · &nbsp; [Proofs and checks](indicios-02/audit/VERIFICATION.md)

Imagine two independent lights. A panel shows the first light and whether the two lights disagree. A single snapshot looks exactly as random as before. But if each light independently flips with probability 10%, the second signal changes with probability 18%.

**Can the dynamics reveal the original components of a system, even after a reversible change of coordinates?**

Indicios 02 studies when a small loss of temporal information forces the new coordinates to stay close to the old ones, up to permutations and relabeling. The guarantee can hold for arbitrarily many components.

| Manuscript | Question | Read |
| --- | --- | --- |
| **A · Rigidity** | Which transition rules allow us to recover the original components? | [PDF](indicios-02/papers/A/main.pdf) · [TeX](indicios-02/papers/A/main.tex) |
| **B · Noise** | How does the best stability bound change as more noise is added? | [PDF](indicios-02/papers/B/main.pdf) · [TeX](indicios-02/papers/B/main.tex) |
| **C · The Boolean cube** | Can many independent outputs approach the sharp bound for one output? | [PDF](indicios-02/papers/C/main.pdf) · [TeX](indicios-02/papers/C/main.tex) |

**Still open.** The exact universal binary constant, whether a finite dimension attains it, and which permutations could be extremal.

### Check the arguments

Lean 4 verifies the original existence theorem and the obstruction from indistinguishable symbols. The broader sufficiency theorem and quantitative bounds use written proofs, with selected steps formalized. The [verification map](indicios-02/audit/VERIFICATION.md) distinguishes these from finite computations.

Run the standard-library checks from a local copy with Python 3.12.

~~~sh
cd indicios-02
python -B verify.py hashes
python -B verify.py quick
~~~

[Full reproduction instructions](indicios-02/README.md#reproduce-the-checks) · [Lean sources](indicios-02/lean/) · [Computational certificates](indicios-02/checks/) · [Questions for reviewers](indicios-02/audit/REVIEW.md)

These working drafts were developed with substantial AI assistance. They have undergone internal checks and are open to independent review. Corrections, counterexamples and references to prior work are welcome through [GitHub Issues](https://github.com/NeuronaBens/mathematical-research/issues).
