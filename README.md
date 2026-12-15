![Mathematical Research · NeuronaBens](mathematical-research.png)

A collection of mathematical investigations. Each project brings together the question, the argument, the evidence and the problems that remain open.

## Indicios 02 · Where are the pieces?

**Gabriel Eugenio De la Puente Bozzo** · [*Neurona bens*](https://github.com/NeuronaBens)

**[Leer el ensayo visual en español · ¿Dónde están las piezas?](product-chain-rigidity/donde-estan-las-piezas.pdf)** &nbsp; · &nbsp; [Technical overview](product-chain-rigidity/) &nbsp; · &nbsp; [Proofs and checks](product-chain-rigidity/audit/VERIFICATION.md)

Imagine two independent lights. A panel shows the first light and whether the two lights disagree. A single snapshot looks exactly as random as before. But if each light independently flips with probability 10%, the second signal changes with probability 18%.

**Can the dynamics reveal the original components of a system, even after a reversible change of coordinates?**

Indicios 02 studies when a small loss of temporal information forces the new coordinates to stay close to the old ones, up to permutations and relabeling. The guarantee can hold for arbitrarily many components.

| Manuscript | Question | Read |
| --- | --- | --- |
| **A · Rigidity** | Which transition rules allow us to recover the original components? | [PDF](product-chain-rigidity/papers/rigidity-of-product-markov-chains.pdf) · [TeX](product-chain-rigidity/papers/rigidity-of-product-markov-chains.tex) |
| **B · Noise** | How does the best stability bound change as more noise is added? | [PDF](product-chain-rigidity/papers/noise-stability-under-bijective-recoding.pdf) · [TeX](product-chain-rigidity/papers/noise-stability-under-bijective-recoding.tex) |
| **C · The Boolean cube** | Can many independent outputs approach the sharp bound for one output? | [PDF](product-chain-rigidity/papers/permutations-of-the-boolean-cube.pdf) · [TeX](product-chain-rigidity/papers/permutations-of-the-boolean-cube.tex) |

**Still open.** The exact universal binary constant, whether a finite dimension attains it, and which permutations could be extremal.

### Check the arguments

Lean 4 verifies the original existence theorem and the obstruction from indistinguishable symbols. The broader sufficiency theorem and quantitative bounds use written proofs, with selected steps formalized. The [verification map](product-chain-rigidity/audit/VERIFICATION.md) distinguishes these from finite computations.

Run the standard-library checks from a local copy with Python 3.12.

~~~sh
cd product-chain-rigidity
python -B verify.py hashes
python -B verify.py quick
~~~

[Full reproduction instructions](product-chain-rigidity/README.md#reproduce-the-checks) · [Lean sources](product-chain-rigidity/lean/) · [Computational certificates](product-chain-rigidity/checks/) · [Questions for reviewers](product-chain-rigidity/audit/REVIEW.md)

These working drafts were developed with substantial AI assistance. They have undergone internal checks and are open to independent review. Corrections, counterexamples and references to prior work are welcome through [GitHub Issues](https://github.com/NeuronaBens/mathematical-research/issues).
