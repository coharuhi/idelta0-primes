# A proposed proof of unbounded primes in IΔ₀

> **Status: research draft with a claimed complete Lean formalization.** The Lean project in [`lean/`](lean/) states the main results in Foundation's first-order arithmetic (`𝗜𝚫₀ ⊢ ∀x ∃p (x < p ∧ Prime p)` and the weak pigeonhole schema), and the authors report that it builds with no `sorry` and only Lean's standard axioms. The [Lean check](../../actions/workflows/lean.yml) workflow rebuilds it from source on every push and audits the axioms of the principal theorems. No human expert has reviewed the argument or confirmed that the formal statements match the intended mathematics. Treat the result as unconfirmed until that happens.

## The claim

For each fixed bounded formula, IΔ₀ proves that it defines no injection [2X] → [X]. More precisely, for every fixed a, an injection [m] → [b] forces m ≤ (1 + H^(−a)) b, where H = ⌊log₂ X⌋. This is the weak pigeonhole principle for Δ₀-definable maps, open since Paris, Wilkie and Woods (1988).

Combined with Paris–Wilkie–Woods' reduction of a prime gap to a 9-to-8 compression, it would give

  IΔ₀ ⊢ ∀x ∃p > x Prime(p).

If the argument relativizes, as it appears to, it would also give polynomial-size bounded-depth Frege proofs of the weak pigeonhole principle, which is an open problem in proof complexity.

## Files

| File | Contents |
|---|---|
| `idelta0-primes-simplified.md` | **Current version** (revision 15). Proof of the weak pigeonhole bound and the prime theorem, with a final section mapping each statement to its Lean declaration |
| `lean/` | Lean 4 formalization on top of [Foundation](https://github.com/FormalizedFormalLogic/Foundation) (pinned commit). Principal theorems: `unbounded_primes_idelta0`, `primes_expanded`, `prime_bound_idelta0`, `pigeon_idelta0`, `double_pigeonhole_idelta0`. `lean/CI/MainAxioms.lean` prints their statements and axioms |
| `idelta0-primes-simplified.pdf` | PDF of an earlier revision of the simplified proof (15 pages), kept for reference |
| `idelta0-primes-proof.pdf` / `.md` | Earlier, longer version (21 pages): relative estimates by hashing, a zig-zag expander and derandomized squaring |
| `idelta0-depth-and-mixing.md` | Supplement to the earlier version: why the formula depth must grow with the accuracy (consistency with the Buresh-Oppenheim–Beame–Pitassi–Raz–Sabharwal lower bound), and a more explicit walk induction |
| `earlier-sieve-note/` | A superseded approach: a Brun-type sieve in IΔ₀ under a local power assumption, with finite computational checks |

## Outline of the argument (current version)

1. A prime gap gives a bounded-definable injection [9aH] → [8aH] (§1.2, after Paris–Wilkie–Woods).
2. **Update lemma (§4):** no bounded-definable decoder of b-bit descriptions is closed under one-word changes of its rows. Otherwise the descriptions would store transcripts and the Paris–Wilkie–Woods diagonal argument applies.
3. The missed update is a message that is hard for a fixed decoder. A Nisan–Wigderson generator together with local list decoding of Reed–Muller codes turns this into approximate averaging trees for every bounded predicate (§§5–6).
4. A lazy walk on pairs of binary words using four XOR shears and four bit flips has a spectral gap bounded below uniformly in the word length (§7). Pairwise independent walks give projections that discard one block of bits at a time while keeping sparse sets nearly intact (§8).
5. An induction on intervals of the target shows that the projected preimage of an interval of length at most q^j has density at most about |I|/(Dq^j). At the root the projection is the identity, which gives m ≲ b (§9).

## Known weak points

Everything after §6 assumes the uniform averaging-tree lemma (9). The draft singles out the order of definitions in §6.3 (the decoder must be fixed before the message is chosen), the sign cancellations in (12), and the bounded evaluation of long compositions of projections in (15). The main remaining risk is the line-by-line formalization: the many claims that a formula is uniform and bounded, or that a sum is short. As a numerical sanity check, the exact spectral gap of the eight-move walk was computed for word lengths 2 to 10. It decreases from 0.25 to about 0.064, staying well above the 1/128 required by (12).

## How this was produced

The drafts were written by an AI model (OpenAI GPT-6.3 Astra) over a long autonomous session, with review rounds by another AI model (Anthropic's Claude) relayed by the repository owner. No human expert has checked the argument yet.

## References

- J. B. Paris, A. J. Wilkie, A. R. Woods. *Provability of the pigeonhole principle and the existence of infinitely many primes.* JSL 53 (1988).
- A. Atserias. *Improved bounds on the weak pigeonhole principle and infinitely many primes from weaker axioms.* TCS 295 (2003).
- E. Jeřábek. *Approximate counting in bounded arithmetic.* JSL 72 (2007); *Approximate counting by hashing in bounded arithmetic.* JSL 74 (2009).
- J. Buresh-Oppenheim, P. Beame, T. Pitassi, R. Raz, A. Sabharwal. *Bounded-depth Frege lower bounds for weaker pigeonhole principles.* SICOMP 34 (2004).
