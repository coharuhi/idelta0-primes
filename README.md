# A proposed proof of unbounded primes in IΔ₀

> **Status: unverified research draft.** This repository contains a *proposed* proof of an open problem in bounded arithmetic. It has not been checked by an expert or verified in a proof assistant. Treat every claim as conjectural until independently confirmed.

## The claim

For each fixed bounded formula, IΔ₀ proves that it defines no injection [2X] → [X]. More precisely, for every fixed a, an injection [m] → [b] forces m ≤ (1 + H^(−a)) b, where H = ⌊log₂ X⌋. This is the weak pigeonhole principle for Δ₀-definable maps, open since Paris, Wilkie and Woods (1988).

Combined with Paris–Wilkie–Woods' reduction of a prime gap to a 9-to-8 compression, it would give

  IΔ₀ ⊢ ∀x ∃p > x Prime(p).

If the argument relativizes, as it appears to, it would also give polynomial-size bounded-depth Frege proofs of the weak pigeonhole principle, which is an open problem in proof complexity.

## Files

| File | Contents |
|---|---|
| `idelta0-primes-proof.pdf` / `.md` | Main draft (21 pages): the full proposed proof |
| `idelta0-depth-and-mixing.md` | Supplement: why the formula depth must grow with the accuracy (consistency with the Buresh-Oppenheim–Beame–Pitassi–Raz–Sabharwal lower bound), and a more explicit version of the walk induction in §§7–8 |
| `earlier-sieve-note/` | An earlier, superseded approach: a Brun-type sieve in IΔ₀ under a local power assumption, with finite computational checks |

## Outline of the argument

1. A prime gap gives a bounded-definable injection [9aH] → [8aH] (§1.2, after Paris–Wilkie–Woods).
2. **Update lemma (§4):** no bounded-definable decoder of b-bit descriptions is closed under one-word changes of its rows. Otherwise the descriptions would store transcripts and the Paris–Wilkie–Woods diagonal argument applies.
3. The missed update is a message that is hard for a fixed decoder. A Nisan–Wigderson generator together with local list decoding of Reed–Muller codes turns this into approximate averaging trees for every bounded predicate (§§5–6).
4. Mixing shifts (derandomized squaring, §8) and linear hashing (§9) turn the additive estimates into relative size estimates that are additive on disjoint unions.
5. Partitioning the domain by input intervals and by preimages of output intervals gives m ≲ b (§10).

## Known weak points

The draft itself flags §6.3 (order of definitions), §8.2 (expander coding bounds), §8.5 (induction on test descriptions) and §9.3 (existence of a successful hash level). The main remaining risk is the line-by-line formalization: the many claims that a formula is uniform and bounded, or that a sum is short.

## How this was produced

The drafts were written by an AI model (OpenAI GPT-6.3 Astra) over a long autonomous session, with review rounds by another AI model (Anthropic's Claude) relayed by the repository owner. No human expert has checked the argument yet.

## References

- J. B. Paris, A. J. Wilkie, A. R. Woods. *Provability of the pigeonhole principle and the existence of infinitely many primes.* JSL 53 (1988).
- A. Atserias. *Improved bounds on the weak pigeonhole principle and infinitely many primes from weaker axioms.* TCS 295 (2003).
- E. Jeřábek. *Approximate counting in bounded arithmetic.* JSL 72 (2007); *Approximate counting by hashing in bounded arithmetic.* JSL 74 (2009).
- J. Buresh-Oppenheim, P. Beame, T. Pitassi, R. Raz, A. Sabharwal. *Bounded-depth Frege lower bounds for weaker pigeonhole principles.* SICOMP 34 (2004).
