import BoundedPrimes.VarianceRows

/-! Use the same variance estimates at adjacent times, charging endpoint propagation at their actual precision. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}


variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

noncomputable def walkLoss (l b D W E : V) :=
  varianceLoss (2*l) (8*b^2*D) (stepFee l b D W E)

structure WalkRows (L n N b d e D W : V) (P : V → V → V)
    (H A₁ A₂ : V → V → V → V) : Prop where
  means : GridFamily P (L+1) n N b d e H
  plus : GridFamily (varianceP n (e*d) P H) (L+1) n N (8*(e*d*b)^2) D W A₁
  minus : GridFamily (varianceN n (e*d) P H) (L+1) n N (8*(e*d*b)^2) D W A₂

lemma WalkRows.root_bound (h : WalkRows L n N b d e D W P H A₁ A₂)
    (hn : Exponential n N) (hi : i ≤ L) :
    varRoot n A₁ A₂ i ≤ W*D*(8*(e*d*b)^2) :=
  (sub_le_self _ _).trans ((h.plus.2 i (lt_succ_iff_le.mpr hi)).2.2 _ le_rfl _ hn.range_pos)

theorem WalkRows.contract (h : WalkRows L (2*l) N b d e D W P H A₁ A₂)
    (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2*l) N R D W) (short : Brief (e*d*b))
    (space : payBound (2*l*(e*d*b))*(2*l+1) ≤ R)
    (sh : ShiftFamily l N T) (hi : i < L)
    (step : LazyStep N T (flipAt hn) (P i) (P (i+1))) :
    512*varRoot (2*l) A₁ A₂ (i+1) ≤
      510*varRoot (2*l) A₁ A₂ i + walkLoss l (e*d*b) D W (b*d) := by
  have t := lt_succ_iff_le.mpr hi.le
  have u := lt_succ_iff_le.mpr (succ_le_iff_lt.mpr hi)
  obtain ⟨p,s,c⟩ := h.means.2 i t
  obtain ⟨q,_,k⟩ := h.means.2 (i+1) u
  have law := lazy_contraction hn hl fam p s short c q (k _ le_rfl _ hn.range_pos)
    space sh (step.scale (e*d))
  exact variance_step hn (p := varianceP (2*l) (e*d) P H (i+1))
    (q := varianceN (2*l) (e*d) P H (i+1))
    (h := varianceP (2*l) (e*d) P H i)
    (k := varianceN (2*l) (e*d) P H i) law
    (h.plus.2 _ u).1 (h.minus.2 _ u).1 (h.plus.2 _ t).1 (h.minus.2 _ t).1

theorem WalkRows.decay (h : WalkRows L (2*l) N b d e D W P H A₁ A₂)
    (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2*l) N R D W) (short : Brief (e*d*b))
    (space : payBound (2*l*(e*d*b))*(2*l+1) ≤ R)
    (sh : ShiftFamily l N T) (step : ∀ i < L, LazyStep N T (flipAt hn) (P i) (P (i+1)))
    (fit : 256*J ≤ L) (power : Exponential J K) :
    K*varRoot (2*l) A₁ A₂ (256*J) ≤ W*D*(8*(e*d*b)^2) + K*walkLoss l (e*d*b) D W (b*d) :=
  (dyadic_decay (varRoot_graph h.plus.1 h.minus.1 _)
    (fun i hi => h.contract hn hl fam short space sh hi (step i hi)) fit power).trans
    (add_le_add_left (h.root_bound hn (Arithmetic.zero_le _)) _)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
