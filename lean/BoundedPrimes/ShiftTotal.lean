import BoundedPrimes.AxisFunction

/-! Boundary terms for a shifted short sum. Only the binary exponential witness for the number of levels is needed. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


lemma tree_height_short (hn : Exponential n N) : Brief (n+1) := by
  apply brief_of_bound (X := 2*N) (d := 1)
  rw [pow_one,hn.succ.log_eq_of_exp]

lemma sum_endpoints (hn : Exponential n N) (df : DefinableBoundedFunction₁ f) :
    total n (fun j => f (j+1))+f 0 = total n f+f n := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have l := tree_height_short hn
  have h := l.mono (le_self_add : n ≤ n+1)
  have st := l.tot df
  have one (g : V → V) : Sums 1 g (g 0) := by
    have e := sum_single (f := g) zero_lt_one (fun i hi ne =>
      False.elim (ne (lt_one_iff_eq_zero.mp hi)))
    exact e
  have endpt := sum_append st (h.tot df) (one (fun i => f (n+i)))
  have shift : DefinableBoundedFunction₁ (fun j => f (j+1)) := by definability
  have t : Sums (1+n) f (total (n+1) f) := by rw [add_comm 1 n]; exact st
  have e := sum_append t (one f) ((h.tot shift).congr (g := fun j => f (1+j))
    (fun j _ => congrArg f (add_comm _ _)))
  rw [add_zero] at endpt
  rw [add_comm _ (f 0),← e,endpt]

lemma total_close (l : Brief n) (df : DefinableBoundedFunction₁ f)
    (dg : DefinableBoundedFunction₁ g) (point : ∀ i < n, ¬ Apart E (f i) (g i)) :
    ¬ Apart (n*E) (total n f) (total n g) := by
  have left := (l.tot df).mono ((l.tot dg).add (sum_constant n E))
    (fun i hi => le_of_not_gt fun e => point i hi (.inl e))
  have right := (l.tot dg).mono ((l.tot df).add (sum_constant n E))
    (fun i hi => le_of_not_gt fun e => point i hi (.inr e))
  exact fun bad => bad.elim left.not_gt right.not_gt

end FFL.FirstOrder.Arithmetic.BoundedPrimes
