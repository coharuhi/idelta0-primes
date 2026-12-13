import BoundedPrimes.GapAssembly

/-! Bound the single error left by telescoping the reveal differences. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

noncomputable def residual (B E : V) := E*(4*B+10*E)

lemma positive_residual (x c z d B E : V) (hx : x ≤ B) (hd : d ≤ E) :
    4*posDot x c (z+d) z + 10*posNorm (z+d) z ≤
    4*negDot x c (z+d) z + 10*negNorm (z+d) z + residual B E := by
  have t : d*(4*x+10*d) ≤ E*(4*B+10*E) :=
    times_le hd (add_le_add (Arithmetic.mul_le_mul_left hx) (Arithmetic.mul_le_mul_left hd))
  have s := t.trans (le_self_add : _ ≤ E*(4*B+10*E) + 4*c*d)
  apply le_of_balance s
  unfold posDot negDot posNorm negNorm residual
  grind only

lemma signed_residual {x : V} (hx : x ≤ B) (hc : c ≤ B) (near : ¬ Apart E u v) :
    4*posDot x c u v + 10*posNorm u v ≤
    4*negDot x c u v + 10*negNorm u v + residual B E := by
  rcases le_total v u with h | h
  · have e := (add_comm v (u-v)).trans (sub_add_self_of_le h)
    have d : u-v ≤ E := (add_le_add_iff_left v).mp
      (e.le.trans (le_of_not_gt fun t => near (.inl t)))
    rw [← e]
    exact positive_residual _ _ _ _ _ _ hx d
  · have e := (add_comm u (v-u)).trans (sub_add_self_of_le h)
    have d : v-u ≤ E := (add_le_add_iff_left u).mp
      (e.le.trans (le_of_not_gt fun t => near (.inr t)))
    rw [← e]
    apply le_of_balance (positive_residual c x u (v-u) B E hc d)
    unfold posDot negDot posNorm negNorm
    grind only

lemma telescope_residual {x : V} (hx : x ≤ B) (hc : c ≤ B)
    (near : ¬ Apart E (u+c) (v+x)) :
    2*posNorm x c + (16*negDot x c u v + 4*posNorm x c + 10*posNorm u v) ≤
    2*negNorm x c + (16*posDot x c u v + 4*negNorm x c + 10*negNorm u v) + residual B E := by
  apply le_of_balance (signed_residual hx hc near)
  unfold posDot negDot posNorm negNorm
  grind only

theorem MeanLE.allowance {p' q' : V → V} (d : MeanLE n N w a p q) (e : V)
    (close : ∀ y < N, p' y + q y ≤ q' y + p y + e) :
    MeanLE n N w (a+w*e) p' q' := by
  have t : MeanLE n N w (w*e) (fun _ => e) (fun _ => 0) := by
    refine ⟨_,w*e,_,_,_,_,constant_tree n N (w*e),constant_tree n N 0,?_,?_,?_⟩ <;> simp
  apply (d.add t).weaken
  intro y hy
  rw [add_zero,← add_assoc]
  exact close y hy

end FFL.FirstOrder.Arithmetic.BoundedPrimes
