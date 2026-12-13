import BoundedPrimes.WalkRate
import BoundedPrimes.MeanDrift

/-! Full variance decay for any uniformly bounded-definable sequence satisfying the exact lazy-step equations. No oracle for the means is assumed. -/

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

lemma var_short (h : Brief b) : Brief (8*b^2) := by
  have t : Brief (8 : V) := by simpa only [Nat.cast_ofNat] using standard_brief (V := V) 8
  rw [sq]
  exact t.mul (h.mul h)

theorem walk_counting (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (power : Exponential J K) (hk : Brief K) (small : Brief b) (fit : 256*J ≤ L) :
    ∃ (T : V → V → V) (d e D W : V), ShiftFamily l N T ∧
      0 < d ∧ 0 < e ∧ 0 < D ∧ 0 < W ∧ Brief d ∧ Brief e ∧ Brief D ∧ Brief W ∧
      walkPrecision (2*l) K ≤ e ∧ walkPrecision (2*l) K ≤ W ∧
      ∀ P : V → V → V, DefinableBoundedFunction₂ P →
      (∀ i < L+1, ∀ y < N, P i y ≤ b) →
      (∀ i < L, LazyStep N T (flipAt hn) (P i) (P (i+1))) →
      ∃ H A₁ A₂, WalkRows L (2*l) N b d e D W P H A₁ A₂ ∧
        DefinableBoundedFunction₁ (varRoot (2*l) A₁ A₂) ∧
        (∀ j ≤ L, ¬ Apart (j*(2*l*(2*l+3)*(b*d))) (H 0 (2*l) 0) (H j (2*l) 0)) ∧
        K*varRoot (2*l) A₁ A₂ (256*J) ≤ 9*(e*d*b)^2*(W*D) := by
  obtain ⟨T,sh⟩ := shift_family hn
  have prec := walk_precision_short hn hk
  obtain ⟨d,e,hd,he,ld,le,ae,base⟩ := arbitrary_supply hn prec (b*(L+1)+b*(2*l+1))
  let B := e*d*b
  have sb : Brief B := (le.mul ld).mul small
  have be : walkPrecision (2*l) K * (b*d) ≤ B :=
    (Arithmetic.mul_le_mul_right ae :
      walkPrecision (2*l) K * (b*d) ≤ e*(b*d)).trans_eq (by unfold B; ac_rfl)
  let R := payBound (2*l*B)*(2*l+1)+8*B^2*(L+1)
  obtain ⟨D,W,hD,hW,lD,lW,aw,fam⟩ := arbitrary_supply hn prec R
  refine ⟨T,d,e,D,W,sh,hd,he,hD,hW,ld,le,lD,lW,ae,aw,?_⟩
  intro P dp cap step
  obtain ⟨H,tree⟩ := base.grid small le_self_add dp cap
  obtain ⟨A₁,A₂,a₁,a₂⟩ := variance_rows hn fam dp cap tree (var_short sb) le_add_self
  have rows : WalkRows L (2*l) N b d e D W P H A₁ A₂ := ⟨tree,a₁,a₂⟩
  refine ⟨H,A₁,A₂,rows,varRoot_graph a₁.1 a₂.1 _,
    fun _ hj => mean_drift hn hl base small le_add_self sh dp cap step tree hj,?_⟩
  exact (rows.decay hn hl fam sb le_self_add sh step fit power).trans
    ((add_le_add_right (walk_error_at_precision hl be aw) _).trans_eq (by unfold B; grind only))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
