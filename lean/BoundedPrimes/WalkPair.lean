import BoundedPrimes.ProductBudget

/-! Compare a mean of the product at the end of two walks to the product of their initial means. -/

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

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

theorem WalkRows.pair (p : WalkRows L n N b d e D W P H A₁ A₂)
    (q : WalkRows L n N b d e D W Q G B₁ B₂) (hn : Exponential n N)
    (j : V) (hj : j ≤ L)
    (hp : ¬ Apart (j*(n*(n+3)*(b*d))) (H 0 n 0) (H j n 0))
    (hq : ¬ Apart (j*(n*(n+3)*(b*d))) (G 0 n 0) (G j n 0)) :
    MeanLE n N (W*D) (productLoss n j (e*d*b) (b*d) D W (varRoot n A₁ A₂ j) (varRoot n B₁ B₂ j))
      (fun y => 8*(e*d*P j y)*(e*d*Q j y)) (fun _ => 8*H 0 n 0*G 0 n 0) := by
  have t := lt_succ_iff_le.mpr hj
  obtain ⟨a,_,c⟩ := p.means.2 j t
  obtain ⟨z,_,w⟩ := q.means.2 j t
  have ep := square_mean_le (p.plus.2 j t).1 (p.minus.2 j t).1
  have eq := square_mean_le (q.plus.2 j t).1 (q.minus.2 j t).1
  have m := product_mean_le a z (c _ le_rfl _ hn.range_pos) (w _ le_rfl _ hn.range_pos) ep eq
  have drift := mean_product_shift
    (le_of_not_gt fun bad => hp (.inr bad)) (le_of_not_gt fun bad => hq (.inr bad))
    ((p.means.2 _ (lt_succ_iff_le.mpr (Arithmetic.zero_le L))).2.2 _ le_rfl _ hn.range_pos)
    (w _ le_rfl _ hn.range_pos)
  apply m.allowance
  intro y _
  exact le_of_balance drift (by ac_rfl)

def WalkTest (N L b : V) (T U P : V → V → V) : Prop :=
  DefinableBoundedFunction₂ P ∧ (∀ i < L+1, ∀ y < N, P i y ≤ b) ∧
  ∀ i < L, LazyStep N T U (P i) (P (i+1))

theorem mixed_product (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (power : Exponential J K) (hk : Brief K) (small : Brief b) :
    let L := 256*J
    ∃ (T : V → V → V) (d e D W : V), ShiftFamily l N T ∧
      0 < d ∧ 0 < e ∧ 0 < D ∧ 0 < W ∧ Brief d ∧ Brief e ∧ Brief D ∧ Brief W ∧
      walkPrecision (2*l) K ≤ e ∧ walkPrecision (2*l) K ≤ W ∧
      ∀ P Q, WalkTest N L b T (flipAt hn) P → WalkTest N L b T (flipAt hn) Q →
      ∃ r s E,
        MeanTree (2*l) N (b*d) (fun y => e*d*P 0 y) r ∧
        MeanTree (2*l) N (b*d) (fun y => e*d*Q 0 y) s ∧
        K*E ≤ (82+16*L)*(e*d*b)^2*(W*D) ∧
        MeanLE (2*l) N (W*D) E
          (fun y => 8*(e*d*P L y)*(e*d*Q L y)) (fun _ => 8*r (2*l) 0*s (2*l) 0) := by
  obtain ⟨T,d,e,D,W,sh,hd,he,hD,hW,ld,le,lD,lW,ae,aw,go⟩ :=
    walk_counting hn hl power hk small le_rfl
  refine ⟨T,d,e,D,W,sh,hd,he,hD,hW,ld,le,lD,lW,ae,aw,?_⟩
  intro P Q p q
  obtain ⟨H,A₁,A₂,r,_,a,x⟩ := go P p.1 p.2.1 p.2.2
  obtain ⟨G,B₁,B₂,s,_,c,y⟩ := go Q q.1 q.2.1 q.2.2
  have be : walkPrecision (2*l) K * (b*d) ≤ e*d*b :=
    (Arithmetic.mul_le_mul_right ae :
      walkPrecision (2*l) K * (b*d) ≤ e*(b*d)).trans_eq (by ac_rfl)
  have rate := product_rate (one_lt_two.le.trans (motion_size hl).1) x y be aw (256*J)
  have t := lt_succ_iff_le.mpr (Arithmetic.zero_le (256*J))
  exact ⟨H 0,G 0,_,(r.means.2 _ t).1,(s.means.2 _ t).1,rate,
    r.pair s hn _ le_rfl (a _ le_rfl) (c _ le_rfl)⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
