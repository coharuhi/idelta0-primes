import BoundedPrimes.DyadicDecay

/-! One formula for each sign of every centered square. The threshold parameter includes the walk time. -/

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

noncomputable def varianceP (n M : V) (P : V → V → V) (H : V → V → V → V) (i y : V) :=
  posNorm (2*(M*P i y)) (2*H i n 0)
noncomputable def varianceN (n M : V) (P : V → V → V) (H : V → V → V → V) (i y : V) :=
  negNorm (2*(M*P i y)) (2*H i n 0)

noncomputable def varRoot (n : V) (A₁ A₂ : V → V → V → V) (i : V) :=
  A₁ i n 0 - A₂ i n 0

lemma varRoot_graph (h₁ : DefinableBoundedFunction₃ A₁) (h₂ : DefinableBoundedFunction₃ A₂)
    (n : V) : DefinableBoundedFunction₁ (varRoot n A₁ A₂) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h₁.1
  have := h₁.2
  have := h₂.1
  have := h₂.2
  unfold varRoot
  definability

lemma variance_graphs (dp : DefinableBoundedFunction₂ P) (dh : DefinableBoundedFunction₃ H)
    (n M : V) :
    DefinableBoundedFunction₂ (varianceP n M P H) ∧
    DefinableBoundedFunction₂ (varianceN n M P H) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have := dh.1
  have := dh.2
  unfold varianceP varianceN posNorm negNorm
  simp only [sq]
  constructor <;> definability

lemma variance_cap (hx : x ≤ b) (hc : c ≤ b) :
    posNorm (2*x) (2*c) ≤ 8*b^2 := by
  have e : 2*x ≤ 2*b := Arithmetic.mul_le_mul_left hx
  have g : 2*c ≤ 2*b := Arithmetic.mul_le_mul_left hc
  unfold posNorm
  rw [sq,sq]
  exact (add_le_add (times_le e e) (times_le g g)).trans_eq (by grind only)

theorem variance_rows (hn : Exponential n N) (fam : TestSupply n N R D W)
    (dp : DefinableBoundedFunction₂ P) (cap : ∀ i < L, ∀ y < N, P i y ≤ b)
    (tree : GridFamily P L n N b d e H)
    (short : Brief (8*(e*d*b)^2)) (space : 8*(e*d*b)^2*L ≤ R) :
    ∃ U V, GridFamily (varianceP n (e*d) P H) L n N (8*(e*d*b)^2) D W U ∧
      GridFamily (varianceN n (e*d) P H) L n N (8*(e*d*b)^2) D W V := by
  obtain ⟨p,q⟩ := variance_graphs dp tree.1 n (e*d)
  have bd (i : V) (hi : i < L) (y : V) (hy : y < N) : varianceP n (e*d) P H i y ≤ 8*(e*d*b)^2 :=
    variance_cap (Arithmetic.mul_le_mul_left (cap i hi y hy))
      ((tree.2 i hi).2.2 _ le_rfl _ hn.range_pos)
  obtain ⟨U,hu⟩ := fam.grid short space p bd
  obtain ⟨V,hv⟩ := fam.grid short space q (fun i hi y hy =>
    (two_mul_le_add_sq _ _).trans (bd i hi y hy))
  exact ⟨U,V,hu,hv⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
