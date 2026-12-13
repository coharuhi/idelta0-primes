import BoundedPrimes.ActiveColumns

/-! Compute inner products of active sign columns as counts of agreeing signs. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n h p D N a b u v x y S : V} {U W A B : V → V → V} {L : V → Prop}


variable {T : V → V → Prop} {j k : V}

lemma zero_inner (off : ¬ L j ∨ ¬ L k) : innerSum m (activeBit L T) j k = 0 := by
  apply Sums.total_eq
  apply (sum_zero m).congr
  intro i _
  rcases off with e | e <;> simp [activeBit,truthBit,e]

theorem active_inner (l : Brief m) (dL : 𝚺ᴬ₀.DefinablePred L) (dt : 𝚺ᴬ₀.DefinableRel T)
    (hj : L j) (hk : L k) :
    innerSum m (activeBit L T) j k + innerSum m (activeBit L (fun i j => ¬ T i j)) j k =
    tally m (fun i => T i j ↔ T i k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dn : 𝚺ᴬ₀.DefinableRel (fun i j => ¬ T i j) := by definability
  have line {U : V → V → V} (du : DefinableBoundedFunction₂ U) :
      Sums m (fun i => U i j*U i k) (innerSum m U j k) := by
    have := du.1
    have := du.2
    exact l.tot (f := fun i => U i j*U i k) (by definability)
  symm
  apply Sums.total_eq
  apply ((line (active_def dL dt)).add (line (active_def dL dn))).congr
  intro i _
  by_cases a : T i j <;> by_cases b : T i k <;> simp [truthBit,activeBit,hj,hk,a,b]

theorem active_cap (l : Brief m) (r : Brief n) (active : CountOf n L N)
    (dL : 𝚺ᴬ₀.DefinablePred L) (dt : 𝚺ᴬ₀.DefinableRel T)
    (estimate : L j → ∃ E : V → Prop, ∃ z ≤ h, CountOf n E z ∧
      ∀ k < n, L k → 2*tally m (fun i => T i j ↔ T i k) ≤ (m+p*h)+m*truthBit (E k)) :
    2*(total n (innerSum m (activeBit L T) j) +
      total n (innerSum m (activeBit L (fun i j => ¬ T i j)) j)) ≤
      (N*(m+p*h)+m*h)*truthBit (L j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dn : 𝚺ᴬ₀.DefinableRel (fun i j => ¬ T i j) := by definability
  have line {U : V → V → V} (du : DefinableBoundedFunction₂ U) :
      Sums n (innerSum m U j) (total n (innerSum m U j)) :=
    r.tot (matrix_row (l.gram_def du du) j)
  have st := ((line (active_def dL dt)).add (line (active_def dL dn))).scale 2
  by_cases hj : L j
  · obtain ⟨E,z,hz,cnt,hit⟩ := estimate hj
    rw [show (truthBit (L j) : V) = 1 by simp [truthBit,hj],mul_one,mul_comm N]
    apply le_trans _ (add_le_add_right (Arithmetic.mul_le_mul_left hz) _)
    apply st.mono ((Sums.scale active _).add (Sums.scale cnt _))
    intro k hk
    by_cases act : L k
    · rw [active_inner l dL dt hj act,show (truthBit (L k) : V) = 1 by simp [truthBit,act],mul_one]
      exact hit k hk act
    · rw [zero_inner (.inr act),zero_inner (.inr act),add_zero,mul_zero]
      exact Arithmetic.zero_le _
  · apply le_trans _ (Arithmetic.zero_le _)
    apply st.mono (sum_zero n)
    intro k _
    rw [zero_inner (.inl hj),zero_inner (.inl hj),add_zero,mul_zero]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
