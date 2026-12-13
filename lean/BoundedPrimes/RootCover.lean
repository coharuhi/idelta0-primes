import BoundedPrimes.CommonReduction

/-! Bounded induction constructs a list covering all agreement points. The
induction uses no counting predicate and the list may have repetitions. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n x i : V}

theorem slot_replace (hp : Exponential w p) (hK : Exponential (w*N) K)
    (hi : i < N) (hx : x < p) (z : V) :
    ∃ c < K, slot w p c i = x ∧ ∀ j < i, slot w p c j = slot w p z j := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun j y => (j = i ∧ y = x) ∨ (j ≠ i ∧ y = slot w p z j)
  have d : 𝚺ᴬ₀.DefinableRel R := by unfold R; definability
  have total (j : V) (_ : j < N) : ∃ y < p, R j y := by
    by_cases h : j = i
    · exact ⟨x, hx, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, slot_lt hp z j, Or.inr ⟨h, rfl⟩⟩
  obtain ⟨c, hc, h⟩ := slot_pack hp hK total
  refine ⟨c, hc, by simpa [R] using h i hi, ?_⟩
  intro j hj
  simpa [R, hj.ne] using h j (hj.trans hi)

namespace WordField

variable (F : WordField p)

theorem root_cover (hp : Exponential w p) (hK : Exponential (w*N) K) :
    n+1 ≤ N → ∀ a < K, ∀ b < K, Different w p (n+1) a b →
      ∃ c < K, ∀ x < p, F.Common w K (n+1) a b x → ∃ j < n, slot w p c j = x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  induction n using ISigma0.succ_induction
  · unfold Different
    definability
  case zero =>
    intro h a _ b _ diff
    refine ⟨0, hK.range_pos, ?_⟩
    intro x hx hit
    obtain ⟨_, _, _, _, ⟨i, hi, _⟩, _⟩ :=
      F.common_reduction hp hK (le_trans le_self_add h) hx diff hit
    exact (hi.not_ge (Arithmetic.zero_le i)).elim
  case succ n ih =>
    intro hn a _ b _ diff
    by_cases meet : ∃ t < p, F.Common w K (n+1+1) a b t
    · obtain ⟨t, ht, hit⟩ := meet
      have h := le_trans le_self_add hn
      obtain ⟨q, lq, q', lq', dq, step⟩ := F.common_reduction hp hK h ht diff hit
      obtain ⟨c, _, cover⟩ := ih h q lq q' lq' dq
      obtain ⟨d, ld, at_t, keep⟩ := slot_replace hp hK (succ_le_iff_lt.mp h) ht c
      refine ⟨d, ld, ?_⟩
      intro x hx e
      by_cases xt : x = t
      · exact ⟨n, lt_succ_iff_le.mpr le_rfl, at_t.trans xt.symm⟩
      obtain ⟨j, hj, hjx⟩ := cover x hx (step x hx e xt)
      exact ⟨j, lt_succ_iff_le.mpr hj.le, (keep j hj).trans hjx⟩
    · exact ⟨0, hK.range_pos, fun x hx e => (meet ⟨x, hx, e⟩).elim⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
