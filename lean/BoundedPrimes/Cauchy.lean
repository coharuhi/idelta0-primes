import BoundedPrimes.SumRules

/-!
Cauchy's inequality for short sums. Use a weighted pointwise inequality
so that the proof does not require signed entries or division.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a b c n : V} {f g : V → V}

private theorem quadratic (hf : Sums n (fun i => (f i)^2) a)
    (hg : Sums n (fun i => (g i)^2) b) (hfg : Sums n (fun i => f i * g i) c)
    (s t : V) : 2 * s * t * c ≤ s^2 * a + t^2 * b := by
  apply (hfg.scale (2 * s * t)).mono ((hf.scale (s^2)).add (hg.scale (t^2)))
  intro i _
  simpa only [mul_pow, mul_assoc, mul_comm, mul_left_comm] using
    two_mul_le_add_sq (s * f i) (t * g i)

private theorem cauchy_pos (h : 0 < a) (q : 2 * c * a * c ≤ c^2 * a + a^2 * b) :
    c^2 ≤ a * b := by
  have e : 2 * c * a * c = c^2 * a + c^2 * a := by
    rw [← two_mul, sq]
    ac_rfl
  rw [e, add_le_add_iff_left, sq a, mul_assoc a a, mul_comm (c^2) a] at q
  exact (mul_le_mul_iff_right₀ h).mp q

/-- Finite Cauchy-Schwarz in any model of bounded induction. None of the
indices or summands has been converted to a Lean natural number. -/
theorem sum_cauchy (hf : Sums n (fun i => (f i)^2) a)
    (hg : Sums n (fun i => (g i)^2) b) (hfg : Sums n (fun i => f i * g i) c) :
    c^2 ≤ a * b := by
  rcases (Arithmetic.zero_le a).eq_or_lt with ha | ha
  · rcases (Arithmetic.zero_le b).eq_or_lt with hb | hb
    · have h := quadratic hf hg hfg 1 1
      simp only [← ha, ← hb, mul_zero, add_zero, mul_one, two_mul] at h
      have hc : c = 0 := le_antisymm (le_self_add.trans h) (Arithmetic.zero_le _)
      rw [hc, sq, zero_mul]
      exact Arithmetic.zero_le _
    · rw [mul_comm a b]
      have hgf : Sums n (fun i => g i * f i) c := hfg.congr (fun _ _ => mul_comm _ _)
      exact cauchy_pos hb (quadratic hg hf hgf c b)
  · exact cauchy_pos ha (quadratic hf hg hfg c a)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
