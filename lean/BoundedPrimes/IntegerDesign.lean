import BoundedPrimes.Cubic
import BoundedPrimes.FourHits

/-! Graphs of integer cubics give the second design without a finite field.
Take the four coefficients from the base-B expansion of the row index. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X w M n B j l x : V} {a : ℕ}

noncomputable def cubicRow (B j x : V) := cubic (j%B) (j/B%B) (j/B/B%B) (j/B/B/B) x

lemma from_digits {u v : V} (lo : u%B = v%B) (hi : u/B = v/B) : u = v := by
  calc
    u = B*(u/B)+u%B := (div_add_mod _ _).symm
    _ = v := by rw [hi, lo, div_add_mod]

theorem cubic_row_unique {r s t v : V} (l₀ : r < s) (l₁ : s < t) (l₂ : t < v)
    (er : cubicRow B j r = cubicRow B l r)
    (es : cubicRow B j s = cubicRow B l s)
    (et : cubicRow B j t = cubicRow B l t)
    (ev : cubicRow B j v = cubicRow B l v) : j = l := by
  obtain ⟨e, f, g, h⟩ := cubic_unique l₀ l₁ l₂ er es et ev
  exact from_digits e (from_digits f (from_digits g h))

lemma horner_bound {b y : V} (hx : x < w) (hb : b < B) (k : ℕ)
    (hy : y < B*w^k) : b + x*y < B*w^(k+1) := by
  have one : 1 ≤ w := pos_iff_one_le.mp (lt_of_le_of_lt (Arithmetic.zero_le _) hx)
  have lim : B ≤ B*w^k := le_mul_self_of_pos_right (pow_pos (pos_iff_one_le.mpr one) k)
  rw [pow_succ, ← mul_assoc]
  apply lt_of_le_of_lt (add_le_add_right (Arithmetic.mul_le_mul_left hy.le) b)
  rw [mul_comm x]
  exact pack_lt (lt_of_lt_of_le hb lim) hx

theorem cubic_range (pos : 0 < B) (hj : j < B^4) (hx : x < w) :
    cubicRow B j x < B*w^3 := by
  have drop (u : V) (k : ℕ) (h : u < B^(k+1)) : u/B < B^k :=
    div_lt_of_lt_mul (by rwa [← pow_succ])
  have top : j/B/B/B < B*w^0 := by
    simpa using drop _ 1 (drop _ 2 (drop _ 3 hj))
  exact horner_bound hx (mod_lt j pos) 2
    (horner_bound hx (mod_lt _ pos) 1 (horner_bound hx (mod_lt _ pos) 0 top))

theorem integer_design (room : CountRoom X a) (hm : Exponential w M)
    (short : w ≤ (log X)^a) (pos : 0 < B) (cap : n ≤ B^4) :
    Design n w (w*(B*w^3)) 4 (graphSet (B*w^3) (cubicRow B)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : DefinableBoundedFunction₂ (cubicRow B) := by
    unfold cubicRow cubic quad lin
    definability
  have := d.1
  have := d.2
  apply graph_design (fun _ hj _ hi => cubic_range pos (lt_of_lt_of_le hj cap) hi)
  intro j _ l hl
  let P := fun i => cubicRow B j i = cubicRow B l i
  have df : 𝚺ᴬ₀.DefinablePred P := by unfold P; definability
  obtain ⟨u, cnt, _⟩ := count_exists (P := P) room short
  refine ⟨u, lt_of_not_ge ?_, cnt⟩
  intro big
  obtain ⟨_, _, _, _, h, k, v, _, er, es, et, ev⟩ := four_hits room hm short cnt big
  exact hl.ne' (cubic_row_unique h k v er es et ev)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
