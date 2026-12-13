import BoundedPrimes.Level

/-!
An exact averaging tree for a short seed space. Its only stored quantity
is the numerator. The denominator B is common to all levels. Every
subtree is one interval in the leaf order.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {t B x y z k : V} {f R : V → V}

noncomputable def mass (R : V → V) (x k : V) := R (x+k) - R x

lemma Running.interval (h : Running B f R) (lim : x+k ≤ B) :
    Sums k (fun i => f (x+i)) (mass R x k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  have d : DefinableBoundedFunction₁ (fun i => R (x+i) - R x) := by definability
  refine ⟨fun i => R (x+i) - R x, ⟨d.1, d.2, by simp, ?_⟩, rfl⟩
  intro i hi
  have l := lt_of_lt_of_le (add_lt_add_right hi x) lim
  rw [← add_assoc, h.next _ l, add_comm (R (x+i)), add_sub_of_le (h.mono le_self_add l.le),
    add_comm]

lemma Running.mass_split (h : Running B f R) (lim : x+(y+k) ≤ B) :
    mass R x (y+k) = mass R x y + mass R (x+y) k := by
  have e : x+y+k ≤ B := by rwa [add_assoc]
  apply sum_append (h.interval lim) (h.interval (le_self_add.trans e))
  exact (h.interval e).congr (by intro i _; rw [add_assoc])

noncomputable def node (B : V) (R : V → V) (z : V) : V :=
  let w := level z
  let k := B / w
  w * mass R ((z-w)*k) k

lemma node_defined [Bounded₁ R] [𝚺ᴬ₀.DefinableFunction₁ R] (B : V) :
    DefinableBoundedFunction₁ (node B R) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold node mass
  definability

lemma node_limit (hB : Pow2 B) (hz : 0 < z) (lt : z < 2*B) :
    (z-level z)*(B/level z) + B/level z ≤ B := by
  obtain ⟨l,r⟩ := level_spec hz
  rw [two_mul] at r
  have d : z - level z + 1 ≤ level z :=
    succ_le_iff_lt.mpr ((Arithmetic.tsub_lt_iff_left l).mpr r)
  apply le_trans _ (level_div hB hz lt).le
  simpa only [add_mul, one_mul] using
    (Arithmetic.mul_le_mul_right d : (z - level z + 1) * (B / level z) ≤ _)

lemma node_bound (hB : Pow2 B) (h : Running B f R) (bit : ∀ i < B, f i ≤ 1)
    (hz : 0 < z) (lt : z < 2*B) : node B R z ≤ B := by
  have lim := node_limit hB hz lt
  have b := (h.interval lim).bound (b := 1)
    (fun i hi => bit _ (lt_of_lt_of_le (add_lt_add_right hi _) lim))
  rw [mul_one] at b
  exact le_trans (Arithmetic.mul_le_mul_left b) (level_div hB hz lt).le

lemma node_leaf (hB : Pow2 B) (h : Running B f R) (hi : x < B) :
    node B R (B+x) = B * f x := by
  have l : B+x < 2*B := by rw [two_mul]; exact add_lt_add_right hi _
  simp only [node, mass, level_eq hB le_self_add l, div_self hB.pos, add_sub_self',
    mul_one, h.next _ hi]

lemma node_root (h : Running B f R) : node B R 1 = R B := by
  have one : (1 : V) = level 1 := (level_graph _ _).mpr (by simp)
  simp [node, ← one, mass, h.zero]

lemma node_step (hB : Pow2 B) (h : Running B f R) (hz : 0 < z) (lt : z < B) :
    2 * node B R z = node B R (2*z) + node B R (2*z+1) := by
  let w := level z
  let k := B / (2*w)
  let i := (z-w)*(B/w)
  have l := lt_of_lt_of_le lt le_two_mul_left
  obtain ⟨hl, ll, _, _⟩ := children hz lt
  have div : 2*w*k = B := by
    have d := level_div hB hl ll
    rwa [level_left hz] at d
  have half : B / w = k + k := by
    apply mul_left_cancel₀ (level_pow z).range_pos.ne'
    rw [level_div hB hz l, ← two_mul, ← mul_assoc, mul_comm w 2, div]
  have ge : w ≤ z := (level_spec hz).1
  have start : (2*z-2*w)*k = i := by
    unfold i
    rw [← Arithmetic.mul_sub ge, half, ← two_mul, mul_comm 2 (z-w), mul_assoc]
  have middle : (2*z+1-2*w)*k = i+k := by
    rw [add_comm (2*z) 1, add_sub_of_le (Arithmetic.mul_le_mul_left ge),
      add_mul, one_mul, start, add_comm]
  have lim : i + (k+k) ≤ B := by rw [← half]; exact node_limit hB hz l
  have split : mass R i (B/w) = mass R i k + mass R (i+k) k := by
    rw [half]
    exact h.mass_split lim
  simp only [node, level_left hz, level_right hz]
  change 2 * (w * mass R i (B/w)) =
    2*w * mass R ((2*z-2*w)*k) k + 2*w * mass R ((2*z+1-2*w)*k) k
  rw [start, middle, split, ← mul_assoc, mul_add]

/-- Short initial seed tree, with a single denominator B = 2^t.
It also records the exact total count at the root. -/
theorem exact_tree {a : ℕ} {X : V} [Bounded₁ f] [𝚺ᴬ₀.DefinableFunction₁ f]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a 0 : V) ≤ log X)
    (len : B ≤ (log X)^a) (bit : ∀ i < B, f i ≤ 1) :
    ∃ p : V → V, Bounded₁ p ∧ 𝚺ᴬ₀.DefinableFunction₁ p ∧
      (∀ z, 0 < z → z < 2*B → p z ≤ B) ∧
      (∀ i < B, p (B+i) = B * f i) ∧
      (∀ z, 0 < z → z < B → 2*p z = p (2*z) + p (2*z+1)) ∧
      AverageTree B 0 p ∧ Sums B f (p 1) := by
  have hx : 1 < X := lt_of_le_of_lt (pos_iff_one_le.mp pow.range_pos) (short_lt pos big len)
  have small (i : V) (hi : i < B) : f i < X ^ (0 + 1 : ℕ) := by
    simpa using lt_of_le_of_lt (bit i hi) hx
  obtain ⟨_, ⟨R, hr, rfl⟩, _⟩ := sum_exists pos big len small
  have := hr.bounded
  have := hr.formula
  have defn := node_defined (R := R) B
  have step (z : V) (hz : 0 < z) (lt : z < B) := node_step pow.range_pow2 hr hz lt
  refine ⟨node B R, defn.1, defn.2, fun _ => node_bound pow.range_pow2 hr bit,
    fun _ => node_leaf pow.range_pow2 hr, step, ?_, ?_⟩
  · constructor <;> intro z hz lt <;> simp [step z hz lt]
  · rw [node_root hr]
    exact hr.sums

end FFL.FirstOrder.Arithmetic.BoundedPrimes
