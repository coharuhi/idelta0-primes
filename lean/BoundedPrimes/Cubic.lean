import BoundedPrimes.Design

/-! Four evaluations of a cubic determine its coefficients in any model.
Use only ordered semiring arithmetic and subtraction of a smaller element. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {x r s t u a b c d a' b' c' d' : V}

def lin (a b x : V) := a + x*b
def quad (a b c x : V) := a + x*lin b c x
def cubic (a b c d x : V) := a + x*quad b c d x

lemma factor_step {y z q : V} (lt : r < x) (h : y = z+(x-r)*q) (a : V) :
    a + x*y = (a+r*z)+(x-r)*(z+x*q) := by
  rw [h, mul_add, mul_add (x-r), ← add_assoc (a+r*z), add_assoc a (r*z),
    ← add_mul, add_tsub_self_of_le lt.le, mul_left_comm x (x-r), add_assoc]

lemma lin_factor (lt : r < x) (a b : V) :
    lin a b x = lin a b r + (x-r)*b := by
  rw [lin, lin, add_assoc, ← add_mul, add_tsub_self_of_le lt.le]

lemma quad_factor (lt : r < x) (a b c : V) :
    quad a b c x = quad a b c r + (x-r)*lin (lin b c r) c x :=
  factor_step lt (lin_factor lt b c) a

lemma cubic_factor (lt : r < x) (a b c d : V) :
    cubic a b c d x = cubic a b c d r + (x-r)*quad (quad b c d r) (lin c d r) d x :=
  factor_step lt (quad_factor lt b c d) a

lemma cancel_slope {y z y' z' : V} (lt : r < x) (atR : y = y')
    (atX : y+(x-r)*z = y'+(x-r)*z') : z = z' := by
  have ne : x-r ≠ 0 := fun h => lt.not_ge (sub_eq_zero_iff_le.mp h)
  rw [atR] at atX
  exact mul_left_cancel₀ ne (add_left_cancel atX)

lemma lin_unique (lt : r < s) (h : lin a b r = lin a' b' r)
    (k : lin a b s = lin a' b' s) : a = a' ∧ b = b' := by
  rw [lin_factor lt, lin_factor lt a' b'] at k
  have eq := cancel_slope lt h k
  rw [lin, lin, eq] at h
  exact ⟨add_right_cancel h, eq⟩

lemma quad_unique (l : r < s) (m : s < t) (h : quad a b c r = quad a' b' c' r)
    (k : quad a b c s = quad a' b' c' s) (p : quad a b c t = quad a' b' c' t) :
    a = a' ∧ b = b' ∧ c = c' := by
  rw [quad_factor l, quad_factor l a' b' c'] at k
  rw [quad_factor (l.trans m), quad_factor (l.trans m) a' b' c'] at p
  obtain ⟨eq, ec⟩ := lin_unique m (cancel_slope l h k) (cancel_slope (l.trans m) h p)
  rw [quad, quad, eq] at h
  rw [lin, lin, ec] at eq
  exact ⟨add_right_cancel h, add_right_cancel eq, ec⟩

theorem cubic_unique (l : r < s) (m : s < t) (n : t < u)
    (h : cubic a b c d r = cubic a' b' c' d' r)
    (k : cubic a b c d s = cubic a' b' c' d' s)
    (p : cubic a b c d t = cubic a' b' c' d' t)
    (q : cubic a b c d u = cubic a' b' c' d' u) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [cubic_factor l, cubic_factor l a' b' c' d'] at k
  rw [cubic_factor (l.trans m), cubic_factor (l.trans m) a' b' c' d'] at p
  have e := (l.trans m).trans n
  rw [cubic_factor e, cubic_factor e a' b' c' d'] at q
  obtain ⟨eq, ef, ed⟩ := quad_unique m n (cancel_slope l h k)
    (cancel_slope (l.trans m) h p) (cancel_slope e h q)
  rw [cubic, cubic, eq] at h
  rw [quad, quad, ef] at eq
  rw [lin, lin, ed] at ef
  exact ⟨add_right_cancel h, add_right_cancel eq, add_right_cancel ef, ed⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
