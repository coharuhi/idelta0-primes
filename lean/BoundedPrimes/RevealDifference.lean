import BoundedPrimes.OddProduct

/-! The two nonnegative components of a reveal difference exchange exactly when the revealed bit is flipped. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {i l u v : V} {F₀ F₁ G₀ G₁ : V → V}


def RevealAt (n N j : V) (f g : V → V) : Prop :=
  ∀ y < N, ∀ z < N, (∀ i < n, j < i → digit i y = digit i z) →
    (digit j y = digit j z → f y = f z ∧ g y = g z) ∧
    (digit j y ≠ digit j z → f y = g z ∧ g y = f z)

lemma flip_distinct {x : V} (h : digit i x ≠ digit i y) (k : digit i x ≠ digit i z) :
    digit i y = digit i z := by
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with a | a <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with b | b <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i z) with c | c <;>
      simp [a,b,c] at h k ⊢

theorem suffix_difference (hn : Exponential n N) (hj : j < n) (hr : SuffixOnly n N r)
    (flip : ∀ y < N, AxisFlip n j y (xorWord n N y a)) :
    RevealAt n N j (r j) (fun y => r j (xorWord n N y a)) := by
  intro y hy z hz prior
  have cmp {x t : V} (hx : x < N) (ht : t < N)
      (ex : ∀ i < n, j < i → digit i y = digit i x)
      (et : ∀ i < n, j < i → digit i z = digit i t)
      (eq : digit j x = digit j t) : r j x = r j t := by
    apply hr j hj.le x hx t ht
    intro i hi le
    rcases le.eq_or_lt with rfl | l
    · rw [eq]
    · rw [← ex i hi l,← et i hi l,prior i hi l]
  have fy := flip y hy
  have fz := flip z hz
  have ey := fun i hi (l : j < i) => fy.1 i hi l.ne'
  have ez := fun i hi (l : j < i) => fz.1 i hi l.ne'
  have ly := (xor_bits hn hy a).1
  have lz := (xor_bits hn hz a).1
  constructor
  · intro e
    exact ⟨cmp hy hz (fun _ _ _ => rfl) (fun _ _ _ => rfl) e,
      cmp ly lz ey ez (flip_distinct fy.2 (e.symm ▸ fz.2))⟩
  · intro e
    exact ⟨cmp hy lz (fun _ _ _ => rfl) ez (flip_distinct e.symm fz.2),
      cmp ly hz ey (fun _ _ _ => rfl) (flip_distinct fy.2 e)⟩

lemma RevealAt.odd (h : RevealAt n N j f g) : OddAt n N j f g :=
  fun y hy z hz e => (h y hy z hz (fun _ hi lt => e.1 _ hi lt.ne')).2 e.2

lemma RevealAt.even (h : RevealAt n N j f g) (hj : j < n) (lt : i < j) : EvenAt n N i f g :=
  fun y hy z hz e => (h y hy z hz (fun _ hi l => e.1 _ hi (lt.trans l).ne')).1 (e.1 j hj lt.ne')

end FFL.FirstOrder.Arithmetic.BoundedPrimes
