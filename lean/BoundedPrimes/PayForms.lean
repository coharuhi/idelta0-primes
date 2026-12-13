import BoundedPrimes.MoveCost

/-! A single bound on the positive and negative tests in the gap argument. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {T : V → V} {l B : V}

noncomputable def payBound (b : V) := 8*(b*b+b*b)+(b*b+b*b)

structure PayData (N b c : V) (f p q : V → V) : Prop where
  df : DefinableBoundedFunction₁ f
  dp : DefinableBoundedFunction₁ p
  dq : DefinableBoundedFunction₁ q
  hc : c ≤ b
  hf : ∀ y < N, f y ≤ b
  hp : ∀ y < N, p y ≤ b
  hq : ∀ y < N, q y ≤ b

lemma pay_bounds (ht : t ≤ b) (hc : c ≤ b) (hu : u ≤ b) (hv : v ≤ b) :
    payP t c u v ≤ payBound b ∧ payN t c u v ≤ payBound b := by
  unfold payP payN posDot negDot posNorm negNorm payBound
  rw [two_mul,add_mul,sq,sq]
  exact ⟨add_le_add (Arithmetic.mul_le_mul_left (add_le_add (times_le ht hu) (times_le hc hv)))
    (add_le_add (times_le hu hv) (times_le hu hv)),
    add_le_add (Arithmetic.mul_le_mul_left (add_le_add (times_le ht hv) (times_le hc hu)))
    (add_le_add (times_le hu hu) (times_le hv hv))⟩

lemma le_of_balance {a b x y : V} (h : x ≤ y) (e : a+y = b+x) : a ≤ b := by
  apply (add_le_add_iff_right x).mp
  exact (add_le_add_right h _).trans_eq e

theorem PayData.transfer (d : PayData N b c f p q) (m : MoveCost n N w a (payBound b) T) :
    MeanLE n N w (a+a)
      (fun y => payP (f y) c (p y) (q y) + payN (f (T y)) c (p (T y)) (q (T y)))
      (fun y => payN (f y) c (p y) (q y) + payP (f (T y)) c (p (T y)) (q (T y))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := d.df.1
  have := d.df.2
  have := d.dp.1
  have := d.dp.2
  have := d.dq.1
  have := d.dq.2
  have lim := fun y hy => pay_bounds (d.hf y hy) d.hc (d.hp y hy) (d.hq y hy)
  have dp : DefinableBoundedFunction₁ (fun y => payP (f y) c (p y) (q y)) := by
    unfold payP posDot negNorm
    definability
  have dq : DefinableBoundedFunction₁ (fun y => payN (f y) c (p y) (q y)) := by
    unfold payN negDot posNorm
    simp only [sq]
    definability
  apply ((m _ dp (fun y hy => (lim y hy).1)).1.add
    (m _ dq (fun y hy => (lim y hy).2)).2).weaken
  intro y _
  exact le_of_eq (by ac_rfl)

theorem PayData.shear (d : PayData N b c f p q) (m : MoveCost n N w a (payBound b) T) :
    MeanLE n N w (a+a)
      (fun y => payP (f y) c (p y) (q y) + (8*negDot (f y) c (p (T y)) (q (T y)) +
        16*negNorm (f y) (f (T y))))
      (fun y => payN (f y) c (p y) (q y) + (8*posDot (f y) c (p (T y)) (q (T y)) +
        16*posNorm (f y) (f (T y)))) := by
  apply (d.transfer m).weaken
  intro y _
  apply le_of_balance (shear_square (f y) c (f (T y)) (p (T y)) (q (T y)))
  ac_rfl

theorem PayData.flip (d : PayData N b c f p q) (m : MoveCost n N w a (payBound b) T)
    (odd : ∀ y < N, p (T y) = q y ∧ q (T y) = p y) :
    MeanLE n N w (a+a)
      (fun y => 16*posDot (f y) c (p y) (q y) + 8*negNorm (p y) (q y) +
        2*negNorm (f y) (f (T y)))
      (fun y => 16*negDot (f y) c (p y) (q y) + 8*posNorm (p y) (q y) +
        2*posNorm (f y) (f (T y))) := by
  apply (d.transfer m).weaken
  intro y hy
  rw [(odd y hy).1,(odd y hy).2]
  have sq := flip_square (f y) c (f (T y)) (p y) (q y)
  apply le_of_balance sq
  unfold payP payN posNorm negNorm
  grind

end FFL.FirstOrder.Arithmetic.BoundedPrimes
