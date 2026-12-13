import BoundedPrimes.CurveMatrix
import BoundedPrimes.PackProduct

/-! Uniformity and pairwise independence give the required second moment for every bounded point score. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)


theorem sample_variance (hp : Exponential w p) (hP : Exponential (w*m) P)
    (l : Brief P) (r : Brief (p-1)) {x : V → V → V} (dx : DefinableBoundedFunction₂ x)
    (hx : F.Samples w m P y x) {f : V → V} (df : DefinableBoundedFunction₁ f)
    (cap : ∀ i < P, f i ≤ 2*p) {E : V → Prop} (dE : 𝚺ᴬ₀.DefinablePred E)
    (low : ∀ q < P*P, E q →
      D*(P*total (p-1) (fun t => f (x q t)))+(p-1)*(P*p) ≤ D*((p-1)*total P f)) :
    (p-1)*tally (P*P) E ≤ P*P*(8*D^2) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dx.1
  have := dx.2
  have := df.1
  have := df.2
  have du : DefinableBoundedFunction₂ (fun i j => P*f (x i j)) := by definability
  have row (i : V) : DefinableBoundedFunction₁ (fun j => f (x i j)) := by definability
  have col (j : V) : DefinableBoundedFunction₁ (fun i => f (x i j)) := by definability
  apply (l.mul l).variance r (tail_positive F.closed.size) (mul_pos hP.range_pos F.pow.pos)
    (a := total P f) du dE
  · intro i _ j hj
    exact (Arithmetic.mul_le_mul_left (cap _ (hx i j hj).1)).trans_eq (by ac_rfl)
  · intro j hj
    obtain ⟨ht,nt⟩ := F.nonzero_point hj
    have perm := F.anchor_permutation hp hP ht nt y
    have e : total (P*P) (fun i => f (x i j)) = total (P*P) (fun z => f (z%P)) :=
      (l.mul l).reindex (l.mul l) perm.formula (col j) perm.forward perm.backward
        (fun _ _ z _ h => congrArg f (F.sample_unique hp hP hx hj (mod_lt z hP.range_pos) h.1))
    rw [(l.mul l).times (col j),e,l.coord df,mul_assoc]
  · intro j hj k hk ne
    obtain ⟨ht,nt⟩ := F.nonzero_point hj
    obtain ⟨hu,nu⟩ := F.nonzero_point hk
    have perm := F.curve_permutation hp hP ht hu nt nu (fun e => ne (add_left_cancel e)) y
    have dp : DefinableBoundedFunction₁ (fun i => P*f (x i j)*(P*f (x i k))) := by definability
    have dw : DefinableBoundedFunction₁ (fun i => P*f i) := by definability
    have e : total (P*P) (fun i => P*f (x i j)*(P*f (x i k))) =
        total (P*P) (fun z => P*f (z%P)*(P*f (z/P))) := by
      apply (l.mul l).reindex (l.mul l) perm.formula dp perm.forward perm.backward
      intro i _ z hz h
      rw [F.sample_unique hp hP hx hj (mod_lt z hP.range_pos) h.1,
        F.sample_unique hp hP hx hk (div_lt_of_lt_mul hz) h.2]
    rw [e,l.product l dw dw,l.times df]
    ac_rfl
  · intro i hi h
    rw [r.times (row i)]
    exact low i hi h

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
