import BoundedPrimes.MeanSum

/-! Estimate every bounded nonnegative grid test by summing threshold indicators. The bound is valid also at zero. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


lemma count_initial_segment (l : Brief k) (ha : a ≤ k) :
    CountOf k (fun t => t < a) a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun t => t < a) := by definability
  have whole := l.choose_count (fun t => t < a)
  have length : a+(k-a) = k := by rw [add_comm,sub_add_self_of_le ha]
  have first : CountOf a (fun t => t < a) (a*1) := (sum_constant a 1).congr
    (fun t ht => by simp [truthBit,ht])
  have last : CountOf (k-a) (fun t => a+t < a) 0 :=
    (sum_zero _).congr (fun t _ => by simp [truthBit,not_lt.mpr (le_self_add : a ≤ a+t)])
  have shifted : CountOf (a+(k-a)) (fun t => t < a) (tally k (fun t => t < a)) := by
    rw [length]; exact whole
  have e := sum_append shifted first last
  rw [mul_one,add_zero] at e
  have count : CountOf k (fun t => t < a) (tally k (fun t => t < a)) := whole
  rwa [e] at count

variable {u : V → V → V → V}

theorem threshold_tree (l : Brief k) (hk : k ≤ K) (small : ∀ y < N, f y ≤ k)
    (h : FamilyTree (fun t y => t < f y) n N K D W u) :
    ∃ r, MeanTree n N (k*D) (fun y => W*D*f y) r ∧ SuffixOnly n N r ∧
      ∀ j ≤ n, ∀ y < N, r j y ≤ W*D*k := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.1.1
  have := h.1.2
  have du : DefinableBoundedFunction₃ (fun t j y => W*u t j y) := by definability
  have de : DefinableBoundedFunction₁ (fun _ : V => D) := by definability
  have a := l.mean_sum (v := fun t y => W*D*truthBit (t < f y)) du de
    (fun t ht => (h.2 t (ht.trans_le hk)).1.mean_tree)
  rw [(sum_constant k D).total_eq] at a
  refine ⟨_,⟨a.graph,?_,a.upper,a.lower⟩,?_,?_⟩
  · intro y hy
    exact (a.leaf y hy).trans (Sums.total_eq (Sums.scale
      (count_initial_segment l (small y hy)) (W*D)))
  · intro j hj y hy z hz eq
    apply l.identify (family_column du j z)
    intro t ht
    exact congrArg (W*·) ((h.2 t (ht.trans_le hk)).2 j hj y hy z hz eq).symm
  · intro j hj y hy
    rw [mul_comm (W*D) k]
    apply (l.tot (family_column du j y)).bound
    exact fun t ht => Arithmetic.mul_le_mul_left ((h.2 t (ht.trans_le hk)).1.range j hj y hy)

theorem grid_average (C d : ℕ) (hc : 1 ≤ C) (large : (curveThreshold C d : V) ≤ log X)
    (length : n+k ≤ (C : V)*log X) (l : Brief b) :
    ∃ N K D, Exponential n N ∧ Exponential k K ∧ N*K ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      (b ≤ K → ∀ f : V → V, DefinableBoundedFunction₁ f → (∀ y < N, f y ≤ b) →
        ∃ r, MeanTree n N (b*D) (fun y => (log X)^d*D*f y) r ∧ SuffixOnly n N r ∧
          ∀ j ≤ n, ∀ y < N, r j y ≤ (log X)^d*D*b) := by
  obtain ⟨N,K,D,hn,hk,le,pos,cap,mk⟩ := uniform_counting C d hc large length
  refine ⟨N,K,D,hn,hk,le,pos,cap,?_⟩
  intro lim f df small
  have pred {v : V → V} (dv : DefinableBoundedFunction₁ v) :
      𝚺ᴬ₀.DefinableRel (fun t y => t < v y) := by
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
    have := dv.1
    have := dv.2
    definability
  obtain ⟨_,h⟩ := mk _ (pred df)
  exact threshold_tree l lim small h

end FFL.FirstOrder.Arithmetic.BoundedPrimes
