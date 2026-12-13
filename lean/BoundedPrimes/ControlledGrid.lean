import BoundedPrimes.ShiftEnergy

/-! Shear comparison for any nonnegative integer test. The intermediate functions share the threshold graph. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {i u v : V} {T : V → V → V} {M : V → V → Prop}


theorem grid_chain (fam : TestSupply n N R D W) (hn : Exponential n N)
    (l : Brief b) (room : b*(n+1) ≤ R)
    (stable : StableControls n N M) (dM : 𝚺ᴬ₀.DefinableRel M)
    (df : DefinableBoundedFunction₁ f) (small : ∀ y < N, f y ≤ b)
    {U : V → V} (act : BlockShear n N M U) :
    ∃ r s, MeanTree n N (b*D) (fun y => W*D*f y) r ∧
      MeanTree n N (b*D) (fun y => W*D*f (U y)) s ∧ SuffixOnly n N r ∧ SuffixOnly n N s ∧
      ¬ Apart (n*(n*(b*D+b*D))) (r n 0) (s n 0) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨T,dt,run⟩ := prefix_map hn dM
  have := dt.1
  have := dt.2
  have := df.1
  have := df.2
  have dp : DefinableBoundedFunction₂ (fun i y => f (T i y)) := by definability
  obtain ⟨u,h⟩ := fam.grid l room dp (fun i _ y _ => small _ (run i y).1)
  have e := controlled_mean hn stable run h.1 (f := fun z => W*D*f z)
    (fun t ht => ⟨(h.2 t (lt_succ_iff_le.mpr ht)).1,(h.2 t (lt_succ_iff_le.mpr ht)).2.1⟩)
  obtain ⟨a,hr,_⟩ := h.2 0 (lt_succ_iff_le.mpr (Arithmetic.zero_le n))
  obtain ⟨c,hs,_⟩ := h.2 n (lt_add_one n)
  refine ⟨u 0,u n,⟨a.graph,?_,a.upper,a.lower⟩,⟨c.graph,?_,c.upper,c.lower⟩,hr,hs,e⟩
  · intro y hy
    exact (a.leaf y hy).trans (congrArg (fun z => W*D*f z) ((run 0 y).start hn hy))
  · intro y hy
    have eq : T n y = U y := word_ext hn (run n y).1 (act y hy).1
      (fun i hi => ((run n y).2 i hi).trans ((act y hy).2 i hi).symm)
    exact (c.leaf y hy).trans (congrArg (fun z => W*D*f z) eq)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
