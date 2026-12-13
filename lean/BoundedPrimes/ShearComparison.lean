import BoundedPrimes.ShearMap

/-! Bound the difference for arbitrary endpoint trees, including their comparison with the single intermediate family. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {i u v : V} {T : V → V → V} {M : V → V → Prop}


lemma apart_join {x : V} (h : ¬ Apart a x y) (k : ¬ Apart b y z) :
    ¬ Apart (a+b) x z := by
  have l := le_of_not_gt fun e => h (.inl e)
  have m := le_of_not_gt fun e => k (.inl e)
  have r := le_of_not_gt fun e => h (.inr e)
  have w := le_of_not_gt fun e => k (.inr e)
  have left : x ≤ z+(a+b) := l.trans ((add_le_add_left m _).trans_eq (by ac_rfl))
  have right : z ≤ x+(a+b) := w.trans ((add_le_add_left r _).trans_eq (by ac_rfl))
  exact fun e => e.elim left.not_gt right.not_gt

lemma Estimates.equivalent {P : V → Prop} (h : Estimates A n N D W r)
    (k : Estimates P n N D W s) (hn : Exponential n N)
    (e : ∀ y < N, A y ↔ P y) : ¬ Apart (n*(D+D)) (W*r n 0) (W*s n 0) :=
  fun hbad => hbad.elim (h.monotone k hn (fun i hi => (e i hi).mp) le_rfl hn.range_pos).not_gt
    (k.monotone h hn (fun i hi => (e i hi).mpr) le_rfl hn.range_pos).not_gt

def HasFamilies (n N D W : V) : Prop :=
  ∀ P : V → V → Prop, 𝚺ᴬ₀.DefinableRel P → ∃ u, FamilyTree P n N N D W u

theorem HasFamilies.controlled (fam : HasFamilies n N D W) (hn : Exponential n N)
    (stable : StableControls n N M) (dM : 𝚺ᴬ₀.DefinableRel M) (dA : 𝚺ᴬ₀.DefinablePred A)
    {U : V → V} (act : BlockShear n N M U)
    (h : Estimates A n N D W r) (k : Estimates (fun y => A (U y)) n N D W s) :
    ¬ Apart ((n+2)*(n*(D+D))) (W*r n 0) (W*s n 0) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨T,dt,run⟩ := prefix_map hn dM
  have := dt.1
  have := dt.2
  obtain ⟨u,trees⟩ := fam (fun i y => A (T i y)) (by definability)
  have start := h.equivalent (trees.2 0 hn.range_pos).1 hn
    (fun y hy => iff_of_eq (congrArg A ((run 0 y).start hn hy).symm))
  have finish := (trees.2 n hn.lt).1.equivalent k hn (fun y hy => by
    have e : T n y = U y := word_ext hn (run n y).1 (act y hy).1
      (fun i hi => ((run n y).2 i hi).trans ((act y hy).2 i hi).symm)
    exact iff_of_eq (congrArg A e))
  have mid := trees.chain hn hn.lt (fun i hi => by
    obtain ⟨a,_,V',action,e⟩ := change_step hn stable run hi
    refine ⟨a,action.equal ?_ hn⟩
    intro y hy
    exact congrArg (fun z => (truthBit (A z) : V)) (e _ hy))
  rw [show (n+2)*(n*(D+D)) = n*(D+D)+n*(n*(D+D))+n*(D+D) by grind]
  exact apart_join (apart_join start mid) finish

end FFL.FirstOrder.Arithmetic.BoundedPrimes
