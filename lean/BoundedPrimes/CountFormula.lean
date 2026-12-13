import BoundedPrimes.SlotFormula

/-!
Expose agreement counts as a bounded arithmetic graph. The correctness
proof connects the relational sum schema with the model's running sums.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {X w : V} {P : V → Prop}

/-- The algorithmic sum graph for an indicator agrees with CountOf. -/
theorem counted_iff [𝚺ᴬ₀.DefinablePred P]
    {φ : ArithmeticSemiformula ℕ 2} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ)
    (env : ℕ → V) (eq : ∀ i v, φ.Eval ![i,v] env ↔ v = truthBit (P i))
    (h : CountRoom X a) (short : w ≤ (log X)^a) (u : V) :
    PolySum (fun i v => φ.Eval ![i,v] env) a 0 X w u ↔ CountOf w P u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have input : Entries (fun i v => φ.Eval ![i,v] env) w (X^(0+1 : ℕ)) := by
    intro i _
    exact ⟨_, ⟨h.bit (P i), (eq i _).mpr rfl⟩, fun _ e => (eq i _).mp e.2⟩
  have core := (poly_correct hφ env h.pos (cutoff_step (c := 0) h.cutoff_le) short input).1
  have := poly_uniform hφ a 0 X env
  obtain ⟨_, ⟨R, hr, rfl⟩, _⟩ := count_exists (P := P) h short
  have := hr.bounded
  have := hr.formula
  have dr : 𝚺ᴬ₀.DefinableRel (fun i v => v = R i) := by definability
  have alt : PrefixSum (fun i v => φ.Eval ![i,v] env) w (X^(0+1 : ℕ)) (fun i v => v = R i) := by
    refine ⟨fun i _ => ⟨R i, rfl, fun _ e => e⟩, hr.zero.symm, ?_⟩
    rintro i hi x _ hit _ rfl
    rw [hr.next i hi, (eq i x).mp hit]
  have same (y : V) (hy : PolySum (fun i v => φ.Eval ![i,v] env) a 0 X w y) : y = R w :=
    core.agree alt input le_rfl hy rfl
  constructor
  · intro hu
    rw [same _ hu]
    exact hr.sums
  · intro hu
    obtain ⟨y, hy⟩ := (core.total w le_rfl).exists
    rwa [Sums.unique hu hr.sums, ← same _ hy]

def agreementFormula (a : ℕ) : ArithmeticSemiformula ℕ 7 :=
  “k Q x y X w u. !(expose (expose (expose (expose (polyFormula agreeBit a 0)))))
    y x Q k X w u”

theorem agreement_bounded (a : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (agreementFormula a) := by
  simp [agreementFormula, poly_bounded agreeBit_bounded]

theorem eval_agreementFormula (h : CountRoom X a) (short : w ≤ (log X)^a)
    (k Q x y u : V) (env : ℕ → V) :
    (agreementFormula a).Eval ![k,Q,x,y,X,w,u] env ↔ CountOf w (Agrees k Q x y) u := by
  simp only [agreementFormula, Semiformula.eval_substs]
  simpa [eval_expose, eval_polyFormula, Matrix.comp_vecCons''] using
    counted_iff (P := Agrees k Q x y) agreeBit_bounded
      (k :>ₙ Q :>ₙ x :>ₙ y :>ₙ env) (fun i v => eval_agreeBit k Q x y i v env) h short u

end FFL.FirstOrder.Arithmetic.BoundedPrimes
