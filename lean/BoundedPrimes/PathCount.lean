import BoundedPrimes.LetterSum

/-! All bounded tests have exact lazy-step counts. Reindex by one redundant high symbol and split off the first low symbol. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

noncomputable def pathCount (W : V → V → V → V) (b : V) (f : V → V) (i y : V) :=
  total b (fun z => f (W z i y))

namespace WordPaths

variable (paths : WordPaths hn L T W)
include paths

theorem count_defined (lb : Brief b) (df : DefinableBoundedFunction₁ f) :
    DefinableBoundedFunction₂ (pathCount W b f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  have := df.1
  have := df.2
  exact lb.family₂ (q := fun i y z => f (W z i y)) (by definability)

theorem count_zero (b : V) (f : V → V) (hy : y < N) : pathCount W b f 0 y = b*f y :=
  ((sum_constant b (f y)).congr
    (g := fun z => f (W z 0 y)) (fun z _ => by rw [paths.zero _ _ hy])).total_eq

theorem count_step (sh : ShiftFamily l N T) (hb : Exponential (4*L) b)
    (lb : Brief b) (df : DefinableBoundedFunction₁ f) (hi : i < L) :
    LazyStep N T (flipAt hn) (pathCount W b f i) (pathCount W b f (i+1)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  have := df.1
  have := df.2
  intro y hy
  let g := fun z => f (W z (i+1) y)
  let q := fun z a => g ((a+16*z)%b)
  have dg : DefinableBoundedFunction₁ g := by unfold g; definability
  have := dg.1
  have := dg.2
  have dq : DefinableBoundedFunction₂ q := by unfold q; definability
  have ds := lb.family (matrix_flip dq)
  have da : DefinableBoundedFunction₁ (fun z => g (z%b)) := by definability
  have lr := brief_sixteen (V := V)
  change 16*total b g = _
  rw [← lb.repeat_low lr dg,mul_comm b,lr.unpack lb da dq (fun _ _ _ _ => rfl),lb.swap lr dq]
  apply letter_sum hn T y ds
  intro a ha
  let v := letter hn T a y
  have step (z : V) (_ : z < b) : f (W z i v) = q z a := by
    unfold q g v
    rw [paths.reduce hb _ hy (succ_le_iff_lt.mpr hi),paths.first sh hb z ha hy hi]
  exact lb.identify (f := fun z => f (W z i v)) (by definability) step

theorem test (sh : ShiftFamily l N T) (hb : Exponential (4*L) b)
    (lb : Brief b) (dA : 𝚺ᴬ₀.DefinablePred A) :
    WalkTest N L b T (flipAt hn) (pathCount W b (fun y => truthBit (A y))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  exact ⟨paths.count_defined lb (bit_defined A),by
    intro i _ y _
    have d : 𝚺ᴬ₀.DefinablePred (fun z => A (W z i y)) := by definability
    have lt : pathCount W b (fun y => truthBit (A y)) i y ≤ b*1 :=
      (lb.tot (bit_defined (fun z => A (W z i y)))).bound (fun z _ => by
        dsimp only [truthBit]
        split <;> simp)
    simpa only [mul_one] using lt,
    fun i hi => paths.count_step sh hb lb (bit_defined A) hi⟩

end WordPaths

end FFL.FirstOrder.Arithmetic.BoundedPrimes
