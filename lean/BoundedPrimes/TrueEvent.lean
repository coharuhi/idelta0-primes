import BoundedPrimes.CurveVariance
import BoundedPrimes.ShiftedScore

/-! On the true restriction the packed test event is precisely the predictor's sign selection at the curve point. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)


variable {f : V → V} {x : V → V → V}

theorem true_event (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hK : Exponential (w*n) K) (small : ∀ i < P, f i < p)
    (hx : F.Samples w m P y x) (ra : F.Restriction f w m P K n y q a)
    (G H : V → Prop) {t v : V} (ht : t < p-1) (hv : v < p) :
    F.Event G H w m P K n y q a (v+p*t) ↔
      Select (F.Encoded f P) G H (x q t+P*v) := by
  have ht' := (F.nonzero_point ht).1
  obtain ⟨z,hz,cz,ev⟩ := ra _ ht'
  have eq := F.sample_unique hp hP hx ht hz cz
  subst z
  have sx := hx q t ht
  have hi : testPoint p (v+p*t) = 1+t := by
    rw [testPoint,high_pack hv,add_comm]
  unfold Event Select Encoded
  rw [hi,low_pack hv,low_pack sx.1,high_pack sx.1]
  constructor
  · rintro ⟨i,hi,u,hu,ci,eu,h⟩
    have := F.sample_unique hp hP hx ht hi ci
    subst i
    have := (F.evaluate_unique hp hK le_rfl ht' a).unique ⟨hu,eu⟩ ⟨small _ sx.1,ev⟩
    subst u
    exact h
  · exact fun h => ⟨_,sx.1,_,small _ sx.1,sx.2,ev,h⟩

theorem event_tally (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hK : Exponential (w*n) K) (small : ∀ i < P, f i < p)
    (hx : F.Samples w m P y x) (dx : DefinableBoundedFunction₂ x)
    (ra : F.Restriction f w m P K n y q a) (l : Brief p)
    [Bounded₁ f] [𝚺ᴬ₀.DefinableFunction₁ f]
    (G H : V → Prop) [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H] :
    CountOf (testSize p) (F.Event G H w m P K n y q a)
      (total (p-1) (fun t => votes p P (Select (F.Encoded f P) G H) (x q t))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dx.1
  have := dx.2
  have r := l.mono (sub_le_self p 1)
  have de : 𝚺ᴬ₀.DefinablePred (fun i => F.Event G H w m P K n y q a i) := by definability
  have ds : 𝚺ᴬ₀.DefinableRel (fun t v =>
      Select (F.Encoded f P) G H (x q t+P*v)) := by definability
  have h := l.unpack r (bit_defined (fun i => F.Event G H w m P K n y q a i))
    (bit_matrix (fun t v => Select (F.Encoded f P) G H (x q t+P*v)))
    (fun _ hv _ ht => congrArg _ (propext (F.true_event hp hP hK small hx ra G H ht hv)))
  exact h ▸ (l.mul r).choose_count (fun i => F.Event G H w m P K n y q a i)

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
