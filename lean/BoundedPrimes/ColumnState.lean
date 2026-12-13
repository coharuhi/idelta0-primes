import BoundedPrimes.CoefficientColumns

/-! An evaluation state at a point consists of w field elements. Agreement at all points uniquely determines the long binary word. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}


variable {S h m q r d : V} {F : WordField p}

structure ColumnSpace (p w K h S : V) : Prop extends PolySpace p w K h where
  width : 0 < w
  state : Exponential (w*w) S
  short : Brief p
  degree : h < p
  gt : 1 < p

def AtColumn (F : WordField p) (w K h x i t y : V) : Prop :=
  ∃ a < K, CoeffColumn p w h x i a ∧ F.Evaluates w K (h+1) a t y

def ColumnState (F : WordField p) (w K h x t z : V) : Prop :=
  ∀ i < w, AtColumn F w K h x i t (slot w p z i)

instance atColumn_defined (F : WordField p) (w K h x : V) :
    𝚺ᴬ₀.DefinableRel₃ (AtColumn F w K h x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold AtColumn CoeffColumn
  definability

instance columnState_defined (F : WordField p) (w K h : V) :
    𝚺ᴬ₀.DefinableRel₃ (ColumnState F w K h) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ColumnState AtColumn CoeffColumn
  definability

namespace ColumnSpace

variable (R : ColumnSpace p w K h S)
include R

theorem point (F : WordField p) (x i : V) (ht : t < p) :
    ∃! y, y < p ∧ AtColumn F w K h x i t y := by
  obtain ⟨a,⟨ha,ca⟩,ua⟩ := R.column R.gt x i
  obtain ⟨y,⟨hy,e⟩,uy⟩ := F.evaluate_unique R.hp R.hk le_rfl ht a
  refine ⟨y,⟨hy,_,ha,ca,e⟩,?_⟩
  rintro z ⟨hz,b,hb,cb,v⟩
  rw [ua b ⟨hb,cb⟩] at v
  exact uy z ⟨hz,v⟩

theorem pack (F : WordField p) (x : V) (ht : t < p) :
    ∃! z, z < S ∧ ColumnState F w K h x t z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel (fun i y => AtColumn F w K h x i t y) := by definability
  obtain ⟨z,hz,g⟩ := slot_pack (F := fun i y => AtColumn F w K h x i t y)
    R.hp R.state (fun i _ => (R.point F x i ht).exists)
  refine ⟨z,⟨hz,g⟩,?_⟩
  intro u hu
  exact slot_ext R.hp R.state hu.1 hz (fun i hi =>
    (R.point F x i ht).unique ⟨slot_lt R.hp _ _,hu.2 i hi⟩ ⟨slot_lt R.hp _ _,g i hi⟩)

theorem agree (hx : x < K) (hy : y < K)
    (same : ∀ t < p, ∃ z, ColumnState F w K h x t z ∧ ColumnState F w K h y t z) : x = y := by
  apply column_ext (p := p) R.width R.hk hx hy
  intro i hi
  obtain ⟨a,⟨ha,ca⟩,ua⟩ := R.column R.gt x i
  obtain ⟨b,⟨hb,cb⟩,ub⟩ := R.column R.gt y i
  have e : a = b := by
    apply R.eval_ext F R.short R.degree ha hb
    intro t ht
    obtain ⟨z,s,u⟩ := same t ht
    obtain ⟨a',ha',ca',sa⟩ := s i hi
    obtain ⟨b',hb',cb',sb⟩ := u i hi
    rw [ua a' ⟨ha',ca'⟩] at sa
    rw [ub b' ⟨hb',cb'⟩] at sb
    exact ⟨_,slot_lt R.hp z i,sa,sb⟩
  exact ⟨a,ca,e.symm ▸ cb⟩

end ColumnSpace

end FFL.FirstOrder.Arithmetic.BoundedPrimes
