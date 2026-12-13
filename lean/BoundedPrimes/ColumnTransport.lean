import BoundedPrimes.ColumnEquivalence

/-! A bounded relation on long pairs induces a deterministic short transition if it respects equality at one point. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

def PairMatch (F : WordField p) (w K h S t x y : V) : Prop :=
  SameColumns F w K h S t (x%K) (y%K) ∧ SameColumns F w K h S t (x/K) (y/K)

def Respects (F : WordField p) (w K h S : V) (D : V → V → V → Prop) : Prop :=
  ∀ t < p, ∀ i x x' y y', D i x y → D i x' y' →
    PairMatch F w K h S t x x' → PairMatch F w K h S t y y'

def PointImage (F : WordField p) (w K h S : V) (D : V → V → V → Prop) (t i a b : V) : Prop :=
  ∃ x < K*K, ∃ y < K*K, D i x y ∧ ColumnPair F w K h S t x a ∧ ColumnPair F w K h S t y b

def PointUpdate (F : WordField p) (w K h S : V) (D : V → V → V → Prop) (t i a b : V) : Prop :=
  PointImage F w K h S D t i a b ∨ (b = 0 ∧ ¬ ∃ v < S*S, PointImage F w K h S D t i a v)

theorem point_update_defined (F : WordField p) (w K h S : V) (dD : 𝚺ᴬ₀.DefinableRel₃ D) :
    𝚺ᴬ₀.DefinableRel₄ (PointUpdate F w K h S D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have : 𝚺ᴬ₀.DefinableRel₄ (PointImage F w K h S D) := by
    unfold PointImage
    definability
  unfold PointUpdate
  definability

namespace ColumnSpace

variable (R : ColumnSpace p w K h S)
include R

lemma match_of_common (ha : a < S*S)
    (u : ColumnPair F w K h S t x a) (v : ColumnPair F w K h S t y a) :
    PairMatch F w K h S t x y :=
  ⟨⟨_,mod_lt a R.state.range_pos,u.1,v.1⟩,⟨_,div_lt_of_lt_mul ha,u.2,v.2⟩⟩

lemma match_unique (ht : t < p) (e : PairMatch F w K h S t x y)
    (ha : a < S*S) (hb : b < S*S)
    (u : ColumnPair F w K h S t x a) (v : ColumnPair F w K h S t y b) : a = b := by
  have lo := R.same_unique ht e.1 (mod_lt a R.state.range_pos) (mod_lt b R.state.range_pos) u.1 v.1
  have hi := R.same_unique ht e.2 (div_lt_of_lt_mul ha) (div_lt_of_lt_mul hb) u.2 v.2
  exact (div_add_mod a S).symm.trans (by rw [lo,hi,div_add_mod])

theorem point_transition (res : Respects F w K h S D) (t : V) (ht : t < p) :
    Transition (PointUpdate F w K h S D t) (S*S) := by
  intro i a ha
  by_cases ex : ∃ b < S*S, PointImage F w K h S D t i a b
  · obtain ⟨b,hb,g⟩ := ex
    refine ⟨b,⟨hb,.inl g⟩,?_⟩
    rintro c ⟨hc,f|⟨_,no⟩⟩
    · obtain ⟨x,_,y,_,d,u,v⟩ := f
      obtain ⟨x',_,y',_,d',u',v'⟩ := g
      exact R.match_unique ht (res t ht i x x' y y' d d' (R.match_of_common ha u u')) hc hb v v'
    · exact (no ⟨b,hb,g⟩).elim
  · refine ⟨0,⟨mul_pos R.state.range_pos R.state.range_pos,.inr ⟨rfl,ex⟩⟩,?_⟩
    rintro c ⟨hc,f|⟨eq,_⟩⟩
    · exact (ex ⟨c,hc,f⟩).elim
    · exact eq

end ColumnSpace

end FFL.FirstOrder.Arithmetic.BoundedPrimes
