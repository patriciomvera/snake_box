import ForestExtremalGeometry

namespace SnakeForestOrbit
open SnakeCut SnakeJointNormal SnakePairPacking

def permute {n : Nat} (p : Fin n → Fin n) (w : Word n) : Word n := w ∘ p

theorem permute_iso {n : Nat} (p : Fin n → Fin n) (inj : Function.Injective p)
    (surj : Function.Surjective p) : Isometry (permute p) := by
  constructor
  · intro a b eq
    funext i
    obtain ⟨j,rfl⟩ := surj i
    exact congrFun eq j
  · intro a b
    constructor
    · rintro ⟨i,h,stay⟩
      refine ⟨p i,h,?_⟩
      intro j hne
      obtain ⟨k,rfl⟩ := surj j
      exact stay k (fun eq => hne (congrArg p eq))
    · rintro ⟨i,h,stay⟩
      obtain ⟨j,rfl⟩ := surj i
      exact ⟨j,h,fun k hne => stay (p k) (fun eq => hne (inj eq))⟩

def decode (v : Nat) : Word 6 := fun i => v.testBit i.val

theorem decode_packed (w : Word 6) : decode (pack w) = w := by
  funext i
  exact pack_bit w i

def move (p : Fin 6 → Fin 6) (mask : Nat) (w : Word 6) : Word 6 :=
  translate (decode mask) (permute p w)

theorem move_iso (p : Fin 6 → Fin 6) (t : Nat) (inj : Function.Injective p)
    (surj : Function.Surjective p) : Isometry (move p t) := by
  have i := permute_iso p inj surj
  have j := translate_isometry (decode t)
  exact ⟨j.1.comp i.1,fun a b => (j.2 _ _).trans (i.2 a b)⟩

def OrbitImage (p : Fin 6 → Fin 6) (t source target : Nat) : Prop :=
  ∀ v : Fin 64, source.testBit v.val =
    target.testBit (pack (move p t (decode v.val)))

theorem image_sound {p : Fin 6 → Fin 6} {t source target : Nat}
    (h : OrbitImage p t source target) (w : Word 6) :
    source.testBit (pack w) = target.testBit (pack (move p t w)) := by
  have e := h ⟨pack w,pack_lt w⟩
  change source.testBit (pack w) = target.testBit (pack (move p t (decode (pack w)))) at e
  rwa [decode_packed] at e

#print axioms move_iso
#print axioms image_sound
end SnakeForestOrbit
