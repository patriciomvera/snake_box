import Compact
namespace Replay.Compact
abbrev Ref := Fin 32768 × Fin 32768
def encode : Nat → List Ref → Nat
  | _, [] => 0
  | i, (a,b)::xs => pack i a b (encode (i+1) xs)
def original : List Ref → Nat
  | [] => 0
  | (a,b)::xs => a.val + 32768*b.val + 1073741824 * original xs
theorem decode_encode (i : Nat) (xs : List Ref) :
    unpack xs.length i (encode i xs) = original xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons ab xs ih =>
    obtain ⟨a,b⟩ := ab
    obtain ⟨u,v⟩ := round i a b (encode (i+1) xs) a.isLt b.isLt
    rw [List.length_cons, unpack, encode, u, v, ih, original]
theorem sameRun (s : Store) (i : Nat) (xs : List Ref) :
    run xs.length s i (unpack xs.length i (encode i xs)) =
      run xs.length s i (original xs) := by
  rw [decode_encode]
#print axioms sameRun
end Replay.Compact
