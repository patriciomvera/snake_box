import Rows003456
import Rows012447
import Rows013446
import Rows012456
import Rows033455
import Rows123444
import Rows344456
import Rows112446
import Rows133445
import Routes
open Census SnakeCut SnakeOneCrossing Q7.Orbit012347 Batch
def ExactOdd : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    let p := q ⟨a,by omega⟩
    let v := q ⟨a+1+b+1,by omega⟩
    let x := q ⟨a+1+b+1+c,by omega⟩
    let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
    let code := fun i => 4 * (v i).toNat + 2 * (x i).toNat + (y i).toNat
    b ≤ d → (∀ i, p i = false) → (∀ i j, i < j → code i ≤ code j) →
    (b+d) % 2 = 1 → False
theorem exactOdd (done : ∀ v ∈ targets, SetClosed v (fun _ => True)) : ExactOdd := by
  intro s q inj adj a b c d e len hb hc hd sh _ _ _ _ _ _ _ _ par
  let p : Path := fun i => (s i,q i)
  have ord : Good p := ⟨fun i j h => inj i j (congrArg Prod.fst h) (congrArg Prod.snd h),adj⟩
  have seq : Shape p a b c d e := by
    rw [List.ofFn_succ,List.replicate_succ] at sh
    simp only [List.cons_append,List.cons.injEq] at sh
    change (List.ofFn fun i : Fin 51 => s i.succ) = List.replicate a (s 0) ++ List.replicate (b+1) (!(s 0)) ++ List.replicate (c+1) (s 0) ++ List.replicate (d+1) (!(s 0)) ++ List.replicate (e+1) (s 0)
    rw [sh.1]
    exact sh.2
  obtain ⟨f,_,good,shape,row⟩ := oddCover p a b c d e len ord seq hb hc hd par (facingIndependent p a b c d e len ord seq hb hc hd)
  exact routeOdd _ done _ row _ a b c d e len good shape hb hc hd trivial rfl
#print axioms exactOdd

namespace OddArchive
theorem nine (B : Nat → Prop) : ∀ v ∈ targets, SetClosed v B :=
  (consAll (fun u eq => Q7.Orbit003456.setDonor u eq B) (consAll (fun u eq => Q7.Orbit012447.setDonor u eq B) (consAll (fun u eq => Q7.Orbit013446.setDonor u eq B) (consAll (fun u eq => Q7.Orbit012456.setDonor u eq B) (consAll (fun u eq => Q7.Orbit033455.setDonor u eq B) (consAll (fun u eq => Q7.Orbit123444.setDonor u eq B) (consAll (fun u eq => Q7.Orbit344456.setDonor u eq B) (consAll (fun u eq => Q7.Orbit112446.setDonor u eq B) (consAll (fun u eq => Q7.Orbit133445.setDonor u eq B) (by simp))))))))))

theorem complete : ExactOdd := exactOdd (nine _)
#print axioms complete
end OddArchive
