import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 62129856929839) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 3457353) (lf 100616656707747) (lf 100616656707747)) (lf 4094124077) (lf 122609976533143)) (node (node (lf 30238247673875) (lf 16712130775) (lf 30238247673875) (lf 30238247673875)) (node (lf 1053944579064430763) (lf 3342701) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557171377) (lf 53332690001951)) (node (node (lf 10404368998033204142098) (lf 3195139) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106114751766697) (lf 102266795671606) (lf 106114751766697) (lf 106114751766697)) (lf 126458200178887) (lf 59930162520133)) (node (node (lf 10625612834976808796184) (lf 3309863) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362543159) (lf 138553498501216) (lf 4362543159) (lf 4362543159)) (lf 14027448519) (lf 61030076801067))) (node (node (node (lf 1417373) (lf 1080995317913796782) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 3391829) (lf 22542605918217) (lf 22542605918217)) (lf 139100906021037) (lf 136903762026649)) (node (node (lf 118208171548823) (lf 136905775456441) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906218155) (lf 3424627) (lf 15906218155) (lf 15906218155)) (lf 5570617411) (lf 1008928926440472734)) (node (node (lf 1946378261) (lf 3178765) (lf 1946378261) (lf 1946378261)) (node (lf 12550856883) (lf 123157785346106) (lf 12550856883) (lf 12550856883)) (lf 12175256455500821782594) (lf 130307497435301)) (node (node (lf 1335331) (lf 3178801) (lf 1335331) (lf 1335331)) (node (lf 35737953443865) (lf 1917034) (lf 35737953443865) (lf 35737953443865)) (lf 7583965261) (lf 1071986469458493610))) (node (node (node (lf 5570207763) (lf 132507192107217) (lf 5570207763) (lf 5570207763)) (node (lf 128104447402121) (lf 3342685) (lf 128104447402121) (lf 128104447402121)) (lf 34638576148511) (lf 104576584825607806998102042)) (node (node (lf 18143619751945) (lf 8255135803) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228243495) (lf 3391869) (lf 4228243495) (lf 4228243495)) (lf 55531042021443) (lf 141302345490593)) (node (node (lf 1302559) (lf 3227925) (lf 1302559) (lf 1302559)) (node (lf 1387141674337452052) (lf 136352327729216) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 1053962173398212802) (lf 135805726957799)) (node (node (lf 8338730055520019054755) (lf 3227961) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1116998273120780456) (lf 6107586627) (lf 68727060930637))) (node (node (node (lf 1946329107) (lf 8892402629997261095088) (lf 1946329107) (lf 1946329107)) (node (lf 58827831861283) (lf 3424613) (lf 58827831861283) (lf 58827831861283)) (lf 860289795624386718) (lf 68725718605853)) (node (node (lf 119309428007061) (lf 141304224751841) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737416622121) (lf 128653061865496) (lf 35737416622121) (lf 35737416622121)) (lf 5839052867) (lf 6913024067)) (node (node (lf 10671579287) (lf 3490077) (lf 10671579287) (lf 10671579287)) (node (lf 105015777091751) (lf 126458199326806) (lf 105015777091751) (lf 105015777091751)) (lf 14027432133) (lf 136905372803301)) (node (node (lf 125355601207458) (lf 3506497) (lf 125355601207458) (lf 125355601207458)) (lf 103916399648923) (lf 118761551593620) (lf 139104396091621)))) (node (node (node (node (lf 1597587) (lf 61030076833839) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 3260747) (lf 127005875314855) (lf 127005875314855)) (lf 68723570860061) (lf 1108007568621101206)) (node (node (lf 47832447000599) (lf 16577650871) (lf 47832447000599) (lf 47832447000599)) (node (lf 3020251173) (lf 3285391) (lf 3020251173) (lf 3020251173)) (lf 141300197728417) (lf 12913153249393488019486)) (node (node (lf 102814874558611) (lf 3293443) (lf 102814874558611) (lf 102814874558611)) (node (lf 864788446912544936) (lf 123157516910646) (lf 864788446912544936) (lf 864788446912544936)) (lf 5436383241) (lf 1603340847750594628)) (node (node (lf 123705863954589) (lf 3457321) (lf 123705863954589) (lf 123705863954589)) (node (lf 35737953558569) (lf 131956697071716) (lf 35737953558569) (lf 35737953558569)) (lf 14966972619) (lf 109411845445267746617638954))) (node (node (node (lf 385055) (lf 1974385) (lf 385055) (lf 385055)) (node (lf 89462576903014139050622984) (lf 3539285) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 864795044787617948) (lf 1117012018962530456)) (node (node (lf 118209782145171) (lf 141303956054201) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992677) (lf 3252619) (lf 12684992677) (lf 12684992677)) (lf 13356277955) (lf 53332690051105)) (node (node (lf 6241394717) (lf 3293453) (lf 6241394717) (lf 6241394717)) (node (lf 12550824083) (lf 131953878499386) (lf 12550824083) (lf 12550824083)) (lf 120410416455883) (lf 1062975421309026468)) (node (node (lf 2886000675) (lf 3375413) (lf 2886000675) (lf 2886000675)) (node (lf 94300641436780481776779288) (lf 138555109113976) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 132506252353743) (lf 62129722712165))) (node (node (node (lf 5570256915) (lf 141303419363505) (lf 5570256915) (lf 5570256915)) (node (lf 128104447385737) (lf 3318163) (lf 128104447385737) (lf 128104447385737)) (lf 11732412989545260630046) (lf 14899962010)) (node (node (lf 10330428900450345598984) (lf 68726792364093) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11879702699) (lf 3506557) (lf 11879702699) (lf 11879702699)) (lf 55531042086981) (lf 1153045214564909264)) (node (node (lf 6375612447) (lf 3227927) (lf 6375612447) (lf 6375612447)) (node (lf 1499191) (lf 119860995244116) (lf 1499191) (lf 1499191)) (lf 6241755211) (lf 9076870068535266394310)) (node (node (lf 3020202019) (lf 3522875) (lf 3020202019) (lf 3020202019)) (lf 1531963) (lf 51132995625029) (lf 110016382146554406048989228))) (node (node (node (lf 5704458261) (lf 1007715) (lf 5704458261) (lf 5704458261)) (node (lf 10994736881380184383522) (lf 3359079) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 35738356162593) (lf 68725987057741)) (node (node (lf 7969822190145161576596) (lf 141304224555201) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 62125695672361) (lf 1245208) (lf 62125695672361) (lf 62125695672361)) (lf 6912925767) (lf 106993846205060452603936802)) (node (node (lf 14966579351) (lf 3244321) (lf 14966579351) (lf 14966579351)) (node (lf 135802102669479) (lf 138552827412566) (lf 135802102669479) (lf 135802102669479)) (lf 1695823) (lf 1117024664621465828)) (node (node (lf 30239321546787) (lf 3391811) (lf 30239321546787) (lf 30239321546787)) (lf 105015911211163) (lf 52232641470535) (lf 139104396091565)))) (node (node (node (node (lf 2751668233) (lf 132507192090855) (lf 2751668233) (lf 2751668233)) (node (lf 127005875364007) (lf 3359055) (lf 127005875364007) (lf 127005875364007)) (lf 68723839311917) (lf 123709622509781)) (node (node (lf 47832447049751) (lf 25233924152) (lf 47832447049751) (lf 47832447049751)) (node (lf 7315267629) (lf 3408241) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 123710025195679)) (node (node (lf 120407194820755) (lf 3449251) (lf 120407194820755) (lf 120407194820755)) (node (lf 450611) (lf 131953610063926) (lf 450611) (lf 450611)) (lf 180325276237832) (lf 130307766132963)) (node (node (lf 106113677893785) (lf 3195179) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524279136297) (lf 128658296356966) (lf 66524279136297) (lf 66524279136297)) (lf 16040845519) (lf 131407546245323))) (node (node (node (lf 1433759) (lf 1657386792662171728) (lf 1433759) (lf 1433759)) (node (lf 10920724719606218129416) (lf 3473751) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1135012671898615964) (lf 52233044189267)) (node (node (lf 963870386017198226) (lf 1153058410315055288) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1433647) (lf 3449251) (lf 1433647) (lf 1433647)) (lf 15235342531) (lf 1585320401457348640)) (node (node (lf 85837127663781805736280084) (lf 3244303) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3825623061) (lf 116561118134336) (lf 3825623061) (lf 3825623061)) (lf 129207314784459) (lf 61029808365607)) (node (node (lf 11208532131) (lf 3506485) (lf 11208532131) (lf 11208532131)) (lf 101717107875993) (lf 131956429430988) (lf 68726792478821))) (node (node (node (lf 12013707411) (lf 141303419347153) (lf 12013707411) (lf 12013707411)) (node (lf 8560081976655523119240) (lf 3440993) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691372719) (lf 53332555817045)) (node (node (lf 119307280507029) (lf 1711436585126035516) (lf 119307280507029) (lf 119307280507029)) (node (lf 11745452199) (lf 100065759117336) (lf 11745452199) (lf 11745452199)) (lf 125908377182403) (lf 9445746397715736690848)) (node (node (lf 4228112407) (lf 3424537) (lf 4228112407) (lf 4228112407)) (node (lf 11437260579666835947558) (lf 128657088397396) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315529805) (lf 9076870068535266164902)) (node (node (lf 6778331173) (lf 3211583) (lf 6778331173) (lf 6778331173)) (lf 94902964506261946789871642) (lf 1531274456545771588) (lf 139104396091627))) (node (node (node (lf 117108257235091) (lf 811059) (lf 117108257235091) (lf 117108257235091)) (node (lf 129204227498147) (lf 3506535) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779502624) (lf 105180088500219139439820828)) (node (node (lf 1269787) (lf 141303419248833) (lf 1269787) (lf 1269787)) (node (lf 11216124826914795126824) (lf 116559507521576) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 12027736550504854511682) (lf 15369789603)) (node (node (lf 53328528793629) (lf 3359011) (lf 53328528793629) (lf 53328528793629)) (node (lf 135801968320663) (lf 136354072559706) (lf 135801968320663) (lf 135801968320663)) (lf 7449747535) (lf 1117024664621449384)) (node (node (lf 56628540153895) (lf 3342661) (lf 56628540153895) (lf 56628540153895)) (lf 855787295844155546) (lf 1540282755446358086) (lf 9298240007368016167084)))) (node (node (node (node (lf 368669) (lf 132507192058031) (lf 368669) (lf 368669)) (node (lf 1035927981531660455) (lf 3342673) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 95509714830349899919622172) (lf 123709622509721)) (node (node (lf 87421443301523) (lf 141303956300009) (lf 87421443301523) (lf 87421443301523)) (node (lf 90673421238059478307651620) (lf 3506545) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 4765294659) (lf 122610245099679)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959873587) (lf 105565599039546) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 125909316706469)) (node (node (lf 864779649745649816) (lf 3457325) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8120705081) (lf 1884262) (lf 8120705081) (lf 8120705081)) (lf 6510223439) (lf 131407411765419))) (node (node (node (lf 1204243) (lf 1657386792661942320) (lf 1204243) (lf 1204243)) (node (lf 128104447402149) (lf 3391835) (lf 128104447402149) (lf 128104447402149)) (lf 35738356244511) (lf 104576584825608357357961290)) (node (node (lf 18143619768341) (lf 8389615707) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449485359) (lf 3187075) (lf 7449485359) (lf 7449485359)) (lf 5704818755) (lf 141302345490649)) (node (node (lf 10805813397) (lf 3358995) (lf 10805813397) (lf 10805813397)) (node (lf 4094107685) (lf 125357211287616) (lf 4094107685) (lf 4094107685)) (lf 129207314768067) (lf 1612345298024710182)) (node (node (lf 12013854883) (lf 3424567) (lf 12013854883) (lf 12013854883)) (lf 136902151184553) (lf 5704933395) (lf 68726792478765))) (node (node (node (lf 801725406134829203) (lf 141303419314353) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1400875) (lf 3539297) (lf 1400875) (lf 1400875)) (lf 864796144299327662) (lf 51133398294605)) (node (node (lf 119309428007063) (lf 17181941948) (lf 119309428007063) (lf 119309428007063)) (node (lf 16040452263) (lf 117657945423896) (lf 16040452263) (lf 16040452263)) (lf 125358554259650) (lf 7181475939)) (node (node (lf 10805829787) (lf 3162395) (lf 10805829787) (lf 10805829787)) (node (lf 11437260579116744491030) (lf 1736788) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 100344827939109294114947140) (lf 128108608659625)) (node (node (lf 125905424130211) (lf 3375425) (lf 125905424130211) (lf 125905424130211)) (lf 94905178124557991190806554) (lf 119311307415701) (lf 130307900350669))) (node (node (node (lf 116558434312338) (lf 2023603) (lf 116558434312338) (lf 116558434312338)) (node (lf 129205167055019) (lf 3441003) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744825) (lf 53332690034775)) (node (node (lf 50029859659795) (lf 1157563658807279808) (lf 50029859659795) (lf 50029859659795)) (node (lf 132503030849709) (lf 131952670539816) (lf 132503030849709) (lf 132503030849709)) (lf 127008023109831) (lf 15772442819)) (node (node (lf 35736342732825) (lf 3309861) (lf 35736342732825) (lf 35736342732825)) (node (lf 9076626847213796245654) (lf 126458870415456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449731143) (lf 61030211084363)) (node (node (lf 10846928735012546469922) (lf 3342663) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 4362575931) (lf 12617996332616565440534) (lf 9298240007367613317292))))) (node (node (node (node (node (lf 548883) (lf 62129856897103) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 3490121) (lf 127004935774371) (lf 127004935774371)) (lf 4094124061) (lf 135804653068439)) (node (node (lf 47830433718291) (lf 16712130743) (lf 47830433718291) (lf 47830433718291)) (node (lf 1053944578930204834) (lf 3162479) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115557171361) (lf 52232909938767)) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (node (lf 132503030833321) (lf 105565330604086) (lf 132503030833321) (lf 132503030833321)) (lf 5436399685) (lf 59930162520101)) (node (node (lf 10625756950164884652056) (lf 3375401) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 3825655849) (lf 1835104) (lf 3825655849) (lf 3825655849)) (lf 14966989007) (lf 58830516477995))) (node (node (node (lf 1679517) (lf 1080995317913600174) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 3424597) (lf 26940786663433) (lf 26940786663433)) (lf 139100906021021) (lf 136904298930329)) (node (node (lf 118209782161559) (lf 136905775325369) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879686309) (lf 3473779) (lf 11879686309) (lf 11879686309)) (lf 6644359235) (lf 1004422578034032798)) (node (node (lf 6241361947) (lf 3195149) (lf 6241361947) (lf 6241361947)) (node (lf 12282388643) (lf 125356808634426) (lf 12282388643) (lf 12282388643)) (lf 12175328513094859710530) (lf 1062977070778040516)) (node (node (lf 2617548835) (lf 3211569) (lf 2617548835) (lf 2617548835)) (node (lf 66524816023593) (lf 136355548954736) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192781) (lf 1062978719843958954))) (node (node (node (lf 1812127763) (lf 132507192107185) (lf 1812127763) (lf 1812127763)) (node (lf 101716705222821) (lf 3162463) (lf 101716705222821) (lf 101716705222821)) (lf 11732417495893935570974) (lf 122610245001371)) (node (node (lf 31338296188937) (lf 13946297033705294348346) (lf 31338296188937) (lf 31338296188937)) (node (lf 7449468967) (lf 3416479) (lf 7449468967) (lf 7449468967)) (lf 5704884293) (lf 141302345441489)) (node (node (lf 2214846491) (lf 3277077) (lf 2214846491) (lf 2214846491)) (node (lf 1387139474911428628) (lf 138551351017536) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 1679437) (lf 131407277777095)) (node (node (lf 1351717) (lf 3359035) (lf 1351717) (lf 1351717)) (lf 1116998273120780440) (lf 6107586579) (lf 68727060930605))) (node (node (node (lf 5704425491) (lf 9445818464107209818288) (lf 5704425491) (lf 5704425491)) (node (lf 10994520702001000833058) (lf 3457381) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1581121) (lf 53332555767885)) (node (node (lf 119309428072601) (lf 141304224751809) (lf 119309428072601) (lf 119309428072601)) (node (lf 62125695688745) (lf 131951596797976) (lf 62125695688745) (lf 62125695688745)) (lf 6912794691) (lf 6913024035)) (node (node (lf 12819095707) (lf 3522847) (lf 12819095707) (lf 12819095707)) (node (lf 105015777091735) (lf 128657222615126) (lf 105015777091735) (lf 105015777091735)) (lf 15906513101) (lf 132506789388457)) (node (node (lf 125355869642914) (lf 3522881) (lf 125355869642914) (lf 125355869642914)) (lf 103916399583387) (lf 14295793812) (lf 132507057823949)))) (node (node (node (node (lf 1597603) (lf 13503521126143666798638) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 3342667) (lf 100617059360931) (lf 100617059360931)) (lf 4362575917) (lf 1108004270018969750)) (node (node (lf 30238650327059) (lf 1117028512710705334) (lf 30238650327059) (lf 30238650327059)) (node (lf 7315234859) (lf 3309935) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 12913148743045081579550)) (node (node (lf 120407060603027) (lf 3326211) (lf 120407060603027) (lf 120407060603027)) (node (lf 1080961229026328744) (lf 125356540198966) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 180325276237892) (lf 1603340847750594596)) (node (node (lf 106113677910169) (lf 3506473) (lf 106113677910169) (lf 106113677910169)) (node (lf 35737953558553) (lf 136354743648356) (lf 35737953558553) (lf 35737953558553)) (lf 16040714443) (lf 109412288176133265261412394))) (node (node (node (lf 647199) (lf 62129856946257) (lf 647199) (lf 647199)) (node (lf 10920724719606218145828) (lf 3359063) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1135012671898730668) (lf 1117015867454570648)) (node (node (lf 118209782210711) (lf 136904835801273) (lf 118209782210711) (lf 118209782210711)) (node (lf 15906218149) (lf 3375481) (lf 15906218149) (lf 15906218149)) (lf 13624713411) (lf 53332689952801)) (node (node (lf 4093878293) (lf 3326221) (lf 4093878293) (lf 4093878293)) (node (lf 837769598262853778) (lf 136351925076026) (lf 837769598262853778) (lf 837769598262853778)) (lf 129206509478091) (lf 1062977070777794724)) (node (node (lf 3422871587) (lf 3391797) (lf 3422871587) (lf 3422871587)) (node (lf 106115288719529) (lf 2031736) (lf 106115288719529) (lf 106115288719529)) (lf 132506252353741) (lf 68727060930667))) (node (node (node (lf 82814444134824463330082835) (lf 141303419347177) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 128105521225897) (lf 3342687) (lf 128105521225897) (lf 128105521225897)) (lf 106115691405495) (lf 122060489179290)) (node (node (lf 10330428900450345582600) (lf 1711436586065690716) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879702695) (lf 3539325) (lf 11879702695) (lf 11879702695)) (lf 11953940565911115702338) (lf 1013431976446263456)) (node (node (lf 2080595991) (lf 3277079) (lf 2080595991) (lf 2080595991)) (node (lf 31339772698647) (lf 123159530176596) (lf 31339772698647) (lf 31339772698647)) (lf 7315497035) (lf 9076870068535266394278)) (node (node (lf 6778298403) (lf 3178813) (lf 6778298403) (lf 6778298403)) (lf 34638710399019) (lf 51132995624981) (lf 110016824881924623630434348))) (node (node (node (lf 5704491029) (lf 1007699) (lf 5704491029) (lf 5704491029)) (node (lf 102816082665643) (lf 3408231) (lf 102816082665643) (lf 102816082665643)) (lf 96716463925156082222497824) (lf 68725987057693)) (node (node (lf 7969822186296669536392) (lf 141303956250849) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 62126769446957) (lf 100066832859176) (lf 62126769446957) (lf 62126769446957)) (lf 56630151012419) (lf 15504023779)) (node (node (lf 14966841503) (lf 3277089) (lf 14966841503) (lf 14966841503)) (node (lf 105015642841239) (lf 1753174) (lf 105015642841239) (lf 105015642841239)) (lf 5436465227) (lf 1080992019110461608)) (node (node (lf 56627600613411) (lf 3490115) (lf 56627600613411) (lf 56627600613411)) (lf 102816351084699) (lf 52232641470487) (lf 139104127590605)))) (node (node (node (node (lf 145138219417609) (lf 132507192090831) (lf 145138219417609) (lf 145138219417609)) (node (lf 819750800968704162) (lf 3408207) (lf 819750800968704162) (lf 819750800968704162)) (lf 68723839311901) (lf 136903762043093)) (node (node (lf 10256632915856673923090) (lf 25233924152) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4094009381) (lf 3441009) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 123710025162959)) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (node (lf 483379) (lf 136351656640566) (lf 483379) (lf 483379)) (lf 180325276221448) (lf 128108474425541)) (node (node (lf 123705863938201) (lf 3244331) (lf 123705863938201) (lf 123705863938201)) (node (lf 66524279136281) (lf 131956831289446) (lf 66524279136281) (lf 66524279136281)) (lf 8781650092566125297862) (lf 130307900334283))) (node (node (node (lf 1695903) (lf 1657386792662171696) (lf 1695903) (lf 1695903)) (node (lf 97318121824421) (lf 3490135) (lf 97318121824421) (lf 97318121824421)) (lf 1564735) (lf 51133398278171)) (node (node (lf 963870386419859607) (lf 1121531562716496056) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3288719403) (lf 3473785) (lf 3288719403) (lf 3288719403)) (lf 15235375299) (lf 1585320401457250336)) (node (node (lf 10805813403) (lf 3260687) (lf 10805813403) (lf 10805813403)) (node (lf 4094058533) (lf 117660629778496) (lf 4094058533) (lf 4094058533)) (lf 120410416439491) (lf 61029808136231)) (node (node (lf 11476967587) (lf 3522869) (lf 11476967587) (lf 11476967587)) (lf 136901614297257) (lf 5839167571) (lf 59930565189709))) (node (node (node (lf 10403111059) (lf 141303419347121) (lf 10403111059) (lf 10403111059)) (node (lf 8560118005452542083208) (lf 3473761) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691372703) (lf 53332555817037)) (node (node (lf 101715631349911) (lf 141304224653501) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819226795) (lf 102264782405656) (lf 12819226795) (lf 12819226795)) (lf 125908377247941) (lf 1153045214162190496)) (node (node (lf 6375596055) (lf 3473689) (lf 6375596055) (lf 6375596055)) (node (lf 11437260579666835947542) (lf 131955623329876) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241755205) (lf 9076870067985174806694)) (node (node (lf 6778363941) (lf 3277119) (lf 6778363941) (lf 6778363941)) (lf 94905178124558541550665770) (lf 1531274456545771540) (lf 132507057873101))) (node (node (node (lf 117108525670547) (lf 679987) (lf 117108525670547) (lf 117108525670547)) (node (lf 129205167038635) (lf 3539303) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238511067168) (lf 105181121531399715726917660)) (node (node (lf 32437673631771) (lf 1157563659344281824) (lf 32437673631771) (lf 32437673631771)) (node (lf 11216124835161333678124) (lf 117659019165736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 118211393151171) (lf 15772475619)) (node (node (lf 35736342749209) (lf 3457315) (lf 35736342749209) (lf 35736342749209)) (node (lf 7010591510958326464662) (lf 138553095848026) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6375989323) (lf 1925227)) (node (node (lf 56628003266595) (lf 3162439) (lf 56628003266595) (lf 56628003266595)) (lf 846779546229620890) (lf 1540282755446358038) (lf 8855504637150434525356)))) (node (node (node (node (lf 630813) (lf 131407411994831) (lf 630813) (lf 630813)) (node (lf 1035927981531652258) (lf 3227987) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115557187757) (lf 136903762043033)) (node (node (lf 100615582834835) (lf 141303956299993) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686315) (lf 3539313) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 1008928926708973774)) (node (node (lf 981886983952621714) (lf 3178761) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3691405347) (lf 116560715481146) (lf 3691405347) (lf 3691405347)) (lf 50033081278531) (lf 130307766132933)) (node (node (lf 1008894837821505688) (lf 3440943) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 3825541145) (lf 131957099724906) (lf 3825541145) (lf 3825541145)) (lf 7583965263) (lf 129207851638955))) (node (node (node (lf 1543675923) (lf 1657386792527724592) (lf 1543675923) (lf 1543675923)) (node (lf 101716705222823) (lf 3440987) (lf 101716705222823) (lf 101716705222823)) (lf 35738356211759) (lf 104576584825608357357961242)) (node (node (lf 13745439023113) (lf 8389615675) (lf 13745439023113) (lf 13745439023113)) (node (lf 3154468903) (lf 3219847) (lf 3154468903) (lf 3154468903)) (lf 6778560579) (lf 123710025179297)) (node (node (lf 12684894365) (lf 3490067) (lf 12684894365) (lf 12684894365)) (node (lf 3825508373) (lf 126456722931776) (lf 3825508373) (lf 3825508373)) (lf 981897982156300482) (lf 1612349146650951718)) (node (node (lf 15235080355) (lf 3473719) (lf 15235080355) (lf 15235080355)) (lf 136902151184537) (lf 6107619411) (lf 68727060930661))) (node (node (node (lf 1220629) (lf 132506789224625) (lf 1220629) (lf 1220629)) (node (lf 58827831877675) (lf 3309923) (lf 58827831877675) (lf 58827831877675)) (lf 864796144299327646) (lf 68725718605909)) (node (node (lf 101715631349909) (lf 16980476092) (lf 101715631349909) (lf 101715631349909)) (node (lf 16040583343) (lf 123155503644696) (lf 16040583343) (lf 16040583343)) (lf 1026937276964839618) (lf 6778806339)) (node (node (lf 10805829783) (lf 3195163) (lf 10805829783) (lf 10805829783)) (node (lf 105015777091763) (lf 119861129461846) (lf 105015777091763) (lf 105015777091763)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 125905692565667) (lf 3408193) (lf 125905692565667) (lf 125905692565667)) (lf 105016045559979) (lf 14497259716) (lf 130307900350637))) (node (node (node (lf 116558702747794) (lf 1859763) (lf 116558702747794) (lf 116558702747794)) (node (lf 129205167022243) (lf 3457387) (lf 129205167022243) (lf 129205167022243)) (lf 106115691323553) (lf 53332690034767)) (node (node (lf 50031738740763) (lf 1157561459784024256) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751783081) (lf 136350717116456) (lf 106114751783081) (lf 106114751783081)) (lf 117661570228418) (lf 15772442787)) (node (node (lf 53328528777241) (lf 3162407) (lf 53328528777241) (lf 53328528777241)) (node (lf 9076653869361651826838) (lf 128657893703776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449862223) (lf 59930565173291)) (node (node (lf 10847144907794660253730) (lf 3375433) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 35738222026797) (lf 122610110881991) (lf 1957999))))) (node (node (node (node (node (lf 141841429446674) (lf 62129856897071) (lf 141841429446674) (lf 141841429446674)) (node (lf 100617059377319) (lf 3539273) (lf 100617059377319) (lf 100617059377319)) (lf 8389107771) (lf 1108007568621101254)) (node (node (lf 30238650343447) (lf 16577781975) (lf 30238650343447) (lf 30238650343447)) (node (lf 1053944579064422562) (lf 3211631) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728441) (lf 52232909938719)) (node (node (lf 102815008792731) (lf 3227907) (lf 102815008792731) (lf 102815008792731)) (node (lf 132504104607917) (lf 116560447045686) (lf 132504104607917) (lf 132504104607917)) (lf 4765294601) (lf 55531981545509)) (node (node (lf 10625756967207516225564) (lf 3408169) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 3825655833) (lf 126459138850916) (lf 3825655833) (lf 3825655833)) (lf 16040730831) (lf 109412288176133265261609034))) (node (node (node (lf 1679533) (lf 1080995317645164718) (lf 1679533) (lf 1679533)) (node (lf 31339370061861) (lf 3473749) (lf 31339370061861) (lf 31339370061861)) (lf 139101174472877) (lf 1117015867454570708)) (node (node (lf 100615985488019) (lf 141303956185305) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685025453) (lf 3506547) (lf 12685025453) (lf 12685025453)) (lf 6644392003) (lf 1843297)) (node (node (lf 2214830101) (lf 3244301) (lf 2214830101) (lf 2214830101)) (node (lf 12282388627) (lf 126456320278586) (lf 12282388627) (lf 12282388627)) (lf 12175328519692063703115) (lf 1062977070778040484)) (node (node (lf 2885984291) (lf 3244337) (lf 2885984291) (lf 2885984291)) (node (lf 66524816023577) (lf 138554572243056) (lf 66524816023577) (lf 66524816023577)) (lf 7584096337) (lf 1071985919098699946))) (node (node (node (lf 3422740499) (lf 141303419363561) (lf 3422740499) (lf 3422740499)) (node (lf 128104984289445) (lf 3211615) (lf 128104984289445) (lf 128104984289445)) (lf 11732417495893935505438) (lf 14899962058)) (node (node (lf 10330428900450345598996) (lf 2072701) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7449600047) (lf 3441021) (lf 7449600047) (lf 7449600047)) (lf 6778626117) (lf 123709622460577)) (node (node (lf 2214846487) (lf 3162391) (lf 2214846487) (lf 2214846487)) (node (lf 1387141673934684180) (lf 1572928) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 5436448843) (lf 135805324288167)) (node (node (lf 2751766563) (lf 3391803) (lf 2751766563) (lf 2751766563)) (lf 1116994424628641944) (lf 102157552558725185994768402) (lf 68726792429645))) (node (node (node (lf 1946361877) (lf 9445818464106941382832) (lf 1946361877) (lf 1946361877)) (node (lf 10994736874783114616866) (lf 3506533) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356260913) (lf 68725987057749)) (node (node (lf 6789122479188201341064) (lf 141304224686305) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446959) (lf 136349643374616) (lf 62126769446959) (lf 62126769446959)) (lf 5839118407) (lf 7181459523)) (node (node (lf 14966579355) (lf 3178785) (lf 14966579355) (lf 14966579355)) (node (lf 135802505339063) (lf 131955757547606) (lf 135802505339063) (lf 135802505339063)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 125355869667493) (lf 3547567) (lf 125355869667493) (lf 125355869667493)) (lf 105015911276715) (lf 118761551593620) (lf 132507057823917)))) (node (node (node (node (lf 13020446866) (lf 13503521126143398363182) (lf 13020446866) (lf 13020446866)) (node (lf 127005338427555) (lf 3440973) (lf 127005338427555) (lf 127005338427555)) (lf 4362575901) (lf 9076798002144061472918)) (node (node (lf 47830836371475) (lf 2039929) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288703013) (lf 3342703) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 123710025195735)) (node (node (lf 120409073885339) (lf 3350935) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080969475564880044) (lf 126456051843126) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1477224662940811272) (lf 1603336999258325028)) (node (node (lf 123705863954585) (lf 3522857) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524816023607) (lf 138553766936676) (lf 66524816023607) (lf 66524816023607)) (lf 14966972615) (lf 109412288167125515646877738))) (node (node (node (lf 647215) (lf 62129856946225) (lf 647215) (lf 647215)) (node (lf 10920724715757726105608) (lf 3408215) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1135012671898730652) (lf 1117015867454554264)) (node (node (lf 819742003801809042) (lf 1153058410315186392) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 15906349229) (lf 3408249) (lf 15906349229) (lf 15906349229)) (lf 15235326147) (lf 53332555735073)) (node (node (lf 6241361941) (lf 3162383) (lf 6241361941) (lf 6241361941)) (node (lf 4094107699) (lf 138550948364346) (lf 4094107699) (lf 4094107699)) (lf 120410282221763) (lf 1892455)) (node (node (lf 6644129827) (lf 3424565) (lf 6644129827) (lf 6644129827)) (node (lf 106115288719513) (lf 2064508) (lf 106115288719513) (lf 106115288719513)) (lf 123159329751244) (lf 62129722712141))) (node (node (node (lf 10134659219) (lf 132507057856721) (lf 10134659219) (lf 10134659219)) (node (lf 6789194545579406164104) (lf 3375457) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405487) (lf 14698496154)) (node (node (lf 88520954929301) (lf 1711436586065690684) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819243183) (lf 3383707) (lf 12819243183) (lf 12819243183)) (lf 117111747289283) (lf 1153045214564909216)) (node (node (lf 4228112411) (lf 3375385) (lf 4228112411) (lf 4228112411)) (node (lf 30239992635415) (lf 125358553464916) (lf 30239992635415) (lf 30239992635415)) (lf 5436448837) (lf 8781695141208057757862)) (node (node (lf 3020234789) (lf 3277117) (lf 3020234789) (lf 3020234789)) (lf 34638710399003) (lf 46734814781461) (lf 110016824868412175078228012))) (node (node (node (lf 10182981046451145187346) (lf 1007667) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 129204361732267) (lf 3424615) (lf 129204361732267) (lf 129204361732267)) (lf 11806208975238779568176) (lf 68725718556749)) (node (node (lf 7969822190145161576584) (lf 141303956250817) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 62126769446953) (lf 102265856147496) (lf 62126769446953) (lf 62126769446953)) (lf 56630687883331) (lf 15772459235)) (node (node (lf 8191210140627843104918) (lf 3293473) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015642742935) (lf 123159932829786) (lf 105015642742935) (lf 105015642742935)) (lf 5436465223) (lf 1117020816129425576)) (node (node (lf 30239724216359) (lf 3178821) (lf 30239724216359) (lf 30239724216359)) (lf 855787295844221098) (lf 47834326425623) (lf 139104127590573)))) (node (node (node (node (lf 1245321) (lf 132507192090799) (lf 1245321) (lf 1245321)) (node (lf 1035923583082487970) (lf 3457359) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 8389107757) (lf 119311441764505)) (node (node (lf 10256777031044749778962) (lf 25233924152) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 7315234853) (lf 3457393) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 123710025162911)) (node (node (lf 120409073868947) (lf 3514795) (lf 120409073868947) (lf 120409073868947)) (node (lf 417827) (lf 138550679928886) (lf 417827) (lf 417827)) (lf 1663051) (lf 130307497681093)) (node (node (lf 123708011454621) (lf 3260715) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362543145) (lf 136354877866086) (lf 4362543145) (lf 4362543145)) (lf 1712209) (lf 130307900334251))) (node (node (node (lf 1695919) (lf 13577312605488510795824) (lf 1695919) (lf 1695919)) (node (lf 101716168335525) (lf 3539287) (lf 101716168335525) (lf 101716168335525)) (lf 35738356244535) (lf 52232909905947)) (node (node (lf 963870386419851410) (lf 1153058409375531192) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3288719399) (lf 3506553) (lf 3288719399) (lf 3288719399)) (lf 1017924579749298371) (lf 1585320401323032608)) (node (node (lf 10537361557) (lf 3293455) (lf 10537361557) (lf 10537361557)) (node (lf 4094058517) (lf 119859653066816) (lf 4094058517) (lf 4094058517)) (lf 129206509461699) (lf 1612349146651181126)) (node (node (lf 12013838499) (lf 3359031) (lf 12013838499) (lf 12013838499)) (lf 136901614297241) (lf 6107603027) (lf 59930565189677))) (node (node (node (lf 12013723795) (lf 132507057660081) (lf 12013723795) (lf 12013723795)) (node (lf 8560118009301034123400) (lf 3490145) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309487) (lf 68725987057755)) (node (node (lf 119307817394327) (lf 17181941996) (lf 119307817394327) (lf 119307817394327)) (node (lf 16040452267) (lf 105563317338136) (lf 16040452267) (lf 16040452267)) (lf 116561924366530) (lf 1859683)) (node (node (lf 6375858207) (lf 3490073) (lf 6375858207) (lf 6375858207)) (node (lf 11437233557518980268054) (lf 136353669906516) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315497029) (lf 132506789404901)) (node (node (lf 10773348923201055662114) (lf 3309887) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 94905178124558541550665754) (lf 1531270608053633044) (lf 132507057873069))) (node (node (node (lf 117108525703317) (lf 1666398938913718322) (lf 117108525703317) (lf 117108525703317)) (node (lf 102816082649251) (lf 3359083) (lf 102816082649251) (lf 102816082649251)) (lf 11806208974138999439392) (lf 105181121517887267174711324)) (node (node (lf 50029859676187) (lf 1157563659344281792) (lf 50029859676187) (lf 50029859676187)) (node (lf 97318524526761) (lf 126455112319016) (lf 97318524526761) (lf 97318524526761)) (lf 127007486173379) (lf 15504007363)) (node (node (lf 53328528793625) (lf 3178789) (lf 53328528793625) (lf 53328528793625)) (node (lf 9076653869361651925158) (lf 1785946) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449731147) (lf 61030211084387)) (node (node (lf 56628540137507) (lf 3211591) (lf 56628540137507) (lf 56628540137507)) (lf 855786745484361882) (lf 1540278906820018198) (lf 9298240007368015970476)))) (node (node (node (node (lf 630829) (lf 131407411994799) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 3342675) (lf 1384489) (lf 1384489)) (lf 106115557187741) (lf 136904298930389)) (node (node (lf 118207768879251) (lf 141303956299961) (lf 118207768879251) (lf 118207768879251)) (node (lf 11611234469) (lf 3359091) (lf 11611234469) (lf 11611234469)) (lf 5570601027) (lf 1008928926708973726)) (node (node (lf 1286173) (lf 3211529) (lf 1286173) (lf 1286173)) (node (lf 3959840803) (lf 117660227125306) (lf 3959840803) (lf 3959840803)) (lf 58829979639883) (lf 130307766132901)) (node (node (lf 1008911880453079196) (lf 3457327) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8120639529) (lf 136355146301546) (lf 8120639529) (lf 8120639529)) (lf 62128917192783) (lf 1071986469458690250))) (node (node (node (lf 1812111379) (lf 132507192107241) (lf 1812111379) (lf 1812111379)) (node (lf 97318121824393) (lf 3178845) (lf 97318121824393) (lf 97318121824393)) (lf 35738356211743) (lf 104576584825608357357895706)) (node (node (lf 18143619768329) (lf 8255266907) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228243499) (lf 3309947) (lf 4228243499) (lf 4228243499)) (lf 46734412128323) (lf 141302345490641)) (node (node (lf 12684861589) (lf 3178773) (lf 12684861589) (lf 12684861589)) (node (lf 4093943829) (lf 128655746220096) (lf 4093943829) (lf 4093943829)) (lf 1053955576194228418) (lf 128108608643271)) (node (node (lf 12013887651) (lf 3506487) (lf 12013887651) (lf 12013887651)) (lf 136901614182553) (lf 5839151171) (lf 62129722662989))) (node (node (node (lf 1677893651) (lf 9445818464107210014928) (lf 1677893651) (lf 1677893651)) (node (lf 58827026554915) (lf 3375461) (lf 58827026554915) (lf 58827026554915)) (lf 864796144299262110) (lf 51133398294557)) (node (node (lf 119307817394325) (lf 140754468831420) (lf 119307817394325) (lf 119307817394325)) (node (lf 8781505959783715651750) (lf 125354526933016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125358554316997) (lf 6778806307)) (node (node (lf 12819112095) (lf 3244315) (lf 12819112095) (lf 12819112095)) (node (lf 101717107957927) (lf 123159664394326) (lf 101717107957927) (lf 101717107957927)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 125905692598437) (lf 3440961) (lf 125905692598437) (lf 125905692598437)) (lf 105016045559963) (lf 118761551593620) (lf 139104127639757))) (node (node (node (lf 116558702772373) (lf 16510632114) (lf 116558702772373) (lf 116558702772373)) (node (lf 837765199746654370) (lf 3195245) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744817) (lf 53332690034719)) (node (node (lf 50031738707987) (lf 3162371) (lf 50031738707987) (lf 50031738707987)) (node (lf 132503030849705) (lf 138549740404776) (lf 132503030849705) (lf 132503030849705)) (lf 126457663250626) (lf 8634112179769926238370)) (node (node (lf 53330676293661) (lf 3211559) (lf 53330676293661) (lf 53330676293661)) (node (lf 9076653868811560468630) (lf 131956428636256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 100949364644900102929465414) (lf 59930564976683)) (node (node (lf 10847144912193109418018) (lf 3408201) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 35738222026781) (lf 135804653084887) (lf 62129856929895))))) (node (node (node (node (node (lf 1335443) (lf 61030076833871) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 3162443) (lf 127005338443943) (lf 127005338443943)) (lf 68723570860077) (lf 999917878962077846)) (node (node (lf 47830836387863) (lf 16577781943) (lf 47830836387863) (lf 47830836387863)) (node (lf 1417261) (lf 3244399) (lf 1417261) (lf 1417261)) (lf 141300197728433) (lf 12913153249393756454942)) (node (node (lf 120407194837147) (lf 3260675) (lf 120407194837147) (lf 120407194837147)) (node (lf 132504104607913) (lf 117659958689846) (lf 132504104607913) (lf 132504104607913)) (lf 5436399625) (lf 59930162274341)) (node (node (lf 106113677910173) (lf 3424553) (lf 106113677910173) (lf 106113677910173)) (node (lf 8120639543) (lf 128658162139236) (lf 8120639543) (lf 8120639543)) (lf 13893198023) (lf 109412288176133265261609002))) (node (node (node (lf 13691617436) (lf 1076488969238724782) (lf 13691617436) (lf 13691617436)) (node (lf 26940786647049) (lf 3490133) (lf 26940786647049) (lf 26940786647049)) (lf 139101174472861) (lf 1008925627905638552)) (node (node (lf 118208171532435) (lf 141303956185273) (lf 118208171532435) (lf 118208171532435)) (node (lf 15906250925) (lf 3539315) (lf 15906250925) (lf 15906250925)) (lf 97322144410151951708749891) (lf 53332690051153)) (node (node (lf 4093911069) (lf 3260685) (lf 4093911069) (lf 4093911069)) (node (lf 12550824099) (lf 128655343566906) (lf 12550824099) (lf 12550824099)) (lf 113813212455107) (lf 1044961022799544484)) (node (node (lf 6644080675) (lf 3309873) (lf 6644080675) (lf 6644080675)) (node (lf 66524279021593) (lf 1966192) (lf 66524279021593) (lf 66524279021593)) (lf 12396716473473078771788) (lf 1941613))) (node (node (node (lf 5570224147) (lf 132507192074449) (lf 5570224147) (lf 5570224147)) (node (lf 128105521160357) (lf 3277151) (lf 128105521160357) (lf 128105521160357)) (lf 11732417495893667069982) (lf 122060489179290)) (node (node (lf 10330428896601853558792) (lf 68727732019293) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 91277957943850287122169894) (lf 3473789) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6778691653) (lf 141302345441441)) (node (node (lf 4228128799) (lf 3211543) (lf 4228128799) (lf 4228128799)) (node (lf 1387141674337337364) (lf 117661971955796) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 5167996997) (lf 127008828350631)) (node (node (lf 55528088969251) (lf 3440955) (lf 55528088969251) (lf 55528088969251)) (lf 1116998273120665752) (lf 1744981) (lf 68726792429613))) (node (node (node (lf 46731190542357) (lf 9445818463007429755056) (lf 46731190542357) (lf 46731190542357)) (node (lf 10994736881380318609451) (lf 3539301) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35738356260897) (lf 53332555767837)) (node (node (lf 7969714099905612644488) (lf 141304224686273) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737416605737) (lf 138548666662936) (lf 35737416605737) (lf 35737416605737)) (lf 6912860231) (lf 7181459491)) (node (node (lf 12819095703) (lf 3211553) (lf 12819095703) (lf 12819095703)) (node (lf 101717107859607) (lf 136353804124246) (lf 101717107859607) (lf 101717107859607)) (lf 1062963875027697860) (lf 136905372803241)) (node (node (lf 1368103) (lf 3359043) (lf 1368103) (lf 1368103)) (lf 105015911276699) (lf 1761367) (lf 139104396091597)))) (node (node (node (node (lf 1122313) (lf 13503516619794991923246) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 3490125) (lf 127005875298467) (lf 127005875298467)) (lf 8389140541) (lf 1108007568553853078)) (node (node (lf 47832446984211) (lf 3080313) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094042157) (lf 3375473) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 123710025195727)) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466419) (lf 128655075131446) (lf 1466419) (lf 1466419)) (lf 180324605132808) (lf 1603340847750348836)) (node (node (lf 123708011454623) (lf 3162411) (lf 123708011454623) (lf 123708011454623)) (node (lf 31339772715033) (lf 1867876) (lf 31339772715033) (lf 31339772715033)) (lf 16040714439) (lf 109412288176132714901618730))) (node (node (node (lf 148439304618014) (lf 62129856716849) (lf 148439304618014) (lf 148439304618014)) (node (lf 10920724719606218145800) (lf 3424599) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1135011022429847708) (lf 1794139)) (node (node (lf 963857191877664914) (lf 1153058410315186360) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8707709976289488486564) (lf 3424633) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624729795) (lf 1585320401457348688)) (node (node (lf 6241624093) (lf 3211535) (lf 6241624093) (lf 6241624093)) (node (lf 3825623077) (lf 1523770) (lf 3825623077) (lf 3825623077)) (lf 129206375243971) (lf 61029808365639)) (node (node (lf 87650737709102135901454371) (lf 3473717) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 136902151184567) (lf 131955422773452) (lf 62129722712109))) (node (node (node (lf 10403094675) (lf 132507057856689) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034123428) (lf 3408225) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405471) (lf 122060489179290)) (node (node (lf 101715094462613) (lf 1711436586065559612) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040468655) (lf 92369177608216) (lf 16040468655) (lf 16040468655)) (lf 125907840311491) (lf 1153045214564843680)) (node (node (lf 6375596059) (lf 3408153) (lf 6375596059) (lf 6375596059)) (node (lf 34638307581975) (lf 126458065109076) (lf 34638307581975) (lf 34638307581975)) (lf 6241787981) (lf 9076843046387410583718)) (node (node (lf 55528357437477) (lf 3162431) (lf 55528357437477) (lf 55528357437477)) (lf 67624193466427) (lf 51132995510293) (lf 132507057873125))) (node (node (node (lf 86321931657363) (lf 811091) (lf 86321931657363) (lf 86321931657363)) (node (lf 102815948431523) (lf 3457383) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568160) (lf 68725718556701)) (node (node (lf 7969822190145161560200) (lf 141303956119745) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11215908654132681343016) (lf 105564391079976) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 56630687948871) (lf 15369789635)) (node (node (lf 1318945) (lf 3326241) (lf 1318945) (lf 1318945)) (node (lf 135802505322663) (lf 128657491050586) (lf 135802505322663) (lf 135802505322663)) (lf 6376005711) (lf 1117024664621465768)) (node (node (lf 56628003282983) (lf 3227973) (lf 56628003282983) (lf 56628003282983)) (lf 855787295844221082) (lf 52232641372183) (lf 9298240007368016167116)))) (node (node (node (node (lf 1376393) (lf 132507192058063) (lf 1376393) (lf 1376393)) (node (lf 1035927981128999074) (lf 3178833) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 8389107741) (lf 136904298930391)) (node (node (lf 10256777044239291965458) (lf 25233924152) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 7315365933) (lf 3482023) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 122610245099727)) (node (node (lf 837756402579759250) (lf 3547567) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 417811) (lf 1490998) (lf 417811) (lf 417811)) (lf 50032947060803) (lf 130307497681061)) (node (node (lf 123708011454617) (lf 3309867) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362543129) (lf 138553901154406) (lf 4362543129) (lf 4362543129)) (lf 53331750412365) (lf 130307900137643))) (node (node (node (lf 13825851550) (lf 13577312605488510795824) (lf 13825851550) (lf 13825851550)) (node (lf 92919941079177) (lf 3359067) (lf 92919941079177) (lf 92919941079177)) (lf 35738356244527) (lf 50033349713947)) (node (node (lf 1253401) (lf 8389615723) (lf 1253401) (lf 1253401)) (node (lf 4228259887) (lf 3539321) (lf 4228259887) (lf 4228259887)) (lf 1613893) (lf 123710025179345)) (node (node (lf 12684861595) (lf 3326223) (lf 12684861595) (lf 12684861595)) (node (lf 3422855189) (lf 123158187999296) (lf 3422855189) (lf 3422855189)) (lf 129207314800843) (lf 1612349146651181094)) (node (node (lf 11476983971) (lf 3408183) (lf 11476983971) (lf 11476983971)) (lf 106115288604825) (lf 5704933443) (lf 68726792478797))) (node (node (node (lf 12013756563) (lf 141303419314385) (lf 12013756563) (lf 12013756563)) (node (lf 8560118009301034107016) (lf 3514795) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309471) (lf 53332555816989)) (node (node (lf 101715094462601) (lf 140754468831420) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819226791) (lf 116558433779736) (lf 12819226791) (lf 12819226791)) (lf 125358017388738) (lf 6913040483)) (node (node (lf 86441664369572614550798358) (lf 3522841) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11437260579666835849238) (lf 138552693194836) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315628109) (lf 136904835916005)) (node (node (lf 95119098552483) (lf 3350935) (lf 95119098552483) (lf 95119098552483)) (lf 94905178115550791936065562) (lf 1531274456545656852) (lf 139104127639781))) (node (node (node (lf 85772108734610) (lf 2023651) (lf 85772108734610) (lf 85772108734610)) (node (lf 129204361715875) (lf 3391851) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744829) (lf 1826911)) (node (node (lf 50031738724379) (lf 1157563659344150720) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751783085) (lf 128654135607336) (lf 106114751783085) (lf 106114751783085)) (lf 127008023044291) (lf 15504007331)) (node (node (lf 53330676293663) (lf 3227941) (lf 53330676293663) (lf 53330676293663)) (node (lf 9076653869361651925142) (lf 125359358771296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6375989319) (lf 67627415085163)) (node (node (lf 56628540203047) (lf 3227975) (lf 56628540203047) (lf 56628540203047)) (lf 1548349) (lf 1540282755446259734) (lf 9298226494919463764140)))) (node (node (node (node (lf 147339658756124) (lf 1080995317913796814) (lf 147339658756124) (lf 147339658756124)) (node (lf 26940786663461) (lf 3375445) (lf 26940786663461) (lf 26940786663461)) (lf 139101174472891) (lf 123709622493337)) (node (node (lf 100615985504407) (lf 136905775456473) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992683) (lf 3391859) (lf 12684992683) (lf 12684992683)) (lf 6644342851) (lf 1008928926708908190)) (node (node (lf 2214830107) (lf 3227913) (lf 2214830107) (lf 2214830107)) (node (lf 3959840787) (lf 119859250413626) (lf 3959840787) (lf 3959840787)) (lf 58829979607107) (lf 128108474179749)) (node (node (lf 1008911880453079192) (lf 3506479) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8120639513) (lf 138554169589866) (lf 8120639513) (lf 8120639513)) (lf 6510223437) (lf 1071986469458690218))) (node (node (node (lf 3422724115) (lf 141303419363565) (lf 3422724115) (lf 3422724115)) (node (lf 128105521160359) (lf 3277149) (lf 128105521160359) (lf 128105521160359)) (lf 34638576148527) (lf 104576584816600607743361050)) (node (node (lf 31337759301641) (lf 8255266875) (lf 31337759301641) (lf 31337759301641)) (node (lf 7449468971) (lf 3375485) (lf 7449468971) (lf 7449468971)) (lf 55530505150531) (lf 123710025113761)) (node (node (lf 846764701413228692) (lf 3195157) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1387141674337452068) (lf 131954281152576) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 1053962173398221003) (lf 128108608643239)) (node (node (lf 15235113123) (lf 3522871) (lf 15235113123) (lf 15235113123)) (lf 864792845495894168) (lf 5839151123) (lf 62129722662957))) (node (node (node (lf 46730922074131) (lf 9445818464107210014896) (lf 46730922074131) (lf 46730922074131)) (node (lf 58827831894059) (lf 3391845) (lf 58827831894059) (lf 58827831894059)) (lf 864796144030826654) (lf 68725718605901)) (node (node (lf 119307280490633) (lf 141304224751857) (lf 119307280490633) (lf 119307280490633)) (node (lf 1450033) (lf 126454038577176) (lf 1450033) (lf 1450033)) (lf 1630279) (lf 7181492323)) (node (node (lf 14966595743) (lf 3277083) (lf 14966595743) (lf 14966595743)) (node (lf 101717107957911) (lf 125358687682646) (lf 101717107957911) (lf 101717107957911)) (lf 15906480331) (lf 136904835915945)) (node (node (lf 94569275629730) (lf 3473729) (lf 94569275629730) (lf 94569275629730)) (lf 103916399648939) (lf 14497259668) (lf 139104127639725))) (node (node (node (lf 1237015) (lf 16712130791) (lf 1237015) (lf 1237015)) (node (lf 1053937981860438178) (lf 3309933) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744801) (lf 53332690001999)) (node (node (lf 10404224882845128286226) (lf 3187075) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607919) (lf 1376296) (lf 132504104607919) (lf 132504104607919)) (lf 126458200121538) (lf 1876069)) (node (node (lf 53330676293657) (lf 3227943) (lf 53330676293657) (lf 53330676293657)) (node (lf 1515577) (lf 136354475212896) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 61030076801099)) (node (node (lf 96218610196643) (lf 3424585) (lf 96218610196643) (lf 96218610196643)) (lf 68723839311931) (lf 122610110881943) (lf 62129856929871))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f526d6c6d90f6613243844dab936a2b344a64da9916e1ec44664da7917e0c6443a4da58db21ea43844da38bea14140634da182f201940624d9f800a25f4480cabb120124be497802e9b3b137c2fa4d9b811217d26ccc293051a11d25e6c4e90b4a20c45478acd17991e3e18883528a971e3c3c3854b0a41365e0bb843d08e536560328340995f01a46574d9394d22464555888e9b230fe42374d8f87320c4c1fc833e9b1b08241be49219242007a6c5c6770d9d362620783991b0f35cc4674bbf977e2aba6c2c5b31b0701a42e94d81898e1c226bfc4c71a5a1c226bec39f112535ee21983ec9af301a45eecc790e1123fe47f8bdc9aef13a42f84d75956a31f42e94d73958a24464888aaf112535c6465890f921e2b026b7c40f119d35b603483409ad71c246b4cbbf14c1359e2638d658e12298c2e84d6384b6098431d863901ee03f46b0c51f0a322f52503cc6d0e15136e55c8a06885b12ac2ae84da885710b4010842a9abf239c6a04ceb8b5633aa6aec0550159356e1d58d5984120952641c4271905355e2b185610e45355640c820d0e95354e1d583749a9f353c6a8c7eb11a9353e65388d49a4f13e46934d4d910a13dc6a487490c1e206440b8d4b815600da6a4c00b09ee1d243a788190425351e5bb861716bd351640c88649a7f23543f587ed1a7d350e37587269a8323543f487e71a7f009c69ec42711b134ee1cd8011019534e65b5861316b134de1888b169a6b162c2bf88649a330bfc23049ab9a3226aa699c6150c1534c634986c8985f20646174d2f8732224a696cc19111d34ae17e8864921f243c694caad111d280654b8a009a4f205c3a44d258f4e1c8a691c6c101d934866378aac9a3f1ce468ec1e706f1346e48c8a2b0be1346656189849a2f2b3452e4a2f956228ba68ac1f10459344e5668a2a9a230bb41184d0f98822972686c16f01d9274e4998a8913a5342e36f8d0989d21cd2683c6ed10f9290e55c8a429a0b0bec245493794962436017890d126d340e20283d49a0316943594cff94d22b344fd4cfd8b7619e431d4cfb822a193a66cccd90bad28865108ac3149d33e643985d499ef12a427e4cf586220d0a679c11507e933c63f1802699df08b44c6c9171319261e558898699db33a44674ceb8fc6219a664c7e7199133a65de89ac99cf2ef45114ce58dae1cd2671c6d70e7132ce2258cb299c308243a54cdf94be261266ecccf129d336e16b803699b3288c35a8cd79222294266aca27119e24545644cd38eb622b2668cccf13b5272e4e58418999f2b0c4d54ccd8d1a1822665c9fd14bf2b0c52f4cc98fd2009a663cbcf1305331655a895594ae255261dc8811875330e4da8acd13b133064888aae92b32ae44ac4cbf955e2ac44ee4cbd82d6117a4adcabb12b532ee190841f07dd32e63dd8c3c996f14e43264cb5860e124a659c32106ed32c62078346995f16cc2ea4cad87fe233a4c4c9af045a244e4898988995721d44d48acd153932a634b85370c9d329e3f68026994b1d7c651c3b9115d328627b860e993f2ab464ecac31581326e4408617193323bc4564c978c2622ca64acbcf1351324e4878a6a988f311c1164c918d32183a647cc89067d32361a189b3922e26ca645c3b9060e0952643cc87144132264d58c87921e32165568892990710940134c81955a2b0c4d5834298ff175463ec915144d31ee47188b098f31754531ca63152e289263bc34318eb289c639ca57136131c64fe8c6f95862882636cc01135d31ae39a8c6998822aaa633cc19112931965578ab11525318e32a88ce98c3139c39a4c5f94022a5c559497f955225fa62ec8e318b70ebc45749c39232270a623cc4713113166629898a98af1d5c4564c55956a143c629c915140531463eb88d6989f13bc2f8857b0e69313647688ae93ef24c455489f698971b7c43a4c498b761a0c27785f0988f244c5598894982f305c4d54c4591d622b24cac95f15122652621c313080a0cfa620cacd14d130fe263870c987b1b5c3854c3b8c26182261cc7270e4a15943f28026986f1c9c392856509a9309e2c78c26986b09ec3d24c338db21ea43c34c3184061d7c3a74c2f902e00da616c8110f4930ae43f887c98531b643d8878494eb2b3453a4c2785b600da612c55f0542009a611c55f0c9930861158a69159a260a60fc55f11a930761f0864898371bc443e4c1994be305e5618aac982b02440478c0e982726ec608ca9714dd303e0fa81f717872f0c0024c0d867e302e0e1872898130fbc603c16b0c91301608a86489807113c1f74c019226298a5ffc08906a52ff64358bfb898e17425fcc1f106a12fd65fa8a2a97ef243c4d583409207240c031890100092fd648c8a1e97e71ca4391876503bd2f4e00281d317a52fc621187dc97df108c5f6c421004d2fae1938be9865200325f3c79f0f4a0ab45f2c55f004d2f8e16b81c0925f24bc5f0c01f1247240c4914bdf8ffa1cda5eec8fd00092f6e37c85390f452f660318bd780d62f560028bd3803e23f455c892097a30d445558bcf959a26d25e6ca690e691f763ef87dd004d2f2e43d887917652f263dd8bc7881e23325e2c53309692f0e0178901157624ba5e0c92f005d2efe4658bbd92222b125ddca9d159a2aaa5dcc4ad09561e725dbc2030e9d2ed6051860a976708243a74bb1871a224a5d7c3991605) (ReplayFast.packedGroup 6 0x1d4a625c6cf0d92065c3144a9f95862a7c6254f658b22160c4324f6390be16144334f618a6e1bcc40d879c9ebf01bc09f4f5d870a2ffa7adc4a90e9d29ee54b8a7a9eb32b044494f5783ce137c3a74f5583ba095a7a9c1dd004d349e4428d269ea31e5c32649ad956226b27a7c88510f929de5618a769e9b04cc2474f4b84d60b727a4c7d90f3a15743914ac195822ab27a3c16507dd3d162dd8b469e8716ac3674f418fa61f540134f3f84e60fb279ec12d119d24b6496802e9e7714ac3ce4f39854209fa265c5110a2612642654f378cd63cd620b88ce9e670b1416183509e63019420b83409e5f04b41a04f2d806e3ca65f58f289e5706cc1f64f299e460fba494c01f149224a2793c5bb0be13c9643787089e47043c0064f21916e3c7e3d588cc969319545a44f1d8d8a219a78dc85f0ac6219254aca95152e294a78cc15f09253c5e1888089070a0d546f985f69e2b32745164f1380fe0d52788c4a10e69274e4e9802e92032404002460d80fe137c3064f0f85de248e00f8923134527be55489ee9e1b0adc15a83509e1709e41f64f0987ee3c1e02d83409e0b013c09a807a9e0706cc0f14f018ae220ea77fc1b9036e0fb277ec6ad10753bee45c8ef98caa232a560cac31582233277bc2d107e93bd60fa86e30e6d3bce4018805005e274c2224ef184f60fb2777c88111653bb61fb848c9dd7070c1274e6b865239aa774c1590266066a773c16f0d653b960c7811302d93b6676c87349dc71d944574ee187ee233276fc7bb1dad38764188a699c3a29a276ec535096929be54b87fb14de1cea76dc5bb16913b6643785f49daf20cc4668ed5993a2a42769c3f507da04dc5f34ed1805e24b448d4cf18bde0d523f8c7e519e11fbe3f780250fe13b3e177802f125a26824f9cab913e53b3610483749d97083c1be4ec9804600843f94e4991b2116e3248645055a04dc60f802688b339246cd437b88b600c422c437386f621e41b94ce1910e3382763c4e9111e37942fb4ec5958a294433588cf024e1ac26e6c6f7110e3732761c4fb0b02163c4304ec188ae309a75fc86d191d3af633f86b31d7715b42f84eb9804600942144eb782d6117275ac5a50ffa1eac4184eb3912231a439c4eb1964e0ffc59e4eaf8ac616b26b3c6d71acd3ab61c48eab863210d41a84ea9861e21f26b2c5b51ac93a9e54f88749d4b07643924ea39996143a5fdc5b517f53a863b0872a9d3f0a942144e9d86260c445804e9b8c26177a74ac1d11d2a345a74cc1670c1d3a5e004800b1cc52e4636b86d9172137b609b864c9b4f369c6f68a2a99bf337c116492d957224b274acc6d067d3a4e255853c9a1f1cd468787089d2304f46644e8f90ea37b42f84a8395722a0a746c02f012624cc544894a9d170c4c19f4a638ba2298c3864e8980fe17d2743c4c70a1631c42e84e85916e1ec44654e8385da20ea740c7bb098e232c67385d094472ac45114e7f864221f26f8c8cb177a1c2a530cab114c125465588950940737c45014e7d91da334a73dc79b0c9d39e61888d6f070239e24ffcab113fd39e656289b906a526fe4f289be9cef1e6c1fa4e7580ae045a739c885001213dc056860e9ce31b5c3dd8d809cdf131c2eb4e6d876e122a735c05307dd39a62748e678be21cd4732cc111461398e195887c99a721fc6694e6185da1ea46e24e5f84061d2a72ec1f1002208b272dc43306e939663ab874a9caf379444b4e5589be17c2729ca97152939462748e4f8b4a142a726c88f1a421742639c5090461289e5138c730681392e3d48e449c9337cc1a94e4786260d02722c6d90e15390e3ac8722869f0d3c39d4e4186a630541a84931926200ba71fc4e90be931ae635888e9c7b243c71c4e3b8eaa1c8a52aca5714a938e645b87ab119538de64f88d09c6b14e45ed83eb0c9d38ce3918743096938c62dd8a2a9c5f05fc5158e290d6138b645d8405119d32b645d8cac9c5721ac4674e299a262932713c1f106a92efe44887bb177d389636b8db29c47310455f4e21919e074470fcacb13660cfa70ecacd151d386e412879c9c330fdc2454e17977e224270acc9d149d384e3fe86df0e692abe5578dfc9c230c4419f4e0f8f4e235a6efc4df1bbd383602d8e08922b245452a4e0b814634ca704c4b70bc1381e6f7887c9a2f074461e49b59a2e26d2702c7a70e1127de4fb802e955f2abc4474e0382fe1ac2700c069068537fe0f887369bfb16943574c9383e221d439b8c93153d26e655889b894db2ac45364dfb83a20cfc6368c3e9bf3028c1d680ec9bef01a46bacd75112937d6379879c922b371448a8a989be728cc6f8ca57137937be00380090df937b65168ac3153d37ae2d984e9098e17c45fa85d099af0e940bf88930d622abe66b8aae9bd307441a34de785da08ba6f2cd13155528ae04485f29233022448c8a2b0be537766ee83409bc70bb44194de18b6617426efc7fb0e69377668989a89bb70ecc1bc4dd99a5a30fa6ebc3f711b537562d985d29ba734b43854dd198321c2a5ddc875177622526e7c20f0ea53736107874e93c732241a34917922e278a6e5c53d0c99372618c8352977b2ef45304dc78b4a20c26e2c5a51075370e27487389b830d4410f846c9b7f13143844dbd8b7a23fa6ddc0891b7310d41a94db7896e178a6dac7a711b536ce0f887389b63199c6d7c5b70b72)) (q (ReplayFast.packedGroup 6 0x2acc5558ab5199e27ac5068e531a26295436a85f10be6128c7f783f91b1e0d040e181c500762424808900b09d21ba2808c7250f4e1f845d3900f85da37127f7c5bb06262bfc1ce8b8311262ab45068aab1a2617c425185f30daa2ad452a8ab31ca627ac66785c7168a3fb47ee86df0dce2e648058d5f174e40344438b17011e3fba806cba71732137c2e387490e9e0b64411858b201a3fbc01c808f001a083c58b4fef91fe24f46fe86570ca63fbc0e68920a0171b7c5cc84a30b761d545d384e51bfa169432b86530d660514805883110721ebc171892ea0171b9c3bf88012015403626884b4a017190449880fd120940263758722946f28dc5c75007910622c2802c2e31071400e43d8376a0030e744484a379f8e28dc5b54fff81721ac251bca3716e93ff64418ff6946f28dc5c14ffb91ba1e9c3854ff9910618847fbc3b511613fc607e8bd4946f2bfc7ef8a37062616ec7f88bad0db23fb45d08aa1072a0fe466788d513b61f4423682ed174d3fd63108fe2946f0c4c2dd8fdf146e3fc64ce8a5d175a07447f84ff3928224927f8cfd90e153fbe18986570ca6248420083451d1600ec1cd806c946f2eb436c8a37199e2a847f6cba11fba2d1251bc6d90dba1b6c2dd8fdf145a293c2f885f302a228dc357856d17423f745a28aa1086e26a45e089e51202010c31d4feb886a2d1251bc6d917423f7446a88d9168a1e9c3e883f7072a2e9c1768a369fd30e742d9865111262ab45558ab518de344c52a85f10a061aba7f3c3f91fcb0bb452445038a0617427f1c3bb11613f861da88ae9fbf23045ba4fdd91aa236421387dc9fb71c3c7ecc7a711a93f5e0c08fd5921625aa504c1810a4628244b54fd3862631bc6678a0d06863a2c36d86dd00d6018c20088ff12423f463318fcf899217427e6c5bb0be53f2e1cc839d15dd3f261ce838715d52a861fc8aa09f8f2e0c5b5867916e93f1618c83509f8709b43d04fc18952182a7dfcb7f0caa2dc27dec43507fe11b27ddc27b1da53ee62d1859d125d3ede64f8da89f6b02242fb4fb382ca04627d8c3a7002208c27d7cb830caa2dd27d6c15f03353eae3f8802709a61ca27d4c2d505b207027d3c20d0ea53e9613d8f410f3d3e8e7a0879c9f4300d42c48f9f8f4a29f413e4f9d917622dc5934f9b8b1a162425a4f9982d202ca7c7cf8f1f2f2e843d88b8e9f2b2e845d38b991f271ff43c24f9182ca045a7c7cba11f122e3a7c6cb910f621c227c5cba1171e2d141ff8da89f131b643844cbb99762e6c3d88b889f0f2ba45c18aff1f0b169400885109c4b2e3c57f8b991c4a2c5a3a1c69b0b221a7c0188169104a1d0c3054f838b22209434ec0310d411a6e34e80330d353e06422884b0f393dde45d8b2e9dfb1be443e4ecb82d202ba753cdf306a9353e0b480b49a9b1bd43a44d499a922bac1c58ace9a930e841c48ad099771eac3dd8b869863045c3264acd8df22b0e37d800c957b02a41bb4abb917222ec58f4ab986160a9c14d879e956312ac2668aa49553101445d87bb154633a44664aa78046045a2f6c5ed06a92a963ce8a7d0ff1295e0d98a56954707446214aa186260e5454ec1d1067d2a5e21a838908d92a2629c84b494fb1e7415087a494b705fc1d0847494af0a740ef4a49863210d41c481f106a228e6661846c946f276c5488efd08e928ce37a8d4c943b23a46a74a1b8dea352250ac8871d95284e2258cba942321fc61849d785923dda00fc9d7003d00164eb800492df275c4b7402f949200ba484ca49121125b6524896c924f2a24493490b9512242a483ca89120d28265448a0893332aa44cc4905955224124e0caa9138125de554897692932aa44a449419552250248fcaa9123d283e55d8a7c93232aec4c8493f957624fa4e7cab9139d263e55c898e92f72ae44bd4945957225124cfcab1133d28365618ea6894f2b0c25349eb958628e24e2cac313892676566899c92e72b344b9493b959a24ea499cacd126524ae566892a93cb2b3451b415793ca055a4e4c9e51391255e4f289568ab3295c2ac496194ae2582098ca570261012e52b804a93d3295c519457d952e15f249cca9712710a6654b8298835f2a5c0d748c3957a230a43acaa710e9279e5528874933f2a8443a499d953a21d24cdcaa310e91ba652d86e88b8b28742e24999943617122beca150af925ce508857c92e3284c2be4559941e15624b1ca0d0ab1129e4f484a692c327ac253493b93ce129a163c99f058d24e64ce82c6926b266c163429993320a620d7c973035d24ce4b881ae82af258c0ab413192c204c2025c93b009524ae49c804a805f24d40174927926600ba00fc92b003d2496492801e9217249c00f400592160012484c9090009241e4838004920b24140024c358df630d26b1c8bf1ac537c63dd8df09a1f1b5c6874e338dea38ca703c0571c0d3dfe1cf8df69d671b5c7594f498dda3d226d0c3971b413df63fe8d0a99471d946514ecb86463b2a7bac8871ee93b364438ecc9aab1bdc6aa4ca590fe3292616c6f3185930c637b8c30985322dc6144f03853a3c0a749c55d1d253dee3b288b29b3b0d5c1a981e710e636743a84f798dae1b8437188fd800a075447e8ab912e93dde14d830c9eeb0c847664f738dda1f643924f7182fe0e5c2374f6f804a10c27b6c5370c893dae29b87a29ed3107c46c4f6789f2) (ReplayFast.packedGroup 6 0x39245ac445b91b2116c46a4e4991b223541568e4920e61f5c3f58027026e04f432685e320eb1624749507391b223541568e4920e604f40138c1f0c9a013c7c85073855a178c2b284d7004e12ac6f6429985322e0a82fc6e10c1b1b8c5e1454590221d22163c61b11610a661898299058e3f7c57f8bad16b22dd42da86510a8a2eac1ce8893155a2acc55a8c6f199e27ac5068e5314aa360c2e985d120d61b540358063093e183433d867d20be2e3c8388d8f1d160fdc6288ba10dce241c47f896b124206042a686b4a0e312dc0e181c50e5223fc48287a70fae1f84490893117422e9c2a688011061417e0e88fd28c1b127c31c86af0a8e15ac49084db11fe1b9c291454596b219442da8aff0626220482f8b8f1fce2ba41cd806918ee360c2a281c3143e28945148677133a394c500895713661b541a083f707f22d1430680111a76031c0b786ab00fe41c43938c370952183a838c8ab0eae1d84288849517322e9c39782df10711836574888115fe22b43b08ba700223e1c30680c69fcf220430d88ad11621d5c3b083b507762e647f38ba68a8b19442da831318ee360c0e281cd143e31bc4f2899d149e18ec31c86af01ee03f4252854517a9417e440831303a2417c574861b115a22c41bf83b507762c5c5a2843515420fe44d48ccf133a276c36b846d20df2e64176875b174d41b6333866317c141ae1ce902b862640aa834c34310de17343865067864a21f2832c1c5039a36ba831cc6d06854186305860909ee13cc34f80310429417e1cd8c7780d231dc6c1505d896e416e3ab8d42a0b316dc2dc88fea0af198c81e50558dba241214cc2991705414e2e18904a09f1f2c00f8a80976b22245da4ffb8c2622044564e5d83a2383214cc299058e0c4c5d68aff171e3fec5d58613110222c472e8fed15420fe466789db20a20bb45d38cd3209e2e62828ca5b152e2ba41da8b16a09f184c44088b106fe3f6474a4e5d83a20c4c3098881115a22c41bf86d91cba2e643ad8ba70f521c2c53389b30686016c74d4e5d83a20c4c458837f0db238344c2904f14ce26cc5508b45075e3fd458b8e5d15d1413e0e886d9209b1c34825c4b70bb5383652f8ccf0e1a38341a14ffb86262e3c57f81d1073a22445568a5f199e2a8419f8fed07ee1b647fd429985322e0a813c6151ac7028c30442998532358c1638fdf17562eb45ba901b0cf619f45d0831315fe0e744498aad1566333c7298a01035e2e6482489ed174e1d5481349ed95fe1bfc2e385a513da200448689f92081412637290478b822832820c5e709e24102822c1810d6927b6189839d107220c417482e30f5a24b44f689210996100c113833e835f304418986df141a170c2e08fe90e6e2024498890504c207140d74fe983de07ac5e142999ac60b1c7ef8bab17062bfc5d68b7520360e741898ba105322e6436f8891155a28342e185c11fd22e9c821c7e111a93fa61ce8891156630447298aad199e1b7c55785a50ffa194c41c873705d23fa214cd01b15fe0e745ba8891156a29545598a011ca62ab46678b8315fe2e8414c86eb110a409c5d38aaf0b4a195c32986b32082137c3a7874905b21fec41188390ad2164417482e30c0a248430a892d02ea2ba2820cb830b4a142c7c384b7206b18542ed50278dd61f8481a8725168a15f60e18d8e85330c4c1ce86ff0b8e1d544488ba7155a2acc55a8aaf0b4a333c5008a550cae194c2be861515d2004481389f1003e10040e682e904b61ebc14c503f8ca640f62cf86aea07705bc248503983861c9281bc1c30e5540d637587e10e46134c64188dca0671c9c39182ab03bd40c66ab85aca05f0bb4236457d8afa177a816c0a306ed40ae2009029839a0cfa0fec231045e068c0fe50278d5e194c2654d63858e358c5d6502585da296a7f3cb171fce2d12811c5c30b8203ec5e14fe983d6087c4828e8b080624926b1c613110222b42ed871b11a928de2d28b9a8afb176c02d871b06820fdc46e42c7946e0b1c5d68fc70afa2eac5c18aff16d62d647f48b749a3728842e84a3b9a362aaa2becfc71fbe2dac5ac8b750b660c4c80f901b174215f45b58b590b662e0c3288b9910fe22b4457862706fe0c4c1da83bb162e2d1421a83f91476288c4d685d120423a2a51dc9c71476358c1e95021896e070c6a1501d920e252a6d3c2130dd3002c0d88c36858f28dc3748bad1f8e3f7c5c18aff16d62dd418985bb058e40722bec6df09d23a3a163c5bb0626407c2be8b45072a0fe4375887f115a1884574817f0022406c5d08da712a226b4517899f019234ec74585f10dca1b9c043808300ca070c0e684df09ca240447f87270e4a24847f7874f178212dc3d386530a32167c3fd81e7086e0b8412f8559058d369e0bf83f913ba29447b88a5b0d621acc21b843905ce195c3298599125d15f62dd846318b63fb458b857d17321b7c6d38ae90c4240522becc5b162e0e0c18985bb0dd621fc7fa8ae9002228ac6d38089146228d437286e712ae26fc06480c706a60d540ba805d087e079c2be501f8eae40765cc84e91d1e1b7c5d0901b8fae235280cc7610e49405e176839508d940561dd88b498b7220c62d457d920a1d2c3a789310ff6137c28e85990af9404e2c784fa9fdf1bac3ab887f0e911ba651b8bad0dfe3f1c7ef831317562e0c57f8b6b16ea0e742dd8893155a))) (q (q (ReplayFast.packedGroup 6 0x44966b9840507923ddc7168f37119a19a46449124a24f2adc4495125880a2d641898911138e0f247bb8e8b20560d040e289251252016c4a089970bc612dc4498aad15662804892806d2212004428784a309422832892c03d00820f5c50682bd2219448e3389121921628fa4d5c1cd20560a444d58230a23f280428550878626101479b8ac5157e26b44e19086a23b3cdc6748f309fe73fcc036511b95922954358503d8cd240f2887c615221d44662fb85f1008e024a88bc03b0b7e17ca88ac76118b5444e000806ca2231664359510f9112028c1bb8d3306460c942ed84a90019401e1d79006a21b1dec13250279112409a885c5df16a94426745902b220f07145ea51058b7e010c2f9510389a2176a880c31320560d04485803d21ff257c08050fd9e0e177a87dcc8920d543e63178313053210141e48f7717062bfc3328e2d158a2afc5648a23145e270c52a90f507060e741ca839b17562d1457482c716d616cc6f08dd521d2267c24f806b21ee0f541e981ad120a2574080868102861ac287bd0f702aa051c35850f79baa01ac87485b3062625b415e83d7020225744ac894912ca024c0c085f50a061ad24b6c44713aa25b401781811d7943d63328e2d158a33044d68a23062610141e48f7711263a2c845902b06822a8c5d581c500c601a45c78ae91fce2dac2d98de1133e127c879c8ff09862482878c313158a2afc4d6899f13860f541e981ad0f02099400c81cd0202018c1a250ef86262b1455f89ad138643ac1ea50ed80d60d126b1c8830c36358a875c31321160d040318100a1d316e403185d2a1cf30444cd50e58dae37ea871c5790be1436e49690db1781438643f8752a1bf019c06550dd925a2f0483690dd21aa35d286ec06700be436e49084bd1201436636e86db12010a6614c8b829fc3220c7f050d782a60d4a14cc299175943562db85b9120143464d8895518fa26bc5008c0100d2004426390ab219b34ec3568512a18f12dc39350c38dda1c92860c6eb1fde13dc61b50b7925a2f044988905124241b425e5095836e09f2839c69720df114401b4731930a08aa14cd07305321cc445f8ba115fe21a47ee8b45072a3f745a283f9062637ec80d8b8e9fb71354394473186262bfc85b8bab0e620e541cd8b45218e2ba2398caff216e2eac18990c30e622ba40348fdb168a407e1fc90949fb7430486790cc8e63430c57f90b71756171c189862f218e2d141fc906f16d616cc3988b17203e422c8158e8b0682070c0e280631fb643445508b8ea1a31b5458b83c920e21c943eb8ba121a21b7c869c87f1731434674b8c36a0e31d843ab8ba71fca2e627edc3f90626267c4ce89c713ba287c1ea908d1fb5407e1fc8313135226c46678bcf138631f44ed835306a20f54846846f08da023c0f4811f05ce3f6e85e81008e6341bc5b585b307f20c4c44183b5115e1cc40e881cd171e1d8480f8757174e1a0433f8b9905da1694274846d1fb627744ef86d50dc226b44ff8e5321160d04285806320e141be1fc831311023f9c30d8ff7115a2e3c4588b17154226a46678bcf13b60d4482881f120dd431e16390c7219f16cc5b550cb968a10d458b50c395fe42dc5d5831321862dac2d990cb15d201a48668b4507f210dc21c817f068226a44d88ccf1a2631f452a89db1baa3af452d86670cc624b41738920a19b34fc69e88d5171e1f740e88ba106861b6465550cb95fe42dc5d590c316d616cc18990c7168a0fe421a843708722c5c44183b5115e1cc40e881c5039a2e3c3b0901f0eae2e9c33f8b990b4a24c45e084e920da3f6c370890500c643265138dd49fb728344fe8a6b0a22088439c473187f20c4c74589af135230047298913133a1cc45c784c71fb51cc63b08757174e2e6417685a504561cc441c50c795fe34fc69e88d5171e1e9c3ee81d117421b64862c99d14ba1c2a861c31321822d141fc8435162e3fdc574806902fe0d044d889551a753fde440861b1fed430669f8d3d058e23545c78ae90f4e1f740e8806917420d0c36c8a06a17f300438550b7862618bc1ce8893155a2adc6378ccf138a3f4c48b908b20562e3c69f8b4507f2363c1a081c500c642f485b908d02020f5285ec95d12be24144858663097942de1ce8893155a333c1898fd3171e34fc5a283f90682018c6c781c52056422c55a8a551566280421b8439214642dc82b859920ca24843578a0d11fe173c251850aa1770c8c85cc325001942de33b845aa16b2224858860f21671a5c01b50b189f200da857c6a70a1542b60788648a157131c2e890a990de30fa853c2b9058608aa851c893155a31bc85150a5893e2832851c92d12622f04490906d097a42844824fd3999e297c18981d120d23f4a850c5b900c635d225ec5b7097a17426e0caab156e2f3c48b8dc0a13f22246b1509d8ba21b5425b87288b9b41942e6859f0a15426e263870e932b04044ca8264858f0eec44082c6a13320cc41882e31f71425e2db86e5133d42560348f71212733441a050918df609c43cf508f8b6617ca846c3f902ee11ba845c313080642260358340a10f0d0409083d49323256c4c8826507ae421601e8100a0fb1bac3e7907ca1071bb43ed8728a1030044289507f8dd641f63aa8724a0f71ef42d18830a0f307446448e8aa0ef07443875073853241cc5d64675803e290433a50738792) (ReplayFast.packedGroup 6 0x3e1a899cbc1002244ca8dcc403073a22445568ccf20d62acc50091b78b8e19d42a9854f2101455e8ab8182835b06b48864e558b663952878cc9d136d0afe1898abf13860f4c15f83d5158a26b401789271782265c4af90f10b72435408081c521d933a66748e2ca36b0e6c6b651b399d20d028d8c5bd0be146be2528522a35b38b470a86aea357344c4fd51a9a2b21aca8d3c4051c5a3cdc46686690f8e248286ec39721b946962d985f0a347028c30d80eca343169435991710301467e191800c9a1b01fc686519d873636548158be0a02f0fe480b519b8d6640fc8ccc175125d465e26f84b4a32b40ac8a0916f2131464e74d9191a29a19228add15b0c89463e3e78722a31b2504036518b8cca44f28c4c729230f295c3d1518594ae1c928c1d06d1fa946062d280170c4a3434359517fa0ca17242d186aea2fb175c2ea866320c945ee2d29080a2f3263c1324e0b9112382a8bbc7550dd61f8439251758c2a0eb4051906108fe03b28b1c65722c53f5635886af028a06042d18fd4a2e70fe47b851718b4a37f409486b2a2df155c33a516d8d66168c33a516b8b421eb441851698646459e37d887ca2cb0e7483c907707ee36d28b1c0f70c7545860b28058a2bf4534326515d8d42456e0b2864ca0c3185483051598302455e493896aa2ab1acc2a786b0a2a708443a95151896e42028a7c20b06e9453609a804f00ed452e18983f91ee20f548a4c9c513b5451e2ed85df0c92191402d8135009e045c255855d068200cc1fb853d228b1f7446d5141862645028a1c7d711b545062018f2ea27741b45e04c919112028c30784af0b0e005c64884fca26f137c2884c9181460eb4072847f192144760e28342a1f71f5c3944d958626100c6ca50dd8626407a843c95114a14216034839b062635f47f38aad18de333c1a181c521b9411600985109fff2acc608873a9923221c051837706e628541928211001a42d427b8c909c6324b47184ff7873a224c60b908a9fcf0e7487d4e3192ca4112713c407119a0a2c1e94e0383e22f465e888909413156c2d6451787fe05fc23742998532421457f8a0916b2421c57f84051f5e38b455f89c307923ddc1898e2716ea0f5407b80fd14122d645648a5513ca2b1466089ff137226b45c18e8b20560d0455181c5171e224c5d58ff70a2e380c58b8fff06a5145e574806d1fce24f44a18b6b11fe242c2dd85170c71389e57f8a0916b2421c57f8a0916b23ebc7168ac914aa2b1451789ff137226b45ba8b83062610141e48f7720560d04551805b171e44945d58ff71c4e2ba488e8e03162e10fc22086af1f722e9c3b08ffb1c622daa701d1371c062d1289bcc5b0ec243d66fe8ba69fef2bfc33b8fc71fce22043098ffb0c0a1d8426f913a94133ebc7168ac914aa2afc4f28ac514462dd45c1831307923ddc87a85b507060e741ca839b133e2c5c5d58ae91fee18e431d80f701fa03ec25286b10d5e06042b5896514121b9c47f512f993a38b2830c88901460dcc1bb8323064a41840064a098ba21ac4357854d14113fde7fb8fc6969319945a450f997c244da866c0a311120dda842d0f915fe2d64842908787060e741cd8b1717563fe45745085a1f22d6457f8b830c5e0c4c14c840507923ddc866908722522eac89789a9136226cc5e789c312aa2b2c1ea83d31c5a233414586691216257c89f8353162e3fe457480110192031c0ba9084a27f052c0218100a25f2d648948bab07923ddc8438313080a3a2c8158341154607145c7912b158a2afc56589b913fe270c48b83d507a600f489f912f1ee224a48809109168a265c014814b04ca0d4c3728b17133e220c1d785bd1a7222c289fc03d16b22ba403686211ffa24f458b895906a6052c080512b880a0c4c1a0805b07923ddc8438e2d119a19a474d85df0bc62dac31084b715d2017400891090b7a1384895902b1252265c74581c506260f541e991010052053c8868e8ea2533224894913d9ae638b2894c40506260d0481583c91eee421c3348911124a271c4a083d51126440401e8ab50296050c036895500220322866d0f916b22bfc5c1862f06260a6420283c91eee44945d590cd158a2afc4d689b913fe270c74583411546016c5c78e2715d244bc88e8313135a0d04574805d15fe3a2c0e2902b13fe44a4494910907ae265c15e82650dca267c2de84a116d63fec3b0913b9f0e2e9a897c05b03862d648978d390022167c82d84b70a25416e28884e920b62e62897c5e1096e00442cf85129c4f2bfc3108ffd162e005c21a8b451fea0eec43f80eb173201fc71350cd96b22bfc8928bab0c5e10141e48f771c5a3cdc46686690f4e1df44d789b1122628046088955219a0a1c3dc87c30f8e2e845d38b8f0dda1d843928ffb14ae077c0da8b6b0f3e21f43fd881111062e6458b84e903e21cea866cb5917c244bc57490cd1a7200448999137058244e615b822ea26f2f0489ac59909ca1442899c151028e0322286c59909ca1432898c1550cfe2f02866c5df0bb6016c25b8011219944be31085db096e3ff458b843508822d141638b6b087e2f0427285990a1544b636b870c8efb0c4c745902b06820714494805b132e3a6c2ef85e316d6188425b8ae900ba004488485bd09c21df489483d72257271c4ff8a2f0a1a1a9c2f85129829a44023bec2bd04ca44343be896113cd)) (q (ReplayFast.packedGroup 6 0x19dc4738b4507f20c4c1ce8ccf0682016c6c781c5038641ac4e287e10b8e2e0c7e38b6b0c5e191432485e311b614542ae80f1026e12dc013829f13222e8445f83d5129610dc0309131120213842de86e5094d26464738b450dda2f9c4229010929703c434083c907aa10dc898893f132201b43b980391d2600cc08b4097968a0fe41898aff17560e741a08d8f038a2e0c1e480b702fe3dc452d805d078e10cc21a8439044e2c5c064807f1296179c444809706ee251c85d84971201252e33b8fc70c56451a110cb8315fe2eac5d68299035e239c5a28221129533c618990fc93f3016c2ef494b95d20e741fc8313129618542ef805b0682305c800494b87f20e74189891114a2171c5c18b6b1a5e2ab45558ccf1a26363c1a081c5222e0f2c036893d11fe0f3627091b0879705f409686b08447251447f84e1223108861ce83f9062635f466b817f1fce2ab45598aab156a2adc6678a011a26255452a89171b1e0d046ca86b308de296c02e854f086a10dc21c8227236e44248ce80c90b82251c5e08ebd012d06be5d68aff17560f2c110894b0cee2eac57f839d174e22445558bcf053223ec5c18313035e2ba41118fc70c2a409c58b835306a201fc0f88609110a2e620d7cbab174e2e0c57f839d11222acc50083cf016e19dc5568ccf0626178c02d914d06820fdc8a18ba1117e19247e38b750cf619f40d7422187962eac57f829911f62eb41e68221129527b637786f1001908865c18aff174e2ba4111839d11222ab4667906b156a29545598a011ca627ac5558b751fbe2ba45e78463174e2bfc5c18313053227b45b586150bbe176c02d84b7002e0d0c8ba85a50a262c5c110835093db344c5d383130b76458c4ce85f30be2128c7ea8653124a27b48a183f70682445c88449ed89461b545d086e70dbe402c4828b99201a023c4438b1684470e744488aab179e2acc6088a011ca62ab4667831313da236c3f587ed004e01d42ef861504462daa4f6c3f719060d0426984468447450c46d8ba10f4e1fac3f6802700ea06442f1813f096e134438d810b001a169428585131efa20ec26f822317323f146e68b16879b2bfc5d58bad079a252e5c7839d11222ab4667831303a20d0c02d8a5f19e10f365c18bab15fe0e745d38891156628045568ccf06260f3c1e683f70f070d04223c05b0bc50f365c18aff174e2eac1ce88911566280437f8aad199e36548358ab514aa394c2e383cd0b4a40fc008892513de132a1e6cb8315fe0f3c05b8bad0b8e2dd42ed85e32286236c8a68ba10f4e1fac324864d0b1214f424b83cd02ea45b435843cd95fe2e0c84c87ff10021ff448689f9208218aa1e5cbab15fe0e745d3889115562f3c5598a011ca62ab4667829911f6118c5c18313079a05541e5833f0682016c2f184b70b4a144c28583cf044e08842bb8839058a00bc49389d51296111c1aa85ef007602521e7c4b722f50f2e5d5829911f62e9c1e681550cee2bfc1ce8891155a333c8358ab514aa2acc7298463175a2e0c18983c907ee100c1e783cb0f0627b457490611f8e2dd4813867b162e10fc7dc8e30a0c32ba40aa8677228e236c30a87a716d6426433f85a5058a38c24f6cbab15fe0e744488aad199e297c18989ed171e07441a1805b19e1415636b8b9899e336dc8b249ed97062eac05b8aff073a2e9c4488ab31402394c5568a77199e27b47e38b750cf606bc8a18ba0835f2bfc1ce8891156628047298aad199e2e0c1899049035d27b633b8aff175641ac1ce8b8306260f248a386452286236c28a8ba10f4e42643c6857b0ffa1b944f6862a8f070f3c20183f702aa2bfc1ce8891155a333c8358a5f0b8e0c4c82a8ae90f062e3c0e891a9068618bc02d8fc712db18542ef4783879e0fdc0aa8aff073a22445568ccf20d62ad452a8aab1a262f3c5598a011ca629dc5d68b830626450c5d0878315d21a9c1e583cf0806055433b85c7175a0c4c1e48b7522de19d48ca91471076154c2a482c50c2a1e345b5886f0a26142c4b6822319e1415657f839d11222ab4667906b14be2aac2e38b83062641845c781d123520d0c329863100ba24944ce86db20a941865c18aff073a22445568ccf20d62acc5008e53175a0c4c8a18ba1236e1e0e317867b20923f1c0d7c1af13d90f365c18aaf15fe0e744488aad199e0c4c1e6833f038a41e45c7834120d62ad452a8aab1a262acc5008e5313d627142e38b83228244cc83088c10ca624944948941132e01b42e1803d133a0f5c32082bd0f060992830c5c7175a45bc33a85430a9e320c8308830a267333c57f839d22820c4c1a0906b170602dc02e91b71182194c88485c1133a128c7c343cd97062abc1fb8aff073a22445598e53175a2e0c8de9133079a0f3c20183f715fe0e744488aad199e41ac55a8a551556344c5598e5313d6297c2e38b83062641845c781d1068646a43298925003e2504505806d0006170c4ce86410db215d429151a9a2de19d42a99076a0c30b145748433175a2e0c8a18ba10ffe46a4317865317c22f042208151162e0eb48308fcd16d546a6574843308c62eb42e3916f0cea150c2a788db10761fb416f80270322122c1d691a908822c5a899cb83155e2e0c1fb8aff073a22445568ccf156a25545598a011ca62eb48dc8653233a44cc8dec8db23771e9c6e3513395fe0b1489980b70af2) (ReplayFast.packedGroup 6 0x237c5d382ed072a0fe41898223135e26a44d88ccf1ca62f3c6898c7d13b62a5c52d847520a211b458b8ae902de05f40a486a9086e005c8d18dc51f8e2dac33f91311262252404b8b5921d227846f08093098617d45f085051355025e33b83c9012e1884324807100ea03b40b0811684472bfc4718b45072a0fe474581c503860c4c1a0805b20562e0c110867711be2e9c04b8b59211646d40318ae9044627744ed89d9144626e44ff89c513c237344c88ba10fae1bb439288a720e22c5c00b80a30c3603aa4c8ca2306260d04031908b205622fc84b899122123b9e26185d09b9b2e0c85e8fc716d618bc340867f020237345d087d70dda1c943948757096e39445cc4dcd917e26441ea843721b527862d98b6b1102186c6b18609162e01fc6dc422395fe0bb423a846d1fa6052435486ab086e186c5b5867f2262436c5f08901144a130c270911e812f2bfc04b8b8284432bfc4718b4511be2e9c176839507f208845c781d1154226bc4d48ccf1802244c68989db046208ac54b8a5b08ea4144236800f03ce2c5c574816f0866468c1b98b6b00fe088a2e6c91f1249088e84785f316b221bc310904c84432bfc4718b4511be2e9c176839507f208845ac8223135e26a46678e531a26276c54b8a5b08ea414458b8ae902de005c2d288390ff6468c5b585b30be2137c2748fef1731088e57f88e3168a0e541fc8e8b03860c4c1a0805b04422d648da8ae911be2e9c176822317421f5c3768725114a229c7e9801713c203bc2d28a551dcd088e57f839521160fe418983411d1646d457485cd038a070c031902b05da22fc1118dcd149a37f26e6cdcd133a294436f8a23173241742e84223917e2bfc1ca83f91d160714189834100c6016c8da8ae9211640ac3318991124244244ec86e5152e11d47e98a0d02ee186c516822316d5173602d8aff05da0e541fc85b30b9641945b585a30c361abc2e68fd395fe296c23a905115d205bc00b80ee9c6305fc036422195fe238c5a288df174e0bb41ca83f9044226a46678d1313b62a5c52d847520a22c5c574816f1106188445980170eae03b45cc807f01462dac27485f68b9b245c52c45c9a356142a110c8e3168a0fe41898aff072a0d0402d88df174e025e17685e30bbe18845748a5b13ba27fc1e7408d95fe2e0c5d5839d012e2d648008aad14be02345c781d11fa621a461f408d975a2e0c57f8bab012e400455b89171566280455689c5199e31bc5ac8ff715560e741898299011a17244738b4507f2363c1a08e3116b2070c4738b450fc20c4c1e48221174222fc7ea8063038a0fe433b83130b6a16dc5ba89050c9203c41ea8437087224c42bb85cc84431f844738221228538c635486a70b9e11d4113c2270a2517265d68097011a2e0c57f8bab20022ad452a8aab156628047298aad14ee27146678c6f16b20a642e488fa9923168c2aa883093eb071483290590b46259464845c995fe2e9c33b86ff1fee3f9c5d683130b9222fc7ef8ba10fae1bb48a183f71906150c29889290f461e743258a7f04b21fec07887cd07a2055484c45c995fe2e9c5e78ff71fce0e7418985c91c622e84805805b00d2018c574899113ea26742e886e70dca43ca4facaff062616dc46d89f507ee1eb4884500b9bae0d02718c39d06261bb48a183f719060cfc1a085430386018c83291090e52267425184b7215e17422e4c463174e2f3c57f83130f4e1f5c5d085c900b601a40318ae9132227d44ce86e70dca24044828967124a168c648c6b5029206024fac67710de16cc2da8b6b16ea191428a8c910f1a1e1458b825f04c215ec86d815521ad26462e589910dce26722e4cba1174e0d0c8be85c90ba6130c83245c98d4e41b42e48831107627d44ce857b10021ff411386e51782144434084f0811b2e0c57f8bab20022ad452a8aad138a333c6378aab053202344738b451b1e070c3f083c91c6222fc46d8ba104433ae41104e3196b20c4c1ce88e7168a0fe41a080631fee3f9c6c781c5217a070c3f083c911b63ae41108ba113221ac435781771c623f5684e899c9c63363c0e283f91fee3f9c1ce83130b6a4194875859707aa10dc85142218dda1ca43928845035f2ee426a408d97062bfc5d58b5920022aac5568ccf1566394c55a895514aa06bc4e28ff71fce0e7418988fb174e02346fe86510cc608845ba83f711a6320c19f8341038a41940318e31117e2e8437685310f461e74322864d05aa05948594e319b9a26745d086d50a621e8c326825901e20f5a110d143174222fc23189c5199e31bc7fb8fe70626236c3d3822100c637343738a0d0b9637f26e6c9910d5e168c490905911fe3706372899c9323198c2e58925133a252e3728904844322fc7fb8fe7073a0c4c1a1917d22fe26746ba906d12ce1694359883103021e040a3814307b1023647d8463174e2e0c57f8bab16b240045558aad199e2acc7298ab512aa29540d78ae91a263fdc7f38b6b211e01fc7ea91830cc6259c492808d1742450c2429180811b344c84785b3062622fc4ce86e50dce241404691a0835f0c4c03491b507ee0fe45a288e7174e450c5d088db0f4e169469d883102ea1ffc4009084812f2bfc5d5839d175a0c4c14c81af11ce2d141fc9079171e224c5568ab3156a2adc6678e5312aa245c6c782210cee025c574894b204e2c5c21a8dc09297)))) (q (q (q (ReplayFast.packedGroup 6 0x10f449651d194c226b48e7c70b239b21c419f51cb91aa236415691c7004e158c36486d3090647260af8198a38f04f42ef51c5898e16d48e1d0850e11470636e8315133d2f4e0e58bd28a8b1bcc2a251bf882a1f1c46651bd8dba0c5450651a397c2468a8dcc4050cb646de1a08c750ba546c60b080aca3531bd48d3c6f70019468e2bb8155178146861a982c106a946762de84e10be9466610483b304a5465679b886d1e61461602e9183862e0d028c0c40f072e26b45308347067e019402e8871062a1c2c38687c50f8e12ec5ea511591da44528bfcba117322f7e36f8bde9f3f21ec7cf517d832e03ba83cc39d20f145d6408874a9a6316a4698516f8c16163467b516d8b1e33da8b2c61d200d453e2698e3aa29716ac36951478b6a18ea89ec04d00ed44ce1828862a2570bcc115512991ca2362892c0691afa305c1a0511b834a0a241325119834e0752888c5b31cae17ca886c123224544060318904a1f323bc7fa509791de401a481d0970dce240a87bc7bb106143ce2d98a3a9393272456550ef98fa279a876c1970d9935b61cb8d6ca1d70ab421450d78952135a62bc87f18ad42f6257858709f542be36686d30b0616ba806ca6d145e4032725c1d11c9534f663a85d4943b34f450e509d8d2a1a4c01b509980b61752842cc01133541c60e8822ca0df016c830c61f0bbd329e3f58ca6a0bb05140c2505b8986142a6fcc1970c3237e2828ca9110614136118822d056a0bca820c313080643b2815c6590ba1404603485d4a01b13a4805c73510de17c2800c87f0eb622ca7fbc4071fce248433487c111953f9e3358409119d3f56191914e9fa716946fe903d0d6619ac8cc4f8b85d220ea7c3ca511d8a40f44904407880e37363e188cc99e31abc70a88ca94ff0ae4161822e93eb0a5446649e1874226ae0bf84729323114c837477d8dc607ac39b46a9a30a1e7a15fc5db053312ac110c55d09ad025e8a685e2811b0a641e4831315fe02347bb8405012e2eac110839507362d1457488ed174e0afc5c781d10f7623345628a61135a41dc1a284b700b61aa42638b588d5318842f042bf95fe025c5d58221072a2d144768ba707060e6c1bf8017057e1aa45ac46ab89a242ea15fcb830b4a2c5c5748097175610141e48f770cca38b48d68ac5158e2afc5648a23145e394c4e18a550d6a05bc0a491a31f8e2dac317867f1baa01ac87b9159057e4012354c383162e220c1bf839b15d218844598383162e176c2688713079f42ec43e422195fe025c5d5840507923ddc5c1831304422e3c55481d115462e9c4d789a9136226cc66788ed1802270c4aa8a551596276c5a28e2d1e6e23347c591a70f4e25644c786a9079e2ba2354cb830cca2d6431085df0bb601c425b912d173221fc40886f310fa2ee43cf81bd00190f3e5c186650cd21f1c5f0817f0a2e10dc21c8bc1079e34e42b5c67f22210f3e5c1866516b21f1c32a83c91eee177c2ed805b096e031489f870d07ae1b74886422195fe025c5d5840507923ddc5c18221135e26a44d889b3199e28044e1895514aa2b2c4ed8e2d1e6e23345c1866516b21e9c20288c515fe0c4c2b58ae90c42177c2ed807100ea12dc26884d3001a009c37881db0e4a22643b0875711f22e9c5cc84630b4a0f3c285867709be13a43028b6a8ad72e0c3328669080a2bfc18980110ad634e4354851714b610dc21c82e721f11aa65c18aff002202dc5a283cf11da1aa45d380c90bde3e1a2b5cb830cca2d642ef856b00b62e9c69d88ed02fe2d121e7cb830cca2d643d3866907923ddc5a288ed174e1f0c3d5890b12522e844b589970dda0f3c57486210bbe176c03884d1001a16940d086b3030200a40a3826507a50f3e2b588a5079e1c8a2b5c3cf0bb5088657f809717562e0c1108b590cca38b45648a55158a26e4189840515fe46d4574908b18860f247bb856b0cee1aac4f08b4513ea23b45d346ab94460c4c1a08063211617444cf849f098644222b5caff188607143328e2d158a288c845902b080a0c4c1a08063217a2b2c48b8ac914aa0f247bb91ad04461aac0bb856b08da10dc2cc90da8ad72afc4f28ac514460b8423490db21de15ac2da86388d572d1447690f48443088457f80971756101418985c707923ddc5c186ab168a1df43108d3915d219e4340867f1e6205fc4c886690b3e38b470a86b4932346748808bc1086e452a3bec40519e11aae04b8bab1886070c20283130682016c2e38b8311da2e9c2d285df0c4234e457486790d0219fc00886ab1c5a2b144ff83cf20b51aae1898f31080a0d0402d83c91eee19a42f1919d079e2f044fe8c5305c6327454c8dc50efa44aa110caff118a08845a288f910522bfc04b8bab080a0c4c1a085c720561bfc1e48f77170627e43108d3915d23cc402e817f044619a4494910914fe16f427085f11d1e28b43728c9d0f922332111d11b1c59088604b8bab11da2e9c04b8bab080a0c4c1a0805b170616942e391ad0cd219ac2ef86211a72178c57483cf00ba27ec8848d130799025e1ce913d17060e748c58655224a44a2046caff17060a645d6808d11c6237c5a28ba707f20e541768221012e2e3c0e88aa1135e333c729891313b608c41158a9714b611d4828846d001e0b0458b8ae902de05f435591a310762dac3de87bf17c244c204bcb83044219dc57f88e3168a) (ReplayFast.packedGroup 6 0x34f62638c3f068621bc69e52238c3648861de88b0a43f1b6c36e8bd4a43b13a400880690b6626bc4d489b11402344c4aa85111aee34ec2ca867702de486e36788a50d952a5e1768a96a43319b45ea521793ce27a46cd4ddd8b6601a46ee8a2aa42b074417691d113ba11b2909c5b31aee38a46fe4a2194421ac2908c4c703a2298a907c4c909822f52906c99d157d482e0ce8159240e1922904c5890c99481e0af819ca40b1f1c20888d0a40318442ef51f783a639128f5c7db0fb2009a67fc1f10dc20d5404789049493008c01087f691af17d47328738894f13a4008873908d333fc288422f83e2022427480111b3628c451a891312ae26fc11780c908d20d5a233c4ed09de2f0a0d7c87f1732220c58b888116d6228444e88a311ae12dc253846715d20ef457f81f1149247ac5c78b59096e13a48fb87390e761b7c3fd8ba11e921f5c0d751f78b6629ac5388c6f18a627a46f0850b0be21654353920094932e6458b8aff03e212dc188919116ea16ec8f58b8f20362e8436f88bd09d22834535873888cf129c46b887f1732220c58b888116d62274451837f23ee2d1404484b7062229249028b590b6601a48f985d5143e28a45e7895706a6119c0625205971e1b5c8c88b750b7648147f58b2ea40b10d47ef835323fb26fc43a51919c923fae46c8f0991aa10842118565004d292604484b7062229245ac84d309d23c242dd8b751c922fbc46c4f098bea28b466788d91e12177a524c31123f647ca292c5b50ca2360a253c8d7110622045b588a1114621dc5d68525171e129c3d38725149247dc57484b7162e0c441bf8b45077e103c0ec81dd23e62d6426984d11ee7009c00680730bbd292643b8525171e228425387a70e4a070c5d68883162e0c4443f8b9910f20dfc1de83bb15fe295c5a281f1081e0cfc4d48bcf06a210cc21a8b2f07ea0fb4354c2a91fd5129e2928b8f175a220c58b831110fe2e644408b6b1142228c43c887706fe1aa45d384a7130a26dc4ed8a6b152246441de83bb15fe2d140f8840f05da0d541a8917f149208ac419822f08ea01fc0478091086610ec59781c3038a1fec401800f02de3b4c3928f731f762f0407382a11202009c24b806f80de00328c8c4a7136e2eb446b84b711062c5c188887f173222045b588a306fe2ba4044835503e22bfc1dc91911689129e5d688d7096e220c58b831111022dac451837f094e2ba48fe91f7168947f620791fd23e62d62253cccf193a1aa45d38525171e2eb446b84b711062c5c188887f173222045b588a1114621dc1bf83bd07762bfc5a2840f05da47f419f8341149223444668b59038607340e2806300d62cbc32d866d10d221ac45b872516ea24945d08565120a1f6c27684a7004e1454901c10d0c991aa62928b8f175a235c25b8883162e0c4443f8b9911022dac450889d114621dc1bf84e923ee2d148c883bd15fe07c43548a6b14e231bc8fe8c5313d22d642d98de10a1617c43328595240319dc3648b828d531cec39c87fb0dbe2e843e786a8a323103c274831115d202248f98b5923fa28b42fa8fb50b7619dc5ba91910bbd47f62078ccf21f947de4408b6b10fe2e6427488d7096e220c58b831106fe0eec1dc8ae915fe02240f8801106aa280c28751f38b6601a451385d48a4b2eb446b84b711062c5c188887f173222045b588a306fe1b5c8f583b9077a2d14574840f23ee0d044d78c010e122eb41bf888310fe22045b588d7096e47ac1dc8b45162e0ef457480890622103c4518b9923e647dc1a089a91362255468981d3039613a46cd8da10b7e14928fbc05b00d2177c5ac49618b76267a2fcc67f1f6914964f486d70f621f1400f89251242282c48285bd09da17e44b0857323a614944db88b9141947ce5d68b45081e2e6436b84b706220dfc19f89af18021c328f7c2f108e947ae5cc86ff15fe07448968a5d188247f246bc883162e0c4443f8b991142227443c887706fe235c5d691f3077a0eec57f8b4503e247bc207833f135e26a44898c11179e0d442198435165e47ac5c786d71d2a1e9c3dd822b0e6e2e9c16f87fb10bd47ae393903303b6295c1f683f51fd704dc21848d791062c5c43f8b9911022dac450889d10ee0dfc8f58aff23de47dc59788d71fd623628ffc08915d13fae3d381f106220fdc19f8e9513522e3c5e78ca706a2109c7f548d795fe47bc5cc8b170622235c39183f7067e26bc60891fd89d238928fbc89d11aa47ac57f8883162e0c4443f8b9906fe1e9c8fb83f708463a546538b8ea3ef227446c51eb90fe2e644418b1711022dac44e88a306fe0ee41de91eb168947be0e181d123ed47ae1888ae9011247ac8fe894f136e0d4c2ed8b5923de03142338340a3fb2ba48f58ccf068247ee1fb88d8a3f30d4c5fbcbf7136d47de3938b8ea3e7228c57491eb11022dac4418b17011221fc5cc8bad23e647bc2ed8b58a3eb21e41f783f5053e10c28f9c883162e0c44450887706fe0d0c1a081c3081e1c9c5a28b8f077247c60e88afea3df16cc4d48d131c7d47b61f7829f07e947ae02d80690bc22d628f4c3110dae345c74a81f114ba103c6208bcf0e6e0d548f3c35102a23bca8f2c3ff1fc9478e41891e198ca22428efc2bb0352098a8eec2ed1071476e207839503a247428ecc3270019475e6f191d594be2a42842c6d9210a392a8e9c3532342)) (q (ReplayFast.packedGroup 6 0x4f3e148829708e94f362ab85510d694f2e36b8736a58b0e5c96253c98cca35ba9e3c3a311214f163df8920a787095c12a81b103c54f0625784fca77f1f4446a53bd825211ba491c92305e14eee207831106814ee64448e7ea76f0b0c5e04ab189a22ac29dac4e91db14ece0a885f2a763104c9d7c66f119d3b9e3368ee6a75b0ed4459531985ca4c629d5c7c305d620ca9d4c7230e52091c3b753a78eae22ba9d2c4110f863d629d1c069068d4e861d58ecca1c715ec871539f926e1a1a688c011074234426b8c7bb1ae14e764658d25896e34929cdcce725254e660e1822ca72f22ec1ff88cca72b15bc2bd8830a72714e43224bb38eb22eca9c8c39b23e54e3e36f8e68a71b25940c1538b8f52374a892c39f224a33e60348cf8a71312c427e5387852211b29c2c7a7105a236c1fb846ca7070df411f8376a7031ff43d48d0ea6ff223c60c870ca6fb10cc7b84d939b263df29bdc11507e51ec63d8870aa6f3038403e4f3d999e327420b83471d7e3cf29bbc87b10ee0eac1bb4d6b8f7635aa9bac5b31cd14dce956846ea6e3199471c536f822a19329b6ceb50cca2a4464e8e38a6d71694263883126d3475438453679a2635da6b4c665098e359c384886b1ad14d9625684d6a6c7297c5165361895a4c4a9afca0d136e2ffa9aeceff04254d6e02a887ca23b0c5488e535981de03b402680b48ea321dc3a85357910e21f29aac70d10e20d0a9a9c7d9099e1e742c784b4a6a30c1c42f532b8eb24caa9a7c1d1140e2a829a6c8830ece4d2e1d988aea6931ea43c245ed90e617b2110cbb904414c9e45b8c9d18de21ac33285d121d201ac99388d0a5630de49588376a68f09ec3d14a8d921a2a325f1c6fb0f220aac5f18ed28813232c46787c108122482805cc411a26402a9a2c41d2687043409f53418f52360299fc699267b0444324533b8c26176a829c5c120a54ce6006804d0bbd4cde46c88d50846332299ac5b517754cce3ae9331840e1d2a6dfc7c51b7d4cbe81e86af0d621664093892ea65b3f9c33484071e1d4cae3ae87f8a653333c64e8c6f073235bc2078bd321d221b445b8ebf118e4224993c29509821554992c01f15021f22991c70323994c864488c191b4948269048648a63f0c441c08350a63b05f433386b0a63704f403b531985d624ba972c1d325c94c5e43c85e3262b3fd403b51e9870647a2989c56509ad4c462af853ca4a7494c447530f91c63f72986c55d0a7548f614f923ca6170e940bf8cbea61324444ee5307826e045a982c8e511a94c0e14e827ca60304e424852ff870e0c4464752fd910a1d4a5e9c40f11a1130626484c117a54bee37988110e994be62fa85770be5429e0f790a70e6d362e2f98d8b01894bde4748fdca5eb0eac2258f74a5e7072c18a8342a5e30eac1b952ef81120312690cd210ba94bb60348c78a5d71d9c45a516591de4592674cce918854ba6379881d24594b9e46688690e154b968df84151d7d4b8e0b080ae9083210436752e18eba338263cc4c718f234f296fc40b03a60d1a96ec4e925b716ec33c85f0a5b31a6430449d393a611220abc0fb0872055a963c011258d4b5e20b8065068d49fe10a82d924fd4b56247848b10b223ca69ec1d11a7a21c461f52d38b2a0b7c43052d189761b6c38652cf83ce094a966c5a910b94b2e0bf80c4918f21ac4638e4ca59323fc00992c789c6143a962c66524e221cc6c152c38b7619e42f952c18cca378295fc8e3115d46663af9198a57b1b8495dc6e312094ae632292b78b221e7295ac2cd06194ace1d680a319654ac616b8214a55f0bb42078ed6a55b32744ed52ab875a065c24552a983ce0df2953c5bd17854a9645b88cea547063c36552a192fa07e294ec2c125394a7e0d581a3067d4a7615a846ca1f71bb487d529b92fe269294cc56d0b4d362e0b78d8a9b3b26e45178d9ca52f22dc54f52958cb622e446752938b6a196c2e9529191d6334a947c2ed251b169441c5029881640a2945cd9f03f54a26205833f250f0a34236528584f20fd22e6c5cd00254a0e4bb81d4a503276c64e8d6ea4ff0b443cf527d84f21e9293dc2db08bd49e613f83f2a4ef0c441c0843d01220d4a883c1cd220d42262069088997f224c65f846e9b230e0421a8d90a4eb1d7c4595273881e4492938c40f00d219941a089b1135a31f456285d310d635ba6d1c5b300d247cc1a089a91362344c4aa8da2944f01a45138d84a4df22c44568765077d434603490d0a4db07446f84dab818e36ac1aa526b83e213a478b4d3d83a234f2934d1b31199499e1098752a4cb1f1483b85531195498e01e80fea4c30b4413f4dcd882a373292fc893139b37942fa44198832242c4e65127937e449a92ec66d119545f6311917ca4b7126c2905259937e0d5292ac5b524a9495e04885f2a4ab01a48dc5253933a2aaa649c7fd0dbe324a928c2cf0615423621c908ca49f0e7c892524d88e6049c236524b8a12175a924c54d0a9e3782923d24308de04a4922c1251ba9490e097812b1ba949062da8f7ea47f072c86a523d87be09f291dc2e51e6620ca91cc20705f60b7291bc6791bf948d647488d8a46710147ac5231840a11441b9522f83a6102c19f522d84f21e7a380cc9d119631bc50687010ba148ae0bd86b4a45307446e8cdd11121489e0b5816507e1489636d86dd11fd43460e890d10685) (ReplayFast.packedGroup 6 0x33161d38011112e33140634c47874e0044623550985460c2aa83c58109f554161848ec2a9231a44a485503902a0bf44305501876e065c07454ff837206d41284e8f8b663a3a82dd24920b553f61d68cb2939b16cc4e6888ea9f708244438378a9f3196c31f54f78c9219140868531004d53d64dc899f0dc23902a79c46d19a20cfaa78c8810c26181279fc4211e7d53bea778ad5071a2b42a77c3a507262c0a8e4c6d323921b2258fc8bf117a2c7a68dc651098e346ca2649e185da2782655caa10dae32aa809c74b20261d3a8bcc43522f153b613b8036a9d71b7c5dd54e989f61d4aa73c6df297d539610782010edd538e65388daa9c3215c36654df883a106c01354dd97de236aa6dc8d911aa108c65354d98a3224baa6bc8e5266d53562258374a70f0a5c9c3528785264a1aa69c26f07d9534640994cf902a00da631cacd0f3a1e8c16a8813006d2aee3178abb18c553362d98bbaa99716dc2dc8c0ea9930fb41f78273298f043401354c583a630f414b833ea9871f443d054c18c2a1782a5fc31307322eea3d8c6d90f6152f615481e2a9770054126502d876240b2a5cc397230952de02e8340a96b24045f08315205152ce2b285e2a96331045e78db310e20d528bcc38d22f22242a57d2ad272d24fe49f8966a95b1f743cf54ab804e14b43224841907e2102a15c88706f21d3ca15874aa95319dc6fe54a79daa20c2a52c04d01593d1e0b58f4699bf337c89649cb870607c436b81d10e1a29745338c41179e26344d993cb0e720d441aa90a704560cfc1a1857902a20a3c232812b125a272aa51c87910f61d3c6a694a185b2084a2e4c5c90be9527e26b85e2a93b2eb445c8b74a9371e8c3ce82d504f952663ce87a10df6525e169827ca4eb21fc93a52eb877223b49754e6589d23df473285f6a2c321ec0b49160a92b161c257853aa927002c29a827ea92314c4a47c027020e1922a46c87f0ebe1d2aa45c0a906f952260ec8fa8a90f00c401a84fb001202baa20c1612881521636688510d95520e09c8198a90305aca3d547f8eaa1d2aa3ec4c70a1551ee0b18648a8f309cc3cf547785b651d60b58036a8e705aca29441188220bac23654718b421314285546f924224b4188923aa8db065c3685179956e245c5558bcf155a271464e88bb07fe0c646569397080e3f141ea83d30aae048c3d58921253a06a48bc52638c7e18e40a79262a8d7029c00654698f4e165442e54678afe2822a32c5b31d01518e04c800ca8c31afc0ca8f4110c5517e1028d52a8bb185c302545b84221d2aa2cc2a907d9515e490898f04c5515629c8531021a04540138be30019514e3478036a8a3131c687c4e91a1d513e2d98d66a89b19e43574db9870236e2a25c5b328934834465544796460744576544587020e54575544396521eec591544180a6045a28bc38b086a145a727c4c71c9d50fe0e88e1096db1b5c3844b4996922d2c32d8b6c97af16dc0e58bd6a87b10b4322543ba1ce384a510c17f1442360aa1cc20506e94b2e0348397259550de13c8ed2a86b04f4218543387ea06dc10a54318b6613a426385a50b9235da6c5c3110b660224034838517fe26f44aa89e91b152fde5fb8bfea85f1e9c3ce8cbaa85b0b3412a542b82ce309a993c2d9006d47de0558608a3d30cf4993450390de140a8dcc7bb23d13fde45d8ff6a1a30e6c86850c18b6a46e2293c6f90a4d37761888ddc9f1b1d5c8604abd8ee63e323dac7b523ed20861928abc8ea304d4013474d8ea21d3240fc81f006a208290ac39524294e3e45d9232845f0e2411751b9862646e2713c8bb1c4d4d4e3fe938e8a4f149c9a9525586264952939c3a524e548a61ce92289bbb0e146ee4ab1895a2ac29a4c6d9269149c61cb9270a0530e548144fe791763f9a8a7c7e3229d101e45d8406a2c723048b15049917a41227d0c5911f41286e4428a1aa80722eca0153418db24d02999c81926653e9e37b8fa6957b222455e53478df64d1a918c3ab246106b614581aca12b0b4484a53c18b0e4f029b0c71526c148f60de923ca60706cc98151b180a646c2971c05325c538ae3328897155a31bc64e8e2b0ba150a60ef8728a84f222443e542592ae28a2a11cccf1d15508664385d0a83f103c708c3811c2150761fb92fea8370c9c43e541991c62352a0bc7b7125d50561cc840f1d7e35baa09c011074208c2a08ca5707d938762d287fd1c3a3df2a07c8ab01cd50360038076931300444c48e00a277201489d540b91761014934540980d20e141a054078a161a9c6bb5405881e387a5dbc4fb176d500e20288cca8033a6c0268c3aa7ff0a4c147822aa7fb06e410953fb8bda28aa92cd25914e54fe63ab887f116545464ff915126754fde47690149ad31b5c6b44f9f895e3e7a9fac38303a241dc6368e8a9da33b4400953f384f61e7a792cc6f14be3c929f8c20106e94fbe003807a9b9310d46e453ed88de11d415b82f0a7d711bc23a8be1056e268c1784f259e4a17429f4c31106a94f9e1888ac513720d529f2c4c70cca35aa9f1c4111b324b9a9f0c6dd03461c2a9efca8d101d4f766cf81f8a7171b649c553db83a60a3c19f53d98aaa10629ebc1c31ba5331e1aa8cc704593d761888f5ca7ab002403b53d380220e840bf82ed0b4a1acc5288a53130e27fc729823121021c1c6e250018c4240029e8c4c91c99))) (q (q (ReplayFast.packedGroup 6 0x70418784332c6139960448e64ac63582c5d68bab2c5f223c55689c51a062cbab16c5fb09f55896b019624ac572e3c5d08ba7162e0e1c9905627800e589ab14c7ab2805589e2ef95bd2aed5896018800b000e135c01181172aed587e65d961f1719580e37d960eab9b0dbc00596032b9a1bc438f9623006e044c0b5864b1d2614c426a5623864e0b5cb10c2750381587e5cf87a917495876a778890ac37585c5d5561991b60f743265617971e2e845a28ba7162e0e34990561595fe2eb45cc8ba1174e2c5c7c781f114ba31045ef5613ab922eb2b08caff278e2d12b07c2db05a61e7ab06caff17560e7457f8b991756380c58b560b9eee2eb2b04c8f110c5581e6008ab311222eaab01c00b09aa008c2ae8c31986257ee0b581630c9530c60038c30ab7b04d408b436f806656f401a84610646001cafd86f10e3e57f4b0186970b121a3c2c8879d2c0a48241b7811700420a02b02c7652bed580e7b68033006a118437895fd0646001c904887d022e220c444802105020dbab00c76522ca57daaffc08d165957f61919356abf700ccade800b000e135c0118117241157e65b58dc3173157de0468b2eabeb0c4c68153f5880a4fd2af9c2ed0ffa1eac76b4d219a42223aaf8c0eb01da04e403d55ef8dbe1cdaaf6cb79164a2cec8b98adeabaf2d4c2d98b64aba7575c5b555cb9906236aae0cb1d0b662c6a323c00b000e191c08b802309a92dde5bb8b4cab7f236c23b88d4ab7b00d419395bf24120fa4ade86f10e3e1d8c3aa95caab7b5704adf800b096e56f43b384d7004a15742b081e52ba557ae57f8ba1175a2e3c5b58b99162e2ba42748abd03e202241c794b114b9574e32286970eb6164433b93470ece48241ee88db064e00d4ae98877037657ac22588ed1fea2dacaf391ff162d57ae3ad8767006a00cc22f830910c6229c1bc807f2bcd57a65c8870d157a074457b55e7975a2dac5cc84e91f1e4d8c2fb55e59f922242ae0d5bf001657043b084d8ab8b2eac5d68b592b8a2e0aaf1cbab175a2d147e5840f197d570eae18bacabc34dfc5c755df97562bfc5c781d126fd574647b886286df21f40e0836f1115570e5d58aff171e3e5c91455bf864e00d4ae1920907d25764adf86f10e3e1d94ae8887cab7f0c9cae195d924120f7446d84b72b7e162434793472bbb2eb45d38b8317422e647c791d51d6956fe00595bf0c89576e8dc8ba693972e345cb8afd162a0c444e551b995fe2e3c5cc91b9162d576637b8c2aa6a74d4c5b555d797062d645cc8665242557562748b92a6a72e9c5d093531731574e193864d10fa0fa4ae8c8832b9f08640e055cd801613625c8cb91170e1b7c5c255cb838208641b7887cab8f571c5b555c9916e2e82ae1c327006656f4378871f2b82482426983e907ba043443e81c1004e1d14a7295a3055e0c043b755c1ab7a1c7c37883272b821a5c2c495c910fa570c32655c98de20c9c43e864d0e8a0fa40e055c797064b045ac55c58cca3932ae1c88b07d20dbc0e055c18016191429484d4ab7b002cade95bf8a52135aaded20907ba236c25b93472b6f56dc5d655bb8e8a0702adcc8db11aa107c47d55b7ab6e3e3a5bbc66516ed56de6008ab32b6b223c5d555b38db24dfaad8cb11161e2c3475a8b08ab5f199471e55ad8ac21352ad5c8850c1556a6086813d07e5569e34c8036ab4b009c2988fa2ab470b5c22f55a182c2014c05a559f8f521b648e1559d89d216cc2858c5313cd566e0118025085d5666480958eab2f03bc7bd8016ab2b07441ca822ca8db23c4a364c69a79631a4448559386520fd2ac8cb830d1a2daaac7c43f08822f02ac6c3272b17101459755898dd6182c304858d2711561e0ba86b102a60322ac2c1ef2b07202439b512b83d644aa8a5c8f1229556062b086d2a8771b7ca1d557f8f76374aabec2fb2af711442495579898e297c6378dad17af30fc87485d717ae17429fdca2d136e4feaabbd2091d261932abad56d17560e1c41483f712222774ab884d319062d1447d8d9111222ab45558ccf179e0d046dc805b017255ce2ef861f15d155c62f1805b2adf32241a0556d91b223543eb8ca7026e04f4ab5d2090c9a3a4c2f1556990c62174164829b0ec60c22ab3cde10ba216d45ad5565863e2672a94c6eb040654a2ab1c6eb0e921d4c3ac821294eb29d44a655618dd61d64aafc1d9186d55761d182ed23c1556e7298a011062349428545cd82fa05fc2e65559923a004a8f0d1e11b89555e3a9874d0dd61dc27f8c6eb0eb21d2a07bc0f71fe155561d1902eaaa7027402c555181360f1aaa7c14722ad475e72587a923ad55360b2832107ea3d1c14f827eaa970c9401b8211291555262029403139327241ea554780b64802aa0d54107e955160519543875a0dcaaa0c2d106f954fe2028f1eaa7b05fc2078bc927d954ee102837caa73070c6745537840a0dca068c5e301a2176aa9ac6b90bb554ce04f8372aa6313dc006552f881e11baa96c3b1002e039aa95c45508ae00da5d9c6eb176554a63ac874eaa4f13dc3a955258da61a4c2d75523875653eaa90c44b07dd51de2c89476a1bf05e486f551f8152183aa8ec81d103600daa8dc9771249546629c949aaa2f0bb476b551582760662a89c2112a2342c430752998a1e4a64289550f84aa094c151830caa1b009c26985daaa17008c09c85af0d95) (ReplayFast.packedGroup 6 0x581cafd8451050a2cbc01b868f01190a161b7960708a20a14216947309a61c7c32295771d26162c2bf964d0216009c899830508ee0abab17cbab15fe2e645b58ae909d235f462ac01118a951ceafd842d086651cc23080351d2658bc3b096790c9959f6467866516a23c7c5a9567b97422eb45ac8ba717324db45c1567981e2582c5978bad2c9e55261899548acef183c302861b23615796af28baaaceb2ab464e966b965e2eb4b279402ac5f51cc21684332cea1d8c3aa9618ab5f2eb45d08b5917562e9cad78b82ac332cbc58b83192c1951ce2199473110659cc32680f12c162eac4478aad138a2cbcafa8bacaa7f59cc3225473ac0e1144216836f2a7e5864a399604aa7f582ca9f842d2c0e59ac38987632ce61144b0595fb086621f4187864d01e200dc347808d175658bc5965675ac1654fab39c55d09561352b35c42d06de5866389926aaa7f2eb4ada8aad193a2cbc5d0953f174d581eafd842d0e2658cc1bd845d006a3a4cb0c966b11aa236c32681372b7a045c192942710fa58ec35088870d72177cb03566babf6117401a8e9306de0b34169842d0e3e59ac26884d3001a1934085842b2ce30abc013566b86f658ccb358883110e2224b03566bac3219dc216966b0ec21d5c3b2966d2cdf2d645d08ba716d62e6427485b30dbe1ff4733566d8d1a57dab35d5fb08ba0b5c16d80352c6610b4389966b2c061d4cb03566bac320dbcafd845d059a0b6c01a842d0d1a2e4c47b8863175a1a34afd845d006a3a4c16682d705b60decb19871f0e2610ccb35966d01460de418783250c9a003407884a90ea658bc5aa8b9d16fe2e549b68ba2acdb005412695f6acd71a341bd83632cd60ec4afb566b878e18b43ac8cf70c155866afd961908b9593e5d087ab174d39965a88b47160a2d3c56b8e6516a559165998b3b1efa2cfaafdc0331d2657eab12c31307f20f52b03cb59165e2e845a28b6b17322eac18983990dbe5332935c87d0c92191402b964c885b0dbc21694812c8a55dc08a83dd021a0f9c46d964d0c8a49ac226844b216658fca2984b70d4200342c8858d0b061334256802724ce58ec89995dca4d759141b79577022a0f7446d83e70792520425b962524f6568c00684a9095a581c870926aac0f2ebcb035625ac7e220cb12564d89560032b22d4812c8a236cabb88d5026e11dc08b80092c8f3ae426b5645885a5204b23964f2c9a1184b0c96452caa34b2b22d4812c9a118401a86a12c8a34b625b8d2cac9b5204228965728a612dcb2695b72ccf1884b33875f2bb95976b2e800caccf2e0c5748ba715fe57342d28ccb99964202b28c6112ca1597602692b0ac97592c325564f885a5204b2e966708c20b6c166964f2c3159a61c38b16accf10b4b23965d22ca58fab32cb8f175a2dac7cb96639a1e2e62b30c5a9006d5936a40964cacbf0134006565d896e56dcb2dc7672bed59664769006acaf0a643225651911218243028037015213cc0065647ac8e5942b2ac61d2c99594e054800caca3582c25b9148ac8f10b4a40845d05b60b34b0c80352c8e593eb24964daaee592eade85deac931adc35c8862ac8f2e4c350886311ee591674d9631ab7a55dab0cc0351d261912b01c4a909f5577e02980aea87b2e4c43188a511ed48562079214972715842d6442d885a58c4b0c8b9298632e3c5d086d92bbd2e4e6189631085a57ec5c9836f2c7e50f4b0184d9006e12b434785911ad2499e3af887f24cd580eb1f83211106580c21696438c9a590608a800cac7f12dcadb4d4983e22f7a618d631085a57ec1b782db05ae113416684550c9a191408a83dd07ce003446d8c30975f2ebc589838116812ebe1c38bae986312b4a778b93096e30c46a4961b21c258f65d08ba72b9a2dac5cc8a5d18823df26a4c68d25fa35a2618c8632c7623dc34686b90d825684b03837f1a921d745c88bab186203a402d963d16620e34582563d971e2eb45b58f970b662f726a4c37f002e4d646a48c311681581eb0395ccac77226443e5631885a57ecb185639971e2d645d08bad174e2e0c36c93e49d1f13a47475637a60e236a696cbab1a5a3692b1ac137288158ce59788bf174136965c78ba11b4a2e9ab18c42d154f2a9c3265627ac562eaaadec04f2b7958960069603895a21f2af9c053015e56f40774cbb99762332af6cbbd272d35a65c78b59175a2e647cb8d69170557367c78bac954f136426e8009154d53be2b084dc9a0715844314b93895213621b7c36f290200dc5c994ef2c06340aa77c6f10e3e588a681cb9306de520401b957707ba236c19383c908aa113425b8d032bb249aeb098f9d0ece45265d68b8f174e2d147c78bbd17913e764e58e95971e2c5c57f8b99168a3e5c1888383081e3a52681cb932aee0f7446d836f290200dc22a844d175a2eacb098b17168a3e5c1c3840f1eb130c65d694ef2c0e3e3a5c9c36f2b9a520401b82cd05a60b6c66d800b08665894378871f0f3e0704b138e93061e21e419195770c8a30c40788137026619dc46d962d1f4e58c43b087650c42229445586130c3a12545c98b9f172e2da45d28ae71cca2c525c9cf9d1726340c8a4926b164e2bdc59e8eb11fc949ae3fe87ab2a922c649578aeca2933e745818b01161e2bac1ff95f29a072c94af691491a052e4e5c98af916222b8c9358b64ac63336c01b82d30de2)) (q (ReplayFast.packedGroup 6 0x55baba8c21d08c60fdc32286490a6e5c0409b8037085e0ac414f879f0ff62eac4478aad156632747298bad1eee233c5978ba717064cb4946574d8b8e1a94b9e973f09fa58d4445887d2e96192433b8bab07ee18bc4478aad15563274ba687fb0f3e0a7c013811d175a5d3e7bb88cd119e155c89187c3052a4bfc588574d97322dac274900aac6b1a343089634ae2359cc26a8fc30f3a1e8cb868023000e5c440198824ae9704dc73a57498e2621f28bccbad165e2e9c5a29179162d58d632496350c0d5d1e01997012e8b1a64324573b9a5a1c4cb9d9743910e0f3ab9dc42b1a5a1c7c38982212e861dbc1d5959b2e8a42ec43e88892e7614dc3ce8f830c895ceeba0973aae8b00cc0189701104a19243cf8169053e42541b95743885634b438f87130ede566cb9e973f2e8242ecb9d5741875600dc102923105f6026ca5d573fae7a1a44b808648ae7b14dc3478644ae775ce4a76800cae731e7c9939688ae4f21ac1ea9727086a16f4599573787a65cd60a68100a9cf22fca73429190720a44418573387ae0f5415e8264ae63155c88456ef91765bbab97c40f163143fe45d8407119a233c1eb83d30aae110448590feae5b52d45e04f4d826e3d32b95cab3182236cab94c4e91b655c9e1ea83d7087e11041308bc2ae4b2d3c6bb8b46a60304f4980572382160032b90c0691a415c7e5ae8665168d5c76b39971bae1a00dab7dd6fb16095c66690812d1c995c5e01b8fa7001937d614c96de9a5b37d46968768ae2b2354ae588faadf710d45984d2dadf637d469656d7adae1ae446a57138cca2de2b88c11729da1644325570fae1a14c4b75879f04da5b82b86c79d05aa1e8ab85c387073e2b42b84c7a1006a09f2b83c1ff03815c165b48b57195e2b9ab81c1d703815c0601888252dcd5bfe0188824adfb044400656fb9ec21bcc14c96570f3a193440e8165006d5be6102837506fa0ec4aef56f78d1a1812b7ac8f50d9e05640cc56d1adae595aa29c58b1d2550f634894529beb50f46fa96d12d655bce5978bab168a2c5c4478319086a2ab44e283d0a87b50f4b69c29922b550f6a1e96d3044237d4b598023004a1574b2b864d01e23e44029800729a2526c3d0937704b22eac74e888f155a2714b78cb2f175a3ddcb77c40507ad5bb6b2f860aadd71beca76879eadd31bec13887a2a87b5b4c6fa96b3004600942ae84d92cae1934b6f915b1f22001ca6887a104fa177c01a82fd2c9250f2b73c10702224242b72c16102220df40db800caaa30df41ba9551001937d66fa96d2adc709b401b56e1adba009a848d091004d5b7e32296d50c9937d614c876d102237d2848d09100195b76039800cadb723fc7c356d983a22baab6bd5770bbe5b560b295bcada758fc26b96d191b65b3e6af8eb8ad9b1fecb3256cb84220df2b64c8890c1554ee444953aab9b2e3c5d08bad2b9a2ef474256c7886a2ce2b62c68f0b255b0e22a803699f733ec00656c1a16653c2b5fc321110621f2b5ec76109ad5aee3a0887ca4f311541909278ad73221430256b786424d5ab5ac2730f455ace3b184d6ad632e845d38bab1c7a2eb2b57c8852d5b2fac43e56ab8896583658b83112c195aa68d88606ad4f0c9c0f056a5ac1e09ccb51c79f0f4614dc41256a1a68e0032b4fc2d32d3b113c01b569b84f60032b4cc883079d380e1c88e02ad2f238c69f569595fe46d45744a2197062d645a28a2115d15a4e0b588850d2e336c01b82db0ea55a465ae8b6316c24db45b2568f96ae16cc5b4568d919e2eb2b45ccdb0ea558a6660888e9dab2e745d48b7f172a2e8cb148ed51d695a260e0800cad0f593c4655685990e37827b5c271006e1bec7b5568382ce058c006832500b159d602c800cace308243a9565591da44cab25c8e3200d10b647182c686df0c64a6642858b663932110c36f050a0884b2587132c1e10b426894812b7f581c7d0442dab7e088414296730859592e11095bf050a0a6421655bf84420a141b79499a7263e86602800c885b51dc3d083e90c99088614282210e26583c1b7842d02d63e82216c28504421c4cb07947b08593f0eb398fc309a93e867d08036885b191429b8036844310b414294812cae526400480370b220882a4cc36f050a520414c864d022e008c010936529350886110949909ad10b614282db044210b2a4cc02529313f0e012949a885b0b6c7e19498850b0a1421688db07ba55da216c36f085a0a14adf84d12bf75904abb55bf86de10b438f82852c9657ecadf87610eae00dc230868f2cf556fe1b7842d0e3e0a14b2595fb2b7e1184b00964d001a00dc267864d0d1e0fa41ee810d004e0abc18295aeab7f57ecadf845eac9700d416982cd1d264dbc326800d07ba04342679670ab7f1184afd84552b7d581e0069601806e16249b755bf8e264ee425b803728e71a3c5d5888f155a31bcae38bac88c33014b268644850b581cadf96072bf610b41b7947309a20a143ab960108c200d40068e9309fa592cb3a96550d4159d674d88810c260134305564bac9641ce30e9604850b10b4b03836f050a41ccb3a926aac532cac5ce8ba92c522e8a935cbab2cd22242839d5fb24d659e48399680a4d71c4cb3c926b2d032eacb3fcba1174e2e646c98b6aa4d7222493556798eb258665d58b2f175a2bfcb27839d271d0a1621684330ec61d54b0c842d0ec6) (q (ReplayFast.packedGroup 6 0x59fa111c2231a5a1d540cd88d511b61c4c110891111f6572c212855d29361e743d181bd2d75244646d83f711aa23a44888ed5965e2e9c18995752e862c5a488cf612ce64244b8e87a30d22096432580f12de5088e696819b0e2612dc11187632e22134c5d588d511b6320c47d92b909fa58d41fb8647965e2e9c5cc8b6b2e762d14274831311222444ab78ab31556277402d8a011822344c2ef850f0a16187c57480c1017611d44178ed8844723543b788e52bed066e696819b04463b543aa87630c8e4d9cb0c906f97562e845cc8aff162e2dac36f839109d241ba9b3cd2d1daa1d8c9b396732bca57da837d72b11293ffe5978ba117322bfc58b8fad063207c436f8fff1335191e6968ed50eaa1d8c111819b044241bc3239619ac3257da323d66d09aa008cb3988890c8e192ca208e750c1e0df427e8035042941be6968ed50ec64d9cafb84b70eaa1d8c837563190b6124aafec375019e0df2837cb2f17562eb457f840506260e74ab7906f2c5d4e0e0948474a6cf34b476a87550ec6066c919cb2f17562e845d68b9915fe3eb4189839d252e32128cfcb9916b22dac7d685d526ce287a76ac223033634b48cf93832bfa5864afb87591daa582c5978bad2c9e59a49194c5f911e317c8405619ac624802afed3832b5e59ccaf2c68d0c8952de3d58832a7075924b0c519f844634b438982212bca52dc3b78889270602a48cf5383a1764e0aa5bc713044252dc05495fd001952dea5b90b4abcb066c69695e52c931d64b4055e59a5a1c4cba1876eaaaf014c00654cf98a62a62a5bca15110e0844006832506f94cb60468b20a2f3432c59750cf97562e845cc888f0dbe2acc7ffcc112bf13fde5968b210cca2c6a111c19b04453f0e5978bad168a593c9cb4fada19e2d62111c0331d26456a0cdcd2d0e3e1c4c110819b0ec6088c26992b91f863eb4a67879f2dd63ffc3248ff72bed26664cc89309fef23c48bc4fad9f8634b438982232572066c38f8ff71726533c47b8faca2f345e4899829f060a1afc248517984fa5b8417f96490bbd3fde95c94cf1fed3ffeb9196e31f553fde95c96eb0f3e00dc006970f059209b42ef96491f56042c3244fc39a5a088c269819b0ec6092cafb4fadaad21e7a723cbab17322dac44784e91ffd092e34886492dce056442288470d9d088e696819b0e2659cc7e1879d0f46204c8ad94ec833734b438f87131fee391c0cd87591ec252dc269917904464cb443e8fad110a1d0435096eb04961922996c7591ec245e443c90ff0f3e5bac01b82d104965c3caab86492c5a177a87fc81d006d3eb635285c70c5e21f43a0879f04b257945d68bab155a32744e28e9d165e5bc42028e2d02465d3a125d723004e5d4c01b42239a5a1c4c723819b0eb23d84a5b84d32bee171c31786a50d221924b7381110e82003443e95e5175a2eac5568fc9193a333c597973f228238b20cdce471fee34b438f871304421dbcb88821d09a64ae427e917908c65c04ba388f3049605bc7d6887d2ea2192433b86a1265a015401b8d3305620bec0cd848d023a0dfc5d5862f111e088c55687fb193a27143cf8259165e2eb420290fea65b19dc4798463043a0cacb7580370ff60b3c158848d06fe2eac111c891165e2e9c5d68b83155a2acc45d82230b4a3274729932d10715d460998e749f5b222cba886490bfa177c09c80271f5a0c041db848caea356f44b68ee884974b541258490ae8f4ae48bc97012e8e1924346888b10fa5d5c346888b10fa4ae419596eb006e0b3cba98027032a5d44245805b06fe2eac187956f2b1a2eb2ba3c6a50b8e18bcade9201111621f402b8e75065604745d5888f155a3274b9fcbad2b1a5d3ab80d2b900625cfcba39701104a23cc44586490f3e21f40af81bd04fa0c04248575980ea177ababc051006e177c35d9750aeab01d48305179a2f22eaa95cc53725715d4e13696f585ee0abab72d4ed2e71391e7fb8d2d0e3e1c4c11096e50ede5c4472383ab09a65bd447992d5091a0bec18080271e9a061cba0d209006d5bd63b7973d2e7e5d04006832329ca53b40e056e59a5a1c4cba15091910e3d84b398fc32e3a1e8c1918a152dca05a43254e47adea3fdc696871f0e2608843b7971109a6391c2ec975321225d5495bc537256d5d5635080370c2a067cba85091806600c485d815f02d205944128059027e4242ba9c6490c8a14dc9e097012ea618ac1d88037040a0dcc029800d06463ea4b7557539112547c8cfd19f10f9391e2ef805b17562eb4723973b87322d12723c88f155a333c59784051c8d5bd669687132e8623d47fb8d2d0e3e1c4c110876f2e22134cb9e973f0b5e5cec2ec861f2dea1aec01b9751ae1a190c09f802704da0bd415756f591ea192436781332de95cee2ef86d32906036c03880cd06e653940064ff79a5a1c4cb9d8ff70eb257dc7b094b70b8e57945d68bab155a3f2464e8f7707ee233c74e86a50c5e5d3cba6c12d2add52deb39915b2e393fde215973b1a5a1c7c389876f2e22134cba6975117560fdc317888f155a327466789c52ea6177c7fb879f04b20a7c013811d2cd243fe74e956f165e2e9c5d68b172de200f487f4ff79d3a1dcc3178f830b225d1c30a8825264e005415882fb049a0dfcab78b2f174e2eb45c18b1715d23fdc0328c43296e263c88d90feaea73a741fb805b2cd2) (ReplayFast.packedGroup 6 0x884a39d17f0aba190c5c9917f0c862fa41fa947304e605a40068027027a0162a39d17f0c860fd413c9606a2ff19341f187a297270c9cb894ac382d201621b8c21903360884322864929ee14dc139837104e6044c6028c1d05522b0cb9c437197d60fb210cc37103ca57ec0d082191722066c1108b9320ea19348ad917f28e6087446d8d5f1e120fdc1f194d7108a21640ff80370d2e2eac5a2973b298d07fe0ff82dca98f224455b89171556344c5598c11173219dc3508b6b2bf215a476383cd1aee305494e804727b951ce0f282190ed945fe10c963e9f570fdc5d1cb8f17422af45d64b938432595a488cb972bd22e12244c1bb2bf90dc60f28769043307940cd84b70e261c7cafd8007064e21f45d18763002e12246af94d711b60fdc21084231f5637d4903967300f619348ad83e30382244401a8697043218941b483712be258ba488c3272de61a841e0891101de160ea638baa89130794389871f2bf62e8c3b1819b064e21f4110917f20ea19348ad848904de0fb4152841b1726222cb7985830b221a3cae84b93864e579434b8b9311ee5c02244c10d20ea12dc7d580270ac20c9c85996211dfe12245d550b38d2e51ca244c10d002e0c9c21883e30382079c85983f7064e222c48886030d2e5c04244848501da531e58b8b5915d20c44927517f864e19146fa8e932d1200d40f3821921674ee48674ba383361c4cafd832710fa1c7c0f28221174656e446d84211bea1a3c34686912de6222a5d1c713064e21f438f876f174637d483a915b2166588434b9680a16753940ff90b3111537d632286490aba531a5d1c32704de5a241f681e729ca0fdc20d8ba3175e22445d38ab3182245fa5d1cb13173a2e8c6fa8ba8abf757ec0cd4741a0ea590a0f2c19b044207947b092e90e820c9c13d80372ebf044c1fa47418e82066c14c9642ac4f00343a2c32910f91d060f286f3033608843a283271f761d0468355bb8d2200da3a2c1e503364ba47b082210e8a590c2ae86432b7621e41f783f5053e009c09e803702d259d2addcbe91a0d1d167d0819a83cb066c3a296270eba0a6426b957726de00940f2800d064e1bdcbaf88db10fa0f8cadd575f8e8a58fabaec3830022022466356278e8a066c11084b72aee044c08a800d0ee2595cb1395b92b6d591e2c685910ea5589e193868f2c8e091c7ba9626aeb70c9cb23c6f72c42083401b474583361c4c38f96472aee134c08a810d004e476443e8745001a5a2613781c0ac8f066c38987550e3e59cc9b7864d22b619148ec887d0e8a591c46d83e32d11591e8ec96470d1e56bababc3111622392c575575397322bfc5b58b17168a08bc5744c93974e2bfc58b831119255d3e188943aae8f08e416e573f83a22bf2b8fc94b1261312e4788c4a96fb2df45a9571d881e3c7ab89c27b07e95c46aec800c92232444322570f970619945a85709a5d200da55ecabd177a36a2b80c0372c423ea41658862ade700dc1059620adc7044c348864a9c472c345888b1517be388c78f56d7ac262eb45cc8ba715fe2d14a8bcba12c9e1ff4a8b564790fa1d140069621ac4200da839d36f2d413ffe3ce970d104937d645b8f1f158a29b46608bdf172a2ec459d419b83363ffc6fa88d511b6238cb234df59ffe066c8398df510fe1d6c3af829909ae5b3c45584b72c920a640118e7504420ddca20864c9beb37d40cd965b2dad1a7601a869cadaf37d40cd90731ffe0a6426b8023004a5b3c309889f0c8a19348ad8f831f221a8400397091c0d5b3eb6f85deacdb08441ba4df5833641cc30e85df1ffe37d2b24cb8f165e2eb45d38aff27ea2c5a839c4d91fff066c38987610eae1d947ff90732ada236cb1d9419114a0fdc2ef8051001a0c8c7f250739ffe066c38f87131fb659cc01188d51cea58ea7f2cb2f17322e9c57f8b451fca2c5a7ffcfff09a6066c3b287570ec21c4cb36964920e65aec2ef5649ac925a642ef92b909fa5b3c44096f72bed5b3eafb92b900b616bc47786d3032e3a745b58b9915fe2c5c57481f100220e0c0448daaacdb066c3b287570ec259b4b1a56bbadbe55dc74980332b7959b60cd87132d31592630e95f69c375c3495c8e1aac6b2eb48f2cb2f17322e9c57f8b4523ca2c5a7ffc19b0eae1d8438f87131fb65c447ff5619a43a10148da4ffface61c4c0118e752c161d943ab887d1102220c7ff53f58f764fd2abac5b314c542468488b4ea80f5c7c5b44b7d974a19945be5091ae262e5a73ac64d22b639d276acf77119d3ac67bb8d2c9d5b07c47564d2d919e10146b78b18967f2e5c5b48ba51ca22e024b7c4052e5d191e04f80368447233c4658eb10f562ca46568b3e833734b411187592bee34b411187550336235446d88c50e2623a476a87590eaa0fdc25b967309aa150c5d595e50d4a1cb43178b2f174e2d6457f8b4516d63eb41d182ed111e0a14b8c8ab3156e19cc4898917147a2904aaa8a9708ea25ec4b78439086e07f4008818284472eac1118d2d0336235446d86472122134c64188fb0ec657da848c7132ce6135401196cf21214d9e5ac888f1556344c5598a0116d63eb414284e9280d424647d848509120fdc5978b592cfe0c4c927864d2dbe19148ad8ae928825d2c07489118bfa21f2323c2230336235446d83f7096e239447489112dae191474985872c6a191a488d6732bca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eac2c14e9584d61dac43f887d07c25a9c1578e23859e0b2c8704ba3896e23bc7118e950ebe0ee417d8eed17453a5674a8e23095a12dc7d68bad1f1e30045c78ba10db2584cb5f9615133621fc7544f4b9f1241dc57b4e238e3e133ca6f8e23004d3a5647780090c3a13342ef8f4b04d6009a423c2ff09210dc614183712cb60a0c42388a191be2352423c2830ec2211c0cd84ab095a07941b8875b1ad1211e0cd8283095612b40f2875b0ece1d8425b96bf108e188430995ea908f066c255864d021a133425682832d7e07943ad87670ec2002411085df108e3a545d64847804e23b4a6f8305262a22842464371850623ac46a819b05060dc425586910ec22a9c30e96ce86e3066c348868f006e0a0c47584ab0c9a04341b88221095a5c343ad87610d1a1d9c25b88470d7e4da426e802524660f2421883ed06423e72919c8eb05fe48ca9b4c8eb096e133401382f924675b344314f4ba9be4c5442dc87907d9211e255864d021a1d6c34686910d1e00dc47587670ec212b425b884729de1b4c31196bf2bd5211e475875b0ece12b4005861d099a5afc3698027042e216c4238f4a8507066c25582830c89481e18383ab09150a16a7086ca8507066c2558009050a0a0c326915b2c6d454e6898b6b173242ce7d68d769c575b1c5914283896e08840cd8285095612b40f282832b6d30c6443915286d30bfc01b428389a20a0cb3c836892332c5c48c8ae886d359ec3469680850713440058009095619347c88021050604cc8ad9307096e1d543b190b3006e0da491995e5165e2eac5d68b5917062d1457f83ff074638aa1b4c7630eaa0bfc248848b108a0b7410b836906ba5d22142c19b095619340868285240e12b40f28221096e30c446d841f17561dc43b4961b1eea0dfc9b3c891155a440652f8da49863066c255864d021a0a1490384ad03ca12dc880875d1861471e0e88af097db236c2668beca203066c255864d021a0a1490384ad03ca456c24b8221096e2e448e385430ac213343b6936907ee0f8420f9367006e4e043508bab22022224816888f155a31bc5ac912515d144065c88677175e22445568ab514be29545d08b59171e2d145c195e1162e4c743da81cb06222494880956ea7030bf433b88e50d1a218c3fd8b9916d63eb473453678d2e1a3c5d58b9926ce2e0a9b4c8db0509471e0cd84ab0c9a04348e38284a433108446d5207899e471e5f688daa33f103c6fd517f81124fa2681c2cb055d0a160cd84ab095a0794326915b050a340c25b810d2b6e12b438f84d1099e5adc013961317562eb4ad796692c9e1a3c7ac803707ee103c7118b449ccb106c711c26b2de9340e1428769033612ac25681e5050a207c326810d22b6088425b84d1099e1dbc8598027006e0bd42c1826b05ba0f84102974911165794b3d4c8d840a0b72488cde5111d1d062d98d768b0709acba382ae86e30b241b84285833612ac326915b095a0794142819b095612b40f2963e86e309ac16a8d03004d0a160868497001212dc38f84d10eaa1d8c2678017004e42cc143803704d60be415783f707c2106c03d9749050a1a8490388890bfa180c0738582850b19dc3468bab1732433c5d68b6b233e2d6457f81eb050a01ac031921883cb456c95c971a837f0bec0ff419b83ca066c1b881bf0e82191432484611bea307474983e32bb20aa401a96570e261d944884741837e0dc40f2819b044212dc83a936f0c9a456c1f083e30e82235444c88df11c258ecba486d5001a57640dd881f191a1a5c01b82dd05be2e845cc8b83171e2e9c2d287a90ffa4da441c4c8d896e2e845cc8b6b171e2e9c27493808e83066c0f281bf06e241d432683e104420fdc3a095d907c6456c25b8c8d1746584c33b83f70e261c7c3ab87652c765afc43e81c11222220445081e7006a0b2c3508ba7175a5b5ca6f849309a6065c732917f1c463c7c1888ac5135a5a528bfcb0f16c637745704c8d86e207940df83f7096e1d843ad8ba292235afcae741bf86e207940cd822111b606fc2308df5064e534a0dfd0750c9a04348ad84b712221d041938eff07da09bc13a81bf006e16342c8868f21c2577401384d32cf5244683a915b0cee0f2425b87610ece1d6cb5e84d90a86590c19383ed04ea06fc01b96bf10fa15a434b868f1396227c2ef805b22fe2bd45c28911161a07445338311070632328bfcb83174257345d195e716d6599458b866b082a0244404892e86e3066c1b8917f180a191432494f7183a044c1548537001a1becb72517f86e2066c110968922fe108c21095e9004d45fe1b8822103365a24b2182990442066cb4481e50e2645fcb398be90aba190c68394df113e471c8fa43718336088477883711f41318e412875705310dc6110819b1de2531cb2142198f460fac43e41e58432066c11083712d120794b17947283cb08840cd821906e25a24b178219257207946318221033657441b84c638442066c10c83712d12581c63181e50ed95a269a38643172558beb218e7790f6190c73b5607ad6657a62ae96429de30c9c77854c78c862fa41f74ac3a2fe190c5c98be907ea09cc13c8027027a0034561960098c70dc410c819b0442531caf48c630c8657ee5f583ee98c74dbc8ad8c62abd30864a63871325720dc40f2819b044257467ff864307de2e4c43c9626a98f1c4c1b882190336) (ReplayFast.packedGroup 6 0x3408a8c0524c210cc0b5960d08aa5802930caff17422e64ac2800d00722d141fa91ed04b249844998b172c1a07c46d9843d2bde15e42718bc2a4c30fd493095509e3f03643b1819b0e52070c52b8bab256e076c0d888d511b6215c422885907ee108c97f8027162e159c294952b1e3d4ade06c876303361ca40ef82a911b53c7e19383f505ba5782561c32926f503660cd80d91e3e1bb4aef95d1256e2b0cb079474abbf1bb4193934704f63e5429885370f3e076c0138825021a583c5c955d1a3be3e82561d2b71ffe14e42988ac32ba1477e29c84b50f3a163c7ff4f95a68e09ec0e085370f3e0b644124f1f81b2584c5d683c9175615265d08b99174e1ff436f964f1a52327453b8e391e3e5c746e68f950f0e04bc2a48929132e269c8ef8bdf182229b45598a93112220cc1ce82b305dd57163248645021a577aaa1c6490c8a04342968026a8db137c70954598a2a191206cc19b0ec603643768cb1216600dc5cc8bab0226516433b816b0d322e4c5b5888f09d22aac80587fb0f3e09cca1454598dda32c4859932f806e4b560898648a45b295cb1781dea19f16cc71f50b3902a48b2785d60f1e1541be30c946c9fd351640ef4cb18a6e204c3ce4999a29a0fd206cc76315fe2eac5d08b9901b219dcb098cb1133241bc5b590cf09d23b1c0f3888f00fe2aac689900b079a35dc40385bf1fd20514043815115d2578c67dc44b2a8526662e38b990dbe2eb457f8bab0c5e179c34b8699006e0ac44478aad15662aac6088bcf13320c8444493b908aa1bbc378800d022a3bdca454cb197562e6433b888f1556344c65890b316d532c65cc8aff0dbe2d645d5888f15663044ac28ab514aa2ab464e8bad0cee1a3434b8699170600dc33288cf11961ac41fb87b902de4cbc0a3817702ea2d14574844d25aa0eb4b064847889a211a5cac415119d03663b1819b01b22e545d58bad111e2ab46678cfb20de433c0f3832115fe2eac1ce85db0bc618ac02d80e101a20de41b9887708961ca45a281c3196133ee5cc8aff17421b7c5d5888f15663044ac28aab179e2ab42e3862f0bce33ec4cccb171b66139c2718b9915fe2c5c0f88bab0722583418893e9252e0544023899899f74ee437786f119f656be444951f13d9569e49689a105e52e5606c819b0c92176c2f1861f229903665ca846301b2584c3b183c917322d645d08bab17062bfc5d686df111e19941ce8aad15662aac8508c9d18222f3c79b88cf119656141fb82970f6e2f84492892113a2569c190844b07da0964499890520b212e4ae24933838a0c540f58932ab4f2eac57f839d1732583458b8445062207c40a88354a55714cc01b4b9581b220a45d68b5917562e0c5a2888f0cca569a137c4b5001903663b1819b01b22e5462585ab25561924086826f004d4aaea6f9636972b03643b1819b226657949e08b950c1e01fcad74b9590ee222439481c3172a2e6457f8b1715d207c46234b95972a2d5457d8b1315ca0e0c18881f1131144ce30c819705093bb6899802681b31d8c0cd92ab2c7258442198eed01b15846b098bab121e3f2cb088aad15662aac55b8c6f1822344c48b8b5917322e8457f90cf175a2dac7d68b452bc64ec436f8c4f03de2f1c7738d77029224b49c3892081b341bc86781e706ea0df41e380d901a60a12b1cc87710f21ca4324810d0386584c52b8d0307da10cc5d58fcb1122243c5568ab3155631bc4898a011822344c5ac8b9917422bfc5d68b6b1f5a2d14af186df189e3cf48538d77178e13a482d81490f7224baaefc0270a5a0032955c649021a57949e0876303364aac307860500fe1864ad7cbab16b22bfc574806919894aae43b887911121ca452b8d0307da10ccb064d03855210c2137c26f08665aaa137c30511e2537cad7849106424aac0c791ed07da577c137829d1a060df2b1bc87710f2222c394844b282133ee9e08cfaac5f0aa41f8561b806e044c327561597064a345d356079f5a2672af5c8810c1d340e6818214abd3227c44c86ccabcf19fc60a545d91025172af0c113006d577629c800cab9f2bc40f88b04ab5f23c418294df092212340cb83c4ab4f4ca455654e18b525b12a69c6d71a11531e36f8738a8e71d5c26e53818ec213729b4cba718272e6457f8ba1168a2c5c5978d4918263ab298ad4df07e1476e24888a70915452616a82d125f9340e1688d029ddb0c848374e95977a1ec2141d1db15890886b95888e8337066c00484ab095a0a0c1b882210c892a9e30e828486e3236c46a864d22b658ec1f093068447582cb3e8b7b2c16088c78f8b7c844308841b8819b095612b40f282831dda4c54776914909563a540188aa69d2b3bb434686771d293bb62688eed09a21874b685149a87a452498ad6052c1658e2919c6972b4d4526a1e84d11dd93e762c888229ddb12dcb3396d097472d5c57e8b8d170243445734583ac8a2cf2110cba3033612ac326810d06e212b40f2828304423bb42c18fab0eae59ea776c4ab22b600dc2c88f9d095a12a400584b709a25afc7764fabac2658e27ced6131f3a0c8444197492c713e7625684a90016499cb3d4eeda4ce5772754c19715d12e8e0cd84ab22b61a3c01b84ad03ca0884141868d0c9a04341b88ba30b061a3433b84b71d2a584c8a44e958eae59ba2c1c4ad095212dc26884cd004e3a543af82f5103e)) (q (ReplayFast.packedGroup 6 0x2aac6379738af230364bc68ac5175a2d14bc795c91f2e2f1a6bfcbad1f2e2e3c6bf8baa8a43098c3c3878d100e1482bc7cc052726003413d83271de20fcc0b1810d1e825bcabc6d62917555e2eb798037001a09e456156bd864e0fcaae6c4c72b99213642696bd19915e263868c6d1c215e1e8348a6aaf0b0b4c1f74f438626267241ecf4329bd164e2948567107a164abc1c26b07d95e0646c956ba77e23546648e91026e55aabbfc5952b395df6a6f844d092141a652f8ccf20d228326f7d3371096066c46d85db0bc6108c2fe861500ee36c66f7874497af0c4c0e58bd71b622832bbdc59f2ef32474b68576997fa360461f86672ed15dde21082732d6a21ec1f95775866e348291fca5f141a48fc386577391120eacbb8d3f110420032bb7c3f9073211b2bb6c8e5277d5dae3678159006d5da614a904ea7e30c8c9f856f18a72480cb78576789d21442bb2c32108965d8ea6f94c8aec3081401b57498af215c4a3e57479b7e21bc7735739a486072c4909059133a5cae19b85d4accf16acb334bbd8f6a2ef48df555380e2554a5ebc4c714be31bc5eb571b8bae17440358daeae27232ca018ff6ae03546432486450a62009c083810b2de60032b7ad1bf12415bce37d8cb12de600daa8cc00b0df25462b79c8152dd55bc637c8539096a377c7d141178c924e4c1818021004a066c08b800d2dce058c0ac8271108a10ac24983b72dcb4c6c2f1424b804a19249c9824b2b7a527a138c1d704e20abab68c0130a255b361db819709295b1e37c853914f95b165928cad16755af609d86cead6714c49a356ab821a193a9dec5ab27795a8e08a8329180a32a41fa96898d3209e401b4fbb8df60c9c7dd567fa68e3bc429894dea5672224959567d80e20032b3cc81505fe1134a308490a79b2ad452a8aad14be05fc9e686b50a9a2db2b33c7d303364ef2544c6f9151151662ab8708a77b1f4c9d453af956e245c5568c9d08264ef446753a98a62159a921c417275d42b625b8e050335391e3379243119d34fe26487c50e1130a60ac813303310f3e0e887b081e729dca2c8c2881b30f3c9138e471a7e23a407986ed0fae036439495f703ba0764a4d85312b95100e4189629152503ce1e78e471abe2e9c5cc8ba10ffa34fc4748b8308c62eac8568b2f2c6657dc189821d0b4a223c5568ab3156a27147298c1114aa45acb0a82911c262f7c27382b505de26844d1892d17c2100c079817107aa055435950ad97560f3c7238d5f174e2e645d087fd1a7e23a45c180d90f4e329c0868a132cd216948f14e4797560f3c9138b451c8e1bb43eb80d90e522cbc0e18d2f182e363a723d3a9043a2e645d086df215a2e9c3fe8b4517565cec697967f155a2acc5558ab7199e27146088bcf122e384c5ef84e309ce599c59796331b1e52fc18983f9034655bc94e8041120225f45e081f90882391ab33cbab079e03643d38ca723c604342d286490d1a2e0a9d4c76f215b0f3c3b187e10a920364afb4e47863258946dc814b0086303a388c6910c9115263f09304879f59e45d68549165e22ec3888ba717562e64913966706261bb41e7888f155a2acc5558c9d138a304420394031c5a1e9c3e093a91c8e1fec40288030f3e0964b789611029a048c4974e479a262e645b584e91c8e402c9da81e70cee01fc45d8373086642b4afa43cf8a921c445d596672cf22eb448788890dda2cbc91394030f4e477c1e756798e222eb42a48b2f1756489cb3386ed175659a49358c0b1559599e487966aaccb19bc3368920acb71bbc3789652ac8b026c006562f8dc21cd293fd27f2c5e082cb514c0b999e3274a018c430f4e302a822c91f20890d3e274834f276958fe9e08644ac6f025c32447118a9258dc388563980222ba2b1bcbad165e1d8c3e786ed244e0c4c202872917562bfc1ce81c3191d58064868a192c0158360a9960cac5f06dc93f5611880a0c4c1e94cff8dc633fa89cc1ef22710e9e1d38011010e22545558ab51a2625542fb960d82920322b00c50f0a2215342d352278e36066a388c5490ec618bc5cc8bab165e57dc5d68ba115fe0c4c20286a5073a55bc4488aad193a333c94b8e2d280641ac2e591410aae448a2a4c0d90e2215243ec91eb0fb6489c086959127722eac3d38b99175a2d14b9d8b6b081e22447ac8aab10d6344ca7b86771aed5646a6f9520a44f03642a491eb0fb61f6438d9226a3b32b0c8ec522797560434ac894df29ee19343cb8537262a489caf1c44d006d56463d38baf11222ab45558c9d1a262e645d68b45162e103c5e98bc7062221aca7b86772ae22d643328d772b2157866bb8b6aabbf106c15083ec8a932eac5d696132bbe0f242a455df81b21f3c3b187e30fe2212c427810d2bbe537ca3a95e12a430c84a9055e1a9be0434af0816b089a5d02af0c48d092206441e255df8f4e584c5d58fcb11222ab45d68b45193a2f1aae8cb592aa319945c15475821a192295bc53d26dd41ce78a8d6e9e3f580460240d98336036478f86ed0e52235495b91df26f6450c21180270a6241ca9bdc2a922854ade3768763108a498652b879e9e3f03640cd8f1f24c21bbc378800d11aa56e460286770d1a54d4b37526197563c7c06c819b0e52070cb4093b911b6507458b4f1f81b21d8c6af8f1f0daa21dc43d86ef0de22bfc5d58b450746225c5598c111556) (ReplayFast.packedGroup 6 0x1922adec1592b7955ae59d8b25161a0ffcab5561191765842b80c6492b7a178ab7cc5bf0d02303ab79cf4119613d0e45f8f42ade30c6450656db873a2a8aae1c0090a790d3639c834d133956deb878b9eaaf32e145a6874116bd55ae18c83d4aacb065436741e58df214e40f24e7b822a39ec56155538f3e21ec1fa553d813a0032a80c3f7083e0d04a55c313165d515e6088e53100a4f2c15a8832a7531ef449092f30686416438385d49aff09cc6bf8bdb00194ca603184c0a5931ef4b8d523f828a060a899d6df0bc541e643990889d531b5c7544f8797e22362762c5312dbd3aa661e84c10e1137be2ef85db1bcb4534abb4d7f84e62b0a625c2d1036e086a06cc1690d41013e06c804f0ed12f5e22795e29483303c1aa4857822a0ca4aa9484b91125dc2290c4512df1092e00f8a410ce507fe1c3878e81e71bec0e0404f81e6357c079804f0cee03645d58b9903fe5bcc1fb956b1096215c0cd888f1556344cb9d957110e60c4c6bb8b2f16d62fbc9d48dee83ff2d14125821d009e19dc06c8b8f17321b5c5d58b59098e07fc5c18dd9111e2ab45598ab514be280452a8d81263a415c14a8921124a247c0e590591a42018c03492c883ff2d6433b868d2e762dac44a8de50e81045e74888d481e7013c33b80d9171e2e6436b8bab0c5e2eb412580f31706223c5568ab31556330452f8c6f193a333c4e28c111a2642b408b81ff16b214847bb8b2f1d8a101418991bf1b5228347c38959131e2f5c5b595f91d8e0f342df913f11fe06a4b774bd78c5e1a5c34c803705622f5c1bf9669073e11448878ae897af0c4c2028c430682072c88d80412e665cd4b08452197562e3c5cc86d7175a2e0c4478aad193a2aac6898ab31822330433b852116d657e46bb8ec7079a16fc0f3886b00fe46fc7c388ff03ea2c5c42cc3ab08960dca290c3c9171e2eb436b8bab1706223c5568a5f1b7e2acc6088a77193a330433b862f0d2e1a6401b82b1089a2164ae48f97174256dc8df8dd309763e1c0e5898f09b6148242cd6f1102a5a8c7dd800c83ff19942638dd917fa233c19e85d6822f092c06c8b8f175a2e6436b8bab01e62e0c4478aad14be36fc55b8917193a330410e804f0cee20a45a281170b8e07fc7bb8b2f1d8a0ffc9cb87c7124a2f844a089a32e760c4ca9e8a0d2ade1776020806c83ff20a406c8b8f009e19dc12580f317562e0c4478aad175a2e6436b8a5f168a045c47b90ad1556344c5598c11199e3274660973b081e4b940ff8b6b2bf235dc1e6929f10d616fcb6d41ff881e36a45d086970d3200dc17e881504f207fc3d38bc710da55c20ffc86314121e8208bcbab17062eb45ac8665265103ce1258bad009e19dc06c8b8f17562e64346868f0d222dac01b811716b207fc7bb8b2f01e623c442c889506fe59a42ee8ea92af921663478691006e2e643468b6b09d219dc5568aab199e344c6bb85f710e601fc9189669080a17741a08ae900b6187ca8041ff8496013c3478691006e0bf45d5868d0cee03645c78b990dae03cc478844d03fe22541bf9079092507fe2268b9916d613a45598aab1822344c80595f9079a17dc3fd81e700fe0b749788279162e2e844038c14822f24443a040f3809e2e643468b6b17562eb433b80d9171e1b5c5a2888f155a2aac52f8d13215a35dc4398fad2e76103cab8404f83fe357c06c8b8f17321b5c5d58bad01e62cbc42c824b111e2ab452f8c9d215a500c3d38f972e02045c324804f0bc51776189840517321b5c1cf8895155a297c6678a0d215a36fca6291851b2a310c1a089210396016c47f85dd0b7a18445b5485981e62cbc5d68bab16b221645c18665111e44bc556485996b203cc5978bad1eee07fc06c8b8f17321b5c5d584c7062621648998b6b2efe312a42ccb2f062610145ac924f15d120f682c956511fd03ce5d681ff01b22e3c5cc86d717562164ae48f971742570c6bf86450a2a03cc4788bd707ee20f47ac9079832e2ef61cf8ae881e72e3c5d68ba12b922ef47cb83c90dae2eac5c195b7098a223c6e98aad0396327453b80f31e6e1e34404945697af0c1c5c78bbd17321b5c5d5862f0d4a23c4b668ae91afa0e7c5568f5914be327420b8dbf22463a1242ccc052f1e4e4ca6f800d0fa65aca125c0d90ed907fe06c8b8f17321b5c125973903fe2cbc1fb8bab2e760c4c448956f155a016c52f8ccf215a53142f18b2f168a5cec4488aad199e363c6378a5f118a20a45ac88590ee65db45c190790cc65da45eb4859965e0c4cb198ba1141a172cabc41ff84965ce42118421295630140068bef01b21924322845b07c60f74089876d0a52211442c81ff006d41e65c18b59111e2acc5008aad199e31bc5978b452e760fe418990e91542363c8459079249e13040e5923f2ef65c6ab9cc24b2de7236442588daa2270c5c482424b81b22e3cbc68ac50496444c21556e9add20032889cbad07ee36a45d09113055a53da889cbad07ee36a45d09393180a003496a96f2a0f35cec4488aad18de2ff2125d78d158a27744e38bad168a03645c78bab2f223ddc59783ff272e36a43d38f970f8a1f1cb9c85c70c9203c41258b831fce24844928be1131e25044d1973b20f20c4cab7953d22265cca125c24b2e015ce606c8b8f175a2d14bc68ac5165e4e5c3e387c51eee2e6436b8bab16b2131c6ec888f155a))) (q (q (ReplayFast.packedGroup 6 0x31345cc551f85ee23b444088ae989b313444194f5175a3a747bb8b59171e3eb48414c4d85ee3132a7acbad0cca2d62a2bcbad168a50ee574831324e14e1667392c4a62f49c457452a787362ba293fcb59243b2d148bc90dd15d1420e36b84c7210537ee2028dfaa3bf02347eacfd5164521360468b1a85ef013c17b884d1c9222942ef86490bb604d40cd87dd2d752b6658e8b4716ba2ccc86e8ad89d0f13a42d28e86a17322c40728626909b013c17b884d2172238446c88d5194e434609b8648a173013cb02884c95f302a49584a8fa0162a3c41c484d809e0bdc57c88e111b2235442682ad1a3a3ae421487f3026e04ec32586cf0a6e16ba68ec8d91906307c3224af995f2013cb1f8d1c9b872bfc8688ae89a3b2be417b804f1b861d9c5cc834b974e2e3c8ef834a95f3013c17b8b7d009e220c17b8af91a3933665ac8b4517062ba426385a500d205fc66c4d1d971e013c6e183b321722e6402788830dae2cbc5b58fad16b22e0c18984e9098e1694727959d0b9227ecb19807f18824e4cafc90bb1a39477e36b88e31fba58ccbd88b2f16d63eb41898520a36b023459250b9809e370c3b38ba6a10743bc2e84fd58dae023458d8aed288e2c8456984c721a221cc5314dc385ee013c3b588df2bee44a442688d49a1b2bfc7d6921086971b5c5b58fad16b22d145c18b1722f2131c27485a51c9e17244fe89fb140a297c62089170e1257e439a834b27092df6470845a96cb1ea45a9cb5926d62e0a57cd7a3114a116a17bc2f717312b8e031921e954f0e0c1cd8ad0947328e498f42f7954e013cbd3804f2c0a0bda553c04f05ee489c55397af2c092a9e5d6804f05ee1d9455395f715c62be45a9963495f33a745978b5915f22daa5a9c8ef0c4643b2571caa7009e0bdc3b295f7244e2b8c3b295f716b22e9c5b594ab165e16cc3b28017080a2be4b6b8aff168a188c1da86ed09d20e541768c0b13b628b423a8d0d0be92b8e027876511de573c57183af11063ddc9138b5916d616cca558af915da2b4c2748069243a0e6c8da943b06860fdc59381c316fa420c8f58195091e1254228830a95f31014b4a8aff243a2ba2571cb2916ca2d4c57c961915c52df6376872923be49fc52b87a30f3e14dc41284511faa42e41ba4521a1ce342217bc04f05ee56f429045eb8bd653d25b4c7bb0dae087445d9403158a2b1c5308a6d28ae32e418981cb133e16f42df890112fa07e46e14521975a14845538b2f05ee013c5b48b8f1d3a3ddc36b8ba70f762dac5c18b17280613a45628a2f14da267c68495f90b7a16fc4018c15181e1a042fb4521971e013c17b8b69154e1dac1d98b2f1eee1b5c290840511f23fe45d387bb28062dac5c18b4515d22b145648acb06263b7c0bf8397230226b44cf8a55122e15ac84681cb29724a9a5b4d7af2da65c02290c8830c925c048ad8453020e04440b0829906ee176c452931685ef0bdc5be804f154e14845c8961f2c7a185c84b8bad165e500c5628a61171e57b438484c716a514862908b6896fb2a9c5b485212cf50bde553804f2c7e0bdc5d68e9d1eee529c5be97b8a94f3ddc5c786d70f762d647d68b89898e470a5becb6516a62e2436b84c72bae56740cb8595243514869c9804f154e42ec59f82f70a425ee45d64521910623bca5386492e7a16bcb8780310a412cfe44193930c8a21f49e086fb2a3e003217bc2f7167e2df47bb8b772f772d645c186d727c958f6b1e8b8eaf732cbcbdbd7ad171d5bfe01996feaf6b4f04af542f785ee2cfe5c68b3f16ad0bde7bb8ba716b22e3ca328b6a85bb0bdc16e57b396b22dac5138ae8af631ff45d057af8c3a176a234c4690e695bc6364857f8afe156c2d7563d96b2131cb1e55d796522d94aeb95d515c62c4445d8d9b2de228b2bd6cba72bdb1eec5ac95ed1689529e2988644a277529c4654b69954e1daa59fcb8116d216cc36b8ba5098e13a42d29431167e3a1c33f868113fa27ec52f8c41187e1c24a698295227557b6af68e70954f2a9c5cc56c59bc2339cb624aa7809e1d9cbd68aa72bed5eb60278761171e1b5c5d68f77165e1d9c57f8b592f5e5e9c7d697acaf5f013c3b08b8f16b2131c36b8bad165e1d9c57f8b830cca0c4c20281d121a237ecaba8ae907062dac6b18b16aebb38345355619862658628dad21d2369573e3118ffca42f0c6490b51c793d2279a578caf1160a573c8e3975d15ad58c64758767002e0eec0cb862301da1b449ac81672c615eb618981d1133a297461f57ab832e188c076935902ce123abd4c1b1001958feb1f88812cee1922aded63f29e12a9e324861d154e56f42ef57a791025e9630b97a3ac7e1812bd0c5870c895e7e15182a90921321e6438dd4af3b439c6d9579b81120e3c1aa579998822762994c06b265147e6047806323f15e5e4c7911aa8971994a2549c9863222ec1ff9397086a272276fc2e5100a3b7abcac58b0a795e4e65388db0e522d8e1548428932b2d8c5ff8ae085673b2446d414388da11bc159814313295e46298879ca8b3154ca2c578f8b1e162c137577f92ce060abbdc6df1e8556de0298648a80f0a745ed509196fa501c8488f7d2b6d3e4e36f8f92aee314dc53e576b8a6e2a920aec15d02ce03b2b78d5d72de22c42bb4c30109155c06b2b9700aa9322ecaa457398bb6178c03a862a99631bb4658570faed6) (ReplayFast.packedGroup 6 0x17e0a1888105ee22bc6fd88ed2cf6050c440805f05ee1bb49c9887d186e06d4006805700aa32a427e95ea9bf7050c17b8eef0c3636f65ac8b45175a2cbca1d8b8295e716fc6de4143975a2dac597814305ee017c5798c5b1eee23bc88a83131b75339e7168ce71b0936ee6dd8b9895e7050c5798bad16d62cbc17b8b591d3a10145c28b17233e2ba25fbc069070a2fda579cbad165e2dac5cc8af31eee3a746ddc08d043a2e0c7d68b59174e19947168ac5144627fc4cf8d8521d21b8437188ff1236004c2d2976695e7017c17b8a37165e0bdc02f814311da2bcc1dd88af10ee34d4183808c9a6b191432496731a6a1c8c81887f110ca3d3416d882695e702344768ca3060e0ee443b86450c9234d47748e93092a1c8c09b87f08287050c5d64a37a03a4d2a208c6231bf5050e0a18b2e844701a451189ad195e10441a34143968a101417b805f0446050c5b58af31b761bb44e4831316b228dc57449c99106188c9d6414395e6017ca2b8b2f168a2e645b582f71d3a18bc5ac85b30dda10143b98f77174e479458b9179070247e40a187a71a49050e1c084052806502c4e48ac5157e2b2c035899f1386245c371814307a5515e5978af31b772dac5cc8b590b663f0c5d0977b157d2bce111805f05ee23ac5798fe1269a4d2c5b58b99168a2cbc6dd8b58a6971bb43e791878e461c94848d673230d36ee2d984051eee2ba41898d6d135236ec4ce4af385ee2bcc5b54dfb877a22d2579ce9d15e621dc3248f052b4242446fd8b1916622b545818405233f02241c28da2a12323ac31188b5077a005c07381931f731fc4a9f87229d7b295c5ed4af39d3a23ac45788ad06fe188c6fd8b1916622b545798b029bf73a74597840516b22c5c5748adf136e333c6b6422384462eb22f5c3f9062616cc0bf8069072e43746b690c9087210dc4d489b1199e344c52a89db1d7a11d45e082eb20d9088e5cc82f7165e023484888f91f724244597805f05ee2d641118dfb0dda02dc9c98c3703862e0c2028665168a3ac45628ac71592288c4d689ff145e29545b586ed1c2217aa848cb2f00be0bdc5ac8b830cca3ac455f90910daa1bb45d08fad1e8542465b586651d622afc5628a230b664b0425b87230f9e5dec5d0501d8dda1f3c692c7230e4a59cc0ee81d9293528de034839723e63494a0545eb9ca619942d992c1096e1c8c3d391eb023a28dc27487411dce16946e2955b0cfe1a0435a85110b063a0c2f54a378b664b0433288bb2baa0c4c8748741097217d4a25868101261b8c80e45eb85d617322c1c80522b1088e20288bb1d3a5a4411185b3158a2b1c536899f1ca6160c84886df2b622dec51b84350bd5439eb398e79ae1a4c0c3d145eb87020c4c45d8d2d235a39e4562867f0bd540561de88ae9f73220c9a54dfba8ae2e0a6ddc6df17412bd67dc86b48823070c86341438822050a426ccc315bd017e5d6884d05ee017c64d8af480bf2e3c597805f17312e16477862320292c9618c8405070a47ca02fc84d15ea23bc17b8c5b0dae213457a88ef00be0bdc87388b507763a74a5395d695eb2e3c5978b9900be5eb256fc319071636ea22cc7bb174d017e42682f711d6017c1bf8b5908b20ebc1dc83bb19363a7456f8b2316162d7c56e8af3811210146d14adf9d3a2b7c57a86d7164a37ec5794b2591764bb222cc84d11d60bdc22c8881161b185c456445980be2d6458683b3076a11645918af5ab822bb48868ad288b3017c58683b507662d6422c8b8515bf2d8457a8adf0b66443222ccb8f00be2c341da8b5906fe1162586c05f16b20dfc5868b251646570458c8b010dae51a41de8e9d233e2bb2a34cb1d164a2b4c26384e91b3628b46378cae961b2e645c7884d16d61b5c45d8b5911d60bdc2d98e9d1619439e45d862321cd4bb62d986d71619017e02f8b2ea59f079c52f95ed04a544361cd92ec80bf213417b88eb00be22ec62d910ca42f0c1c12a8257036252f40f1849505563c72886cb99171e0bdc42688eb116a188c30b90e78dae439a6a3c30704aa095c0d8821b05b20b5c43286c50925017e4268d4700bd439e7d68b6b15d22c5c27492169a8f0bdc4758883115d2c36873946888b3101436b83132c0d0ffe536918119c6070c967405f909a0bdc47588b50c46185c352862f221a017c5c28b391a8e2c2c56e8435071616cc044831909d2116202fc62f109a1a9417b88eb116a185c311910d1176586459d8adf161a2d841ff843507160c642d98bff098e26dc4dc96c518de32744e28a0d13ba19bc2ea8da92ad6389c1e986dd00be050ab0cc8eb116a188c30b8e9d2c325b5e58b96d387020e1456a5619880a1b5cb03c8bb15d201a41a096071351443645d8b4f169a2cc456b96fb160a2d1c36b83ff06320e2c5ff89b714be32744e28dbf195a389c88683d4abdb070c61f55bda4e22b4aa8fc68117814f961dc95f6909b21345cc5317a7ca21bc740484d975a21347bb8ba72f762e3a8efc61b116531361de8ae8909b21345c14ba3a62e2d12426cbad174622044268f77165e2d645a283130cca49c45748d630c362c5c8bc860900fe39e25d1cb99175a21347bb8b2f16b22d145c78fad062619946b786d72419213662683b9075e0eec8da8b831d3a21345d1866523bd31366268b82a8d316cc36b899b1802131ca69959d0e121feca344c4daa3e)) (q (ReplayFast.packedGroup 6 0x1b5c477887116d62eb401b8b8f1742101451b8741145a333c7fe87d923d616bc0ca86d30c462ba4b4a8ddd294e2c5a7fec8ef10e21b54b8681e50a6259cc7ed872303861d948e680172d2a0dfc0cb86231ffa4d620a7c14f11c223545cc86d70dbe3a3e5c787d71741053e5cc862f0cee1a9436b86df146e2d644348b6b174e2d145d68741029e28b464e93b0946f2e3c5d08761146d1cbe5cc8b2f2c4217ac347867706261cbc89f930f1d1d44fe47088d511b20ab41fb83131d7210a409d92ed16b216bc369862316d644fc6964dbb9b7622b29d5c8ad116a220c1df52ed91c2235418987d11d1f58cc7478b588e5f588433b872e88b31164a014e8f9d1e2daa90bc8ef170a065c1dd86230ece005c9ac80ef01da026c01b807b05fe11449804f158772485c975472f96b21cbc5b54dbb835e22d2696cb451ada2ba25bbcb391ada2b722b7c2fd0add17aeb1085eb173234b49068b2f16d621a469686d716ee21c46dd8bac96ef357c33b8b770ec23c640464b77971a2ddcabc84051e2a3b5278cc8ed07720c1c7b286a102d63c62696cb2f16d6023436f86d71a5a2e3c3b28d1f174134b65ac8677170634b45d6520dad2e4c3c5c84d2d90de21a43328d2d235a2b145118a2f0a0617c2757c8651d5e217a2f5cb992c4217ac5b58b2f16b216cc33b8313241a4c3cb198a0d145a1d02906c6770e5d47f63268e07260d1cbe3978bac960f3614574495b95d228ac58b45eb965e58845838b5912b619dc5d68b6b0bd602dc5c18ba71da250c45c796051a3d454e3fe919e95a30e5c5684b3b877a3b8a583cb2f2c422d64189895b0cee1a74046876723fa2eb446f901f1fc2432c8219153167658cc4ec88d511b20fe466481370c9a16244138eaf10ca0b7c2368381160e4bb458551fd975a023446f934d208647f289fc9a91a261d0280ac8df0ece4052882c00900160caa4adcb2f16b22dac2d9920d17051cbe45d83131d1d15be3b3885e829f1b8c37086df0dae22ec2d9814f0f860bac2038ac5158e2afc5178e5313861cbc2fa85f112b615ec2b7883692b7054c3438a451496256c486913f086e5892397c72f2755053e0a7866d2209053e45d83f9062616cc6b78ac5157e288c51789c321d224144ae89932e6644fc080814f0be5441645d83f9062616ccb49890b124226a44d6895f131e23fc4e18d13158a5ccc89f910525f259dab49c921124a23fc4bb806306820d141ca81d4acef0fe445d88cd195a155c1899677029e5a4621c9624acef1a1c5228a4b17c2243421b8e26acdb01ac33385d2ac633f4461e8be120da58b603585d2987b1efc0e98c3cac43017c5d54409880e10228e5c8e123952fde1888bf695f3001c57c554d82d655325f1c32717c558663ef9776abaf13dcaeb54f98b6a53e26e7c8871b9d522e192948a943b23a450e53a98f7e4ea2b03c8732e4d4f8e3e393e2881322ec204521791e2485a68dc5b31a3528e61c08a3893130e6c4c451cb8c3a472a57cc32515f157d6b188b84abe722dcb8e4c638b16318aaf6c1612be5544e4449512aa9b00c4aa654558f2e5152a30c6c128c152c60f894b097c709ec5f141f38dc607caaebc6f52d2557564409676ab830c9cb10554b910e552aab0c00b2ac1561636f9584aa5b54b407454f9917253e2a51c00b29455136328944ca8170c4ca054db9862236e285ac211216956c6443966c92671b8c499558986265bbaabec6112ded55ae45d95f4aa7f21dcac44dcf8dee373aa53c3ab2af952263789488a05b2224816548b9112522a88ec39d2239524e10890b09f4b1bec7d2546988c65b4aa2bc58d2c592ece4438bb2a88300d4a49525b8a8e496a8a7c6eb229d50ee1f0974a82b30564ba8530d89564c329d6cbe112422f040f988fea41b0c4c33288bb241a38b28f2c5b31b061abc35a86810301477e21c8177197d439e03586671ba943763eb90c29e9b01ac33390c89bf71a04692c1770d6107ce40281f30e6d32c6402929d0e6d2df64018bc0967f20240fb95ee94eb1f3c65842f7807a5cca02fc05f14ea2df417b930f11025e8c30d8b59165e2e0c86e9179272642ec59f4d1f8dda1f5c39185c9a1ce1c921a5c3f91c210bde02f8a7505ee57dc1a586ed0fae34921a5cb831e9a2e9c02f8a75261e57dc8ef85a516d62e6427483bd1f5a2d645c7834b0dae131c72788830b9227ec9c9807f188242ec68f4a7580be0bdc8f288e114ea4eb46fd90d0a75b29d405b805f23ca23844718f4d1da32dac5cc8ba1168a2e0c5d387fd0dbe13a47be85a52cde11a4536867f0d022a4cb0a82ed05ca3b4253ac05f23ca23844718f4d2c664eb432486450a2a5ed403f9441026e236c3d38b5917322ba45d08b4517062e9c7c98a7525954f967ae8b0ea3fb58cc5b58b2f15d22d147d68b17063247f456f53ad80be479447088e31e9a477a8fcc55f0fe52d965c88b8f17322e845d397b116c9477e5978b590bd72dac5748b45170617ac5d350d19102477a66ccb8f19b22e9a68ec8d911aa0ab468e90d10851479622d805ea1bb2ba486e8b449d0f2e9c5ac8b8f16d62e645c18fad1d0d370e6e18b8ea33f1ea49b5504391be4efa80fc8df20853d367a6805ea03b219c7b185ac9e9b237c22d4b3b96762ce45998b3d117e4bb20a1cb051612407c568405f82865e9c02f93e500be36f46fdc3bd2bed) (ReplayFast.packedGroup 6 0xed486686972a552b36440944b10f62b3408a971d19520fccb448e7aaeef370c5c14f879f0e2352b8ed71d17dd512ea25887cae53220419093b907663bf437d800d10420454054845719525a1e66d8378a8970c9c194800d0a72079490187dca6db28dc44091b39a0e0ca419390ef801a14e478cc6ed1c3644fc3264e878fae53726eac4cf0e4528de51b8b6a9a6b46cc4674c75a1de360a51bcb99146e31d46ea8d5f1a6a2d645c185b3175a19945c78f971acd28de5cc8b591706375469a8c751abe223451b8bad0cca3a1c5c78d0d8dae3432753cd371d4d3a1e476876707723c64457939310ee5884a7b86490faa106c089978a9bab34d47438b9126da587c5c18b59175a584ca258dd50cca232c5628a61171e0cdc385536d98ea223451b920d91c63da2743cd3518ea4c3c5c18b591d0e2eb26eac6651baa288c56296869c6b14dc3264d3598ea38d4b4b920d1a6a2d645c18b99175a584c9b688ed0ec25ca443b88af115a5d461dd8626ae534e745358ba115fe1b7cb944d3598ea23b43b083070772328c78c88771a694db688a8b16a41b1d843768a750f9e4d2c4768761060e40c44334e3597322d6463a96971c6a2e0c5d38ba126da2eb289fc10d23d538d6ba8888d146e1bb489f83270652003429c8e3523d60434906864ea27f223451b8c752582537ca64844f089a00dc29b913f2ecf19dc322575198ea5a5c5d64e358a7238d47c1879cae5b3e5c5d650c996b243245c1571d8a624dba743c6651d0d308e61187f8ae1f14e470d55e7804600843fa54b597322d145d68ba717422c5c57f964f2f624ede6a48a691bc54b0637687d90a62386a864c6651759301e603845ea08b1ca40cd872498eb2dac5cc8b8318ea2d126f5ca01208a24c263acb59111a28dc6f58c7526ea16cc9db94b5174e103c3b090c90622579c5628a23135a4b0470884b703865c9c39396130daa267aaf3c40f0cca2f4c46787a72bce5722864c6650b6643245628ac9144628bc52a92c1258a43a48718dfb096e5c9c5d084e910123a342fa54b5911a28dc6f58c7526ea2eb29dbc5b31052201440197b111f22eb4376840f0cca4edc51189ad137259b496090e9096e5c3c708927703862f04393876515fe3b9c25c94b4ae1f4b14574866521d24b042d9966d162e220c9098ee709722cec340972d15fd4ede332840f14a22b146fd90c917a62f0418883810f861f047a68be0a6eb407c5d387fb0dfe1ff4bd88e8f0dda1e743cf967304e609ec5f94c75968a31d45c14ed1a3da09fa63acdeb1da22d649db8ac5152629442d9888d146e13a4b878bad15fe4324207866517a60e540f88311254a233c6fd87a70e763d345d0886914d61bb49ba8c6f18ea19fc773876127915c3eb8e85a510725bde1768afeabcf1bb463a555b975a2ba4207866524e221b446751e988760b942394c75881e1c9439184b703864b0463a8e10a1932eb458b866511060c846b78d072b913b6619096bf18361bbc0064ed19bd62d649db8ac5152629444468a371da21d9457490c9143e31046848ed92ea143260bf856b0b6659b4b878d85175a198c80f8ba727921694b7b4ed18eca3b448648b17143e310476c50c98b6659b427487651da22c5c18883811db229ac5388a73199e314c4f489bf20b61d0493b867f279220a480f8bad081e19948648e1123d235ba9e4cba72632585276cc4e92c5e342439d93c90e82579c76c53c98daa21a45168a31273a2eb480f8ba70b4a556a768c0b7111a28dc44183211a0e3b4480f8bad2c264f22b77c88306420dd29dbcb45170629b4b178b59145e223451b96ef2ece2ba42748741276a1cec33f807f03ce30549db8b16ac5f13b4b17576792a201a40bf8d3b15fd5bbe5ac8a6d145e223451b84e90e8234249da873b0cfe1b8403f81e7182a5bbc58b57518daa5d2eb5f8b169f0b13a47c257278ec2463ab8ed01f174d5c3e9628ae8ae030c444cf56f78d021acab79cc9d17a537ae6f58b8eac6305ec3584deb9bd62daaa18c4c70b4a1b5c5308a23135a27fc61f8e4f0a26072c271971b0cce41b446d8921123a0fdc47f94b9002537ae5cc8deb17054ede4418321076a0de26f5cb591bd61b5c2d994312de619fc34089fd13f6297c6378c412c6257e49db94d2ade713a472756ef91060c846ed4deb9bd62e9ab62c2e51065586e29c961aad5714e43d24deb911a28dc6f5967791be4cdaabac3291e8e47b4a1a80589bd72eb44148b9916b22dac5c18b45171e199436b967710da49c45748deb162e0ed427484c717fa55d46868a1f144a070c3b38c41140257e428781e7001e094a6f5cb59170621b4207866516d60e048648f4d2d5629445628dfb11a248146f587c5124219fc49681f708764c7c4db8ccf23d20cfab55cb59170619945b590c9144626b4ae3969ba6520cfab3bcb59170619946b78ac51446131cae356218a6e5aacb795605ac262d645c18fad175a2c5c7cb866506225122abcc5392d3554de3119358a7635edc5d6539d8cca31bc64e939d25814bb612b82530596086a8c7c6ed231d3a9e58b8aff15d2256c0f8838f01123a9a48cc919143d483633b913faba62e9a88fca2b1be62b7a7feca31096e447a51bc14f17551cbe5e78d1324ee4c7c2f881f508cd17ae1d89536829f58842f5872f165e1a3c3488677029e2e649068b590dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x2d4e57f8b17171e38941c181d106225e1a10cd0cd033e28dc10c96891ac62d4c440916700192d4e34c86972bc65a8a10cc219033e28dc440936b0d2e1a648b38b52843328dc44093850432341c19490eea863067c6af9697261e2d92771ca37033e4834440936b17b63b8cb3d542d870a3802771ca371102067c5ed86990d2e459c7718b5297b70ee44768767115d2d4e01b844d04f25a8c00686f90a722f6c3d287a70ff62e645d38b8f0dae2d4a771ca371102459c0cf83b9219a3dec3b28ee30c364b0400a94df25da0774013810d2466113413c83f0a6d728dcb1f90cd833e112c9b5920d06420ebc51b90cd2dde208444096bf13da06ec00682151dfa0b2c16883f51dd2124c4768faaa6d728dc0cf8881075e32cc055844b10424dac66e93f1283700dc00693c98a6619129dbc88101460ed4b4390cc9cc70bf4102825488d32e5c5c686d7187d067e51b846900be1a5c0cf8881276e506c46f93c911b2235475c8cc9026e193429e8009001612cc731541b9b7a57dc3b38a9aa793410c0cf53b788d2067c51b941b276e1d9c9e4541b88d2067c99695f6a76f11a451b80171b7a186c9db53c9953636f29c2c6f1283549febc283f2a4fb27b4bdc4d638df214e4919881524f911a60cf967708d228dc5d68b59168a2e0c57f866524fe358c57493852ab549fe5d6840f17320e545ac8b1703e20c448728b8f04322e84b0986df254a34d4562806300d6288c4d689b914da3844814931f2b0a37fc0e2843d100e436a4e5cb57171a131c4e54469833e1d9cb3b8bad17062d642348d69146e2a6cb94927ea7635754327537b85fa09528b3c32722cd4dd60f192eca6d722041d98cdd24654d0e5628d6ea65b237c9a64469833e1d9c51b901f08d22a6c5ac8b83175a49fe5668b168433220437697270f9e59cc85982192466193a771c8811dc61d9c54d80150dda5c9c3e78d072ce642cc193879d0436212412a446991020ecc9dc8cdd0dde1bc4006882108ae3c7a0cfc469033e57da82bcb2116962cdc56d83f91ad9370e4ba81d495370ef48684469833e28dc2348dbd11f2220459d8b2f27622e62234ca9b033e11a458ccb8324fe2cba234c19f00be2a6c33b8a371102186c1de8f7b043a2cbc8bc8b9916b22d145c18ba7162e2e3c1c0846910062c644dc89ff263e1ccc7274b1987f22774528908d08da415c98e931888d30fe436b84c72f12074c5d38b830b4a0e049b587a70f7a50c44ee8a5115263644846931d27921734273846895374dd451b932d0c362a6c51b932d0c364dd49a1819f11022c646e1532da6ea005c9a1819f146e22049db8dc315362c6658c932d2bfe1bb443e830f16b20234ade5375a68623e451b819f00be1a6434b888107662e8c01b8fab040a4dec2ff88b0a6874dd49a18a37285a186c54d542da6ea005c9a18a37276e2a6e5cc8b59168a2e0c5d38aff15d25ec4008817f00d24a3c54d8957072a032a9dbc88101460ed457ccaf92be14dd61d99343146e067c02f86990d2e4dd430d85ff002a4edc3b28b64a76f00dc102942d06e54dd61d99343146e22047bd8b649633023458c5343833e28dc9a193750ed6370c1da90d09b872cbc5ac8b830626370a9baca37033e017c34c869711020ecc9ba85ff2ec24dee1bc837310f60c8c192845d05a60b6cb55800ca6eb28dc0cf805f0d2e19dc440923326ea2cbc5ac8b4517062e9c574831307f205fc2d28d6d0d6629544d85375814617ac30582d305b64f049c487a4a687220437687d71a3e21f491383230e524dec5f94ba387663b8a566c3111745067e566819f2cf54b2e5cf8b43174a475c57e4cdd86421154a1c419f96b22b340cf8cdca2a7236c2b38bee8f1f0e043c74b1196162c3c3d48b1099bb2e445cc8b8f17062e9c8a98ba0833f067c66e8b58833f067c37886ef10f62b3451b861b001a0454602936f0d2e17fc29e8059004601f266ec19f0de21bbc43d8a37110200349a186970d3200dc66e92cb26ea54fc03f8b99168a2c5c57f8ae907020c440f8801100d236aa9bac6ef0de24c46006809d2a7d4b2e08a8d630152115402c83ef027a01f266eca3711022b340cf86ef0de200349a1869710f61d947bd83b3077a4dbc988811526de236c74983f708461cac03e81c300b201fc5a28b83162e2ba47088cdd25954d0eadb8608833f067c51b888110fa0ca4193800d27721bfc9a187a717322d145d38b1715fe3a3c9ba93b6a6db394c4dd534399b20dc61b888db0a5a2fba654c4af0c89067e51b888110fa0ca49dc87651952186c03c8beb2c7e1a640cf8cd9194e108c9a14cd98e46236c2678bee99531d94440887d06520c9c9dc8f7b115a00341de807919521a640cf80ad0c1612a43918ca711a64d0a654c6050c1212bc8d8864e959b2d649b683c9146e2b3466c970f0df21bec654800cae1f4db456688c5146e5e9cb87800d146e2204a0d570f946e33649b68acd07925c3c6b195daaf73506c0064ca9ad460454654952b2bb55e9eb51811519525e9c6025689ac7e28da66ccacd26da2e0c332968919b15ede1678254ae1f23145c185392e1e4e4c3269233021a09e43d282db2f5a0fb41878ba2af5b0ab421857a78d3200dc13c960f15865e2e1568c22ad132b3446288f9146e488e4409222a897159426e4acd946e2b345d64e7b85523c2a6b1c3211ac6) (ReplayFast.packedGroup 6 0xd4280856f016a017ca6b81990792301473894ef25aa439405a805f033230148fa803111d6220c19095cf015e0df4b5f820b0dfa12cc32252d59f762a2400652c1821a5eb28fac05f016a50f473885a91faa00da738c8eb1ce143964e58b9916b22d145c78b1715fe103c1c0831121c939c673886230d9139ae27f94e098530c2414d82a507d928de01990ef104d15be05a805f11d64d343b38411146e19dc3478691006e0bf400a8199185249ecad182d30ade219478d82510d6e0aac456802710f204341f983f71bb930a617e86910d1e1d9ca6b88eb185222b435b886510ce4c9c7358251064e46ce15581e298530bf43b388791cd615bc78d91b310f247d41fa8279149128de05a8a3705fa00c402f88eb0ece104400a934d0332535c614927b2b4615bc78d8251055653dc3fb4c29816a28dc17e805f11d61d9c208819929ae19240868c2925823d04bd6884110ca16547dc83ed061e2d64b098b9117322dac5c784c72b394b0602f88eb0ade1fec40a8b59175a4aae7cb9438a367043401397ad2f0539ae018803505aa4c9c1fa83ed04a204346814a3780be02d44758767082228dc01b85a91ce128de7ea805e84eb1f54a7b419980be02d40cc8e6b0d1e1a4451b91b3006e1a443b088eb077e4eac45786b704ea49ec93ec2cd10c946ce51b805f1cd61a443478199016a1d844758623115a4d2c43b803704ea49ec1668ceb10be1fc4086864d2ce614f47edc00b206509d643c887729ae09d40868c391a06504213ac87910ee0fd413a864d2ce640ca51bc05f1cd61a4434780b50ec223ac2088015006e0bf46758a37021a3f6c1fb927f10f20ca445680790d7604fa7edc0b500be066473588eb0ec2104433b8ddd96b22dac58b8ddd15d13c663e786ed216539ae05a805f11d639ac2d48f191ce31b3c61486489cd7017c05a92d5033239ac7384fb9980a09d413595c49ce33c643b088eb077e39c44574f198ec223ac31188ad1ce321dc324810d1f7139ae02f876111d6104400a803705fa33aca3a8a3785fa1d843f880270ade07749938250833302d43b0805f29ae23ac4418ba3115a22bc9a581990d1e1a4401b84551db228dc7358d62946f0c8444196bf1db21bbc08a8a3726dd1cbe25684d48333220c7ed40b5911a053c02f8199016a23bc33b8f690e5e066433b8e712cdd3a9e1dd81972a6d39c605a92c129be017c0cc868f0d22324c47786771e32328c00b8b9916d63eb47388ea69e334b0402f86910d1e21e4af197629ce323bc1dd97aa992723bc84b844b075e1aec24996ef059600da5f1c6ed04e647ac3d140b5833219dc05a966e913b188c910876b115902d605a805f033219dc10b872f96b22eb45cc8b6b1f5a2e9c5c78d7726c639c210bc8e11f0d02d60cc86772cde085c441887910ee017c0cc86910d1e19dc9608f190b5e59cc32194310866117c16982b12c1e49fc8f583f72b5204ec5cc8b5916d63eb45a28b17016a2fdc57440b5910621dc31186d3113a22640748727016a070c01c872f1352384251bc53d23da28da4f6c6ed2d7d085e0cc8677236659ba0ccc05f04322f8cb1e805f033223bc4f6821697cb005412b49ed90ee1924322810d2ce6207c44f96f0903f47f45f28722842f066410b844f089a30149c2941a842f301402f819911de328c5f1881f1fb627b410b42dd99262e8210bcc05270a21f4324864508c2085c089810d07d644fc013800d05ba4aaa89fc0250abe2fca7edcc051db12f8e5f18b59033230149c9800d1fb6113c22680370a6e5a84adb8c349fb730149c9800d04f61bec1938b592cfe56dc7694f95862250225f1c05f033223bc37692c1272613545f185370b5e1b3c364927d032a227c8fe802697c74e4c60296a1227e192a0ccc05f04324b540cc8fdb2c7a21e443b8c050c8a5cf4a7b95bd006e2f8c78582a91f293f6e02f821925aa066443b887911063f6cb098b9916d63eb45d38ba1162e13a4ba74fdb9fb6117cb0795ff8fb653da7edd2c1180a53249c9800d172604348f58d031fb5066602f8219033258f48b39498ab7b4e4c00655b78f4e1feca1ccb9916d651445c7521b8a6e54aa0cccc051db24e142308649021a191460292d500be02d400686ef0a6614b4aa185af23fa1d9490d8f05002e066431180eb114e1b22a18c6ed172647b41fa879717e549f69c98c0524f947f639382ab0e4546d618883811a6943be8668113180a2e4c00650cd806200ccb0d4ff7877a3dea7eac1130e2128de01184308433238446c88d51ed2108c5f78563183e1b3c36496e30c46066202fca37033e017c4408bdb043257da02fcfd5146e086402f8699033e22047fb8fab11c6506446c842523f247f27fbcfd5033e5a5cb3d4fd5833e4c3c51b82191102433487788ed17b60b1c8da808d1fee3f529bcc7bb171d4dae7168b2ea1df067c10c930f219a2eb47bb8b8f17325eec5d350cd946e2204376887d043257dc0cf930f061e1bb410c805f146e22041dc8f7b0eca186c00a923305f6095412b82d105b2070c3cf87a7175a562c7bb88cd158a26b45ac8ae91dc701a41a24d6985b21e9210cd431043235a451b819f1dc650c410c936b2cf623b416386990d2e22049c28761115e22b42ff8d63001a48cc377844d05fe40cc8188865099e0b54bbe8ee92629358e1948115006e016493f813d26f1)) (q (ReplayFast.packedGroup 6 0xdcaa18645055e12bc7114c1d983a30a2552c05f10b721fc602885a8a0336c402f8ca90eae0f9c10c85011ede301487f800d0a722a927b7d0cd1f4132a61f3821900be21fc28094f71ede12046028ca9001a1f6c29c8037103a2a927b7c05f10fe4334b134f1d80463dba77fceff1e2b2e845c786d92c093bfe3ad887f1a861c8c11a883f115d3b963ab8faa985714dc40d8c34985330ac02f4b9b9596245c5a7cb45205e2bfa240caf119b6309c3a543e7969e12041f3805e909f0b6c41143e790fe21f41f386488903017c427875b180a12048d48d271d962e6a240c84f2cee301402f875b10fe46a47728035102e272c3a484f50b0200341938fbb040606dc77f83f5021a30a44768865090222ba614c75b18523b0c3f88b5917062eb45c786652b993b9602f875b10fe2e6c00583271aaa00dc08983f5036e13ec3a74b9b980a017c3ad887f10b71914324811310b62bc25bdcb7b1736393c5c34e65ac7612326e7d20d1f552f1627a8bc49b630c9caec805e909f213c02f8c05169e36c49e4800d0c8a00d443f858b147214a42c38dcf0ebe537c9ae90e09b63213c602805f0c8a19240898db1006e39945f597109ccb3ee4906887f2a8612bc20d8b051bba0fb43ab96a70fde39926d8c84f180a4e4ca7b841b1de20032427c05f1b62213a765c3272bb136c66028649235221fc43e96bf064e54c4aea484f80be2d4c42793c91b6134de69b8cd89ce30c445854e6b96b22bfc574910d171d213e02f8c052352213a654d0ef2e112c163a7874905b2208a427c84f195213ea427cb05109e23e402f887f1b62550cb5b887d0c920084187920b0226568478280371bba005ca518cd9281e42e26eec87f0ebe081c3a74db180be353e43f96ac9a8f43fc7dd4b05960a2d3e5a9805e960b2d3c4278b0499e721fc8709717036e5d7a582c017180a017c43f96b710fa116c3248b05061e229408695a1114e01ec0758cd9aeee2d62582c87d0c8a19245828bea99270ecc7ba4b4f80be2d3c5a9cc0523512d3e02f875f10fe301456886450c922c16257811315e31d3c993874895a313ec508800c909f017c43f86eb0eae213c9dc938510fa0ca400695310e9e1d249d894a3040e162c29c8822909f017c3ab86eb10fe2b0c42788f9180a204a42dc4af0019204e02f875710fe315c375862716763f84409800b206621f4267885a88c3002c23048138dd613ec4098c36909f017c3ab86eb10fe213c561c6451473162c2c3874893971d2c2c7874e909f017c3ab887f109d216e26a96032945213e3758c050c92043465387250e463364b018813af521d3a3fbd46915a11cbea6f848e8e2315bc01b459391d61d9c208456f87663372280c02529ed017e02f80af11021a34bd244ffa4f649f422f44dd8dbe1e1a253c69129ed11ee5d6827597322e9c5a28b1715fe103c17681f1147109be8ec927e83330c84683414f968a2eb405ac40f1bb902c61948cf2815f22340a78199016a017ca6b88eb015e113c225844d04de12cc00b87f7006e50f42c98711102609d427f80b084df017c4758761006e1a3c2b780b18b521a3c432847b0d9d02be05a805f29ae066405880350062485c13784b3015e164c25388150e21129e05a8199016209bc02f84b3006a00c490b94d7015e164c28084a709ba1c465c8961317322dac2748b52815f220c1d78c931966301405744a785fe23ac78d886529be5df436286bf115a3ee442d426f85fe017c4758761094e33ac16a94df2efa0fb40ca88790fe23c7445640b1816a017ca6b8199079223ac05887fb04de12cc00b872f13961fdca1e8a37006e204c9558593960a0c44388426f80be44543b08b85002a09bc9a588270d1e15be2c58644816302d402f819911d6129c25980170ade1cbc3fb943d180a02c477280370b5213fc427859329be123445586c88e232d1c5a78af11699164e012871089ff16a447596550336550c36784ff032a164c01347f7abea1a44753472f91060c841d795cf19660dd497194328adf017c25394d711d62e1462d943d180a15bc0588ee5006e16a4432885d060a1fdc388d5430a5239aa2b7d43d21de00dc2d4827510b912ce47587671e2a104400a44a780be23ac88a8761170a005413784a70b56537c2b7885f09660c1452b81df064e0fb22b7c5ab29be1fc442a8195021a4c0409f44b38ec23a843978724894f21743f187f129be0654086813f0d9e1b4c247871100f252943478d6284df23ac1dc8d4725d506668fa856f016a017ca6b8199079223ac13782d505b60b649b190e484df47d42b780b500be535c0cc83c91ce212cc8fa80350a0215bc00b80b500be535c0cc83c911d609bc2ca86bf0b561adc56184dd21ca06645c8856f016a017c47588830642573c6d88ecb06fa079c5cc8b6b15fe129c5744ac3806a4eac45695cf10f229245618009256d2b0e6a780e71e0a01ec09e927e949321e443b943684df12cc8fa80350a0215bc05a805f29ae06641e488eb04de137487294d711d6220c19095cf1b623b2c1be82d105960fb41fa92c110c5137613c966709ba4e04aa9811525a909be432885d05920be426e8a490fee5eb42af856507da2b0c43d832704dd13763e98f4109ba0434ac992d4a6c7220c19095cf06fa4b8c1fa44b3a3ea15bc05a805f29ae06641e484b31ce3115487244b3a3ea) (ReplayFast.packedGroup 6 0xecc006874f095e140432246bf80be3ee40cd4501915e1ae445944ff903a1e9210cca911d0502d636c919e80fb017c10c80b50dea1bdc379807d022605ac61440b191da316a03ec07d0162017c05a86f70dea086427f8697235200dc22a954a89ff1a74adf407d8162017c03e875b016a1bd410c868d0d1e50f427d881904221d32058c05f00fa1d6c05a821910fe02c427f88ed115e22b41dd91a90c4e1a5c2ff8d6289ff01f4b3b805f016a1bcc37b86f510f646a408a8b7b006a49fc78e92b68163017c03e875b043223ac0588501287902c602f887f043201f43ad86b711d61a3c27f86bf006e02c41648d448d7f017c8d480b480fb1afc03e805f016a1bac3798dce80fb017c05a821900fa1cfc8d4881318561a5cb61948a9857017c05a86bf2352086434e8f1e9027017c03e80b50d7e46a408a86f30dee21ec10c8b7b0d3a49fc1fb805f016a1bac8d4873d0ebe1bcc43f881317de4dbc60f88a50c16027469b4b7b88be053a35fc2190d1e017c05a887b2352045401b927f00be02d437586f307ee1afc409d6132c3e204a35fc8e117de15be60f936e80fb017c05a86eb0de61bdc37a887b043221fc5bd86bf09be163400680370d42045430085fb24fe016445983f700b604f41bf807d276e0ef45c18b8f0ade2a4c5d38b451742398457f456f94c226b44ff83412eae15ba35fc05f016a1bcc37b86f504321afc01a95be96f7017c05a86f30dee1bd410c868d0d1e13ec35fc6bf19b6213c3a646bf8d7e00dc3a6800d05a202c235fcf9d05aa0786058800c816b017c05a81e10d7e0864348869916f530a6018800d0652053a5bdc8ed0eb621fc6698ab9aea222ba35fc05f10fe08640f0875b06e21afc552cd55006d1afe05a805f03c21d6c476887f04320dc457886bf0d4213dc2408cbb1b62003235fc3712b76140640c82ff1a8a3c6c35f977c83c308640f0816b022614045c9805f10fe21f41948ed08a0308640f08699016a017c2808033001613ec552450180be02d410c81e1241a1a44772821903c2017c018816b0226053c5f5803310fe2dea0f0c0b50a024c3c10c805f03c230a43ab8f75157230ac01b4ab980be086405a8501261e078461487571eea00dc98787571eea1d7c43f96470b1216447b0977104261e9455c8c2308960c841d783e31cc930a643f837115e21a8427b96ae83c3017c987887f0d1e07843ab8f75006d078634784811a8e1a3c0f095ba8a0302d4906805f0a021d5c7d580b500be086434685010eae1d7c00b8c2906423a9c321cfad1cd5140602f8ecb00be21fc10c8371090200dc56180b105962bc405a800d1ede12bc477850109221aec456450180be21fc32683e110f902d610c805f10fe02d43ad967706e2140400583271aaa00dc089816b1e8e2e4c78e8dca8a03017c43f8219016a1d6c1b896770a02204460e95a5021a3d7424081e1006d140602f80b52cee086428081131c460034321805f043202d4280803102261a64aa6967710fe1d6c34887490e9e084c32690751dfd140643f875b06e21204280800d006e36c656180b08a0321fc3ad8371001200dc7b78819059623ac35b886486e316342c88748816b017c765805f10fe02d43a285012d7e0dc40188113001a32dc4118db10c86499a6d8c0b50a020dc402f887f0e8a00345bdcb050c8712bc8ad456f96f62d421b8c05f043221fc3a2887d1b62003401b8fa10d4254c4aeb856f06e20fc47b68bee86e3017c43f87450c860dc425a8fb98aca51ca7d0c8e111b22fbca1d8f6d8a5a19326d8c87f001a3dbc57888e1095e2364a1d864c816b017c765805f0a02086405a87571b623dd47b680369eeb4ba440e82790f4a190c29c978b04dd36c602f80b50eae2eb4b098db12c3e2f1c5a24813975a36c4466456f85a20b5487040b58a02086402f887f016a23e42b7887d06523dbc34c88129edf1a84a988af08adf02d4280821900be21fc2b78f6f0d422bc424096a32a613dbe2b782191edb044c7aece231da3003429c915a9c4705a40b5957499771a848588af08adf02d4280821900be21fc582856f00621a745618481016254c22b7c501043200dc34c954d1e29053e76883f4816b017c280821910fe1a343488af1090256ec0f08ac3029e02c476c800d095240cc5d686770ade188c05a456f9fee02d20f0c81d04f21e9405895dc829f017c43f850104321a442408af1006e2b0c058800d095212bc165814f03c21fbcb09821900be21fc6d88bad19760fdc32682af021a009c35b8566829f017c10c869110fe140401b856f029d0b2e16782cb0e951ade35b86bd115936c65628a6119e72d645d38ba116a74d045c74ac385a20b543a5414f84321a3433b8ac30822053a561c68d0cee017c43f86b911660ef40a740b5816a2d12280c21900be21fc01a96470b1a16443a4875f10fa5afc9fe421980be2d4c02f887f0a0208643ad8ac296bf2d7c5858f5d15b932a65b58b171eba2ba21f3d2cb1719086602f850107ce3db410c887f19521d5c3f7819b178a5ab2654c05f0a0221fc5614b77958a288c583cb59160e2daa42dcb4d1ce22dda280c05f10fe14043ad885b1aaa4cba42dc05f0a021d6c42d4c1d84e61f543cf4aa5864e002c0038031089e208c67945019b620f9c10c805f0a0230140068aa50ebe1d5c0f087ef183a30a4324811307d6))) (q (q (ReplayFast.packedGroup 6 0x1344013800d00e60ca443e889f0bbd479e5cc8b1703e20e0c18888cb22762b144dc91e72eb95dae9558026aec3079c9f4575d962e2e640f893e8aeaf27ec68992dca827244ca0957518c3a30aa88fd11f162d5d3e0d89012a3a307443dd91d0a3ff171c31091ff1a7158c627184e717852dce32b963096932d245b98b810ca22d5a3e4d1bd062a1f24b9ac6e714195ca643f875f115d5c5e26a84fb0bb24802b88c4af2e1f28e429e4d69a12a35a2b7dcb591f5a1752b78c25504a60c040f156e78dd633845d98453184d5b9643d84b4ad871b5c6e94b5b8b6a16cc5ad56a7840e0bec12a56a3958a288cab350e1a1c20032b50c39f062e01741a1569b94be1ec40e587b5193a1b647428da928b20ccc20b8a0d124a414c8915689971e3eb45ac95c517b91b462c285910da15a1e38c85e2845f2d145748b1715fe21fc4408b992ea62dac437822e98430e240f88c211bfd484e3528b6b1f8e484ab3fc5b516e959c65128c6f1402293c28985cd0d69599e47088d498f307445318c7900c601ac90f5665877a49d25fbcbf70c11595657a927500bd2fde050803695eb0ecc1dc8af500fa45e45a28b1716b20ef45748b2f07f22fdcb2a8b6a95eb06bc5ac83b3162e0c441de8ae907722d141bf8b750b6a59945c18c2b175a5274207865b1ada5ecc4d48af5133959965ac85b5144222b2b2acb1706222d145748b59110201f459783f91ada26a45e78db900fe333458c4af591020ecc58b83bd07720dfc456886f10d20c445ac8ae900d22d145108b8311c22eb4207865b1a6928861888b4515d22d64352817f24e219442928bad144231dc5148c6f11be19f44d98917149e2e9c84491e91b322bd2843c0c5210e1acab1fcb5916d634e4440933b244e22cab1ecb17165e179c1fc84352c3538be35285e716ea3f1c32a8e2ea537068c15a828d03f64a6c177563b89821752b13c87f0dd61d5c4e593c8ac3732a457489b913ba3dc2b07c87910f659c2940c40f05da4a042365605872e103c32d8a26abeb06e443c887b13961d2c40e87912bcf456c01b5519a8162caaa03d4072a313d3e3758f4eabc73eb492b8b6aabbb051c0a28352abaf0e4c44955d58e1e20ec83b828d1e1d496e92d82630f19367e0fd808f1b3d57360078512ab8b2d642638b8eab7f265c13155bd8f6e1ee449255bb85c624b2adbd3951d7620c292ec7c124b9568e0e19412a2af0bb40f6915708e5564e43b9044aaeb12bc27d555393d217d2534ca691bfd552e3f28860aa871bac3aa874887a30c4c1fc83d096975bec5a54f8198de333cb4d85d0881314dc3798c2d2ee23e0484a874a880f101cb328408a8772014a1d5173836e084a5a5cb4b166245cc56b434b83860d2aa9bc1b1043553be20a88d0a9d31b649295473870e51caa19c92512422414a19808f2341538647f89051242257412d840102020f5aa51c663124150c614e827e89df13bca18547f85d61ebc4195475906620c49249318a8e70c44a66543b83ee4f2a802c801200950e61048ff0a86f1ebc1748832a86724b447f808f25f150c633f91a4a8372c9c21a8b0ea8231bdc10189caa81f131c6905409898624ba9fdc6eb28fd3a4e749881e9ea73d4c61c52578d02495a1fdc3fb17c14f2637594e8a76b1d5c3758af0a7631bcc3af8d46a0770fdc81d51d5a3aa371290bd21716414eae1fb8e109f23137c3a64b7991b23e4446a44d9895a13625aecb7916961d045ae5381860a217a9b1c49101b612329aec3972815323617e8c8ca5df01440064c81990222423c5c17f07164bba3c4c7890f1538ae2a9854d0d5d2e7e5cf86d917192d7e5858e2b16bd4c0e1649302a69f4e4c32286490a62041c7a096e6a6971bb43e78a7520621c943cf886126060bf452b45f989de17e290cc5a505224a3436b8c6920f61cd415a892109ce24b23efc7df24314cc62a9850aa65f5cd41eb530783ce338a96ac5a509d227ec5008c411a26402c5298d77079a17dc40186b310de16fc0a2817f0e72305474652cb827a49f2876c61f21d94b0627480891b3646749da886f10e616fc401873917fe10f46074f5586023d5295bc01701c94aae37881db0e4949f6653802711b60aa4392527b87c6309446d50eb911e30645b642ab8606095c15588609f233b248754e079c0e4c1c1598f908f1321a43c452678dd628e474987232bce207a5dbd1a9176e003292ccfcb2add4396872874ca42f2c247558b3688071ea4201520b8dd613449c296269cdb062c73651f5881e55ba8ecc2071fe146d6a6f83eca33f05f42375191895e353287fc4fb0e91439637a84faa1c31bd443e50cd8646576285cc2092a1d414636c934e959f0e545674c1b8646306a817c40f23693e86044919d1f413ee63108ff69f4302242fc8c0f27d13dd65308cb89edb067409c85de9ebb1b5c1888db303a25d7277fc00900160cac77e4ee5806e4c9cbdb484d958a327451793fb1f69145e42685169da30a643d08e6585324d843d24e618c424882534ca69251d08be6aa8873045d388e8c885da9b9f23648c896e49b97297c2d290509b633554274886f1b35358e8ea88309aab13a40f8838f011249646d94d47903a4cc26a2c81b2ed534de27d8af09a3b30dc81981df004a135265dc209076650ac7664c2b91c222b25bdc8e11a39204e51c84af15e1140643f875f0412) (ReplayFast.packedGroup 6 0x5a0c37b81c0a9132ecc27b82090eb2221437589cb2872522c0068323142a52246a555e9970a065caf44e379c6e223abe2cb832f1a5eeabe1c88307663deabe0cb750bbe4006b5d85da9f6f2d14448840f1f6d306644a8c190f613d76476862107760b1c80088b525d62dac5cc876115fe13a47ae8b8ea9f30794b2147c9993a31bc45c85b5252a232c2e8829702561554490801f150231bc2da85d1117212e463785d10aaa43a43e488fe800722e4001803d29f2451c2b9c5730a455efe30988812676177c8b79043294a1a6430257bdaeae3e12bddc2ed0b4a00440bf86b514a2294c4c389ff1ca6379c288873325195ee62b28c82af6f489cbd757b382d203b27cdcf9b0d3d5eb687c8b8510fe1daa90ac7bb24293e367f784f70dd61d5c7c681b1046a3472bd5c61d0bbd5ea612f83d287f70ff41fd57a780fa2dd2bd2c545102252543ce4e2f8b7638ba87fd191234e28e487f578d9f5e2eb2bc5cb592e5f19445ba56e1ab8a17428d5d1ab0a1d3b6e36c8b0e96b710cc1f69178968f3b6c5ad8b46a86b4a4c2ea9401898e2e329f1c4c717b93b6e5ad8eda9f8b432c7e253b590fe550c40b93b4961b23ac58650fd8d2a185c3045093a84a032a821d16f19ee00cca524f5b8622424a273c1f109ce200c39d4e61a8165cbc9344d63a3da50d41f7404d8c26177c3098d630cee53c461d804d0bb601dc254802309ad358e0288bad1cc226b456289b114aa26bc60080510c262204459837f0772358c5a28b83171e2ba458b840f02fe3dc481e86b30d6210f421d85990cd624b49f189209cc30144309888111660dfc1dc805b0e8d358e02d89dd135a1d1e5a28b1727762eb2028d6e11ac62a6c7308613110222cc1d988e121fa0054471904326763a6c14c921f1eb642a425484f909ae008c01280772802014434f8031061a09443a3887ca153182c302816921513d6e11a978509ae4d947ad57858046009403b800703c55b866b18a9b1cc2184c44088b30766238487e801511c6410c99d84d309a23a6cbc28c3b2b561634bc581dd03b25b82bc5c4d10dd643743929075194e1fb490f80731e9e1a7c00694ff00620c32bc2d65f294a0764a088203006243744118ff0a1270fe48498d90a1fb358c54d88810c2622cc1d990fcac332fbcafd50fd8c26176c843d0fd22dd358e73090430c261d943af90871ac63ece051916f0bb5358e47088e311023ecc99d8e9b096e01d403880270aca13340069619174e2e0c5c78b9917421694bd887a91ac62db2b0cd16729473ae446d4fb391c2184c44094a30c16181404e80a11f662e9c5c18b8f2f0a2e627d9c0210fba3ecc9e2c19b0bb53ece01087dd1f661a7c2c4961927895e162d28ba12f621ea44188a9314c23e24b74c4b72675528e01290d726754f1677f96e8a10f4cec3af916f0eca43f4054908729e2435c01180771d35421e309875f22de398447088e3208619dc2ef807f00b62e9c5a28b8315d216941cb817f210d487e8af85dea2df184c440916e9cc3184c4408ffb116239843af83b30bb643f48b7d16f187543f630990a9006605a467b94f0a15352942ef50438ece237c7fd501181124b0a68acae9070a0c441a489ad130e298457f83bf078a07442318e01067e0d0c5ac805b00ba04ac68a8ba72022238c5d687bb1c1241da808ce4b03a23fb45d684150f7641dc38584c5243d34564768cd3002234545cc4e6f869233049358311175a26b47378381081e43f2737c3491cde2b8c3108a6d168a40445d3900125d623b45cc8e25058e13a45b55011975a39bc5718621171e29843dd85db096e41dc5b68aff24ea2e626efca891bbe5b1a4b0cb75293a2582737c9ad171e0ef457f83bb168a07441da8b171c22103c5d6837f06220d0c02d83f715c618847048b8f14c236d483b4ae395c65e3267cc7bd27892b8eae28b59171e288c5718cf9170640440e881cb03a62bfc3b38e6f0ba2410c328887f00be2dd2737cb591f5a16d482c8b752caa186c57480691cde199ca51501194462e3c5ac95c515c633e45c1901114c230fa821c5d50ba201a43328ae9202a2eb2808c86f0db217445d0866520862eb267ccae32b8a2d645c78a612f0a40445a28b9909661d6c57f8b8503a242a47354ae3ab8a2d645c78a2314c22e9c5718b8319f22eb4ba387bb0e121c3c43786dd0db6074c5ec85d495c729845ac89ff14461694bc5851317325e9484d8c3f0f7a1efc437966d15c61752bd2c00f144629840e181d10396074c57f9199162e5e94384886f2cda17547e88ae2af4b26b451187a70f761ef45d6971b20da236c48e83f71f2a004abc5cb591446298439686d716da30f402f8c3f0f7a2dd40e586512e3533e65308b59171e4d045d095c5135a238497b8b452f1633e4ae78623162e36ec70881d115fe1d7c46a8b990f4e2db2a1fc88111c2573c1639221162e2d14a1f8afeaf1733045c78b5908c65e1c5d595c5081e0fe45d68b2f00fa2dd42da83f7144629842ea833d1b6a426abc3d73b11295e16bc295c516b22e3c23189ad14c233e42c98aff072a07448e68c3e99f326b45118ae919f234b2808cb591446298439686d700be30fc5ba81d10b6a2bfc2c9901115d15e1620783f9175a535c5975783a5ba2dd2bbbc21d174e1eec5c787a70d4a57dc44fc6ed0f3a1e7c13d827314ae2fcc392967309a6)) (q (ReplayFast.packedGroup 6 0x43c35e86c310a216a43cf879d11262ab463784a7269e4e4cb7586492e4600dc1368026894f2dd4986918f0bb62d64ae2865b2acd043e5d58c2d11ca019cc088b1711e22d141c68bad0eba204443087a70faa224c5568c9d272e2cbc08784a7047b224c5568c9d30362eb2087cc2d11ca2eb45d5806710221d7443087a711e22d14c088b17071a22144498aad193a4e5c59786f3021e00dc10392fb04f255d427f410f968a1e9cc088b17071a029e5d68893155a3274b9e981a80cf604458b88f1168a0e344728bad0eba1bcc429830305fa029c36086c700ce009c0c48193027604cc01b845f15d2349c7b08b6b16ea16ec044889324be2aac26f8bcf0a8a372443c83ef165d019e17e830330222c5c5a2838d0eba204437980232b4a2dd408788851e921e745b58b8f0aba14ac2dd85db006e224c5ac818d155a196c6ba8ae918de327490297dd00ce00fcab3831b241d043e17e875d10221bcc3a4879d0a5e28e401b84fb02b61822053c2fd060620443798e65004e029c79d8036814f0c0c40886f31cca009c3ae8033014e4bec3a588850f3a14bc27d40a7860620443798e652b4a2dd401382fd05be604458b8b45071a2eb43ae81e7040608ec11e8cc30f3a2cbc297800d021e0ca478d8749001a00cc4498aad18de13ec84e80a70c120164308805b1f793c6e0f38b17168a0e344428b6b11262ab45558ccf179e3c6a7ded29316b139961819811162e2d141c68bad10221bcc73280330f3a52445ba949d261a0c442078d892ae2196c5ac4e6585be604458b8b45071a2eb47328b2f26123ef2732c2fd006e3d84a4e8b753022117c0118bad168a1d7440886f31f765e943ce8879292a14d497d800d0466042483f8d63293e2d6432d8d88985b604458b875d10222eac61682df060e0bf45a2838d1cca00dc2d4885d0f4e1f445d68893155a2adc64e8917295e1b3c347981aa95f2d140b7840f08e93996616830310221d74ac5802730222c5c5d58307168a0e3416f86f31cca4bec3a58879302606243ce87a70fa221545d694af165e1b3cc0b83f71e8d605eb71949d1eb1562e3e985ab10b93996c088c2d060e0bf4181875d10221bcc11d8233047a39943e8879f0f3a217446e90950ab62fba732cbab162e2d141c681e717622ab45558ccf179e344c7328f4110aa062478d8b6b213a1b3a78dcb170e8e4fa402d807f011203945744e65993a2eb40a0803310221bcc3ce885d0ab6009cc09811d0a8a221483f949116d62e3c5ba949d0a7616ec1888d6f237e46f424b865f2865330e7de8cc31f8930b63ae88111756217c78d88650f4e1f442d48bad185a00dcc0b87cf0fa22eb43ea8f410f4e20443798e650f4a604c2a2887929222dd4a4e888f155a327446688cb07ee196c5ac85e3026a0fccac558178eba204443285a910be1e9c7a087cf171e1f445d68c2d006e1f5478d9811162e1bcc3cb981d302e4bec3a588852a0d605e0c48bad04064254c0b800d020a2d145d88aad14be3274c0c8d8116b201ccb71813f293a3b82c0ec8110eba217c3cb8f4110ca16a43d387d1175a30b401b81890faa3c6cc088b170016605c13e8b4517622ab464e96e3303752745e3581990d22f1a616c6f3040e4ccc97d888509f612bc4478c2d155a09e464e9403165d605e018827d302b537c2278490b0275244a4a53a9825e4ea2c08c88704121d748ba4c6d80d207441c183111c0231b469e55378ece18849a680152a6e0952c07c75b10fe0eec45749199f5a2dac48c8b06b01b196c5ba580b8a6e1a5c32251758de645d2c04c0352c8e0dc43ae82129f471bcc7d1580785360c2a6a2c2990c8a456c35092b90aca3512c02c1b104253fce0e5800125e60cfc0958ff2b00742543d25801910a50e4a4482091766309c0b383792fff13dc85d4f6f8c8a456c35c8f6e996b0edc65a513b8b4a195489d57fd8b7614827abc9131402379c7ab850eaff723bc45a57f7905a11d2702d2f711c223641fb8f871d3a5fdc4d88c7d135e300403488e11c095fe630b8c2aafef35b47ca8b029c0b131c2ea88d510de3812bfad17919515fce01a845eafe3176c2ef85650ea15fbe4718b44afdb1eec77d57eb82fe1ad2bf4c27329ed5f9e1a1833f02560a5c20c53d990d221b475f870b26fe0d0c095829727b15f960089600afc7112c5f5837c953f22f454f51898fae1bb48c457e195562f3c0f883911566304439b887106a2344c1a74e579cae38fabefc2a706195f762da88b90e014e8e51e8557124219c414a93a2afb70a6c1284c778ca216d463b460d989216ec6bb84e91c7e1a1430652fb8eba4bea91ed23d0f45012e18985bb01fa020c02e9185009626c2655c31319555f663ef94f6a38f366c18891c699171d9c6454df390fe1d6c2a24db183e20e0c18880891b6237cc9f457d780ea064c07354ad804209cca5657d590ee51e63ed9478afa716f43728a0cad575474b5557d1916222cc3b388f8a363181430586990d2e46c401b8d5d24fd54dea9b82568c1b023c60a873b0e72201430657cf8c3e440abe6cf0313ae0932be5c0a1013a2a9400657c9910a18040b48af0af8f0dc457881692b553e2e3d78f8a9997131c2d28ccb268152bea578fbca94321fc3758fef291752843a7436190e60e7c1a0435b86c20d6c4e28ccf0866363c1fc831303860f4c1a0825900b6) (q (ReplayFast.packedGroup 6 0x2e3c901930cad3f06bc98651e78b4a479a5a7cb45081e1e9c3e791eb174e2f1c5658917169e10cc77881371725480e0d78b8f0dda1dcc2e38fb907660ee45748b17168a459c6838329001a134488187230c3a34e474791eb17062eb4717853924054c3637691671a0e40cc19484d1001938be7178b74a607217442f85a9261a4c0c3d04fdb93961d3c80996031fb559c63868c011566171c53188951756017c5ba86510cb62e0c9d48baca5bf4b7c1a192f3068e0c5c206920ea7532384ae74ab98eae2ae462b47079afa2ab46678c6f00d20e7c3df87071a42449443993a88e0f01a41cf92f30e0e5a841a3812f241d58fe36b86dd03f5575601997f2ab17240425f8be09cdf39bc571543b8f3e162c3d14f6790363d9a942c3ab196528de22a9284913f220427c837129e1160e5ac8621170a4fdc1dd8b83174e4fe445990d116d62d643108b9909d2118c2d28883162e28dc54985831d6a19ac334889f1742176c2ef84b700e201d428589fd13f6297c6208bcd171e1eeca1d95d4979b176c88184d323d65dac0064a378c422e6427485a513fe412c285489f8d4a3ebc2ed92272b162e3a2c1cb59077602dc5cc8ac51526294423185a510523ad45d0889f146e2dac91b8dfd0d6a2dd433b86810cfe05bc2c18b8f0dda38b459794f708365da43ed96a48b071b5c3dd88d1179a049c2c14a37918a18845628a93105222047fb8b8f2fda1eec5ba88cb10623ddc3fd885722ce0034558933a913f2e645498eb5174223145ac83bb158a20a457f889f0bce59c486887fb0ed65ddc465963f2939227e00b8b9915263ad45d0862107762b1452885a510521a945b592371bfa1ad45ba867702de03bc03a95f71c5a53dc01297652bb64d648f5889f0062113c51b5671877602dc562846315fe169441486a50bce220430d8c7b175a20c4b0a87bb05c62e3c376967116b25a247168b2f270a1d14881800cad1358fc7d75671958a29442d285c70cca37f402f86b516ea052494a867b024e4562b23d28f16895886019803508b9386e5d38b831732386c5ac95a580be484eb9792129c372dac5d38b830b4a0ef43108e1b11663fdc5c785db2b172e6436b84e9096e142c4fe89fb14be344c85692db16e9386e3108b6b173213a45d38b830b4a21dc2ed84b70a1627ec6208d131efa4b6c5d08b751c46177c44c80750fba386c2ae927d053155e65e594faaacb22a457a5503974e2e3c5d087a92d1149e693c83eea95f2d145ba8ba715d214946378a4f261152563de9670a85b0fcc1f6816308bd2e8e4418ba298eb1b7c18888bd18e94cfe5c18b45174e4c262d297eaa5fb1874a8685df22065b7297dd4df07dd4a8e20f83eca4f70c44a164ead97322d1458b8aff1d5a2cba823c27b2d793ef637687cf0f3a1e7c60295789ec323c4ab24f498dc2411a772d50f00623b920ebc1d72fb65c0a7a3c69525453cee37b820d1f521d2a78dc6f509ee3a66b5c86932b565f24b5c4e6582b61b2a6b9c0370426591a661c37115e12b06560888e985b113c1f64a09ad3e525a428c7492f1e2c122add53125fa156c66d47d5848a125234dc74b1396208a2adc16b1d310e4e5748b1716d62d641c98089222107863ae8307049d043e4658bac80cf043c3d387d1175a019c59795b501332ab464e940280cf043c04c806717560784447875d10220c1c43287d1175a3d043d38b83155a327477d8b75021a519c5d68efb081319345ba41e1821e1f445d68f410f4e02640338b830eba2044ada8aad193a3bec5ba810d03c20b7c43294670c9908f69018b7483c3043c7a087d1175a1e9c0338b8330222c5c5d58b45071a56d45568c9d1df62dd4086864d10221f44ada8ab7122e2eb43d38797047a14e4207846d08663eec0f0423d97062eac5ba8d731df5043e408875d01322174033810e81331d7440886f3047a1f443cf879d013245d43a48203095e003420480250e8a4252204c75d047a1f4437988110f3e1e7404c91750e92080c9998a39006e10240338027060628244304409895e003401180210206525484a971d0c920ca47a340998de608f43e888110f3a239c5a2806730221d745d5946710c20b7c04c80231a5e2adc48b94dd168a2cbc8bc976e813308f43e888110eba019c379879d28ce218418182df2a0622145b59811162e2eac4738b45071a1e7c01395a50a5e14ac5ba8fc70d36236c27d80370b76223c1fb92fb15562adc10190951a26245c006927b07b611d40b7816d0132256a11ec06730222eb447b823d0f4e1f3c7a08409110a2dac08e8b8f17062eac4478aad1556297c6378c9d179e344c136855b096e5ce22adcb170e121c3c434886f10e21b7436d88cd1196495c14986692cd250ca204cbad00ce23dc11e8f410f4e1d745c1981110221bcc5d5933322ea1d24101888f155a327477d8b750ab66024b1084088ab72e0c4478aad193a3bec5ba80370ab64cfca98455b89f612bc253426dab8a571a11ec067060e20443ae8861021f1bcca33879c814f156c3ce40678eba20445d58c2d00ce029c3e985ab10c1029e5d58c2d021e604458b88f1168a23941c6875d00ce1bcc999826d0f4e1f547a088110e9208f40538036847b604c11e84a7820e1932136c81110c21af42d48037269e1bccbd2410fb0222c5c5d58c2d11e22d141c688e5175a1d7440886f3110a) (ReplayFast.packedGroup 6 0x26a45e7835306a201fc0f3816d0bf61d3a42dc85b0db22cf45708d6d16a12c0674e887513662e2442d41439d3a2c0c0a18b0097133a745c48b58a51f228446f88d9266e4d3474887e7203e4602902c875137e32a28c0c5e326264d9474b40a5814a0032841cfc71231265636c8994963f2c7c59388c116dd408eb3f8b58a0332cbc5c78b5917322c5c7ef831921052a765858a9d15d53ede5e78ca897971d7c5e54eefab02435a760c19711e2125214dc32109163b0414d83ec9d830c8418582c907d93a1e17f957a9cdb267452e8a1f187e0cee19d85d483571b8c50681ab0e7138ee37993569927522c3a44915922a4c2254ad237152a4a3a5f4c8e1082126ae4408eef115e185c47c48499f8e59ba184c2a306111e0e3758e3a8c6f1bac81994a11a3a13d4b0145ad83ce3f6a1adc5910d410a064718ca284df1bb43e7901884c3123c24a82cd0615096e3768e871cf1075e3ab8e871a3d058e3af8a9a82c309bc93f81bd17d102a63ae8b8f110e60441048ba10db21e0c85d82ab06fe0ecc1d58b4502c60df403f8161235202a4052805316d630bc3a684df04c22cbcb19831307f2075c12d8fad0b762dd4be086492f021ae42c686a084c308243ae87832176221c0b1837d30220aac1bf83b3076205848d480a5185e1d3405480530dee521c0a74161a176221c1be807f17561d3c3a584df185e02ac0b0816916d6497c2dd897084b7554c4f341d7975621245d641638f0642ec15583ab168a0ecc5d583b106fe2e3cc088ba10db20824443875d086616b43a7874b13964ccc24087fb1d8251dc0b18b2f2c660c4c1fc835b1356096c6c783410386016cb4181c1050200540eb425b89be2e8436c89af135229ec4e183d507a6098412d825f0c6e25c63248b748c6f408c2e086350c6e25c407b85510f0926ae1fc83130866267c4ce89c713520f4c6c7834104b2070c02d81c12d050d6e1bf835a8b5b1e0c85d82ab07562d141d98bab06fe604444a8aad0b5a115c597963306b516b65c7878321760aac1d88ae907662eac1bf8895156e245cc088ba107563edc5d680150dee10cc5a282090eba30bc3a685ad04a20b7c17e845d29ae26ac5c145ad8eba078c8d98243004a217c761886111ca13e42d642ab84121d7476694fb02ce50ac61791a90dee1d34054809b2a0e005415581e304a52126b968f588f071d7444382090dea1d3c27b874b185e12a4999800b30222e3c7368b450f061d7410488870dea1d2c6178b8f001639b46498457165e6044996934d076622cc5d6972d1092500c6ac8ac5002a18845714c93968a1d7444382090dea1d3c27b874b185e12a4999800b30223ef4574878307fe324c996934d11d636f23c1c78317553ef61d895329cdb08243ae830707565bc422981e1002a52f4736478397421b641cc8895155a2aac6678fbd165e0c4c7a183f90f063eb27dec3211d820df40b0814e9db3002c37b90129bf718744758dba87ff1d9c2f48829016e08742e3932d269a220c1d98bad11da23ac00a88b3168a2e0c69c840f02fe3b645c79181173213a47de83ff13ba29445628f7108ea15ac6fd9205056e24b44d093eca30360446ac8ba105be36a478fd2ad08e93b669a688eb170623b45a2817f265a2eb420785c70ece220c1d988b31a7202dc00a8e630bd23b648cc825704a62e6416f88530606080423a8ea10e4a277426984d10dda28bc013800d25ba2dd408595769db32e0c5d6840f03b23c7c33586691db13c7e0e1888319d22cbc1908d0717424a9456289ad27d53b665c1817f175a103c7d793eb1362333c4d68a5513b62b142b58f7108ea0adc76c8b2f211a500c49693cf12413b6644183211db23014683954d1e3d3ef69a688eb17064cb45d6866b0cd23ebc4768b4502fe103c2e3876711060ecc4598d390c2617a4414918125964fac4d789a9199e304468989db08ea0b7c12a8d5903ce2e64afc84e910de1b7c2f8873b174219dc3fd8fbd26954fae0e18c43068e2cbc02d96872d7d4b2e9a688ed168a0ecc3b3919904ae094c16f885303ce11d439289dd0daa29b4afc518182fe103c1d98883171e46048cc825704a62e6416f81e709d211d4bcc8ce2a30305fc207821d038646044ee8f7108664fc40f1828727d517a61cf8385072e2eac58b8b4511da4d3205fcac914aa2b1c7298cc115d21a946be8bab174e169400a85e906fe0e141cb8b17168a220c05f875f1ab2082486682df2de23fc43fd9614817f28bc4ff8ae9173213a4288850b017e12dc2fb92a78cee58da2f4ccc115d235f45d589ff137226b4597840506263ddc6218341230a070c02d85e3096e144c28580c109c2139427486b3173217a48cc899f162e32a40d39598837f2cbc8f587d90fb61e9c32493930c8a523c078810b0f221e5c29b80372a92003421981bf2bed2f365d68b8316ea5e3477d8e15246d01c659783130dfe1dccb528aff00e21e9c74791eb175a1014a018ac5135a177c02d8075254e0d02038c6ed0e46134c0388bad0bbe4b2c8a14071add62ba42ef807500e22f32b75cb2f080a1bb439281c32d4a2bfc6dd831307360cfc4d78913011a5af647588ef174e34445a256a58dda5a947b9c7230e4a134c26881dd03b23dcab52d7c3162e2cbc18986ff0ee61e9c74791eb175a1014a018ac5135a177c02d807506820e145745203835e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x55dc23084d1002a236c9b08ca70e4221f4085800d183606e412993688287045472496bb0bbe226cabb80af0532456c3228e07022a5aec2ef82990c8a39244708e9b22b61a842c6859111c658842b486772aee1884971889b11522294078856f0b8e0dc46a6887b26c2469c1bb88db00720fdc5d09179165e34e40a18ae9162e581c1c580891b3a271a2b7c1152fde3922230c4d109a61bac809927d10fa06e4b914115a41a2d145d080af022a2e9a159c07726360aca08ac56f11c22e0c08a85db0bbe55dc086914d08c22e3c4288c9515fd214647080af170d04562b788e11706171c05786130c42229444d8d3915d205fc4288b991d960452428c56f11c22e0c2d28e1d1efa1e9c3d48a7111b62e3c52a8bef0d66134c953432990d631d4b099633015e01f42e3856f11c22e0c42886130c4222941948ba1174e34e45cc93530cee38743228c052c6e1e9cb268299255637d2428cc752c2658cc9068b450ade238403e80af0bb6177c25b957700b604348a6846110a22e1e02883bd24ea386a428c86d10d221445c38af703a21c341ca906290a321b457f8ba7171e0e543d481d120c63d2a230c4d3194e5372194cc752c6601f46f78c752c6601f4b098ecb10fe15bc47080af0c26229408ac115001a1bd419484a92c9a11848ad8cc28653003437a85e310a212bc8af4115822a0ca460292090d3a1a84a40814e8adf01f471188d90c422fbc2b78dce99a30ef4b944cab8d6638a45154c9585da1ea48ea8e4a98ef0fcc93f827e98eb2e8445e8b7498c72384a6d4b89974e2eb47408b8e96f722b480d876a96bf0e545e4840f23a22b125aecae9194a2bfc735839b0eae316c61b81c313cd2d2e171940921012c7e6528e6a953b2ba45a28a9d2ab5279e5c18b5916ea2ba44f38b169603063c34a86cc95df01a46b78ac51446174a567cbad16b22ba4c068eb1153b2b145118d82944328845678ad494430e6c1cb8aee942322e489d49e7862231da42dc85b17312656a9286cc80ab08d444080af0dda1f5c12d875700aa017c80d88a511c2237e3a187d70dda4f048c4916d0f391d0e302860b02d21d0c34f85890f39015612d87d7110202bc683933b0eae1bb4268916f00aa003419181bd015a1e8c3cf803118c5096e11a888121ba096c45086131a0e06d497785de91431bb43eb87232122437212dc6ed0fae437439184cf0956096a42dcb1716b22dd457490231742194463a474596120c44b699057192a485a140c6f12abd08d602881d711020a043b28a9b0e8a08d45ac474591021d94bfc8b82846b014402f8b7500a2017c32880af295d075e02888810dd608d43a281d72ac200320ebc23500a222043b286eb153602bc00584f71a9a5adc6ee87e70dd6075c3eb84cf1aae44fc2b347e79f3a208c0198e72846b1bac44082810eca2a6c02880af046a3fbc6ee8bb31422347c7ce860f0fce4d6c00647e79ce600cc58242358eca2204bfc8b83015e014444087652ff22a6c37584f7186e070c11a84f91cb20054772837f07662cbc90e8b3116360fe45a58cd11d1508d602886eb0eca13dc61b9561001a2a6c44097f9041208d4b9492bf1ef617ec440887d00ae19245a28b1728d2408c5ba8a2117051ade28e94d886bf18748e588b0815f02bc3ad8b990d6e228446f87e7200e216c309861d1f8e02bcb3b8fdd163e407c1af875b17222cbc45189e92bc11f9eb3b87e691470c4c4f347e7a03e02bc3b3875b06be1adc3f3485b96b2216c46f8d4081ab03541b9485b90b6171c1af80af0eb61d9c80f8b8f168a2bfc5cc8e6b2b8a07441ca86d72ce10d7e35b90230d6e0d7c45088df200e184c43a435f91be407c05796771142220c45186130eb6176c458916f06be236443e8eb926c9228e35b88749143357c42d487596d616ec5ba485ba03e2e3c057875b1732216c05787670eb659dc756485b815e1d9c42d88752cee3a7242dc9bb1822244c4db8a5f0dae2bbc58181f11b6607441c1885b045921d64db8ccf14be237c80f80af0ece511443a8aeb153a345c1fb8e0e90eb02bc3b38aff1376304448989b714be1b5c0f88db303a2565442dc50522591f9e5c78b2f168a2bfc5cc8fdf19551ade057875b11be5e0402f411791b2045c2ef4143965e2ba488f8b448277414c49240af91be02bc4508cc911b2109c99b87d10f4e407c5c78ba1165e2d148288afe815f22843e888df266e04ecb19934d1d3a407c3f488d91d22050c43f8b91110202bc5a389e713d21adc5f48fc72e4a2d74b9790188d6f22843e888df266e04ecb19934d1d3a407c3f488d91d22050c43f8b91110202bc5a38875137e332421397f4828721fc2ef85e31146188400a931300164dd209dc8df269a228446c8e91266e1f9c80f9181028604ec4508cc911be23642139337269a1f4409b87e7033e408a1bdd1612351067e0cf864d0c92162429e86f51d2d050e09d88df115a4cdc30b861d168e2dec348805f0d1e1adc6178d2b006d04ee4508cc911be23642139337269a45e43e89633115a22bc1bf90151d3a0fdc80f813b0c2e18741bd89a9179e26740a18edb16bd0deeb1991791d3a216c90241439d3a2f3c4ce899516bd04ee4508cc911be23642139337269a45e41bd87d12c6622b4457837f202a3a7409d813707ee1e9c80f928f0c4e050c58086d51722349c999803710b6) (ReplayFast.packedGroup 6 0xb3c87282ca85eb275c17a82a50d36044643d8b5b022114063af887f2e52140447c41598ebe0ecc0ac423b809a026c16b81e704125b5c11d450184aa094c76c830303c508ee58b805306522eb42c391ff27cd04465a28bad1706103cb0d404d81360b5c3af887f00a649d445683b90476013408888f906f75eac6f297ae8223206440b8110809b08ec04d875f10fe22b493a83b307720dfc16b805306520dec5d688f9102e30bc02685010c961d3a280c1e70a0219dc2af8587968a5cb45e3455f95d22dac4268b168a03080c280933d0c9e59342ed45018226161a1bdc23b01360b5cbd597af229a514c3264111822200da11dc75f0136013411d8035040e4394a46404da4ea0ecc16b875f009a1a348c9423b81361d7c43f88ad24ea0ecc1dc805305ae0ca42808bad11f208ec8d485db05324dbcb674111a3521bdc43d8111267a05ac1bd814f200108ee1bf874b0e92080c11d855f0066192eb0185da8abf00dc1b884f5001a3b0c60287a726263a742f0805b1cc11406bd597af229a0a64a1e864a85af1884b32409b85ae026c1de805f0ebe01f428087210d7e157c670845d10f63b32390c75f006a081ca46874d0dea058c27d46bf80be026c35f805302c63c5235fc3bd0c4649d22c3c033267a46a474b8bb68a030b5c04d805f10fe01f402985010b262064617855f1e2a15be30d80a125b1157e1048fbd1d6e51ea280c09b00be1d7c08a86232ca90b5e029809b05ae017c3af8b851f550b5e02f814390fe2f6a04dc05f10fe026c5ed807d00be050c04d875f10fe014c5868dbc833f1d7c1d990cd002a05668cc81591ab1050e02f875f10fe01f4029801502860ecc10491991ab23b640acc2a303c5050e5ac8b2f15d22eb4ae28b6b164a2c5a04dc19f0286026c029961f00be01f416b8b8f16b22ba4263806902b22ccc9ae8b1c82b301a42d98caf17ba287c36a86d9179e056459e941b27c90b5eb0f8b8d173e2d5c573968f280235e20cfc14300be1d7c0cf82818c2e59520cfc05300fa36f20a1c14311de04520acc75f064a32ea0a1cca500bd02b65e3840f0fee387a04dc05f015a050c00581150136017c8d485008287002c8d4875f10fe54c40dc8ddd0e9e08243f340ad80be46a43af887f001a5044101874b10460b3c01880ad022b014c7d540ad80be0034101875f10fe045430b8ccd002a02b41d98254822b017c3af887f001a5044568409b80fa0ca41404053815e045402f887f00fa014c04d88e10c46315c45883bb16f1026e029811500be21fc03e819f076a43340a1809b002e419c43e8cd10ebe082493a800d1796272c2578f6e8287067c029811500be01f40a1809b876a21fc43d91a901360ddc1bc94810e7e0b5c95f845c8287067c08a805f219a014c1da887f00fa419c0ac92bf115e22cc0a1864506e23dba0a1c87f015e157c0a14159833e02bc08a805f219a21fc833800d10fa014c2b783b500fa1d5c35f8bc502b2229446c8b791906109c60f8e7482b357c406c864902b257b22b7c3b500be21fc30d816301462ed486880172be21cf4833419f80a6045402f807d033e058c2b787570dd63d3c8828c37036a34722b7c11500a6067c21680af00be058c5d08ba70ade2d4c5ac456f94be2a445c787a90a7b2d145c1900f15fd067e057811500fa0ca40cf828197422cbc7d68b170632075a0cfc053022a017c2b78cd111c621fc03e86eb050221f419580570c9a157c0cf41d7974e2e3cae2959e80a7075c47089c70e42045402f887f00fa14f4326915b00ae014c2c38ad9216a376cafb4ad98c4e57dc3a2c3b324e9161e08a807d163114f64e381d711c2045403e87210012017c43f855f2f2a14f42c485870c92014c30795f70ebe1d340f3820922f22b643a2963d1689157e2af94a283af271c3908009022a017c43f88d516521d5c3758d51194e22bc833970f03ae0efa594c0af022a271c03e8b78964f2e9c5ac8ba117062ba45c78ccb15fd271e057811500be01f4b4b88e3194a23646418c1f138e57940468b2716362b4c5908b291646332c57649c7994a190a409cba1174e2e3c8428afe8e43045402f91a90e4221fc03e88131cea21f2409c11500be1c8440989c7001646a43ab8b6390fe29c643e81b5186d271e3ab91a910fe0034326915b0c8a04dc661837111b213dc4e341d7822a017c3ab887f03ae19348ad8645026e0dc446c89c791c21a82140c75700160a02428c2cb04a1204e057872110263b246f688da90271c8408a805f10fe01f473a90e1022a017c390807d1cea5762390c0af022a017c43f881302861c8446d807d28323ae2409c721022a017c3af96670add1c86057811500be21fc2af81430ebe1d5c3f982ad11b223842b7c115056701f4afb4143828646448d3970e837313dc6a641438b16208cbca80312352204a08ac0af0b8e045472488e10286176c99d85e30c42229444d96df0372236c3d382b3194e01ccb1b869d1f3a43fc5d08ba7170634e4230ce1d17310ace08a81430bc65b7c0dc88db0abe176c31080af229a118415941b98286176c31081150bc6392445288e3015e234c0dc872b2dbe45341598eb908c34824ae141b9827a2d8a0a1c1151c92238c05796bb2aee177c74d8621114a22a444d92e3002a050c26984610372234c09b842924fa0aa415292ab10f6095c95893688373)) (q (ReplayFast.packedGroup 6 0x58604c87d70ada02ccb0587db0fb21e9c0b081bf0d3a2ea45958b7f16aa2b94202831324e219940348ce724d22d045b3839b070a2bec589932b2dce522234ec7a70fae02cc0df869d0e3927063328d828e3b2eb435fcb2f16b22ba457f839b00d2502a34ec7d7016615b43e78099037e1bb43ed875710fe19fc8f593b1006e041c18697450c4d0c3693a830d18ad06fe0df856d016657da33fc5371036600c4e541bf82c202643eb81bf17590ea68f58107094e19243c894571fdd06fe3ec87db0fae4cac10e80b70f9e15b4059960b0c5e47ac08e87a70dda5c4c5628ac9144626b452a8ba717562cbc5c194f516b21afc6688b6b2b8e23e487484b708c616946fe872723ca1ad4340867f038625944b49159188625644e083a9020210fcaa441618fae2eb43eb856d0f4e02ccb05890f2e2502663eb80b30f4e026405fd1eb017e0584bac8621175502fe05f816180be2eaa05fc7d70f9e15b405987a702c22eac05f9233232502feafb8b2f175a2e0c5b59403017e2b120b0c0b314761f5c2b68035175613f438e869d175a02cc51d91eb0c92042c006816101e215b43d38b2f037e45e4aa4471d9102184c74d97bf22d25bb22b6c07917561f5c05987a701332cbc5d68099111d13ee2b6873a87270764b8340598fae01e405987a70dda01641c985370f2e1e445788037041a13ec44291d90e962eb438e8f77038245a45d58fc92b1a3d6227dc037041a002c9e4887903821c7427d874c95e30e4c3ed94908727016437683932e7a579a1c9c27709fd01663ed80b323d61bb41c997552e7a28ec006810b00e6193432485df0bc64804a48879128ae489c01b8c311a6e3e6443c8058947714e42689132872701e43ed80b30dda0e4c00693930a7250f433b868d1ad2207451d84df17562d645b590f3111d28ee54492270e990e4e3ed973d23d6042c3248691006e01e4346864d0f2200243eb80b30fb21e9c3768a3b265613ec6188af117561a3433b810b11222ab464e8bad1eee23341fb839303263d7a578cfc9175528ee08586490d2200dc3468677147621e44438af10e9a081c8198bab16b22dac7e484b70b66224c8888aad00fe31bc84c805895e3137c5b58b59175659a42fe4a3b806e419c57891d909be2eac5ac8b6b1f9217f62d98a3b112501e63ed91eb0dda01e4003800902161924b9e92fd0d1a1a4402f887f0eae34da03cc7db0dda01e400693930a7250f497e805f10fe1d5c56184fe80f301e43ed87d90dda1d44bd5805f10fe1d5cafa887c80f31f6c8f5864d0c925cf4a4887910d1a00dc2fe805f2eaa01e4bd545fd80160834b134079816601e430e97b700e105864418c1a81671f6c8f5810d016601f42fe97552f564bf4039931b208d02ceaff867723d604343768b3d0d1a1a44347803704f2193429c879117d605847698a372b520fdc66d8bab16d659a458b8b87001a016403f80b322222ede8308b58970f57045a9c1c325fd2cf65d585fd16661f5caff91eb0f4e2cf45c194f51c6d2cf608683f7167a05ac71a8037196e058259ec3f71ea20fc259dcb9328ee30d22fed5ff23d604342fe4b338fae2eb22fec64d241214e43cb8beb07ea56a4683816b0bbe17f43504b2990e6174a592d5292ac52c7643b887b06f206ec9584b19859a5422586c39115662aacbf08c11179e344ca588db3012221bc4388cff21c63ccc4984af981460ed400b8af895b31fec6874a1591020eec50a4ad187ee451250ac1971d4e5eccaf449b5853226d24e3c19b15624c4a4dacab126261e72411c3110dae0e0c72e419d83e20e0c838415d8712208a075c37701da03ac0ae80750339215e18881d121891ba63ab8fe10c6f21fc62b8b3b0eae1bac31086370dd23f6a426c87f274d208e20783111c41027604e91a89043186c1dd887f11661f9c9fc8c7b0ade215c76596af2a625b042ed914903365aac3f747f799da0cfa3f3d1a90e7a0274ad5473f801613dca50455ba80a35ba192c87f076a186c84f8bb509f2156c0b5832510f64eda2adc8210e7d0c9630d8bb509f2427c0b593b7184e0c8c192855a8e7f54c43008a14890305ac24047218ca2131c6b246bf9102186c7fb805f0ade157cc0593b1006d1406028850086f7017c45992270bb5026e2af87670136187447588b501360ef41bd464b8ece0ee497588ed060e54dc01a8eae8abf013404d80530fde157c0cd80532f5e2e0c325933b16d5157e04d804d0abe014c280805316d62e0c325d61f08c32e842308ba68abf026c2af97af00a601345b584b72c3e2e845d38b99171e1ff4687455f8d1a2a6c8c945018c2622047fd88b3061b0ee447c424380a62eb203bcba1171e2eb474a8da8809b026c16b804d002a184c3af887f00ee0ee411d820910fe1d7c04d804d0c260b5c00a8077077208ec0f380530486095c0e18ba115d22e3c5d68b1723fe0e143d889b527d1090e04d804d0c2621fc3af82d7002a01dc1dc823b03ce014c5ed961f05be18745d38ae9162e2e0c8ff8dc5070a4db49f4423b9db25bc203bc09b05ae013400a861d0c261d7c43f8053065208ec76c81592dae2eb428088a900ee090c12882df168a2ba45c18587081e05fc78f42f5985e1d32121c243022346cc0f18025203901de76c801505ea094478194bd03c6008408890130e9e002425480770bc50bd617a830d006a) (ReplayFast.packedGroup 6 0x5f2a797c0a32af25ffca7d4f1f860a009a78ac87720053c0e30884f90c093b964908cf903a61c3a718c0411c613b6ea1583749db300742ab854f19ce41dcbbc4eb7898e21bc9bf8d8103a2074c0e59059123624842ab85510bae144c03480129d5f1d640274ea7911e327c9214e978c322ed274ac311070e105c7978d869d23187c2f24e818dae297c64e8a0d19720ccc4664cb5832e23c465a4e75881e4a5272ec3b3300138de03981bf280e1c92711c3af2ff532ee3af8cbb13920c8c00a81589c433ccc9ef4c2b8c4630aa55cc87f11da2ae270fc61d252138769848ded14a506fe37981be9933187464c4e1ba9260df2707c5611809381e0df93930a720dc48ae4df58eae347a6f6c3a100221bac4898f57204234426f2c5d5284a031a6eec62310fe23bc7f14af98c362be2622c7611889376eb29916e9b9f18849fb4dbd9c524b726d9c4e90b7627f451685f51892021cb004d9d91c218742ed88d92f722352446c621116502fe441888d00a602fc0f290bb1a0d0a0e1418bc69af3072c67691bc9ad3065c1d684929acb21ac434945927a135462bd8d509abb16946e3883b272a354615c892c9a83131c3df82eb1e4a2a446e241cf8f7e073c84d463b8a5e526a001c5b5117218ec31c800301fe00ac2914d2b8f7e102c0e991ce9a4b0e644488c9f179133fe3ac96e727411f2663787c9252533b6435886f10e641a2673d0d90e161c240e5958a99a31cf49c447898f121e3440087ff2e3d332e18c8905120224c4ac797a898eb177c03a9103194e5434955967c9853187c2ef91032cf930162d785810d2618125eec619213d2f2e84985d2978b22fca704b878712455a5bdc0af16f52dfe0578e1a95f30c9457c4b7790e233fa55ec72d15792d9e1ca9280969f0e047ad4b478cca38da59ec3491f892cd67918c28946f20447d14109864228da081d30f00a50036084800c80f7040c006405780ae003201cc03900190026004807a8233002408c411b8012046a003c00702312cae1d097ba96334e6c94a4af18ca234924cac5b50cb2130c72648aba40204e44ca47518d0a0244847471d80e61f5c3e787a70dda042c185871d0ea22eb4a4e876511562e144e48af103861c9c25b8b7516b22d1432d96a3178d2bc6a4e855b96ea2c5c5ac8b450cb60c441c0855a915752743b288ab174623bc5ac8ae916d62bc432d8b7711952bc659a840f178e0e5c1118ac491572d645a38b9916ea2dac32d8b1715d22c1c2748a1f1a26366a3a8cb49293a3f1c5d38bad11962b2452a8dfd17051c763eb8bad0fae01cc185871d02161e9c5a48765153652744658ac514462d645ba8ae90a4a2e0a38ec10b0eca0c2c3eb87cf1936185c57a89aa8ae32fac683430b82161d943e7830b1536184c2ed97c322de14049009043294a1a54a78430b82161d943ed91eb0616187497e85df2fe204f48238070861701cc3eb87cf0f4e2eb45d38fc717062dd432a8efb159229546fe4161a40601c2085c1330fae01cca4e91eb023a1f3c3d38ba7175a2e645ba830b20462d6432d816111962b14511929300d22ba430d8623021505865ba8bad0cb62e645d3949d11962b145648a2314aa05845c192131bfa149433b909f15d105865d688cb1596245c5638e53174e2e6457f86a5212e2d140b0840f255e0e5417692810ae22014577954f08e90c2e3eb87cf00e61e9c185871b0bb6171c38e8ba68617171c3eb87cf174e220c03987a7061622cc38ec61d179a34e2185caff0fae1f3c5d3807306fe0ed41d7969f15d22d14038861d2f8904ce099847b0fae01cc8f587d90f9e1e9c1858b3d293a2eb45cc8b7515fe2c5c5ac865b06220e0c46590f117f10ea6034929286171f5c3e7847b08c601cc3d3830a826711ec23187d700e61f3c3d38133061702345788bac826704cc1d48b19086611ec8f587d70f4e23bc0ca871d0fb61f643e786ed29be3bc424890330616494416496730f4904ce1d48b19086611ec03987db23d61f643eb87cf0f4e1bb438d871d29be04cc0ca88ef04c222ac5954133a9be2d243a891db0266061c1f7931517d609e43cb80372dca13cc841475196920c2c92882c9006a00c41f687a50d3e3574bda908287531f3c00b843308f61f6c8f587d903220eec1d48751169e123c09e917d2bed2d3e47795f68ea30eeca6f848b04c20c2c1648899114a0fc43a89596875311ec1dd91eb0322005c58c84330fb61f643e78b8521a257dca6f83a909163c1418582c926292c6623d91eb0fb21f3c59e95f70f9e1f648f5847b167a118c03987d70f4e2c6259ec8ef0c3a2cae0ca90ae96332eb41e48af1a93a2e9c57f978d23ce2e0a23dc7d700e652743ed87cf0f4e2b9423d8ba722f22eb457f8b45072a2f1c5a78ac71ca64bf429e4ae5a93a2e9c5728bad293a2e645ba8aff162e2d148118b590cb60c44817843d255e10eca2480631006417a572cbad16ea2bfc58b8b4516b2196c1c092808d3b2b2c02d89172b2e05bc23a467f820a2e4a2b6c0750c42039a1d4c13f2b420392195c6cb11521b3a0b0ce831689042e7e395d28133125458c848e80e71f5c039869d175901ce376809902c21f6c0598a3b037e15b48f5887f0eae21f433f95f50656042c03986490bbe3a6c1d486a08d3b1bb404c8161016628ec0df87a7165e2eacb34938e837f221c83391690019))) (q (q (ReplayFast.packedGroup 6 0x2f84a8f8fd286af2e9c5d088010ffe2e3c36c855f15fe014c5d687ef0336587c1948b1717363f142f185db1706016c8ff86210b4a2ba4008838f018e253c4a9894d12a2297c64e8e5314022f3c5288dbf0e1623344658dc51f1614447e9812f043e468c1ab4b9b8abe2bfc029807d2b8a2e6c5974eef91060c8477e88832d7e45a4a4c9641021219349048037290239da39fc7570e7d39763ab90089c1f2d642da85d1144a28045748aff22f62e9a6aec6130c2e5742604c8110f3d067e72e819e82b30ecc8669729041223e4b5381590dd6381c34d49f593ea49fcba049f582263022488c41513ea4732388c9111aed120630988c50902440c99c44818c262204304860b0b1a4cec26884d322de0054a9f875718ae12042ef96dd25de009c47c90fd006e5b2c3884d23906220ec14682b91e1d13862d28ac71592394c52a883110760a3415c8f0f05de45c44d086811ab90bde036800105ed127e270849f233a02ec2874175818e032403281750d6d33362748fb498ef13443944b958caa2e52613c67b0ca6165c3574b5f804a1faca1449d78c364a44069473d8e4e1cac37886ef0fe21f9420e800d18ed1c4644087570dd64fe485882cb077e081c0ee825083c71cf447088ef00ee005430b88812676480402d914d03c612a426b8023004a5e1478e940d2cbe45bc87e90b116be1d7c3a293b1040e5b5cb0f8251256a275c1f88711165d2d7e99d81e30952480403b84d700465034b2f88810e7a238430b8ccd293a0f9e47787a083c701dc900933b05321cf447088ef0c2e2204a2e860b2afa304c3498695293a008c010813d006e52943fc84d726ca002c0f183e711660ecc3d0cbad168a2e3c5d38b5f15fd0f9e02d80151102229c1f38cdd040a09345748b2f2f9a0b3c3d0961f175a4d745a243e7a29a016c510876b186245243fd881d109e0fc41f3961f28162cba39ec0770c2e220439e945d0c161a546138cd1a94a3a6a613c73d28ba1a5480f8a7098274f54a0696ec94e301dc30b888126764804a4186d32b02301239ec61700ee3a6c39e901f1fc6520c777933a8e7b220430b88b11ff601dc53884b70952435c8219313004656042b0875f0e7a472424188dd2d5e59225cdcbad171e2c5c9fa8ba694e3185c2ed4711a8162eb22b7cb4515fe545c5cc424196b2036ea4e8bad171e2e64ae28b750dae196c6b540778c2e2204069807711c222c406d861711c2488c5c78aff03a22d64120909b14ce26cc8fd943e848323847ec40db91c2185c440920101b61b4c707933a80ef29c4069856f174e01dc3af82410e222c5c1888bad168a2e3c5cc840f07021eec4b78b9b178d25be30b888120be5272388c61711023f8c5ee86930e2109065d68b2f01a629c42b780770ebe0ef430b8881244225bc6918b171fc6028c74b8bdd18264f04349824119ee33441b99535184e50bca018e9995c62b12691cb2f2c162e9c1898b45171e2e6481083810f762e6e36b8ac524d22984571805b0e1212dca60456f91de0b1a03bca7101a61dac1928ba700ee45e45d68b45171e485457f40778c2e034c538876b0fce2eb45d38881168a2e3c57f840f03a22d7c03b949d2d5e1a342b797e92d5529c644097f9175a185c0698c9b11025fe445989c9174e2a6c5388b8f07922d1457f91b9081e074403b8f1b16f71bccb574a7186fe2e9c5979179175a25bc5cd93792805034e30b88811fee2dec4e48d230dd63a6427c8c7f14e22204bfc861711661bac78d9063293a3a6427c837f19363a6c069805b00ea59f434a950d006e4aac0ed87a71e765d6c1878e61175929c65bd88810c2e3fdc4e48d230dd63c6c5388d1ca0cf06d443e40d38c2e22040698608a0c7185c440868d199a034e069832a9a47220430b97f9193658d4691905f8d1a5e8a691cd2315ca1e9ca5a86ed230d348e98694b496f7220430b8ff7002e2dec47088ef114e304c03f80a30eae185c4408d232c6a52d482bd1030ae1348e3ab8bad00be52745a28aff16ea2d6420794450cb6233c878975c9827348c3044b7b8eae220430b8ff711620b1cae78b7b199a1824305953f0d264f0467b84fd0016304c369819301b6530482f872917e60aa446e90572c69417e3d38ca715c9415eb5a94b4982716bc2b1802517e52dee1638ba71102185c7fb87572b9e01fc4588b7b18c60dfc35280b7162e2eb45a28b9915fe5d74207827505da26dc4dd89b9087a10ec6678c1113ba1d1c2738475125a04949c64b7b9102185cb1a8b7b18254146330892496fb20145be50218f764e5a63fcd570b5d228e36b84c718fe228a6d3cda71fb5407e30b9096a01f1d7c67040b1962e220c5ed8b8f15fe2e8458b80b10eb62e44b2c8613075e403c5cc8ae916d613a41e7839b14ba299c62089b30e722a8c0f38b2f08965bba80cca5f2dd21c2280ac8eb0c3a22d2807cb172007188444183b52cb222cc3b38b451f2e2e3c194828315fd40062dd8685010e17ca3e4c65b0f913f8e444869523ed0b0e39c82c30e693f869b988ce9f93008c2d591c89f8b066cbd74f358cc23cd27d1c5bb17753c0e4428f029f3b1634bd04f998eba08243a64f7b985e336c3a64f6f8b76195483985f09ebf217c7b188269eb723c461792cd185e00dc17f885e9eaf0c6cb9a4f2f87623cba04ec8852b561814050809d19853d4627b84f9110a) (ReplayFast.packedGroup 6 0x2d14742819b0ff60b5c00a8ae902fe14f458b86e900a627da374cb6b10ea3f1c655453d90fe466480782090766356443d837505464ad2186cb83041a2dac5d385a51d0a1fec5ac830d00a62dd47e3978b246e346c5288b8f145e39547f7430d8a7a0cac1068e851f560c3447c86e90c4d14f65c1832b174208347428ba703360ca457f853d00a6280c7d5453d9f5a2dac5ba8fc72f1648dc5278a5313d6394c31c87790a79280e5a2887f29ea23e470e86e915d10cae1068e85174e066c3fd832908c60cac5018ba117062d6457f8b6b10021ffc5cd85a52d2e1bac7f794f5175a4e7426f8e3913fa293c56285111bfa1ad451180110d0249148ac4b9b9406066c742832b15fe21fc7d58b8f18ba215a501c32b1d0a21fc0cd83b9257e3eac742887f03360ee495f820d06563eb42318ba70ff60ca4375943927f22c5c5d08b8321922d645b58bad0c4e20043ff85a51c724e7405b8ac5145a293c51195e30d6a59b48ac432b9d0a21fc0cd8a4706560ee457492bf13ef2eb4b278ba7041a2dac742887f03361fec5e6855f1fde50e47f8926709be2c5c0f397671e2d0cae0cd8e8510fe291c1068ba70ff60cac3758fef0e96137c0f389f706fe0ebc5014b278e4e06c48194a0397062ba457f8b6b162e1694008808927d2280c28849f783363a1443f87fb148e0cac7f784df041a2e9c95f9267175a2e845c18ae915fe2dac40087ff0b4a00442888a0113fe294c5498f8b13ee3f4cbb38b74948f0eec446432b95d20cac57f449996d65e6c58b432b971e3a1443f819b093231741958b82893308341948b830656014c58b887506cf0c44409432b841a2e9c5d681d106522e845b588010ffe1b647258b9b1be10836742887f0e5a2e9c0cd820d06560d9c1bf83af07760ee45238b271ff6184c471848517422e3c5c18bad15d22bfcb0f88010ffe1b6480c8aa90b4a004424c89fd165e2dd428884df23612c9e523820d06ce0eec19583b9164d291e742820d06ce0eec0cd83af07720cac43f8c99171e2ba45ac8b1718da2bfa1b3c20d03360d9c477861711690d9e0cd8e8510fe325c10692bf1f560cae106819b06560eec868432b8ff6066c742820d06563fbc26f8c9b0dd621fc0dc8ba706ce325c1dc8b8315d22bfc2d280110a2227f464e8d4f2cd50d9e3fd819b1d0a08341958c9b0bce2e9c5d08b83175a43245748b5910021ffc2d28e39158a2b245118a551bfa1ad40a48927148e1494345432b90fe1bac3a588e3257e3fec7c6420d9d0a21fc5d3819b041a325c19593f921a2185c1b38053046a2dd45a28b5917062ba457f86511c390d9e742820d06564fe430b88f910990cae106819b1d0a21fc4598617192e3eac029861b0c2e2e9c0cd8ba1168a2ba45c78fc31705083662c820d17423a1443f819b0ff62e9c5748e151e76078c3758fef0e96227c63f9021187648041b394a502b60caa810c695213a524c10383be9e77066c742887f0ff63cec3758f8d0e953cee5d3819b174231641068ae91c2a185c57a8f3a9c2b2eb447c8ffb219238e470a933e98b31fec0cd8e85041a21fcbfc805317420dfc5d38b4515d22e0c62c8b8f1f871ea436c8c9515fe14045ac90231f6b01a49f14c5990fe08d43758fef15fe1d2c26f81e7002216944ebc51118b2379a106cba11d0a21fc0cd87fb03722e9c19283bd13ae014cbfc8b83168a2bfc64a8b8f0dd63fbc3a584f91f1a083401893fd10f9083634f803718760834a9e49d78c360ef474283290f42275c47c8c569f5f0ba43e18dc487cf59f40734157810e055a1abc3f929e5066e0cd8053174e089443f875f0eae0d5c1f393a91f5e408c7354fafa75223841af43e786ae2e845d382250eae2e3c36c87a90ebe2bfc0cd805316ea2e0c2d2872116b23ebc57483e716d634e4b25853d22a22a4a7d7c6212c9631f664a8b4487cf2e9c2d28aff10021ffc0088e4b03a20e6c5328a6714aa263411882e913ed0d5e5d382250eae2e3c3af8aff03360d5c1f3885780a6408c58b8ba10db22e9c3d4832910ad0f9e0cd8b1717422e9c1128757171e1b643d4875f15fe014c1948fc286af2c5c5d08ba7044a1d5c5c786d90f521d7c57f887f0336014c5ba832917061c845ac8fb50b4a2bfc3098e4b192a29945a28c53085a2ba48548011226d066e742875707ce066c1ab43e797420f9c5d649f78cf245c48cd44998022169432a8e39158a2b244ff8a550a22420491b8dfd093227dc27843e79d0a1d5c5c786d92c3e1d7c1948ba703362bfc1f38b75171e1b641948faf14ca31f48048b592046571432d85d0a0132c5c7e1c1e31f6b21d442b4faf9c962e9a79dc3290f4127de33e89f69d0b2e9c112d7b11731066e1128ba1174e5ec45cc8757171e1b643af8aff175a0ca47d5819b07cf3ebc9364225974e5ec45cc8757171e1d7c19482251e763a141f395ce9e772eb45d08ba7203e078c5ac93410cb630045ba8ac700fa3f0a742c643065245943d0422597422e9cbd88b990eae2e3c3af8aff175a3a145628a61079d066e5d38b8f17421b642af8aff00a62eb43f7819b2c3e0ca47e2933b0bc6176c5c18b6b00b618842d28ae900223cec7428df1158a2b1c564895113fe394c52a85111b8a37f411285ef018d3cee5d38ba110021ffc5c7855f15fe014c5d683cf173719a433585a514ca297c52a8a911f16)) (q (ReplayFast.packedGroup 6 0x7c4f881d715fe1d942808b6b08c221fc933920b22be178a0ebc5a50022371ca6784ca83532e845d3811502be2eb45c1819b171e5fb45ba855f15fe1eac6e381d7152505d65d08ba7022a057c5d687ab1706066c0ba8aff1b8e2a4c53081a91c962e3a0d4c32903362e9c08a815f175a2e843d5817515fe08345ac862117064fe40d4846111022daa106c3bb255e2d120d4c11516b218845d08ba702be2eb45c1832927f20dec3bc8b7482eb04540af8bad17062d645d082d717321b7c5d387ab08c23ad45b58a91110240647dc8b8e82bf2d645d0819b00a6057c5cc86df041a05d40d48afe82eb2e845cc86df00a6066c0ba8b990dbe2e9c2168b45173218845c18a691f662c5a106cba102be2e6436f805317062d645d3819b15d206a457f824302c60832121c19b174e014c5d086df15d206a457f8b752f7a2e0a0d4c05102eb2dac43a8fc71cd1058e574839b17322d645b58d392c962c5c6a48a73137e5d7499d807f22dd057e0298b7517062d645d08ba703360ca443f815f0ebe1d5c57f8b8f0b4a1ea40b188e31fea2ba4008824314f22a4c6199349106a147c28e82e305d20e6c72581d114ca299c4aa8c53131a05d4288822d00fe137c0d482cf16d634e430542cf810e020c5e1424395fe2e9c0ebca611c95058e5c18ba702be1d5c5c7875f15fe31f45d0415f80a62e0c5d08ba70336058c0eb88750a022bfc121815e83af2d145c18ba703ae140416b801516d63f1c57485a502fe32ac58b83b30a7a356416790b883af2e0c5d38aff03ae090e43f888d15d208365a2964706562a620ebcba703ae057e43f8c970c262bfc5a283bf23ae2e3c00b86eb0bb6227c0af80cf0bbd057e2698c3b0d3e057c2b6927c83af2c5c57f8b4510fe2dd45c18fc723ae2e3c375831116d62d1457f838905da3f6cb238a9503ce2a4c32b8653130e26e4517822b24ee0f340e281cd2865058e43f80530652238c62d8a47194a3fec58b8ae915fe2dac43a8fc70622256c4098a350dd626fc7ed81e7093104565d081d7022a090c1b380b5974202d45cc86df0b8e408c5c18ba703362d949098881046a2bfc0b18b45041a29a458b41638652317416e40b58b8e2e0cbc5902317422e9c0cd887f016a2e3c37587ed046a058c57f8ae91c3a2d144718c5d0e7e2d723f6cb830b8e5e2c5ba8b6b246e29445298a231ca6559c25b91bb1cb9058e37585c702c60c9439f8b631a391c8625b8e5c816b02d45c1436797062e9c9b88bac8487075c5c18ba1174e4dc4121411583ae171c04c81151742075c04c8b8f0db22e9c3d48b830e422dd204ccb830b8e2e9c19487570eca2e64b3d805f15fe408cbc588490b4a0b7410688e3058e0ebc57480110736360c0348a2514522f2c5008957136605bc28980c72a02026413084b700fe1fb458e8728841b22045c1978b15fe2e9c5a28af916562ba20ebc5c717422e9c0cd8329041a090c5d68b75204623841b38b450b0a075c63187570eca2e649b486df27522bfc574801107420bb459794ab07f201a4bfe969516d626bc4d886171ca6255441c80cb0b2a05bc36941d78b8e2e845d38329171e1ea436c8fb515d24ea458b831103ad16162e3902316ea2e840cd832912062dac42b8c630b0a21fc5cc94ab0dbe5ff22c2cc63165e0d9c4818b6b168a23845d08ba7065222bc615837f15d252ac4eb8b1722f22b7c044935f137a1b5436f89e9173217d426f8749160a16146c549d795d22e8c57f83f9144e012c9c882ed2d2a197432c84b9135e441ca09490391025fe242bcb6b17422e3c36c8ba70f52171c0cd950328a22e6443f8c2b00d22ba21b3c8e10b8e2e845d3819b06ce2e1464d8b6b2d2e2e3c3d489f712050d9e47085c717422e9c0cd9697171e1ea41b38b6b10ae1d7c481d4511731215e5c78aff10ae4ea473543678652220430b901f11622c5c1dc8366861b1b7c6858dff16d6407c58b420d97422e9c3d588c50b8e0ca4465865b16ea01f4b35419b861a0ca45d3820d174220043ff89d71406066c5a28b6b0f5657cc207831107022b1493489b900b649dc5e097ab1f5a2d64481899e833708341868a0306922e84742887f03361fec1948c9911de0c447d6887f03ae1bac7f78ca30e962c9c6d380352c05280e1868e8510fe066c58b8a03075e23bc4574a03861a275c5d08e85174e066c3fd8329168a2c5c46295f3158a2b1c5a2887f14061874446874515d21e846f68afe940721fc571943913922bfc6f68ae893af08341868e8510fe066c3fd8243175a21d461588e12ea200544fb89d7162e14f473586eb1fde3f6c593820f095234724fbd697163d275e1868b45041a2dac0cd8e8510fe2eb46158ae901122384457837f2ea22d64121887517420ca41888da303ae0fe4a6d8b2e8ef31eac77c432b874200440bf85a512aa314c065908100b636da186c32b1d0a21fc0cd8b4517060c343bc8aff13ee2234574801107422e9c57f820d0b4a2e84742887f03361fec64a8b8f0dd63fbc7ed84df03ce275a446c3b5111927de5d3877915fe0c345c1820d16d616941958b4517423a1443f819b0ff62c5c4fb8ae90c4222b447c8c9500a62e3c43a8fc70dd63fbc7ed84df164e3ff42f849f787122e9c1768b83041a2dac2d2817f0022022437480c900a6254c5d68e532c9e37123bcc30d170608345d385a50656) (ReplayFast.packedGroup 6 0x2ba4132861718ae017c4b78b752046196c1d4909715de2d121d4c0a1171e099430b8c5700be2dd444088b106fe20a404c810b17322d6408f8ae915fe00440698bad0dda2c5c0f8831100d249544c48dab165e070c03f85711f821ca21bdc88124dd099608f8829013202845c780d31f5a09945a2837b2ea60efc426437b96d62d64574882901321bb457f888306ce1d5c7ed8ded164e289425b8cae86cf2ba47d68b59175a017ca4e8b750cb62bba132cfad16d62d6408f8ae915fe20a404c80a1171e034c5d6826518b61d5c5cc805f09d22dd4186c65b075e220c1cd92551b0a2cbc50f8cb31a263a22132cfad023e2ba4414809901422e3c3768aff041a2e6443f87571fb6369c59382d12ce613fa106cb6b162e022427481f11b36235c51a8871137e126208fc829013202845c780d3002e188c03b95cf18ae047c1dd8a151161047e58b8aff168a0e244148b59175a017c5ba865b293a2e647d68b6b15ca40bc6b787c10f8601ac562892513722ddc16740d391c2406a050c82901321dcc57f80170d4a02845d688e1042e4bdc46c8b2f168a0fdc17681d1072a2a844d789a9199e30044898bcf1386276c9688d1104562ba49d4862300ee2c5c8bc8b6b1b7207a40f6846b00fe023c0b780e711fe242409e8965132e10a491f8287023e09941e840a18f76028406986bf10521bfc46287bb041a0284069830d16b22daca32865b16ea017c6ee87a0861b20a403b86be81a720a43dd820d118a1bfc06987a0854f12dc37f809910ee21fc4da8ad91731034e30e80a1165e1bfc4148aff212e5eb45538aa8814320a43dd820d01a62dac0508b5900fa6034a3240a181425eba069c6ff1052078c3dd882916b201f45ba865b01a6232a050c82901321eec10688c50dfe0a641538b5900fa408c06d84d928962dd443f970d0f3a196c40d9465006e39ac5b580a121f90a9e25b882901321eec10688c50dfe18740f18b6b04460a9c1868b990ed62db42748a5d1882389471187a0861b026413d980703c621fc37989b52d6e21f440d8b1704260f941ef9603006e075c3a7818f23b50a9e04c86ff03c62dac1118299096e3b443fd8d0f17321bcc40d87a3006e15943fc82a72d6e2c5c0eb88ef05d3063cc0a4223896e1bfc13c8ed10ff62074b31420d918a1bfc04c88691eee527403e973d2f5e078c25b829916d61c24b718a5d006e310413c8ed10ff62074a698b9883af2d145d38bad15fe2e3c3d081d10f7621a4503941e833702bc10b809882eb1e7c3d1858b0a75058e7ef949d042e2cba0afd52b07d9045603e949c816b0c444ce409983ae014c08a8ac514da29845d08ba702be2bfc7258b8f02ea02643ab80b481332e8408a8ac514c22e9c0af8aff1c962e3c0eb8ac71ca629b44d6819b17323df46a48b6b162e02645a2964717062384631861700ee2cbca558fe315d20fe46b68a7116b102660af8aff174e04545628a6d17422e646a48b171efa2dac0ba8a611c962e3c0eb8c5d085a407c04c816282bf088c0eb8115158a29845d08ba7171e2b8c9a0820d02bd088e0eb8053022a2b145368ba1174e1d9411a8b6b1efa2e6443f80b5816a075c02985852ea22d620ebc115158e394c5628a6d135a288c5d08ba703362eb43d582dd05d22dac1868b5915c63df45cc90d30dd61d5c0eb835f168a103c1b3956527f2188c574839704450d9e5d18411162e0c44696435f91de328a0ebc7570dd62dac57f8fdb03ae2c9c5c284b7195e2ba2186c2dd0c3a0ba45b58115158a29b45d08ba71efa2e6443f830d11de43e484b88b118ae329458b8d15171d0c361748b6b174e2e8408a8ac514da3df45cc82dd0c3a2eb43d58ac71ca628bc4dc89ad03362d140eb8aff0e8a2c5c188830d171e157c36c8960861b103c58b8e1106222bfc5cc887f16d64fe41bf8ff715d232a48c2808906aa10ec8ce81a325150ba616e8ba1174e2eb43d58115158e394c5628a6d03360ba40f18077002a0c341af836703ae2bfa1b3c6eb0eae2204240820303b2214434d435f85d20b741948ba1022a2b1403b8ae9033629b40f1830d168a0e5c5d6840f002a185c5d387ab158e29ec4dc8b990bb613748b78ed70ade096403f82df0eca5f0c2408b170de20764a7f976103810c3630b888111de328c62b8aff061a2e62174c2dd175a0454069cac505d22dd45ac8a2315c6034c1d48ae885d32d644d6805f00fa2cbca55840515c6034c3ab8c9b1a590b765d08ba7175a1eac08a8ac71ca6066c12142cfae022c5a121cba71b8e2e0a0ebcba71bc62d1205ac0b502bd05d643f888117323df45b5411583ae090c3f78bad17422e3c36c8ba70f5204545ac81750c3a0ca4af98b4522ca23bc6dd8fc5059e22c41dc900915fd0b3e0eb82430fde04545ac81750c3a2eb45d38ba12be62d144778dbb1f8a2dd48b28b1706222e3c36c819b065221fc4408b992ffa2daa121c1d7022a2d640ba820d91c23674bd78feb16f1075e08a8b5902ea075c470820d11064ea41af420d822a2d640ba861d03ae23846dd876518c6315c6ce936883af04545ac81750c3a2e845d38329175a57cc5a2916511de2c5c6dd8c5706225edc3b28b9915fe0b746a481f1070621d453985db137e06a6789916e82eb04545ac815f02ea06a437f8ae917422e9c5d687ab1706066c194966b1b9a3cdc465978d0cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x297c667805b26a9028685d8e3b0131016630980590bb501de57f801100122e0c5d380990b4a042c2888729140a070c6774059a10e016437f861300ee09dc04c4077a7f239f41df40598c26220402c94f10c1605a4668405995fe2ba458b838f0022002402c933b09be184c5c18ae9110212dc2878e9b140a280402d904312ae294c06380cb00fe05fc3048b450cee39f487a405989be184c5c18ae926763a6c25b8299208612a402d850f140a255c065817f168a39f404c86f32d5e5b7c987978c80132bfc0048ba700b2387c5cc80af175a23ac00b8dfb0ec22e3c0e8807716d613a40508ae92b9e2c5c1bd8e25168a29ac667941e81432e9c70f8b9916d613a46fd8761171e074400880a1016b12dcbd740a19d4644b203bcaff00122e9c02c8dfb0ec22e3c0e880af175a387c5cc861d11d62204458837f00ee2ba42ed8011096e337c89681f114ce2c5c4d9916515463f2459793652d7d01de02c888100122e9c70f8b991bf61d845c786d715fe074430e80af175a23ac7fa95cf168a2c5c20788232f122614535819d0a0a389202cc009174e23ac02c8cd300b22d640048ba7015e2eb44758b9900be2dd432d807701422e3c3b08dba814334345ac407780be408c0048ba7015e52745cc805911d62bfc4408c45171e571473581d10dae44b452e95cf016a2c5a02ccb5900121a9457f86170c462dac7d68ae900b22e6402f820d16ea2e9c0578bad0cb613a4008830d1b0a2d1450f8c6f2c0a31046d988710585016657f862315d2004430b8fad16d62d640048ba711d621fc3ad864300d20e6c375884d1fb62c9c25b8de501122c5c1ae887c80132bfc414809901422e3c37680d3023e23bc5a280091136185c30e8623114a2d64574822f1bda289402c40718c8a2dd202ccb6b1fb632bc25b8b268013047c4778b45105202640508b8f01a62eb43768aff0012002c03880770f4e042c3ec805910fe1d5c26a949d164e4abc3fd8e5880ef01c4004800b023e23bc414809901422e3c06986ed00ee01f4193827b268e1e7c0ba96730b163c7472e8f0b104901de0388829013202845c786ed00ee1d5c0dac5c91cb901dea558829013202845c780d32c162cbc0388b59175a047c4778b45081e2bfc1ca800903422e6402f8b752046196c94a8acf16ce34d46748ac500ee10dc21c806300d607345118a2f16d6312486d4071905202640508b8f01a62eb408f88ef168a103c57f839500120bb43768277021609940e18a57036206d419194ab2c6a01c4a798883114e396a191c1b5268e1e7c2c5882505b63c2c3548b9284ef2e3c3ab816127f10996004800b105202640508b8f0dda411439484d304ca09ec0ba426581422e3c41480990dda1ca4269811f0e4a229c44c8757208a002400588ef01a658d4191817504ee06dc1ba837902ce1172117c3671689002657f811f11de2d141768829013202845c780d3175a1bb420780090f4e042c3ed805910fe1d5c97e949d1a3a40cc76b84a90ff63532004c11f11de2d1457f839505da20a404c80a1171e034c5d686ed045e0024132846b08c22dd403e84812f5511ae414809901422e3c37680d3023e2bfc4778b4505da0e54117800904ca01dc5d6801708d6016c240949d205e5d2a240c07d03ca59f2235c46b293a177c03e446b881e0e541768b671ade10cc565891708ea05bc07780e7114e0ed4ad0922d0e4909965d688ef168a103cb0594ab04ca1c948228899114e2dd42308d6f0d3a34d2230c65b16b213441e8d67d0bbd09960e1871f29e627248bc4009905202845c7822f00ee2dac05b809901a62eb408f88ef168a103c57f839505da1bb400b86a5206639745f987291132229c5cc802105520a740e184e904ca2cbca559635181653cc4c289db086608ac23a81e702de0dd407790bb22060022132cb99168a2eb457f8d7f0f3e52745ba8e7f0ff62c5c13a8c2103e210f41e8873a845f20a404c80a1171e034c5d6811f11de2d142078aff072a0bb43768ae9045e2fcc39482a9053a070cb5e89851226333c60589df067e2cbc236830f1af508be5748829013202845c780d3175a047c4778b45081e1bb413283e509a25afc117857087cb2d6403e806916322dd2132c4b7105202640508b8f01a62eb408f88ef168a103c57f8395165e52ac1328b592ce601a48f990c116d60f7eaf28b7484cb12dc57f8011023e23bc414809901422e3c06984d100e21d5c44c97b7114e2e64b1a90bb1bb64ac45b5887500fe13a48d585f4823f20a404c80a1171e034c5d686ed15fe047c30e8c57173209945b584e907be220c84b95cf115a2d145108ae92f6e103c008949d16ea5afc59794ab0096176c25b850f13fa32746678f491d622f1c6ca973087bf02845c7811f0c3a315c5cc826516d613a441480990216034c5d686ed15fe005c3528b1703e208345748dbb06225edca4e8b7510ea5e7437086e306f62d14b1a82ed04ea10cc21e843b07a2139c39d8bc10ff624043ce879f1f7600e413984ab17e50f46207838314d629cc64e89bf122e35bc5bb84750cc20ea64b4818286f72c5c30e8a1506f5083658b8b6b041a21bc4398d5486f73fd46d88ae884cb02845c7811f0c3a315c414809900ee09941bd8b010bb645bca52920084cb18744408c57267613448b48dda823f20a404c80a1171e034c5d68b59023e) (ReplayFast.packedGroup 6 0x4547bb4103ad2e040c5c78d1b16e9073e5b58b83015e44545d6826d143e344cc0781a99732017cbc140a1968a01dc5ac805500122e0c0d48ba70142071ead28b98814300245c18077168a06a404c83b515fe071c5d682190142073a10cc7571141073e03b8b4503522bfc0048b8300aa2dac5d385a516b22e3cae28d1b1bc22dd4514807d13662a8459741c797062e9c2d28b4516b2231433288f9109a2e3cae287bb1e4a08620d4cb59110601540048b83015e2eb486480cf0eb6103c0758ac51daa4a54bd340eb80aa00245118ae32b8e1bac25b8b271fb5033e0578bad10522d645b58b9900be2dd496e87c9145901de1da8883002e0024310888d019e01dc0578761175a400cafb83211dfa03acb2286fb2d7d01de00480cf168a220c4468ff9170601545b58aff174e026447c85a505da231403b8b990ed62ccc27480bf0dda2dd47e392dd151e28c43fd8a010f3e142c52b80ef896e43ea03bc0990de601da067cff9001223b404c80cf0de60162067cff911da220c446876b1ff223b404c86ed00ef002402cd6bf2bed015602a861b00b22d6403b83251f6501de58b801700aa01645ac861b00122bfc0678bad015e10b45d38099168a0bb43b980ef173206745c78e8f04b64f1403b419d83e20e0c0e888230e6104ce5a28b2f07f23f92077caff085a2d140578ba705da026458b83110706186c004827703a203bc597917906ad03be379842d0c3622047c396af22ce13dca788d33192605a44538f6d1ae603bc97480750fb9033e02a805916b22bfc58b83830c3622040048b83118a033c0998b450776291c7ae93f90fce2e9c04c8b8f0f762aa459788212d5e2dd427b8a1129e234cc3fd816915623e6a099c0092bee033c02a81330dd61cfcb574133881e118c4628b170c362e3c0eb8e6f0eb62b1450d8da916f62e82067c05500b22d6457f8b170706186c0048b99011a033c5c791b9174e074436b88231eba26145358b45033a389420785052f11033e00488c500aa01645ac95f715fe2e640f883831102179c0d481c7168a04ccb44933b1d36033c8b741c796b2186c4408f5d20ae02620d4c329293a0c2c37685711d7a4112099c311205e35bc02d8ac5298226e40d4405980aa22040048aff0b8e01645d690c902661bfc0e38b4515f22c5c0e7807d204652741178b99071240bc6b7840f06221fdc0358ac5038a073451189ad133e3b9c3709692845f01642e381cf00fa52740e38b4515fe220402a800915f22c5c1c4813321922eb43ab86eb0e7e30dc0e1840f06221fda0e7c1c7168a2bfc44080550012171c57c8b170712016409990c9175a2cbc6568ac513723ab43ab86eb0e7e54e461b41c78266015430d83bb27f2171c16388ed0132042c376800900be434444095f70ae2459c3a193c109525ad45f9413395fe2e3c2e3800900b243240998b9900be1b5c811921082672bfc2e3800900b24324ae28b8f175a01541928b1702662dd4811949d17f628945118c01158a49948df838318f104ce03e8b2f1d3238b202cc5c700122e0c02c80a185665e2a02cc0550012171c05780990c36016412d875700be01de12d87570dda1f5c057888111bd016600485c72b8a01642e882b3204501660578ba700122e0c02a8b8f1102186c5128c6f1402293c7278dfd09be19dc302405580122e0c57f8ae900b22d6402a8077015e040c4718ba701322dd4bc5901b0b4a2e3cae28bfb18e2420203bc0590012028458b831119b22d64574806915fe0e3c8648bad1706047c03e807716ea52744f385250386288c1378ac511961e9c83f885a823f2cbcb05811e80ef026402c800901422c5c1888cd921922e0c574888100fa15c45ba873f1c1e12dc04c86ed15fe2e9c58b838f002200245c18b99026607c439480770386137c1168cc7131601fc52a94a92bd5028602c8009219201545ac8aff0142571488a80990dda2eb4574839b00d25afc597960b2956047e2028d348143016400490c9175a01545ac8aff15d2004444080a1129e0ebc1cd8069018e175c03f8a2319662b149b540a198de01a42eb405580b200245748aff168a01540048aff07422e0c0bf8b59002202844a78069019501565748b4507422e0c0bf8b59002222045d380990b4a047c02a8b8f2b8a4f4c84089fd140a27fc52f8c6f12ae263448b8a93039e437c06980cb2c1a379c68889e12c8e00ec16081c70af642da08fc2ed17062eb48648b2b122a2e643dd8b8f0eae3872050c0af175a2d6463792c480b32bfc574801100122e0c440861300b20284b6494f100fe02ac33b811f168a05fc1d080d3129e254c4a88c9d199e28045288175015e2eb4117903d0d622e64335933b1d3612dc02d92c7081e0d1ca5c9106845f02bc5d693b50eb61514194858682eb2e0c6808ba6823f53c433b86132d9202ac2e380091706220480383af2cb2238c64b8ba701322eb42d2811f2a3a4fe43798c31171e5afc91987bb2c165e34678411f80122e0c5d385a5013219dc2f3876b0dda5a24b5f91ad165d028602c86130b8e2bfc574801100122e0c44085e709be4cec25b84a9014245bc03f850f13fa281464e895701a62d1480383af2cb2238c64b8099175a1dac2b8968926d5034e0bf83a10191028602c933b095242ec25b84df0c262bfc5748011014239f45108f4f171e074428789fd1d36)) (q (ReplayFast.packedGroup 6 0x344c0d48ab90205016657f807715d20e6c008800900aa2dac02c832901322e840578bad010e2e3c7cb81d1079e29745328a67179e25544c689b304620b7c07588ed016202241888bff01920cfc219903a810f016404c80af06522bfc03b8ae9073600440048b8300aa2dac3b0808702161e9c3f880eb222a2c5c0998089137a25544f480c9018e40440b7805b16ea4d14afb40eb975a2bfc1cd801117062d140bf840f178e2b145648acb12a2295448b856b2a5e296c15b808d01d5021e02c80990ec202bc5d68ba106522bfc03b8ae9073600440048b8300aa2dac4c289831316244c64e8bcf12aa29544ef8133222a2d140bf840f178e034c79b856b2a5e296c3db87b9010e0adc497410b80b202643b080af175a2e841948aff00ee2ba41cd801100122e0c02a8b6b02162b2c5398a0503ae2e6443f86eb229e39747ed907f096e13440f381b1038614340ef8229050e0a8c80e8ec311da4ed479b8b4502822f1c170941683af02643b08ba100222dac2748d0b041a144428787fb222a165425b8b4510c23a8416f95a28217016404c8761015e2eb457f807715d20e6c0088009170601545b58957137e245c0999115168a05fc207810b2a5e296c15b808d226a03aa099caff00ee2ba41cd805516d62c5c6d8808906222e641aa887f0dd616b2085c9fb188226cc02c8099015e2eb457f807715d20e6c085887f1cba41fc0e18c4324162cba085c91712ae02640578bad17422bfc03b8ae9002200245c1805516d62e641068d0b2b0a023488a880701d62d1202ccaff00ee2ba41cd801100122e0c0858059175a02bc98787d7174e2d140eb817f140a255c4c689170196344419e902480b3042c3768aff00ee2ba41cd801100aa002409987a703ae28144c6822d17320164106422d90fe1d5c7ed872503ce4e620ebc07715d200245c1805516d62bfc1168ba70b4a3e140eb9080845b2bfc03b8ae90022015412d8b6a826723140858aff00ee2ba4008800900aa2dac0998c53045a096e0ae9727096e143a116cb83174e16945e68f85210201cc0ebc721173104ce462810b0dda01545b5800917062a644d88133174e2f346e380730ff64984822413382161bb457f807715d20e6c02a87cf04de070c52b8c43165e1e7c4088b992d7e0832085caff00ee2ba41cd801100aa2dac0048b8f03a2042c5d681331052075c532898b13624b44118822d25ae079c12d8d17173221fc3ad917484b70ad43e287c7124a24a44d382f3081e461494f890483af27a402a8b6b15fe002403b8ae9171e0744085813302ba075c7e388750be1075e57f807715d201545b58009171e0744085813303ae2e641068eef2bed075e57f81d100ee2ba41cd801100aa002443f86f30eb621f48ba830f03ce08b44c18bcf09320c84afb415d89be13a46f98b9882672eb41cd801117062e9c2d287bb15522f34597813318a63e142898511173212dc26f86f31512353a099c7bb03a20e6c5328ac9153226c4968870b20ee3ebc8ca88710dba1314492834300ba2412085cb83015e4c3c5d38b451a220cac4c540eb881e034c7b880870112274a03bc00915fe01dc58b80eb0c420e0c08580af175a57dc09986ff03a239bc5628f5d168a103ca0f8da9135e2e8460092e70f4e075c0ae886920965e220ebd78d03ca177c2ed967d2d66135a099c00900ee2c5c0758aff0706042c05795f7175a0c443108b8f0ec2373c5a2840f02660ca40eb81b50dde1bc41e841d7aeb21fc20dacbad0e4a1c8c0e184d109a61fdcbc695772eb259040cec1db004d04ce075810b171e1d846e78b4500ee2c5c57f8055015e2eb43108b6b04ee1bb43e7826f1732070c52b81f109d206d4a0f410b801201dc58b80eb15fe0e0c310805517062dac5d380990b4a042c5a282ed03ae2e6409981f109d206745c786ed04ca11ec5d6825b04ea1ca4822843b096e3f1c96a850a84cb2e3c376877300122e0c7c38e8f04b6437487d889909a215c212dcaff168a0bb40e18a5704561e7c4c387fb1526591a0ebc10b0132002403b8b1701d6188443f86f304ee1bfc0eb808d165e5ab4117c5df0bb601d410cc7dd17d9042e04c8ba7001201dc075862100aa2dac9878bad2bee0f240858b8f2bb61eec5e686f31a8a176a085c07701d6171c5d38099261e2eb40048b1715fe0e0c02a95f7079208bc12d83bb062218845b593f91732042c0f884e90dda15c4268821884b721fc44c8583237108be04c800900ee2c5c0758aff0706015498795f707922eb45c18ba70b4a0c443108b6b1b763fd443b887f173246e408581f109d2086425b92270a165d5c5ba42198bc21ca402d81c314ae0d0c0dac79f14de26ba075cb5900aa01dc0048b8316d606d45a280eb174e02642d280a1038e08645c78d1b05662dd20e7cde1143e28946378bcf1402293c6e48e4f0bde37f20e3cb83174e02847d68b59175a432447c81150c6e2e22075c05500122e0c05780cf0eb62eb4864887f01d604549a141b580aa00245c1810311da603c06741039f5a2d645b58b83174e02642d28103175a432408a8b890dda02843ab939d149e37f47e3807d00e606d2050c1c716b101de02a8009170601dc5ac80a1039e2e9c11781c6839f23b40e7422f9f5a2d645b58b83174e02642d286f302062eb4864811517121d5c9ce8a4f1bfa3f1c03e8e36822b) (ReplayFast.packedGroup 6 0x24745f0866b1e6e0b1c55743258386004457f81dd03b2009c1cf8c4325fe5c8c5979591162d0c8e1148bab00260874afb92ff2eca2c5a179cbab171e1bb45d687c30f821e9c17988c92f1a07943918729009e070c0df831da5fe2c5a179cb831756223c55a8a55156628044898aad193a16945c786ed175a118c55786b502de052416388cf07ee049c492890b13de25ac0c0831d16b21c8c39481c305e62bfc0088fb10a2215dc5a5431d971e171c26587230e52004457f82f3848e1f52163c6770dda2eb47bb949d29ee411415481db1afd03765d68bab170603745ba828f921e3bea06ecb8f01ba0a3c1638bad17562e9c5c196b10b4a38f455786ed111e09843918ab3156a013c7578e5314aa1cb457f8243272a1ad4171814927bd0a3e03996b084c3223c632883a81bb2e3c86482c72f1a176c2f18bad170619a4335866511e608a42318bab174e16944478aad156632747298a011b8a090c15c87fb063a0bcc01283232c2623341fb828f1e1e249410e89ef0996004457480e101ba0982191c0732f210bce5d38bab175a2e3c2ed888f1566394c6e285a50bc619a43358665064601cc0f282f286470b7c5d5888f156628045568c9d171e2eb418696131d5e233457f83f7051e24944f784cb00222ba407080dd09290c3639191fd0fe90b1e479822917562e9c5c184b7058e5e34864922709a2134c2d2888f1566394c50082430a160c3418ec6eb0dda0892186c57909be1fec5d6888f1566394c6e282b91556344c5e78aad193a19a4335846305e6584c11288cd0e9a1d2414781e7110e22147878921162e2dac1c8892d0bda495a179cbad111e2acc7298dc505be2ad452a8aad193a01cc822879f257206cc14e8a09004e4c04b9186490cee34040b79345027e582c77042c7896e2eb45d59629158a232c43582c71c9a2d62163cbad174e2eac1149629158a232cae486ed17063bec5ba807311a20fdc7bb8a9309a2134c5f594c91e16113c5578243006e19dc3fd977129ed08a61148bad168a2e9c1638b8f05e61e9c3e087c32c9e1bb45d58b83111e2ab46678c9d175a0e64207830d0386310c1a3833f1c223cf4a0a8b2f00b60c5c58b8925219219944a0806d0bbe4ee405b862a861b2eac4478aad193a2eb4207904502650bce1638b8f17562e0c1148ba7111e2ab464e8bad168a3bec5ba973b081e57cc5e38ebf1742070c376807320890b1e5d58b8304522e9c4478aab1a262acc5008e53155a333c64e8bad168a1bfc3dd8dc504860b1c25b95c509761314179886910d621b4abf82eb0f7655742d28399081e2f4c8fa81cb0cd6016c49089250bca23fc48f918500762ba400986150a222dac2bc85f30d024c62179cbab04522e9c4478aad193a2eb45e48b44858f1eec4478aad193a297cc0c8708856719f457842758dba099618e899c845323ec5c182292bee2eacb9d94ab04ca2d645978b45174e224c5568ccf1b1e070c13a901b171e1dcc1fc834100b62adc48b908d156628047298a5f0bc6169425b850b11aa1e9c5b691e11b8e0b942bc93de84eb2e841148b8311f657dc5d5973b295609945ac8b2f168a0fe45d38275171e4c8425b957084eb2e8410e86ff2ada2dd413a86eb0eb2350c39284b70f4e329c08e85a523c222448f182e505d62adc66087ff122e423435b93190ca6258a13acba107f22e641128d2f29ce2ab455985c30b82333c7298c1128fe57bc94f88fc84df25e40ea4265843a2cbc5a283f917562e9c449924f155a2acc5748ccf1ca630446c7834100c609945c7826f173209d480d8ba1044a539ca3f90591b8509d60d18bdf1d1e2352137cb2f168a0fe45568ccf0682018c0e18ab7122e42345558bcf1566394c2e386eb0eb2406c392963317421e9c159826f0dce068c7a18b3d1f5a3cbc58b426f979e09d413742b3956e245c66082e5253a10dc400825f126909d648090d51b8109be396821d12fa2f040fd859d0ffe2cf441b8b1705be0ec4104824e84cb2d145978bab11262ab4667908b1b1e297c5d38d2b0396130412d8663124248947ec870884b731bc9648f24845323ec1148f87174108a65c188fb04b62eac11494db171d098e43d830f181908a65a28ba70db21ea41cc8891264237445568ab3156a2adc25b8ccf14ee394c48b822923f60d0402d85e326522d62114c1cb03a61b643d483c910da0c3c1888317066e0ccc1318229192212fc2a38801121256fc3c642638db21ea41e4817d08de11d4098843305ca03c40a683f5089209644ea87890f0e15d4017425b87922d145d58ba729b62e3c7c388d511b22e843d383f717de1b642a185652e763744448932103a6072c5568ab5199e29dc52a820d16b255c443683170452195c0be8b7508b608b633b8d0084531b644948925132e241424d93490f1a2004131420d8cce173c8c184c083af242c492895f120a126c9314133a93a5e34b46412b827a129c29c967481d7221c051837d042203ac01b410b910e56c4323837681d718647f140c9824e04ac06540b183b2077401397230c91021ea4e807d2c1501de5b7865b16a1015602a97ec80b3017cbc540559eea2b12029c0af01322e9c6fa80a080132bfc03b8ae9002200245c18055073601645ac8fad0c8601a40438b4502fe2f2cbc590c900fa017c6fa8052810f3eb45ac8b6b17065a5c5d689c1143e))) (q (q (ReplayFast.packedGroup 6 0x327445d88cf025a3a2c03b81ad0b96010422e845b00d9117664e88bb080a233ca0185571286242c8df8b8e835b333c1898405068a327445d88cf025a500c2ab8e8b00ee28340d6839f00ba2e2c1d7d2252de906b61898c9d28063e5c3b98ccf080a0d140d68b8e85ef4a5403641ad993a22ec20288cf025a500c2ab89c5062646fc8de890b1252257c4a1899705ee5ccc32d81ac87432e9c1c1c077138a333c64e88bb080a0c4ca0188cf1e4237342ab83a10b8e0ebc33083831d160d1448589291286265c17b845b873e2eaa1c1c3af138a327420280771e4222ec6e688cf2806155c3308929132e117407e863312f2242c4a183a10b8e333c1898a0d070608745d5832b22120d0444884a306f6315417b43af8742171c64e88bb080a233ca0185571b9a333c20383af043a0e7404691410d4a448a1d7c407075e3274a0187bb117610144678dcd1e42271422d446b8dda4112203c07717550e8603b8bab0742101c5ac445b88b6048cac4845d034a4a0c4c9445b993a500c3dd88bb080a233c2ab8dcd1e422714189890b125205644af8979132e28340ea845d0092116a203c3af193a500c3dd88bb080a233c2ab8dcd1e42271466783132486101c4948959131e25e422e81ad06820e740ea800108b70694b9b41ad993a22ec9218405119e500c4e283130b96018c5068101029a06b21d7cc9d117610144628829119e500c2ab87a71b9a3c844e28ccf06260f24745834506fe0e741cf812d15fe242c494892512be250c4cb82f70b96018c50681ad086659ac5ba966903ca42ec76692bd173106b6b08956b075e06b21d0cc9d080a0e821ddcc9d1176101446786612806155c4e283130776116a230d11b2c21117645d840506260f54ac482bd2235116e0ac8a0c876b327445d84052806233c33083b52b7911664a58a0c876b155c4e288bb080a0c4c1da83bb14190ed645d86e70f720ed2224c76326a110b63b183070756095a1dac9c520921dec1da43bb8c66414c0d29588876b03dc1eb4159852a546c1c14077876a056403b8c9d080a23145c78009280604cc3dd8ba70ece37ea1dac159193a10145ba83a1a52a2d621afc76705bb2bd445a415980ee327400482dd0ebe0564b2a835f08b22e3a1afc009009a21fc9d8875f102215147ce803722b64d3c29c945682b3002416e875f10fe333c202831302b20e8216ec0770792017c0ac85db05325b3a0acc077171e333c64e84590c422ba430e8b830b8e34e41da800880ef333c4628077077600248978d5d16d6056402f861d0c422e0c574835f05ba0ed61ff85e9162e310c28b81c307222d121afc05f0c422ba40048765080a1c7437690450e460ed40e18b17070a3a2a0acc3bb00ee44bc6ae8b6b00121d946678c9d080a231418983c910fe1bac1af861d0c422e0c00a8ae902b22c5c28b8385168a310c5ed81c32cd601cc392415990fe00241ff815886bf00245ac90c90c460d7c69643bf89a640721ddc077080a327463788c516ea04cc30e86170c462d6432d8b06876b1344b4c407780ee5f0c0044077999e327445d8405118a0c4c1da83bb1b7622cc1bf9403119e310c1a087a70386016c39286eb0dda177c02f807716921eac4758ba687771d9400443b5999e327445d8405118a0c4c43b8009162e1d946dd9403119e1e9c39281c3068a507c02d8b450bbe23bc86443af805204021d0c8b30bbe0dfc78343958de630221c8d2eb0ece0ee4183862117c90e3e3ae935087131bcc65d43838e0644621bdc49d21490d9e4478aad18de43a4726966d241d0d76bbe80368287050c004411f975a02c403e811e86af0264b40432b80122bfc1ce8baa86530cd459443258226300a191c75d009d0bce2ce867b0d5d020e5b980832759090e7ef8b2e82e32434525868a82932e9c1148b830292169400c8bab174e223c5568a5f0e1212dc3858ab514aa2acc729846304c220c415c81710252195c33386b316ea2d6433b85db2c6e074430a82ef16d626843408d5082e3223c5598e531062098415c8019156a295423186b50d5e05c49ca82f282932e9c5d5888f155a297c3848ab514aa2acc729822908c62e0c121801d0aa6153483d8e2b0d6a09849ca814905720bce01789a724520bba121cbab174e223c5568a5f0e162acc729822908c62e0c0e885a51a4502c65d38229016256d455a8a551566394c5568ccf193a297c5d687bb1756118c5c185a504860bcc191957f245236fc69143238f76371415c88690dae1b646b88dcd0cd224844858f0f150648944b581d1101e5a84015939503023402179c4170cd62342163c73517310376226970d0a625d8a061cc6f193a490c435966c81632eac5c18ba7111e2acc50085a5045223cc06e8bad2c9e0bcc25b85130a162ad452a8c11155a333c6378b8f0dda1f0c3e087a708c60b1c4648aaf0d6a19dc2bb8149024e2484492890b125a25dc4b581810022030c0608aff0bae2d6426884d301623f1c19187250eb22e640f984e303aa5a8447f4323999e327437681c326d60d0c18893b9162d02c637680b120890b1e5d3822911e603745d6964f05e612dc5d5888f155a32745c786ed0f4e04cc82282c716b2432446388ce858f070c5d680dd2c9e2e0c5d38bab111e2ab464e8133171e08a447982f3156628042d284b70a26333c3e187c10f4e134426983250646) (ReplayFast.packedGroup 6 0x8740e18167168a05fc3c58da11b3215ac19e961b08ea10ec21e802f1782269c5f082f10b3e4cc4984416789d22ba41c28311170600241c88ba70132059c2d2930f0a162eb425b834107ee101459781c70bc64534144c64d13ea14e45f541c797062dd4bc6923682472c5c0e385c7024634e20e3cb1715d20e1402f89e68247179c5cc8ae9070a00241dc8311170613a4313814d135227ec1a1833f07ee059c47683070c96048c246416780b62e0c5d385a51b6e142a0a6c4e901120e145e78d1327d2366c8ce8ccd0bf25be208fc1150c422ba458b83850622171c69c8613170623143b286ff168a103c28b961b1c5e2cbc21e811f11f20264901807308d65ca40e18b99029a0cfa08fcae9162e2d147178517165e103c1c28311118a047c5cc814d0e8e384402d81c30bc60e1c2689577021a59043788c38829b13a41c289a913622f3c68989551f4201743c5411f918a21fc375920b1cba5c9c39387a72c26070c0564115970623143b28b59022a43240a68b170622047c5b5862702062d140e3840f1ade0e040678ac50fee1bac51181c3218e3782081cb830206050c067411f962e0c4446290c9022a2d645c1876511022a6c5748acd00d20e145ed8099023e1bb45ba89e72526070c5118725158a1e9c087414d918a43245ac8b830eca0ecc0a690d130022ba402f80692046174c54e8a23222a2b1404c89ed26d505365d188831706053447c80cf0dd62ecca1c9699095e20fc2548e32829b4454081412385b654da024d7550fe101062028313199e0124195808d0682016c0208d9521162edc574404180ee2eac024808d0d4a333c202831306560d040208aff038a41acb6d8383193a22eca0188cf0aae242c9928a3f076a19c403182f6809301dc5d5821d024601240b3973b06890126091821d0082271464e88bb080a0c4c1e48b831576500c46782950aae242c0ac895f141a05340248001034a4cba0b3c383174e0c1c0918077175601044e288bb062623c40b3839f2cd22ba422e899108660a2cb08956b064606941448b7501fa11620b3c04103860e0c5d382af171e1d8c2028077199e0c4c1a08167002a2ba42168b1700d22d6402d840682cf0e0c5d382af171e1d8c20280410386333c189834100b623c41838123043a27146378197076e32d4145824f0866336cb088167034a0a2407481d50c3e18644bc8b591f5a3b9c49442af880a22ec02081c300ee2eac1c18ba7199e0c4c1a082af007a23c4183812303a6072c22c82bd15d20edc65a828b049e10cc4c881e717a22c5a15ec313117601dc0208383174e048c0e58ccf080a0d04157803d03a611640e18bab11e20c1c05b8069002a2d6444a825704a22aac1d581e7179e2c5c9f483510742021421f8b6b0c222c0422d42af999e1014189834102460e0c5d38077175601044e288bb07aa56242198259034a0af41448cb515d246140348b59077611640ca818f086632d418381c3002a095c12883ab09062c5c22083a116d6184422d8b8f2a1a1fc4157445b83ce22545598aab18222f3c9f4807f08b62e6410390b12b55116eb188ce288b3087452f83230ec61d7422c8b748777333c1a08cb515d201a45ac918500b623c4183821d14be124c1d58b1707762dd420387630eba11665c78b991ef23d246df8bd4880f0c1c5d5920107422daa1ddc8f1060e2eac19181ad07760e845b5868d0c2252121d0cae90112070c00a825103ce0e821ddcae911e20c1c0e19351002a09440f393270d221b343088b6b01120e8689393e882470e0c5d38077175627146678c9d1176101418988cf1fce048c8a08b8307aa0e7cb9d966908661174574414d993a22ec20288cf00822714b08956b034a18cc024c041193a500c14a88bb080a233c2ab8929132e24944bb890b12be271418981d51b525ccc02481010052053423043878f9e11aa1a2c8bb0626010464e8405119e500c2ab8159141a0a543528ccf0682172c8918041193a500c14a88bb080a233c2ab83bb20a10bde33685cb08b22492145c197035b16a47b188651eca2102020cccf062610141a28e8b0706271464e88bb2806233c2ab812d035a1bfc020828b12164c944af8943080e0e7c506877b07a60f5c0a6803d05ee0402145c0771756333c1898405193a22ec46789c51c4e0a2c771866508660e84745839d1b1e2bfc1c38ae90866554422e8b44870f0e7457f838708f50a2e6678313080a0d1445d89c5193a500c14583d7007a03c4713814d08661ee402081ad119e04b43d383a100b63a2c46283c9080e0e746c78387073e283457f806d0daa24f44ac81010c5e2aec22d847b96122c0c65a970a88b7116c56b8b311692117618388f11ad1116e3b183c90e4a1c8c0ec84d1217659d4b2280a515b62b8456a94d111e24c0a020c1ad199e0c4c2028345193a22ec467812d2806155c3d383a100b63a2c1c18077138a0f242e5804108b61ee41458e2707ae05340788633020225744ac8941147a01b433880b7073e0e141cd86a5173a2d545b88b1315f61bb451d910b08d642ec43e864903b218ac301967488b701042e586ff025a155c3d3805b06fe242c99289430ee601b405b839f070a0e5c1cd8b5516262d0457d83070ec6178c2ef84d109a642ec00a8cff1cc6095c7af81dd03b223c40138fbf0c565c8cb299674835b333c1898405068a)) (q (ReplayFast.packedGroup 6 0x2dd443a8fc702064b74733817702fe28c440288031bd501560298ba7175a1eec5cc86d700a22dac02c804d1706176c25b870914ca314c7284051973201640298099174e01345c180090a0201443b28bad171e1eec36b80550bb6271c85687fb1b9501560298ba71706002402c85010b4a1d945c786d700a22eb43dd888101321dcc026821d16ea5e34a4e97ed00aa28446b59019157e201440184c50976293c54889e51b8a01f42319309189a5f4203ec28d1a460bbc4d084db125a148c07a867d0c7901660298ba7009a2e0c004821d16b201dc5ba978b00b2408c1de80a1173201f44408ff7171e02fc63d95c5168a16945fd8d671a82525205fc053174e0284026800900b201f44408ff700ee090203ec07d0143002402c83bd009a49d202ccb830012013403b978b15d201647e380a10e8a2462050cae900b201f65c1805301422e9a03bc05f0ebe595202ccb830012220403e875f00b201da03ec881009a002457a88b280ef014c5d3804d170600243b2875f171e017c5718b7514a22b1499f97ed077231ec5d64053809a2e0c00480af25d61d9c0298b592caa43248118a9d00a601340048767015e43240438af525d62d145d68d6f21a22b14511804d00121d9c0298af5015e2eb45c1826d27f2033a029c009009a4bac5a280af175a1d9c0299613174201dc16b8a9b077a2e645b597d110ee220c58b84e9081e0e04188807d0bb6177c25b96bb00b62af49348b8f0f4e06d203ecb6b17062dd47e38f6e80ef01340298def00122ba41ff8b17062202bc5d6804d25d62d142078397170605fc0298ba12c2620a410e8b752f1a01f403b81331fc21fdc0328ac9159610ec21e891708ea36642f082f10d6e12dc4d089a3125a2f842cb87b70ab1014e029807d009a177a03ec0af2f1a5274004804d25d62d145d6805b00ee0ef4be8902f11062c5a03bc0af2f1a5274004804d25d62d145d68ae907fe40bc58b4053801201349758b451706177c02d8053165e5b3c298853900ee2ba40bf800907fe2d3c58b4077a5d602bcbac967d08563d04013830304e1014e02685df00124bac057805315d20ef4bac97d11e8221dc43c81e5257242ccb3e803704f6044ca4083f480a73bbc58b804d0bbe016c00492eb168a02bc5d68b830716014c4408b6b0f16253c66793ba80a72c5c004804d25d62d141c580b700b602bc5d68b8322ce4534a4c840f0c9a1d1c29c8ccf2d5a276c9be8e76809b2e0c00480530b8e188469c8ae900ee21fc3af80bf168a01f405783ff175a2c5c08f85171c5e2cbc0268ecb293245d40ae867703ce3c5a03ecb8300a6188457480bf168a05fc03b887f0b8e34e43098009174e02642d286f300fa22a41d98b170dd204545d6811f0a2e351459785e32d5a14e48af41159f0e392203ec07710fe002404c93b100a62e0c5d385a50c422ba405f8b45072e05fc3af80150b8e34e430997292172543c47c8b1703ce022437493e92c7a26f43ef94f714aa01f205fc0bf05be01dc43f800907721d7c95f8bad00a6050c5d38621002a2ba42e38d390c262e0c08a8b8f04761eec6e281e704122a4c58b89b901120c441c28354822b02fc03b8053028602643798009174e21fc1dc875f257e171c69c8613022a397439284d10466404a08ac7a700e62f3205fc07700a6050c04c86f310fe00241dc875f257e2eb45d38621002a2ba42e38d390c26356412b8255162e070c0f3808906220e141aa89b7137a333c0208a5506862cbc0e3805b0bc6482c6a2407780a6188400a8009017e0ee403b88ed060e322c32582d92a6d01de0298621024602fc0298099261e2eb45cc8ba7170616942e38d3909d2002403b8b8f0eca0c2c3768723096e142cb5f89fd022301045974077817e014c04c930f175a2e645d384630b8e34e42748b83001208743dd8bcd1dde2cbc03b940313fa2b14a388a6109c232e205fcb9900a6188457485c71a72184c5c18009168a05fc091834907fe2e9c04c81031dde2cbc05f8bad11f22da45d18b8e817f0024029862115d2048c1ff80990c26171c69c8b9917062d140bf81031dde2cbc05f8b8f022219dcb2b963682231b5c5a283f9174e0e5c5c1817f09d205d45288a5914c226b44ff8a2f14da403448b8c3d1b2a4614a3883cd100642349d6410397062dd47e392dd1c5205d203ec67702e9014e029807d0c36040a03ec05300fa02bc4718fdd013101f600a800900a62d645d68087219204545d68b8300122e3c03e9317174d01f61dc88ed060e1d9c645825703620442029cb4502ce186c0cf89dd14a22b140298bad010e43246b7405396d62d145ac8b83001208740578b7f174e026443f875f0b4a1bcca268b7500fa2cbca55805310fa381c1fc90cb171e57148828b1720260e046c881e7211a11b47a681cf167a0bac33189bb0b9a4c64500850c833f2dac5ac8b830012288c5178ae3035204545d680af00a6026403e87d72f161c84ab34167968a2d645c180090c4e059c5288a4f15c6327411a955a82cf2ba45ac8b830012059c58b819f00be408cbc58a9d015e4cfa0b3cae916b201a45c18b4502fe2b345a78bad165e02bc03e978b267d048e5cc8ae9162e2e0c2e3861323fe34e40a68a4d13b226a44a689fb02ce048c5a2817f283e36445d68b2f015e02640ba86772fb23f1a0b3c4e9162e2ba41c28b830012) (q (ReplayFast.packedGroup 6 0x14c42b28c232e7a0f741f183e12c8200dc4478efd0df22a245598a4909fe137c60887fb058d01664628009293a57240398b8f1eee01dc02f8f410f4e0164434807d01320c849358aad14be57143844099810e53dca1e8279089a0fb2043c5392d8e577ca3b864480fb2facb2083f30542308a02fc05f293901e6348844f21dd01de02c8b59118a5274ae48f7710d621a40048bab170602c4864807700fa01e202ac53100aa537c01380dd064a3dac6bf407d94ea3c640f28051006e2fac298844f2ec501e6ae28e4c80ef00245d587a700e62e3c6e98b470526072c1b34059918a5274ae48f770012014c02c80b11e82017e086841d051101660048bab111e3ddc462949d1faa5724b9e8037089a09e415886a500b200245d5805300e62e3c3d385c710d2118c5568ab3156a297c64e8ccf1ca6255438587091b7e12dc03b8ae900be2e9c9de8f41021a4c5203bc61f0bb5017e45c886d073e3cc4972912317c2348c468859b0a120cf45e080c7028a032a02cc00917562314a4e95c91eee014c0398b8f0f4e21a4914405380a6014402ac6f90df6590443d879b0a62537c1f9405380a6037402885310a6e537c192803680a72fac193853929f1013602686610cbe24a2026c8cf1196104c3e2892880130154026807911d6026437688ef00a600243b2956500b2021c5d6805f15d2188c4e4807724ea156c38e903880bf013403c88ef168a015402c8bad081e014c004876511d655944d58b6b16b201a41cb83e5165e52ac92a940b23e62dd43d384b71cba017a03cc05500b22eb402980090eca02845ac804d013610445d1861715d22c5c5b58079109a2e6402f84e916ea01a46cd8bf5252501e602a800917462c5c026876508222ba4029809b0c2e2dac0448059175a2d641bf83b9168a0c442078da280b3013447080af2036026202ac05316b2013400495c500aa1d7c02c837f077a2bd41dc83b315d2185c5a28b1706222dac8f9840f07f22eb40cd8b2e80b3002402a875f00b2014cae28b59009a02b45d68079174e164c03e80a915d212cc30b8b1706220e145a28b6b081e47ca056c8e1115d01e6029800900aa1d7c03c80a1809a002481182811f5901e60298b59175a021c5c787bb00f22ba400a804d00120154414809907122c5c3af95c515c60e140348ac50baa2f2450f8a25168a2f3c60088ef0e1e026c0e1861704a62dac0f3917e80f3002402a875f00a601345c28b451d322f1a02ac059171e014c0268b9900be1b5c811807916d6185c03e8ba701320154458805316b2013400483bd07662ba47da8e050f762eb204dc2dd001101f6026800911d60d7a03cc05300be408c5ba8b8f17321b5cae28b59009a00242748079015e164c3b38bad010e2ba400a865b00fa32bc5318a1f03863104983825280f32e640298b5900be408c5ba8059171e01345d3809900aa01e45d68217113a2cbc5748fdf00d2228a02cc0532b8a2e3c5ac804d0012220443f8b6b1f5a2e6402f86d716ea01643b38ba7013201e45d68217165e52ac7ef959d0a4220ac8e240798cb61eeca274059971e21fc5cc805300be22047d68b6b11062c5c0d78b59009a002402c859317d2036c5d340598dae13a457480150112366c46b92cf14590156029805f16b2013447080da80a70134004807901320164056805310ee226405080550e49014e02680ad11de2d144708bad00a601e404c8163174e187404d88b3016a2f240b08b8e816b0024026861d013622cc1d98b17015a23bc5a288e1175a01e404c8059158a26b4a0f81c32186013405688e1175a002430e809b11660ef4574837f07662c5c1888ac5135a3cc44778b45081e4614a0f8ac71ca626e4530805300f202640b18ba7043a2e3c0f187bb03a6339c5b58875247625f404482cf2c7e4fa204dc04d015a23845d6805300f202640b18ba700121d943af8b8f03c62e643dd8b6b10ea026a056c053009a01e404c81630c3a002405688b1115a1d943af8b8f03c62e6436b8b6b10ea13a403e40ad809a187400481af116a1d94050cb8f00f22e9c4408b6b009a026402c861d2cce2eb43dd82a70bb501e6026861d001223ac3b38dba80b3014c026816300f2014c5d380590dfe01340f18b6b10ea01645cc86d709d21e9c026861d00fa026c4588883162e0c4405a91c281371b5c274804d0012087447088ef175a2d147408bc7081e29ac5628edf19c629844b091c10e120c4418b84bb27b901f600483bd07662ba48e38b1680f3016437f804d03c62dac02981630f4e1874004887f05ae1d7c3a292750de6351c64c975115d2005458b837f168a5f7c5d6808906222f1c0568ac5038626e4bb0825080b3013430e8b8f00b2026413b871c80b300243b2804d0c3a01f2029c04d0c3a00240298b8f0eca016403c809900fb31140d7901480b3002402680550c3a11acac98c45013101560ec81dd25f9014e02697af0c3a002437f809b05325cf4b67915b2bca00dc5b582230f4e01469a394f8809b00245c1804d00a62e9c04c805900a20b5c3af874524ea09dc5748501162e0ee437f8b4502fe169437485db0532487a028c05900a60264026800900a22e3c3b2830b0dda3dca028c051173201640298099009a002410e86ff0dae0154987807d0bb60a64322864d2d9e3e0c0868c350432590203ecb6b09d22e9c5c185a5168a) (ReplayFast.packedGroup 6 0x28344ae85b7120910fe176907703a231cc741442b8046187c03a85e5045e135a209d67d078d104613c86ed1da5101e42f86bd10c1047e2df8a0c82170eb4190810a815b0c1c05640cf84f209cc08f80370a56510406740a78ac6029a0b3c16711290ffe00683ee87d757740c243e9802e37e2093c1270d690f96774920687bb1c2c1edc33911990ef684e8bdc87770c1c76043b9810a24b21dac43d17810c6e9f0831b06a10eceb178f790e6e1cd40d18467120249dc95043a1907220cc14a855117c10e6e33683992d0a224c2aa96f315590e5e5558d131566394c87193951d76478a1a9c09106a605548884395912654621c8cc2f27f509fe561827e86db0db4a15438b8046184445540e7acfa039a1c4d0e310022f021c3c6d91f45098eac380bc846708cc13143858dae338c16182768707079c623436789761c22098c40d02610d7e5d48b152bae2b9a1acc1f708760d421a6cab7122e2aac5e7843d2bba11ba0a3c82d16fa11b40a38474868b4174662432588264e0a191cbe12efd0c2e0c1847486070e341888aad199e0d0455b891715562f3c94481ff1ee2249401d918c85ef0c448d0401d803a309c83d87bd0b46194c13086af0d6a0ae433e817f1d9d0ba618396cc85bb122c429848e85af4e1c94396c285a328e4aba42cf80760d4a15ec18d013e03b2157c0370b521a4c837424583a249ea090d1a50a06513201ec03d024203fa100d3d5262503ce10080f284870b448b940d38022034a0dec6ef09561c8a0bdc5a11d0502f64968176817351f44158d8080a702f400a92f7261e357c5d38053017205ec3d387d7029105ee9878d5f25ee56e2029d30f1fba4bdc6af804f055e05243d388db00a610942438485278657da05ed2f7261e357c0db8ba717562e0c5cc8b6b111e2acc5558a011a26394496e84b716ea178c03a87dd00a63b14b8a40b984864c3c97b8d5f17562e0c5ba8b2f29562e644478aad1556297c6678f491a264b745b581b715d20e7c6ca80b90ca602f48a183f71906134cab840bd97322eac5c781490dae53143d39253124a236c2e1890507ee072c19f40b9a61e2eac97b8b83111e2ab46678d5f17322dd45558d1325ba2dac0db8ae9073e2cbc6ca8ab514aa2acc6088e530b4a57dc12180b9155e0bcc35a867d02de02f45c7814919f24864402892c817b22241d586ed0fae0abc68390bb09a20b1c87d82631322091470c40b9a61e2eacb348e9d25ee4c3c6af8bab17062dd45978b1724d62abc5558fc7036e2ba405c805d010203f42e1892a81732e0c2d28bab24d62ad452a86b502f62aac5e78ab314022ab46678b75155e19ec5cc8f490cfa2c5c0de8c0f017202f41a883430682144c288843f03860a4c25b91a321f613145c741bd97562e0c5ba8b1724d62e645578aad15563d2433e8bcf148106de30a823525ee4c3cadc95f7076e0af47ee930f11b6176c2ef848719061334269855d2cfa1e8c73c81b7037a093c43e88850ed10b1e2798edc857b1be437d83d0855f1bb43eb872309a6320c8a142a7873a0a9a10dc21b189620543cf42a783a23202146c40f068e473402d8e090e1904ce1cd8132851758242d485ab05d200da144cf0d1e1d090637886eb04810a0652b8fe884ef24c44bf81f881cf0634a3180e684e31bacba7872484db36f491b4253856a3c3a120c6ef2c8a2c7211dc035006234da11ad7590fb908ce2688bea844701fc1ac41b589a606d210cc6092a1644f210bc0212a960a8c61c41e3910e1d2a0efcd27185e516c01b41cf80ea04fa0e6c8872871071e01a83ab132234120cfc321033e00da0dac7e30e5506be0e6841525fd06a60979122833f115c0a7412b822600c48f683ef029e04ac218419b97562e3c6348b9881e709ec0794187ae16323a0bbc7b90f6e24820bad53d0c11059e5558d13156630441a685f482c710348cf414997322e3c36b814882c30b24c03415d8b6a19446ba407b830e5b7403d813e82870eacc00413380d234f2091c69317b9047e13d82731e4604142978026822b00c4019815f2859040e39384a9186d03d63368fce81bb1ff48f140db80fe07fa067c00d004d02fe60f8bee816b187c83080752a1902be2c68990815b1d8c67540a19f3e42ea04dc32129a902660348d3a810f5e7c0ef407d8f9e0e5202ac055165d01e60208aac80ef0024ada4073838655fa02fc8332b6e56ea02cc041073a3212028c051165e00245d58055808234a2028c05108c600245d588c500a61e9c0398b8f00aa21ec1908beb162e59a429c80590c8a193408683eb1e821e945d380b10ff62244a1e91e3155a2acc15884ff0a9e297c6678e53173230f468b8e951e1e20ca02cc0091c2e2eaa02ac05300aa1be437d87932c85015602987a700a200245d5805504f211341f683f71581015602988c50012015402c976329321f4ca1e80b080b3015422780370a6e01643d283db07d227d202cc53700a651dc32794f7010e590202ac0530012231413d8055186a016401b94d12e7a02c202cc44f2ebd01563c885372d3a3eea028c8c51eee5724a4e805f00b207945f5805500a101664628f772b9201dc02f949d00f221a402c8009175601cc5c7807d1de21134b9e803680fb09ec37d87a717ce5cf499393d72b8101660048bab118a5274ae480731eee01dc02f8f4100f221a402c94df0836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48632881208007196c001431386262f1230ec8bf1995186e45b969a8c2f1bac7ed46139f0246da138c00b04e1182e8c7873c8c0721a4488429b875a0a6a22cc8b708b1055e34281568bf322e45ca45b1980a16c22f8c3991a55043e027810e822f239408b45ed89525c5a2f5d61709950db63b18f5286d70dac1b641df910e077a08acc2d022917a60e68b248bc30e648fa4559911e15622e6d09d2ca10c9e228945e81e70c9c079410b9322042a163c6f9058d057e190815e87271bc41c945c9910e516a2e2c61f2fad17063288bfa8b5b1d64b7344ff8de6351a258c6f309fd09ee1d884b0819f09ec06741b9910a06e22d1d66909951676b9d84ca8b2f12a4ad642ab985e0aaa258c0a311120824a7d837310f642ec27b952728ee183a257c64f16e90b4e0518bdd1d2e427410285eb0b060b4c16d887b217612bc3d242ab8eba08244438f991fe23384258887b0555164e2ac83991685161e2c79327104e0b6c1be45858c1e160427e45839112028c1d883788af3218442e82ff0ab503de0bf83a50d664b4c23a40b3aa7a02ca004c00901ed104e004841286bf00241af439580120e522bbc009175d066e004819a8453002411440b1801202c20a4c0090291019e00480668aeb00249354571801256e22b7c00929c915b60048624878f00241e3456b801223d22afc00911f50f0e00483c2878300241e043c580120f122adc00911ed15660048ba88a9b00243154547801218a229ec0090c59149e004888a8a4300243b7451980121da228bc0090ee11446004876c8a1b12dc5b6445f84a20edc00a42d1a46202320b3c4ed02ce58ba152c2d10e91079698985e282cf0b0c405412b8db61b74a19407980f2224206bc4e902cd013e0279612816701bcb3a4073951a202a027d49d2c16013c08980d717d6590413d86fb00e61e94769846728aa14dc5eb952b08bd01ce004960b009e044ca688ba7175a035c5f5964101662e3c05884cb0df621a4b9e803700e63ea2059c113021a02cc37d96b32572009c01b8e7b1f51035e29c86450012132cb05804f0a1a2e3c29c86f9021a07947a080b1287a09e427f87a517321fec44787a70a721be44348ab30a22304401387350aca465a027ccb72c162fac02789f480a3131c726404fac16145c5d6805109960fdc0278521162e2d4c28c404fac16145c5d680511e3a149c5f594991c6a013c084803702d605a4095404f801238d4a4c8b4517d62c5c0278027027a59d403f8169006e09e41fa84330f1e26fc55b926a809f002458b8e35168a132c5f5886d04e647b415282a9055a1e7c219948119b61bcc0278b991c062bfc8fa824f04a2016c1e180d72ce9149e5d684cb00a25cea290cc3524362e4a28cd60b17261becb118c068a2f582c5f585170f320fd4a3b86488a2f193cb058b3b2c8514464348aad1566297c6088709096e377a286c113021a14e437c80b317c65c340138527006d122613c845519190f461cc8d7d15a906ee574861509122c5c8138e0b014622249dc858d09620f4419081bb2a560df2244cbad09122e9c6af8b4515d2132c1c6831100ee2ab4667850d00b601d41a08cc91bad14364b68ae8891300245748bad099620a42448b17062259a42868b8f0a2208a420f896d00ea538a288d20100b601d4ab78ca71bad12260048321204e382c0518889277253f4258822924024274b3e84550911143637f882915d22eb41888615099625b42ed805b00ea12dcab78ad126cd140e10f929a8a0301044db44f1836650c2109d6ad0426549a273cb310ca22cda266c87b099913861908efd22ce594a26cc3211c75067e0198031033d135613c8214899b1be43ca800d07e50e0698c838108ea47a4205892e899700245d540fd8db22ad452a8aad14ee2a1c4928c270f661464406878481ef224c55b8917156a295455689c51052074c0e581d115fe13342659179165e019c5a28b1707f258945d0908d01fa41246658c2701ed133655584cd20aa2672266cab7122e2ab466785b520a617042e189a5120e250c5978b4507f24fb41a0817f02fa01b2265c6ff015112fe1cc922e896721ac434966d1fa236042638dd917fa0a54b9081d120da413c48e85a52da112ae40096c4894f45543588921025a10341a044a38f9e1bb43cf879d28ce55a2233c6fb27e5047e2338317023d0b3e4438321277238ec37b86f5166a594ca89837c807f00fc167449b8db613c224cc86f0e0a3482242c0050b89120e46d83f72ae112063778c7682c3123c24588e702c111ee44286f304123d9c4c893a125e242ec055951d2a4d11ae44286f308662f5c7b381e717a1118636b8aad14be30fc0e88ab31402333c63784c708c2004c1cf97211b2a3ada230c6d7155a297c61f81cb03a636045598a0118de131c289850f0aa2138cb8d8bd90cce3adc2ea425b898e1b5c44785a51bb243ac5568ab303a2074c0e58a0104b6144c383906d2ab1117614882ee88b71e74a33886088b319a43db8e1680330e644488ab7122e2ab46678019081a422403589e310e60c5418b8d211aea131c25c812911fe11d44ba82ed03a911061cc8891156628045568ccf18de297c69584c71d6e5c846908e4d00c63b64125431f92620c7c482443582a205548474101886a0fe41888aad1556333c4e28bcf211236e47558341253e0f54031814b0202) (ReplayFast.packedGroup 6 0x414c18d81e90f66248a41bcb8f21d62e6241ac6b9053201c2418d4d12985209e00a851904ad20962658ae9171e2e84b96839f18ce3e22401c1970c3e452a3b7ca611982267c385832f112117d63b78c828a3b5cb45e38bac81e7132cab783471bd252ac18881c315fe03cc58b440380b60304ab943998dae200c630417b89960e6441487730ffe0d5c20191e323ba2e3c3d3824f15fd01865d384cb111e2aac68985e706ae2e841e485bb02f617cc03087ff0a3a1a0c272859b12e517ce0aa93b282f71bac21d96b7162d018645e85bb0996223c5558d13179e2acc7298aad199e364c1cc8931178224b44e9897f06223d5c8248901011e0d542f985f503f640a40bd840d00c255ba0bdc70702f6468a0bcc1792631208e411914d081225c42ae95349047177c2f186b90aba01c2410c24f09a6572a40cc7290386278a40ac03f00d90ed621d83b490270e6455b891702c60c0a406c9251252414c4d3899d06664fb23fec84f2d1505960128023228a1f74379841f02c91dbe3b78b82815f409c88780af1c151dbe30f88e9032e1dbc2b188d48ff3102461283f0826b45148a18135089b0a642f141e58ae22f5c22681e50a9a177c8a689710b1210220f2c6bf00e225c4299810d0e92329ca0681e48fef14dc03847f5910a5f1c30247ef8a621e8a3d5c10d0da23e9432346d18a721be43ce469199ca3bd426f84e311fe00e429c8bb90d21199e3e381d30e15198e37b8e5e85171b4414541658f3214c4a4d840900e205943d5418192d2060220cc6670cc610623bcc6631922175a127c6eb1c85080e37587af00e259cc39141d983b2080c12741758c3242743bc888502e9106e37681970f1a2f5c3f7841b2ed11fbe0cb87ed0a62537c3d280268fdb5c3401b863700e11f9e089816c8fc74ba437984670f3a14dc29c853117ae00dca6f8f288fbf2fac97d47998de6206c3cc47d58faa1e723edc79d183a1f5629880268f8742745fb47af8e621cdc3a447ad8c2a1d6463a445d8b4a117494643db94be32741ed870e89172f5c24547ab806e53b4258433b94be31bc19d909a89f3065c27c87ee87bb297c64e83dc89f323a427c87f30ac61dba3d2c10d208e04fc03787a18a72102216ec7f10322107416e4107820e25c227cc301055a5b32111c88509f2272c1b881e70446183a3cdc88f18ca371a3ccc5370f391e563758d268f2704344b8478d8a6e1e2e31980708f0f543403a92008ef7106c20e950c8ef3186478d47718a6201c23b7c8e90da5020e33c80828edb0e7457f476b97ae0fba3b4d09d09fa16bc01b8e650c0d1d9e0e6884f29111d963758bb30eb2580c391476191fe1c1a3afc8892b62352c1bb475b97ba222430892011fc6440c302948309fa16a436547578d26222430892010bb6440c67b874f98365bb23a5cd632ce91d263238970859b0b3416d8406861330bc97085c9006e16a4184886081c71d543758887185e4b84aa185c92c0613d4a8240d58d9e1b24a8a80e301a90996132883c896b1bd427b84b483bf1bac3aa81de8e8f0824978458b91e216a42c58f611dd902b647880ac85ab0bfc16a88628e8b044c31b89708e8716a431986ce8dcb0f1424742d98dca0b6239fc75505e91c46423803688931d8c4788307031e33acc0a42d98dce2f62128c8f105d21d8c1838449002a3d7c16c8250882742ec209965c877f1d8c18383bf0e4516565f58037154a2b0c38845798cee18f435f86af185e16542bc469b8c4228cc31e81de88bf221c104869a83c30c1c22f81e08b2f1d643758819040e0bf43a688610b2e1c8a39ec76310ce3d7c42f82db05aa0fc41f6810d10f6355c1b645818c8e236c3778dd517dd11f63b1873712e2191c0dec1bd00e106ce23e858103bd041683f8755255606cc5528027020a0fc223ec885192611f42c0c0311e4613c41f8447d985e15e485843ff97d61d54375836d0e6e0ffa11dd14f0eaa1cc411d94df20fe1604227844d185e601417a95071d8611f442e45818eaa1cc45f5907f1e561cc45f582808477537c83f87550dd6112c443823b04e213c41f88f23001a30bc69b80272a86160410b47378de23a92398c6ef09a21c8a390c6472ce91c7637596b68e23191c1fa47078f5e1eb44904705a29a178c2ef84d10a9a191c37893b88e07145403846e986424ccc22a8211078e0dd235fc63d0c5600da35ec0712daa102235bc6f70dea59f2354c6f72d5d1a8e45e94e88d3f169468086310d691a7636f929d2b051a6636f880718c11a5e2dd87108d231be425a439199b60e42347c8870dee083c76d468d9066154441c468b8c3e045a13bc739058609dc0008e8c825721bc09541218cf20482026c8b9009919c618a8ff28c9f13a4586429b88960a6a326c5b528690dae2ce874682af05cc0ab436386c60daa2f4d1d90bd1192e3498f028c5f18bc35140078c5e001a08cc62f0231046e317811a8a7f18bc29f453b8c5e14ea2a0c62f0a811926b7e8b748c8f59045ba4645ae462dd2299c53316e9041e0838b74821b04345ba411382262dd2296c52d16e918f634c8b748c6f1a445ba46338d1e2dd2316c68d16e914de29b8b748c571a5c5ba45298a522dd229cc53916e914c62988b748c5323140278f368c4f231402788ce8c4b23140278bbe8c4723140278d6e8c431bd4442800b09ee324a095c8710255)) (q (ReplayFast.packedGroup 6 0xc6c005871d06ae1f5c8a1842117de108c269950d02ae178a005c00b0c3e41842ed8075096e009401a87dd228a3ae4214829f085500d62ce9366804b002c30f85db0532418418d802506ae08d41178768804b1adcb5b400b812e00944478aad199e0c6c09a811b07ee3ae40b685e3293e125c00587fb168a16745d38b8f15d252ac597833f097e52e40e58d95120a23fc67c87f91249002e005936505323b445dc8a7d212a525c13e88d3006a00c42d7862f01a905b604b811b1d7204f49ea84d702d9046e0128097026a223c5598e5311b2451446d8023023a00843d3836500b6178c2ef949f0d8e002c09f811b0062050413e8ed10ff62d142ce8ba70cf2478c41985a126310d9604b82a1968a16740cfd4ab104505b604b8b450b3a52ac59783f92ae104d609a814f1d7210a43ee829f11aa10ac2f195350fe5053e09e81370bc60a64204413591b2045414c81350b61045635e80710d72177a04bc025012e0f2418d834909b2053c46d83f717de150c08a41579f0e1b1c36186b902ad04564478ab7122e2aac6898ab318222d142ce8ba716d62e3c5748b990cf2400436b8cb113a604520abc8db08462fbc8a685d9227a04248a9852b006e115c0b6414f804a0c6c26c87a70fba2fc40a7914d0bc612dc41b414f8f4e223c26c83211566244c7298aad14be042482383ef2fbe46cc266887d15d22e9c1b2839f104e2d1421f8b8e812f3e1c04b884f228900964478aad004a412c8804025804a053c2ce8156829f2de435c8853106900964478ab7122e2ab418d8321004a235446d86c3012e440425b85e32e76236c5f7854308460fdc8a685d927aa50348a98541006a15a40a7843302290096764831b064200941fb809711a62fbc7f585430ac6178c8a6940d033e520c367862f006a15a40a784332e7604565d386a315d100961908115004a15942f1914d281a49e208ac321004e0a841f9815f022a4534a4f811903d10c6e18d868b08c90c6e18d84ca88570a649b287a28637119418d896d00b6168c2158e9d10ad10ae232831b016e23140dd431b88ca187c2d1831b0856450c1fb853b1d3a2142215c31b08ca02dc2d186a50b8e22445558ab7179e245c5a28b17062210ac8bc8b2f0f1e0fe46c8956f024a48fc49f88148857187c215914507ee21464fc956e857f0afc0384769a68e59f218dc4650c3e168c18d8b4517422c5c5b5888f06222ab455589c5179e49dc29d963322f25f045978fa32fa61e3c33c83f90dce023c30e453b8bb631d4269871b29b90c6e232861f0635119623294d70a76146628c84ca8a77184408b4519a2f2168c426889288cb132c232876910a2480430885db0a32450c37687d72206134c09e8027053e1e8ca1d853a8a33176c02d80150786168cb0e8aad1566297c6678e531226216c1fb813d27aa503426b94bd1d722dec28c92ed24b20d1c18896d91ce1216e2ed80150786168c46d87a72626002c25491b32152221428c92ed168a2e3c5d3843f887e2bfa428c76908ca168c4498aad1556333c5e78d1310a2450c1fb8b4515d22c5c5b58ca9230a0224188867906aa46741da929f120121462d18893156a25545558d13179e2ab46678a5f08ca21445a28b8f15d22e9c58b8b6b2fea32a42f890010cf2022421d8bef125a36842a1892090a31da43b98465228a236c08e87a70b46224c5558d13179e2acc6088e53155a333c52f8b45171e2ba45d38b1716d632a42f892c1200219e421d946f27be1fe62d091e28ed311942d187f910a24804308805b0bb6134c3b483f717de3a74ab7476988ca1fe44289201229a1da474e87f908ca2144900805b0b46215e5a2882390462cba3b4c6110bb6134c881961917d657547a7927f0ed121462d1889315562f3c5a28b6b2fea018465447f988ca168cb0e8aad14be1fe4900861100b6176c10084b711b60fdcab783111ce22c3c5888f8890470fe4ab742019d9208023fcc5a3171e2e8458b8b6b0db222f41888fa288cb168c3fc889315562f3c23288511046450a428c5a30ff2224c5558bcf10462142429c071089b4534226485188ca168c3fc889315562f3c46c91452fea213e11e810d053216c6a9a897088cb168c3fc88931556119404b85b08bd704f409b853f0bc5119623287f90b46236446d8ca7106a04342f5483592e214fca9a44658ff258745558bcf08ca208ebfa809797de208c60f8f09012e1022232d61d15562f3c3fc88d911b61194bfa47f9a40218b43f9d14d12e111965a28ba110461fcc15082871d921e9c2d18465109e10cc5ad87f9061e4534ab888350bbd213eb0e884d9f6e2aaa232d61d15562f3c5598e5319522e9c232840d106620ec3ff85a1162e2f841da4849846e039241fd633171e2c5c5978b6b17420c642dd94e88f17166433d86b28d472d140bcc46d08de05cc0bc4679912e2aac6898b6b09ca1a0c79345eb912e2aac2d8cbcf2fe90c6e2ed84b70bd5055e44b8ab72c662d145748b2f16d6055c18d456198ce1c3a29fc40920ea25c2299c2291992236a25ac4b50a7e00cc2c48e728197224c55a895514aa19f433d8b45171e2ba458b8b9902fe5fac06280cb0102141c6078eb2895719e45b5431f8ac216c218dc5bb174e2e8444b8ab31ca62aac5c793670f521a8c13a8397097612ac18f41e98a661e2a07ec2b515562f3c5568a5f01fa) (ReplayFast.packedGroup 6 0x363c846821d0ec6120c0e190dd2c6617ac29f8ba1004e03c434e8699050e0f5c49881a52505020602e8081018903de18a911281c3002c5c140df801200943f080d32e76236c1fb8bef09a6120c2f1831100b6278c40c81c310ee1bbc37881b50ec6104c58b40d3ae76002401291770386034c5978c891b1d034e00487e1229e5372050c8c101f65a42002c1a71ef2001448082ed15022df4419868d0f9901de0be8e3080e70284b0740658cae48aa022c045087a054c0ff4045926e1a22004c00b008a01cc2658b450b3a52ac5978b8f04522e0c1fc8077155a2ad4ab78ccf14aa363c25f806511820022032cb830b8e231406980d515d219dc0bf806501bd02868b480a110f9034e4b6903501970a6435e4073808a002c46283c901c2132c5a2859d037608a45c180b71afa05fc4148ab3156a2adc6088a55122e1e2c0698ba10fa2032c1a483212772136444484e10daa2e6403988db07ee3dc423a8433056e3c541be89d3078e08fc0a094d101ed01ce33b867d0c1e137c39a82c300e5032e5d084cb17062d140bf8d7d156a29543c58aab179e2ab4667822910522e3c58b8311097e03f45cc86d706b2048c06584a70772474a065cd7d155a297c05b867d1782283c5f087cb00ca195c1b380ca81fb204444286f300ce4ba4233821281a7132c0058b83008a23140dd80e1168a05fc6be8ab514aa1e2c55b891712aa2acc6088aad14be2aac1148829171e167445e86d90f6a03f419093b9022a2dcc81f892917c2269c08d8b9902621e9c46d83f71ee21a749f68bc102a2034a098d2291ba6072c406411b911202dc5c784cb01521bd437b83c715fe594c1bc81d1070504561a484cb1afa2adc48b817f171e0f2433b867d022a2e64091811b13a62024160819a823711cc0b1811b1241048e32993cc8237354449682b5033504569dc86f7022903f62658b831afa2ab452f8b8f0f6a2d140bf8ab514aa1e2c55b891715562f3c6678b17062203f45b9903f094e2f848e983b5010a046a07ec8bd09962e3c36c8b831afa2aac58b8311133a170c556904914be1ed45a2817f156a29543c58229105218d431897eb0b3e048c39680fd076a2f84032813081fb22f436c8aab062226745568a5f0f6a2adc48b8bcf08e6058c07e931e82472e0c5a284cb1afa2ad452a97eb0b3e19f458b8311155a297c5c787b502fe1e2c5558bcf1566304405b8b9901960d646078065263e468ca63411b88e63c344964117910a5ae430484f70d5254f208ac88927720b3c37a845508ae594ca8840e18792011400585c7118a035433b863d0d7e0ac40708ba109962d142ce81bb171e2e0c6be8cd702fe2ab455a8ab714be255452a89170f6a1acc06f8599079636840b1812f02a255bc18889d281c33e1c13c855f10621f4429894dc81bf1ac48aa867481ab0afc4b880710c2a1132022c00b004a011406a84cb168a1674a558b2f171e2e0c69783f911822ab4004942281ab011400580d52c66132c5a2859d29562cbc5d08b8f17062dac69783f90db2477c5568ab52ae2494cab78a5f199e2714be98a55096e0a642df8d8f0e1201c40e587b30cee0f2c18940d5808a009400593bf0fa2236c75c814f08523a7c14f82a90856178c2ed86bd0a9a14e406f80e12cfa1bec5f3884504ae57da022c025001601143e888db17de108c26580972e76224c5558d1317062dac25592dd0b762e6440884d9146e119c06a895b053259f42f140d58df214bc3ce40978a621024025c7ab02265342022c4cb004a002cb9d8893155a2acc5558ab514be333c6088d1314aa2d145d08b8f17062dac36c87b5012e22f4255903f258616ec7d183cd008a46f44828925081a0f2c02540979742002cb9d8893155a297c5c787b50db22dac5c18b45156a29545558d131566304466780250b8e00d429983f717de150c025805b0bbe178c2a68299016e01c43388677079a0f2c88b8bd480972e3c97983411bd221cc1888aff162e02a45cc8d7709d2313c3408384806b043429f85e30bb601d42a64025801608a2011c2010fba04f446c400b8046184408b800a8047002c2a484cb0016535cbb696332e76008c14c802516d62e3ca55838717410096a6b840922524c1409b87e90851008eb9d800b29ae178c02d819f1689002e18d800b1112008c30885db176a12a485d8fe3024600dc900967d041657f422a80248047002c90086110bb60c6c7f188892906008c881831f21761b2c683909d0d2600d427e874e806b222437582110ece0f1c1bc83750c021ff2011c31b001648043088fe32906008c012c05b0542132a011d201229a18442ed8fe311120c849dc831f095a4d943658023213a503489e8c1308aa042470d86fc8017132c005831b004a187cbe7906118ea176c85d967d00ea1c6c38f87130ade54340e0829f11b500960128097155a2acc5558ab7199e28046898917006a2d142ce8ba716d62ba4a558b2f0b7640041fc88c11b1e19e4506804b2ade069c24f890117820b9421b976e812f0f4444940358636002c01a86ed004a406c08a85392e86450c1fb8b450b3a2e9c5b58ae929562e64697957109d255bc5598aab156e12dc0328a011a26245c287850b080602ec2cd85a108de11d42fb8155263100d6012800b06360d5c375974309a25e4c2f185eb229a20d446c40258016009430f853a804b))) (q (q (ReplayFast.packedGroup 6 0x5c6421a93df125a33e45b6402980122d645c7888f15662804ba495c5156e245c5568a5f168a05e4014811b173220dc40286d70f7e1ef441680b909be3a5c57483a5249a11cc0b9892e8237179c0048b59111e2acc50097490ff62adc48b8aad18de297c5a2872d0de6037c08a85b5281e5c642ce8ee500c627cc912811b1bb20cf42364029801257145c78b59111e2acc5008b6b02f62e3c0048b591f5a223c5568c6f2b8a5c645b58ab314025d2455b8917199e297c5a287730d4a1cb40b68115034a00a4172859d0be232bc1918472834b203c5418ee482f300245ac8b8f111e2acc500974915562f3c5568c6f14be2d1458b8179033e2e6436b80b90e664c7a0cfcb45162e0e343fd800916b21dcc39686f3295a055c08a801906223b947998a83101d05e65c78b59111e2acc5008fad16d65c640bc817b973220dc274882b28f905e61c6888f15662804ba48aab1a262f3c3b9872d02da1d449ef83111e6505b63528163918a11020abc62d07be25c4298814f821a009a075c889103a206c3af803701d60f1c0558d8c8297221431683df12e245a471d853900ad04d60848036826318dc01b41259aca21ac43484c717fa3604b8c86730f7e4482069c6f3024a52b40694125903a206c01b8113095e14c43c894dc823720bc416947d0936360208ac5b5099240aa07dc7dd0fa9037ea56832101a618dc319803704f2115476940d380e214c429c8bef004e1d24086904680c31bb43eb878d11b61fb42988bee808b2e84022800901a62e9c2658b45165e2d644478ab3156e394c608891701f6046ca3f916b00c2037c5cc86df0d3231ac26f8115087210dc5e0801917c104565a284cb1d2e2ba41d283f902f1037e004804501a62e9c07d811b00c20d242658b59111e2acc729916b168a51fc55b891712262ab46378b2f0e5a037c7e58aff05da47742cd8115087210dc4988bc112fe0fec5f081fd08ea0494094924a80c3132c5ac888f1566394c8b58b4528fe2adc48b8aab179e30445568ccf165e58cc8bc8b17071a0c64755812315fe01845cc86991dea53ac82c94cb12420ff41a64123871a3aac18c82ed23ba2a5c0f684730b360fecaee8bc080c30c64265857d00c1046e07d84cb0d4a01140698ba700122d644478ab7122e2aac5e78ab312262cbc5a287fb044a5ec43ff880102460d2406f8fcb15fe0bb408a84390235048e44284cb165e2d148bc8b17071a3aac0f38ff1202e2bfa07dc4cb008a034c5d3800916b2223c55b89171556344c5e78ab31226394c5568ccf165e2d14b198fad06ae2dac39680fb28fe45ac091834902623f2c57f82ed23ba166c09a8435086e24c45e0897f17c207f42849718826b223c5598e531bc61e9c55b89171bae5552098c6eb09962ecc3ac857d0205048e63784cb165e2d148bc8b17071a0c647ab8353248e5f4ca1940fb8e5a2dac0048fad09962d644478ab7122e2aac6898bcf1566244c5568b2f168a58cc35287fb21c6200407d8349039a3f2c57f82ed022a10d408dc927126225ac4bf81fd002200641fc830a822b132c4478ab7122e405a07ec685028a444207dcb6b18de132c5978b4522f25fd458b80b7071a0c647ab92471d560d4c6e497d3170e367a06fc6eb0eb20734a4482db08bd01de28a83de80c31bac44287590446040c582404589962e845d38061001201dc5a2859d16b200644478aad1566394c60880df0b6a26540228b17064203eca3f89251e9e2e647098a9f09c603da07dc71d044901164ca85b5117a223c5558bcf1566394c5568a7713d6333c00c86ff0bce1a941888f57266a2a7c8248b99110a0114a3f8bd9124a5a4c67a897707ee075446d87a71bc5011618888bd0ff61ffc400877f0f021dd4022864100864fa48e981e712423fc48148afe8087010c0a5878881bf18b406f40e1821a538a06fc0df11b601c44b88bef08460f841f19673022614a42968f4f006e1d2437883930a42207a03bc00900ed018626580d300122d142ce8ba11f5a2d645d3835716d6224c00c8ab3156e394c500891701fa0384030899501f62c5c08a8685222217f40a284df08e62eccb7b411591262adc48b8aab1a262acc7298aad18de4c6423683f708162f841c48db528e903ee45e8893156e245c5558d13179e2ab466783110ea23d5c8249289286503865d08ba711262acc7298a0101fa0d5c5b58b591f5a1a9446280e101f621b44498ab7122e2aac6898bcf156628047298aad18de00641a9811522d651fc1c08be10496259c7bf8182822b20043bb892712624e7c4b5891f1456060c1c084c324923a0cb6840fd96d613942cd850b096e05ea070cb6b06ae2e9c5ac8fad17421a9407080fb8e3a2c5a070c8931556344c5e78ab31ca62ab400c831106a63d5cbe980e122d651fca1940e190020e249cf8901011e444206fc793194d034e00484cb00ef5cec012d5c526cd002600484ca80171bb43eb88db07ee2fbc26985e300b62062004cb4501be002401287e11052034c005973b0b8e03845c18b2f2bee52ac5cc83f9118208743b18737111e55bc3988039155a2acc55b8ccf138a3d2460889171b1e02840e190dd17422a7c34e8699126200bc4a08905134e01dc0e491ee81c3037c00480250fc2034c005973b0dfe236c1fb8eb901c222445568ab3156e333c4e28c11122e2cbcafb94ab1732) (ReplayFast.packedGroup 6 0x450c05c8b9900322cbc06985b5118234842ce94ab1b1e0284a5f80631e924a2400240d38dda00241ef862d12e259cc09b979280332d140048b59111e2adc48b914307ee555457f8aab179e1a9403080190b6a26542ce972108da11bc57482eb05a6242c58b896b247e1e3a05cc88f156e245c8a183f72aaa2bfc05c87591a3d02e63eb8b59111e2adc48b8aad18de4ba48a183f72aaa449457f8ae92ac21d640ba40938116011401486ed111e2ab46678b45096e43ec0e18d8f22862cbc1fb93b90639022e014800916b22e9c4478ab7122e2aac6898ab314022ab46378b45008a1a947d68b6b01162e643a090cf09d2054c82d80b901a65becb8c850b0a1e00ec05d859b22864c641fb8093123625940098183074611d2049c945125a10ec04940d3817210cc0048b5916d62e9c4478aab1a260114014808b1732433c03f86ed0fae2acc60884b7097243ec3918521048e08e41b99179162e183403040b996d600245ac8ba7111e2ab46378ab314020114014808b173213a482d8aab1a26433c3a081531f5a1bb43eb8ab7122e30445a286a5017212dcb3996fb2e32142c287879d007602ec2cd87fb22864c64684962f07ee1b8c2388905075102e65b5800916b22e9c4478aad18de2acc50080450052022c5cc84e920b62aac68990cf0e82054c55b8917199e2d1487d81c30b3a00646c79143165e0fdc03080df08d9022e5b580091f5a2d644478ab7122e2aac6898ab31226394c5568ccf168a1dcc352872d011610d405c8d1f165e1d6421b8fcb15fe0bb40698e4d2e32450c1fb847501d603f433c892d17824f7c4b283a11a22060a07ec0091a3e1d6457f8b2f0d4a2314835824a81d716842ab883a81a702e4597888f155a333c5a284b70afa43ea05ccb6b00122d644478aab1a26022c21a8fad156e245c5598e53155a333c6378b450d4a01844ca80b92df65c648a183f70b3a32bc0318679263211d40c1896512ce25a44a2892d08760b1404983a1233a03dc19f40b996d600245ac888f1556344c21a872d0fae2acc4898e53168a1dcc25b90fb049e070c7e58aff0cf20bb41158231058214249ef8838811700244478ab7122e2d1405c8d1f0eb2022a05ccb6b00123eb45ac888f156e245c5a28061132a02e4b8c914307ee167465f846d0cf203f498c40b98fae2d1425b824f01172bfcaaa803f87ee450a014c00916b22e9c4478ab318222d145c795c500522cbc01f8439086e022c5cc8837073224b4075408b805200fc8bc8b2f001257145c78b59174e223c5568c6f14be0114352808b029604542da88c1281e5c642ce94ab1dca018c912933481172cbc5a2843708720024ae28b8f16b22e9c4478aad18de297c7d6971901a60454b9d8ee50cf224b201fc029165e0024ae28b8f16b22e9c4478ab318222aac5a2803f173220dc36b8dd9017233949e584e30346022c4478aad18de297c55586a5118a049441e80eb803233e205cc88f156e245c416976e811716d4460971904ca33e201fc029165e0024ae28b8f16b22e9c4478ab7122e2ab44e28ccf18de297c5a280450ee61a9439680eb110a022c01f8b17029604542da88c12e3252acbb783f91b1e3b94172979707a500fe4478ab7122e2aac5e78ab31ca62ab4637838d06323aac05c81150b6a2304091940f2e3209d4929803f0db648949458cf9247502e64478aab179e0e346e4807f1d560c645598a01155a27146378a5f0d4a2314092862d12e2183c30480f109be18641ea83d928fa51c457483fb0576166c0428bc081171a94022802901d622143798b2f001257145c78b59174e223c55b891715562f3c5598a01155a27146378a5f168a1dccba4808b162e052c08a85b52e325dbc050931881175d243fd872d071a0c647558dc91e66079c40793df0ea62a1404584df21b202e2075cb2f001257145c78b59174e223c55b8917155a27146378b451f5a5c6406981152e765dbc05080df8cf24c62069cb8f02c62e9a014c0092b8a2e3c5ac8ba7111e2ab46378b45008a00a40b9872d0de6037c219811b01a604542da816d064203ac769972104f20ef4574416d80122d64b8c940f0bce223c5558bcf155a297c5a28b17071a10ec21e83111dca5c84031894512f6489404a8dd906aa068c0e881fa8237037c00495c5171e2d644478ab7122e2aac6898aad199e31bc52f8b450d4a3eb45b596fb2e3210d40b681150b3a17c46578ee500c619e44859225263225ac6ec8183067a11d206fc0092b8a2e3c08d80de82e72e3c5d3888f156630445cc88370dae33949e587bf0f7a376427180191242068c82c8bd9281d046e0048b59111e2ab46378a5f01a604542da940f2e32046c772972100c648945748dd905a647c208dc00916b25c64a0785e7111e2aac5e78aad14be2d1458b838d007e1e3c1888ee52e42251491280951bb20cf41a640d38c5a034a06fc0092b8a2e3c5ac888f155a333c6378a5f168a1a947d68b6b2df65c640b681150b3a17c46578ee500c6242c912896b1bb20cf465f80fd030500a600495c5171e2d644478aab1a262f3c5598a01155a31bc52f8b450ee65d240148433058a046c06f8b99106e1b5c3df87bd0172137c00c8be1076a2c5c1908e971e7e2ba40ab85b52e41037e3fd800916b22d143b9872d0de6067c40780df1506045400c8ee482370b145ac8fad16d6)) (q (ReplayFast.packedGroup 6 0x2343b18b170116305c44740818102132a080c123007a1f4404b803d02461f44a6e4081968a048c01e808101fa1dcc4148005001223145ac8b83171e2cbc080888f17322ab45598a5f18de333c500973b295612fc84483f90682018c754904f1d6e3f42080d811011903f63e8804b012e04241908bef07de0fcc22b8273006e009c29b823c81730fdc93f4081807a1dcc0918829000a00244628b4516b22e0c5c78b17071a2ec45568ab714be333c48b808117321b5c05c9179165e0b5c18c80fd02020fe46c7886b1aca184c106904f21d503f60be83fd08dd02e65d88aad199e31bc52f838d0ee623141e483110236531405c88c31aca24a205cc38d06222ec45568a5f199e31bc08d86d71566280475b9252810300f4091800500ce57dc01e81230fa22044379879d0a621b4402592e908ce2fac5f783ef197a1d2201ec4cb0172048c04087e1000a002401e8b5917422e0c44786510b6a2cbc5568aab18de174425b87832ef62e6201ed787023e2e6405c800916b200145c186510b6a2e845a280fd06420f2409180810fc22ab45598ab5156e31bc6678a9f1822295448b85d30ba20acc02d84b706520c5401e973b0cf6149457483490236049434e89d2824b11bc236816f024900f64f588bd0b6a18e401e851f01ee2572092c4ab0cf6049457f82e705c2428a092c0a30ec6160c1d888490e55047e05c800916b200145c186510b6a048c04087e10f0612dcb9d9420807b16d4637803c81fb2e84bc38aad199e31bc05c800916b22c5c2da80fd17320c4454f40fd8b6a048c04087e1000a00248bb8783038612dc2e8865109ce236c9d58b0881732e8405c86df02460204b9d8893155a333c5cc87e122ee070c6eb91cc817303f40408123000a02e45a2811f02962cbcb9d94ab2bee049444983f90ec61afc556924f05fa08146678ae91b1e0ec4775411f81fa2dac0b180fd017205b45cc8b6b000a2e0c5a2834902460204b9d88931556344c3a088931556344c2778aad199e31bc08d8ab318220f2433b8681026e2bfcac289d31782047c436902920da2f842619684823f533418a8317023e428c4e6840b26163a320b6cb6b01021c740b1d63329565ceca664125824602043f08763024a06f485d4125824602043f089710ec604940a58889183621f4377965b2b5e161432286490b0e218474f88da8297222460d832127721bbcb2d86470e921afc22a9540824b22247a781df217618f40558ca0817303f40408123000a2d145c18b17071a2ec45568c6f199e049408d80b9029658cc0808b2e8297179c5cc8b1717622aac5e7838d06220d645598c11155a333c0a5816315fe5d7470190291bfe10f44038bc11262428c836894919ae000404a41638fc21d8c39b858111b60fdc708853f206d052e5cc8b170cee04dc57f975d1bfe054c2bd817081732e6458b8bb115562f3c1c68d13156630445b580b90e822e6458b8677026e2bfc0f8975d0bde531a09bc7e108f904965a28b1717622ab4667812301021f848bb81c31bae384207ec00916b10206265888f156a29545568a5f00122d640028b83171e2e8436c8b45024604dc98e973b01022e646d687b512522f844d3812501fa21acb19814b15fe058c574816d162e0c842c181e71b021ddc0cd416d956e245c5598c1110522cfc1788d970d322f020b1c069281d03f652f80fd0f6a31bc36c8d7902c504965ac8aab1a261d045b54081800a5cec0048b59168a2e0c55a8a55026e4c745568b8f1742048c0b6812516b22e3c5568c6f1fa2333c43684bf17c2247449489a7156e245c5598a010db220a40a58aff01522c5c04080132b8a2ff46ec940f0a260cf435693ec81032ad44aa8aad199e05fc0408e0109825c820b6cab514aa4c745598a01155a31bc52f8eb6824b297c5ac8b8f17421b648de8a0d06220c5c58b80a9024a2bfa09bcaad199e31bc52f800916b200145c18b8f17422d146d6816d2e76046c3da8be10296247409b416d971e2ab46678c6f14be00245ac800517062e8436c8b452e7635e408d87b501fa058e82c8a0d062e483c2ea83372b65052e5568c6f10da297c15381d12b66173c855413790d62acc5008aad18de131c5fe97210d4e5b42092c7b503a2483cad9403d93d6174c01e914681fb36b407e4123800a08a208dd0792cd9034e3eb879f0f3a295cb3990fa800b132c069976d0009045603494b92c76278a069c0050a9200245ac8ba1171e034cb198b2f0db21674a558895155a297c6678a0d1af236b43da908b1b5d03f63da892081bf16d432e962c81a7535c00240b9ac660dbc59740a1864240b422a83bc8127222431693b92cb61822045cb2f06964372030c62d0c09011636d8bd8800b0014265402994be31bc506972b187d00160228009168a2d644478aad199e00a404580050126450c05080611a3e45e406985210b6a0b4cb908ae880c30fdc37687d716b201845f785b52e422ba405c90fb0e46070c2908e1105a62c5a05cc6190dda59cc267879d2e1a3ffc9a3953d213a163c30340a180122d648a1888f155a333c5a280a11a3e2cbc8bc80d30eb216d44ca8aff1a425c647a78d8f00c642ec24b9106814300245ac87d700c24ba42da909d2e422ba400cc619022d0016045804500521bfc0048b59174e223c55b89171566394c55689c5199e2d143b988c50126) (q (ReplayFast.packedGroup 6 0x9ec09182ef16d62bcc4d04025803a03540118005004a033cafb8053000a034471d845308a2547403940258046001400e81b7111e2aac6898b6b01aa2e0c96d92c309be01fc01295f7083e112c19094fd022633ec778888709a9009600280fb00a50076574839f003a00940118b8315d235f45568c6f003a2d642928ccf073e03540678b2f1b2a05b200ec02315d235f45568a5f073e03545d38b8f000a00745d093670f52392c25b814915fe048c43984830bc63b2408f401d80462e0c06a8b8f174e05f4afb94ab02fe00742a680ca803b2ba46be8ab514aa2aac6898ab31822394c5568ccf14be0e7c002821d02fe00745b585bb20024b6c96184df00fe03ec5cc86d7298a313c276808281f7548cb07874708a6547206acba700462c5c2d18575155a2aac55a8bcf14aa03549b38025171e2e845c184b714be392c3d48ccf0622001423195710b4a131407d812f024d03560118b8f01aa05945ac81c10ee62e9c2ba8ab314022ab46678c6f14be2c5c18885a31706231409b8b2f211601de2598eb724a63f4403b416583822e9c011857515562f3c5598a01155a333c2d18b83000a06dc09b95f7043a0edc58b800508c6014c2d281651906236c8a287a7023a064403a813f01f6568426295cd01c907060118575155a31bc5c181c10b822d620e0c005016e1dcc0118575156a29545558d13179e2acc7298b170622168c5c18ba708c606dc5b585bb24ae12ac33c85a525ba45c4680903f1c420a447eb40d58046070406a81372bed03560e08ae90aea2ab466785a3026e2cbc6ca80d502db2d645598a01155a31bc52f8b8f2b8a3adcb9040d5804607043b9800508c63fb409b800500a6032c37981650a9a320c06a888511b6451435f85fb10fa3bfc0b6881d1f4d070657480230aea2ad452a8aab1a262f3c5598e53155a333c63785a3162e2e0c808852516d62d640e095f7000a145c029862116f507065b5802317062e9c10e8b8f003a0c44002846300a61694379888500ca21f407d87a7000a014c37988db09060a64b86923c81f71694188879b04c23ccc9ed8f0e81df00143eb81c10dda450c0e48c83084a109c29880fb1ffe5bfc1ad87f681d30edc37587592ac225c40388f052ce6207c0c88645220a3d3c2b695a101d1003e007824901de144a0fdc5710a76329c30a803483bf00140d291431906134c298918881c3001420f80e11425075e0028c83084a121c3f78531212a39e412641c98dda4ee4444800507561f5c7ee91431906109423b884b27e218ea0e0c1cd08f6206c3b2419f92e245342f184d1033e42ec2a68715284d06f63eb8005090242ec71d8052807f00fc7ca41b596be12d20d2c7d7000a2084029419f800a01c446d855d1905060e002841f01c225c20bfc00508f6014a089c00508964a8a068c005274208243a390bb1f7a5474b0784a901a1033e002841f0896284c1908ef11e7e4a8c13c80cf0226043432380370fba009c37c879d0b221dc2039c6f3110e01ca0bec00509b2014a0bdc6bf02f31fdc0b9c971022600da0b8c07112e24f04b54416d800a015c9778971081204fc35f87970f2211fc91c4163a78201c209bc005083e236c8a2823d0a7214dc3cb8beb17ae4a8a065c5db0196177a011c005143a008a092c931178224145f0865921d1010e47f87071202241418c861d1262563c20082f704be0f646b080428047001497b802280ef131ca078ee500c64892011c12500460014474816316b22e9c5c78ba10db205c4742816d112a2ab409b8a7710d616d403b934882db0cac1cf816d15d105c60118163024a00940b7c32b073e09ec574416d832e529c1de4163971e2e9c5d087a900462d6400285a3112a2ab452f8ccf1b4a39149949501246904de0028aab1e863da45974125804600147d692f7174e2e3c011800511d22e8436c87a91ed252acb1995c52385048e36c8aad1556297c7a18e4b165e4bd457f410180522ab207ec5b51e89008e0028a1d0202001447480fd2402222401186110bb60e2c18f86c90da61a4c0cb8cf71825008e002864b132218447f18037042255142ed920111d2008c46a40fd800a4bdc47486a501fa0cac1cf8ae90bea187c27c88dc81fb03f400292f711d23da4b1984631fda52ac5b58387171d047e89e93d52176548a080c005143a040430885db000a4bdc25b962a823722143258611043104060808a1d0009040607e800511d23da497b883e81fb00144748f6925ee235450e88d9055a47e464186bd296502fe2da8c6f0ba6174487489eb117a02fc25e81d681a72f8449483b5178225e41a881ed03a902fe45e85b518de27ac87485d3120a35844ae92628103240404040958102022e33e95dd0d6102064a38bc1012a0bda01ecf4925762832004cbd909320d0a002c4cb000a5cec0458081024600f43e8800911262ab46378b59170616d432885d1096e03f4376872321f61d8c52b95f72312034ca1d8845017e057a07ed73b11262ab46378b59170616d432896e08117132c2d1803d01161bb40408123000a00245a28b5917062c5c2da88930ca22ab46378ccf0ba212dc87d918f03861d8c70880d307ee0402045c081000a00242658b5917062e3c2da865100a1020601e8123000a0024040808b01fa57dc07e87631a3d04064228c508117132c5a28123007a02040808005165e) (ReplayFast.packedGroup 6 0x96002804e80471b7c3be8d610f09007623090d51239002e0c78453092500160058d5f0009003e5eb84908017132c011801d0016003cafb80e1001e002c01195f70642044c52b876d11222ab46378005083e00745c1802516b216d432885251c9a2ba425b83ad04820a6c3948191194d0096007800b004657dc190811314ae09643b68891155a29dc002841f003a06f45d088bd0e3a2e647428db509b9003e005801d00462e0c5d38005001e009401f888f155a2acc6378ccf1ca630445ac8b99043a2e0c5d3800508c603bc2d28ba11d0a0d5c0a5829110722f7c8b58b2f056a014c78781a3208100fe00283ab03be0d5c0a580af2f822cbc0cf85ff05a21afa012cba7000a008c5c1801d0016003c5cc8463111e16945568ab315562ad46378e531822344c52a92dd16d6009457492b3165e52ac460803f16b216d432880df21d237f435a803d0cfa060201fc1a51c1651b45d04025974e16945cc821d000a118c292806516b206945d08e8517be0a4441c916b04a5003e1d581cd176660043fd858f0f361e9c3b2400b80460074005800f004a00fcafb8ba717422bfc58b85a303f62d64002841f1706236c4488ab31ca616947c5900515562f3c5568ccf000a107c18887a7194e1e6c130811d032204343ff813f00b633d488e821f21460d440a893e8807f002c5d085a3162e008c5c18ba7000a118c10e803f16b2224c5568ab318de394c608804317323a1459f8ef500a71694946916b08ba0a444d08f0f20b259b2021c01d0eb21bac2d18023007e224c5558d13155a31bc5ac8025001e002c5d08b1717062e9c0218b6b1f5a578c873805300ae1c940e1941d11b5015e2d18893156a295405b800508c61e9c3cd8397100203a48ac822c80a7008c5c18ba70b4a009400e8005001e0edc2b88005083e1e9c6538261032208f40c182df0b12122a021c7592ac21bac18885a31e9e22140219105186e015c0e1897125fe18f41fb88db0812330c3f5971080871bac5598e53155a333c0028463118a0f245f581b90ff6371c8b587a720725f9a01fc005001e0edc012800b003a008c5c18ba703f61694be0861506ae1d6441087a7194e0984213819100ea0b7c0e785e303b213443224025801e02dc0058ba1162e0c442d1802317062e9c0028463118a22f401f802515fe57dc44881bb155a2acc5558ab516d612ac8248e531a2629542dd92c3011e495c7ab8901071250dc8b58d0122e23f5a01fc8bd06222e0c5ac85b502ba19444498063155a2aac55a8c6f20923d5c5068bcf1a262954480812105e60252012c00b17422c5c18885a300462e0c5d3888f155a2acc5558ab518222f3c52a802517323a1454f8b3f1c263bd434f85c32bba58c2012c02317062e9c005801d111e2aac6898bcf162e0c445d08aad209229dc4f589c5117a003c05b85a3004a2cbc01f8b6b095619e42dd92c3011e458c7ab9257008500fe00787ad003900964478ab514aa2aac689800508c623140dd882116d612ac33c87a70b7634048b8879b24ae20048ac400f80162e842d18b17003a008c5c18ba7000a118c4628ae91afa2ab45598ab518de333c7298955004a003c57f808d2bee0f142d2801118be3e2c25b803f16b23e5493d84c3083203248328d82807f001420f81e511b6178c653914d027205841f8400f80462e0c5748d7d156630447298aad199e31bc0058b17003a1bfc5d3821d001e2d647ca806924f6070c149803f17323a1477a877903aa25d44bc90592cda24a201fcae916b201a437587590a7a040c6a187f5096e5bea007c21d004a008c5c18ae91afa2acc6088e53155a333c0058ba10b462c5c5d3800508c616940078b991d0a2cfc06e928d052245ac3d38f0f0ae23654597400f803a008c0028821194e003c2a680352f8100960118b8315d235f45558d13156630445568c6f00162e8458b801d174e40442928b6b16b2009457f95f71a922e647a786eb110a2fac9c284d1036900960118b831afa2ab458b831100162e848248ab514aa2acc60885a3174e1694032802517323a1454f80dd1dea170c3b0402580462e0c5d3800b003a35f45568c6f0a4a2d642d2821d162e2aac689901116d60c445d09049117a2ad452a8bcf1566280466785a30e5a1bac3ac800f049e1cc43928737096e00e40e1851319ea030405d869f05ee0d547ab928a801f221400e875900462e0c5d380050f4e329c3cd84270ff617a48ec81b90cc601ec858400b803a008c3eb800b0ae257da005c00b016e00743eb8b170b46008c5c1800508c606941db8b5911262acc50080250fae235409b8023034a1bb45c18ba71a3e169400781d7228500964498ab514aa2aac5e78ab318222ab46378311174e037c2da815d0ca2174403182f3011612dc1278b990b4a12e413686b5010207cc8ac400b803a168c58b802315d235f45568ccf007e2d640d2800b2bed0076012888f155a297c6798b8f00462e0c0128b59111e2ab44f58ccf14be007406a800508c623140298aff011a1db4afb81d1019e284c95993d90ca203c467e8b6a80a72e9c5c78023170600945ac888f155a31bc06a85c1019e52ac3b9888f156628045568c6f14be0014462825b00ee2e64873847b16d5009600e80d5174e2e3c0118b83000a118c0128ba10db21ea49148aff111e16943cd938b0292098440081cb03a6))))) (q (q (q (ReplayFast.packedGroup 6 0x74493292d11252249407b89a7067e103c5a2904d011a58e2064c005004a2e3c5d38bad014600242e386a511222ab452f8c9d0082186c8df8b2f1742032403387a715fe23340678e1681a31e64b8440cd819a0a12067d2650351032e03c8b2e819320443cc86d125d2119c0988748811b02343e98f4129be06443d240c186662bcc50640a3971e00140518bad174e019c7cb80c1000a2eb41478b82818300140338ba1175a00242e386a51122186c55640a3971e00140128009175a2bfc0e88891155a2acc52f8c9d12263cd48df92651252269c05182832452158477d904d10e212dc5c18011054e02ee574805b1d21028e0128005175a2bfc4488aad193a46fc52f92651e6a249466781d101462d142079323067e1c34057c4bb01ed028e0128005175a2bfc4488aad14be0f3c5d086f3174e20443d3879d0a2a327493291bf1e6a24a44d38ab3122607442e38463209a00944488aad14be327493291bf1e6a242c4af892513d6333c02c81d125a2004407b8671054e0cfc82988c924c502764789679213901ee096812f068d01ce31b810680a30654007404591e20eb40cb861f1d0e1d0c15e8036801300242654029804a16d401e4013800a02c2004c005002602c45ac8b8f002600240128081174e34945a24009971e00a402880090b461db41cf807715d100a65c780130012168c3b692f502de00944478aad00520104a2184c707b500a60028025111e2ab4a008ba52d1e0ceca078029237a1ef43df804480870eac02140138026132a00ec3e52a41004e5ac8b8f002601ccb9d85a306fe1db400e8043004a0e7c028888f1d4e2ab45598a5f18de0104500807b0cca025475b870080f72b6c9598b208087010c04e8014803b001403980130b465cec1cf876d06fe2b9c04e8005172e1b5c1cf8ae7170250044478aad14be014423492b303960cbc596801d00f5027610482ab08a63ef2039cb8f001302044498aad18de333c64e92e500e621c40044095804a1994198832d19aa2ca2039c02500e6224a004c86f0dba0022046c8110fc5002636d80f5001101ee0128e6c8027004c265406b882e19bc03591b680ef028c91883bc80cb00944478ab314022ab492991bd062e018e00f8921143223fc2d384bb09c6142a009c01316b1013e01284172e9a361a009c013171d012e0868f410095006e012839f111e2ab46678c6f1d4e3b9c7bf972124a612e418a831701ee23fc492841527463d62009c8290d4a013c00d8025098e223c0098aad10de1b7436d8a5f18de3274a079747237e2f6200dc0050d4a20a4a008b970dae004e4478dd9155a2acc0e881cb03a6297c6378029140221cc75b90590036246c50b971b253204bc927801280a301dc02886d7004a223c7538aad1566297c6378a0100ca3adc8de4051804a2d842d984c7111e3a9c028940f155a19b40318c9d075e00a203bc0052d1e50045cb86d700522ab42ac4029804a00a2039caad1af20196012888f155a32748df8a5f1d4e34fc490905924a60c5c907977526fd015e47883070756002ca5d94d1040a5984b04404f89962d640328057009e20a40398619011a2254556807b00820254591808300ed0256032804f00e6015c0468895155a01ec6678c6f14be571457f81d120ee30fc85588c9239901ee0028025199e31bc52f8b8d280235e403d408d910a20443ae84ff0cc605d203dc00515fa5cfc69e9077187e42ac96891cd0aae0a5c5ec4073971e0094039808100ca224c5568aab18de32745e78d13237e490c5b58fad162e03d4188947306a604aa039c08100ca015c44a8aad008201cc26c8b2280e702040328057112a2ab4020804f004a604444a8aad14be204441487c900e61e9c7a08f5903260fdc3d29447213501ce36881be80af0194027882900ae18640408f9700e6224c9c78aad16461f2403b4073809e019402b80810c32221441480730eba02747a8807b0107224c3e48aac810300145d6407b8c5a182203bc62d022d0196032973a80af2e3c02b804f00e600947cb8f5907ee103c5a283b7077501ce7cb8895155a297c2638f4a80af00145cf968f000a015c2c980658b46014c3b64057800a00945c6940102022252027c4cb16b2001402b85a3009e01944088073171a2b745858e7100d249cc9278893167210145568b2318de11ac9498fbb0c5a01c429c874880e7013c03280570b4601cc57486f3110a009403485a311262ab46378c9d199e46fc92192f310fa0c3c7008499177616e482c84c1124219b42eb4073800a20444428b1515ce01a4636889515fa2ab43ae84ff0cc631bc2a281b9213a1934858864912e1019600295c51049015e002804f0d4a015c5a68ad716ae35f4556861b00822d4426c8b1a80af015cc08876d112a2ab426c800500ca2c8c0208b8c80cb297c0328041288e2bb45698ced221901960028ae702662bf202bc16f00c9013e02784ca801f1074007404f96b22e3c02780570b462ba40338aff162e225c60b824480af00942d18b8f17423eb458b86d906222eea027c04f09962d64012807330225cec4498aad199e3274637805724862d145c78fad15d2103c08a4057800a015c5c64073ae760196054803e80af0014573973f16865c1403492de80a723c418383ab00160aaa027c0150c86010e183875d1ab500fe0028bad171e2bfc5d081d11831) (ReplayFast.packedGroup 6 0x14b964133804a4972098c02528e504be0128d88825b00947c9412b800a340a093c025275d048e012854a82430094921411f800a566a08bc02529d50456012926282270094a664109804a4cd2083c025274904060128dcc81f700947ac40f5804a2f1a079c025133503c60128a0c81c300142b540dd804a18fa060c0250c8102ee002855a8163001421740af800a10c2055c02511950276012878480cb0094466406380ca012c5eb862b00c5015e03881790a7214c413c8056807300e45c7409791e21844057862d0d9a1b2487681950b5233dc27e93d50bc9019604b804b29be0fbc3d08bea809b025c02595908073001402680b1004a001401c804d0012171c4488aad193a2eb45c18b45008218a405d86230a3a2cbc32a804b081225c429c853717d6019435f803701b205ac5c9874a80cb00145568bad00822cbc207810904f22c5c1fa8433060500e60028025009a0234004808101ba1b5c4488aad14be327407d804117062cbc31480bb124200e45b580652e5a1c2c46681cb018101964948a8b124224944488aab1a262acc6088aad199e1b5c41485c70ee600fc2dd8af30096025c3389591029a2c5a01fc025141a313c0b380f6807302ec4488aad193a18a40208b2f0dae297c07d8aab179e2acc6088913007e00e40328aff01562c5c2258889064202746a98ba103ce202463440ab9e6607dc0cd40658dae07448534039800a009436b8891155a297c64e80fb0c5202ec00f8a0b12522a2c4ea8997124a24840208ab3182229dc01c972d17423e3c3858efb03961a6492d4039804a1b5c4488aad141a25045978aab179e2acc6088ccf14be20a42e3877304ce019457f809d162e00e42198bd706a207fc2b481f5008e202c78889048073118c01c844506a207fc0fa804720a624140258097092e1f7a01cc7730dae20a40a0802b29a2202c7dd87351dea128482988ff0d2200e47a08539047902762258889250a02aca68809c81ab4acc57440bb804a1f143348e16807f0c4458b844b061e22445598c1112261b5c492892917c203dc54584972ee62bfc01f81d1214e125c44488911566304405d8bc109d63acc67281e70ff60df47dd965281771dcc4448829028200aca68880b1f76066cb2992a880cb21cc15380650bb9025e3e98096813b0eac244884b006e1be429a82c701761e72032c1d1126644b4b50849d11fd018e29b84ae809b1a9404680090b8e02040268b99174e009436b8891155a32748df8a5f0f7618947408cb9119a51640e5812f027606a202bcbeb2369013600280250102019435280090b8e015c06e86d711222ab452f8c9d199e03ec5a280410a3a2f1c3118b2f0f8a013402591230e8a25c474a94d10c662c5c2448036809b00944488aad193a2f1c3e28041165e103c36b8a5f01f6333c10e8f35009a24944c0806316d6184414681cb20a628341888337162e03cc7f185cd29a21222031c02511222acc6088aad0dae16ec8de8a0d062203dc2768eb3058607e202bc08100ca023400488f1060e038406e805701aa2dac44a8aad156601046088b2f29a61d1402587fb01e9015e06e80e100ca02040048c850dae297c6678041165e03a4574810116d6184404e8d7d1b7e2acc5558a0100ae199c031405795d23cc496b83110386015c58b4063804a1b5c41486a5124a03c48de8a0d062e03dc03184bb09c6146c49d410182022252078c87301e104060128aab1a262acc60886d7043a16ec4ce91bd189e400418884e9070903ee01287c7119a0a4c38540f592e21024a3086330a620d7204ec6111e82065420e809d290903c682981cb1c1903a647880e881df333c94b8f310275028e308888906420c9c05140e985d2200ca6f40e181021a9400485c711222ab430d8ba081bb02345cc40d58c5a058c05740bb8f4e1432057c6110c5a0184876888902e1019601280bb0102023435280090b8e22445568aab14be32746678d13237e2e6457f86d703a2499465c80af168a103c311828d067e01ec308887322462dac6248064815f00944488aad14be2e6457f81d119722e9c68b87a7225a32749328041165e46fc5598c111226118c06a8f35015e2f845b589a30c22413428880cf0a0a3f8c71240d58e8a144406740af804a297c0e8912d0dae327493291bf0b763cd450680af1249033e47894d110ba217c2d483688177020404686a50012171c05d40c99732429c58b975d062207c45fc8dff02a20cfc11593ff100e569a05dcf97172222449148aad0c362bda046c005004a1cb4004808d175a2e3c69287bb0c4a22445a28aad15662aac52f8c9d0082394c5e78dcd119a2cbc20b80bb0a9e154c932945921ee20ec3878aff10e20ae428192f505de2c5c4d0835127d2273c0a88444817700940028bad11222ab40208b2f193a37345558bcf1566394c6678a5f0b8e20a405886a50c3634945a287bb0e5a248405d8aff25ea2c5c18880c9051220ca064c92915163ccc7878f01101d02ee0e89077245212dc4389225054e5a8405d40a9804a1f0432f8e1681474274302408d800a00940518bad174e2e3c0648b83111e2ab45598aab14be3274667804112262f3c8df8629165e02343ae806701522e847c7851d162e1b6422c87b109762d141888a0d1242070c0e581e111fe079c02393e8811b00140128bad171e46fc5d38aff007e)) (q (ReplayFast.packedGroup 6 0x1e63e48b58806b058c00e8079010601f400287550dd6224c5568c9d006a2d6409f8ba11f5a35d431380ab0f6e0cd414b82d901e100d64428d270d362f5c2ca80310c7a02ca002c07902c600743aa86eb229e224c5568c9d00fa020ca6f80351df61e9c11d873120fe22146938bd7206204140024035817208ec01a87f081731d54375869b17d63d3a041c0792bed01f603e8a5720f901e60b1801d0eaa1bac414807911262ab45558ab518de32745e78d1314aa2d6409f80671c5a189c05580c3082a0ca45d08b2f0f4e1edc97a8597162e02f404180b8817b3eb45b595e30177064409d943281730694059cd2702e501e60b1801d0eaa1bac8a7836d0086224c5568aab193a2f3c0338b1700822cbca6f80471df61e9c398873717d65b741ff800d0866036cb3a40478eaa1bac0e481ba803b132c023801d01022e0c016c13f025e2d1200ec01d008e058c37f882908c62e645ac8081170604fc57f95f7112605e45568ab3156a060c0ae8c6f1226304452a829707ee0ca403c8ba108b24a5cac2817717c2416483289a322550076265804702c61bfc5cc8b5901022e0c09f918b112642840978b2f155a2aac55a8b4518de327453b80c3179e29540878627052e0fdc194807917421b7c0bb95bd252e273c26d9059005216dc7d6801d162e07d41a893e902a21114016880904ba048a03cc8290ee64c942a885550d5e174433b85b500f1022e0258b930f3e1e743ed86d104f214dc20e8f2c803b112c959801c80f3012c25785390a6e2fac3b54047808e132a031c1bf0a4e02f2023c163105201e40238b9901022e0c5a28aff2bee103c9e3815d155a2acc555866b0caa19a464e8ccf1822344c07a806316d6022c5d0958502ee13a434c94c7125a07ac3408af31aed022e0408b4501ea02ec37f88290ee6128c99287fb0c063422031c081168a2ab464e80f515562f3c5598c11199e2e6457f840f0dfe018c58b8311283e06bc1a681c5264a1a640694063864222249dc93850dde596c2098720808f01e40238893155a2acc64e8c11173202045c18b6b15fe57dc314806317421164ac280b909d21a64a6381e7011624b40bb8921082a03ea045c4e90d020e9c7638ae900fe33ea031caab1a264b74327804d162d011e2f3846300f2171c0b18829173202045c18aff2bee22445568ab315562ad464e8ccf122630445e7895514aa18a40318ba10dbe1a64ac280b32eba2c5c064831104420714045929709c6011c24240b3970602040b192b315d20044059865504c63bea031c08111222ab464e8629156a29545558bcf1566280437f88290ee61bb40318efb0bf24ee4992975d0aa2155481e807f18be142c33b8ae909be185430340b3a566112c19088892772306c377965b0e921c14bf18ef70d7d01e603c8893155a333c64e80b302c61d8c0408b83168a0104207862301ea2cbc32a87a70f5e1cdc39882330c8e10242c486a101b205ac0a59674817b1d8c3e78d070e622faa03cc08102c602cc2e386ff105201e45cc8b83162e2d144478311081e4bfc027812f156603ec14a866918222f8440993250d320ed203cc16301661d8c03c8893155a32745c18b2f168a0c8409780f50caa1e9c3d787370e621afcb2984552a7502ce04081630362032c0598527017a13445f58d07017102f605981b102c61d8c8c780b991262aac5e78ab318222e645c18ba116d62c5c36f84e901ae0c4459f86990e7216fc2de81f51c82305448091311d8d02ce0b181b101960c1c3b180b30172134c26881bd002a224c5568ab315562ad464e8c11179e29545cc8b8317422c5c3148311167e1a6404581c90fe21cdc0e5901c81173bec32a808b0179072e2688beb09a6537c0e4864707de009c23c8f548393043429f41bd8c2a06f403a896c837b1d8c3f8836d0e6e4c4205cc1630362032c059876311262ab45598aab156a32746088bcf14aa2e645c18ba1162e18a41888b3f0d3211640dd887b0dde1bc430581c30e2e4bfc05c84150caa022c49741bb91262ab466787270386111c67a40b98c8e178c3d7805b0d7e02e44f140b3860e1d8c37687cf231e06ec39b873109a6086c5f594df06da003405983ef002a11e412a41b182c6032c0e081bf037a112c1d583070ec600542a682551cc610b40d884f10bb61c6426984d129be0db400683f083830c8422583ab0ec60b7439b87312c8a59f49bb96750e460034269836c837f1d8c37687cf231e1cdc39884d306da0034ac841bd8642112c1d5876311124acc4258cdd27e2341c3988f390fe210749038ee907e106ee37687cf077d058e01c84ca826b1d14025878d0269018644486110c5a058c03041b9832e200ca6f80270b8a56840e741b78896065c40183ad0e5d028e051844b004a13ccbb941b587e2453490040f3a17e03ca0d9c6f30e8a1e34a8e803717ae292413c84b10a725ab2012c32111124a141938d4a80470094011403d804a00f20d5c0250edd06a601283dc800b00140d941a5800a15e20cfc0251e69035e01280d6833700141af4191804a3d5a0c1c0251c2d0606012837a82ff0094723417d800a0c320bcc0251d4d05d60128d2482df00947d1416d804a3a520b3c0251e91059601281aa821f00140874161804a494a0aec0251b0d05360128e60829700146b14149800a0daa09fc00529e904ee01297d2826f) (ReplayFast.packedGroup 6 0x16341b8873f10f2221c12183ed08663edc555807880c700fc0b18011000a00bc3aa8061078a0044002816300c601e644984ca80c723c43aa8aad193a02047ad87a70fe201940ca83f7091e346424a40618dd6221c60d887d0d5640ca01fc16300220054002800f005e30bc478914f0eaa1bac021830706da0e3c43281950f4e16a401b862f00a2081ca4282f50bda178c02d93010866213401f4045810232a42808b2e807f0e540cd402f985e23c43aa80b500924e0200ac4cb02c60014008800f002a20a44498aad00f2020200ac755110a1bac3088f1b002a1a54304815b28d6419ca42907e802b3d3c3aa88850f2a2a943088f1b25de4802008c4cb001e058c008801501021bfc4148b99168a2dac20785bb09d2223c0ae80fb155a2acc5558ab70cbe198464e8ccf1822344c48b8c491aee1a140228931178200bc4968be1151605dc301803e808b103c34e82c30c064c92016cb590cb604ba00ac011001e00140b18081168a103c448815d155a196c6678b590c2200542ef805b0291004601a800f000a1a940b1882911e22e640228b6b0b7600b40a0844915fe005c274889515662aac3278913140230446898b17189238fc03f801115d206dc04b402d96d616ec0408b99112a2ab45598aab18de244c5008c111a26312471f8d7700fe1a140168b590cb6321c583805b032e01d495b8aff075a193c58b402d97322dac27486a5105202bc0168ae915fe0046bf2801103de29fc39d40458102003c0028061015601145ac8ae90cb64902030c163000a003c01a808111e201845ac865b0b6a22547bf8aad15d231bc66792b3032e01d415780df1dce43a42e88b1715fe211c25c831107ee441c19f406180c2022a016c8f1015a018c18394df01660654bbe802c816702b43f8802703ba0942016c3070ec602b44788037005a16a47b28f60815f23c430f81b701d2065c401801729be06e442387e5060a0a2c01b40458d2a063c478804481571a540c788f10c221b3204ec4950922112c1e2408b8c221dec4788d312206177c01b8bd709fa0bfc9b1848d00a244f4b6483c480c318443bd88f101d234c488185df17ae2fac8a683ee805b1fc43b1836d0dda3d7a00ac7570eb5003e2658163001e00140258745005a0054617808b00c21d5437580ab006e02742e483c3016601f405c80af021a08f42f582a510f249fa05cc97100e2043474940b3840e4dea055c7550dd616a431980ab12e2453c0868217004d00b63a2802d0166027661786eb0eaa00dc2e4809d0116018405580af021a08f415290bd10f21d347bd824307e902be3aa86eb0fe2101c16682cb05f20b2443c80af07d902ce3aa863301571bac4b88071021a59cc40f409d80c21d5404e8037040e165c17a87f1217a08f204ec6330eaa080c4b8810d0fe1022e3a288f10eaa30bc04581950139022e4788755185e022c04ec7f110ba217c2d58f1e811723c420e87430e2101d647880ad29be0ba2030c7550dd6221469380610d361d143aa86eb07221652030c7550dd6349c44293330e8a00da025c0cb010100b68a7861f0092177c83f8c2900ea0672007c00f0995006e53b87030139003e01a802d000a1a940b18b9916b202040078b45081e006c5b58fad0736224c09780fb155a2acc5558ab70cde3044689891700962e8436f95bd02ee4a5c52180f709da17f492f8153189e1a1a025c7a70dfe20a43b986ed0f1a1fb485993250a6214e401b8287270e18dc01384330cfe1d2200dc005190a18b40408b45081e1a9464e8ccf0c4625c40258ba10dbe01845ee8ae900d20d8400d4061999e020458b81490622172c94b400f96b22e64352808b1742003c36f8aff00c22dac7d6889515662aac6088d132b0a313c3a0939f02a638fa030c08b174202045ac86a510520184574889500d200445568ab3156a333c5008c1112aa4474ac286990132031c0a29601178224c427190d501ee4a5a04bc44b11e2065c1d68cfb1d0e03942478215027a4fba045c6ed0f9e1e345eb808b0e8a5342030c62d11e2065c022c6190d9900d604080cb099500b6265802d000a058c2e386a5173202045a2840f02ba22445568ab315562adc64e8ccf00823044689891701ea2cbc2ab8035008a2dac5d0869d0d321ee4891804f02da049c43985f313a5011601a8745026a1bb43e794d10a4e1b44b56403580c21844900862d012e00d403880450f0e4f0495580cd0c0d025e03080838c2218b40b84073809230a43b18736808b1fc409c9484806b18443168c2902e100b62658081000a058c01680cb002e23c404b8745006a00dc17f805117ae1fc40228527270a30a41e28493091a1deca6f86c50d76134c2b3852d0e91011647880350e8a00dc17f8051008a112c19088f10fe2011c2d584d305aa26642f14047a9be009c135815e806b16a43198f6100e21fc4294858a805b00140b1802d11262ab4088800f860e02b447894df0e7a1fc40ca8743001d00b63b180ad0dda0074039836c803b1f3c067400589962e0c00e800501022d1432a812e803b00140168083000a058c00e87550dd601f404095f7168a5adc2078b1725fe011c01a4083800a020c016c02d0101020e0028163003a1bac8a7836d0102019c5a2840f01f6224c3d38aad049e01040e48b2e800b00145c14035838630e2002c0811052001401a8893155a))) (q (q (ReplayFast.packedGroup 6 0xec71f401196fa1a1434b400b805222445558bcf001e032c1e4846300222bfc5b5800b162e5d7418897e101223bcc701400b801e2dac0088aff005222445568c9d02022aac6898ab31822394c0658039001a0c84225800b16b23eb4090813300862484492801b0efa58bc07b890517b24284ab788c90e82433c0a9805e80371fecbd88b7d0822050401a4011805222445568c9d02022aac6898bcf15663044667800f019600e437f800d08c608745b580110a4e2c5c0b6801b16b204cc09886e10029006e58b8b6b07924e146148ca915d233341a781551de5004600680290072032c0078b6b043a22445568c9d02022acc6088ccf18de2aac37f83210896002c5ac8133002258bc0bf8015925224944bc80f702261b8c5ec81d5068500463fd97b1082200fa005c44b16d600141ab8057001613a433b87fb2015003e5cc800d0196006c01183c90052118c44880a9155a2acc5558c9d1ca6244c6088bcf0202067c0078aff2eba2c5c0f88be106220d444e88151088a3bcc786913900221cea007c891155a32740cf810115562f3c5598c11199e02a401c86ff043a2c5c492831102ce00545748033001e2d62019c6190ef600ca00ac31117c2005401340338b8e087437f80b7004a10cc58b892912160c444bc894306a220540fa81d519e900963088197076e5da43c3401b9732003431680cb00462244556802515fe2c5c00d83111c0610cc02b4025805222445568c9d02022aac5e78ab31822333c006862d0196008c01c86ff043a2c5c188816d003600bc0198ae916b249ec099804312520054137401b800a3a14b278ba10dbe006a011c023173100762da801c8047032c959800d007200a44488aad156632746088101004a01140cf80a915fe2ba4011804791120662011ca77000a3a14b278ba10efa008c18b80ee808b003401480cb11222ab453b80050c5a01c428a80452c9e04b45d040458c5a25c4086817b0ee21e340234043820204cc0908be0804b22445568c9d0202112cbb980a3092e2d640998121124a03dc0078024807f1d1401ac78d006d00ce3088093010500961d5844b109607a4012402f876e065c20d91eb083a1e92014c005174d009e494892512f20754b508904802b07d477a8355010a2df2008c5071071003e32d90a100510036002801280171bb422583211da609cc00587d909a614c405385668017053cac84005800a167426580050016168c021876c8017132c0058005073e1db4b9d8ae911e20c1c00285a3196a065c4c881ad0b521d8c004861f0da5002e2658005073e2ba400780050eda0034b9d85a30022002c0408b9917062d647d68ba1012a1b7c0b0400b801a00142d1973b0eda003c008856d06fe002c3e786ed0ec60c1c225845b29a2027c0c58fbd01da08dc39240118382002a007c005001a5cec2d1888f155a2aac6898b8f01022e645c18b6b0dae010496e81a9165e013409b400d899600145de80050b465cec959800b80aa0202002c00f001a002c002808109962d145ac8b171cea327c5d84005801e005400680fd0102132c5ac865b000a3dfc57440058102003c00a800d01fa002c58b831116b2132c035865b006a0f240b18011000a01d403e8ba1112a042455686e7004e1ee405f40278cb632740c894ef017d007632d8df68017002c006800f0102132c0168b448017003400a81630022001401a88f100160074229818f0066014c44387550dd6185c107808720fe30dc61c810300a2210c6a6401d910e1d543758c2f0b92550c2a3803709ea1634a8386c88017014c4788197075a3a1c00e803308a6027c005848f256e0c1409e810b0161007644387550dd630bc01b81e32a8616a410784f510ba59143f8806f256d003600a816300221d54375800f000a453c00e800d005e011403e83c1007e018408e87f11872009c09580490e620a740188beb2859018604084cb168a2dac58b8aff15d22e84449812f081e02241888cc5155a197c824818700ba441a024cc2f229e1d5437587f11872009c39892ab0546085c5f58ec30b523dec140403f802e00fa022c00d003a058c008914f002a1bac00780050dfe0db408e80730102132c5a28b6b162e2ba40338893025e103c2dd808906222e845568aab0cbe03ec0c8834d030e2f3c68987b925f2034a017c00d003a058c0088015000a00bc00b83c10a3200fe01f914f0eaa187c9ac81930fe2009c9558c28805f0074006917902c6005400280730089003600e8163002a00443aa86eb000a221c01780490642003422b8061078e1a3c1bb903309a20292030c033110e453c3aa86eb06da3384104876503120df40b48840801b00740b180110dd6001400a802f110e0124374875509b20c848a78c2f006e078c0e695430b52083c27a8217206609fc01380e3001a5b743d3967506c60fc41fb808101f6132a024c1630022005400e8755110e1bac0248ce11766205c3b2960310fa1e9c2f1830f00b6053404040498eaa0182017c755110e1bac30f80490e6241fc1389645061259f40c6952c803b00440b1914f000a23c400e818f00c600bc01a8449089e537c3724063a29e1bac30f803f2eb20db201fc61f0eaa005c02480b50e624aac073402f8eaa014c030401d800a23c40b18011229e00543aa86eb003a00bc01f806329be08ec3f88195108e027401b88551ec2) (ReplayFast.packedGroup 6 0xcb278041165e2aac5e78ab31822333c01c804716d6001c027832500f60c5c17682e50765001e0008b45000a2e9c6978ab318221674040840f02ba2adc48b8aad193a040407a87c1000658bc2e386a5124a448c07b85bb0bc200f401d8e5680075fdc0a3812917c1000626580810002000c2d1876d25ea0152001c005001a1a94231800900062e9c5748aff11262ab455a8c9d12aa001c5ac804302f2259c0194007800a2e9c0038b6b00062ba44498aad193a040455a89551556344c5598a011226333c0048aff00b22cbc000808d001a1a942318017001619e40cf900117c2259c5e0818505c634ec7d8805d066e441c24f816e8017171c35281b30e3a593c58b818302da448a001c00b0012001c0028ba716d62bfc2dd889100b22ab40548c6f193a27ac080819f003e242c505895f001e2d6432d9293252a38e4b428115066a060429186830005003e0028ba700122bfc4488aad193a040400580a9033e242c4af892512822f844908aab1a262f3c55989131ca627ac02c8b2f000e2dac2dd80b70002023400685c70cf2004458b831101e2003c5e08f3323423c340f6805f011e08ac07f910700da1294ab788c901b9004630f81970ef60a6a005c00d032e00240008007000a1a945d38b6b15fe224402c8aad15662aac5978c6f193a333c729891314022f3c689800b02022c5c188816d00363eb45ac80191dce010c1a98bc1148a468478681ed0d0e004200dcba702da016459786a50b8e187c0d985df0bb6593c02d84b7030633d489180eb0a9e089a00cc00716d63eb40028ba711222aac689800d000215a497c839717ae01fc3d3964f01a218dc3f3400b875a221c659810b0136083c0f4964480130024000808d0eb2001c002800d174e2ba45b58893155a2acc5558c6f193a333c0208e5314022f3c6898101165e4bd458b8ca90622022479893e905ee079c00c800b200202a433c892e80332dac7d68b591dce17cc97c892e80172e9c35285c70366593c5d081832246153c8b585530ff63e4428540098002001c046800d032e002410e8005174e2c5c5b58311111e013c5568ab3155632744f580411ca62f3c6898101165e00642dd80a90cf205bc0058be1003e24845058959001e2f0479991a11e1a023c41994b701fe23248d780dc803331bc5b58019005e3eb45ac8ba11dce0d4c05d4019876e1d6461481d9060202d2004c7590dd6001444392f5041207342d68bb31f7a404c4e584a92a3a00dc0be811f038d001e003837f0b461db40008885001a050c03b8209001218443258fe3132200dc42593f105f613dca5d8605297a071c360848c800f0064003802900460034352846315d22c5c00e831116b22244054804f155a2aac55a8c9d179e25540808be112ce0fac00d802115fd006e0068005000e0064574801d16b21844000808d11222ab40208b2f0ef6192c375875918fe006a010d5471a75006e00680010c22192c5eb88851e8e06d4561803680330004006808d000e009c4498ab512aa2aac5e78aad199e3274011862d00521bfc44286a508c601040808ae9162e2d6459780691f2a49ec188816d008604cc1fb8967124a0fac0198977018a075403f81a10346183c1a884f70866191cafd40178f8216840c1855318bd001e000800d011a005c0148023162e0c4444880a9009e2ab464e89eb00820404597801f1216282c4af800716b216d432d8e4d1c7235d40c081150ae6000a003c64b000e2f5c00d4017801a00044488aad0082006459740078c32065c442864b0f0e1dec00b8bd70f860084135803107e2001c08c955707cd0066316801880470004006808d004600940158ae9003a2d62015c001001a02340118143110a18443258fe31322224401b8aad042201045748b2f15fe0c841be807f2a8e3312012c001001a023401481430d4a118c4488aad156a32744aa8025005605e4021896715fe00ce0348345013100ae000808d001a008c5ac80278c5a001408d9200804b2ba4011c14307d1006e30c877b004900060408b99005200042d18349001a00143b6839d073e006c02a80d515d22dac2dd8023171e223c5568ab315560d5c6378c9d1822344c27486971c7e04040cf8c4902ca1a1403f827710b24a1437081e70e761fec40297d5024a02d45ac40238dae1eec0d58ac500ca0cb419c80f2803700041cf876d0b460034002805515d2028400d802f06ad006e0008029171e1b5c3dd81a91a5100060008b9880230f34115808f220d003e34280911f99002e97f815900c9000600780cb079200e437f802908c622445568ab31556327466789eb18222f3c6898101001602a40cf80231242249400884db16d616ecb1780f7007a045c078802b003600045bb8b168003000449280f71216250c494897917c2274457581d5002a009c047803319e9006e000892501ee24a44bc86ff043a006a019c81523421112008c00b001e00a45b58891155a32740cf80a902022f8400880288047118c1e48891155a32740cf80a902022acc60889eb06922dac2dd8be1124224944e8898f09b6008c57f80112c5e1df407b8905022e09a401584430d2e1a0c5e082e303de24e2015c5bb00561a1407c85230181008e4488aad193a067c08080a9007224a44bc892517c216ec5558d131566304466786ff043a0044b1780f7007a000400dc1d50686)) (q (ReplayFast.packedGroup 3 0x184418888508013000c000973b00721c74065400780022d12001c4cb000a0004003857700721bfc0408b99174e2d1458b8d2f081e0c445568ab315562adc1a6815d25fe013c64e8e5318222f3c48b810101ea0d643e08003124a2f8477a8977178207540f884fb23b9001e0068005000202042ce8b99174e2d1401c81751a5e103c5568ab3156e057464e8ccf0082304448b810101ea2cbc3d3964f0f820c843768003000e2d6432d866f0f1a24943f6853900122dacb17801501ee1df4b4940098dda18b40ab817b0e9251e40ed8fa8800f00042ce8005174e2d14040840f02ba34bc55b8917155a327408080f50f82) (q (ReplayFast.packedGroup 2 0x333c207800b0012000c01c86eb01c2004c0258b59005a2c5cb27831101a21e646968637031a1fb42bf86ce801700a400580012e7600e42e38009000e103c37f800500262dac58b86a5111e0c440ae804f25fe2aac1a6810701f62f3c3e0912302de19e40d380d280170004b9d8009000e103c0028013162e) (ReplayFast.packedGroup 0 0x2658081000e0014000973b11222ab464e80f50f4e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h58 h59 h63 h64 h90 h100 h105 h110 h122 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u26 := (R (R (R Z4062 u63 63) u90 90) u127 127)
  have u36 := (R (R (R Z4112 u63 63) u100 100) u127 127)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2810,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z3656,Z926,Z926⟩,(R u26 Z1486 26),Z2214⟩,⟨⟨Z477,(R u121 Z3028 121),Z477,Z477⟩,⟨(R Z1054 u69 69),Z3817,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1624,Z2389⟩,⟨⟨(R Z602 u5 5),Z3319,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1200,Z4063,Z1200,Z1200⟩,(R (R Z1797 u67 67) u100 100),Z2547⟩,⟨⟨(R Z760 u8 8),Z3505,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨(R u26 Z1376 26),Z4145,(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u71 Z1991 71),Z2713⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2854 u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,Z3708,Z954,Z954⟩,Z1516,Z2265⟩,⟨⟨Z507,Z3087,Z507,Z507⟩,⟨(R u70 Z1093 70),Z3837,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1655 1),(R Z2433 u127 127)⟩,⟨⟨(R u6 Z638 6),Z3372,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u121 Z1255 121),Z4082,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1874 u5 5),Z2586⟩,⟨⟨Z792,Z3545,Z792,Z792⟩,⟨Z1392,(R (R Z4161 u63 63) u127 127),Z1392,Z1392⟩,(R u36 Z2023 36),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2888,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z987,Z3749,Z987,Z987⟩,Z1546,Z2302⟩,⟨⟨Z538,(R u57 Z3124 57),Z538,Z538⟩,⟨(R u7 Z1127 7),Z3874,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1701,Z2471⟩,⟨⟨Z686,Z3415,Z686,Z686⟩,⟨(R (R u26 Z1292 26) u58 58),Z4099,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R Z1904 u69 69),Z2625⟩,⟨⟨Z840,Z3583,Z840,Z840⟩,(R Z1423 u90 90),(R u57 Z2081 57),Z2767⟩⟩,⟨⟨⟨(R u26 Z427 26),Z2908,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨Z1022,Z3778,Z1022,Z1022⟩,(R Z1586 u127 127),Z2339⟩,⟨⟨Z569,Z3302,Z569,Z569⟩,⟨Z1168,Z4027,Z1168,Z1168⟩,(R u36 Z1748 36),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z723 71),Z3456,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1353,Z4126,Z1353,Z1353⟩,(R u70 Z1944 70),Z2684⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z3618,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,Z1460,(R (R Z2167 u105 105) u122 122),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2819,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z3666,Z933,Z933⟩,Z1491,(R Z2219 u105 105)⟩,⟨⟨Z484,(R u121 Z3041 121),Z484,Z484⟩,⟨(R u6 Z1063 6),Z3823,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1629,(R Z2407 u63 63)⟩,⟨⟨Z612,Z3325,Z612,Z612⟩,⟨(R Z1210 u72 72),Z4069,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u36 Z1812 36),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z769,Z3512,Z769,Z769⟩,⟨Z1380,Z4149,Z1380,Z1380⟩,(R u71 Z1999 71),Z2723⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2859,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z972,Z3715,Z972,Z972⟩,(R Z1528 u90 90),(R Z2273 u100 100)⟩,⟨⟨Z516,Z3097,Z516,Z516⟩,⟨(R u70 Z1100 70),Z3854,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1670 65),Z2439⟩,⟨⟨(R u6 Z648 6),Z3378,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u121 Z1261 121),Z4086,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1880,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3563,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1400,Z4165,Z1400,Z1400⟩,Z2045,Z2754⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2894,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z993,Z3756,Z993,Z993⟩,(R Z1560 u63 63),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R Z552 u44 44),Z3178,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1139 71),Z3878,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1710,(R Z2482 u110 110)⟩,⟨⟨(R u7 Z695 7),Z3425,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1322,Z4114,Z1322,Z1322⟩,(R u6 Z1914 6),Z2641⟩,⟨⟨(R u26 Z850 26),Z3596,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1428,Z2122,Z2776⟩⟩,⟨⟨⟨(R u26 Z437 26),(R u57 Z2923 57),(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R Z1029 u5 5),Z3784,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1595,Z2343⟩,⟨⟨Z576,Z3306,Z576,Z576⟩,⟨Z1176,(R (R Z4031 u63 63) u127 127),Z1176,Z1176⟩,(R u36 Z1754 36),Z2511⟩,⟨⟨(R u71 Z730 71),Z3471,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1357,Z4130,Z1357,Z1357⟩,Z1958,(R Z2694 u100 100)⟩,⟨⟨Z900,Z3623,Z900,Z900⟩,Z1468,Z2181,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z2833,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z942,Z3680,Z942,Z942⟩,Z1496,Z2250⟩,⟨⟨Z493,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z493,Z493⟩,⟨(R u6 Z1073 6),Z3827,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,Z2412⟩,⟨⟨Z619,Z3333,Z619,Z619⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4073,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R (R (R u36 Z1824 36) u44 44) u52 52),Z2568⟩,⟨⟨Z777,Z3519,Z777,Z777⟩,⟨Z1384,Z4153,Z1384,Z1384⟩,(R u71 Z2004 71),Z2729⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z2880 u52 52) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z977 u52 52),Z3721,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1533 u90 90),Z2277⟩,⟨⟨(R Z524 u67 67),(R Z3101 u122 122),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1110,Z3861,Z1110,Z1110⟩,(R u65 Z1682 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z656,Z3385,Z656,Z656⟩,⟨(R u26 Z1272 26),Z4091,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z1886,Z2607⟩,⟨⟨(R u65 Z821 65),Z3569,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1409,(R (R Z2063 u72 72) u100 100),Z2758⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2899,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1000,Z3760,Z1000,Z1000⟩,Z1565,Z2330⟩,⟨⟨Z557,(R (R Z3184 u58 58) u64 64),Z557,Z557⟩,⟨(R u71 Z1148 71),Z4017,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1727,Z2486⟩,⟨⟨(R u7 Z703 7),Z3434,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1344 u59 59),Z4118,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1921 6),Z2645⟩,⟨⟨(R u26 Z860 26),Z3608,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1449,(R (R Z2138 u44 44) u58 58),Z2781⟩⟩,⟨⟨⟨Z451,(R u57 Z2927 57),Z451,Z451⟩,⟨Z1037,Z3791,Z1037,Z1037⟩,(R Z1611 u64 64),Z2351⟩,⟨⟨Z580,Z3310,Z580,Z580⟩,⟨(R Z1186 u8 8),Z4037,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R Z1772 u3 3),(R u121 Z2523 121)⟩,⟨⟨Z743,Z3477,Z743,Z743⟩,⟨Z1368,Z4137,Z1368,Z1368⟩,(R u7 Z1968 7),(R Z2699 u100 100)⟩,⟨⟨Z907,Z3641,Z907,Z907⟩,(R Z1478 u125 125),(R (R Z2191 u44 44) u59 59),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2839,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z949 u67 67),Z3696,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1505,Z2256⟩,⟨⟨Z501,Z3083,Z501,Z501⟩,⟨Z1079,Z3831,Z1079,Z1079⟩,(R u1 Z1644 1),Z2421⟩,⟨⟨(R Z628 u69 69),Z3341,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1229 57),Z4077,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,Z2577⟩,⟨⟨(R Z786 u72 72),Z3531,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨(R u26 Z1388 26),(R (R Z4157 u63 63) u127 127),(R u26 Z1388 26),(R u26 Z1388 26)⟩,(R u36 Z2016 36),Z2742⟩⟩,⟨⟨⟨Z368,(R (R Z2884 u52 52) u64 64),Z368,Z368⟩,⟨Z981,Z3735,Z981,Z981⟩,Z1537,Z2297⟩,⟨⟨Z528,(R u57 Z3111 57),Z528,Z528⟩,⟨(R u7 Z1120 7),Z3866,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u36 Z1695 36),Z2467⟩,⟨⟨(R u70 Z670 70),Z3401,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u26 Z1280 26),Z4095,(R u26 Z1280 26),(R u26 Z1280 26)⟩,Z1895,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u65 Z832 65),Z3575,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1419,(R u57 Z2074 57),Z2762⟩⟩,⟨⟨⟨(R Z417 u105 105),Z2903,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1004,Z3764,Z1004,Z1004⟩,(R Z1582 u127 127),Z2334⟩,⟨⟨Z563,(R (R (R Z3207 u110 110) u122 122) u125 125),Z563,Z563⟩,⟨(R u71 Z1155 71),Z4022,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1743 u66 66) u100 100),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z714 71),Z3441,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1348 u59 59),(R (R Z4122 u63 63) u127 127),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1926,Z2677⟩,⟨⟨Z875,Z3614,Z875,Z875⟩,Z1454,Z2158,Z2785⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),(R u121 Z2938 121),(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,⟨Z1045,Z3805,Z1045,Z1045⟩,Z1620,Z2383⟩,⟨⟨Z593,(R Z3314 u127 127),Z593,Z593⟩,⟨Z1193,Z4044,Z1193,Z1193⟩,Z1789,(R u121 Z2531 121)⟩,⟨⟨Z751,Z3495,Z751,Z751⟩,⟨Z1372,Z4141,Z1372,Z1372⟩,(R u7 Z1977 7),Z2703⟩,⟨⟨(R Z919 u3 3),Z3651,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u26 Z1482 26),(R Z2196 u59 59),Z2805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2812,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,Z3658,Z928,Z928⟩,(R u26 Z1487 26),Z2215⟩,⟨⟨Z478,(R u121 Z3029 121),Z478,Z478⟩,⟨(R Z1055 u69 69),Z3818,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1625,Z2393⟩,⟨⟨Z607,Z3320,Z607,Z607⟩,⟨Z1202,Z4064,Z1202,Z1202⟩,(R u36 Z1800 36),Z2548⟩,⟨⟨(R Z761 u8 8),Z3508,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨(R u26 Z1377 26),(R (R Z4146 u63 63) u127 127),(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u71 Z1993 71),Z2719⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2856 u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,Z3710,Z957,Z957⟩,Z1517,Z2268⟩,⟨⟨Z510,Z3088,Z510,Z510⟩,⟨(R u70 Z1095 70),Z3839,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1656 1),(R Z2434 u127 127)⟩,⟨⟨(R u6 Z642 6),Z3373,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u121 Z1257 121),Z4083,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1875 u5 5),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z795 1),Z3546,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1393,Z4162,Z1393,Z1393⟩,Z2025,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2889,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z988,Z3750,Z988,Z988⟩,(R Z1557 u63 63),Z2317⟩,⟨⟨Z544,(R Z3129 u63 63),Z544,Z544⟩,⟨(R u7 Z1129 7),Z3875,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u36 Z1704 36),Z2478⟩,⟨⟨(R u7 Z688 7),Z3417,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R u26 Z1293 26) u58 58),Z4100,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,Z1905,Z2626⟩,⟨⟨Z845,Z3589,Z845,Z845⟩,(R Z1424 u90 90),(R u57 Z2083 57),Z2768⟩⟩,⟨⟨⟨(R u26 Z431 26),Z2909,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R Z1025 u5 5),Z3780,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1587,Z2340⟩,⟨⟨Z572,Z3303,Z572,Z572⟩,⟨Z1170,Z4028,Z1170,Z1170⟩,(R u36 Z1749 36),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z726 71),Z3467,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1354,Z4127,Z1354,Z1354⟩,(R u70 Z1947 70),Z2686⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3619,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,Z1462,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2830 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z3670,Z935,Z935⟩,(R u26 Z1492 26),(R Z2220 u105 105)⟩,⟨⟨Z486,(R Z3050 u127 127),Z486,Z486⟩,⟨(R u6 Z1067 6),Z3824,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,(R Z2408 u63 63)⟩,⟨⟨Z613,Z3327,Z613,Z613⟩,⟨(R Z1212 u72 72),Z4070,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R (R (R u36 Z1820 36) u44 44) u52 52),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z771,Z3514,Z771,Z771⟩,⟨Z1381,Z4150,Z1381,Z1381⟩,(R u71 Z2000 71),Z2724⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2862,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z973 u52 52),Z3716,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1529 u90 90),(R Z2274 u100 100)⟩,⟨⟨Z519,Z3098,Z519,Z519⟩,⟨(R u70 Z1102 70),Z3858,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1673 65),Z2444⟩,⟨⟨(R u6 Z650 6),Z3380,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1263 u90 90),Z4087,(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1881,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3564,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1406,(R (R Z4166 u63 63) u127 127),Z1406,Z1406⟩,Z2051,Z2755⟩⟩,⟨⟨⟨Z391,Z2896,Z391,Z391⟩,⟨Z995,Z3757,Z995,Z995⟩,Z1561,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R Z553 u44 44),(R (R Z3179 u58 58) u64 64),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1142 71),Z3879,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1718 u2 2),(R Z2483 u110 110)⟩,⟨⟨(R u7 Z697 7),Z3427,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1330,Z4115,Z1330,Z1330⟩,(R u6 Z1915 6),Z2642⟩,⟨⟨(R u26 Z854 26),Z3598,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1430,Z2124,Z2777⟩⟩,⟨⟨⟨(R u26 Z440 26),(R u57 Z2924 57),(R u26 Z440 26),(R u26 Z440 26)⟩,⟨Z1032,Z3786,Z1032,Z1032⟩,Z1608,Z2345⟩,⟨⟨Z577,Z3307,Z577,Z577⟩,⟨Z1178,Z4033,Z1178,Z1178⟩,Z1758,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z732 71),Z3472,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1360,(R (R Z4131 u63 63) u127 127),Z1360,Z1360⟩,(R u7 Z1962 7),(R Z2696 u100 100)⟩,⟨⟨Z902,Z3629,Z902,Z902⟩,Z1471,Z2183,Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2835,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z945 u67 67),Z3682,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1497,Z2252⟩,⟨⟨(R Z495 u3 3),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u6 Z1074 6),Z3828,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,Z2413⟩,⟨⟨Z622,Z3335,Z622,Z622⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4074,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R (R (R u36 Z1825 36) u44 44) u52 52),Z2570⟩,⟨⟨Z778,Z3521,Z778,Z778⟩,⟨Z1385,Z4154,Z1385,Z1385⟩,Z2005,Z2732⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z2881 u52 52) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z978,Z3722,Z978,Z978⟩,Z1534,Z2283⟩,⟨⟨(R Z525 u67 67),(R Z3102 u122 122),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u7 Z1113 7),Z3862,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1685 65),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3386,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u26 Z1274 26),Z4092,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1889,Z2613⟩,⟨⟨(R u65 Z824 65),Z3570,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1410,(R u57 Z2067 57),Z2759⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2900,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1001,Z3761,Z1001,Z1001⟩,Z1566,Z2331⟩,⟨⟨Z559,Z3199,Z559,Z559⟩,⟨(R u71 Z1150 71),Z4018,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1736,(R Z2487 u110 110)⟩,⟨⟨(R u7 Z704 7),Z3436,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1345 u59 59),Z4119,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1923 6),Z2646⟩,⟨⟨(R u26 Z863 26),Z3610,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1450,(R (R Z2140 u44 44) u58 58),Z2782⟩⟩,⟨⟨⟨Z454,(R u57 Z2928 57),Z454,Z454⟩,⟨Z1039,Z3792,Z1039,Z1039⟩,(R Z1612 u64 64),Z2353⟩,⟨⟨Z583,(R Z3311 u127 127),Z583,Z583⟩,⟨(R Z1187 u8 8),Z4038,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1783,(R u121 Z2525 121)⟩,⟨⟨Z745,Z3483,Z745,Z745⟩,⟨Z1369,Z4138,Z1369,Z1369⟩,(R u7 Z1973 7),Z2700⟩,⟨⟨Z911,Z3642,Z911,Z911⟩,(R Z1479 u125 125),(R (R Z2193 u44 44) u59 59),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2844,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z950 u67 67),Z3701,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1509,Z2259⟩,⟨⟨Z503,Z3084,Z503,Z503⟩,⟨(R u70 Z1086 70),Z3832,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),(R Z2429 u127 127)⟩,⟨⟨(R Z632 u69 69),Z3351,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u57 Z1231 57),Z4079,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1863,Z2579⟩,⟨⟨(R Z787 u72 72),Z3539,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨(R u26 Z1389 26),Z4158,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u36 Z2017 36),Z2745⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z2885 u52 52) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z982,Z3737,Z982,Z982⟩,Z1539,Z2299⟩,⟨⟨Z529,(R u57 Z3112 57),Z529,Z529⟩,⟨(R u7 Z1122 7),Z3868,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u36 Z1696 36),Z2468⟩,⟨⟨(R u70 Z673 70),Z3408,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u26 Z1283 26),Z4096,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R Z1900 u69 69),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u65 Z834 65),Z3577,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1420,(R u57 Z2076 57),Z2764⟩⟩,⟨⟨⟨Z421,Z2904,Z421,Z421⟩,⟨Z1013,Z3773,Z1013,Z1013⟩,(R Z1583 u127 127),Z2335⟩,⟨⟨Z565,(R (R (R Z3209 u110 110) u122 122) u125 125),Z565,Z565⟩,⟨(R u71 Z1156 71),Z4024,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1744 u66 66),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z717 71),Z3443,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1349,Z4123,Z1349,Z1349⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨Z878,Z3615,Z878,Z878⟩,Z1456,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2786⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),(R u121 Z2943 121),(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,⟨Z1048,Z3806,Z1048,Z1048⟩,Z1621,Z2384⟩,⟨⟨Z596,(R Z3315 u127 127),Z596,Z596⟩,⟨Z1194,Z4045,Z1194,Z1194⟩,(R (R Z1794 u67 67) u100 100),(R u121 Z2532 121)⟩,⟨⟨Z752,Z3498,Z752,Z752⟩,⟨Z1373,Z4142,Z1373,Z1373⟩,(R u7 Z1978 7),Z2707⟩,⟨⟨(R Z921 u3 3),Z3652,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1483,Z2201,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2813,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z929,Z3660,Z929,Z929⟩,(R u26 Z1488 26),(R Z2217 u105 105)⟩,⟨⟨Z480,(R u121 Z3039 121),Z480,Z480⟩,⟨(R Z1056 u69 69),Z3820,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1626,Z2395⟩,⟨⟨Z609,Z3321,Z609,Z609⟩,⟨Z1204,Z4066,Z1204,Z1204⟩,(R u36 Z1803 36),Z2551⟩,⟨⟨(R Z763 u8 8),Z3509,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨(R u26 Z1378 26),Z4147,(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u71 Z1994 71),Z2721⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2857 u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z962,Z3712,Z962,Z962⟩,Z1522,(R Z2270 u100 100)⟩,⟨⟨Z512,Z3095,Z512,Z512⟩,⟨(R u70 Z1097 70),Z3840,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1659 1),Z2435⟩,⟨⟨(R u6 Z644 6),Z3375,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u121 Z1258 121),Z4084,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1876 u5 5),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z798 1),Z3547,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1394,Z4163,Z1394,Z1394⟩,(R u36 Z2028 36),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2890,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z990,Z3752,Z990,Z990⟩,(R Z1558 u63 63),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R Z550 u44 44),Z3158,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u7 Z1130 7),Z3876,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u36 Z1705 36),Z2479⟩,⟨⟨(R u7 Z691 7),Z3422,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R u26 Z1294 26) u58 58),(R (R Z4101 u63 63) u127 127),(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R u6 Z1909 6),Z2629⟩,⟨⟨(R u26 Z847 26),Z3591,(R u26 Z847 26),(R u26 Z847 26)⟩,(R Z1425 u90 90),Z2086,Z2770⟩⟩,⟨⟨⟨(R u26 Z433 26),Z2910,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R Z1027 u5 5),Z3782,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1589,Z2341⟩,⟨⟨Z574,Z3304,Z574,Z574⟩,⟨Z1172,Z4029,Z1172,Z1172⟩,(R u36 Z1751 36),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z727 71),Z3469,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1355,Z4128,Z1355,Z1355⟩,(R u70 Z1950 70),Z2688⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z3620,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,Z1465,(R (R Z2169 u110 110) u122 122),Z2792⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2831 u63 63),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z937,Z3674,Z937,Z937⟩,(R u26 Z1493 26),Z2221⟩,⟨⟨Z487,Z3052,Z487,Z487⟩,⟨(R u6 Z1069 6),Z3825,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2409⟩,⟨⟨Z616,Z3328,Z616,Z616⟩,⟨(R Z1213 u72 72),Z4071,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R (R u36 Z1821 36) u44 44),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z772,Z3515,Z772,Z772⟩,⟨Z1382,Z4151,Z1382,Z1382⟩,(R u71 Z2002 71),Z2725⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2863,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z975 u52 52),Z3718,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1530 u90 90),(R Z2275 u100 100)⟩,⟨⟨(R Z521 u67 67),(R Z3099 u122 122),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u70 Z1103 70),Z3859,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1676 65),Z2450⟩,⟨⟨(R u6 Z651 6),Z3382,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u26 Z1270 26),Z4088,(R u26 Z1270 26),(R u26 Z1270 26)⟩,Z1883,Z2594⟩,⟨⟨(R u1 Z811 1),Z3566,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1407,(R (R Z4167 u63 63) u127 127),Z1407,Z1407⟩,(R (R Z2059 u72 72) u100 100),Z2756⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2897,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z998,Z3758,Z998,Z998⟩,Z1562,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z554,(R (R Z3180 u58 58) u64 64),Z554,Z554⟩,⟨(R u71 Z1144 71),Z3881,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1724,(R Z2484 u110 110)⟩,⟨⟨(R u7 Z700 7),Z3432,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1336,Z4116,Z1336,Z1336⟩,(R u6 Z1918 6),Z2643⟩,⟨⟨(R u26 Z856 26),Z3602,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1431,Z2126,Z2778⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u57 Z2925 57),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1034,Z3787,Z1034,Z1034⟩,(R Z1609 u64 64),Z2346⟩,⟨⟨Z578,Z3308,Z578,Z578⟩,⟨Z1181,Z4034,Z1181,Z1181⟩,Z1760,(R u121 Z2519 121)⟩,⟨⟨Z735,Z3473,Z735,Z735⟩,⟨Z1365,Z4132,Z1365,Z1365⟩,(R u7 Z1965 7),(R Z2697 u100 100)⟩,⟨⟨Z903,Z3632,Z903,Z903⟩,(R Z1476 u125 125),Z2185,Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z2836,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R Z947 u67 67),Z3684,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u26 Z1499 26),Z2253⟩,⟨⟨(R Z496 u3 3),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u6 Z1076 6),Z3829,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,Z2415⟩,⟨⟨Z625,Z3337,Z625,Z625⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4075,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1852,Z2573⟩,⟨⟨Z781,Z3522,Z781,Z781⟩,⟨(R u26 Z1386 26),Z4155,(R u26 Z1386 26),(R u26 Z1386 26)⟩,Z2011,Z2733⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z2882 u52 52),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z979,Z3724,Z979,Z979⟩,Z1535,Z2289⟩,⟨⟨(R Z526 u67 67),(R Z3104 u122 122),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u7 Z1116 7),Z3863,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1687 u105 105),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3388,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u26 Z1275 26),Z4093,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1890,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u65 Z826 65),Z3572,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1411,(R u57 Z2070 57),Z2760⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2901,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1002,Z3762,Z1002,Z1002⟩,Z1571,Z2332⟩,⟨⟨Z560,(R (R (R Z3205 u110 110) u122 122) u125 125),Z560,Z560⟩,⟨(R u71 Z1152 71),Z4019,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1741 u66 66) u100 100),Z2488⟩,⟨⟨(R u7 Z706 7),Z3437,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1346 u59 59),Z4120,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1924 6),Z2674⟩,⟨⟨(R Z868 u2 2),Z3611,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1451,(R (R Z2141 u44 44) u58 58),Z2783⟩⟩,⟨⟨⟨Z460,(R (R (R u57 Z2929 57) u58 58) u59 59),Z460,Z460⟩,⟨Z1041,Z3801,Z1041,Z1041⟩,(R Z1613 u64 64),Z2354⟩,⟨⟨Z584,(R Z3312 u127 127),Z584,Z584⟩,⟨Z1190,Z4042,Z1190,Z1190⟩,Z1784,(R u121 Z2528 121)⟩,⟨⟨Z746,Z3488,Z746,Z746⟩,⟨Z1370,(R (R Z4139 u63 63) u127 127),Z1370,Z1370⟩,(R u7 Z1974 7),Z2701⟩,⟨⟨Z913,Z3644,Z913,Z913⟩,(R Z1480 u125 125),(R (R Z2194 u44 44) u59 59),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2845,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3706,Z951,Z951⟩,Z1510,Z2261⟩,⟨⟨Z504,Z3085,Z504,Z504⟩,⟨(R u70 Z1089 70),Z3833,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1649 1),(R Z2431 u127 127)⟩,⟨⟨Z633,Z3352,Z633,Z633⟩,⟨(R u57 Z1234 57),Z4080,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1866,Z2580⟩,⟨⟨(R Z789 u72 72),Z3540,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨(R u26 Z1390 26),Z4159,(R u26 Z1390 26),(R u26 Z1390 26)⟩,Z2019,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2886,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z983,Z3742,Z983,Z983⟩,Z1540,Z2300⟩,⟨⟨Z532,(R u57 Z3122 57),Z532,Z532⟩,⟨(R u7 Z1124 7),Z3871,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1698,Z2469⟩,⟨⟨(R u70 Z676 70),Z3412,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u26 Z1286 26),Z4097,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R Z1901 u69 69),Z2623⟩,⟨⟨(R u65 Z835 65),Z3578,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1421,(R u57 Z2078 57),Z2765⟩⟩,⟨⟨⟨(R u26 Z424 26),Z2906,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨Z1017,Z3775,Z1017,Z1017⟩,(R Z1584 u127 127),Z2336⟩,⟨⟨Z566,(R (R Z3210 u110 110) u122 122),Z566,Z566⟩,⟨Z1158,Z4025,Z1158,Z1158⟩,(R (R Z1745 u66 66) u100 100),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z720 71),Z3445,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1350,Z4124,Z1350,Z1350⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨Z884,Z3616,Z884,Z884⟩,Z1457,(R (R Z2165 u105 105) u110 110),Z2787⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,⟨(R Z1051 u69 69),Z3811,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1622,Z2386⟩,⟨⟨Z599,Z3317,Z599,Z599⟩,⟨Z1196,Z4046,Z1196,Z1196⟩,(R (R Z1795 u67 67) u100 100),Z2537⟩,⟨⟨Z755,Z3500,Z755,Z755⟩,⟨Z1374,Z4143,Z1374,Z1374⟩,Z1979,Z2710⟩,⟨⟨(R Z924 u3 3),Z3653,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1484,Z2202,Z2807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z3661,Z931,Z931⟩,Z1490,(R Z2218 u105 105)⟩,⟨⟨Z481,(R u121 Z3040 121),Z481,Z481⟩,⟨Z1057,Z3821,Z1057,Z1057⟩,Z1628,(R Z2406 u63 63)⟩,⟨⟨Z610,Z3323,Z610,Z610⟩,⟨Z1207,Z4067,Z1207,Z1207⟩,(R u36 Z1806 36),Z2560⟩,⟨⟨Z768,Z3510,Z768,Z768⟩,⟨(R u26 Z1379 26),Z4148,(R u26 Z1379 26),(R u26 Z1379 26)⟩,(R u71 Z1997 71),Z2722⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2858 u127 127),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z963,Z3713,Z963,Z963⟩,Z1523,(R Z2271 u100 100)⟩,⟨⟨Z513,Z3096,Z513,Z513⟩,⟨(R u70 Z1099 70),Z3841,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1661,Z2437⟩,⟨⟨(R u6 Z647 6),Z3376,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u121 Z1260 121),Z4085,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1879,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z802 1),Z3550,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1395,(R (R Z4164 u63 63) u127 127),Z1395,Z1395⟩,(R Z2035 u8 8),Z2753⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2891,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z992,Z3754,Z992,Z992⟩,(R Z1559 u63 63),(R (R Z2324 u105 105) u110 110)⟩,⟨⟨(R Z551 u44 44),Z3166,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1132,Z3877,Z1132,Z1132⟩,(R u36 Z1707 36),Z2480⟩,⟨⟨(R u7 Z694 7),Z3424,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R u26 Z1295 26) u58 58),Z4113,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R u6 Z1912 6),Z2636⟩,⟨⟨Z849,Z3593,Z849,Z849⟩,(R Z1427 u90 90),Z2117,Z2771⟩⟩,⟨⟨⟨Z434,Z2911,Z434,Z434⟩,⟨(R Z1028 u5 5),Z3783,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1590,Z2342⟩,⟨⟨Z575,Z3305,Z575,Z575⟩,⟨Z1174,Z4030,Z1174,Z1174⟩,(R u36 Z1752 36),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z729 71),Z3470,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1356,Z4129,Z1356,Z1356⟩,(R Z1952 u110 110),Z2691⟩,⟨⟨Z898,Z3621,Z898,Z898⟩,Z1466,Z2170,Z2793⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z2832 u63 63),Z141,Z141⟩,⟨Z939,Z3677,Z939,Z939⟩,(R u26 Z1494 26),(R Z2222 u105 105)⟩,⟨⟨Z490,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z490,Z490⟩,⟨(R u6 Z1071 6),Z3826,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,Z2410⟩,⟨⟨Z618,Z3331,Z618,Z618⟩,⟨Z1216,Z4072,Z1216,Z1216⟩,(R (R (R u36 Z1823 36) u44 44) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z775,Z3517,Z775,Z775⟩,⟨Z1383,(R (R Z4152 u63 63) u127 127),Z1383,Z1383⟩,(R u71 Z2003 71),Z2726⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2869,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z976 u52 52),Z3719,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1532 u90 90),Z2276⟩,⟨⟨(R Z522 u67 67),(R Z3100 u122 122),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1105,Z3860,Z1105,Z1105⟩,(R u65 Z1679 65),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z653 6),Z3384,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u26 Z1271 26),(R (R Z4089 u63 63) u127 127),(R u26 Z1271 26),(R u26 Z1271 26)⟩,Z1884,Z2606⟩,⟨⟨Z814,Z3568,Z814,Z814⟩,Z1408,(R (R Z2060 u72 72) u100 100),Z2757⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2898,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z999,Z3759,Z999,Z999⟩,Z1563,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z556,(R (R Z3181 u58 58) u64 64),Z556,Z556⟩,⟨(R u71 Z1146 71),Z4015,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1725,(R Z2485 u110 110)⟩,⟨⟨(R u7 Z701 7),Z3433,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1339,Z4117,Z1339,Z1339⟩,(R u6 Z1920 6),Z2644⟩,⟨⟨Z858,Z3606,Z858,Z858⟩,Z1432,Z2135,Z2780⟩⟩,⟨⟨⟨Z448,(R u57 Z2926 57),Z448,Z448⟩,⟨Z1035,Z3789,Z1035,Z1035⟩,(R Z1610 u64 64),Z2348⟩,⟨⟨Z579,Z3309,Z579,Z579⟩,⟨(R Z1184 u8 8),Z4035,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1763,(R u121 Z2522 121)⟩,⟨⟨Z739,Z3475,Z739,Z739⟩,⟨Z1366,Z4135,Z1366,Z1366⟩,(R u7 Z1967 7),(R Z2698 u100 100)⟩,⟨⟨Z905,Z3635,Z905,Z905⟩,(R Z1477 u125 125),Z2188,Z2800⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z2838,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R Z948 u67 67),Z3689,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u26 Z1500 26),Z2255⟩,⟨⟨(R Z500 u3 3),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u6 Z1077 6),Z3830,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,Z2419⟩,⟨⟨(R Z627 u69 69),Z3339,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 (R u26 Z1226 26) 57),(R (R Z4076 u63 63) u127 127),(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1857,Z2574⟩,⟨⟨Z784,Z3524,Z784,Z784⟩,⟨(R u26 Z1387 26),Z4156,(R u26 Z1387 26),(R u26 Z1387 26)⟩,Z2013,Z2736⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z2883 u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z980,Z3733,Z980,Z980⟩,Z1536,Z2294⟩,⟨⟨Z527,(R u57 Z3110 57),Z527,Z527⟩,⟨(R u7 Z1118 7),Z3864,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1693,Z2466⟩,⟨⟨(R u70 Z667 70),Z3390,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u26 Z1277 26),Z4094,(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z1892,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u65 Z830 65),Z3574,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1418,(R u57 Z2072 57),Z2761⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2902,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1003,Z3763,Z1003,Z1003⟩,Z1572,Z2333⟩,⟨⟨Z561,(R (R Z3206 u122 122) u125 125),Z561,Z561⟩,⟨(R u71 Z1153 71),Z4021,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1742 u66 66) u100 100),(R u57 Z2490 57)⟩,⟨⟨Z709,Z3439,Z709,Z709⟩,⟨(R Z1347 u59 59),Z4121,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1925 6),Z2675⟩,⟨⟨Z872,Z3613,Z872,Z872⟩,Z1453,(R (R Z2143 u44 44) u58 58),Z2784⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),(R u121 Z2936 121),(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,⟨Z1043,Z3803,Z1043,Z1043⟩,Z1617,Z2382⟩,⟨⟨Z590,(R Z3313 u127 127),Z590,Z590⟩,⟨Z1191,Z4043,Z1191,Z1191⟩,Z1786,(R u121 Z2529 121)⟩,⟨⟨Z749,Z3491,Z749,Z749⟩,⟨Z1371,Z4140,Z1371,Z1371⟩,(R u7 Z1976 7),Z2702⟩,⟨⟨Z916,Z3645,Z916,Z916⟩,Z1481,(R (R Z2195 u44 44) u59 59),Z2804⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z2853 u127 127),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z952,Z3707,Z952,Z952⟩,Z1511,Z2262⟩,⟨⟨Z506,Z3086,Z506,Z506⟩,⟨(R u70 Z1091 70),Z3835,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1650 1),(R Z2432 u127 127)⟩,⟨⟨(R u6 Z635 6),Z3353,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u57 Z1235 57),Z4081,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1869,Z2583⟩,⟨⟨(R Z790 u72 72),Z3542,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨(R u26 Z1391 26),Z4160,(R u26 Z1391 26),(R u26 Z1391 26)⟩,(R u36 Z2022 36),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2887,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z986,Z3746,Z986,Z986⟩,Z1545,Z2301⟩,⟨⟨Z535,(R u57 Z3123 57),Z535,Z535⟩,⟨(R u7 Z1126 7),Z3873,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1699,Z2470⟩,⟨⟨(R Z682 u110 110),Z3413,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R (R u26 Z1291 26) u58 58),Z4098,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R Z1902 u69 69),Z2624⟩,⟨⟨(R u65 Z837 65),Z3579,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1422 u90 90),(R u57 Z2080 57),Z2766⟩⟩,⟨⟨⟨Z425,Z2907,Z425,Z425⟩,⟨Z1019,Z3776,Z1019,Z1019⟩,(R Z1585 u127 127),Z2337⟩,⟨⟨Z568,Z3301,Z568,Z568⟩,⟨Z1163,Z4026,Z1163,Z1163⟩,Z1746,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z721 71),Z3446,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1351,Z4125,Z1351,Z1351⟩,(R u70 Z1941 70),Z2682⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3617,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1459,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2788⟩⟩,⟨⟨⟨Z474,(R u121 Z3027 121),Z474,Z474⟩,⟨(R Z1053 u69 69),Z3816,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1623,Z2387⟩,⟨⟨(R Z601 u5 5),Z3318,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1198,(R (R Z4047 u63 63) u127 127),Z1198,Z1198⟩,(R (R Z1796 u67 67) u100 100),Z2541⟩,⟨⟨Z758,Z3501,Z758,Z758⟩,⟨Z1375,Z4144,Z1375,Z1375⟩,(R u71 Z1988 71),Z2712⟩,⟨⟨Z925,Z3654,Z925,Z925⟩,Z1485,Z2203,Z2809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
