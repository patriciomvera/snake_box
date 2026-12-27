import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit344456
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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2545508 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15436914790) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225878437907) (lf 6376087639) (lf 3359035)) (node (lf 936845489248256140) (lf 846779546229620890) (lf 59930565173323) (lf 3178861)) (node (lf 1261718) (lf 1663051) (lf 13651122102529593851954) (lf 639004)) (node (lf 58827026554891) (lf 6241853525) (lf 1135040162709586106) (lf 133053121708086))) (node (node (node (lf 11208302727) (lf 131957099724906) (lf 11208302727) (lf 11208302727)) (lf 12148170901) (lf 1089997568963535010) (lf 3162439)) (node (lf 14161240211) (lf 4228341807) (lf 68726792478765) (lf 3178869)) (node (lf 1482915) (lf 14832771277) (lf 139104933028083) (lf 12482723875)) (node (lf 11879686315) (lf 103367511432038939215151126) (lf 974911) (lf 639043))) (node (node (lf 10403029131) (lf 101167352037526) (lf 108203214782563847118569510) (lf 3408215)) (node (lf 12282159251) (lf 1745097) (lf 7584210991) (lf 3441021)) (node (lf 88859811084653856798556166) (lf 53331750412365) (lf 7986798679) (lf 16107044899)) (node (lf 792729753094504590) (lf 136903762043093) (lf 3326211) (lf 15704342606))) (node (node (lf 96216999387275) (lf 16711622825) (lf 66528037642281) (lf 3490145)) (node (lf 32437539397643) (lf 117661167575174) (lf 111225898279995991998988336) (lf 117657408552976)) (node (lf 7046832169) (lf 63228026216531) (lf 136904835801273) (lf 128654538260526)) (node (lf 132503030849681) (lf 1810525) (lf 3260709) (lf 14630559834)))) (node (node (node (node (lf 1204363) (lf 16108003440) (lf 1204363) (lf 1204363)) (lf 6863008549520194945170) (lf 53332555735073) (lf 3506491)) (node (lf 5570207763) (lf 33539064438813) (lf 58830516477995) (lf 3285391)) (node (lf 53328528777233) (lf 50033081278475) (lf 16309313747) (lf 827420)) (node (lf 96218878664843) (lf 14295916693) (lf 14020102025498824900700) (lf 12482887738))) (node (node (node (lf 11208417415) (lf 133057014022256) (lf 11208417415) (lf 11208417415)) (lf 12685058197) (lf 893029) (lf 3293515)) (node (lf 1237015) (lf 1540280) (lf 110016824868412175078228012) (lf 3252619)) (node (lf 1482925) (lf 8707854109071898132620) (lf 139104933028021) (lf 14362001443)) (node (lf 15906250925) (lf 119311441748119) (lf 14093888997944969642046) (lf 15435874371))) (node (node (lf 15944059559947) (lf 66524279136297) (lf 128108608413863) (lf 3539287)) (node (lf 14429905047) (lf 125358554317000) (lf 7449927759) (lf 3383707)) (node (lf 100617059360903) (lf 62127843434513) (lf 66528440393817) (lf 16644333688)) (node (lf 96218677297294) (lf 16711885015) (lf 3514795) (lf 16912449614))) (node (node (lf 11745222791) (lf 34638710399027) (lf 108807751488355205353373736) (lf 3309923)) (node (lf 12550627475) (lf 5973286983) (lf 132506990739664) (lf 126453501706256)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 136904768684216) (lf 138550143057966)) (node (lf 11879653521) (lf 53332555816989) (lf 3244331) (lf 131956025983066)))) (node (node (node (node (lf 1543626759) (lf 16644874360) (lf 1543626759) (lf 1543626759)) (lf 1482805) (lf 106390194929471084095471648) (lf 3350935)) (node (lf 5570256915) (lf 11658900734476825231388) (lf 13355938164155175485482) (lf 3457393)) (node (lf 811043) (lf 5436448843) (lf 66528306159701) (lf 16107044892)) (node (lf 129204361715851) (lf 14832803989) (lf 16980484317) (lf 12483076154))) (node (node (node (lf 11342520455) (lf 138554706460786) (lf 11342520455) (lf 11342520455)) (lf 31339772698647) (lf 1941733) (lf 3440975)) (node (lf 1237139) (lf 581699) (lf 132507057873069) (lf 3449251)) (node (lf 1368103) (lf 61028331806791) (lf 9298276040562678857908) (lf 786467)) (node (lf 26941189316623) (lf 118761685827734) (lf 8658034801) (lf 16643981379))) (node (node (lf 112161729912970) (lf 12416639145) (lf 1044962122311188646) (lf 3473755)) (node (lf 14564139145) (lf 47834057990151) (lf 62129856946281) (lf 3506559)) (node (lf 6715398561535624495238) (lf 132505178579089) (lf 66528305946681) (lf 11677491246)) (node (lf 62125695688721) (lf 51133398278171) (lf 3326223) (lf 15369683030))) (node (node (lf 44533509398537) (lf 11584834534455804051498) (lf 136904835915945) (lf 3457383)) (node (lf 14698373275) (lf 14027399367) (lf 1085497268139327664) (lf 136349106503696)) (node (lf 12416524425) (lf 133605361377491) (lf 2072795) (lf 117659958689846)) (node (lf 1466419) (lf 68725987057749) (lf 3457327) (lf 827488)))) (node (node (node (node (lf 4764917767) (lf 131956831289446) (lf 4764917767) (lf 4764917767)) (lf 4094107701) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 10403111059) (lf 16980091061) (lf 68727060930667) (lf 3391859)) (node (lf 1859747) (lf 7315529805) (lf 68727597867061) (lf 11677319203)) (node (lf 7315234859) (lf 65426915254343) (lf 1056887) (lf 131953878499386))) (node (node (lf 1812062219) (lf 93696104730988573316399126) (lf 57731273252903) (lf 3277139)) (node (lf 1499287) (lf 630857) (lf 9298226494919463764140) (lf 3219847)) (node (lf 30239724199943) (lf 100949364644900102929465358) (lf 8121147447) (lf 15435874339)) (node (lf 91277957943850287122137102) (lf 53332287348809) (lf 3187075) (lf 786510))) (node (node (lf 43433863536651) (lf 1515701) (lf 62129454243913) (lf 3375457)) (node (lf 118759605059720) (lf 98531217785703672605851654) (lf 62129722695761) (lf 95667175669776)) (node (lf 1384489) (lf 50033618231379) (lf 113643749955258445145505848) (lf 11677728814)) (node (lf 97318524493969) (lf 12765570287405265141786) (lf 3522845) (lf 133055269191766))) (node (node (lf 114910844559503) (lf 11584834533905444192282) (lf 9150634525732254580904) (lf 3342697)) (node (lf 85837127663781805736280084) (lf 15638077641) (lf 64329148424243) (lf 11677319196)) (node (lf 58827026571307) (lf 1744981) (lf 1990843) (lf 15369420854)) (node (lf 63225475784723) (lf 138553297944780) (lf 3424567) (lf 16107044960))))) (node (node (node (node (node (lf 1138823) (lf 15704342629) (lf 1138823) (lf 1138823)) (lf 100617462112403) (lf 6376087631) (lf 3391803)) (node (lf 936845489248256136) (lf 1548349) (lf 59930565173291) (lf 3244397)) (node (lf 1261710) (lf 50033081294923) (lf 16443662563) (lf 14362001436)) (node (lf 58827831861259) (lf 14564368595) (lf 2072701) (lf 136351656640566))) (node (node (node (lf 10134610055) (lf 133056611369066) (lf 10134610055) (lf 10134610055)) (lf 16443154611) (lf 1089999767986790562) (lf 3211591)) (node (lf 14161436819) (lf 4228309039) (lf 68727060930637) (lf 3277173)) (node (lf 1417385) (lf 15906513101) (lf 136905641320661) (lf 12483584058)) (node (lf 12684992683) (lf 103367511432038939215052822) (lf 909407) (lf 14362001475))) (node (node (lf 10403045515) (lf 100617260679318) (lf 108203214782563297027211302) (lf 3424599)) (node (lf 14429642899) (lf 1876169) (lf 7449960551) (lf 3473789)) (node (lf 96218610196615) (lf 53331750412361) (lf 7986798647) (lf 16107462768)) (node (lf 96768768688294) (lf 14564384981) (lf 3350935) (lf 16107044942))) (node (node (lf 9731956871) (lf 2039993) (lf 62129453998121) (lf 3514795)) (node (lf 50031738724379) (lf 126457260597382) (lf 111225898279995991730552880) (lf 119856431841296)) (node (lf 7046897705) (lf 50033618214931) (lf 136905574121688) (lf 131953073193006)) (node (lf 11879686289) (lf 53332555817045) (lf 3309861) (lf 15369715802)))) (node (node (node (node (lf 1335435) (lf 16241279077) (lf 1335435) (lf 1335435)) (lf 8929061901273753084066) (lf 53332287299617) (lf 3522875)) (node (lf 1812127763) (lf 68723570860077) (lf 13355938164705535475786) (lf 3375473)) (node (lf 319523) (lf 58829174300683) (lf 1099011914909499570) (lf 1875996)) (node (lf 129204361732267) (lf 14832836821) (lf 14020102025498824900668) (lf 117660227125306))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 16443220149) (lf 958565) (lf 3342667)) (node (lf 47832446984211) (lf 1540272) (lf 110016824881924623227781164) (lf 3375481)) (node (lf 1876141) (lf 44535523139655) (lf 136905641074869) (lf 14362632278)) (node (lf 12684992653) (lf 118761685926086) (lf 8658067577) (lf 15704342595))) (node (node (lf 42333143965709) (lf 1405189058262892584) (lf 127008828350631) (lf 3359067)) (node (lf 118209782145159) (lf 1630279) (lf 7449927727) (lf 3408255)) (node (lf 127005875364007) (lf 62128917192781) (lf 66528440295513) (lf 16912769148)) (node (lf 1450033) (lf 16711885013) (lf 3547567) (lf 119861129461846))) (node (node (lf 783705509597364358) (lf 33539064487963) (lf 136905372803303) (lf 3342691)) (node (lf 14698111123) (lf 7047028807) (lf 132506990739632) (lf 128652524994576)) (node (lf 12416589993) (lf 102158438002440724053245970) (lf 1121530463204868280) (lf 102266795671606)) (node (lf 16174686377) (lf 68725718605909) (lf 3326251) (lf 133055537627226)))) (node (node (node (node (lf 2617368583) (lf 16912449637) (lf 2617368583) (lf 2617368583)) (lf 3825639475) (lf 106390194929471083827036192) (lf 3547567)) (node (lf 5570453523) (lf 12685107381) (lf 15906726115) (lf 3482023)) (node (lf 1368227) (lf 6241755211) (lf 66528306159669) (lf 16241279004)) (node (lf 8633913990596238000266) (lf 1761367) (lf 16980484285) (lf 15369453626))) (node (node (node (lf 900812294115631238) (lf 138555109113976) (lf 900812294115631238) (lf 900812294115631238)) (lf 93696104730989123407855654) (lf 2007269) (lf 3457359)) (node (lf 12282159251) (lf 614467) (lf 139104396091597) (lf 3506553)) (node (lf 30239724216359) (lf 44535523106831) (lf 8121147507) (lf 1335392)) (node (lf 61026049810471) (lf 118211594469526) (lf 8658034785) (lf 16912449603))) (node (node (lf 1171471) (lf 1515703) (lf 127008761233574) (lf 3490139)) (node (lf 101165137297544) (lf 56630151012359) (lf 62129856946257) (lf 3539327)) (node (lf 8486285992611741450374) (lf 132505178546321) (lf 113643749955258445950943320) (lf 11677581358)) (node (lf 11879702701) (lf 12765570287955625001034) (lf 3277077) (lf 126458199326806))) (node (node (lf 44533509529617) (lf 11584834534455804051482) (lf 136905372803273) (lf 3506535)) (node (lf 981886983751221386) (lf 14564270279) (lf 1990771) (lf 138548129792016)) (node (lf 15637881001) (lf 133605092909203) (lf 2072763) (lf 119858981978166)) (node (lf 32439284441139) (lf 68725987057741) (lf 3506479) (lf 1876064)))) (node (node (node (node (lf 4765048839) (lf 133056342933606) (lf 4765048839) (lf 4765048839)) (lf 7852236853) (lf 106994141352965631956762658) (lf 3260741)) (node (lf 12013723795) (lf 16980091053) (lf 62129722712141) (lf 3424627)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 112434528969722038816768052) (lf 11678277678)) (node (lf 4094042157) (lf 48934106488855) (lf 1056879) (lf 133053390143546))) (node (node (lf 5033287691) (lf 828762948696850582) (lf 61029808365639) (lf 3293523)) (node (lf 1761431) (lf 696393) (lf 7584211051) (lf 3375485)) (node (lf 56628540203047) (lf 100949364644900102929432590) (lf 7986896999) (lf 15436374118)) (node (lf 91277957943849737030778894) (lf 66526963769431) (lf 3195139) (lf 827470))) (node (node (lf 43433863536647) (lf 16711622837) (lf 62129454243881) (lf 3408225)) (node (lf 118759605043336) (lf 98531217821732469624815622) (lf 62129722695729) (lf 100065222246416)) (node (lf 3288670247) (lf 63227757764691) (lf 136905641238745) (lf 11677769774)) (node (lf 132503030849705) (lf 121510733439131) (lf 3178789) (lf 136353804124246))) (node (node (lf 114910844559497) (lf 12685107379) (lf 9150666052578913616040) (lf 3359083)) (node (lf 85837127663781805736280076) (lf 14027399305) (lf 13651122103080490647634) (lf 12214255644)) (node (lf 58827831877675) (lf 5973385299) (lf 1925339) (lf 126456051843126)) (node (lf 32439284424723) (lf 6510338139) (lf 3473719) (lf 16241279072))))) (node (node (node (node (node (lf 1204359) (lf 15705350250) (lf 1204359) (lf 1204359)) (lf 102816619585683) (lf 6376054863) (lf 3440955)) (node (lf 936845489248239752) (lf 33539064504349) (lf 59930564976683) (lf 3309933)) (node (lf 1228942) (lf 58829174317131) (lf 16443662547) (lf 14630469660)) (node (lf 90068884478223274941366282) (lf 14832804051) (lf 68727329366109) (lf 138550679928886))) (node (node (node (lf 11208351879) (lf 136355146301546) (lf 11208351879) (lf 11208351879)) (lf 12685090997) (lf 827491) (lf 3342663)) (node (lf 1243039680132456466) (lf 12685090993) (lf 68727060930605) (lf 3309941)) (node (lf 1482921) (lf 14027432077) (lf 136905641320629) (lf 639011)) (node (lf 15906218155) (lf 103367511432038389123694614) (lf 909375) (lf 14630469699))) (node (node (lf 11476787339) (lf 1515577) (lf 128108608643271) (lf 3473751)) (node (lf 12282159239) (lf 1745101) (lf 7449960527) (lf 3506557)) (node (lf 127005338443943) (lf 62128917192783) (lf 7986667575) (lf 16241279011)) (node (lf 96768768688270) (lf 136903762043081) (lf 3449251) (lf 16241279054))) (node (node (lf 11745239183) (lf 16711622825) (lf 108807456308923179341512744) (lf 3539297)) (node (lf 50031738707987) (lf 1646665) (lf 132507057856689) (lf 9664462864)) (node (lf 11879653543) (lf 63227757748243) (lf 136905574121656) (lf 133052584837166)) (node (lf 16174686381) (lf 53332555817037) (lf 3326245) (lf 126458467762266)))) (node (node (node (node (lf 1335443) (lf 16242221170) (lf 1335443) (lf 1335443)) (lf 8929043885775664726162) (lf 106390194929471084095537232) (lf 3277117)) (node (lf 5570224147) (lf 68723570860061) (lf 13355938164705535475754) (lf 3408241)) (node (lf 352291) (lf 99740291179273090748661770) (lf 2007157) (lf 15435874332)) (node (lf 102816082649227) (lf 16443449557) (lf 14020102025498824769596) (lf 119859250413626))) (node (node (node (lf 13356032135) (lf 138554572243056) (lf 13356032135) (lf 13356032135)) (lf 1499191) (lf 1876195) (lf 3359055)) (node (lf 47832446984199) (lf 1507504) (lf 139104396091627) (lf 3408249)) (node (lf 1876149) (lf 61028331806795) (lf 9150688575524852891828) (lf 14630469667)) (node (lf 15906349229) (lf 972895731106496662) (lf 8658067569) (lf 16107044931))) (node (node (lf 112709673787531) (lf 12416639157) (lf 127558852821190) (lf 3391835)) (node (lf 12416376969) (lf 56630151028807) (lf 7449731119) (lf 3441023)) (node (lf 127005338427527) (lf 62128917192777) (lf 66528306077785) (lf 100067235512366)) (node (lf 26941189333009) (lf 16711885001) (lf 3383707) (lf 14362083414))) (node (node (lf 26940249612303) (lf 33539064422427) (lf 132506789404873) (lf 3359079)) (node (lf 12550627467) (lf 5973352521) (lf 132506990543024) (lf 131951059927056)) (node (lf 11879653513) (lf 133605092925651) (lf 2072819) (lf 12214362166)) (node (lf 16174686353) (lf 68725718605901) (lf 3408175) (lf 136354072559706)))) (node (node (node (node (lf 4764852231) (lf 16913309820) (lf 4764852231) (lf 4764852231)) (lf 4094074931) (lf 1859683) (lf 3178821)) (node (lf 10403094675) (lf 12685107373) (lf 1062978719843958954) (lf 3506545)) (node (lf 1400995) (lf 7315497035) (lf 68727329415221) (lf 16643981340)) (node (lf 1417261) (lf 48934106587207) (lf 16980353213) (lf 126456320278586))) (node (node (lf 1138699) (lf 93696104730989123407855638) (lf 1892455) (lf 3490127)) (node (lf 14429642899) (lf 680003) (lf 139104396091565) (lf 3539321)) (node (lf 56628003282983) (lf 61028197556295) (lf 8121147495) (lf 1335397)) (node (lf 91277957943850287122169894) (lf 1777753) (lf 8657969249) (lf 14362001486))) (node (node (lf 25839664226315) (lf 16711622839) (lf 1908841) (lf 3539291)) (node (lf 118757323341960) (lf 56630687883271) (lf 62129856913489) (lf 9663905808)) (node (lf 8486322021408760414342) (lf 114912656949392) (lf 113643749955258445950943288) (lf 117659421818926)) (node (lf 132503030849709) (lf 12765570287955625000986) (lf 3162391) (lf 128657222615126))) (node (node (lf 97316511015049) (lf 11584834534455803985946) (lf 136905372803241) (lf 3211625)) (node (lf 33537319477275) (lf 15638012103) (lf 65428794531939) (lf 286748)) (node (lf 1400875) (lf 981902380739747986) (lf 1990891) (lf 12214599734)) (node (lf 63225610018867) (lf 68725987057693) (lf 3522863) (lf 15435874400)))) (node (node (node (node (lf 79187223900077411688054791) (lf 136354877866086) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12416622771) (lf 106994141370980030466244642) (lf 3293509)) (node (lf 14161207443) (lf 1135011022429913260) (lf 62129722712109) (lf 3506547)) (node (lf 1384611) (lf 14027432139) (lf 112434676543674628493180980) (lf 12214255651)) (node (lf 7315267629) (lf 65426781003847) (lf 1056831) (lf 136351925076026))) (node (node (lf 2885902347) (lf 101167352135846) (lf 108203214782563847118798918) (lf 3342675)) (node (lf 14429642887) (lf 11953940565911115726914) (lf 7584211047) (lf 3391869)) (node (lf 56628003266567) (lf 100949364644899552838074382) (lf 7986896983) (lf 15704342563)) (node (lf 97318524510351) (lf 66526963769429) (lf 3260675) (lf 1876046))) (node (node (lf 9961593089371192508422) (lf 16711622837) (lf 66527500754985) (lf 3440993)) (node (lf 1269787) (lf 127008023060679) (lf 111225898279995991999184976) (lf 102264245534736)) (node (lf 3825541159) (lf 63228026200147) (lf 136905641238713) (lf 15369355310)) (node (lf 11879702673) (lf 14698569883) (lf 3195173) (lf 138552827412566))) (node (node (lf 792713258540826760) (lf 12685107355) (lf 1925227) (lf 3391851)) (node (lf 10403111055) (lf 15638143177) (lf 13651122103080490647602) (lf 12482723868)) (node (lf 32438747488267) (lf 6241820755) (lf 1925307) (lf 128655075131446)) (node (lf 63225878470707) (lf 6510338135) (lf 3522871) (lf 16643981408))))) (node (node (node (node (node (lf 1335431) (lf 16107044965) (lf 1335431) (lf 1335431)) (lf 133602945163411) (lf 53332555800657) (lf 3473723)) (node (lf 1204243) (lf 68723570860085) (lf 61030076801067) (lf 3342701)) (node (lf 10335993998) (lf 58829979639883) (lf 134706483716275) (lf 786460)) (node (lf 102816082665643) (lf 16443416787) (lf 68727329235005) (lf 12482797626))) (node (node (node (lf 13355835527) (lf 138554169589866) (lf 13355835527) (lf 13355835527)) (lf 16443187381) (lf 860261) (lf 3162443)) (node (lf 116560313360530) (lf 12617973936) (lf 110016382146554406048989228) (lf 3342709)) (node (lf 1876137) (lf 15906611405) (lf 139104933028053) (lf 1335374)) (node (lf 12685025453) (lf 119311441748167) (lf 778303) (lf 786499))) (node (node (lf 11476885643) (lf 66524279136309) (lf 128108608643239) (lf 3490135)) (node (lf 14429642887) (lf 1876181) (lf 7449960495) (lf 3359103)) (node (lf 127005875314855) (lf 53331750412305) (lf 2039929) (lf 16241680498)) (node (lf 96768768655502) (lf 14564384969) (lf 3482023) (lf 16643981390))) (node (node (lf 11745222795) (lf 1531963) (lf 108807751456828358694338600) (lf 3162467)) (node (lf 50031738707979) (lf 5436416071) (lf 132506789224625) (lf 15369109520)) (node (lf 12416524455) (lf 63228026183699) (lf 136905573990584) (lf 136351119769646)) (node (lf 132503030833297) (lf 68725987057755) (lf 3211559) (lf 128657491050586)))) (node (node (node (node (lf 89070240874630) (lf 16643981413) (lf 89070240874630) (lf 89070240874630)) (lf 8929061900174174208146) (lf 106390194929471084095537184) (lf 3326269)) (node (lf 3422773267) (lf 11658617006051033448476) (lf 13355938164705535279146) (lf 3441009)) (node (lf 417827) (lf 1679437) (lf 68727597867123) (lf 15704342556)) (node (lf 129205167055019) (lf 14564368533) (lf 14020102025498287898684) (lf 12483035194))) (node (node (node (lf 9731907719) (lf 136355683172466) (lf 9731907719) (lf 9731907719)) (lf 31339772796951) (lf 1908965) (lf 3408207)) (node (lf 1252047976952643590) (lf 12617973936) (lf 132507057873101) (lf 3424633)) (node (lf 1026919682631073954) (lf 44535523139599) (lf 9298262528114529304756) (lf 14631067738)) (node (lf 1433647) (lf 118761685926038) (lf 8658067553) (lf 16241279043))) (node (node (lf 112711552868493) (lf 136901614297269) (lf 127558852821158) (lf 3440987)) (node (lf 14563860617) (lf 56630687948871) (lf 1974385) (lf 3473791)) (node (lf 127005875298439) (lf 62128917192721) (lf 66528306077753) (lf 102266258800686)) (node (lf 62125695688745) (lf 1794139) (lf 3522823) (lf 14362124374))) (node (node (lf 44532435656719) (lf 32439015923739) (lf 132506789404841) (lf 3424615)) (node (lf 14698111115) (lf 7047094345) (lf 132506722107568) (lf 133050571571216)) (node (lf 15637815465) (lf 118211795902611) (lf 2072811) (lf 12214452278)) (node (lf 8855234388183685070992) (lf 68725718605853) (lf 3440943) (lf 138553095848026)))) (node (node (node (node (lf 2617434119) (lf 128658296356966) (lf 2617434119) (lf 2617434119)) (lf 7852171315) (lf 63229100089443) (lf 3195205)) (node (lf 12013707411) (lf 16980091067) (lf 1941613) (lf 3359091)) (node (lf 1466531) (lf 6241787981) (lf 68727597867093) (lf 16912449564)) (node (lf 3020251149) (lf 48934106587159) (lf 1139544861982818492) (lf 128655343566906))) (node (node (lf 2885787659) (lf 93696104730989123407757334) (lf 57731273482279) (lf 3162451)) (node (lf 1237127) (lf 811075) (lf 132507057627309) (lf 3187075)) (node (lf 56628540153895) (lf 100949364644900102929465414) (lf 8121147479) (lf 1876131)) (node (lf 91277957943850287122169870) (lf 53332287348821) (lf 3162371) (lf 14630469710))) (node (node (lf 43433863553039) (lf 16711622839) (lf 66528037642343) (lf 3318163)) (node (lf 118759605059732) (lf 98530627489893313900199942) (lf 70926084186217) (lf 10939924496)) (node (lf 8486322024707295297670) (lf 1728595) (lf 113643749955258445950812216) (lf 119858445107246)) (node (lf 11879702697) (lf 12765570287955624935450) (lf 3277079) (lf 131955757547606))) (node (node (lf 114908697059465) (lf 11584825526706189451290) (lf 8855486620552901755048) (lf 3309929)) (node (lf 51129505521691) (lf 14564335817) (lf 64329148555347) (lf 1335324)) (node (lf 32438747504683) (lf 1089990970819895442) (lf 1990875) (lf 12214640694)) (node (lf 63225878454323) (lf 138553297944788) (lf 3408183) (lf 15704342624)))) (node (node (node (node (lf 9597689991) (lf 138553901154406) (lf 9597689991) (lf 9597689991)) (lf 12685058227) (lf 1053968771944571042) (lf 3342661)) (node (lf 12013756563) (lf 4228341815) (lf 68726792478797) (lf 3539315)) (node (lf 1417379) (lf 15906480331) (lf 112434676557187076642734132) (lf 12215148598)) (node (lf 7315365933) (lf 103367511432038939215151174) (lf 974959) (lf 138550948364346))) (node (node (lf 5033385995) (lf 101167352135830) (lf 108203214782563847118798886) (lf 3359063)) (node (lf 14429905047) (lf 1679561) (lf 7584211023) (lf 3416479)) (node (lf 56628540137479) (lf 1712209) (lf 7986896951) (lf 15704809578)) (node (lf 97318524477583) (lf 66526963769417) (lf 3293443) (lf 15435874382))) (node (node (lf 9731956875) (lf 1515689) (lf 66528037642313) (lf 3473761)) (node (lf 32437539397651) (lf 127008023044231) (lf 111225898279995991999184944) (lf 9664315408)) (node (lf 3825606697) (lf 63227623530515) (lf 136905641107641) (lf 126455514972206)) (node (lf 16174686383) (lf 990912328639266970) (lf 3227941) (lf 14630518874))) (node (node (lf 936828446616682632) (lf 102816351084699) (lf 61030211084331) (lf 3457387)) (node (lf 10335993998) (lf 14564270217) (lf 13651122103080490516530) (lf 548892)) (node (lf 58827831894059) (lf 7852433491) (lf 1794235) (lf 131953610063926)) (node (lf 63225610002451) (lf 6510338127) (lf 3277113) (lf 16912449632))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d637281d10eb1 0xcda254c4290951 0x20de1a284bf07fe 0x20e625e84bf0f7d) (w 0x10f241dc2f70591 0x1b24336483d8a6a 0x19bc35885ee8cdb 0x210635886ae907f)) (q (w 0x1a3e35786b10d1d 0x1972421c3c70591 0x1abe35788458d62 0x211e22b85350aa5) (w 0x21262e686c70b51 0x1b1a425c6c90cb1 0x16a432c884d8d92 0x1802428c413109f))) (q (q (w 0x214e32c86018d92 0x110c338c5c70ce1 0x213642686aa90ab 0x1b1c42bc6c90d15) (w 0x2cc103823e90b3 0x81e09d81b48167 0x216e3f483e90e21 0x206242ec6d10b51)) (q (w 0x1f2a42fc4bb0986 0x1f7a430c3fb07fa 0x218643087cd0802 0x218e29b85450f05) (w 0x218c3ed85390ee1 0x14d429c877a90cb 0x1e0c2a1881c90cf 0x5fc0db486790ce)))) (q (q (q (w 0x21ae113853090d3 0x4ba436c21d0411 0x1afc32d486f84b2 0x2ec08248718d7a) (w 0x21d605d810090e7 0x2ec3b848778eaa 0x3a43cc1010172 0x19c007487b8e56)) (q (w 0x21fe3a6871f10fb 0x21f63a5887d0ed1 0x19822e6c5cd0d75 0x1a4c31948818cc6) (w 0x18d633186348c67 0x17142fc45f38be6 0x17e6364864a8b8b 0x1724304464b8cb2))) (q (q (w 0x221635f86029107 0x3a441c8830ca5 0x17e435d472f8e5e 0x22263a5800e910f) (w 0x3a445c733001d 0x69c14e488d8e46 0x224615482ad111f 0x179415e85c30c3d)) (q (w 0x1b3636685a89127 0x210a437c25f10dd 0x171c2f848438786 0x1ee41fe87b4912b) (w 0xffc20287cc912f 0x1cdc0074897912e 0x3ac077800e8e6f 0x226e35886429133))))) (q (q (q (q (w 0x3a31fc6c90c7d 0x1a4c367489d8e3e 0x6e42f8c5a90be2 0x17d62e585f4913f) (w 0xaaa450c1890389 0x1e12451c29b03a6 0xeec3c148a58a8a 0x1962453c7750ee2)) (q (w 0x1afc35e48a98c7e 0x22b61e485669157 0x17262e486610821 0x1da4457c1d3025d) (w 0x21ba458c8150e96 0x1dac3bc871f052a 0xa8c0e9874e8e3f 0x1c8c3c9876b10de))) (q (q (w 0x22c40eb876890df 0x1f44395812e9163 0x22ce30a82bc8e57 0x1d2e40a874b025d) (w 0x22d612c825f0ae6 0x4bc45bc29b0555 0x1c8c3c9886f0f3e 0x22c2391c25904be)) (q (w 0x179245cc7850546 0x40a2e1c11b0b86 0x2c408045e580ce 0x22ba45ec0e91177) (w 0x19c3a948af83ae 0x44c08b8242917f 0x3b4074872e9183 0x14e43fe48c381e2)))) (q (q (q (w 0x77c15348c58eea 0x232644285f6918f 0x402465c23904e6 0x1b2431648cd81d6) (w 0x1932468c659119f 0x234e320864d8d7e 0x77c41648d587aa 0x14842b148d78ed2)) (q (w 0x1f5c23587d291b3 0x16bc2d587fc91b7 0x16c42da87fc91bb 0x1dd42d9878291bf) (w 0x4bc45788b691c3 0x1ccc3f987ff0eb2 0x1d7c23587628e67 0x22de0f282aa915f))) (q (q (w 0xe4405348e38536 0x18c635886308723 0x206c472c3610fc9 0x23a622b844091cf) (w 0x3a475c71b001d 0x2541c848c19182 0x1c9e393800e8723 0x2072476c4170fed)) (q (w 0xeba477c7f50b66 0x54a1b7c3c306de 0xbe423c41538226 0x2082478c4ed09d6) (w 0x1f62479c4c3097a 0x1b4247ac5410a76 0x16cc41546d18cc6 0x159246fc8df0ff2)))))) (q (q (q (q (q (w 0x13ba47bc42f0866 0x1a4217bc2f705fa 0x131c3b145c78b8e 0x12ec3b046919042) (w 0x1d9a348c6910982 0x1fda47cc7550776 0x1f7a47dc759098e 0x23f638387ff07de)) (q (w 0x156233dc6c90cf5 0x5fc13a468f8d1e 0x1ac434d48ff851a 0x1a5a480c6050d37) (w 0xc8c25c46c98d92 0x49c0b984ef09d6 0x1dcc09d87e49207 0x17362e68696920b))) (q (q (w 0x156234bc2250539 0x13b43eb49078d56 0x10c425c4909867e 0x1ab645586ac9217) (w 0x1f7a486c5550b12 0x16da487c7b90806 0x42ed89118d6e 0x5e40c089138236)) (q (w 0x6062eb80ae82f3 0x6ea2ebc6bf0d31 0xa0c2c5491582fe 0x246603a80d2922f) (w 0xca1c7c38f014d 0x30c08042ff85fe 0x247628787c89237 0x16dc000491f8f8e)))) (q (q (q (w 0x22ac34645b78b72 0x1a3628784fe8b73 0x64a490c0eb1115 0x1afc2f649238342) (w 0xa9a301c603124b 0x4940f58927853a 0x5fc3b349298246 0xffc3db492b8f3a)) (q (w 0x182a487c90f07f6 0x2a408045cb8b96 0x24b609d84428c17 0x108608c842d0841) (w 0xd52497c6010d75 0x24c627584ed05f2 0x18b2499c50d09f9 0x1a3c271462d90ae))) (q (q (w 0x215e46482328d1f 0x14b2464c1fd0a01 0x249434c4935871a 0x2496349867e8d33) (w 0x24de0d181a70389 0x9ca49cc1650389 0x5fc247493b83fa 0x19f635f867c927b)) (q (w 0xffc393493f8bee 0x172c13849419116 0x114609884509287 0x13a24a2c13b0465) (w 0x3740804947892e 0x18de35b86369293 0x1adc313494b8c2a 0x253624c858e8c4f))))) (q (q (q (q (w 0x19ba4a7c49909c1 0x28407946b18d62 0x7c41214951875e 0x15a4113852e92a7) (w 0x14342b149558ac6 0x5cc23b495788aa 0x15a24acc5630ace 0x6440e4495b82de)) (q (w 0xab411282aa92bb 0x4488861492bf 0x87c1544615857a 0x7cc0fd89129223) (w 0x47608e800e92c3 0x46a4b1c05f0205 0x69c15448939126 0x38c3814965855a))) (q (q (w 0x10b420f49678f96 0xfdc16283f8883f 0xfe61a7841287ef 0xeba4b4c6630d29) (w 0x112c210496b86e2 0x25be101823e92db 0x21362d4884d0aad 0x103a4b8c5330a1e)) (q (w 0x1934365484f909e 0x25d62d483d312e7 0x25de1fd85af07ce 0x25e618183090c29) (w 0x1dc2193c3270971 0x7ac27544b986c2 0xce4468840c92f7 0x122a468c4bf068a)))) (q (q (q (w 0x13ba4bec4bb0932 0xd6430a497f88d6 0x6a4193498186c6 0x1942193c4ef09d2) (w 0x4ba33fc67f0d26 0x5340a2800f0312 0x260e1f383d68d27 0x26161ea864b081d)) (q (w 0x18aa4c3c1710065 0x418685c10c22 0x19864b486608c57 0x1be24b4c3e90df1) (w 0x211420749898212 0xd1426e46438c86 0x262e1a18412908b 0x3fa4c6c1e90559))) (q (q (w 0x1b44323498f80a6 0x1b2c2d446d18b52 0x264e1fa884e9323 0x1b2a4cac3e7109d) (w 0x16a4365c6bd0d7e 0xaf24ccc589132f 0x1aec2c5461f8c3e 0x2676066807c9337)) (q (w 0x1b1e363884b0819 0x163a323c6630c8d 0x1b4a365c5a90d96 0x16a413c884b8b96) (w 0x268617183aa933f 0x268e0e582450559 0x1b4c2fec6130bf9 0x22624d2c5a9046a))))))) (q (q (q (q (q (q (w 0xac1d7471b8e36 0x95c2b348998756 0x26a61468272934f 0x26ae26e86610819) (w 0xab24d6c3450ea5 0x18b426e49af82e6 0xeba4d8c345106e 0x22644d049b38176)) (q (w 0x8fc01481529133 0x192c20849a1847a 0x26de06e8876936b 0x20f242cc8590b51) (w 0x59c2b4483d88ae 0x1d324dcc471089e 0x186415e49bb84ae 0x26f64d6840c8c33))) (q (q (w 0x26f24dfc3f50df1 0x1af635e86bf0cb6 0x1afe26e85b90b11 0xb822a5c54b0a92) (w 0x2706226844f005a 0x4124e1c46b0ac5 0x271e02989c58152 0xaf24e4c16908ed)) (q (w 0x1b1c2d4461d8c3a 0x272e0f686d88d8f 0x194a4a5c94b0579 0x212c2d446538cc6) (w 0x212e13185668cc7 0x9ca4e6c29f0e9d 0x18c433746638cc6 0x19be14182a68c63)))) (q (q (q (w 0x25ce2d4897307a9 0x20da4e7c2cf066d 0x11542a949d1859e 0x404021810493a7) (w 0x107e08c841e93ab 0x542107c117041d 0x44c0ab41518226 0x14b6219852c82af)) (q (w 0x108a297c4330a5d 0x45c10644238232 0x64e08a8192841b 0x82a0aac11302a9) (w 0x45c104420b822e 0x21ae219886a8413 0x11da298c4330a61 0x10bc23d4477885e))) (q (q (w 0x11e6217847888f7 0x24d2436c11710d9 0x45449149358866 0x61608681849247) (w 0x1192423c5b1108d 0x10ac28e4465884e 0xb6e15882da8a3b 0x119a186c2b30619)) (q (w 0x109c2344467884e 0x147e215851e88d3 0x12aa28dc42b0a35 0x10a425344ab8852) (w 0xda615a8368894f 0x5021b5c2b506d5 0xac416c41418216 0xb5e15882d685b3))))) (q (q (q (q (w 0x106220dc1110835 0x44420e44198222 0x1c7e129871e883b 0x257205ac0b506dd) (w 0xfec4c1436f80ce 0x21be129886e92bb 0x23421fcc5b507f1 0x45434948d18b6a)) (q (w 0x260e2da89b08d27 0x1c8a315c2b30c55 0xa7c465472384a6 0x5e608681789197) (w 0x26524bcc2b312f1 0xad44c0499587f6 0x26ae2da89aa9303 0x152a4c2c3fb1309))) (q (q (w 0x16fc000454b8b3e 0x17062e080008b7f 0x22ddc5bb0001 0x173c00e40018b7a) (w 0x16f62ed811a803b 0x46a2e7c5dd0235 0x178408d45db8bbe 0x46e2f1811a8bbb)) (q (w 0xaf22efc6170579 0x1b4c2d442bd8c36 0x16a636785a88bc3 0x722ecc6130bb1) (w 0x1adc333401d8c26 0x184e35b86208bc7 0x16ea2eac6b70ba9 0x1ae42e745bb8d72)))) (q (q (q (w 0x177e35c85de8b9f 0x18622edc6a90bb5 0x1a2400046178d52 0x177634485dc8003) (w 0x18a215ec6890579 0x195c31d46198cae 0x16fe32b85be8c37 0x174230ec6570c39)) (q (w 0x18442f545d18c22 0x183e308860e8bd7 0x3a2e0c6110b81 0x48400741138226) (w 0x46608c800e8243 0x3a08ac115001d 0x47c0074117822e 0x184639a800e823f))) (q (q (w 0x3a310c73b001d 0x1d0c00746298e8e 0x195e37b800e8c77 0x3a333c749001d) (w 0x1b5c00746898e7e 0x1e003812e801f 0x4ba005c00b025d 0xadc20d400d801a)) (q (w 0x106615b8418825f 0x4ba20dc2b70839 0x109420c412f884a 0x106e212841a8833) (w 0x23fa20ec42d0845 0xffc46844238542 0x1ade25f89828d53 0x152a35cc5af1329)))))) (q (q (q (q (q (w 0xc1c4e7454b8b62 0x193431746cf8986 0x1b5e14f89ba8da7 0x45a37bc0e31351) (w 0x138239ac00b000e 0x6a4485473b90b2 0x16a239fc4e909de 0x1a444be8743924a)) (q (w 0xf5a3a3c7610ec6 0xfbc071858f110e 0xac0824749851a 0x234629189c28057) (w 0x19aa47fc09d06e9 0x23aa4c1c12f0b82 0x2656005800d000e 0xaac12f825903ca))) (q (q (w 0x3ca4d8c75d0552 0x126436549cf800a 0x1b2e3b087630d22 0x19ba193c46b064d) (w 0x126439d466f848a 0x275e16f83b28e77 0x72c4ecc2830555 0x2776165833693b7)) (q (w 0xe824efc88707a9 0x1632469c3d511a6 0x91415449e18d76 0x96c130899493c7) (w 0x277c2c649e58eba 0x1d3a4efc28d01c6 0xa3424c87610afa 0xcf24f3c58d0b12)))) (q (q (q (w 0x1b5c3a749e98c66 0x1bdc27c83d48daf 0x221432689eb8b1a 0xa3442489910d76) (w 0x18b419b49ed81c6 0x44a4f7c4bf09ba 0x143427d49f1804a 0x27d630e867693e7)) (q (w 0x27de253861d0d09 0x19d423249f9833e 0xe7c21d84fa8ceb 0x27ee03181048877) (w 0x277a4fec16f135d 0x128c44949df87de 0x72c2714893894a 0x27fe122854f055a))) (q (q (w 0xab415481a703dd 0x1aac4ff85589403 0x27fe35585530d16 0xaa2305c0dd0c15) (w 0xa541554a038506 0x1372503c1e5140b 0x126426e485990b2 0x282e1ab83ae9413)) (q (w 0x27aa506c4b109d5 0xaaa4f5c3ef01c6 0x9c1d94a0f8396 0x154c22a84e89423) (w 0x1d5a509c64f1082 0xaec1b54a1592d2 0x1704312863d05b6 0xf5c00a80390122))))) (q (q (q (q (w 0xeaa31ec83707a6 0x28661658a1786ae 0x17e450dc83707a6 0x7b42784a1d919e) (w 0x26563ae8994943f 0x252c1b54a218532 0x288e4b487589297 0x25d6262830712e9)) (q (w 0xe7c1e9832b0819 0x217444d864d1102 0x1032512c6cd1322 0x226c32d839f0662) (w 0xe7a513c64f0c9a 0xcb419a840d1152 0x28965128a2707a6 0x20dc16dc01505b5))) (q (q (w 0x289e1a284bf0672 0x1b1e25f83450d8d 0x13b2514c16308c9 0x272c2764a2b83da) (w 0x28924e5c33f068e 0x17043124a2d86c2 0x289c1b38039002a 0xf4c1eb88370672)) (q (w 0xd5c4d94a27868a 0x25d2518c4fb145f 0x28bc1e94a33945e 0x28d6299885c945f) (w 0x265251bc5c30d0d 0xd844db41e783ce 0x1934183897507ae 0x25a426285331322)))) (q (q (q (w 0xe8251cc7570eca 0x28ee1b083d90c16 0x15bc3b08a390ecd 0x1d4c3ac87690ada) (w 0x138c0af85549473 0x115c20c4a3d88c2 0x85410c84fd0aaa 0x18743348a3d0236)) (q (w 0x16242c684a50946 0x22ac2e383bf077a 0x16a4363869b1082 0x14cc28786cd1322) (w 0x162251fc345097e 0x143c51f8a418932 0x12fc4c888ab07ce 0xf3c51c4a3f8a66))) (q (q (w 0x1c643b38a3f1487 0x1d8251fc75b0ea2 0x2741bb4a458ade 0x26c2523c3b10756) (w 0x143c524c58d0506 0x26444558a391497 0x129a526c7670a66 0x293e2c4858d033e)) (q (w 0x1132526ca4d0ec5 0x2932528c2dd08da 0x251a526ca3f079e 0x294e2a9858908aa) (w 0xb7616082dd148d 0x19a430e8303145d 0x1d443ad8a310832 0x143c35d86c90ca6)))))))) (q (q (q (q (q (q (q (w 0x28be2878a490a66 0x143c51786c51491 0x1d8c52184c9098a 0xef41df83b5147e) (w 0x1b163b38a4d11f2 0x1da452684c51489 0x28c60f682aa945f 0xd740b185df0ce9)) (q (w 0x21041e985530aae 0x14cc35d86c10bf2 0x185c1ae83d28ceb 0x293c24b86831426) (w 0xd0c1a086750b12 0x1324299833f065a 0x293a33ac50f098a 0x19e434384650572))) (q (q (w 0x67c0b182190b86 0x16242c685530aae 0x196c32e88ab1082 0x28bc2878675081a) (w 0x14cc38c87510eb6 0x132451f87630ece 0x25a43628a4d098a 0x19d62b6876888cb)) (q (w 0x1d82362c4650eca 0xed45198a138aea 0x28be232876511f2 0x28bc2a584991425) (w 0x11943b287670d8a 0xdaa2a5c763068a 0xbe427546c58122 0x186c33442f989da)))) (q (q (q (w 0x122c048812f06d6 0x17e433d895d07a6 0x19d4519c5890d76 0x125c2ba8761060e) (w 0x1b141e946758eca 0xb6c19b46c592ba 0x28fe4e582db8672 0x18e436286510c66)) (q (w 0x127c2ef82bd0c46 0xc1c3a8875b1466 0x19d42ba87611486 0x28bc2cf85350a92) (w 0x1d941de83bb077e 0x15262a5876708ca 0x1d84183863d0d51 0x196446785f90aea))) (q (q (w 0x1b1c20685350a6e 0x1d9c38c8751068a 0x152e2a484650eca 0x115431ec1ed09dd) (w 0x1aa62ba87648ceb 0xb242c484b30ed1 0x125c3ae837906fe 0x12cc1e389b28967)) (q (w 0x2441a183411296 0x22ac44083d7081a 0x264442e83570c9a 0x1d84262830712ea) (w 0xe4c3a8875b0d52 0x1b1623286a88967 0xdfc2a98455143d 0xd041a3894b0db2))))) (q (q (q (q (w 0x1034048833f0686 0x2104326888107ae 0x25d4366899110ba 0x1b143b084c5060e) (w 0x1d443ad83930966 0x1d8c2a484650ece 0x4419e44b38a96 0x4ba362c2d10746)) (q (w 0x287e19e8491059e 0x1b142db8039007a 0xd0430e88b30cd2 0x22041eb840d0686) (w 0x226c326867d0c6a 0xc1c366899110ba 0xd643548761098a 0x12cc3aa8a2506c6))) (q (q (w 0x119438c87510eb6 0x2444c144b38a92 0xf4c2458039002a 0x19ec19b833907ae) (w 0x103432c88cf0bf2 0x26dc1eb4983860e 0x187428b8588936f 0x122c09786691472)) (q (w 0x19442fc89250d76 0x1d9c3a8875b136e 0xf3c3b285750ec2 0x260c1a18341092e) (w 0x152438c8751092e 0x1d8418385370b3e 0x12cc3b385350aea 0xb6a097c4650eca)))) (q (q (q (w 0x18e4311836b0576 0x5404880010b76 0xce41eb83d30072 0x196446785f9066e) (w 0xc1c09789cb081a 0x14d429b85750ec2 0x152c3b184b30b3e 0x1d9c38c87510a92)) (q (w 0x4be4b484650eca 0x15c415dc9bf0ed1 0xc4c19b436b8eae 0x442e04317862e) (w 0x119619d83370076 0x1d5a1b5c12f06d5 0x15dc3b244b38ae2 0x152e1228a028a93))) (q (q (w 0x16ee2a98a290aad 0x18e6262857b0ec1 0xda24c1c5710ed1 0x24e27e84fb0126) (w 0x275a31cc6390ead 0x15224dbc71b0196 0xc4c24549cb8a66 0x7b415743138636)) (q (w 0xc6e2c682450506 0x1d5a4ebc5c30cf1 0xc6c4264a298aee 0x152218dc9911156) (w 0x1b644c1831b0a1e 0x2174440840d068e 0x1d9c36387630c72 0xc6e097875706d6)))))) (q (q (q (q (q (w 0x15262c68871081d 0x1d5c3b389cb0635 0x15ec3ab431b825e 0x21361da89b28c73) (w 0x18dc0498481147d 0x127c2ef88b30c46 0x22ac31a8589092e 0x1b344c8885d0d36)) (q (w 0x10d431c8761098a 0xeec1df87510eb6 0x12063b2850f077a 0x13244c888ab1495) (w 0x12063b284810ebe 0xdac24083711099 0xc6c097875711f2 0x4bc25944818ece))) (q (q (w 0x1206240884d8ed2 0x18e24c1c3711365 0x143c52049cb825e 0x272c3b0884d145f) (w 0x12fc4c888ab0eca 0x1d9c1b584810ec6 0x1d5c47c83b51306 0x25aa1b5c31b025e)) (q (w 0x14cc3a68765017e 0xed447c836b0a72 0x1d9c09787570636 0x4be05888ea817f) (w 0xc6e22982f5089d 0x8fa1b5c2df0761 0xb3c1cf4481813e 0x25ae25184dc909b)))) (q (q (q (w 0x11b615f846d0e7d 0x260e455884114a5 0x104205fc0bf0eb1 0x7b415649cb937e) (w 0x42436c82631467 0x61251fc6f91473 0xdaa2edc5db0bd2 0xf6c4db45e9818e)) (q (w 0x17262e4885c9483 0xab2521c9f508cd 0xe9c1ef4a4984c6 0x2704162831f12aa) (w 0x113423684e90e7e 0xf7a18fc41d08d6 0xc044e18955070e 0x22042098337076a))) (q (q (w 0x11ac2d4885d0c66 0x1d340648100874f 0xbc44e083a70a7e 0xb2c38d831f067e) (w 0x11ac227844d005a 0x1d643b280bf0eba 0xbc63b084c5083a 0xa3420888710b1d)) (q (w 0x126437c831f87ea 0x1d641788763068a 0x15fc3a787690ec2 0x8c02f812e85e3) (w 0xd1c36c81010206 0x163c24b8a2a825f 0x1b6437c83f5051a 0xcfc1a283470ec6))))) (q (q (q (q (w 0x14ec4c888ab0ed2 0x14ec42e88811396 0x15fc3a782f10ebe 0x13143ac87570eca) (w 0xbc63b486390ec2 0xe9e1a28a3f0ec5 0x14c19d43df817e 0x1cfe029810288db)) (q (w 0xb2c016833b0e36 0x137422a844f089a 0x171c51f87630932 0x26da438c4c50c66) (w 0x1d5443b874d07ba 0x21c42d4853d0a7e 0x1b2a4dbc4c5017e 0x1be41fa8a39051a))) (q (q (w 0xf7c4db875f0a76 0x1da4178857f0e9e 0x1d643ab8765017e 0xbc631c8761083a) (w 0x113c226802d02a1 0xec4167875487bf 0x90c098802d0886 0x7c40fe874d018a)) (q (w 0x15c4178402d8a76 0xc9c3b142f18eae 0xc9e3ae833f068a 0x217444088710821) (w 0x2fc3b084c50b52 0x1d3452088768d97 0x1b2c29e853f0eaa 0x1da41f080bf064e)))) (q (q (q (w 0x1be401689a8864f 0x374078871b0e9e 0x213c09783b5005b 0x1b3435887690822) (w 0x21744408991110a 0xb3c236412f8a76 0xed401688770206 0x220409783a7081a)) (q (w 0x217435888850c66 0x105c36689910b52 0x1da4193875f0a76 0xf843b084c5017e) (w 0x4be1318568805b 0xc9e05f86c7076a 0xe9e12283b50acd 0x107417885710059))) (q (q (w 0x1d5c3ac87650c72 0x5ac0f38354805b 0xb22178c4eb09d2 0xdaa1aac3c50782) (w 0xbcc4e040cb8196 0xf2c16443c1889a 0xc8441d43c5879a 0x11cc4aa43218716)) (q (w 0x12bc274438b8582 0x11b60b08a428797 0x93e294824f0ac9 0x18e6366869b09f5) (w 0xbc413284b11329 0xe2c4aa85690a56 0x1d7c3b1846b1386 0x1b2e3ae84c9097e))))))) (q (q (q (q (q (q (w 0x1d8c162846b12a9 0x132425f86cb0ebe 0x11941d246cb8eba 0x25e43b182d1068a) (w 0x1404286808f1386 0x1c6421a841909f6 0x19a430f83610a7a 0x1d443ad83030c3a)) (q (w 0x16244ab84dc811f 0x196c455865f0b8e 0x1a6c04783d485a3 0x25dc31a86470ca6) (w 0xedc365885d0d9a 0x14f41b08a2d0772 0xf9c23e8765017e 0x23e3ac802d0ed2))) (q (q (w 0x12c4365c9b91329 0x14ac16282f10926 0x11ac4e189550ad2 0x27b437c44938eba) (w 0x23aa41dc3e70e37 0x21dc08280a10086 0x1d3406580c9075e 0xb43b2883b0a7e)) (q (w 0x124c3b184bf0eaa 0x2fc047875505ba 0x1d640168769079e 0x1c6a047c57d0e9e) (w 0x1d7c3b284c90a76 0x23c016876907ce 0x15bc3ac857d0e9e 0x32e511802c811f)))) (q (q (q (w 0x124e26484bf115d 0xd1424c84f70d7d 0xc1c26287630e8e 0x1d9401683e712ea) (w 0x127c30a44f78ec2 0x122c16982cd007a 0x1d7c20b843d0922 0x19f44ae84f708d6)) (q (w 0xd741b386530d62 0x25d442e86cd1322 0x2fc38c87510eb6 0x1d8418384c50eca) (w 0xb3622a802d07ce 0x1a2c27a867b12f9 0xd1424c84dd0d7e 0x14ec3af846b0ec6))) (q (q (w 0x1d9405f8455059a 0xf9c3b08307098a 0xbc43b142cd805a 0x14ac2c484970932) (w 0x15a416082c50a1a 0x212435d89550ac6 0x1d8426280bf0eba 0x1da4166802d07ce)) (q (w 0x15a2178c08f0eb2 0x2fc178853f1376 0x1d643b482cd0eca 0xba451342cd811e) (w 0x25a44ba86c706c2 0x10d42358763106e 0xc1c05f87190ea2 0x217432986350eb2))))) (q (q (q (q (w 0xb40478761098a 0x285c4ba42f18eca 0xb2c167875512d2 0xbc43af8417087a) (w 0x13143b286cd0d62 0x1d64016808f0ec2 0x17e451342f188aa 0x26ac34582e9119e)) (q (w 0xc1c26286b709ba 0x3241d744f5868a 0x18bc32683d306ae 0x177c1bc8a4689ef) (w 0x103417482db0c46 0xb2c50d864d0cb6 0x13d424d84f7106e 0x11ac3b1834512d2))) (q (q (w 0x14fc3aa875f0e9a 0x1154178853d0a76 0xf3c38c87510eb6 0x1d8418384c50eca) (w 0x2fc3ac802d011e 0xbc625a86ca85b7 0x138426e82eb08d9 0xbc43b18345106e)) (q (w 0x151c3a8875b092e 0xcfc4ee42f1886a 0x286c3b184e9089a 0xb74164830f05e2) (w 0x194c1b0835d0eaa 0x21744ba868b0c6a 0x1d941e7875d1092 0x1d8418384c5083a)))) (q (q (q (w 0x32c3ac802d011e 0xb6c2b185290a4e 0x26ea16ec2cd017e 0x1d942b482dd0a7e) (w 0x1d3a16ec2db017e 0x143427e826f0ae6 0x19f41eb84910ac6 0x1b344c886530d36)) (q (w 0x1d7c29d841710ba 0xb3416d80cb05ba 0xc1c2628765017e 0x23e016808f0ec2) (w 0x28b4065c3c90ea9 0x23c1da8765017e 0x32a166c02d07ce 0x1d9416680cb8a7a))) (q (q (w 0x1d92166c0bf011e 0x32e05f808f0196 0xb6e166856f0ed1 0x1d5216ec3c9017d) (w 0x191c04783b51476 0x1d84262885d0ca6 0xf243b2802d05b6 0x2912047c0bf011e)) (q (w 0x1da4016808f060e 0x37407f402d859a 0xb2047c0530152 0x2132016c7590196) (w 0x1324368853b06c2 0x9542b240cb8a7a 0xb6e2ba802c859b 0x1d7a178c33f09d9)))))) (q (q (q (q (q (w 0x26aa1bcc7550a82 0xde2236c3450932 0x11b43b182dd08d6 0x1d842cf80bf08aa) (w 0x2fa1bcc3e7076a 0x2e411f446d859a 0x11b42af850709eb 0xde41e085450e9a)) (q (w 0x15043af80bf005a 0xb6c3b482dd0eaa 0xe741e943798eb2 0x196446785f9106e) (w 0x25a41cec345081a 0x15043af846b0ec6 0x1d8418383b5059a 0x1d3405f802d0a42))) (q (q (w 0xde416e87550a8a 0x1a2a166c75905b6 0xd1424c84dd143a 0x269a1bcc3e7060e) (w 0x150c3a688990a0a 0x1d8c23584730ebe 0x167c05f802d06f2 0x1da409784550ec2)) (q (w 0xe644f74379817e 0x1d8c1a28499073a 0xf9c183845508d6 0x15a21ccc5410ebe) (w 0x1d341cc80bf04ae 0x1da41bc87550a8a 0xb212bc761017e 0x1d6416682570ada)))) (q (q (q (w 0x95e0168a2905b6 0xf401c8669143d 0xd0c1a089810c3a 0x19f420686c512ba) (w 0x196431a86470ca6 0xc1c424885d1322 0xd6416d8761098a 0xf9c16e8755144a)) (q (w 0x13cc38c87510eb6 0xed412b8759005a 0xb761a28a08859b 0x1da401682cd1451) (w 0x251a166c02d0ada 0x1aec2068589067e 0x284a1bcc3e70cb2 0xde44248399898a))) (q (q (w 0x1d8c23589c30a1a 0x95c01680bf0d8e 0xe763ac83e7059a 0x1a2c1e0c2dd1425) (w 0x124c23588490ec6 0x95c01680bf08aa 0xba419b446d8eb2 0xdec048894b0686)) (q (w 0xc1c4ba849f12ba 0x14342c485750ec2 0x1aec31a86530ac6 0x1d443ad884910ba) (w 0x95c05f802d09e6 0xe743ac83e7059a 0xe66016839908da 0x1d844ba83571131))))) (q (q (q (q (w 0x1d641e08762873b 0x1d7c26488490d16 0x11543b482570732 0x15d41ce43c1805a) (w 0x2fc01683c108e6 0x1d543ac83e7059a 0xe7612b87690732 0xc9a1e0c1cb055d)) (q (w 0x1da43ac83e7073a 0x7944f2432784ae 0xdec174894a89ef 0x79a174c40d066e) (w 0xd1c27886d902d6 0x257404882e9067e 0x1d841838975093e 0x125c193876305b6))) (q (q (w 0x15a428685250b12 0x18d4329839d0ac6 0x212442e86590d76 0x1d6c1cc875f0992) (w 0x2fc01684f30ea2 0x1da41f382cd04ae 0x4c30a41e78eb2 0xd8c1a183410072)) (q (w 0x1b3c4ae833d06b2 0x18d41f3830712ea 0x284c167885d0ca6 0x1d7c35882cf0882) (w 0x1154249846d0d9a 0xb438c87510eb6 0x95e3ac8257017e 0x95c166812f017d)))) (q (q (q (w 0xb4514876903ce 0xb34290884a825f 0xb605f812f005a 0x27aa05fc295054d) (w 0x12bc164412f851a 0x95e286856483cf 0x18ac31282b905b1 0x6401f808b0b82)) (q (w 0xe841cf83d307aa 0xb3629585668573 0xb6e160852712b1 0xba645986270619) (w 0x13ec28082170a3d 0xd8e08486d8864f 0xe841cf801905b1 0x154c268858885b3))) (q (q (w 0xae21ccc5330a1e 0x274c1bc42b986c2 0x196c4c1865c86f3 0xde63558378873b) (w 0xde431f86c90875 0x10ee1b085330a1e 0x212445588410731 0x103432c865b0cba)) (q (w 0x143c2c643998a66 0x124e357840e88db 0x288224fc5df0c45 0x4dc21f44d18536) (w 0x1ab42a9445d88ba 0xe6426984d50b12 0xaa21ccc5330a1e 0x1a9428d44d384aa))))))))) (q (q (q (q (q (q (q (q (w 0x78c45a44d58c3a 0x141e14b82a90556 0x146e42e865307ad 0xeba293c1eb1329) (w 0x87c104452b86e6 0x177e11582a88abf 0x196431f85f90571 0x104a311c53d081e)) (q (w 0x1d401946258776 0x18ae0c184908c4f 0x154a33dc38306ed 0x9942b446af8d56) (w 0x5940a846b788e2 0x198633084e28d7f 0xe82362c34f07f2 0xd841cf46cb86c2))) (q (q (w 0x1c6e06081008da3 0x8f23a3c88304e9 0xb43a9483b83e2 0x213626882a8805b) (w 0x13b4274816f0ac2 0x164c4f282a890e3 0x1da443888af896a 0x1d8c2d987670b5e)) (q (w 0x14a42b348718b6a 0x265443889e5128f 0x13b4274816f03ca 0x1d8c2d98767115e) (w 0x21c62d787690b6a 0x158423a84d1054d 0x14a42cb495589ce 0x25ec0f284d1132a)))) (q (q (q (w 0x1d74190895509d6 0x13441554321915e 0x15a2273c4e708ea 0xc8427384eb09ee) (w 0x16cc3b38871115e 0x16bc3b485b50ec6 0x79429343218eb2 0x13de2e5827489cf)) (q (w 0x232a016c3210059 0x16fc352432183fa 0xa7c27a874c8a4f 0x2654149821f0e9e) (w 0xab4154816f034e 0x11ea294c02d0ac2 0x14a629482fd13fa 0x16742b2850d13cd))) (q (q (w 0x1d761c6852e8ac3 0x83a438c22b0ac9 0x22be11e82410182 0x103c32d88ab0ac1) (w 0x1b6437c83f50212 0xab40d3899503d2 0xed43b487630b3a 0x15222b0c02d10e2)) (q (w 0xaa24aac3f50212 0x98c29487590ac2 0xfd435e858c8a53 0x16743b2850f0df2) (w 0xed42ba8283005a 0x1af64d684e08ac3 0xfd42c786c30b8e 0x15843b084990df2))))) (q (q (q (q (w 0x16942ce82ad0396 0x1d641548283005a 0x138a2b0c7630ece 0x224c35e4957935a) (w 0x118422f85190a2e 0x171c42085590aae 0x1d443ad865f0cba 0x16942d0859d0e32)) (q (w 0x16744de46bd805a 0xfd435e8969805a 0xed415581cb0df2 0x15624c1c763048a) (w 0x210435e858f09b6 0x269e32d865d1156 0xa0c37c83f512d2 0x91401685a10b3a))) (q (q (w 0x14a43b385611306 0xed43ac87690ec6 0x146428b88928a53 0x16942ce89568a33) (w 0x1674230855902be 0x117c27145598b42 0x15862d2859d069a 0x1d9c2b085590a31)) (q (w 0x16342c7850d0ace 0x19742e388ab1082 0x1d443ad865f0cb6 0xab40e5859d0e32) (w 0x26f401682a90506 0x35a2acc02d0b3a 0x5644ca80bb0452 0x1d9c47c85610a32)))) (q (q (q (w 0x16342c7850d0ace 0x197c32d85c71156 0x167438c87510eb6 0xa0c15681a70396) (w 0x10420acc2a9137e 0x7a436c834f1312 0x16742b3822b132a 0xb415482ad034e)) (q (w 0x5b403a8a008ac3 0x23e405d80d9020a 0x26fc2ac81590ac2 0x5663b1802d055a) (w 0x1da22acc0e307a9 0x566294875902b2 0x98c3b386bd1379 0xb42ce82ab0396))) (q (q (w 0xa544f24561848a 0x16744d346bd8dae 0x1d9c4de802d0b42 0x16742b082830d7a) (w 0x1d8c4df8245005a 0x3541c480a68ac3 0x23ac013801f075a 0x21dc45e810501da)) (q (w 0x1d3414f874f0176 0x23e41dd825904a6 0xb42b082630ece 0x14a43ac876902b2) (w 0xa404e811282b3 0x27625f876e8053 0xeb63be84c50edd 0x402294c4cd0edd)))))) (q (q (q (q (q (w 0x1af61d785618142 0x229a43bc0470229 0x7740e348a78176 0x255e05b889c91f3) (w 0x224a4b4c28d0b1d 0x253a449c45f08c2 0x4243ba494f8976 0x34005889c9307)) (q (w 0xfac24f49898ef2 0x167c15c82d907da 0xd842fc863f0b46 0xb6628784fa8573) (w 0x1b6a1f5c3e70ee9 0x6fc35f43ed868e 0x77c0e1463f804a 0x269e1f489848d7f))) (q (q (w 0xd524c4c0071311 0x1dec3b8846b0796 0xed43bc84c9145a 0x168c2cf85a50b36) (w 0xf2e3ba83e70ede 0x169421d8a2d0571 0x167c287837907ce 0x1dc215cc5a30b36)) (q (w 0x154c17782b91086 0x162420686c11082 0x1db43bc83e7073a 0x166c1da87770e3a) (w 0x1dd428785a30b3e 0x125c25784ad0f0a 0xae63c083ad08fa 0x7b436d83470edd)))) (q (q (q (w 0x22041f58775081a 0x13b422a85530d66 0xed415c850f09d2 0x1e042d1859f0b36) (w 0xae61d6856f0f0a 0x1e0415c83cb0f05 0xae61d6856f0f0a 0xeb415c857b0ee5)) (q (w 0x1dfa15cc3ad0aea 0x1bea15cc2b9013a 0x172c2fc88ab025e 0x103433286590cb6) (w 0x168c2d2859b07ce 0x1dcc2ba8781067e 0x1dd42be876b0af6 0x1e1215cc3b50572))) (q (q (w 0x71a15cc2b90ade 0x13043a6437980ca 0xf2e0ea81c4873b 0xdd215cc2b90759) (w 0xf9c20643758706 0x23521f5c5a30b36 0x72221dc6d106c2 0x23fa359c1c71246)) (q (w 0x3a444e46c18706 0x1de44c448d581da 0x248e12f82ac91ff 0x964154498983d2) (w 0x26ae0a281c29353 0x26de14a829311fd 0x1d343b7806507d9 0x26ee1a2876e87db))))) (q (q (q (q (w 0x108a365c53d0d95 0xd2436d49bd81c6 0x143442549cb8efe 0x96412f88fe9097) (w 0x108c497894c93a7 0x7f427e4423851a 0xeac01483b093bb 0x48c0ea88f08053)) (q (w 0x279e2fa81b693cb 0x41a466c0c31199 0x4124f5c0c301d6 0x19ec1d849ed818e) (w 0x27f604d811693df 0x2502504c0470d65 0x41408180c701de 0x27ae44b890f13d6))) (q (q (w 0xecc1d782f305c5 0x3bc075894085e7 0x52c1204941921e 0x45408981c89427) (w 0x31c061872e942f 0x114c0b481509437 0x5fc3fb4a1d889a 0x24860778920943f)) (q (w 0x9ca50fca1f0f1d 0x180c138485790ae 0x25041ee8a108c07 0x21d444b890f01fa) (w 0x4ec3104897912e 0x225e44b89ea921f 0x244a4a0c20f047d 0x1b7209ac13d026a)))) (q (q (q (w 0x7f427f413d83a2 0x288647b881093d7 0x127e158849f05ad 0x6d2511c5d709fd) (w 0x7f41194a258bea 0xadc2128912944f 0x28ae0f280be9453 0x6ea516c0570371)) (q (w 0x9c22946038c06 0xd243dc4a39804a 0x28fe1a788289477 0x6d413881311075) (w 0x27f241dc5f50b96 0x27f6120823d018a 0x113a520c13b0fe9 0x5944934a4388d6))) (q (q (w 0x3140a981250246 0x13ba493c23f047a 0x9c2522c33f08aa 0x7ce14f81f3050e) (w 0x292e05880b70e5d 0x13f20f3c2f703cd 0xd2427142f7882e 0x29065208774949b)) (q (w 0x1f2a4a2c9450059 0xce2527c7730a8a 0x16d44224a53868a 0x250e4a185e0908b) (w 0x16741f489b507ad 0x10e419b49b58b4e 0x16742e3863309c6 0x1bba21cc5a70b4a))))))) (q (q (q (q (q (q (w 0x1c3144a5583ba 0x1a52bc80d0016 0x1cd252cc1d703a6 0x223252dc1d703a6) (w 0x29763c9800b000e 0x21fc52fc29f1119 0x40408180b700ce 0x1a40824a61835e)) (q (w 0x2272532c0b714c7 0xa7c3b94a5f94be 0x3bc52f4a678f1a 0x22ea52fca6114ca) (w 0xa8c4e64a6981d6 0x1c7c150874c939b 0x1dfa535c253139a 0x29b619f834909da))) (q (q (w 0x16941eb86d30671 0xecc25c4a6f8b4e 0x1e044b6850f13be 0xc1c3be8575092a) (w 0x16745368a6f0602 0x71402981ad0b4e 0x70c1f780e30346 0x1b6c05881010142)) (q (w 0x1bec3c2887f0ede 0xa6c131871f0f06 0x29940e28065035e 0xa5453582530346) (w 0xd2453744b98556 0x44c0e1487f860e 0x25b60058007022a 0x277e0c680670389)))) (q (q (q (w 0x29944ef873712d9 0x220434e4737917a 0x70c02189f08d3b 0xd844c249f1838a) (w 0x964502873694db 0xa8c4ca473784be 0xaac502c9b7052a 0x97c12c82530e6e)) (q (w 0x1cdc53582aa8e6f 0x298645d8a6094d7 0x274c53081a313e1 0x94c39b8a6b0556) (w 0x3ac25c8a6694e3 0x29ac4e98a6114e2 0x1e6a25cc2530e6e 0x196c2ba88ab08da))) (q (q (w 0x42418384110f2e 0x1e2436e834714de 0x714533805300ca 0xfd42d3859d01d6) (w 0x1bf453089f101ba 0x298615582830346 0x2984537c00d14b9 0x1e4c3c787230f3a)) (q (w 0x1cdc53584b9053e 0x97c131825904a6 0x274c0e9874c8973 0x1c8e129829f0542) (w 0x6f403381170501 0x6f645e8a650206 0x1a24029887f0e4d 0x195c1f7857d142e))))) (q (q (q (q (w 0x374461863b001e 0x22f40de8a6501da 0x74c45a81dd03be 0x12e4391886f054a) (w 0xa042bc820c837b 0xfbc43f8752841b 0x414458876100a6 0x1be405b85730afa)) (q (w 0x3c4076875711d6 0x26c43b1820d01ba 0x6840f186d9117a 0x10e421f4737932a) (w 0xc1c3368457082e 0x1aec361877b0692 0xfbc5178a390ede 0x22e43be8781083a))) (q (q (w 0x15cc2be8579020a 0x72c2d285a10b3a 0x23543b986fb016e 0x1b6c45e820d01e2) (w 0x68450381e30efe 0x1cdc15189d30f06 0xa94391886f037a 0x98c12c82530972)) (q (w 0x63408a41a184be 0x10e6006896c837b 0xe161ed838506ed 0xc1c4a7862d0671) (w 0x169c2d2859d0692 0x13bc191890a87b7 0xd1c4da44b989d6 0x124c2ab46c3860e)))) (q (q (q (w 0x1c8e18d82e08927 0x1cde0b581670385 0x702437ca090391 0x1f0a0e0c16b02ce) (w 0x1c5a43fc347069e 0x222a45ac3e707d2 0x25b63c780ed01d2 0x1d824d3c59d134d)) (q (w 0xa7c47f46c38d86 0xfa437e49b194ba 0xa7c3c949b58f1e 0xce2504c00d11fe) (w 0x12b42754a2f919e 0x29761838336895b 0x40c0e080470325 0x246e074891a8383))) (q (q (w 0x1a40328067001d 0xb2c4f4865094c3 0x1b0c3ac49e987a6 0x1b643ab87530df2) (w 0x1d5c15187728d87 0x23ac151889c8ea7 0x1c141fa87ee91d7 0x16844694a6b916a)) (q (w 0xa8c3b148d38b4e 0xa8c3aa4a718efe 0x26c1064a738ee2 0x190c365420d8502) (w 0x190e20b877a8503 0x1f4041832500a1 0x1f61498a0480a3 0x1df2041c0b101fd)))))) (q (q (q (q (q (w 0x1b6c3b783db0afa 0x7a4081805314e2 0xa5c45c807d03d6 0x68415681cb0526) (w 0x562192c57f0ea6 0xab40f583250546 0x1f414b81a10b4e 0x34a192c1a10552)) (q (w 0x2dc01880d9071e 0x684149807d071f 0xc9407680e911d6 0xaa203ec1a10552) (w 0xc0c4c043258526 0x299403e47538612 0x23ae0b680d29173 0x1f450b80ed0205))) (q (q (w 0x260407480829303 0x1a241ed872e8107 0xa5c43e857d0afe 0x77c31d82a900a6) (w 0x1c9c53081af0396 0x1f40d082ad00ce 0x1f645c8083117a 0xab2041ca6b11f9)) (q (w 0x5340e343db84c2 0x21f629a8848829b 0x108624a85750841 0x15942b382fd1391) (w 0x22e626084e2892b 0x64a47ec3450821 0x1cdc4c0c1c7008a 0x27260b581670246)))) (q (q (q (w 0xabe0b38165055d 0x1402502c46b09d5 0xc1c1eb4a618d36 0xd4e1a982c894e3) (w 0x21662d6849910b1 0x113a53ac17f0919 0x17cc0dc4a7788e2 0x1ffc2d988328be7)) (q (w 0x21542d448dd91ba 0x38c28d4855882e 0x68406b451b8542 0x9040df82ac94f3) (w 0x29ee06481a1020a 0x29f63f983bb1441 0x29fe07580ef0225 0xbd61d582f51131))) (q (q (w 0x2a060e9829b054d 0x2652541c0450385 0xab40d3822902da 0x2e453c80d90552) (w 0x5b60d083b50e9a 0x25c3958a7d14b5 0x29ec53c823f0442 0x74c0eb83b50172)) (q (w 0x229a04bc1a1055a 0x8a41158a790ace 0xaa41da809711fe 0x68415681d303ae) (w 0x25e14f82a102da 0x79a0b6ca83038d 0x15a425c8565071a 0x22bc13d823c83cf))))) (q (q (q (q (w 0x5bc0b481c68443 0x296e23a84b884f7 0x8160608205047d 0x211c25e887d0d55) (w 0x21f64dd877e908f 0x29ee0f181e911fd 0x255a434c4c710d1 0xea436049578162)) (q (w 0xe1605083848753 0x255a360c25313a5 0x16b44a749578172 0x211625f8844929f) (w 0x11b239ac00d0e69 0x16b44a6446d8b56 0x1b2e20086ca929b 0x26c24e9c0b713f5))) (q (q (w 0x100c36749b19412 0xe2e161838a8d9f 0x1b4222ec53908b9 0x225c0ac46d18a7a) (w 0x282625f8a5282b3 0x23f2514c1111451 0x12fc52648fd8b6a 0x252e15a894a949b)) (q (w 0x135216dc2c705b5 0x16d416e44d58856 0xba615982e885bb 0x108a065c4030195) (w 0x23dc24a44238b5a 0xe3e092838e892b 0x211a529c12314b5 0x16ac4b848478b62)))) (q (q (q (w 0x1b1e2da86c692e3 0x224a51ec5b11479 0x16bc4aa4893884e 0x1466214851892ab) (w 0x216209ac10b0269 0x130c42a48598976 0xe662d1839890ab 0xb422d1c5b113fd)) (q (w 0xa8441d42d18b5a 0x188e1fd86229077 0x2822368c4010da1 0xffc47e49ff87fe) (w 0x28262638a7491fb 0x279216ec4c505b9 0x141c749e58256 0x1b1e1ff86c6871f))) (q (q (w 0xc7a4bac40312e9 0x100421d431f8b5e 0x215629d88548877 0x21221ccc59b0731) (w 0x15c19d4a5b8a7a 0x29d61fe82cf068e 0x2842537c79314dd 0x115c2d14a118046)) (q (w 0xaf423185dc94fb 0x2241bf80a50ba6 0x25c07189a701f2 0x1dfc3bb871d0eda) (w 0x75c4d8821103be 0x77436d810903a6 0xa7c150874d04ce 0x299c5348a5e8113)))))))) (q (q (q (q (q (q (q (w 0x17642e384e30112 0x128c20986650cbe 0x42418f83f5094a 0xa6437d878512aa) (w 0x16740d082a90506 0x72c04b85a70b4a 0x77c3bf81dd0db6 0x1d340e981d71362)) (q (w 0x226133829f0542 0xab2052c361134d 0x1dd404480f98342 0x38c5364089853e) (w 0x10fa231c0970b3a 0xc4e745d3882e 0x77c4e5471d820e 0xd143ba49a783ba))) (q (q (w 0x26c24e5c29f0112 0x7140d2827b12be 0x272c3bf84ed09de 0x99c150874d134e) (w 0x1dbc044833f053e 0xfb43ba41a5853e 0xa7c1508089034a 0x1f241a386f28113)) (q (w 0x1b541a38700834b 0xafe15f890a853f 0x25ba1f6c2cf0881 0x19ac20d490b8182) (w 0x269e05c808892df 0x8fc46080a305e5 0x9344ca40a38342 0x121413b49cb84a2)))) (q (q (q (w 0x83c0028152939f 0x10bc21884ea94bf 0x1f24167881e94db 0xb8e17183b09507) (w 0x125215fc2bf08f1 0xfa423144798296 0x1d643b287550eae 0x27c2231c2a10df2)) (q (w 0xc6c23d4495808e 0x242c006447b889e 0x304240871a950b 0x30400480a28e37) (w 0xa3428789548147 0x1d62543c0970b4e 0x13f435449ad935a 0x8642de85e30832))) (q (q (w 0x12942c6876104d2 0x1d6c38c85a1129e 0x169427084350542 0x9a62ce80f90396) (w 0x594354c0b90481 0x91415484d11513 0x9a415087690112 0x11842a786c91156)) (q (w 0x196407c865f0b8e 0x16742d3840d0cb6 0x273c3b04269812e 0x14742ba8285042e) (w 0x9da10bc2a10eca 0x13e42e182890332 0x187435282170a26 0xf5c1bf83150c3e))))) (q (q (q (q (w 0x1d6c38c85a70ab2 0x12cc07182a10ea2 0x17e433285cb0df2 0x155c28c87690cb2) (w 0x138432e88410b42 0x169c206865f0b8e 0x3e40e585a5012e 0xa843a887190b3a)) (q (w 0x85e230845f04d2 0x2132134c9d708cd 0x93c29088af028e 0x1d9c36b856502b2) (w 0x2241508267042e 0xaea0a3c4cf08aa 0x7a40f189cb109a 0x272c54481ee842f))) (q (q (w 0xa8404480f9099e 0xaee2b88a1484ef 0x4a415d89bf1161 0x26b40a3821704ee) (w 0x51e15080f90112 0x1d62110c1650441 0x13d20a3c2a1028e 0x2244e582a9043e)) (q (w 0x1d8c0f281eb132a 0x51e15080f9028e 0x16942ce89ad09c5 0x51c15080f90396) (w 0x104c10b8362828f 0x51c34a8881081a 0x169c2ce8763135a 0xa8407c8089012e)))) (q (q (q (w 0x3e43ac84e7028f 0x235a10bc2a10df2 0x133c1fa83e90966 0xaee150884c84ef) (w 0x1b6408485750d85 0x51c3ab80e303da 0xa8407c86f90eb2 0x904224856486c7)) (q (w 0x2a1c06483b30ece 0xd5c1b1876508c6 0x16743ab80e3130a 0x143404482770212) (w 0x1b6414685a712aa 0x1be43ac814703da 0x9de04b82a101f2 0x1d9c1b1c46b0ac9))) (q (q (w 0x9dc2bb8765150e 0x169c14689550a1a 0x51c0f686d9012e 0xa8407c86f90eb2) (w 0x9dc15d88d684ef 0x3e43ac8147099e 0x85c09282a10df2 0x87c49341478342)) (q (w 0x26540a3884d0552 0x3e40f289cb03d6 0x85e15082670112 0x7a40f189cb1099) (w 0x14062894084ef 0x1484457816502a6 0x115c3b3824f0aca 0x197c2e384e308aa)))))) (q (q (q (q (q (w 0x68437c810907f2 0x56413b86d9069e 0x169c2d2859d0eb2 0x3e40e58089012e) (w 0x1d8c0a3875f04ce 0x44a062c2a1042e 0x1b7a0a3c9fd0292 0x3e41a7834503ba)) (q (w 0x28ec3724153818a 0x3e40ee815302b3 0x93411d4153818a 0x93e146846c842f) (w 0x2964005800d142d 0x188213bc1d303ae 0x74c52c800b001a 0x167434742bb83ae))) (q (q (w 0x72c04b85a50b42 0xaea1fcc15301f2 0x3215dc801049a 0x343334463849a) (w 0x12ce40880070016 0x1202268c72308a5 0x3bc08144818182 0x51a27ac06709cf)) (q (w 0x147640884f9950a 0x22428e88f709f1 0x3140eb81d30342 0x244400544f981f2) (w 0x3e40eb81d31022 0x269c11f80c509f2 0x2a28ec1a10112 0x147447b84790446)))) (q (q (q (w 0x13e44d38241047e 0x2240d081d303ae 0x88e26780c501f2 0x2241268911047d) (w 0xf9c2b688b088f3 0x1f8c34a8881081a 0x83c22b857709c6 0x1674509823f1002)) (q (w 0xa8413385a70b4a 0x54c0e58089012e 0x2c3f980090446 0x3e40eb81d308f2) (w 0x1cd20a9c1a1018a 0x52c121844f085a 0xfe422a84570576 0x74c1118089048a))) (q (q (w 0x83e07c80c503ae 0x51c0df848101fd 0x314044820f0482 0x242c0a340ff81f2) (w 0x2240a980ff049a 0x3fe04480b9018a 0x54e3ec850f0fb9 0x2c12680b91425)) (q (w 0x51c1268a58841f 0x88e0ef88090c76 0x83c111846313f9 0x77c0e981d71012) (w 0xc1c248414b8296 0x3e40a58088841f 0x3120a5c0ff018a 0x80c10b42238bca))))) (q (q (q (q (w 0x18ec0608203801a 0x88c0818069037e 0x20240eb81d30112 0x3fc07c80c503be) (w 0x3f4101863a8183 0x75c0e98069037e 0x10ea07ec1df1012 0x20a43fc82cf07d2)) (q (w 0x2cc3eb87e90e22 0x168431d80a301d6 0x1f0c0a58819012e 0x3f413b824d01ba) (w 0x3fc0ef88090182 0x25e04480f9018a 0x93404b8005028d 0x202404480fd04ee))) (q (q (w 0x3fc07c80c503be 0x19c08240978182 0x22405c80c5012e 0x25e1c383ae8113) (w 0x1632051c283118d 0xa4c21c40b3910e 0xd8427d40c1852a 0x20342878814818b)) (q (w 0x143c52b40f99022 0x2c00686671112 0x46207ec0f9000e 0x10b4003800b001a) (w 0x51e006811281ff 0x52e416850f1051 0x80e38983ef0fd5 0x155210bc50f0f05)))) (q (q (q (w 0x12407d422388ae 0x16e44a74049807e 0x7840e2423f929a 0x94011824083c3) (w 0xaee1a4823e8543 0x11b215fc2bf0971 0x265c23643f98b9a 0x26aa21dc5330b56)) (q (w 0x21244f0446383ae 0x15943ae856888f3 0x118a240c26108e2 0x9842b24463831e) (w 0x13ee0fe823489f3 0x159427c825b01fd 0x2c003868889f3 0x45228ec805001a))) (q (q (w 0x1c9a290c00d000e 0x1ef4006800b000e 0x1efc09d876e8b73 0x132c26388168b9b) (w 0xb4044874e8d1f 0x1a9623583de8d2b 0x1a6627e86990369 0x10fc27e845504ad)) (q (w 0x105c09d86710d36 0x9c431086070c0a 0x6bc263817f0d4a 0x7f429f822d0112) (w 0x95c35f899484af 0x29bc141856f0a3a 0x15b452b8115052e 0x2c003811301fe))))))) (q (q (q (q (q (q (w 0xa6c2a38a21001a 0x23fa08ac2a90532 0x1c0898115047a 0x28840058735001a) (w 0xaa414c829b0a8e 0x1ee418387de822b 0x224151876a84af 0x1b0e0f583da8d7f)) (q (w 0x8ca08ac263022a 0x105c09d8a09127e 0x1b5e0fe82a30a7e 0x11a418a837f13e9) (w 0x140427e82eb02c2 0x6d421f84430922 0x132c20b817f0dae 0x17ec4928671112a))) (q (q (w 0x7f411985f70bae 0x11a615185430276 0x17ee09881750385 0x1df236cc5431035) (w 0x104237cc76b02fe 0x195c440810907d2 0x1cbc33385b3146a 0x224314888b001e)) (q (w 0x340038897098e 0x265428e8a6f0016 0x79419f8433044e 0x13a42cb81ed03be) (w 0x15bc08a897b09d6 0x89e2b685710ae6 0x1b5c50488e10e85 0x295c3108417112e)))) (q (q (q (w 0x34003851d14de 0x1a3c43382590016 0x91420e83df0d7e 0x1b5e12988970d2a) (w 0x195c44583e90e5d 0x34003888a8e33 0x42400747238016 0x77c36b47358cae)) (q (w 0x1b5e24b843102d6 0x29723a1c089144d 0x1b5c155474f898a 0x15bc08a8227096a) (w 0x13aa113c56d0ae6 0x164e15284b58b26 0x1c8a36bc00b001d 0x1c31047238fe6))) (q (q (w 0x1d5e400800b001a 0x16a444a81b50276 0x5fc44b87230b66 0x265425989b1098e) (w 0x15bc47f851d14de 0xf7c12c88670ae6 0x72c0ef81e504a6 0x89c2c8897b09d6)) (q (w 0x15bc20e81150b26 0x12d415342278ada 0x153c21f44b5844e 0x171435884fd0e86) (w 0x6d42f685ef0bae 0x5fc0fe84170276 0x1e343b987ed0fca 0x1afc43387e70fd6))))) (q (q (q (q (w 0xa64154454f8d1e 0x164e0068a568b23 0x7ac11385910e45 0x1aa22f7c4b503ca) (w 0x181c44a81b50262 0x1aa60bf84c70112 0x1aa43adca0304e9 0x20ea354c17f0112)) (q (w 0x16cc29985e11406 0x1aa407187150e26 0x5fc2638089112e 0x1d7e51285e08d53) (w 0x1bec38685b30276 0x1d8643388970e2a 0x23842d981fd105d 0x225444285a904f2))) (q (q (w 0x1d8e04488970bda 0x1d9e3c1813b1039 0x16cc4c888850eb5 0x38c3b181b50ece) (w 0x1aa41ef88670ec2 0x22444b84c702fe 0x1aa42c8851c8d53 0x15b42b7841d022a)) (q (w 0x1a540f281eb0396 0x77c2b985ef112e 0x29ba354c227096a 0x7940f586a90b22) (w 0x1aa611384b50ae6 0xa144cf80df0269 0x1f9441d81f10512 0x4c4227854f1342)))) (q (q (q (w 0x17d443481b500aa 0x14cc04485b30bc2 0x1fb438284c702fe 0x1e343d287e10dc6) (w 0x45435487e70fd6 0x15b42b7841d0ae2 0x7b40f581cb044e 0x15cc2f788970d2a)) (q (w 0x140202ac4b503be 0x16b42d442278122 0x22433144b58112 0x17be1c6886a8a9f) (w 0x22c331c1fb0471 0xd844f546a98112 0x155421b87428eb7 0x21242f086ab0bfa))) (q (q (w 0xf442c647618112 0x175c455827309fe 0x167c2d2859b110a 0x14fc2a287d887a3) (w 0xbec03b80328ec7 0x414080809501aa 0x10bc2b140338162 0xc1c40b40778866)) (q (w 0xbee19d8339059e 0x1df43b3c13b102d 0x1f023b4c1b910d2 0x282240ac4cd098e) (w 0x774155483b8932 0x22403e8788909b 0x221e03281e090d7 0xcea485c1e30555)))))) (q (q (q (q (w 0x1cea493c2cf0992 0xf5a49fc5ad0692 0xfc430e47478e8e 0x25ae1a5896a9283) (w 0x187a4cac3f50e05 0x262a4cbc3f307e2 0xfcc4a0498b877e 0xd2c0cc84a89283)) (q (w 0xd2e26088b909be 0x12a63eb84bf0f69 0x269e12482470b85 0x27724d6c1530aa9) (w 0x40a4dfc7d902a6 0x28e417049cb80ca 0x1c0a170c31b08a6 0xf9c208431b851a))) (q (q (w 0x1cee25d873a939f 0x24a34ec69d09f9 0x51453b49d78c6e 0x13de27b85e093bb) (w 0x1a40338a6910f5 0x163c24283d693c3 0x27ae09881c2890b 0x1f5c370834f047d)) (q (w 0x8fe0e581df03ba 0xaac15689370d2d 0x284e2f5818493eb 0x1a5c11981a313d5) (w 0x27ae15582ad048a 0x1ed42ba84c50fa9 0xfbc11f87cc942b 0x15dc2ba87cb0faa)))) (q (q (w 0x8fe3c58703051a 0x2896292825b0acd 0x273e2d6834f139d 0x1722254c1df0951) (w 0x225c3e6834f07ea 0x1e2c04487030b5a 0x77c3eb81dd0dc2 0x12a43b8823f0ec6)) (q (w 0xf4453487ca847f 0x19c2fb815310f6 0x27d44f587db00d2 0x167c2c180891492) (w 0xa0c3c587d903fa 0x8fc3b88a150556 0x7a3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,130868802688602808906743815),(20,972895730300936330),(21,13355827335),(22,95663820357678),(25,972892429752623238),(36,703177750375228977241928114187),(40,6494028612805793497224),(42,16980517096),(59,16711983320),(62,12550848575),(65,16913219677),(68,516155),(71,1812127759),(73,7505328436485266815150815311478868),(75,1103500670391722134),(78,100063142338614),(81,132503500611645),(82,2332717292293872877564855278870554),(89,12802616916633994362940),(90,14430150803),(95,102816686669997),(96,8412566580757278351528),(98,111829992268435379385491543),(101,316947410474810426097557692478),(124,1135043461781430389),(126,76171477310752275358351477),(127,124806650757288),(137,91819019944070),(138,16980582641),(139,98416089710726),(140,124804368777350),(141,14905419600110310195234),(142,92918531571846),(143,95117554827398),(144,99515601338502),(151,517286693199637728055689100903967705489437),(154,2089335797133173826439968242941962),(158,6862837375892594237487),(160,10847144907794660253702),(163,68915413320611904489603206),(165,9298249016208954138736),(166,1040428282691043463),(168,819750800968704134),(169,9298249001915302977622),(170,1035927981128999046),(171,1035927981531652230),(172,79172421288017),(182,96768768655499),(188,2170465435547780508135207559380998),(192,1801487131491844102),(194,10994736874783114616842),(201,1053944578930204810),(208,1515583),(210,1134986279256858705),(222,842269349062525062),(224,70729023469513376548593806),(240,1085463728873414798),(243,5111783787106310499644423416447148),(249,11585118260682304167978),(257,1089990964980629597),(258,102816686727315),(259,747749032988717620942231429162),(260,837769598330101906),(261,1089973376620331187),(262,56826413423925238221193367),(263,109411845440759198718222378),(267,9150404784419448447030),(272,73146985784707876111392937),(273,930969599633477189230731780152),(275,111829992263922430687535123),(287,529894558580166914093427114016),(295,114852565094406981989916701),(299,119853948862539),(308,2434149150677748454006948261855266),(315,1026919682966675598),(317,128104850071694),(320,21269980649851854681295169527417667606),(335,79171347423260),(336,101167351849095),(343,12617851047),(348,119309226336310),(349,309519165923766788373264859153),(350,14794739153262386675778),(351,5111781311226231937892171847663784),(358,1121515068766748853),(360,7160307149515210233205920570769488),(363,12027664488512367419398),(364,111830250545372059864416338),(365,9335174029561080512725),(366,111225787599529900205940815),(368,1040455773099180175),(369,8486475169636828758150),(372,262473514573395310948597170186),(376,132506990280785),(377,1035946125889290374),(378,1049465171511795922),(379,111829992268435379989569586),(380,132506990485680),(381,55500015477353159184325238437018460174),(383,977373487780929670),(390,12175328513094859710474),(393,13355938164155175641165),(395,100949364644907249755070534),(397,963839045505884219),(399,309517654397566396361548759069),(400,292188608102538696927247286294),(402,12550865077),(403,7545972485668620737230982064275538),(421,500956126577885104443526716218820102840363),(425,8892357580805304320145),(426,1121521666105204940),(433,1121530463808970936),(436,12470404365078758055954),(437,1040450275608019079),(439,129204361674891),(442,981904030141407378),(444,96768768655505),(450,133055739748507),(453,9298280542513911234761),(455,12349415559),(456,121508115734677),(460,2535600816706752643054070257090622),(462,819750797277257782),(467,136905572950073),(468,119861331779735),(470,128655075172406),(480,12617973809),(482,136904500256972),(485,1085463729074946190),(488,529894558580157879405442154528),(493,16711549097),(495,8560329705972183711912),(501,106390084312058685821747280),(502,886400735498763035596462612518),(507,16913244378),(508,13688047119174080364604),(524,194620672491619),(525,194621209395299),(526,16242262243),(527,15705358563),(528,1062978720112394410),(529,309519165923766777377276010522),(540,8412526042313250930856),(541,309521584070634995852744572988),(552,1044962122311188519),(558,108203325463027739284398121),(561,1058472918575866025),(562,556757449782777159774275282973507859963922),(563,13282196222757367775272),(564,163354646046384696539016463816118745096239),(566,14020088512500852293692),(571,1080992019110232232),(572,2596457949944826978038276447256636),(573,9150666051479267508390),(576,9298280542513239851177),(578,517286689427102108695301729244003095109658),(585,21270102396309607517792518952217673760),(586,792729752087707787),(591,247614002861602096447494873094),(595,13429734148749316948012),(597,13429788193594314162220),(598,1139543212648366256),(601,1116991675178483832),(602,128150749096656005726191675),(604,9298244509318241452204),(616,1040455773099180166),(617,16711647415),(618,297140974714950986839901093940),(627,14698004619),(634,14698274955),(635,2596440616365613470554450263621658),(636,1121530463204958380),(637,767558491911644794567556259862),(643,139100771459196),(652,2535600817311215543840439949131810),(653,21270041529267106657726320818088435741),(654,1053941280395296874),(655,13724936103172250435636),(656,8412526040113959207050),(659,13761568335255637671942),(660,100063007653935),(661,1094493471136465043),(662,1117027414004367540),(663,1135041812513849524),(664,1135043461982617780),(676,2596457949339663019897467078934560),(677,499769),(679,316948317427443049505212481562),(684,104575551798932480008347677),(687,851282596369686674),(688,14161199251),(712,16980050101),(713,8929251051358054056050),(721,1020099166731137257682879840336),(724,15643415500136571977790),(731,14351864145614343323654),(732,98967590600782),(733,62481017786297585044886326282075963464),(734,14315123789751604543522),(735,14942159955973048975366),(736,15089733908562725388294),(737,15089887040847405711394),(738,3449143),(739,3481969),(740,2596440616365724295151674192281632),(741,3547451),(742,1035927975088218151),(743,14499591230488700059682),(744,3350799),(745,886400735683257500131486654502),(746,3186967),(747,3416435),(748,3547421),(749,2150183021712667094620374800023562),(750,14794739135668052885538),(751,16443179189),(752,15938563405315924803646),(753,3187043),(754,11745312907),(756,127008090284167),(757,3350827),(759,1135043461982658745),(760,11179303434298860486718),(761,101251595955670977813463054),(762,3547439),(764,3383643),(765,96768767647783),(766,3547447),(768,3383611),(769,2231218579102619369014243191209998),(773,221207),(775,3350845),(776,80273610948709),(777,3187015),(778,2028448957264014187361744988487686),(779,14647165200672710262850),(780,3318091),(781,3318099),(782,14942313105852063088706),(783,15052993570294320398402),(784,1035908187906162790),(785,11693295535792812055505823179131254668426733699104),(786,871548477747684348347026112544),(787,7379494858986439647366),(788,1089951383434608754),(789,109411845440759197577207819),(790,3023183),(792,2941263),(793,3481935),(794,3514703),(795,3187027),(796,2596440618179777179421165010698302),(797,1080944184179867760),(798,132506722107537),(799,100067437764751),(801,8486321992267675230262),(803,3514711),(805,2892123),(806,3416411),(809,3514715),(811,80273610948636),(816,106692426456441132325404720),(817,767558489956276409755230191635),(819,1116972981198831736),(822,3383655),(823,11811659833),(824,3481959),(826,132505110978665),(829,1089990971155439762),(830,3416427),(831,2974043),(836,1053922586415644778),(838,111830250545372059864285234),(839,128658296397871),(840,131957100232815),(841,69823878608786598065922194),(842,102266259095598),(843,1135011022429954220),(844,160632553325371316884425004354507932778534),(845,3449203),(846,13023932804574365892658),(850,75264524642109965081100456),(852,93696104717477773628891155),(854,3121529),(855,124524082331790108523298904),(856,3449191),(857,8633913992245169733770),(859,136904701575337),(860,309520677191744295699076333600),(862,118761685434515),(863,102266795712559),(864,12416548918),(865,16712081577),(866,21269940117222110898404196886589472785),(867,35667481079691966308540478),(868,3383667),(869,12618090910408166268950),(870,15495841547546895564862),(871,100949254004974105169363023),(872,12618090910408166268998),(873,2842959),(875,564555065922452710034360025104),(876,1089997561647743031),(891,94905288935628472513347613),(892,8633913996085943459883),(908,981864992377716829),(909,12349530259),(910,981886983415644295),(911,103916264439862),(913,98967590600800),(915,80273610948686),(917,963869287847886934),(919,981864992377716826),(921,810740300225708078),(922,5387097863744826122273),(923,101716571013289),(925,2596457949944716284063034502529072),(927,1261583),(929,93696104969681552993083430),(931,1906774311216278323433512003518490),(932,316950432973840415854866948125),(933,1135006073687965820),(935,100949253964441708053258310),(937,2028466291749516073564784185065478),(939,1035926881885814886),(941,916111296663022624077387358263),(942,1135041812513890484),(943,2596440616365613470547852388548646),(944,1427412408980015597375593258011876889868042295),(945,133055269232695),(947,8634112112688173015079),(948,50183103494235256947628264095243165710),(1034,15704383535),(1050,783705507583754289),(1051,12322934001327489499206),(1052,15435964527),(1053,109412398870107956040917039),(1054,108203325476542386793103430),(1055,2941231),(1056,3449209),(1057,125358889951436),(1058,13577312604388730871887),(1059,36574286196931022201487422),(1060,15237587130514961842238),(1061,16711876725),(1062,12617900177),(1063,2596440616365724295151674729152544),(1064,2596440616365724295149475169026080),(1065,2892091),(1066,316947410622438425180156444710),(1067,2393477855931832759431817549103130),(1068,309520677302469803284835729470),(1069,1080983764853334109),(1070,15790989452726248390718),(1071,131956831281259),(1072,14631485535),(1073,136351656632407),(1074,136353804632183),(1075,136354878374007),(1076,91277847263391892245962766),(1077,12214452287),(1078,837771247731761298),(1079,8633913992245169840270),(1080,1121523863249158325),(1081,1761422),(1082,1761434),(1083,94018647244934),(1084,10335469622),(1086,1080963972637270070),(1087,131947905556497),(1088,3514721),(1089,2842939),(1090,3416379),(1091,132502896590993),(1092,1134987379708313724),(1093,80273610948704),(1094,837749804301860922),(1095,1135011022429913265),(1096,138550948855988),(1097,2535600816102142132265419658395682),(1098,3481903),(1099,95),(1100,1035946675981140168),(1101,3449175),(1102,819735405792378934),(1103,2596440616365613470547852388515854),(1104,792729753295634571),(1105,16979976365),(1106,1135007169977966679),(1107,1116992773280178230),(1108,2892119),(1109,3416445),(1110,136905573982392),(1111,8929061902373466046630),(1112,1135006074023149614),(1113,14315123807345938333762),(1114,138544975421531),(1115,16174776493),(1116,111225898279992691584794671),(1117,1261715),(1118,1532051),(1119,78624410157102),(1120,824241204979908742),(1121,102814740168794),(1122,136351656632416),(1123,132503769120943),(1124,111829992263922432835280951),(1125,292171985335607490481387421718),(1126,14698602643),(1127,3383631),(1128,9187573055923462799573),(1129,227808473537925018619830550550),(1130,842273196279382070),(1131,1135004421198839854),(1132,1139547611231748312),(1133,9187528005075795230806),(1134,16913465473),(1135,16644964481),(1136,136351656714294),(1137,16980517037),(1138,8486484121853924925523),(1139,8929260079443331440723),(1140,886401642488316187993707167782),(1141,828759649557856404),(1142,1053905541636317280),(1143,136354877939814),(1144,74962293209726508034556072),(1145,131957099716711),(1146,133055269232743),(1147,16711983288),(1148,96218408689806),(1149,128654538301536),(1150,12987016787981905813536),(1151,819754099772031030),(1152,3039547),(1153,76171219020309195453202601),(1154,8486484158686758821927),(1155,124524082331790107717861432),(1156,8707827069875705790545),(1157,12617883793),(1158,2596457950851595156754838317662264),(1159,69518621698681120282239015),(1160,12349513907),(1161,2028404384168011861222355525255174),(1162,747749033136291575730863915022),(1163,14020376746725965987948),(1164,6789199038732464955535),(1165,14429937811),(1166,1134973634403524686),(1167,1135043453391888462),(1168,120406926213216),(1169,1441961),(1170,3481963),(1171,100949106390486919353589774),(1172,1135039609732268201),(1173,9150422825756194070571),(1174,886400735498758529246915125295),(1175,3121467),(1176,1085497266260017296),(1177,13651694061332678328370),(1178,1117027414004408500),(1179,103915594293390),(1180,788223404620963982),(1181,94904919870141509616984090),(1182,109411845445267745006903343),(1183,20771581038280239697793969095725940753),(1184,122408351372412926619615298),(1185,2596440616365613470554450263687210),(1186,6287977815932801275042511207194674),(1187,1139547609419415733),(1188,1228827),(1189,282280555275775397087943393298),(1190,14020088508102268911676),(1191,13577366650333239574576),(1192,65894427130813317416927370),(1193,100616455241779),(1194,309520072249205630018011766801),(1195,10134569014),(1196,75264635363109006095352008),(1197,1121515066820534441),(1198,12765709902292852490266),(1199,1482928),(1200,16616688732438838669006218255830958086),(1201,10335953035),(1202,1507501),(1203,981902372282785819),(1204,114852675792881974466011165),(1205,911162559152462536124746440781),(1206,85221144526906),(1207,224308023345251),(1208,309521584070634995852476137528),(1209,2596440616365613605679483058634778),(1210,316948317316753594907674402878),(1211,309520677191744295698673778750),(1212,2028466290842674116885172300431366),(1213,132506990739625),(1214,13356005721448725102666),(1215,1121528813870252208),(1216,70729023428980979902275750),(1217,819684821210210321),(1218,316941969902793790644325449754),(1219,900821639964467334),(1220,1384593),(1221,871548477747684348346489184288),(1222,12349415569),(1223,10335993871),(1224,15348267594957219151934),(1225,21270183525946208735744790596692475933),(1226,963839046244343894),(1227,123315045737123898500644930),(1228,2596457949944826978045973163114558),(1229,15200693646216236204092),(1230,6826088023829811150988),(1231,2596440616365613470553899903827994),(1232,8486331036855090659496),(1233,466993),(1234,2596440616365613470552250971996182),(1235,123617129618052973334986786),(1236,1540277),(1237,1040428282691272873),(1238,62478827568338827515810685555246284856),(1239,15637807273),(1240,6863008549519725232191),(1241,14497276114),(1242,102260823253050),(1243,851283146125410358),(1244,1121523315976634537),(1245,819717261098623030),(1246,94905289007702009469853725),(1247,61481906571500140352864891432895733815),(1248,1044962122311319752),(1249,1121530463808970968),(1250,1163287),(1251,188431),(1252,1053944579802652841),(1253,11745312913),(1254,102266258841655),(1255,871547570758171732196060299281),(1256,100949475365906288218857546),(1257,1187975),(1258,1228939),(1259,7890773447117162817543406629863508),(1260,1441853),(1261,499761),(1262,1121523315976298665),(1263,102816149790859),(1264,986405977883533398),(1265,1540153),(1266,9150670557827942441133),(1267,130870278536229392593797134),(1268,4036471886348476569751980345999374),(1269,6288170955133362317271209580355634),(1270,14429569159),(1271,73148055835491134084399250),(1272,792729753094414482),(1273,13651694061332678328402),(1274,1135009372491341966),(1275,2271899778577775247328590166507564),(1276,2271899778577775247328590166507581),(1277,10067517575),(1278,101167352037514),(1279,12322934001327489499150),(1280,1080965077316993168),(1281,1507389),(1282,1121528814205984944),(1283,16174768301),(1284,13355929156955920621615),(1285,118761685434451),(1286,1085496718383251629),(1287,1540145),(1288,118211594018951),(1289,15089914059146635075594),(1291,788210208669253766),(1292,118761684885575),(1293,981902926401323098),(1294,8523413684433464967302),(1295,1053944573828915243),(1296,15369437304),(1297,15385116046009188368434),(1298,136905506881717),(1300,29922832695026112912244742),(1301,132503702012077),(1302,747749032103273901555815071761),(1303,124825649582289029129912334),(1304,16174776465),(1305,16174743697),(1307,13466573562360965169186),(1308,127008760782983),(1310,7627097171416302116710106792591401),(1311,8929305058264664907793),(1312,1035927976296177703),(1313,1121528813870399654),(1314,132502963167313),(1315,8929206035155875692742),(1316,2039984),(1317,119856901996634),(1318,111225898279992691517685777),(1319,981902378725728346),(1320,1085494518957662409),(1321,9298280541963685331113),(1322,1089968428347703312),(1325,124826313759667768529707070),(1327,599232499111751435999570624679),(1328,15532689998047968116786),(1329,11745280135),(1330,1433735),(1331,981886985562701887),(1332,1794195),(1333,138553095626845),(1334,16175112368),(1335,837768498281513018),(1336,104576031423286146071388186),(1337,963870387493060671),(1338,826977195503139602116999766033),(1340,118757323341887),(1341,819754100107386934),(1342,1020099166731137257682812731472),(1343,120407731691654),(1344,139100570378413),(1345,1135033558256771143),(1346,8412544060559849750675)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545508,get4 s2545508 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545508 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f44f088610bc1 0x160c04489f513d6 0x16ac3c587d903fa 0x12a63b18a490fb6) (w 0x1aec19c894d1211 0xf5c32885f90c66 0x14c3da8861060e 0x259c0d6893707de)) (q (w 0x1f544e4872b0e06 0x1e2c2bb85750f96 0xab44af84a90506 0x1dc411f83d10556) (w 0xf460ef87d6847f 0x1c0c254c1090f99 0x774370823f0bef 0x17de2fb86e08ca3))) (q (q (w 0x1c0c03284a90dc1 0x8fc328858313ea 0x34c01082fe847f 0x86112822901ae) (w 0x9ae044826b1349 0x147a254c3e90ab1 0x12f420c465186fe 0x14c0e248618976)) (q (w 0x2426073899e90f7 0x16f249dc0891275 0x12b44e449e18512 0x248c39549eb82e6) (w 0x28564af829b13eb 0xaaa513c5b10445 0xa644d44a35942a 0x75c0e9872b1477)))) (q (q (q (w 0x8fe11f87dd146a 0x172251ac25b0551 0x1caa52bc08907d2 0x1aa42a74a598536) (w 0x2242f085fd03f6 0x29760f686e08d53 0x29de12481330465 0x5f409c813312c1)) (q (w 0x13343da4a8782ee 0x2a2e2bb89669513 0x72c54589d904e9 0x2a365448089036e) (w 0x40a547c3bf0819 0x9d2548c05301ba 0x22145468a910636 0x2a242f085f51322))) (q (q (w 0x2243e685af112e 0x5fc2ba87d4951b 0x8fc3aa878b1527 0x1e2c11f8755151a) (w 0x2a564328a8d8fba 0x6d44d28139015d 0x16f40e582450baa 0xa0c14582ab0552)) (q (w 0x264444281f304e2 0x2be04485e10bea 0x10ec1f3857b0f95 0x2bc0bf826d0faa) (w 0x29dc39487cf0122 0x16bc44b85e10bfa 0x2be04481fd0f9a 0x9142f187610831))))) (q (q (q (q (w 0xa0c14382a90b7a 0x267c49d817f02ee 0x26fc27f8a77015e 0x178444285d70bfa) (w 0x54c0fe8a891322 0x1f6c4328a950fb2 0x1dc404487290f9e 0x225c3c5823f0eaa)) (q (w 0x2be3ee87cd0b5e 0xf7a0f9ca8b0f15 0x28140f581e509f2 0x143424b87d711b6) (w 0x1f4c2c6858f129a 0x1aec2ba87d5132a 0x16bc04482750c02 0x1d5454987710a86))) (q (q (w 0x1e2c54681f30636 0x2bc3e687dd047e 0x131c0bf8942815f 0x15ec4b341f38112) (w 0x1f640fe81f30faa 0x225c3e685af0ec6 0x13e4544854e89f3 0x1d8c3e685af112e)) (q (w 0x2bc18d87d903fa 0x8fc3aa87710f16 0x73c28c40af8fba 0xc6e0448856839f) (w 0x25842e0896f08b9 0x12b43eb41fb83f6 0x8fc544875488bb 0x13f4328850089f3)))) (q (q (q (w 0x180635384190bab 0x178e2de85c30bc6 0xda42df817d1211 0x13f42808511011a) (w 0x186c04489910bae 0x186e50a82a68a23 0x72c0478237048a 0x194613a81b50376)) (q (w 0x1d8609d84cb0112 0x72c22a845708b9 0x4400c81b90882 0x72c25640198996) (w 0x115c00a87d70372 0x106c21f844308aa 0x6411b89a70cd6 0x1d840be817703f6))) (q (q (w 0x1ca43e787a30faa 0x7ee09d84cb0112 0x1176044817f0ca1 0x5dc12380191225) (w 0x29dc119823902fa 0x1ca43e787a304e2 0x7ea00cc13b0112 0x11743ea801903fa)) (q (w 0x22142fa85fd0d62 0x26442f086cd0d52 0x6604484cb0276 0x186a0fdc29914b1) (w 0x91404781b90396 0x2240fe87430472 0x106428984fc88bb 0x1c0a256c6690236)))))) (q (q (q (q (q (w 0x4e425685bf01be 0x29dc0be817708ba 0x7f449d81f304e2 0x17d42fe856d0fb2) (w 0x26442f088850bae 0x1f3c3d1801909f2 0x1dc43c580890e52 0x225c057823f0eaa)) (q (w 0x1f343ed85b310ca 0x7cc2b787d48033 0x15b4057445d83fa 0x1f643b1845c8c37) (w 0x225c3b8878b0c36 0x1f5c2da823f0eaa 0x1f340578019022a 0x66c0bb81b48033))) (q (q (w 0x23c0dd41b58112 0x2242f085f5133e 0x17f44f1874288bb 0x2243ed85b30bc2) (w 0x184c16b46518506 0xd2c1a2834d0d02 0x16d426584411172 0x17742ff824a85af)) (q (w 0x6e400882d708b6 0x86409d84cb0a86 0x91422e817f0782 0x1a2c0da87430472) (w 0x21242fa85fd0d62 0x1f5c2da85e10d9a 0x7f43288547022a 0x132c09d861b0fb2)))) (q (q (q (w 0x22439487cf0a86 0x8fc3aa87710f16 0x1f3444b80af0b06 0x1f62125c0190506) (w 0x13e432882d78ada 0x225c3e6801910ca 0xd2e057878b0ee2 0x1c0a220c0e10e05)) (q (w 0x37c148445b8512 0x17742db82918c1a 0x17fe123845b0b7a 0x13ec04580010301) (w 0x17842fe87290f46 0x11042ff80890b66 0x1ca43e787a3133e 0x7f404485b30b06))) (q (q (w 0x144c2e140018fb2 0x23420c84ff0cd6 0x26442eb84ad0a22 0x278c4d241818112) (w 0x5dc25685bf0302 0x7f4000817f02fa 0x4e4099856d0fb2 0x13e44c885d70696)) (q (w 0x1e8c3ed88650b66 0x1e2c04487290f9e 0x2bc11f87550ee2 0x6414187cd112e) (w 0x7f416b40018496 0x19ac30041818ee2 0xd3c008805c85af 0x58c0dc88b9068a))))) (q (q (q (q (w 0xb5c2e885c302be 0x86422e817f02fa 0x1f3c0da82330472 0x17d44c885d70e52) (w 0x212434585e10bfa 0x6da008c5b50112 0x176044808f141e 0x1ca43e7845b0b85)) (q (w 0x137c177846682bf 0x6d60cd819f09c2 0x6d42ee82911451 0x19e435385d50882) (w 0x174135821902be 0x1dc439487cf133e 0x1f5c2a382830b06 0x17842fa85d7022a))) (q (q (w 0x26440c088490d16 0x13ea02ec0891512 0x19ac2e08219011a 0x86c27e84ff0832) (w 0x5fc0be81770bc6 0x4409c813300ba 0x17f40c0861b0fb2 0x1e8c4c885e10bae)) (q (w 0x1e2c04487290f9e 0x6444b85830ee2 0x1d541258a890a8e 0x4543eb85b5047e) (w 0x63e680af0002 0x1dc4000861b0ec5 0x461a883528003 0x27aa00cc17f04e1)))) (q (q (q (w 0x105c280405d83b6 0x57e29987d8815f 0x4120bbca370955 0x17d4044886900a6) (w 0x1334183893c8303 0x494010823a836b 0x79c2754021843e 0x1cac0fd890a83b7)) (q (w 0x79e000824d04a2 0xaa415681e903f5 0x143c38b41e783ce 0x217c479881683f7) (w 0x208c26287c48477 0x14dc29e882e847f 0x20cc1f387ec8497 0x9461b084fe849b))) (q (q (w 0x10441dd83470f8d 0x131c427426b881e 0xac415a83a48523 0x6c40e3802c85af) (w 0x6c60e580530262 0x24b21a5c3e70b19 0x69c5024353859e 0x12ec3f44441835a)) (q (w 0x103c1dd86f088b7 0x12ec3e1426b84d6 0xa7c312445d898a 0x69431244f98e2a) (w 0x9ac27c83f51066 0x1b7c1a286ec84d7 0x132c3df44f990fe 0x132440044ff899a))))))) (q (q (q (q (q (q (w 0xb0c21787bd1382 0x16b43fc4511885a 0x15142a0877a8a27 0x177649c81c88ba3) (w 0x148223cc3e708f1 0x4ec44f45218016 0x21522f1c5430996 0x164a2ffc13b059e)) (q (w 0x13043e14593901a 0x44c11e4601899a 0xd1433088fc8227 0x4ec2f98926847b) (w 0x9462cf82508be7 0x18363db80e30e01 0x184e21584270aa5 0x27e230dc46b0ad1))) (q (q (w 0x16262c4858d0632 0x1724326831107ad 0x1c4a312c3e51322 0x3436b465187d2) (w 0xfd43894661800e 0x1aa623a85688cf3 0x2092089c1170225 0x7f42a741179256)) (q (w 0x57c3ed46d78a7e 0xd0c547415f8496 0x99613286a88497 0x110a1f6c13b07d9) (w 0x15141a946a9859e 0x1f0424c87c286a7 0x1d8611585668e53 0x1dc242bc8a50fb9)))) (q (q (q (w 0x17462e887d30a86 0x2c003800d0cad 0x1f4c29e881a90bf 0x3431d487f91ea) (w 0x140244fc00b000e 0x12e2452c1fd06c2 0x1f9a479c4eb035a 0x16fa47ac82707ce)) (q (w 0xb2c50e40e781ce 0x39607280e69213 0x1852073c5250ac9 0x6b4275491386b6) (w 0x3429f86289257 0x23fe47f80070016 0x24e629f853b0ef5 0x1b6649c86d90f01))) (q (q (w 0x1c1a49ec13b0ba5 0x454412494381c6 0x3fa4b3c8271042 0x14e43b9496f83ca) (w 0x26f43f649bf8fda 0x1e7441288330e2a 0x16d42d7882c93c7 0x1e640bf882093d7)) (q (w 0x1e1429c883293f3 0x28a614989a8942b 0x180a51bc2530559 0x4f43cc460382fe) (w 0x1f0c0e886de827b 0x1f435f869494b3 0x29de14a890a8d7f 0x1cba544c1e5054d))))) (q (q (q (q (w 0x2a2e006800b000e 0x206244fc809113d 0x1f8c5454a8d859e 0x198637386609517) (w 0x1c52373c29b1215 0x2142547c83307ea 0xd1c3774a93868a 0x5fc4134a958f8a)) (q (w 0xd1c5174a978f3e 0xa6c5444a2f8cb2 0x2c00381469513 0x241e4248906828f) (w 0x26d43c64a9988ae 0x24d404b852c9537 0x14b623784b8812f 0x7ba49ac12303d6))) (q (q (w 0x297c45741a98352 0x52c17b41ef9342 0x217a4d0c8291042 0x12644cc4a5f83d2) (w 0x217e385885e953b 0xab4149829514bd 0xa7a52fc70b0552 0x1c4214fc1a507ea)) (q (w 0x139a54fc6d5069e 0x53c4fe44e780be 0xa84089414f8226 0x40408280430e36) (w 0x223a150c0b90227 0x2e415482ad0042 0x10c38d88c08043 0x844e98101020a)))) (q (q (q (w 0x24ac15540218172 0x10c079471b83ca 0x861298020911f 0x9d2139c08904e5) (w 0x22413c42758112 0x9c6044827084f3 0x21a237bc0890ded 0x14fc3a148698112)) (q (w 0x230620289268e87 0x12a23a7c4030e9d 0x133453a44a987f6 0x12060928480924f) (w 0x25aa27dc53f09f5 0xffc4c5492b8b5a 0x262e1fd89ce92d7 0xd4a125c5b30495))) (q (q (w 0x29b447843538992 0x9a6213826891e3 0x1d1a4e7c42913ed 0x1401947478112) (w 0x27de0878a868067 0x178a11ec4bf0479 0x13241f645e38546 0x5de214817687db)) (q (w 0xe624cfc089133d 0x2243b443998b4a 0x1b162da86c48ed3 0x258217dc40105f5) (w 0x16bc23c4401821e 0x13de04484f688f3 0x17fa140c3fb0501 0x131c3014405880a)))))) (q (q (q (q (q (w 0x4be044812e8bff 0x702301c5431289 0x131449f41c18246 0xa462d78290927f) (w 0x9aa2f9c4c90be5 0x14d44d0426b87fa 0x76e53681da87fb 0x1afa256c5330959)) (q (w 0x12f441e45a78b4e 0x13ee04484fa8d7f 0x92a41ec5b312d5 0x16bc1a5424b87fe) (w 0xffe2018a708697 0x1d6a00cc0890031 0x16d411e44038a8a 0xfb62a083ec847b))) (q (q (w 0x1da23adc5451149 0x16b439d468f8d1e 0xfee1fd84788e77 0x17ca202c2a30809) (w 0x9f415444798546 0x17ce05c82530202 0xff440c40218042 0x2c0a743fd9056)) (q (w 0x284401389ee829f 0xa6411082ac8ed3 0x6042f042218552 0x29bc28e80b90112) (w 0xa6414d81cb0442 0x57c01082a9055a 0x94c0d786910be6 0x21a20c0c0210ade)))) (q (q (q (w 0x13dc2fa80dd0e7e 0x224263817f0bc2 0x72c0f58a6f0a3a 0x2a2415682830532) (w 0x6042b782530552 0x57e2f9802102be 0x5940f78a85029d 0xab414c829b115e)) (q (w 0x57c12a88f709a6 0x53e01081af0be6 0x57e36e81090df9 0x86010856d029d) (w 0x8412980c90225 0x32624c87f68043 0x1ee2089c56f0fed 0x94c150414f80ae))) (q (q (w 0x7be07187168303 0x8863c683ef0df9 0x94e14a82930b25 0x230212ac2cf0fc9) (w 0xb5c3d142a18692 0x1e2c1dd878e85af 0x206426487c289a7 0xafc47845f39072)) (q (w 0x1fd426487b8857f 0x20e626487c88e7f 0x1f72452c4bd1531 0x1fe2457c7ff0776) (w 0x6c24f4945906a 0xf9c3f2401b887e 0x93e1f7824e893f 0x1efa34bc1ad0d2d))))) (q (q (q (q (w 0x20e440f4961898a 0x25ae4c081c29073 0x1cac25983bb0e45 0x1f5c1dd87f89303) (w 0x134c3ce49a19056 0x27f60eb82ac93df 0xffa2d1c3450b45 0x38c1f488fd0c96)) (q (w 0x29c61a288c08c97 0x1d3a53ac0650209 0xfa41404a85868a 0x2a1e07486568503) (w 0xbfe06b82ff01a5 0x17be285856d0bdd 0xddc160838305c5 0x43c088850085c7))) (q (q (w 0x18603081e09513 0x1a22057c361015d 0xbca0f0c6210986 0x12c44f242e385c6) (w 0x1526287854893cb 0x1e2254cc3470db9 0x205a550c7950992 0x13243e0496192c2)) (q (w 0x244a4b0c9610986 0x143b4491386ca 0x9dc450800a8ed3 0x2406480893a9143) (w 0x2a8e054824509f5 0x27ea552c28d1275 0x2ec53a49fb818e 0x14ae061852a954f)))) (q (q (q (w 0x294a0b3c1670559 0x1a94235844f02ca 0x21b448882089553 0x3a4076863a8413) (w 0x244629c877c90db 0x1df437d84230efd 0xffc3f744238f0a 0x1fba555c8270f92)) (q (w 0x12fc41041ef83de 0x8c1d84aad88ba 0x276c4a64027804e 0x38c146874693b7) (w 0x25323a3c307112e 0x1aec24783ff04da 0x217442489250ca6 0x12642d68089096a))) (q (q (w 0x2444412426d912e 0x12d64ed894e891f 0x1042488c17f0e8d 0x225c1a38057145e) (w 0x149629289c293b7 0x28be3f384c50f6d 0x4ec2a185f10375 0x13243f245f1912e)) (q (w 0x26bc2754aaf8f6e 0x2ace2a187729563 0x1f02136c30704d9 0x1df222ec45d155a) (w 0x256240bc8170a86 0x256c1ed495980ee 0x3243fc495b84c2 0x2ad60eb83da8193)))))))) (q (q (q (q (q (q (q (w 0x1fa2007c057001d 0x27f255bc7b7068a 0x2acc3f249fd84be 0x2ae62a187849567) (w 0x2aee3dc84c50fed 0x1f1a55ec05310e5 0x12ca55fc7b90b66 0x1fda560c7230b66)) (q (w 0x1a540bf81170b66 0x1f7a561c89704ce 0xf6a562c7ed0b66 0x4ec36d4ac783d2) (w 0x48c2964ac98dd2 0xec41ab89e88a5b 0x1f224f4c897075e 0x2082565c7b90b5e))) (q (q (w 0x1ca42464acd868a 0x1ca622e87c90f82 0xcf419d83071599 0x3243ff4acd912e) (w 0x206409d877e8193 0x27ac28987fe959f 0x25ce44b89728a27 0x20ba4f5c5b30f1d)) (q (w 0x1e0a568c5390a7e 0x2b4e56887810a66 0x2b563e384c51049 0x2b5e3e484c5104d) (w 0x93e127892f0ded 0x9ce139892f08d9 0xe7a249c8970925 0x225c209439f912e)))) (q (q (q (w 0x103e44b840e8827 0xf521ebc89707ad 0x225c1e943d5912e 0x104644b841087a7) (w 0xe8a206c8970819 0x225c1d243a3912e 0xe8644b83a0874b 0xce21ecc89707b1)) (q (w 0x225c19d4339912e 0xcde44b83368677 0x213a19ec8970679 0x225c4b8484f912e) (w 0x25c644b89a4925f 0x1782424c8971091 0x225c36645e1912e 0x264644b89908d9b))) (q (q (w 0x16a242ec89710b9 0x225c23245a9912e 0x267e44b899e88cb 0x1d22097c897025d) (w 0x225c18b4749912e 0xc7e44b831e862f 0x2552016c8970059 0x225c4284955912e)) (q (w 0x180e44b860290a3 0x156228dc8970a35 0x225c42c4559912e 0x215644b885490b3) (w 0x296a31cc8970c71 0x225c2e449a5912e 0x211e44b88468b93 0x1a524ccc8971331))))) (q (q (q (q (w 0x225c21d4695912e 0x1b1644b86c48877 0x24fa2a7c8970a9d 0x225c242493f912e) (w 0x7ce44b81f2890b 0x295a39dc8970e75 0x225c1484a57912e 0x1d7e44b875e8523)) (q (w 0x11e22f1c8970bc5 0x225c0d84479912e 0x189644b86248363 0x1b5a27bc89709ed) (w 0x225c01046d7912e 0x229644b88a48043 0x241a52dc8971539 0x225c4c94907912e))) (q (q (w 0xb5e44b82d69327 0x2a4a2a4c8970a91 0x194c42e4897912e 0x20a408a88309527) (w 0xb3254ec5b50b5e 0x191c1d142cd84b6 0x2b6e14688ca95b3 0x2b7655581ef0f3d)) (q (w 0x2b7e386828d0f29 0x1562012c02502a9 0x96c21c48839106 0xbec3ea4ae184c2) (w 0x8c3b442fb860e 0x23fe11588fe8ed3 0x36450080751491 0x98c1e480bb10e6)))) (q (q (q (w 0x186c35b81af00eb 0x2b443b183c904c6 0x23fa571c22d0db2 0x1adc52482a903a6) (w 0x98c2b3822d0db2 0xb456887630792 0x16862d0880d15c6 0x104235bc3e70fd5)) (q (w 0xf9420842d185a2 0x6043c046d98682 0x24430a45a18b42 0x12c4502409186fa) (w 0x9a60b1826886fb 0x2036031805f0c51 0xeec42e88810819 0x2c431448ff8b66))) (q (q (w 0x26745194ad1816e 0x13043b2499d83da 0xcfc41781c511fe 0x2b8e2d080811492) (w 0x168404486c70f89 0x128c1dc84d495cb 0x163c2c68ae50aa2 0xa644fb8831046e)) (q (w 0x202c141854f09ee 0x17842fe82110f5e 0x16d426088490d76 0xd644d485a10112) (w 0x13042da859312e6 0x7740f181e90eca 0x2244ce882915c6 0x11c02083e90f36)))))) (q (q (q (q (q (w 0x40c3f580dd01da 0x17c3c087d909ce 0x1bbc05c80bb15a2 0x2a42d087130212) (w 0x97c12c859286b3 0x16361ac81008aa3 0x25a40dc81cf139d 0xc1c4fb837f0496)) (q (w 0x22042fa86bb0606 0x1e0427b854f07f6 0x178442489730a36 0x20bc0c0828d10ba) (w 0x1b9c524883111ba 0x1ebc405819503c6 0x1d9426685a10e8a 0x1b1a0e7c3e90112))) (q (q (w 0x28cc06b8829076a 0x2241f481cf0aa2 0x254075879b0fd6 0x29d440687c501d2) (w 0x14c38981090dde 0x16842c680dd020a 0x1f43cd41cf86b2 0x19c1e5424b8112)) (q (w 0xd6600484948607 0x267a0e7c1cf0ff5 0x2a7441743cb82fe 0x66c2e144958b66) (w 0x1d161f383d28b1b 0x25ca369c6d30671 0xd841ec49a986c2 0x69c0d5808487b3)))) (q (q (q (w 0x24064808402953b 0x15aa571c1fd0f31 0x194c1ff425d84ba 0x4ec0fe869895cb) (w 0x1a662ce859b0b32 0x6660cf819904e9 0x24020cfc1fd0635 0xbd42b1431b81c6)) (q (w 0x1146165845085eb 0x1a3c3ca85e30ed5 0x2b9e1b083d48d1f 0x16a2574c3610749) (w 0x191c1d24aeb8b8e 0xbee17d8338874b 0x302511ca231321 0x28dc0004aed9246))) (q (q (w 0x40f68a3695df 0x29dc4af89f4946f 0x2bba4faca3703da 0x4010802d03ba) (w 0x1f742d6878b0112 0x864fa87d703ce 0x262439541e79452 0x17dc0108a7703ce)) (q (w 0x79e1f3840e8043 0x1df22fbc46f09dd 0x21c23c5c7d50a8a 0x11142b14871844a) (w 0x28a62b987dc93eb 0x1d8a073c25b01cd 0x1d8e00087710af2 0x1caa51bc57f0f95))))) (q (q (q (q (w 0x16a2577c293052a 0x21244cd4af1924a 0x70a4cdc4990b5a 0x23f2012c1c5004a) (w 0xd3c2084af387ce 0x2bde2b9800095eb 0x28a257cc3e907ad 0x23f43da4a2987ea)) (q (w 0x1c0c3e680211452 0x12ec42e88810002 0x1f32381c7630faa 0x1f43814a298b6a) (w 0x42be80011452 0x28a62be80008e07 0xaaa1e8c70307a1 0x77c4d5800115de))) (q (q (w 0x1caa4d5c7030fae 0x61c1e8852d12be 0x1f5c0008a291356 0x12e21e8caf70e06) (w 0x63c0c382bf135e 0xab215fc1df0a8e 0x1cde0ef80250e6e 0x1c0c3eb8001057e)) (q (w 0x217215fc3d115ee 0x26be19c89ab8c6a 0x294c5708aef054d 0x77c3e8818f030e) (w 0x415f87db0e6e 0xf4457b87030fae 0x42be841c830f 0x1f344ca85c8857f)))) (q (q (q (w 0x13343ee833f0042 0x1d8c00085730f6a 0xf460c3875514e6 0x72c0db805714b9) (w 0x26b43ed47d1899a 0xa9c122825b132b 0x245a4d6c72b15de 0x5cc3ed82a702a6)) (q (w 0x1f7422a89ad08ea 0x28da0a9c49709ca 0x7fc3ed868d06ce 0x4e43e981790d4a) (w 0x8440dc85e30266 0x1f44370872b00ae 0x72c0f281ed03d6 0x1dc43d187cf0002))) (q (q (w 0xafc3ec87030fae 0x1b3434d85e10bea 0x61c3aa84cd14e6 0x236c4ca42bf8ec6) (w 0x1f2c183848b082e 0x54c05f82450afe 0x13bc2768455092e 0x1c0c3eb87dd057e)) (q (w 0x1aac3ea83d10fb2 0x16a449288490d76 0x133453987631452 0x40c387550f6a) (w 0x1f3205fc0010ae6 0x16cc3e641538b5e 0x54c3ee81150fb6 0x15e405f87030fae))))))) (q (q (q (q (q (q (w 0x132c10340018002 0x22403e876a817f 0xedc1dc861e82a7 0x81e4d586ce830f) (w 0x172215fc4cd13b5 0x2be21e8c5af07ea 0x17740aa44e581c6 0x2b6442e45dd8392)) (q (w 0x2122367c4c9059e 0x12fc44b46e18112 0x1d5628789988e07 0x12423b1ca0b07a9) (w 0x14c2f1477195e2 0x14fc0fe899e8f47 0x1f4629d85a08f9b 0x1f043df80af0f69))) (q (q (w 0x1ed643f87b70f8a 0x2ba23e9c8ed0fe9 0xbdc3f347db859e 0x239c1d047dd8fd6) (w 0x5643fc43a18d9e 0x77c53646cf89f2 0x236e0ee82ac912f 0x1c1a473c96110b9)) (q (w 0x1fdc3ff87b91222 0x23b6041878f0fbe 0x45e08b8ac313d5 0x244655f81151595) (w 0x9a248bc3490675 0x6042d3426985de 0x72413f824285df 0x1e240748a170292)))) (q (q (q (w 0x41c177886b0112 0x1c9c0d082048293 0x2243c4814900d2 0x4120a4c86b05de) (w 0xbbc0d78149117e 0x1fda05cc86b0172 0x16cc37841498aea 0x1a408142058dca)) (q (w 0x9fe1dd840e8487 0x29a44e984e70d11 0x21ae0768a868b4f 0x2fa0c4c1890605) (w 0x16d457a40bf8546 0x79e2d781e68607 0x17fa45fc4bf122d 0x12f447445ff8112))) (q (q (w 0x1a36299868c897b 0x22923a3c3ef0e8d 0x132c2f848a58a6a 0x124e2d984928be3) (w 0x26a2474caad1599 0x14dc47f49178a7a 0x43608685da91ff 0x1d52261c4c31279)) (q (w 0x16b452d45db8a66 0x24f62d789928eab 0x9b22a4c5ab0a91 0xad4048426d898a) (w 0x244e15a89128123 0x12f2103c4c5040d 0x131410744bd8a6a 0x22962d888a4841f))))) (q (q (q (q (w 0x130a2f8c2a30be1 0x16ac2ed44c38a86 0x264e25d899a8bb7 0x1d52057c53b015d) (w 0x16d438147558976 0x81e2a082068e07 0x1a3eec7d10fb9 0x76a4cac25f04b2)) (q (w 0x12dc27641db88d6 0xcec12a87ca896f 0x24dc155425585f6 0x1b4c1eb42fb83a6) (w 0x1b9441a8a2c8da7 0xd1424c831e8f97 0x1f7c1368148863f 0x20c3fc87ff0f1e))) (q (q (w 0x76e22081da8293 0x213a136c1df0559 0x14b214fc851053e 0x920b2c15102ca) (w 0x68c0e140258316 0x14b655c881e8317 0x26ba41ac37b1295 0xe34298494b860e)) (q (w 0x1dac2a18794871b 0xce44ff81588a63 0x1edc1f387c882b3 0x1f1c264881c9333) (w 0xe7e167839e9337 0x18c619d86310979 0x20c21e5c4c70795 0x2a343e142038406)))) (q (q (q (w 0x26a60c08000933f 0x4124d6c3450f31 0x265a4d7c0b7003e 0x276e20784130686) (w 0x93a2adc55b0a15 0x125c48649eb83fa 0x243627784ed08aa 0x1b6c37484790dbd)) (q (w 0x15c0e8847893ff 0x282e54983fe83a3 0x1afa514c3070671 0x13da516c2cf082e) (w 0x7ac2fb4a3782fe 0x2084057881894a7 0x2be3eb88290fd2 0x214200dc01b0879))) (q (q (w 0x7ac49147d18fa2 0xc9612d832494b7 0x1660be80590be1 0x122a331c0ab0cc5) (w 0x25fa188c3110632 0xeba191ca050646 0x25ba1b6c36d0786 0x6b439143c3926a)) (q (w 0x105c3ca4225844a 0x190c3be496f8f2e 0x25fe1dd88508c87 0x221c53280b110ed) (w 0x26aa43bca751396 0x1ac41a94a5d898e 0xcf42f886cd0912 0x122616784c714ba)))))) (q (q (q (q (q (w 0x18521b8c3711421 0xd74107803d05a6 0xcf418882e706ce 0x28a44ba841707fe) (w 0x16a44928633060e 0x13da169c85d0ca6 0x942173c54f13ee 0x23fa128c50f03fa)) (q (w 0x1a40a6431187ce 0x130457588b8829b 0x3561c180d486bb 0x1f8440580c50f9d) (w 0x352062c42b084a 0x16bc4b340d58712 0x12fc38043678b66 0x11ea30ac7110983))) (q (q (w 0x1bf23e7c44f02e6 0x22e60c0808900fa 0x1f24b3c4c50e01 0x13642ed49758302) (w 0x14cc4248659081a 0x297c14586fc94bb 0x13642c582190b86 0x133c37a8709153e)) (q (w 0x163226cc163048a 0x162e2c584e10432 0x129444982130959 0x250426c858b0932) (w 0x154c0b1845f132e 0x1bfc37a8709108e 0x1aac34583f10a1e 0x1b3434d88490d76)))) (q (q (q (w 0x1bea109c5330b62 0x129422fc181134e 0x101c4cb8a3d0b16 0x1aac35d8213077e) (w 0x1bd438488490d16 0x143c29985b10dfe 0x1bf4145845e8427 0x84a22fc6f50e12)) (q (w 0x130449742138982 0x218404944d98e2a 0x1c3a2c5c6c91092 0xda22c6c4bb0af6) (w 0x1bec3468235011a 0x66c2e18181042a 0x24c20c89930e76 0x178436685fd0d36))) (q (q (w 0x155411184610b1a 0x19a431b858b0d56 0x101c4cb89411166 0x84c26c83bb077e) (w 0x20c45a83f107e6 0x16c437f86f50e12 0x1c5428785330b06 0x85425642138e0e)) (q (w 0x155411184611126 0x129428785330b62 0x117c133828e842b 0x187430782150432) (w 0x1a6c25284a30c3e 0x1c24366843b0bb6 0x1d542d886ff0dea 0x2124355850f0a66))))) (q (q (q (q (w 0x16c41de83bf0982 0x84c38387150a66 0x212452e86ae842b 0x1c1c10982150732) (w 0x1c5428785330b62 0x31c06186668427 0x14fc2bb85a0842b 0x14fc2ba85a08447)) (q (w 0x15144398000851f 0x15b42d04399845a 0x142450843f18a7e 0x14fc2d083991472) (w 0x8b443385450002 0x117e06e8874880f 0x231412683470da6 0x1f1c18380530b3e))) (q (q (w 0x20942a280010732 0x88c4df8539051e 0x2572230c3f1045a 0xcf4317864d1292) (w 0x199c1b983b30596 0x1bc402f88c5042a 0x14c2cf840708c2 0x16841cc87c7060e)) (q (w 0x20942a280010a7e 0x88c4df8539051e 0xa3e11683f1142a 0x18bc326894907ad) (w 0x167c26786cf0672 0x160c1e780828673 0x15b43ff43398672 0x101e29f85a10733)))) (q (q (q (w 0x8b42a283c90001 0x15b453589e888c3 0xf3c19c840708c2 0x4147853f0b42) (w 0xce62cf822d0a8a 0xce2203ca250d25 0x8b42a280010176 0x41e4828e8673)) (q (w 0x2942230c22d0a8a 0xc8e19182c90a06 0x15d446c85250785 0x7540a343c388d6) (w 0x5ac1e1844f1552 0x2364292861b0aea 0x1dc191807708d6 0xa3c23088d11386))) (q (q (w 0x168411685450002 0x3fc521416b8a7e 0xf244d941d5828e 0x8b443385450002) (w 0xf0e0f28a488647 0x150c51282650eae 0x8b4433853f0b42 0x5ac43383c902d6)) (q (w 0x128e11685450002 0x129632c88cf066d 0x2b7c1f780b30ab1 0x2ce13385990e1a) (w 0x143405983570645 0x88c2b6881f1566 0x150c116853f0b42 0x413188ac8167))))))))) (q (q (q (q (q (q (q (q (w 0x2cc11688670a8a 0x88e2ad844c8167 0xc8e22285090765 0x14c03283070671) (w 0xb4219cca170e5e 0x1b3a168c59f0b32 0x15140008445954e 0x29ac16884a3045a)) (q (w 0x15dc14784610932 0x2282168c53f0b42 0x18ec256c067144a 0x14ac2f484a305a2) (w 0x44ee853f0b42 0x1dc059822d0a8a 0x1c5a168c28f08c2 0x20b43f787c90c96))) (q (q (w 0x16842bb84a305a2 0x101c0e242d18a7e 0x115411e81cb02da 0x26cc28287c10ac6) (w 0x208447a868900ce 0x17a4295857505a2 0x14fc2d085770946 0x2cc11685450002)) (q (w 0x5b6147846100ee 0x168403b89dd0959 0x118414780b30a7e 0x1a2419c8726847b) (w 0x17a42958575047a 0x1684059857708c2 0x8b42a280010a7e 0x5b60b684a30ff2)))) (q (q (q (w 0x142428189f50755 0x2cc147856d02da 0x429f85a108c2 0x22320b6c22d0a8a) (w 0x8f608185e500d2 0x1c72168c9cd02a5 0x1e7219cc069016e 0x1b7423681dd1492)) (q (w 0x190408480f51156 0x1674365828111a6 0x2241f3836105de 0x4244a480a48503) (w 0xa0405488db0dba 0x29604481a105de 0x27bc15487611121 0x1e6c0d080a5076a))) (q (q (w 0x1f41c985830112 0x29e2052c1810aea 0x8a436e8955076a 0x224405d8aa70506) (w 0x143c2c181a10552 0xa06044879b0f3a 0x115408483b50d89 0x21c43cc86dd0ace)) (q (w 0x72c0ef81dd0456 0xa0415682a91122 0x68417785a50112 0x44ba85750b06) (w 0x29645c8181014a 0x1940e3816702a9 0x556002818103ba 0x1e3a0b3c62d1499))))) (q (q (q (q (w 0x29604480a512ea 0x77414182bb0db9 0x88415682a90396 0xf3c0d0826d0f32) (w 0x2943cb82ef0172 0x60403e80a58112 0x71e50384b88173 0x10e2140caed0555)) (q (w 0xab44af8a0702e6 0x160c0e3c1c714da 0x1ee455d8a0a8577 0x3b431443ab8fee) (w 0x206c484833c880f 0x217424483070c6a 0x8fc41187650f8a 0x16842be8067083a))) (q (q (w 0x1fac02981810f02 0x92e0c0824a895b 0x12e603480670c51 0x40a10ec21d0551) (w 0x22f440689d3080e 0x13065688100880f 0x16ac3ec857f0959 0x20c405b8ad10176)) (q (w 0x92c2b981010206 0x94c2a8838e895b 0x237415f44d9852a 0xc1c2b982030ff6) (w 0x1fac3e2857d1046 0x101c37784ad01e2 0xafe3b2882f039e 0x3b42d687a30205)))) (q (q (q (w 0x120431488291036 0x94c26c88310d86 0xaa445e81cb052e 0x6043c087651492) (w 0x1fea129c2bf04c6 0x152c4b842bf892a 0x6dc0dc89f705ce 0x8da203c5e10bea)) (q (w 0xab4141824505ce 0x17f420381cb0556 0x8442c942e78bc2 0xc642b584d502de) (w 0x69c1a5858f0a1a 0x292413182a90506 0xee41dd83b7105e 0x1ae42e488ab076a))) (q (q (w 0x92c2d087af1322 0x20d218cc7fb07ce 0x295c254884f0686 0x1b64329880b07d2) (w 0x92c2d0885d1102 0xcbc04682e6880f 0x146c52b84a9080e 0x73c38980e307d2)) (q (w 0x6043c0880b0f5e 0x1684266885d0ca6 0x1544519432f8496 0xd1454a88290dce) (w 0x101c52b8712880f 0xcbc0e783191062 0xafc3fd87c5099a 0x1e6c3b285a10fd6)))))) (q (q (q (q (q (w 0x19e4418425384a6 0x73c2e482530ae2 0x12542d08765099a 0x5cc31e43198496) (w 0x18a20b9c1ed055a 0x164c54e802f14d2 0x7b4518895f02e6 0xd1454a882909ce)) (q (w 0x1fec1298319067e 0xeec1d1402f8f8a 0x1cec4184173859e 0x16844ef81cb0ae6) (w 0x20a41a2802f0496 0x20c2129c7c515a2 0x15cc2bf85c90d6e 0x8fc1298061152a))) (q (q (w 0x73c12585a11046 0xbc568818d092a 0x77c15d40618afa 0x18603087fa831b) (w 0x61425385eb0d0d 0x65c01b804b08fe 0x22ac01bc0fb0b1e 0x12fc1a283d08097)) (q (w 0x6160ef802e81f7 0xfd40d682f10821 0xaac4af8713053a 0x12fc4408829030a) (w 0x168413a84f70c12 0x1fec2c182bf04ce 0xa3438941858f8a 0x15bc11f4185830a)))) (q (q (q (w 0x25aa0c2c1851062 0x28fa0b4c12302d2 0x65e0178a5503be 0x125412586510b91) (w 0x1faa129c1cf0b42 0x1c4a129c2530ae2 0x1684129883107a2 0x15a2125c1cf0496)) (q (w 0x6b42c9425388aa 0x13b454a895f1462 0x65c3e283451052 0x9ea15dc24b067e) (w 0x20a427782bb00ca 0xbc3e28a95068a 0x65e1258197067e 0x1f1425f81df1051))) (q (q (w 0x65a125c197005e 0x184080427b847e 0x27c40c7823e80c3 0x65c017806101d2) (w 0x176402540618496 0xa3420886650cb6 0x15bc07588310406 0x12fc0c2817513e2)) (q (w 0x1bbc13d87c5152a 0x3741ac8ad114ea 0x12540e7802f035e 0x1e6c389824b032e) (w 0x22ec25c404b80c2 0x1302030c02f038a 0x92c01780610322 0x1fec0cb823f0096))))) (q (q (q (q (w 0x12e0b388be805f 0x1402030c53712fd 0x16dc30b81f906be 0x12ac0bb86810d06) (w 0x540ce816109b6 0x6ec3af82eb0076 0x19c42f085f50ba6 0xc544c885d70b52)) (q (w 0xee26384170ee2 0x3d607b80f508d9 0x3de01785330bc1 0x1d3a0b0c28d0875) (w 0x9c20b3c4c51356 0x172c0bbc7430bf6 0x10320c2c1fd0bfa 0x15dc017418f894a))) (q (q (w 0x1dfc2da8774832f 0x1fa42da87de833b 0x1fe40e887b88377 0x1d643fa87750dca) (w 0x16d450f41cf8d9e 0x1a5408b811513f2 0x1e2c0bf876a822f 0xd9a0fcc0010a8a)) (q (w 0x2a5a101c7f70b6a 0x6bc08b878f0b5e 0x1d2a08bc20302fe 0xc9411fc7230b5e) (w 0x92e50381150d86 0x9ee125857311b9 0x45c13d85730a25 0x9ee2bc802e822f)))) (q (q (q (w 0xaee3fa85af103d 0xafe37985af0dc9 0xbae14a8293047d 0xbc605f883f0985) (w 0x6043ba85af0f09 0xbc422a85648633 0x237451a823e865f 0x2b021afc1e503d6)) (q (w 0x7941af8115043a 0xd7e289821d83d6 0x15b42b98a350415 0xd7c10e818111be) (w 0x16cc3ce421d8556 0x16bc3cf435f8f1e 0x15b410543678f1e 0x87c0c08513052e))) (q (q (w 0x45452d8ac08417 0x17fa1e8c21f0536 0x110411f4407931e 0x101a220c8dd126a) (w 0x157c1b3809b013e 0x92c14181f10302 0xc6422082bb0276 0x80c10583d111ba)) (q (w 0x237204dc21d043e 0x268c3a141f18d86 0x181444a85c5017e 0x4ec0fe82710c0e) (w 0xdd41d485608417 0x289428588ad0aee 0x82c11f802f0456 0xbac1b3826312ca))))))) (q (q (q (q (q (q (w 0x45c21a841f03e2 0xa0c18c88dd0136 0x11ac43884408137 0x26e46e809b0576) (w 0x82e04d8a3511b9 0x26c0f888b7047d 0x16bc383409b8416 0x96456041f18e2e)) (q (w 0x82e08a82a911c6 0x82c47182991581 0x7ac558420b822a 0x87e2b6809a843b) (w 0x92e2ff84510675 0xab40b884e700a1 0x92c0298057040a 0x23bc23785f7067e))) (q (q (w 0x12340da8417158a 0x9c43038633124a 0xa0c14b835f03fa 0x60408a88e10b36) (w 0x107415581eb0246 0x87424b821f005e 0x80c488811703d6 0x14604d820b0136)) (q (w 0x1e3a04dc56d005d 0x1c1a0b8c7990b6a 0x9c20dac7110b6a 0x16d439141eb8802) (w 0x15c3e14205913e 0x1434197420b8dda 0x135c2348699048a 0x19f4248848d0566)))) (q (q (q (w 0x105c17885ed084e 0x2fe2a3859b017e 0x8763fa85b51031 0x6d407185710375) (w 0x6d6028857302e2 0x166412289c50469 0x7f415480530b3a 0x15b4017857302e2)) (q (w 0x22542e281b700a2 0x6d413c86070c0a 0x16742cd817103fa 0x15b401781cb022e) (w 0x674155857300a2 0x6720dac0510302 0x248a0cec0510302 0x45c10e80bf0396))) (q (q (w 0x270205fc20300a2 0x26e423883cd0792 0x10740b88205017e 0xa6c028856d005e) (w 0x6740da82970532 0x144289805111be 0xfb40e58a4480a3 0x18cc33881b91182)) (q (w 0x166c32486450bea 0xb2205fc13b0b3a 0x45451282cd0716 0x5c612d8204822f) (w 0x6763f785af0fbd 0x281416483871131 0x8fc0f284b105f2 0x1441aa8265022e))))) (q (q (q (q (w 0x24020dac433022a 0x1f7a0ddc7ef03de 0x7c40dd85af0636 0xa9c1b382830af6) (w 0x148c0f28a2b005e 0x11d408b82c9047e 0xc6402884730aba 0x4219850d022a)) (q (w 0x283208bc181036a 0x1b0c11f41b583ca 0x8fa0ddc1150456 0xaa40f7c26104b6) (w 0x4540288117036a 0x14408b81b50376 0x177a08bc433078a 0x45411f811503de))) (q (q (w 0x4a42ba852e836b 0x25ea0ddc2c5022a 0x12bc0dd81b508ea 0x2fa08bc051022e) (w 0x2b2c1cf82bf00ae 0x166400083611466 0xed415d83190302 0x15d42bd819d005e)) (q (w 0x14408b81ef06c6 0x45c0f788ad022a 0x4540f78567022a 0xf142b340bf822e) (w 0x108418e812b022e 0x13b450282a70346 0x2fc0f280510962 0x9840b840bf84c6)))) (q (q (q (w 0x2fc2b78512822f 0x15bc46e40bf80a2 0xaaa028c051017e 0xb446f80bf83be) (w 0x251a0b8c59d00a2 0x228c016419d84b6 0xaa20dac59d00a2 0x5c408a81b5022e)) (q (w 0x2b0402e88de822f 0x14401682ad1492 0xa5c14c829b0b3a 0x75c102405d822e) (w 0x144016805d03be 0x45c14c829b0b3a 0x45e52488dd00bb 0xb408b81df0a25))) (q (q (w 0x14602e859d00a2 0x1fb202ec34903a1 0x45e02888251296 0x7e437d87470ed5) (w 0x15143c58a4f10ae 0x296052879e82e3 0x29220dac08914ce 0x2bac27141bb83ba)) (q (w 0x1c9a0e8c051097e 0x15c2e6400f801e 0x1b3c39d41ef9592 0x7e62ba802e83e3) (w 0x1e143ba83f50d8d 0x80e3b7877f0df6 0x1072102c50b005d 0x13cc1bb421d89e6)))))) (q (q (q (q (q (w 0x8fe0288412843f 0x155a125c051081d 0x1442a9426580a2 0xafe02885548577) (w 0x1382164c373005d 0x14426e42cd80a2 0xbc6028858e85d7 0x104217cc05109bd)) (q (w 0x144206431980a2 0xc7627985808637 0x213a197c05109c5 0x1444b8435f80a2) (w 0xd9e028898486c7 0x21221b9c4f3148d 0x1442dd437580a2 0xe1e02885e086ef))) (q (q (w 0x26421c5c0510d99 0x14442e43c580a2 0xf4602885a8879b 0x1d22097c051025d) (w 0x144065440180a2 0x101e02886228197 0xe12206c05110a1 0x14442a438589e6)) (q (w 0x10460288638881f 0x2692209c0511499 0x1442e4441d80a2 0x3e627980f88843) (w 0x3f20a5c4f30295 0x13cc24040fd89e6 0x1146028854e8883 0x1212234c4f30eb9)))) (q (q (q (w 0x1440f9446d80a2 0x11ce0288a5683e7 0x184a23ac0510ebd 0x1442f1447f80a2) (w 0x121602885888903 0x13da248c0510c49 0x144135449580a2 0x1016028840484d7)) (q (w 0x1b5a252c4f310fd 0x13cc04b44ab80a2 0xff627983fc812f 0x25a2256c051120d) (w 0x17bc01744af80a2 0x130627987688973 0x2b4a171c4f305c5 0x1442f844d589e6))) (q (q (w 0x1366028897289af 0x245a26dc52b005d 0x14434744dd80a2 0x1386512802e89bf) (w 0xba271c0510f99 0x1443b840e781ce 0x13de02886e089df 0x9fa103c051040d)) (q (w 0x13cc1d0427f80a2 0x13cc3da43a180a2 0x1416279867a8a07 0x239a0a4c149005d) (w 0x14414f450980a2 0x142e0288a22853f 0x2ba289c4f30fb9 0x14448640af89e6))))) (q (q (q (q (w 0xf2e02883ca8a37 0x1f42291c05113b5 0x162292c4f300a2 0x14451b405980a2) (w 0x88e111802e8a57 0xeaa1ccc399005d 0x14416943ab80a2 0x1226028848885a7)) (q (w 0xd72062c4f30189 0xc8c017435d80a2 0xdb61b6802e8647 0xb9a01bc051006d) (w 0xdc401742e780a2 0x12e028804a805f 0xea030c05100c1 0x14407b403b80a2))) (q (q (w 0x1440b340f789e6 0x146028818e82cf 0x63e2a1816b0fe9 0x231a1b8c4010e0d) (w 0x76e08a81df03b6 0x22143c7812f0291 0x12fc1e288ab0c9a 0x1ffc3ef80b90ff2)) (q (w 0x13ce03489ec8293 0x71a107c417041d 0x48c48141c783be 0xfbc57283cc8a5f) (w 0x222229bc4c50172 0x37429f85370ae6 0x230c0c088d510d6 0x3b4393857d0d12)))) (q (q (q (w 0x9ec43a80e909e6 0xa3423682748a9f 0x1bda1f7c0e307de 0x6442ee45519106) (w 0x1e5a0c8c00300ce 0x1fb22a9c789098a 0x28a2aac7df0776 0x131c01640a3848a)) (q (w 0x2943c645578b4a 0xec44d440a58112 0x157645486d08ab7 0x25aa22dc45b0fcd) (w 0x1f922afc56f0ae6 0x75c197847b08ae 0x1b8c1a7855f0396 0x1fa410e8a8111b6))) (q (q (w 0x1fb429983d10b8e 0x2242b7845b0136 0x15862b885730f1a 0x11ec227816f054d) (w 0x87400c89050506 0x1fb407b85cb0fce 0x7f4044856f08b6 0x15cc3c6809b0ee6)) (q (w 0x1f7a2b4c1310ae2 0x4c42b4802d0ac2 0x7f41b18239048a 0x3dc2fe85330ee6) (w 0x26c2b7845b0fda 0x15c42b9878d0112 0x15ae05481810ac3 0xe6c28089530ac1)))))))) (q (q (q (q (q (q (q (w 0xb2c1d889a9072a 0x105c45286bf076a 0x1f9c10e87cf0fca 0x175c1e886710fd2) (w 0x26c3f68533078a 0x1e34044856f08b6 0x9142b585710ae6 0x15b622b85d2872b)) (q (w 0x1d0c2bac1810ee5 0x17f412283950262 0x116c04d87ed01ee 0x15cc3c680890ade) (w 0x14cc2b640f78ae2 0x15b64a483ca872b 0x2a040a28591028d 0x1dcc0fe856d005a))) (q (q (w 0x4c41ca87e50302 0x19c43f487e70fc6 0x26c3f6853307a2 0x1e34044856f08b6) (w 0x3dc2b585710ae6 0x15b42af802c8aef 0x11ec227812302de 0x1f9c10e83950fca)) (q (w 0x14cc1e886710fd2 0x2242b7845b0fda 0x15dc120877303fa 0x1e3404d80f70ad6) (w 0x156a2b6c5710ae6 0x14041da83970596 0x14cc20b88a50d7e 0x15a434a43978136)))) (q (q (q (w 0x11ec227816f02d2 0x15b411883970fca 0x9043b9856103fa 0x175c2b580f70aee) (w 0x14cc1e883c50ce2 0x1f9c04d821d0fda 0x2242b7845b0fd2 0x3de2b885730f1a)) (q (w 0xa0c0478a0f10d1 0x172c2fa83cb0032 0x1c12120c089070e 0x179c13885cf050a) (w 0x70c0a0819502ea 0x1cb40e5815b0abe 0xe1c2e581fd0fc2 0x4c421a809b0a7e))) (q (q (w 0x15cc3c68089005a 0x12c37141418ae2 0x23c08387b700ca 0xb416580a901ba) (w 0x1fa42b9878d0112 0x149c28f404b8ae2 0x14041bf821b011a 0x12ac241818309fa)) (q (w 0x50417c804b09c6 0x113c22984550482 0x1d0c11a8131002e 0x1cb43d2821d0b06) (w 0x3dc2a387e90fce 0x171c1c385fd03fa 0x14fc1e285d707a2 0x2242b7845b0136))))) (q (q (q (q (w 0x5e2b885730f1a 0x14042ea808d0a4d 0xb3413482f88097 0x2b431b8368820f) (w 0xdfc04681418d42 0x13f428085d50096 0x5ec10c81070906 0x7f427184ab0306)) (q (w 0xf142eb83d10b8e 0x502046c0890a7e 0x14042ea804b06fe 0x14fc083848309fa) (w 0x8445408a8a8097 0x5ec0254107848a 0xf442e381fd0306 0x22429f83c50bae))) (q (q (w 0x9c2025c08d0116 0x160c025808b9406 0x151c3f3872d0f4a 0x14fc1c385cb03fa) (w 0x10d42b9878d0112 0x8744ee8107048a 0x12e2b8856f0136 0x2a0415382991515)) (q (w 0x12c046c1cb0ae2 0x26c2b7821d13ba 0x23c1e5404b848a 0x8c40258695122a) (w 0x17d40fe856f0fce 0x22404d853f070e 0x12e2b885730f1a 0x16f42db80df0e09)))) (q (q (q (w 0x6c401c82f9093a 0x171c3f0872d0f4a 0x21a201cc08907a2 0xa0c10c80390782) (w 0x17d409c83cb0032 0x8e40ae82450b96 0xe604483870bfa 0x22a046c2450119)) (q (w 0x170c35385d50906 0x41c04682f9093a 0x11542388039005a 0x8e4098815d089e) (w 0x160c00b82450096 0x1f9c3f0872d043a 0x7f407b85470fd2 0x171c1c385cb0bfa))) (q (q (w 0x14fc1e285d707a2 0x2242b7845b0136 0x5e2b885730f1a 0xb401cc16f02d1) (w 0x115417e84c308ee 0x3dc3f385650ace 0x144c28683d10ce2 0x175c0fe80170fca)) (q (w 0x15bc22d853f078a 0x15c42b9878d0112 0x15d407b82630136 0x130c3b540178ae2) (w 0xb8a025c7970f2a 0x15c4279809b02aa 0x22c45186608117 0x7f41b186030152)))))) (q (q (q (q (q (w 0xe2c2e282450136 0x2a6c1af408b8342 0x14fc381408d8f1e 0x1e643c7876b0f12) (w 0x3de0fe83ca811f 0xd7a083c0e309b9 0x13540a982b9076a 0x15c43b941418792)) (q (w 0xfd41f4878502b7 0x21d20a0c6fb0282 0x42436d89fb11aa 0x5063ba86fb0282) (w 0x1dfa0aec3f502c1 0x1b9c36089bb1466 0x92c18d81090db6 0x56e1f4815a82c3))) (q (q (w 0x19640ae878502c2 0xf243c184d509ee 0xed40a0876b0eea 0x5060a986fb0572) (w 0x1daa0adc15b0df5 0x139c44e41618ae6 0x1b6c4e9816994d2 0xed41af81b18212)) (q (w 0x14f40a986fb0572 0x8460ad81410002 0x8443b9810702c1 0x54c37d82b902b6) (w 0x56e3ba81410002 0x1b6c52481ed0405 0xed43ba893d0212 0x56c3c286fb0572)))) (q (q (q (w 0x54c0a080010a7a 0x1dac2bf877282c3 0xfd40ae80f509ba 0x1aec37d83b5127a) (w 0x54c0ad878506ea 0xae40a080010a7a 0x3d63ba81610f06 0x14f4365889b0715)) (q (w 0x5140ec83788283 0xaa414c8a7a828b 0x56e37386c1055a 0x56c0b0c9830db5) (w 0xc04272415b8df6 0x29dc0d6876b0652 0x7e20ecc04f1216 0x1dac3be8211825e))) (q (q (w 0x1dfc14189b7129a 0x1b0451982a9131a 0x1aec32985cb03b2 0x54c1ba83cd070e) (w 0x1dd408486db07ea 0x1dfa0ecc15b0f0a 0x28cc0ee8219873a 0x13b410c421b855a)) (q (w 0x242c04081ad00ca 0x9643608a7b009e 0x26cc432404f8436 0x2a744488a4901a2) (w 0x56c09481e31216 0x4a637d81090db6 0x4a436089190559 0x41445e80a1012a))))) (q (q (q (q (w 0x274c4ab889d0202 0x1bec3ba81090db6 0x29ec29e84e08253 0x1fc0008865019e) (w 0x13443981050102 0x13c0ec812900be 0x1b6c4e981690ee6 0x13637d87750212)) (q (w 0x235429e81f902e1 0x1d3443981030002 0x5a40ad81dd00f2 0x108c3a6404f93a6) (w 0x1c7c0fc8aa701c6 0xab415584d510ca 0x1e141fa804f1492 0x274c0b4877302b6))) (q (q (w 0x13e37d81090db6 0x1e0c38f815d03f1 0x54c52482ad0556 0x1fe3ba815b0f0a) (w 0x1b0406d82290551 0x1fc0f18a7b00f6 0x1aec1da84b50efa 0x13c1ba82030d16)) (q (w 0x443b7877f097e 0xfd436d804d067e 0x1de416287750212 0x1bec0ad878502a6) (w 0x1df426e81f8809b 0x1cec10d800101ba 0x1dfc36088730206 0x72c0f681e300f2)))) (q (q (q (w 0x1e143ba83f502a6 0x274c0b4877302b6 0x196418d404f867e 0x221c294874c80f3) (w 0x1df203dc09d0efe 0x1fc35d865308da 0x1ec1ba83cd092a 0xa0c0d1871f01c6)) (q (w 0x13c15682ab0d82 0x1dcc3ba83f502a6 0x56c3c289d302d2 0x27403f8422809f) (w 0x13b453a877f0e9a 0x2a740d680e3019a 0xab415586c10e3e 0x5a43b9877507ea))) (q (q (w 0x13c0ad878513a6 0x844211404f8df6 0x1aec32985cb01c6 0xdd41e683870ed6) (w 0x1d34154821b136e 0x78c0f481dd0d82 0xfd40a9804f03da 0x5a43b986fb0eea)) (q (w 0x13e0ad878513a6 0x7e426a80f50acd 0x8ac3b580e30846 0x1b043a682a9136e) (w 0x78c0f48a7b03ba 0x1dcc37d815b03da 0x3ca03dc9d302d2 0x210c26d887900be))))))) (q (q (q (q (q (w 0x219443189b710e6 0x292449182ab09aa 0x5a41fa804f00f6 0x1e143bc89d30eea) (w 0x58402686fb02b6 0x6c41fb404d8df6 0x1bec026815b0eea 0xab40688084809b)) (q (w 0x17c031889c809f 0x1fe24b84f080f7 0x1082040c3e70841 0x2162a9878f1536) (w 0x12aa04ec0570901 0x69c27640cd81ba 0x1e74269808c819f 0x3464a187de811b))) (q (q (w 0x36e12c825f0015 0x4a60c082af02a1 0x3420a8c06f10d1 0x54e2b9878f0ae2) (w 0x9e43ad84870225 0x195432785cb0d36 0x1f7c1b081070ab2 0x2240fe81530ae2)) (q (w 0xf8401085730f1e 0x44e383818102b6 0x4044398a1112d9 0x3dc3fb41538176) (w 0x97c12c87330ade 0x23aa0b0c53f0b06 0xa6c14c87230722 0x54c0b082a9055a)))) (q (q (q (w 0x2ec08080dd070a 0x44e0c0815b0226 0x54e330810910bd 0x5e20b0c5950551) (w 0x1e443cb81330272 0xb5c0db81f503fe 0x14c1b184fb046e 0x40408180a90176)) (q (w 0x191c1c385fd0bea 0x1baa0b4c53f079a 0x7f41e5870f0212 0x72c0b480dd02be) (w 0x15cc15586950d22 0x238c14d88a30ade 0x97c12c81a102a6 0x14fc0898161048a))) (q (q (w 0x141a089c18102b6 0xa64391415b8b06 0x5a633b837682c3 0x1c1a0b8c4bf0f31) (w 0x1a220a4c7b90292 0x10bc4e041798a6e 0xcfc03c41b18586 0x694084831883b3)) (q (w 0xda0d2c7ff0de6 0x1dbc3ba86db01f6 0xa3449d8275009a 0x172c32c86bb034a) (w 0x38c32a85f90bb2 0xd8429e81070ab2 0x1e640af80fa820f 0x6963cf86fd0f12))))) (q (q (q (q (w 0x84c28583b51095 0x1c5c0fe84bf0d8e 0x41c37d87010e22 0x41e29e818106c2) (w 0x196436883310635 0x7d632785f91136 0xcb419a855d07d5 0x7fe1b081f507a6)) (q (w 0x5da101c3f904a1 0x7fc35c417783fa 0xf52108c3e70a7a 0x7d61b084dd03ea) (w 0x1ff2018c03101a5 0xc1c3934219849a 0x3a446183d90d12 0x13141e2421b81ba))) (q (q (w 0x86c34487270c9a 0x179210dc53d01d2 0x299410d423181da 0x60403e80010462) (w 0x24d210dc57d0206 0x29b405f80c108c6 0x3fc0d840bf83be 0x30614989230872)) (q (w 0x15f41a4873b0a39 0x16e4330889f00fa 0x3040e581d71162 0x604000853d0526) (w 0x15cc10d80bf00ca 0x3062be821c817f 0x30426881bf0555 0x2fe10d80bf00d2)))) (q (q (w 0xb2060c3610a15 0x2fe05f80ff85de 0x8f20d8ca690479 0x1a5404481010162) (w 0x3bc44641bf817e 0xa644d8421b81d6 0x294118c9fd0552 0x6fc0d08a650436)) (q (w 0x29605f80890d2a 0x1e643c7815f1315 0x257c0ee81df0dba 0x17e432c89fd14de) (w 0x1e7c1b0822107aa 0x3742b7857b0f1a 0x37f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,5387097863744825712655),(8,1085492868750647441),(11,16980508762),(12,11585037196439035723823),(13,3991994022093162792976896163998098655491489864),(14,130868802688602808906743815),(16,14362001441),(18,71032878224385271357874344),(19,118761685377159),(20,972895730300936330),(21,13355827335),(22,11677450286),(23,986406525491798130),(24,828755250236260487),(25,118761282928787),(27,34713830762586930559809098511062910174213617958929),(28,1053970418393014441),(29,92798595807880909687939434065401138711074239032901666),(36,703177750375228977241928114187),(37,7261682063565781206096727329161263),(38,12214255649),(39,977395480161034380),(40,272376128488506585550827372614),(42,16980517096),(44,3800385095994014294027),(46,34155954825249060334985233),(48,36574064763935746616180768),(58,1121528263040417960),(59,16711983320),(60,1855536378965327952),(61,819735406262214710),(62,12550848575),(63,1085495067505197165),(64,309520677191744295698539462688),(65,16913219677),(66,579421831705447230103420878880),(68,516155),(69,2821357363118446168996137690534867316079255568),(70,5030577388247136760602088467546144),(71,594267440622727417378300706848),(72,2028471242300489109506482273075206),(73,7505328436485266815150815311478868),(75,9150688560678224183411),(77,2072690),(78,3800385093794521276433),(81,132502895697977),(82,69823362108958080426827822),(87,7505085835300621971024521898885170),(89,126451823632439),(90,14430150803),(92,8389353535),(95,8523359635189950996526),(96,292188912363365152068085465138),(98,13651572516919498924133),(100,1135039063197065312),(101,34760417753075723381891134),(102,5719008637284275150903),(103,1085497266528559277),(104,119853210361883),(106,117112149557384),(109,125356742115467),(114,122407096840672632358789126),(115,136904768397426),(122,119309226369078),(123,35667554911686113263738906),(124,1135043460908097651),(125,309520677302424753542518800413),(126,76171477031524700146016371),(127,1425454),(131,343044505617131257101990633454380803121198),(134,262473513392659557448776220682),(137,1139532211424223265),(138,16980582641),(139,41210814492957775807838502596983111694),(140,124804368777350),(141,14905419600110310195234),(142,92918531571846),(143,95117554827398),(144,99515601338502),(148,103365771321478),(151,940939013525403965817992208413),(154,2089335797133173826439968242941962),(158,8855274904080005603375),(160,34760676007492755315474454),(162,127005338443921),(163,1026919682631073959),(164,9298239996919433576544),(165,9298239943588489093232),(166,127005405601927),(167,52779712389135),(168,747748125482682656079890096145),(169,6641602578039987511329),(170,126455582449809),(171,1035927981531652230),(172,100950619109082000773431310),(173,16980074641),(174,309521584070634997499998724125),(175,837748702038147105),(176,1139514621117661280),(178,623994626214580098034163835014),(179,35667259691734886355877950),(180,8195024447359177454664477921968200),(181,132506654269495),(182,788195359691563040),(184,1080966172600033338),(185,846787561231138976052762238998),(187,6369444191570174390306302847287351),(188,38882880450222876896257791977897304090),(192,183),(194,1072109273214080734491128037431),(195,123314123386405015691821122),(196,132502896615563),(197,851277098341736614),(198,1085496165607530621),(199,132499137888311),(200,1058472368484507787),(201,1053944578930204810),(203,1794162),(204,1414190210337841178),(206,139104932790453),(207,292188608102538697478144049178),(208,1515583),(210,623994322211845914943631638586),(212,8855504605810728960144),(216,986390584720834618),(218,1135026965348532287),(221,16711540881),(222,842269349062525062),(223,581888039971875939613332398138),(224,8633913997743332073614),(227,1135039612953518255),(231,72544035498902456233623639),(232,35667481111210566026248240),(234,75264524642111064458494120),(236,1855597951952060504),(237,1121528813870055599),(240,8634112134683976319087),(243,12987070831177367224352),(245,427411269541433626037819477481425268195334),(247,8486322008206566809615),(248,594254744798706163914874798128),(249,4353913519544891490351),(250,2332717292596215017449751751147546),(252,1925234),(253,1134973634403524636),(255,2535585960216765017494091863875663),(257,20771641890461112487985837082113695799),(258,1099002567986659442),(259,32342566113845914806902846),(260,102266796662930),(261,1080943082922696719),(262,56826413423925238221193367),(263,109412029908202684592807978),(264,2535585955985303269897407100862496),(265,9150148073742861320220),(266,1117010915222438008),(267,9150404784419448447030),(268,1135043460169924701),(269,986390583378493498),(270,15705333875),(271,981901281160478835),(273,616563963369107839632469803122),(274,1067457027952148576),(275,111829992263922430687535123),(280,76471421108183113993125951),(285,131957100691567),(286,837765748294303802),(287,1585320401054597152),(289,11745312903),(293,1585320401323098144),(295,37783396492986988307562525),(297,136903694680169),(298,6774904233079321851655148395945998),(299,119853948862539),(302,1121530463204868277),(306,13872496543863466033208),(309,106394770402072395923513376),(310,16174743727),(312,1414163272303001642),(313,309521584070553912365539541018),(314,1414163272302936090),(315,1026919682966675598),(316,1414162721943142426),(317,1532018),(319,12987052816778924843040),(320,125356876365999),(327,16643973175),(328,2535593386648074910159461071314976),(335,623965305483264835886133002272),(336,100949475365900790123339790),(349,13872496543863466164312),(350,14794739153262386675778),(351,13872496543863466164280),(356,118211661160562),(358,13577312605488510795824),(360,102266796621887),(361,10779857017906346491575166111398824340249829982222),(363,1540348728224276502),(364,111830250545372059864416338),(365,9335174029561080512725),(366,111225787599529900205940815),(368,1040455773099180175),(369,69521278376613707965841523),(371,160631556100029384538845122197154972221454),(372,262473514573395310948597170186),(373,13577312605488510992464),(375,1425471),(376,1711436585126035516),(377,1035946125889290374),(378,9187577553474769576146),(379,111829992268435379989569586),(380,13577312605488510992432),(381,11745468558),(383,6789158506335818612870),(385,12987016787981905428497),(390,12175328513094859710474),(392,309521583886109006670890401854),(393,13355938164155175641165),(395,12322920488329584156742),(396,1585320401323032608),(397,1585320401323098192),(398,1135035763589070963),(399,309519165923789306371334471709),(400,292188608102538696927247286294),(401,8597223194671573024882),(402,16711639221),(403,7545972485668620737230982064275538),(407,13577312605488242360368),(411,12322920481182758551622),(412,119859251110023),(413,12322920481182758518798),(414,12322920480632667160590),(421,14020088509750865256508),(425,108202661326189092844003375),(426,1121521666105204940),(428,96768768565387),(430,35667481111210564885282863),(431,35667370399227524051091488),(433,35667370241581743669133334),(435,29319845736440270149648410),(437,1040450275608019079),(438,118211795402866),(439,129204361674891),(440,4612172459969809563707),(441,8043753311868605218931),(442,227057070882878),(446,9187564045425672847533),(451,237502431346750),(453,230905361580094),(454,1135043461982658740),(455,12349415559),(458,886401642377635723551718563878),(460,8322433120),(463,103367511472571335861485647),(464,56829162313791518134087192665915899926),(465,12618104419557713690646),(466,15827837887833084313622),(467,136905572950073),(468,119861331779735),(469,70726514311453350044352538),(470,128655075172406),(481,16712081581),(482,228706338324542),(485,4353913518994531672090),(486,235303408091198),(488,233104384835646),(491,1558296054712582170),(493,16711549097),(495,8560329705972183711912),(502,108202698242195238399959087),(503,940939013525403961419945697309),(504,16979517495),(509,309520677413163774677482979388),(510,7505115550093174195750185911320626),(511,12765628834750780792858),(512,4612172457219889520669),(513,111829918476942290041921591),(514,34760565381070958293868591),(515,1282437145588709876344517400990511179273355296),(518,35667370399225324490965024),(519,4243233078742872473638),(520,35667591841231098134282302),(521,13577312602188029493265),(524,194620672491619),(525,194621209395299),(526,1860049875405299774),(527,15705358563),(528,35667370399227523514220576),(540,8412526042313250930856),(541,37783396492997435882717244),(544,1135044010798555251),(546,131955825172561),(552,4353927030343773601818),(558,16108044399),(559,1761307),(560,14563598391),(562,67963555881682433734205539306254295058),(563,13282196222757367775272),(564,1135041810835865715),(569,292187098310467369028666261533),(570,35667370241577345085685798),(572,255041945181199821217651351566),(573,9150666051479267508390),(575,1693419988264460376),(576,463901001410535438),(578,517249969260297448407461202620828797698114),(580,2393589283532354125768589889101838),(583,1117021362663121002),(584,292187098310467367379600146458),(585,299617157098822182934153723936),(591,8486484127351483146333),(593,16174211127),(594,126458199466099),(595,13429734148749316948012),(596,12765583798204147130397),(597,4243246565901516333082),(598,36574359970397067510530104),(599,14020088505352482938909),(601,1116991675178483832),(602,114861530230040104836759632),(603,1085481873164337325),(604,74961739721824905826025586),(606,13208413754460270542886),(608,981902925864427635),(616,1040455773099180166),(618,136351656632435),(619,463901001343385614),(620,35667370376708975755771930),(621,118761685409906),(622,34760676011998004210286618),(623,747786514375157185341655736334),(624,136903694655602),(625,4243246565351491977242),(626,12765583798203610259485),(627,14698029195),(631,35667370444266817920155690),(633,14429839495),(634,14698274955),(635,227057070882875),(636,131951059804241),(637,11437499272096421175318),(639,15435948079),(641,916146359718113035512695078962),(642,981904029939548275),(644,1927669298811027518),(645,35667591841231097060376626),(648,15369683055),(652,2535600817311215543840439949131810),(653,4888575750733743584428190553833528),(654,1053941280395296874),(656,1026919682631098536),(657,8276094665860160089353458796740640),(658,284759458296143042261006401568),(661,35667370444245926192472090),(662,1135033562149388407),(663,9298244509315087335593),(664,1035930181091385402),(667,37783285776493750373294106),(676,309521584070576447957808676896),(677,499769),(679,14429937839),(680,37782326473739374294351901),(681,128655343607866),(682,1117012560395837527),(683,11677851755),(687,1139507474493440166),(721,8356652373861476414938152256077903),(723,128657558478954),(731,14351864145614343323654),(732,98967590600782),(734,14315123789751604543522),(735,14942159955973048975366),(736,15089733908562725388294),(738,3449143),(739,3481969),(741,3547451),(742,1035927975088218151),(744,126458199982199),(747,3416435),(748,3547421),(750,8486322025257252274310),(754,11745312907),(756,127008090284167),(761,16108011631),(762,3547439),(764,3383643),(766,3547447),(768,16107036719),(773,221207),(774,119852002402331),(776,80273610948709),(778,16107036700),(780,3318091),(782,14942313105852063088706),(783,15052993570294320398402),(784,1035908187906162790),(787,7379494858986439647366),(789,109411845440759197577207819),(792,2454451369739991046252636676603918),(793,3481935),(794,3514703),(795,3187027),(797,1080944184179867760),(798,132506722107537),(799,100067437764751),(801,8634112154473641828406),(803,3514711),(805,279806791223248854758038175773),(806,3416411),(809,3514715),(811,80273610948636),(817,767558490878627126439754121235),(819,1116972981198831736),(822,3383655),(823,11811659833),(824,3481959),(826,132505110978665),(830,3416427),(831,2974043),(836,1053922586415644778),(838,13651153631026661179442),(842,12483674158),(843,1135037410910355641),(845,3449203),(846,13023932804574365892658),(850,75264524642109965081100456),(852,886400735498758529248056172582),(854,3121529),(856,3449191),(857,8633913992245169733770),(860,309520677191744295699076333600),(862,118761685434515),(863,13208413754460270772294),(864,12416548918),(865,16712081577),(867,35667481079691966308540478),(868,3383667),(869,12618090910408166268950),(871,16107307089),(883,16979959953),(891,11585118278274758623261),(892,8633913996085943459883),(897,35667481079689766681165856),(908,981864992377716829),(909,16175136941),(913,98967590600800),(915,80273610948686),(916,109417084915129649931599914),(917,963869287847886934),(919,981864992377716826),(921,810740300225708078),(922,5387097863744826122273),(923,1085493966248730794),(927,15435948128),(929,11437499272096421175334),(930,12765709902292852555850),(931,37782879876059936313393181),(933,1135006073687965820),(935,12322906976431257542726),(937,2028466291749516073564784185065478),(938,37783285817038243527098430),(939,1035926881885814886),(941,111829881506892948957519927),(945,104580053358461655569883162),(947,8634112112688173015079),(965,1053959972763656298),(997,50181886336712497120082201007639355430),(1001,1053968764360220768),(1005,846786654426093797340089016342),(1034,15704383535),(1035,1053968768856678506),(1051,12322934001327489499206),(1052,138553901154415),(1053,109412398870107956040917039),(1054,12987052816778052313120),(1056,3449209),(1058,13577312604388730871887),(1062,12617900177),(1065,2892091),(1068,37783285803524145908678718),(1069,1080983764853334109),(1071,98967590600732),(1074,136353804632183),(1075,136354878374007),(1076,11142315338119512449038),(1077,102814740168732),(1078,1080966725309087856),(1079,8633913992245169840270),(1080,136904768463029),(1081,1761422),(1082,1761434),(1083,16174669969),(1085,96768768688143),(1086,1080963972637270070),(1088,3514721),(1090,3416379),(1092,1134987379708313724),(1093,80273610948704),(1094,837749804301860922),(1095,981886983751221391),(1096,138550948855988),(1099,16175112367),(1100,1035946675981140168),(1101,3449175),(1102,819735405792378934),(1103,1080962878159519856),(1104,8412526041763025109131),(1105,16979976365),(1107,1116992773280178230),(1109,3416445),(1111,1135024762164027481),(1112,1135006074023149614),(1113,14315123807345938333762),(1117,1261715),(1118,1532051),(1120,12322888959833724805134),(1121,102814740168794),(1122,136351656632416),(1124,111829992263922432835280951),(1125,292171985335607490481387421718),(1126,14698602643),(1130,842273196279382070),(1131,1135004421198839854),(1133,12349464721),(1137,16980517037),(1138,8486484121853924925523),(1140,827016490425324027076103684110),(1141,828759649557856404),(1142,9298212975321669173295),(1144,9150670557827942449320),(1145,9298244509318241558704),(1146,9298212975316300472413),(1147,16711983288),(1148,96218408689806),(1149,128654538301536),(1150,12987016787981905813536),(1151,36574064763938495865159742),(1152,287236849089221411937397956634),(1154,8486484158686758821927),(1157,12617883793),(1159,69518621698681120282239015),(1161,2332724718724998253256490438705158),(1162,747749033136291575730863915022),(1165,14429937811),(1166,1134973634403524686),(1167,1135043453391888462),(1168,120406926213216),(1169,1441961),(1171,100949106403997718168330257),(1172,1135039609732268201),(1173,111225787599531549473382477),(1174,886400735498758529246915125295),(1175,37783396492997435614281784),(1176,1085497266260017296),(1177,13651694061332678328370),(1178,1135039612953878697),(1179,103915594293390),(1180,126456051982451),(1181,11585073225236054728730),(1183,309520677302469789538792636433),(1184,122408351372412926619615298),(1186,1080959577744998449),(1190,14020088508102268911676),(1191,13577366650333239574576),(1192,65894427130813317416927370),(1196,9187577558973267247304),(1197,16711876777),(1198,12765709902292852490266),(1199,1482928),(1200,15705358447),(1201,10335953035),(1203,7449960476),(1205,8633913992795529773222),(1206,85221144526906),(1207,8634112156672665083962),(1211,309520677191744295698673778750),(1212,2028466290842674116885172300431366),(1214,13356005721448725102666),(1216,9150548929847785488473),(1219,900821639964467334),(1220,1384593),(1221,106390084321065885076029457),(1222,12349415569),(1226,125356742115463),(1228,1135026959375114318),(1229,136354877866095),(1230,1085450533056135308),(1231,1080990361923018823),(1232,1117024663345430617),(1236,1753174),(1238,8855274878243026100282),(1239,1122439),(1240,6863008549519725232191),(1241,14497276114),(1242,102260823253050),(1246,94905289007702009469853725),(1250,1163287),(1251,188431),(1252,1053944579802652841),(1253,11745312913),(1255,277331515939597768003812868140),(1256,100949475365906288218857546),(1257,1187975),(1258,1228939),(1259,7890773447117162817543406629863508),(1260,1441853),(1264,960671695881713977011655163933),(1265,777502516148493557006649458735),(1266,9150670557278186627245),(1267,130870278536229392593797134),(1269,37783396492986988307603485),(1271,1117010367815032890),(1273,13651694061332678328402),(1277,14429593735),(1278,1433769),(1279,4665404862538723675837768451358734),(1280,1080965077316993168),(1281,1507389),(1283,16174768301),(1284,13355929156955920621615),(1288,118211594018951),(1289,15089914059146635075594),(1290,1135043457754038391),(1291,788210208669253766),(1292,118761684885575),(1293,981902926401323098),(1294,8523413684433464967302),(1296,15369437304),(1299,113643491687329515422146616),(1300,100949364703452945466384398),(1302,886401642377635721902182555727),(1303,128657491091546),(1304,16174776465),(1305,16174743697),(1309,2072757),(1312,1035927976296177703),(1316,2039984),(1317,119856901996634),(1321,132506654998697),(1324,1080943080641011759),(1325,1974441),(1328,15532689998047968116786),(1329,11745280135),(1330,1433735),(1332,1794195),(1333,138553095626845),(1334,16175112368),(1335,837768498281513018),(1336,100949475365906288218857486),(1338,11745280145),(1339,12550774929),(1342,1020099166731137257682812731472),(1343,120407731691654),(1344,139100570378413),(1345,1135033558256771143),(1346,100949475383920686996774982),(1348,1666396741031313443),(1349,981883686357368922),(1351,1135043453593067613),(1352,221199),(1356,6862837367098044964922),(1357,119859250438202),(1360,126456320352314),(1361,11437814574651831443511),(1362,94905289043713214034190362),(1363,14429839505),(1365,104581381609640741120475162),(1367,126458467835994),(1370,16711540905),(1371,1080983763846643793),(1373,15704383584),(1374,1761295),(1379,16711491729),(1380,8486322008206566809616),(1383,8855473083357954695207),(1386,136355146301551),(1387,138554169589871),(1389,2535593372139415359103045017485334),(1390,104581381609640745281486940),(1392,9187505471139035340972),(1393,8855274888140710928435),(1395,12765664863547799822362),(1401,106390084321065885076414496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545508 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159c141893b01e9 0x1c52110c2630552 0x8843c18833154a 0xed4084824a8443) (w 0x6ec2b386e30fbe 0x2a2c3f6870504b2 0x194c440808315ce 0x8864fe82210c12)) (q (w 0x8d6154822b1121 0x8d412c82630965 0x2a2a110c9fd0442 0x1b043a5885f13d6) (w 0x41c0a4423584b2 0x1dca083c53d0106 0xdbc09881070642 0xbfc054809901e6))) (q (q (w 0x9b444882830452 0x88411a88db0552 0x3742b7857b0a7a 0x6fc34a89fd14ca) (w 0x2fc4d48695014a 0x13742c3850a814b 0x7f41b0853f0956 0x6fe44b8808820f)) (q (w 0x88640484bf0f79 0x8d601684cd0f79 0x15bc40484bb1009 0x1c2a120c42f00aa) (w 0xf141b0864d0952 0x144402a80170136 0x26c43c9842f0e56 0x4b40c0812b0ae6)))) (q (q (q (w 0xb2c542424d824e 0x10b4400844d0f7a 0x1afc4084251885e 0xb1c1b980770596) (w 0xd3c04582a884d3 0x10cc2cb83e10636 0x19643c987790862 0x9a41da843506ea)) (q (w 0xf443198251082e 0x1ac400b856f100a 0x15cc4d882410716 0x49c09681810256) (w 0x26c21780551012 0x1c2a045c24d0ae2 0x22c14184ab01c6 0x15400b809b0482))) (q (q (w 0x1e4c0c08779085e 0x6043bc83f10ae6 0xb2c1a28050802f 0xf9c1838809076a) (w 0x5ac03b844d0f7a 0x204440087e3100a 0x14e42a1819703f2 0x10bc216859f0a7e)) (q (w 0x5c3a581810ef2 0x146096812b024e 0xdd435d83ef0e15 0x7e440281970fc6) (w 0x172c3c983c50c9a 0x6044d88051070e 0x4ac09380170e96 0x6fc2ab4077825a))))) (q (q (q (q (w 0x7e440280770976 0x8d444b822080ef 0x49c096812b1362 0x574385408b8302) (w 0x5c3a582451442 0x26c404580770f26 0x49c09681810256 0x6fe13188f682d7)) (q (w 0x6fc40880f9144d 0x1d0c098844f0eae 0x1de4217842d02d6 0x1e4c27b86ab002e) (w 0x22c1c385fd00ee 0x60409589b100a2 0x8e207cc127025a 0x1d5c09d8481138e))) (q (q (w 0x225c0e5802d07be 0x17f407c880914da 0x1dc0fe808b070e 0x10bc21687931362) (w 0x4ac09381810ef2 0x20203bc051025a 0xcfc0f6823502a6 0x10bc2748a6d112e)) (q (w 0x1f8c05c80510862 0x5c3a580770afe 0x22e096812b024e 0x20243aa81bf01f9) (w 0x201405c83e70116 0x15fc13d857d0fc6 0x5c3a5805100ee 0x5e096812b024e)))) (q (q (q (w 0x5da028c0ed12c5 0x1fca03bc2450506 0xe941e64017802e 0x2e645788328117) (w 0x105c1c581fd14c1 0x1a240f08621111a 0x2ce059853081f3 0x1dcc37d83e90605)) (q (w 0x3f63ba877f0db6 0x812093c1fd0d19 0x832095c1f9083e 0x79425b412d8302) (w 0xe1c0f789e682d7 0x320bbc4ff08ea 0x5c005400d802e 0x1e00b80068017))) (q (q (w 0x10e20dfc01706a9 0x5c13b41e1802e 0x81600b852083df 0x42106c0171141) (w 0x5c5704011802e 0x51e00b81468443 0xa0211ac0171329 0x5c0ea4241802e)) (q (w 0x5e00b80da83ab 0x7aa06dc185032d 0x245407081cd0272 0x5fc02b852b036e) (w 0xfbc3ef80db005a 0x194c35d85f50b96 0x1b941e68375070e 0x5ac1a88abb0f72)))))) (q (q (q (q (q (w 0xab43918245032a 0x1fc43d3895f1246 0x128c14680890fee 0x65a02bc1810eea) (w 0x7cc06880db83fa 0x77c01688fb0a56 0xa3404487f700ae 0x6043ba84a30e0e)) (q (w 0x1f7c06d81f280af 0x1dd425183ef051a 0x53c0db40db8302 0x1b940bf83870bea) (w 0x77c0f6802d11f6 0x128c04487f70396 0x53e3c781810eea 0x7cc2db828513c1))) (q (q (w 0x3dc0fe80e101be 0x1ffc04d81330272 0x1fc43d3873101b6 0xb40c087750946) (w 0x276413a40db8112 0x1fdc0cb817f01a2 0xa0c06e852a81a3 0x1d0c33781f281bf)) (q (w 0x1fdc06d80d103fa 0x17141e68653005a 0x172c1ba86bb0716 0x128c04488fb070e) (w 0x34638381810eea 0x257c15689c903c1 0x19402b893081b7 0x1ccc3918937044a)))) (q (q (q (w 0x3440d7895f0556 0x53c3c780d11392 0x95a02bc14f055a 0x1940ac888b14d2) (w 0x18d4029806700d2 0x2243fb84bb079a 0x64a068c7b90f1e 0x3861ac81c505f6)) (q (w 0x26c3ff893f0f71 0x1b9443781310e86 0xe2c0e581dd0b8a 0x2243fc84bb01c2) (w 0x1dd43fb878f00ae 0x20c1d540e18302 0x1f42b980f10fbe 0x1fe2099c0dd0302))) (q (q (w 0x15c07080d181a2 0x15c06840e18266 0x5642bf825681a3 0x71c1e687f90c6a) (w 0x194068807d0ae6 0x2aec0c087f700a6 0x34607081030f72 0x65c3ef83710731)) (q (w 0x42a7878f0a7e 0x95c0c087750a8a 0x65c04d818f0192 0x6043ba87f70a7e) (w 0x582068c0d101c3 0x2a0415682a903ae 0x7c2099c0d1048a 0x15a0a7c1cb03ba))))) (q (q (q (q (w 0x1e3a0acc133038e 0xab20b0c08900fa 0x5643fc8161029e 0x34412281330ffe) (w 0x3460c087f701c2 0x77c1558297038d 0xcac05683a281c3 0xd0c26c83d70ea6)) (q (w 0xf3432986470812 0xadc16c41338a8a 0x5fc3c3827b056a 0xacc1c584ef0d36) (w 0x155c29c82a3056e 0x3843a8414f835e 0x11f42b987b3029e 0x8740c686a4829f))) (q (q (w 0x11f449a822d04f6 0x53c3d881150f66 0x155c0bf84ee829f 0x22415b82b30d2a) (w 0xcf43d041598f0e 0x18d40ba81c500a6 0xacc15883cd09de 0x13143d04161856e)) (q (w 0x5640ef808902c2 0x53e0a787870946 0x18d40ba887b0679 0xac425183cd09de) (w 0x56626282b70566 0x77c0ed837d0441 0xad415b88c882c3 0x53c0fc87aa82d7)))) (q (q (q (w 0x1e9437b86fe831b 0x172c2b7857b0f66 0x1eac0fe816b0d3e 0x6360c6853f029e) (w 0x6340c7c57d0f0d 0x1d120a7c14f0f56 0x1e820c6c2b50566 0x5ac2eb83c50992)) (q (w 0x53c0fc87a90a86 0x19c41e8416b831e 0x21cc4e282d68327 0x18d4159833d00a6) (w 0x4ec22186730c8e 0xac415b87510996 0x1e840a787a90a86 0x5ac044818e829f))) (q (q (w 0x562070c0e102d7 0x77c07087870112 0x53c3d0816b0f56 0x18d441b87a681c3) (w 0x3843d682b30562 0x8b403e414f8f42 0x1e820acc0890f0e 0x3843d683cd097e)) (q (w 0x6320a7c14f02b2 0x1ecc3d2897d0cfe 0x7e404d81970f56 0x3843d682b70566) (w 0x3863d3814f0a7e 0x38607081810ed9 0xe9a0a7c5730ffd 0x142c1b181410a1a))))))) (q (q (q (q (q (q (w 0x30c44441598a7e 0x68c102416b818e 0x960918024831b 0xd7c20683e9156d) (w 0x6564628148831f 0xbbc54081810461 0x86a0d0c5730342 0xb440da81b114ca)) (q (w 0x1f40d081810112 0x1aa439c407d8302 0x10fa044c10b0222 0x64e03e85410326) (w 0x6861fa828d0a91 0x136a0a5c14b1055 0x6c6147853f0792 0x6d6534885b0ff1))) (q (q (w 0xed44d0826301ad 0x71e03e81f4836f 0x1e20e6c1f908b9 0x7340c783750266) (w 0xe4c2a281b7038e 0x3743f488070e82 0x1f43e187f90e22 0xb2c31a88e8831f)) (q (w 0x7341d981f9079a 0x1f0c53480a10fd2 0x15bc41041b780fa 0x194c14683ff105a) (w 0x71e03e83cd0956 0x20b408481a11055 0x15bc37683b50792 0x11740168a75075e)))) (q (q (q (w 0x6c40db81c70c02 0x414029818f0fae 0x25406e80b10fd2 0x1443687990142) (w 0x1dfc45d871114d2 0x1f0c3fc81b50302 0xcb418c402d80fa 0x1824329888109ca)) (q (w 0x6e20c7c93b0956 0x1f411b41a180fa 0x6de03e8232836b 0xd7a0dcc07d0471) (w 0x1f44bb41c780fa 0x75e03e892e839b 0xd8a0edc07d0d71 0x1f41ba41eb80fa))) (q (q (w 0x7d603e86c683e3 0xe2a102c07d070d 0x1f41e2423180fa 0x8de03e83cc8467) (w 0x170211cc0e10b7d 0x38415e424d81c2 0x95e070861c84a3 0x187a134c0e11165)) (q (w 0x3842db427781c2 0xa5e07084648503 0x101a065c07d0195 0x38428c42a381c2) (w 0xabe03e840c854f 0x216209ac0e10269 0x1f420742b180fa 0xad603e84108567))))) (q (q (q (q (w 0x108215bc07d0839 0x3844e742b980fa 0xb0e0708940857b 0xa42162c07d0875) (w 0x1f423a429180fa 0xb4603e83fa858f 0x124216bc0e10909 0x38407242d980fa)) (q (w 0xbbe03e84ac81cb 0x136217ec07d0e05 0x1f426e42ff80fa 0xc8603e88fe8603) (w 0x13ba0c3c0e1030d 0x1f4103432980fa 0xcb603e83a0840f 0x1422198c07d0f95))) (q (q (w 0x1f414f433580fa 0xcf603e8662853f 0x14921a8c0e10a45 0x1f41d5435580fa) (w 0x1f407082d286bf 0xd8e03e848885a7 0xd72188c07d0621 0x1f4109435d80fa)) (q (w 0x38403e82e68427 0x3ee03e80fa85cf 0xee070807d0075 0x45a070c07d03a1) (w 0x1f40b3411780fa 0x18603e806082cf 0x8420bbc07d02ed 0x1f40ae41d180fa)))) (q (q (q (w 0x69603e81a482bb 0x22a07cc07d01f1 0x1f40a0408b80fa 0x23e03e808e8283) (w 0x2452040c07d0101 0x1f4046421180fa 0x21603e8084811b 0x4ca083c07d020d)) (q (w 0x1f40ac413380fa 0x1f603e80c082b3 0x28a2059c22d0165 0x15041cf40c1898a) (w 0xcf62a2833c845b 0x5ca104c1810411 0x12ec1ca41738a6a 0xdc629d87da86d3))) (q (q (w 0x55a07bc53f01ed 0x12fc318415782ca 0xd8e2a0836282cb 0x3e2198c4bf0661) (w 0x131416940f98166 0x3544c380d685a7 0x1e3a06ac3830712 0x3243ff8707095e)) (q (w 0xdd629789288193 0x61a1bbc53b03e1 0x2ac1cd8297062e 0x119c12b8676830f) (w 0xcbc16681630936 0xde625f882c859b 0x1d0c37981630825 0x17140ee88d7021a)))))) (q (q (q (q (q (w 0x138c3458289050a 0x204c27b84510462 0x1c5c06e8035035e 0x7f40e5813108fa) (w 0x1f243c2853f0f3e 0xdbc076818103f2 0x12fc46b410d86b2 0x6bc1ac87c9021a)) (q (w 0xd3c239410d95ae 0x3b43cf87ff0212 0x43438b80ef0fde 0x77437981af11ae) (w 0x111c1d48222821b 0x4140e482090892 0x285429f80e709c2 0x6bc458810d0a5a))) (q (q (w 0x3bc02380670012 0xd640c0878501da 0x11e185862a8013 0x39e145819905e1) (w 0xc42086c1f91029 0xa042de41638266 0x72603286de8333 0x82639384bf0c75)) (q (w 0x7f4127857b0dc5 0xbea111c6f303f2 0x1bac2ab84c50392 0x238c36a86f10446) (w 0x9c40d980fe8447 0x17f42e581850e86 0x7f428782bf0d6a 0x1c5c4b3870f03f2)))) (q (q (q (w 0xa0c11181090e2a 0x281c155845502be 0x54c47181e50e36 0x167c122825904c6) (w 0x6ce52d8181009a 0x79638081090dbd 0x6cc13680ff099a 0x1bb425f86de8367)) (q (w 0x42430a42238366 0x7fa0d9c1b30446 0x25e20ffc3bb07ce 0x12fc0a54223876e) (w 0x2b8c3bf414b923e 0x1edc25f87e8849f 0x20e4264849e84e3 0xde44cc42819332))) (q (q (w 0x67a142c27107ce 0x236c07f419f8a7e 0x12ac2a581ea8513 0x5e2145c53f03fa) (w 0x5e613d857d0a7e 0x84e38b82130e21 0x1a15fc17f01fd 0xc605e82350062)) (q (w 0xc205ec8810635 0x97c4754031814e 0x25604a800d1246 0x1ac11a838f000d) (w 0x29e43a88730086 0xaac04b81a90b2d 0x48c14d88e300ea 0x28ec08980bb014e))))) (q (q (q (q (w 0x1cd449040978136 0x228c532809501e6 0x10c05d80970a9e 0x25e51d887510e6) (w 0x7f41e5856f0d11 0x65c07940a78a7e 0x3fc04a888d014e 0x29d44fd815b0dce)) (q (w 0x6040268a3b012e 0x37443980430176 0x7e4344409790ea 0x29e11b865307fe) (w 0xa3c31086a500e9 0x2a2c1f380a70a86 0x222408e888b032e 0x60404a81190e4e))) (q (q (w 0x27ec43a80dd0086 0x29d407f8873021a 0x76447640a78176 0x20c0f883b5009e) (w 0x23340d884db03f2 0x78c53b81ab023e 0x10c08680a71216 0x3fc43989fb10ea)) (q (w 0x1f7a053c0bb14ea 0x1b3c04182ff0636 0x44e0f88659076a 0x3740898a0701e5) (w 0x10c053802f000a 0x1a407f810d10ea 0xf241478a1106ae 0x140188873004e)))) (q (q (q (w 0x222a002c0bb06da 0x10c04a811d02a6 0x2ec053887510e6 0x6040268097000a) (w 0xc60c582aa805f 0x4ac225806b03a6 0xecc1e4838d0972 0xb2404f84db1122)) (q (w 0x14017811f1236 0x10c0c0804d014e 0x2ec04b887510e6 0xf1c4d78626800b) (w 0xaa411480d701a6 0x49405d887312be 0x16002802f84b2 0x69c43a827d0539))) (q (q (w 0x1e2053c2a9055a 0x44300819503e2 0x3fc035804f067e 0x461da80830302) (w 0x4c40cf815f12d9 0x6ac0088aa70386 0x10c14182a50346 0x91429f80dd10e6)) (q (w 0x97c006891b04c6 0x134002802f014e 0x2ec05a83af0302 0x233404b88750142) (w 0x242c0e9806a8023 0x10c00680110556 0x29c12f887510e6 0x1c9a006c097005e)))))))) (q (q (q (q (q (q (q (w 0x37439780f302f2 0xfd444540118cae 0x86c0fe828d04e6 0x37432b801101e2) (w 0x29c13186671112 0x13404b8005005e 0x21cc021800d0302 0x1ab4132400d90ea)) (q (w 0xebc44583b50696 0x133439340118176 0x222c53a82d101fe 0x4410f82c101aa) (w 0x143c02180bb0e5e 0xbe1ee8a108023 0x21ca027c1090e2d 0xbc43a40798982))) (q (q (w 0x14006807910e6 0xec428283b2800b 0xbe0e584de801b 0x1dba04bc6b301fd) (w 0x66c17840a788c2 0xbac17c811b0812 0x145c49582a704ae 0xc842c282ea816b)) (q (w 0x91c15d80b5069a 0x22ac34586ab0492 0xeec11981f105de 0x5c4c6851c816b) (w 0x1f0200bca3b0dce 0x6043c5882103ea 0x169c3f383e9000a 0x267438781090dd6)))) (q (q (q (w 0x17c08181050082 0x10638781090dd6 0x205411b81330179 0x29d43e080dd01fe) (w 0x10434480b10202 0x84401873d13a6 0x140c0878b0efa 0x1bac2d387e707d2)) (q (w 0x972020c70f0212 0xd7428e84550456 0x72c0f182a91042 0x292456380ff1466) (w 0xeec41281bb04c6 0x1bac02083b50816 0x6043c5870f0212 0x3fa020c0050042))) (q (q (w 0x2c407940bd902a 0x77453a824106b2 0xae2069c0bd1396 0x3563f383e90082) (w 0x274c45e80510d11 0x39c15e84ae80a3 0x5c1748827068a 0x38c1f48803006a)) (q (w 0x169c3f380510f2e 0x26cc05687d4802f 0x14c07f897905ce 0x2c40828a750f82) (w 0xdec00b8689010e 0x139425482d906ae 0x8cc35d8653110a 0x35417681f1046e))))) (q (q (q (q (w 0x1df402088030e7a 0x34c1da89d30302 0x1f9c028879701c6 0x1d200bc70f0b4e) (w 0x1e2c247803592b6 0xed400b816d0946 0x1e5c0c0877d0082 0x11844d9401780a2)) (q (w 0x71a03ac77d0f16 0xd9c1ab807501a6 0x1c3c1f480e3002e 0x169c3f380510f2e) (w 0x1f0200bc1810082 0x146410804105fa 0x296c51d88e30a39 0xabc1a387c080eb))) (q (q (w 0x21e00b86eb0082 0x1c3c122828d0309 0x8fc13681df0cca 0x20541a380ff032e) (w 0x6043be80410f82 0x832069c0170dd6 0xce412c868900ce 0x34c05e8a5b04da)) (q (w 0x1a12069c267010e 0xc5418684a70c32 0x12bc27280e70092 0x40438780dd051a) (w 0x1bac02080ff099a 0x29a43f380b1002e 0x38c01b82748093 0x1240d7870f051a)))) (q (q (q (w 0x17642e585f91156 0x79c33286590cb6 0x34c53487e711ea 0x5c3758041099e) (w 0x14403a8827010e 0x72c129832e806f 0x1472024c2631492 0xaa42b3895b0456)) (q (w 0x10c050868880a3 0x26cc43a836b0087 0x14203ac8730176 0x98c52482a9034e) (w 0x1f541dd882500a3 0xdc4b083b500ea 0x21d40138042806f 0xeec3ea88731366))) (q (q (w 0x10e1da8051104a 0x2f201bc037010e 0x354387405194ca 0x1e5c028810101e2) (w 0x1f041a380b7006e 0x1962028c0170dd6 0x3fc11f881503e2 0x3b43e085e5068e)) (q (w 0x10c02888bd0d12 0x1bac02080370f2e 0xf2403a4017802e 0x5c40b878b091e) (w 0x6ec07f40178302 0x4c00a82b2806f 0xf401f83288027 0xf644d8230802b)))))) (q (q (q (q (q (w 0xfe0a0832d0f6d 0x960c081d30049 0x1e7a021c2830199 0x1e343c489ef03a2) (w 0xbf440c40519352 0x93c05740758f7e 0x129411d82330bae 0x2be1a682ae810f)) (q (w 0xa5c05ec45904ed 0x10f41b2835b060a 0x8b419689d1068a 0x191c31a8089059e) (w 0x105c11886b1046e 0x34e4f7808e819b 0xae206ac9130115 0x115c05a40d78106))) (q (q (w 0x20941a28206816b 0x1f1c3f6882b103a 0x1df418f877e821b 0x44e3b7876b0df6) (w 0x46647e827f0f8d 0x46e20d824d0cd5 0x1d3a091c47f101d 0xfcc18c41259432)) (q (w 0xfd4162412b8682 0x56e16181688267 0x5a63ce827f0f1d 0x46613f81191055) (w 0x5e621384291089 0x20f413b83bd06a1 0x9bc0dc412b8256 0x6561af87de8317)))) (q (q (q (w 0x76c41e83bd05ad 0x1e2428783e70102 0x1e443ce879f0f1a 0x66e0f886bb0cb2) (w 0x76c1de83bf05ad 0x7c435d83e70102 0x5ec250848c833f 0x92c17682d682f7)) (q (w 0xdc43f641a78632 0x59c2dc41a9903a 0x2020d5c51d1516 0x1e343cf876b0a7e) (w 0x6ee4d687888363 0x22644ac835713e5 0x1f041f7870083b3 0x8fc0f38ab683b7))) (q (q (w 0x83606880fe840f 0xd1c235863d0db5 0x6043b7833f10fa 0x68e0d1896a843f) (w 0x8a63dc84bf0ff1 0x19ac09584190d39 0x5c60b887888257 0x13f43f7850f0fd9)) (q (w 0x8b64f587068457 0x22ac326888503b5 0x155c02088fa83b7 0x8fe4a6879e8083) (w 0x1d5a120c0170fed 0x27f42dc424793fa 0x446088811a8493 0x135a057c3bf015d))))) (q (q (q (q (w 0x8208dc13b0316 0x7ca05ac005016a 0x124a0c5c1f7050e 0x1e7a051c5490146) (w 0xdc43c441f3816a 0xf40fbc7950f1a 0x76c3e4403d9542 0x5f427141db8f6e)) (q (w 0xa644da823e849f 0x78c141879914de 0xab415481ed03d2 0x40455182a883c7) (w 0x3dc00c80dd0506 0xec496401983fa 0x3de287819e8077 0x2b24567898b103d))) (q (q (w 0x10c080419f8276 0x6e412280a90552 0x1c32021c1fd0e86 0x1e5440f87e507de) (w 0x13841e18a6e8373 0x1e343cf81e7076a 0x37c15541e98d86 0xb1c02981cb0206)) (q (w 0x5fc10285f50422 0x8461dd82a281bf 0x1e1411fc12f0df5 0x1aec2b786530b96) (w 0x24e41bb8237040a 0x3fc26587730ed6 0xae2129c1810ef6 0x199a12bc5f3088a)))) (q (q (q (w 0x18ea10ac21514c6 0x10a12eca6914ca 0x14fc310888d0276 0xa7c1da802684bf) (w 0x9e06389fb020a 0xaaa132c0ef10e9 0x77c136c95f053a 0x884156426f804a)) (q (w 0x3fa110c02503be 0x284179426f84de 0x1e412f80c30202 0x97e29f82050bfa) (w 0x3fa13ac06511f1 0x6ec0d8425f84be 0x9f605d89d484ef 0x6043c689050085))) (q (q (w 0xa1e29f82050bfa 0x4c413a86cf01ad 0x14fc10285fd0086 0x15bc0c085f304ee) (w 0x2bcc40f42978af6 0xa1c09d85cd159e 0x17f411b88810086 0x17cc13b853f040a)) (q (w 0xa5c07f429d8302 0xa5e2bd856f053a 0x1ffc097c12f0e0d 0x172c11b86530ade) (w 0x14fc0f886bb040a 0x17cc14b878f0fbe 0x1dc0cd42978af6 0x77c11082ad0556))))))) (q (q (q (q (q (q (w 0x17f42b784cf08fa 0x1de29f82050b96 0x97e03b827d04bd 0x15bc12f84ff04dd) (w 0x194c2e5812e84bf 0x13dc11b82050d76 0x1e3c3ef873f0ffe 0x4be2b7853f04be)) (q (w 0x73405680ab0445 0x1e7c0fb834303a2 0x8dc32387890362 0x8c434d83611512) (w 0x4ec38641cd8a7e 0xd840e680430952 0x1a6c07f80c5050e 0x8c403b86530bfa))) (q (q (w 0x14fc0c08237040a 0x1de2b7812f1352 0xaac4cd82830405 0xa0407f81df0442) (w 0x2a8427f8839155e 0x4bc4d4856f00ee 0x41c305808a80ef 0x1cfc3ff8361059e)) (q (w 0x1e3c3ef87f50f72 0x15bc09789a900ee 0x1de29f857b052e 0x22e0808a630435) (w 0x27bc41e850f02b5 0x1e243cf879d02d2 0x8dc44089a90f22 0x40a097c1f10d56)))) (q (q (q (w 0x3fc104806901e6 0x1d8c55b40698c02 0x29ac0e382b9076a 0x194c05d810101ba) (w 0x15ec29f856f046e 0x1f244f587c682b7 0x5a601684bf0426 0x84c06e8adb0011)) (q (w 0xdbc2f280a90262 0x3fc0b4820913aa 0x9c40b8860103fa 0x15ec2b7807902b6) (w 0xbf441640098a7e 0x266410c83bb040e 0x52c201415b8232 0x196436484f704e2))) (q (q (w 0x244d4805102b6 0x262bd856f0a7e 0x18ec39380fb0cad 0x18343b140fb9112) (w 0x3ec01680c311fa 0x71c15c83b5156e 0x8dc440865314d6 0x3744b18a0081f7)) (q (w 0x2a40f5828b048a 0x4c407d89d506de 0x8140fe85fd0086 0x3ee29f818104ee) (w 0x72437b88530605 0x12fc08287c90e02 0x180407f802d0186 0x232c12d8a028297))))) (q (q (q (q (w 0x4c406e835903de 0xdbc2f280670152 0x3fc0a5820913aa 0x5c4300828503fa) (w 0x14fc03c80fb04e2 0x52e53588fc81f7 0x4120b4c7b70fd2 0x56420a80a905c2)) (q (w 0x4c40b483610eb6 0x22042fe869b0086 0x8dc102823103fa 0x26a429f818104ee) (w 0x1f242a8870082d3 0x7261b0802d097e 0x179403382fb0149 0x7f407f81c900d2))) (q (q (w 0x9c40b88601050a 0x110407d89a902d2 0x15ec2b781810012 0x1bdc383400980ee) (w 0x1ffc0fe82050b96 0x243c787df0452 0x262bd853f0ade 0x1fbc28783bd034d)) (q (w 0x2222034c7e10fda 0x296333861101ee 0x30c08080dd0ec5 0x71c1da8069014a) (w 0x8dc440865314d6 0x1e413e81f10d76 0x15bc29f847d099e 0x14fc3ad822a80d3)))) (q (q (q (w 0xac22940a583fa 0x29420a82e109a2 0x10c09880691352 0x8c40cd85fd0d36) (w 0x133c23e853f040a 0xd644a8402b8ade 0x28c43a80bb076a 0xf9c28780ff03be)) (q (w 0x1e243cf879d099a 0x9ca034c53f0f1a 0x3740418705051a 0x1fb43f78a1b0202) (w 0xaac141818e81f7 0x40446b80dd0e2e 0x5a63e4816b099a 0x133407f81df03c1))) (q (q (w 0x47408f81210e4e 0x4ac2668a1282d7 0x1c540fd87010612 0x9e41eb80e70246) (w 0x17e445588410dee 0x196432d865d0b96 0x14fc0b4824b0cca 0xebc1da808303fa)) (q (w 0x30c08080dd0142 0x7f426780fb02d6 0x11f403c806904fa 0x1dc2b7802b086a) (w 0x532034c57b0012 0x266410840e783be 0x3ee39287b70f8e 0x614332887704d5)))))) (q (q (q (q (q (w 0xab415582450506 0x3ec26680ff03be 0xac03489a900a2 0x15bc2bd843508fa) (w 0xaa2015c0770012 0x1c6c0ea825b10e2 0x1ff2028c6c308d6 0x1a63ef87ff045a)) (q (w 0x15bc028802b0f1e 0x2603b857b0012 0x2ec09d808b01fd 0x1e543cc879d06d2) (w 0x6ec55e80c08057 0x6a03bc78d0f12 0x115c1f283e3015e 0x1edc3e187c7082e))) (q (q (w 0x8c435887bf0f76 0x2be05d82e28037 0xed405780c30d79 0x2be279853f05fa) (w 0x13cc057802d0c75 0x2a406e828a815f 0x2bc060c9d50bca 0x6407f82570036)) (q (w 0x8dc31a839300ee 0x117410285cb0bfa 0x1d200dc2410a7e 0x7f41dd8503019a) (w 0x21c06980c5021a 0x6042b8801b1352 0x1174118869b0482 0xbda00dc0090a7e)))) (q (q (q (w 0x1d63df87c7123a 0x2224310845705b9 0x3fa057c4f3042a 0x17f405780c38032) (w 0x7c434582050b96 0x8c434d81fd00ea 0x7f41fe82650a7e 0x1a6c35888cd0056)) (q (w 0x90429f845d0462 0xbf41dd8a8e8057 0x4640fe83fd00ea 0x60401589a901a6) (w 0x8c434d82371102 0xae120853f08ba 0x7f41fe814b00e9 0x60400d802b04ee))) (q (q (w 0x1a6c11b88810482 0x2429f845d0462 0xd3400a80908037 0xd540e3830f0516) (w 0xbcc1da81bf0152 0x13cc286835705ea 0x3fc09f84fd0a02 0x7f400c8043082e)) (q (w 0x1efc3dd87250f86 0x8142e585fd0f12 0x14fc22e82310d36 0x11541588326802b) (w 0x151c17a856306ae 0xad409280928057 0x18dc351802b0a1a 0x764172826904a2))))) (q (q (q (q (w 0x23f41da83810626 0x1e644b7808f0376 0x8dc44086350f22 0x8cc33e82310d36) (w 0xbd2015c39308ba 0x18841ab84171266 0x14fc46684f501f2 0xb2c0d5407589e6)) (q (w 0xb6c0ce88a306e6 0xed44ad807514d6 0x220417e834511fa 0x1174118869b046e) (w 0x30431d40758a7e 0x3fc2798075005a 0x5401581fd0032 0x8142e585fd0302))) (q (q (w 0x90400d853f08ba 0x60c0cc40158012 0x1f24394817b0a2a 0x13f428083650ae2) (w 0x105c09b813f0a06 0x1eec39281fd0086 0x8142fe87890f7e 0x8cc33e82310d36)) (q (w 0xae4d4853f08ba 0xc5c185801301a9 0x29c447e83b9030e 0x23c0dd82cf13a2) (w 0x18d43c887950f32 0x1ac404482371102 0xb32009c53f0462 0x40c0e580531182)))) (q (q (q (w 0xa2c12280dd055a 0xe041dc818709f6 0xbf41a2817911fa 0x17f411b88810c6a) (w 0x14fc0f8868b040a 0x21c27a825c805b 0x4c00c80ff005a 0x544d4802b0112)) (q (w 0x9040c0801b0a8e 0x1ac410285cb0bfa 0x2429f845d0462 0x20ec01d8a088027) (w 0x1f4c07f8a4102fe 0x1cc43fc80d10fea 0x9040c087f10f1e 0x8cc33e82310d62))) (q (q (w 0x2422e80130a7e 0x21d42f4821a8027 0x23c0698077076a 0xe423d40158302) (w 0x10c07f8131089e 0x172c2fe821d0032 0x5400dc53f040a 0x117411b86350026)) (q (w 0x5600482410a7e 0x23c0dd83b50091 0x7c434581810f32 0x228c2af402d88ba) (w 0xac419787c90396 0x21bc08140398f86 0x1b3c01c833b00a6 0x114c13a84550596))))))))) (q (q (q (q (q (q (q (q (w 0x10c07f8131089e 0x18d410e82410032 0x8142e585fd046e 0x14fc22e81f10d16) (w 0x2400a802d0073 0x30a009c0130a7e 0x172c009878f01a2 0x14fc22e82050bfa)) (q (w 0x86a009c0090482 0x56466823d09e6 0x153418989d704d1 0x1a6c1aa82b90702) (w 0xb6119867d0462 0x1b7424581ed00fd 0xb419f83470656 0x3fc025892d08aa))) (q (q (w 0x1ac40c083cf002a 0x1e44119867d0462 0x220441e896f0f2a 0x561c9853f046e) (w 0x212016c1810e6d 0xbc278403b8a7e 0x115401d833f0666 0xb407f804b125a)) (q (w 0x83c2458175092e 0x60400a878d060e 0x1ac410285f50482 0x14fc119867d0462) (w 0x1e543c4896100ae 0x1e3200ac79d12de 0x32c07f80a90116 0x26a44f7840502e6)))) (q (q (q (w 0x1e243ca879d002a 0x14fc11b86470482 0xaaa00ac96100ae 0x4c40ef802d0346) (w 0x5400c804301fe 0x8142e585fd0482 0xaaa00ac53f12c2 0x77c016895f031a)) (q (w 0x9c10d8874805b 0xf9c19982d2804f 0x26a4013878d0362 0x25bc3cf8405125a) (w 0x1e4439087890f2a 0x3fc08a86b10302 0x14fc4b08231005a 0xb407f80190d86))) (q (q (w 0x172c00a86c300ae 0x14fc4b082050bfa 0x77c06d40158482 0xa0c099879e805f) (w 0xbc15588e30dfa 0x28ec537403b83be 0x26a4030833f14a6 0x12647180510f3a)) (q (w 0x257c0b381ed1531 0x11bc50e8a6f0596 0x15c402a878d00f2 0x14fc0c088e30092) (w 0x4bc013831c8093 0x1e243ce803b0092 0x10d4267821d0482 0x14fc00a805100ae))))) (q (q (q (q (w 0x77c018802e804f 0x6402180ff0262 0x8142fe85cb004e 0x28ba013c2410a7e) (w 0x5ac56b89eb14d2 0xbc0c488e30e02 0x13142ab8ad501ce 0x5402880270aa6)) (q (w 0x2600980090482 0x922009c9fd0e65 0x9e01280159476 0x18ea018ca3b048d) (w 0x4a01dc4e713a6 0x26243914013835e 0x28ec00981cf0dce 0x266413f40138302))) (q (q (w 0x240fc40498f8e 0x1b3c1a2803a80ab 0x186004809a8077 0x1e2203ac009032d) (w 0x1174119807783b6 0x8dc440814a80f3 0xc1c22f895c80ff 0x1e403f882d0fd2)) (q (w 0x194c440815b1352 0x1174120828f046e 0x20b41f7871080ff 0x23f40dd8ab7010b) (w 0x22043298a6b0572 0x1aec10285cb046e 0x1174120807903e2 0x29c0b6803480f3)))) (q (q (q (w 0x15144d481810f12 0x22ac25a8adc806b 0x197c32d85f90b8e 0x29ac1a288fd0cb2) (w 0x5b415f87468117 0x1e6441687e90e22 0x1fc03c80350116 0x18402a824100ea)) (q (w 0x3fc0cb88ec806b 0x24030803501a2 0x4ec06f403580aa 0x1e242e680de80c3) (w 0x223c43940798302 0xed426d807f90ea 0x22e1478a6b038e 0x28404f84b909b5))) (q (q (w 0x21d405d807f0646 0x77c15682ab11e6 0x1fe04589610aae 0xeec2aa83ef0e29) (w 0x194c2e586bb0172 0x8140f8808d038e 0x22e53589a9046e 0x131402480770cb5)) (q (w 0xa3c03f89a90116 0x12602b809b0482 0x1c3203fc05112c1 0x4ec0dc408b937a) (w 0x7a42e586bb01be 0x7c4329888101fe 0x2cc19a802d040a 0x124361807f00a2)))))) (q (q (q (q (q (w 0xd402b809b00ea 0x2600480550482 0x172c2fc88ab047d 0x23f433286590cb6) (w 0x1e142bd877307ce 0x1dfc3b7876b0ade 0x7e400481810eea 0x87c0168252806b)) (q (w 0x3dc04087830d86 0x1dcc267847d0eee 0xcc00840498302 0x146c080810514b6) (w 0x91414189a9114e 0xab415581ff0146 0x77c0738783042e 0x13343bd80ff00a2))) (q (q (w 0x3d43b780490992 0x460c0877307ce 0xce49c805109a9 0x6043ba857b0022) (w 0xd42b7878503f2 0x1bea008c1810012 0x1dac2b887730c96 0x1dd43bf82410ede)) (q (w 0x139437d40358302 0x194c2b88773060e 0xd408a84d5046e 0x9043b787750ed6) (w 0x6040048011075a 0x440898774806b 0x60400480350f0a 0x1e0c0ae86fa8093)))) (q (q (q (w 0x89c1e540558302 0x37c0c581350402 0x190c07f817b008e 0x1b0c028802d0ef6) (w 0x8c434d81810eee 0xcc02a82330cfa 0x1dac01a87850092 0xeb4120876f0eea)) (q (w 0xce0c080090022 0x1dd404d81130f09 0xcc0cb40358302 0x1dcc1f786fa8093) (w 0x194c2e586bb0092 0x1dac11b820503e2 0x26c3c283ad0482 0x60400480110066))) (q (q (w 0x11241da80288093 0x70c0c481e709d6 0x3fc32c81df005e 0x5d40bf85f9092e) (w 0x1bec3a384e50802 0xc1c3b5886710ca 0x1dd43b982410ede 0x1d1c37d40298302)) (q (w 0x14401680ff0df2 0x65c3b980290d86 0xd404d87850092 0x1dbc00882410066) (w 0x260c080090ed6 0x4624c83f5095d 0x1bcc36a83ef0dc5 0xc645180308053))))) (q (q (q (q (w 0x17f400c87670085 0x12a019c2050b96 0x1e643ca879d08ae 0x8c435881810066) (w 0xc02019c23b0166 0x115c1f6403581ba 0x4440be81768093 0xfb40c982d514b2)) (q (w 0x8c43588457097a 0x8142fe813b067a 0x2b400e404b8be6 0x2304240811100e2) (w 0x82c376805906a6 0x4ec19e87c3133e 0x174378401d8bfa 0x81400e804b0f8e))) (q (q (w 0x8c435882370c6a 0x49c40f401d8be6 0x12e3ca881d11ca 0x1a243108a2d0ccd) (w 0x13d4532825d0e4e 0x8c4358803301fe 0xce53480b30476 0x59a02ac1dd01fd)) (q (w 0x1f2454187ef0692 0x2143f4405d8de6 0x4f404e40718f32 0x1f0203ac7890dba) (w 0x174416402b8056 0xffc548836280bb 0x3fa03fc78d0f2e 0x6bc03540818286)))) (q (q (q (w 0x2160ef80fe80d7 0x3fa033c06701fd 0x74c07f406580ca 0x23e1b780fe811b) (w 0x3fa048c1af1401 0x299407f4093942e 0x27e0e080fe813b 0x3fa050c1c501fd)) (q (w 0x228c07f40a383c2 0x2be4f280fe814f 0x3fa059c84d01fd 0xbec07f40b99396) (w 0x3060d783308177 0x55a061c24301fd 0x55407f40c5835e 0x3362ee80fe8197))) (q (q (w 0x4a2068c1af039d 0x6f407f40d3835e 0x36e0a280fe81ab 0x3fa06fc19101fd) (w 0x58407f40f58a9e 0x3e60d7894481ef 0x3fa012c02501fd 0x6bc0204015802a)) (q (w 0x9e01380fe8083 0x3fa07dc27501fd 0x88407f411384ba 0x39e07380fe822b) (w 0x3fa016c02d01fd 0xc407f411989ea 0x49655a80fe8063 0x82017c02f01fd))))))) (q (q (q (q (q (q (w 0x1bc0d04021800a 0xa6c0a9406f80e6 0x3fe51d82ab1246 0x1514021813b0095) (w 0x1e740f987988097 0x842a287210f1e 0xa6405141278f22 0x2cc02a8a7f0102)) (q (w 0x24a040c0b901f6 0x4140758093816e 0x1b3c46080530206 0x20601880210102) (w 0x28e05c80cb01e5 0x40c08280990125 0x24e01088c100a6 0x20405186cf0062))) (q (q (w 0x842a282370c6a 0x9401385f30012 0x18ea012c18101be 0x26242dc86670092) (w 0x139c5348a3b13a6 0xec53e40278dce 0x199c31d89810cda 0x262400980270b72)) (q (w 0x15145348a3b13a6 0x1b9c27385830be6 0x9e0048021000a 0x1d42fe80430039) (w 0x17cc2a28181040a 0x424380401d8276 0x18ec0b286668063 0x72c23c403b801e)))) (q (q (q (w 0x2dc08280ff00a6 0x840f282cf0076 0x27fa01dca690276 0x14c0e584790062) (w 0xec077810301fe 0x1b3c06880210302 0x240108181004e 0x274c3104027804a)) (q (w 0x1c32018c4e714d2 0x1fd401886e90212 0x9e00480270063 0x16e422b81f10b45) (w 0x26244c084b3113e 0x15140028a3b0026 0x160c2f980090042 0x24010801d0dce))) (q (q (w 0x7d41f4870c8027 0x20643f287bf0776 0x9c00987f5103a 0x240108545004a) (w 0x37c051401388fa 0x2d43e4401d8302 0x1eec3e187c70e4a 0xb9a012c0210a8a)) (q (w 0x444056805b0236 0x1ac402c8353084a 0x17f409d833d0462 0x1ee2013c545040a) (w 0x12c0134025804a 0x8c434d82050bfa 0x1b3c049403b8a8a 0x9401d80df003a))))) (q (q (q (q (w 0x18d423e8181024e 0x1514009857b046e 0x962f980090042 0x207c3df83450621) (w 0x1fd440e88190fca 0x84009857b004a 0xc82009c5f30012 0x42438a40258106)) (q (w 0x214057826c8093 0x16649386dc8097 0x843c780270f71 0x26040b140278012) (w 0x18444448a8b0b72 0x89406e80950cce 0x23c408089d50962 0x296c4e9810f0152))) (q (q (w 0x8142fe81b7036a 0x257c27f813b048a 0x7b4518801d055a 0x240108545000a) (w 0x16e2b7857b0026 0x1edc3e4806f0621 0x1be01087c70dbe 0x4ec037803b00b1)) (q (w 0x8dc31a82050bea 0x166010854509fe 0x1643c7803b0f71 0x15ec02d804b09fe) (w 0x4c23e80090042 0x24018803b8ade 0xbbc19f86748063 0xab427f82450622)))) (q (q (q (w 0x12e1dd81ed003a 0x1ba40d983470621 0x1efc01887e50096 0xec3fa881d103e) (w 0x842a280130ade 0x2dc10d40138012 0x29c40298103020a 0xc63c787990f12)) (q (w 0xee525836102b1 0x24ec06e81010152 0x172c13182a90506 0x12e0fe8545040a) (w 0x1660108545034a 0xa84036843701c1 0x10c3ad87f50042 0x1fe437287df0f72))) (q (q (w 0x1a6c31a80590f1e 0x81411882370bfa 0x740fc85f30d9e 0x15140c080df022a) (w 0x15bc00980090042 0x39408340138af6 0x4e420c881f0cd2 0x1514021875b0276)) (q (w 0xf9c01a8100803b 0x7401e879f0152 0x17f414383611512 0x13fc118869b040a) (w 0x7623e81f90a8a 0x1fd45208043004d 0x17f423e81810f1e 0x151400984ff040a)))))) (q (q (q (q (q (w 0x4c00e80090042 0x24010856f0af6 0x7601887948027 0x9e02a80650141) (w 0x2401080130065 0x2141ba802c8063 0xcc01881968067 0x2f2018c0130ae2)) (q (w 0xd940898305049a 0x10f419b842b06fe 0x4fc02384fd0a02 0x1ac408c8417059e) (w 0x8cc33e82310d36 0x7f42a282370c6a 0x2064008870c806b 0x22401a4011903e))) (q (q (w 0x8142fe802b0086 0x25842a282310d62 0xdc3678011032e 0x1aec31a801d0ae2) (w 0x4940f88237005a 0x842a280050062 0x244b0820d0482 0xa2c01e40118026)) (q (w 0x40c08280dd0152 0x21c1a2825500a6 0x29c017809b002a 0x8dc31a820d000a) (w 0x258401085450022 0x5600981810012 0x257c04f818d004d 0x15403280b30512)))) (q (q (q (w 0x1f9405a87e8803b 0x17436783110e5a 0x4341dd8123003a 0x7c4355820d0482) (w 0x842a289610022 0x2400980150066 0x72c4a78070803b 0x17436780279492)) (q (w 0x904019801d006e 0x172c0f886bb0d16 0x44119864d040a 0x842a2801312c2) (w 0x1e52008c0150012 0x172c2fe84050032 0x562a284c7040a 0x842a28079032e))) (q (q (w 0x90400884c70012 0xf9c03f401d8026 0x1934030878d0f3e 0xae2a284c70466) (w 0x26c00c80150f11 0x131c10285cb0bfa 0x22c3f240158a8a 0x1e22016c795103e)) (q (w 0xb4030878f0056 0x131c10285cb003a 0x90400880150a8a 0x4600480210026) (w 0x3ec4af80bb028d 0x4e06d805500ca 0x134200ac15f0f1d 0x15ec0528415013a))))) (q (q (q (q (w 0x8c434d80050ade 0x8142fe80430262 0x540fc80210a8a 0x7600480110026) (w 0x8a40738a6902d5 0x4c00e81b30232 0x1f7a015c0090022 0x15bc3ff802b045a)) (q (w 0x7e400e81b30ffa 0x240088013002a 0x4c4047804a803b 0x6cc10285fd0086) (w 0x4c0fc80210a8a 0x3dc2b781490af6 0x4c00a801d0af6 0x4400480210a8a))) (q (q (w 0x29c017801a803b 0x6e00981b30136 0x10c09882e1012d 0x1408c8197043a) (w 0x4c0d982050bfa 0x122015c0210a8a 0x1aec27c8029004a 0x193410285cb03e2)) (q (w 0x842a281b30466 0x4c00a801b0056 0x2400e8241041a 0x9408b402d8022) (w 0x1dc0148053068e 0x1aec016802f0176 0x193410285cb03e2 0x842a281b30466)))) (q (q (q (w 0x4c00a801b0056 0x4400e8241041a 0xe404d401b8012 0x1440098015003a) (w 0x9600480110036 0x13e40148027009d 0xac00d8051004a 0x1a2c35d85cb0c9a)) (q (w 0x6cc0f882050466 0x9041068013002a 0x240108545003a 0x1cc0a840138022) (w 0x6e4e9888c802b 0x75c365822f00f9 0x1e743cf878d0a1e 0x1514118889b13de))) (q (q (w 0x8e406e824e803b 0x9605480ab0202 0x1f7c3f7815d0e09 0x9414580e50fda) (w 0x42c09c84190cd2 0x15bc00e8043014a 0x81411885fd0d36 0x10d40108545000a)) (q (w 0x15ec23e80090026 0x180400ec01103f2 0x247c48040258026 0x28c4141860d0f6e) (w 0x9c0d98068804f 0x1334012856f0f12 0x24010857b003a 0x223200ec1f90026)))))))) (q (q (q (q (q (q (w 0x2dc058809100be 0x374080810304c6 0x1e7c3c683e70602 0x15ec02880130f1e) (w 0x440fc856f0882 0x9600e80090042 0x40c054805f0075 0xa0c22880dd0202)) (q (w 0x7f413182a90122 0x4c01080250a8a 0x11042bd800900a2 0x4400e81f90ade) (w 0x4400e80510c02 0x139c00d401d8026 0xc0200dca6902be 0x2a408080dd1536))) (q (q (w 0x6c010878d0282 0x172c00c89ef0f1e 0x151400282050bfa 0x7402082410042) (w 0x1e3a012c0090026 0x9404d401b8036 0x960128196804f 0xa0c067894d0f31)) (q (w 0x964537890b035a 0xcfc0af81e31312 0x1e343cf83e70622 0x7c435d878f0f3a) (w 0x740208241004e 0x2401085450026 0x38c388402b804a 0x1dc55b81f507fe)))) (q (q (q (w 0x1aec06483bb0642 0xac119864d03e2 0x90410285cb13c6 0x842a2801d0082) (w 0x9c04180130012 0x1a5c276402d804a 0xa451881ed055a 0x15c190833f002a)) (q (w 0xac4f18083005a 0x17d42e5864d004a 0x7c410282330d76 0x9040108545004e) (w 0x24009801d0082 0x26c00c801a802b 0x8142e585fd0482 0x1514009801d0082))) (q (q (w 0x12d200dc0090042 0x1e640dd86fd07ea 0x65a012c78f0f3e 0x90400d80250032) (w 0x1aec345801100a2 0x8142e585fd03e2 0x4c00e8041002a 0x4600480210a8a)) (q (w 0xa0c4348a910a55 0x98c52482a90396 0x78a00cc2050bea 0x1e3c3c6815f04c6) (w 0x540f886bb0482 0x1514009801d0082 0x6400880090042 0x741208041002a))))) (q (q (q (q (w 0x2401085450026 0x4402680088023 0xdc439340098302 0x191c01f40118e5e) (w 0x99c0044013846e 0x661498008802b 0x2200dc57d0011 0x3b4004401d81e2)) (q (w 0x9e0748008804b 0x22014c5730011 0x9ec004402b8afe 0xbe14a8008805b) (w 0x22018c8bd0011 0x281c00440339186 0xde46a8008806b 0x2200ac01512d9))) (q (q (w 0xc94004403990d6 0xf606a80088077 0x2201fc12d0011 0x2fc004404381ea) (w 0x260a78008808f 0xe401985370e4d 0xe6013802501ba 0x19c008c0110c41)) (q (w 0x2a4058803d019a 0x8dc32380010202 0x6c4b080430ba2 0xf6061802d0056) (w 0x374019871915cd 0x194c04e8027004a 0x174400d8961046e 0x10c000802b007a)))) (q (q (q (w 0x51a01ec181005a 0xaaa024c019005e 0xb4023808d005e 0x290201ec043007a) (w 0x1592021c905033e 0x64154404788d2 0x404011806a8033 0xb7c006404b8206)) (q (w 0x18ec579888a801b 0x13639788890e4e 0x1dd43fa84050fed 0x314268404f8f72) (w 0x7400640518052 0x253a006c0c7004e 0xbc005405381f2 0x2e080803b007e))) (q (q (w 0x256c130816f008d 0xec022800b07b6 0x3043dc402f8206 0x3f415c80430ff2) (w 0x17d411b88810106 0x6d201dc6cf040a 0x2a403d805f121e 0xab40808103048a)) (q (w 0x13201fc18103da 0x196401489630056 0x20540c08001056e 0x1fe402980088087) (w 0xa402186cf01ae 0x415b868b0a7a 0x2612088150302 0x17f410e8051007d)))))) (w 0x604000853d040a 0x1fc03d102a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(2,1761313),(3,98967590600839),(4,39881586497201271020023371905211162656),(5,1121489776979165323),(6,1040449721825550451),(7,5387097863744825712655),(8,6937153602758786799753650321940502),(9,569518308882393499575266238486),(10,10402971744),(11,15704342625),(12,1507509),(13,235),(14,1794203),(16,704545),(18,1269899),(19,1269907),(20,253),(21,219),(22,114),(23,1135044005630926963),(24,147),(25,10402971738),(26,1974445),(27,100065961099318),(28,698131617911062635),(29,41875550215048037641079019537944666144),(30,46),(31,596757828991900846472482046067),(32,128650309918753),(36,12684951719),(37,84672060145711),(39,70730646769448073657245743),(40,596757829619414441537655849007),(65,16913219677),(105,103365301289007),(142,92918531571846),(143,95117554827398),(144,99515601338502),(192,183),(202,8634058076092466167834),(212,6937198172229634782358807857717270),(217,79172287078433),(270,15705333875),(282,12416548999),(283,28723560558),(288,1917034),(309,106394770402072395923513376),(328,309520677081063831806574714912),(347,227056869556311),(348,4353927050686953553952),(368,1040455773099180175),(384,4243246583495850123290),(433,32342566095827116572925966),(639,15435948079),(768,16107036719),(784,1035908187906162790),(799,100067437764751),(803,3514711),(809,3514715),(865,16712081577),(871,16107307089),(915,80273610948686),(933,1135006073687965820),(1034,15704383535),(1081,1761422),(1082,1761434),(1102,819735405792378934),(1169,1441961),(1180,126456051982451),(1257,1187975),(1277,14429593735),(1325,1974441),(1365,104581381609640741120475162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2545508 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x8740c080510079 0x3c1b186208087 0x2a007c727113a 0x9ac08186c3008a) (w 0xfc021800f009e 0x1964014802b0012 0x60443a8001056e 0x6c120803d102a)) (q (w 0x18c08140098062 0xf400480030096 0xe400d80168007 0x47c29f80290e96) (w 0x5401b811d0242 0xc01380250302 0x7c11a80d88013 0xa441da8873006a))) (q (q (w 0x20c01d8aab032a 0x27ec00d82410052 0x13fc49c82370ca6 0x60401e800d018e) (w 0x24001801d01ba 0xc0415c87de8017 0x3629e86010d9e 0xd400382350031)) (q (w 0x20c4e9800d14b6 0x2400580290002 0xf400180dd003a 0x18fc49140018302) (w 0x8c0c080d30092 0x1f1a001c1010206 0x4c01783bb0352 0xc170804f0022)))) (q (q (w 0xac11b86470162 0xf400d821d0082 0x14f400280290302 0x40c01180a90042) (w 0xc02001c0010202 0xcc3938005899a 0x1e013802501ba 0xc0438281090dc5)) (q (w 0x1f7a004c0210366 0x274c00487b9000a 0x20c06e8021000e 0xc01e8029003a) (w 0x2d0002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h76 h78 h79 h95 h96 h97 h103 h112 h125 h128
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2545508 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4142,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1254,(R u63 Z2394 63),Z3589⟩,⟨(R Z403 u80 80),(R Z1494 u95 95),Z2706,Z3810⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1852,(R Z2938 u61 61),(R (R Z3949 u78 78) u103 103)⟩,⟨Z1039,(R u34 Z2128 34),(R u125 Z3175 125),Z4047⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1322 82),(R Z2538 u97 97),Z3642⟩,⟨(R u65 Z450 65),(R u63 Z1568 63),Z2762,Z3842⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),Z2992,Z3985⟩,⟨(R u82 Z1103 82),Z2193,(R u63 Z3243 63),(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1392 u95 95) u123 123),Z2619,Z3718⟩,⟨(R u79 Z550 79),(R u98 Z1736 98),(R u63 Z2815 63),Z3876⟩,⟨Z940,Z2013,(R u63 Z3035 63),Z4009⟩,⟨(R Z1176 u95 95),Z2252,Z3327,(R Z4109 u103 103)⟩⟩,⟨⟨Z329,(R u96 Z1438 96),Z2665,Z3762⟩,⟨Z626,(R (R Z1794 u97 97) u103 103),Z2883,Z3907⟩,⟨(R u18 Z983 18),Z2076,Z3117,Z4029⟩,⟨Z1218,Z2329,Z3493,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4146,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1282,Z2450,Z3595⟩,⟨(R u1 Z415 1),Z1508,Z2719,Z3823⟩,⟨Z792,Z1867,(R u125 Z2955 125),(R Z3953 u78 78)⟩,⟨Z1052,(R u98 Z2152 98),(R Z3198 u61 61),(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1331 82),(R u34 (R u18 Z2560 18) 34),Z3668⟩,⟨Z512,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2778,Z3854⟩,⟨(R u82 Z910 82),Z1955,Z3004,Z3995⟩,⟨(R u82 Z1115 82),Z2200,(R u63 (R Z3247 u61 61) 63),Z4091⟩⟩,⟨⟨Z249,Z1403,Z2630,Z3724⟩,⟨(R u79 Z557 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2823 63),Z3881⟩,⟨Z960,Z2021,Z3074,Z4014⟩,⟨(R (R Z1181 u95 95) u119 119),(R u76 Z2259 76),Z3337,(R Z4113 u103 103)⟩⟩,⟨⟨(R u79 Z343 79),Z1448,Z2673,Z3773⟩,⟨(R u79 Z656 79),(R u34 Z1801 34),(R (R Z2906 u119 119) u128 128),Z3912⟩,⟨(R u82 Z1000 82),Z2086,(R (R Z3122 u123 123) u128 128),Z4033⟩,⟨(R u96 Z1225 96),Z2333,Z3521,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4150,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1288,Z2459,Z3613⟩,⟨(R u1 Z424 1),(R Z1526 u32 32),(R Z2726 u61 61),Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),Z2968,(R Z3957 u78 78)⟩,⟨Z1065,(R u98 Z2161 98),(R u125 Z3211 125),Z4057⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4166,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1349,(R u98 (R u82 Z2586 82) 98),Z3683⟩,⟨(R u79 (R u76 Z539 76) 79),(R u34 (R u1 Z1663 1) 34),Z2783,Z3861⟩,⟨Z917,Z1964,Z3017,(R Z3999 u112 112)⟩,⟨Z1135,(R (R Z2221 u111 111) u123 123),(R u63 Z3269 63),Z4099⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R u96 Z1425 96),(R Z2643 u119 119),Z3738⟩,⟨(R u76 Z611 76),Z1764,Z2860,Z3885⟩,⟨Z964,Z2053,Z3087,Z4020⟩,⟨Z1192,Z2283,Z3390,Z4117⟩⟩,⟨⟨Z372,(R Z1469 u61 61),Z2682,Z3789⟩,⟨(R u79 Z660 79),(R u98 Z1826 98),(R Z2911 u128 128),Z3916⟩,⟨(R u82 Z1010 82),Z2102,(R u127 (R u125 Z3153 125) 127),Z4039⟩,⟨Z1235,Z2341,Z3540,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1299 18),Z2511,Z3635⟩,⟨(R u65 Z443 65),(R u96 Z1539 96),Z2755,Z3835⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),Z2978,Z3981⟩,⟨(R u18 Z1083 18),Z2178,(R u63 Z3233 63),Z4061⟩⟩,⟨⟨(R u1 Z205 1),Z1367,Z2604,Z3703⟩,⟨(R u79 (R u76 Z544 76) 79),(R u34 Z1719 34),Z2804,Z3868⟩,⟨Z934,Z1982,(R u63 Z3025 63),Z4005⟩,⟨Z1154,Z2228,Z3318,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z316,(R u96 (R u76 Z1432 76) 96),Z2653,Z3758⟩,⟨(R (R u76 Z616 76) u80 80),Z1769,Z2871,Z3900⟩,⟨Z970,Z2065,Z3096,(R Z4025 u112 112)⟩,⟨Z1214,(R Z2302 u61 61),Z3458,Z4121⟩⟩,⟨⟨Z389,(R Z1473 u61 61),Z2697,Z3800⟩,⟨Z694,(R u98 Z1837 98),Z2922,(R Z3943 u78 78)⟩,⟨Z1027,Z2117,(R u127 (R u125 Z3163 125) 127),Z4043⟩,⟨Z1245,(R (R Z2379 u78 78) u112 112),Z3575,(R Z4137 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4143,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1264,(R u63 Z2396 63),Z3591⟩,⟨(R Z404 u80 80),Z1500,Z2707,Z3813⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1854,(R u125 Z2943 125),(R Z3950 u78 78)⟩,⟨Z1043,(R u98 Z2145 98),Z3177,Z4048⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1323 82),(R Z2539 u97 97),Z3644⟩,⟨(R u65 Z452 65),(R u63 Z1571 63),Z2767,Z3847⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),Z2994,Z3986⟩,⟨(R u82 Z1107 82),Z2195,(R u63 Z3244 63),Z4081⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1393 u95 95) u123 123),Z2620,Z3719⟩,⟨(R u79 Z551 79),(R u98 Z1737 98),(R u63 Z2817 63),Z3877⟩,⟨Z949,Z2016,(R u63 Z3036 63),Z4010⟩,⟨(R (R Z1177 u95 95) u119 119),(R u76 Z2253 76),Z3328,(R Z4110 u103 103)⟩⟩,⟨⟨(R u79 Z331 79),(R u96 (R u76 Z1439 76) 96),Z2666,Z3763⟩,⟨Z628,(R (R Z1795 u97 97) u103 103),Z2884,Z3908⟩,⟨(R u18 Z985 18),Z2077,(R (R Z3118 u123 123) u128 128),Z4030⟩,⟨(R u96 Z1222 96),Z2330,Z3495,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4147,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1283,Z2453,Z3596⟩,⟨(R u1 Z417 1),Z1509,(R Z2721 u61 61),Z3826⟩,⟨(R u18 (R u1 Z833 1) 18),Z1868,(R Z2962 u123 123),(R Z3954 u78 78)⟩,⟨Z1053,(R u98 Z2154 98),(R Z3199 u61 61),Z4054⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),Z3670⟩,⟨Z528,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2779,Z3858⟩,⟨(R u82 Z912 82),Z1959,Z3007,Z3996⟩,⟨(R u82 Z1119 82),(R (R Z2217 u111 111) u123 123),(R u63 Z3265 63),Z4093⟩⟩,⟨⟨Z262,(R (R Z1420 u12 12) u32 32),Z2636,Z3733⟩,⟨Z558,Z1746,(R u63 Z2824 63),Z3882⟩,⟨Z961,Z2025,Z3079,Z4016⟩,⟨Z1182,(R u76 Z2265 76),Z3339,Z4114⟩⟩,⟨⟨(R Z349 u103 103),Z1453,Z2678,Z3774⟩,⟨(R u79 Z657 79),(R u34 Z1802 34),(R (R Z2907 u119 119) u128 128),Z3913⟩,⟨(R u82 Z1007 82),Z2088,(R Z3123 u128 128),Z4034⟩,⟨(R u96 Z1226 96),Z2335,Z3525,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4151,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1290 18),Z2460,Z3620⟩,⟨(R u1 Z426 1),(R u96 Z1527 96),(R u125 Z2731 125),Z3830⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),Z2969,(R Z3958 u78 78)⟩,⟨Z1074,Z2170,(R u125 Z3212 125),Z4058⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4167,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1363,(R u98 (R u82 Z2587 82) 98),Z3684⟩,⟨(R u76 Z541 76),(R u34 (R u1 Z1666 1) 34),Z2793,Z3863⟩,⟨Z922,Z1965,(R u63 Z3019 63),(R Z4000 u112 112)⟩,⟨Z1142,(R (R Z2222 u111 111) u123 123),(R u63 Z3270 63),Z4101⟩⟩,⟨⟨Z300,(R u96 (R u76 Z1426 76) 96),(R (R Z2646 u119 119) u123 123),Z3739⟩,⟨(R (R u76 Z612 76) u80 80),Z1765,Z2862,Z3886⟩,⟨Z966,Z2056,Z3092,(R Z4022 u103 103)⟩,⟨(R u96 Z1210 96),(R Z2297 u61 61),Z3417,Z4118⟩⟩,⟨⟨Z373,(R Z1470 u61 61),Z2690,Z3791⟩,⟨(R Z669 u78 78),(R u98 Z1827 98),Z2912,Z3917⟩,⟨(R u82 Z1011 82),Z2106,(R u127 (R u125 Z3154 125) 127),Z4040⟩,⟨Z1236,Z2343,Z3542,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4155,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1306 18),Z2512,Z3637⟩,⟨(R u65 Z446 65),(R u96 Z1541 96),Z2756,Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),Z2989,Z3982⟩,⟨(R u18 Z1087 18),Z2179,(R u63 Z3234 63),Z4062⟩⟩,⟨⟨(R u1 Z207 1),(R Z1388 u95 95),Z2606,Z3704⟩,⟨(R u79 (R u76 Z545 76) 79),(R u34 Z1720 34),(R u63 Z2808 63),Z3873⟩,⟨Z935,Z1983,(R u63 Z3029 63),Z4006⟩,⟨Z1155,Z2229,Z3319,(R Z4106 u103 103)⟩⟩,⟨⟨Z319,(R u96 Z1433 96),Z2654,Z3759⟩,⟨(R (R u76 Z617 76) u80 80),Z1770,Z2872,Z3901⟩,⟨(R u18 Z971 18),Z2067,Z3111,Z4026⟩,⟨Z1215,Z2309,Z3488,Z4122⟩⟩,⟨⟨Z398,(R u125 Z1480 125),Z2699,Z3801⟩,⟨Z695,(R u98 Z1838 98),(R Z2933 u61 61),(R Z3944 u78 78)⟩,⟨Z1032,(R u34 Z2119 34),(R u127 (R u125 Z3164 125) 127),Z4044⟩,⟨Z1247,(R u63 Z2385 63),Z3577,(R Z4138 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1273,(R u63 Z2399 63),Z3593⟩,⟨(R Z405 u80 80),Z1506,Z2710,Z3816⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1855,(R u125 Z2944 125),(R Z3951 u78 78)⟩,⟨Z1046,(R u98 Z2148 98),Z3194,Z4049⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1325 82),(R u34 (R u18 Z2551 18) 34),Z3651⟩,⟨(R (R Z483 u2 2) u12 12),(R u96 Z1643 96),Z2768,Z3848⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z2995,(R Z3993 u103 103)⟩,⟨(R u82 Z1109 82),Z2196,(R u63 Z3245 63),Z4083⟩⟩,⟨⟨(R u65 Z232 65),Z1394,Z2623,Z3721⟩,⟨(R u79 Z555 79),(R u98 Z1739 98),(R u63 Z2820 63),Z3878⟩,⟨Z950,Z2019,(R u63 Z3037 63),Z4011⟩,⟨(R (R Z1179 u95 95) u119 119),Z2257,Z3333,(R Z4111 u103 103)⟩⟩,⟨⟨(R u79 Z334 79),(R u76 Z1440 76),Z2670,Z3764⟩,⟨Z637,Z1799,Z2898,(R Z3909 u112 112)⟩,⟨(R u82 Z997 82),Z2080,(R (R Z3119 u123 123) u128 128),Z4031⟩,⟨(R u96 Z1223 96),Z2331,Z3496,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1285,Z2456,Z3602⟩,⟨(R u1 Z421 1),Z1510,(R Z2722 u61 61),Z3827⟩,⟨(R u18 (R u1 Z836 1) 18),Z1875,Z2965,(R Z3955 u78 78)⟩,⟨Z1063,(R u98 Z2157 98),(R Z3200 u61 61),Z4055⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1341,(R u98 (R u82 Z2577 82) 98),Z3680⟩,⟨Z532,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2781,Z3859⟩,⟨(R u82 Z914 82),Z1961,Z3015,Z3997⟩,⟨(R u82 Z1120 82),(R Z2218 u111 111),(R u63 Z3266 63),Z4095⟩⟩,⟨⟨Z277,(R u96 Z1421 96),(R (R Z2641 u119 119) u123 123),Z3735⟩,⟨(R u76 Z599 76),Z1752,(R u63 Z2826 63),Z3883⟩,⟨Z962,Z2028,Z3085,Z4017⟩,⟨Z1188,(R u76 Z2269 76),Z3341,(R Z4115 u112 112)⟩⟩,⟨⟨Z361,Z1455,Z2679,Z3784⟩,⟨(R u79 Z658 79),(R u34 Z1810 34),(R (R Z2909 u119 119) u128 128),Z3914⟩,⟨(R u82 Z1008 82),Z2093,(R u127 (R u125 Z3151 125) 127),Z4036⟩,⟨(R u96 Z1228 96),Z2337,Z3538,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4152,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1293 18),Z2488,Z3632⟩,⟨(R u65 Z437 65),(R u96 Z1528 96),(R Z2749 u119 119),Z3831⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),Z2972,(R Z3959 u78 78)⟩,⟨Z1076,Z2172,(R u125 Z3213 125),Z4059⟩⟩,⟨⟨Z194,Z1364,Z2594,Z3686⟩,⟨(R u76 Z542 76),(R u34 (R u1 Z1668 1) 34),Z2794,Z3864⟩,⟨Z924,Z1970,(R u63 Z3023 63),Z4003⟩,⟨Z1151,Z2223,(R u63 Z3272 63),(R Z4103 u103 103)⟩⟩,⟨⟨Z303,(R u96 Z1427 96),Z2647,Z3741⟩,⟨(R (R u76 Z613 76) u80 80),Z1766,Z2865,(R Z3896 u78 78)⟩,⟨Z967,(R (R Z2059 u103 103) u112 112),Z3093,Z4023⟩,⟨Z1212,(R Z2299 u61 61),Z3422,Z4119⟩⟩,⟨⟨Z385,(R Z1471 u61 61),Z2691,Z3794⟩,⟨Z674,(R u98 Z1828 98),Z2914,(R Z3941 u78 78)⟩,⟨Z1023,(R Z2112 u97 97),(R u127 (R u125 Z3161 125) 127),(R Z4041 u112 112)⟩,⟨Z1239,Z2345,Z3543,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4156,Z113,Z113⟩,(R u82 Z1316 82),Z2513,Z3639⟩,⟨(R u65 Z447 65),(R Z1551 u78 78),Z2757,Z3840⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),Z2990,Z3983⟩,⟨(R u18 Z1089 18),Z2184,(R u63 Z3236 63),Z4063⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1389 u95 95) u123 123),Z2615,Z3706⟩,⟨(R u76 Z547 76),(R u34 (R Z1729 u2 2) 34),(R u63 Z2811 63),Z3874⟩,⟨Z936,Z1984,(R u63 Z3030 63),Z4007⟩,⟨Z1158,Z2235,Z3323,(R Z4107 u103 103)⟩⟩,⟨⟨(R Z322 u15 15),(R u76 Z1436 76),Z2656,Z3760⟩,⟨Z618,Z1780,Z2880,Z3902⟩,⟨(R u18 Z972 18),Z2070,Z3112,Z4027⟩,⟨(R u96 Z1216 96),(R u125 Z2321 125),Z3489,Z4123⟩⟩,⟨⟨(R Z400 u80 80),(R u125 Z1483 125),Z2700,Z3803⟩,⟨(R u79 Z761 79),(R u98 Z1839 98),(R Z2934 u61 61),(R Z3945 u78 78)⟩,⟨Z1037,(R u34 Z2122 34),(R u127 (R u125 Z3165 125) 127),Z4045⟩,⟨Z1248,(R u63 Z2388 63),Z3579,(R Z4139 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4145,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1277,Z2446,Z3594⟩,⟨Z406,Z1507,Z2713,Z3817⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1866,Z2947,(R (R Z3952 u78 78) u112 112)⟩,⟨Z1051,(R u98 Z2151 98),Z3196,Z4051⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4161,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1329 82),(R u34 (R u18 Z2557 18) 34),Z3661⟩,⟨(R (R Z510 u66 66) u78 78),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2776,Z3849⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3003,(R Z3994 u103 103)⟩,⟨(R u82 Z1113 82),Z2198,(R u63 Z3246 63),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z1398,Z2624,Z3722⟩,⟨(R u79 Z556 79),(R u98 Z1742 98),(R u63 Z2821 63),Z3880⟩,⟨Z952,Z2020,Z3071,Z4012⟩,⟨(R (R Z1180 u95 95) u119 119),(R u76 Z2258 76),Z3335,(R Z4112 u103 103)⟩⟩,⟨⟨(R u79 Z340 79),Z1447,Z2671,Z3765⟩,⟨Z638,(R u34 Z1800 34),Z2904,Z3911⟩,⟨(R u82 Z998 82),Z2083,(R (R Z3120 u123 123) u128 128),Z4032⟩,⟨Z1224,Z2332,Z3500,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4149,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1286,Z2458,Z3604⟩,⟨(R u1 Z423 1),(R Z1521 u32 32),(R Z2724 u61 61),Z3828⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,Z2966,(R Z3956 u78 78)⟩,⟨Z1064,(R u98 Z2158 98),(R Z3201 u61 61),(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4165,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1344,(R u98 (R u82 Z2583 82) 98),Z3682⟩,⟨(R (R Z534 u12 12) u15 15),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2782,Z3860⟩,⟨(R u82 (R Z916 u66 66) 82),Z1962,Z3016,Z3998⟩,⟨Z1129,(R (R Z2219 u111 111) u123 123),(R u63 Z3267 63),Z4097⟩⟩,⟨⟨Z289,Z1424,(R (R Z2642 u119 119) u123 123),Z3737⟩,⟨(R u76 Z600 76),Z1763,Z2859,Z3884⟩,⟨Z963,Z2031,Z3086,Z4018⟩,⟨Z1189,Z2276,Z3349,Z4116⟩⟩,⟨⟨Z362,Z1464,Z2680,Z3787⟩,⟨(R u79 Z659 79),(R u34 Z1811 34),(R (R Z2910 u119 119) u128 128),Z3915⟩,⟨(R u82 Z1009 82),Z2094,(R u127 (R u125 Z3152 125) 127),(R Z4038 u103 103)⟩,⟨Z1231,Z2339,Z3539,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4153,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1297 18),Z2499,Z3633⟩,⟨(R u65 Z440 65),(R u96 Z1530 96),Z2753,Z3833⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),Z2977,(R Z3960 u78 78)⟩,⟨(R u18 Z1082 18),Z2174,(R Z3229 u128 128),Z4060⟩⟩,⟨⟨(R u1 Z200 1),Z1366,Z2598,Z3697⟩,⟨(R u79 (R u76 Z543 76) 79),(R u34 (R u1 Z1669 1) 34),Z2795,Z3866⟩,⟨Z926,Z1979,(R u63 Z3024 63),Z4004⟩,⟨Z1153,Z2224,Z3317,(R Z4104 u103 103)⟩⟩,⟨⟨Z310,(R u76 Z1430 76),Z2652,Z3756⟩,⟨(R (R u76 Z614 76) u80 80),Z1768,Z2870,Z3899⟩,⟨Z969,Z2064,Z3094,Z4024⟩,⟨(R u96 Z1213 96),(R Z2300 u61 61),Z3427,Z4120⟩⟩,⟨⟨Z386,(R Z1472 u61 61),Z2696,Z3799⟩,⟨Z675,(R u98 Z1836 98),Z2920,(R Z3942 u78 78)⟩,⟨Z1025,(R Z2115 u97 97),(R u127 (R u125 Z3162 125) 127),Z4042⟩,⟨Z1242,(R (R Z2378 u78 78) u112 112),Z3574,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4157,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1319 82),(R Z2537 u97 97),Z3641⟩,⟨(R u65 Z449 65),(R u63 Z1566 63),Z2761,Z3841⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z2991,Z3984⟩,⟨(R u18 Z1094 18),Z2191,(R u63 Z3241 63),Z4064⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1390 u95 95) u123 123),Z2616,Z3716⟩,⟨(R u76 Z548 76),(R u98 Z1735 98),(R u63 Z2814 63),Z3875⟩,⟨Z937,Z2011,(R u63 Z3031 63),Z4008⟩,⟨Z1161,Z2240,Z3325,(R Z4108 u103 103)⟩⟩,⟨⟨(R u79 Z328 79),(R u96 (R u76 Z1437 76) 96),Z2664,Z3761⟩,⟨Z624,Z1792,Z2881,(R Z3906 u103 103)⟩,⟨(R u18 Z981 18),Z2074,Z3113,Z4028⟩,⟨(R u96 Z1217 96),(R Z2324 u111 111),Z3491,(R Z4124 u112 112)⟩⟩,⟨⟨(R Z401 u80 80),Z1490,Z2704,Z3806⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1840 98),(R Z2935 u61 61),(R Z3947 u78 78)⟩,⟨Z1038,(R u34 Z2125 34),(R u127 (R u125 Z3166 125) 127),Z4046⟩,⟨Z1251,(R u63 Z2390 63),Z3585,(R Z4140 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
