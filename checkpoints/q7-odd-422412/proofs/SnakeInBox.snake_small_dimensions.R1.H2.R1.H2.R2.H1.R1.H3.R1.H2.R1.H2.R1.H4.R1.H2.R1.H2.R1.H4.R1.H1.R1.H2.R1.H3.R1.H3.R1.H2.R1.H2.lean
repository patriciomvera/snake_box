import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 1597541) (lf 548871) (lf 548871)) (lf 15906250925) (lf 14295916693) (lf 3162407)) (node (node (lf 6420178585566483398790) (lf 133056342933606) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 101167352135830) (lf 139103322218653) (lf 3482023)) (node (lf 84122774184073) (lf 1745097) (lf 1630362445917470794) (lf 14631010394)) (node (lf 319523) (lf 15906513101) (lf 2039929) (lf 113261375242286))) (node (node (node (lf 2617434119) (lf 123159127523406) (lf 2617434119) (lf 2617434119)) (lf 62126769446959) (lf 118761685926038) (lf 3547567)) (node (lf 10134659219) (lf 101717107875993) (lf 15101305041) (lf 86871082516496)) (node (lf 6107160595) (lf 127007486173319) (lf 132507057873069) (lf 13087522846)) (node (lf 1876149) (lf 53331750412361) (lf 16980484317) (lf 113261912113206))) (node (node (node (lf 900803498022609030) (lf 133055269191766) (lf 900803498022609030) (lf 900803498022609030)) (lf 132504104607889) (lf 136904298930391) (lf 3490127)) (node (lf 954862087519248530) (lf 12550815914) (lf 2007269) (lf 136349106503696)) (node (lf 10738720910) (lf 14027399305) (lf 132506789224625) (lf 12482723875)) (node (lf 8486285992611741450374) (lf 123709085573265) (lf 3219847) (lf 117660227125306))) (node (node (node (lf 87420906365067) (lf 133055940280416) (lf 87420906365067) (lf 87420906365067)) (lf 8929043885775664726162) (lf 14698561738) (lf 3309923)) (node (lf 118209782161559) (lf 811075) (lf 62129454243913) (lf 126454038577176)) (node (lf 106113677910173) (lf 120410416439435) (lf 139104664576181) (lf 15435874339)) (node (lf 96218878664843) (lf 133604958691475) (lf 3490065) (lf 123158187999296)))) (node (node (node (node (lf 1335431) (lf 15704342595) (lf 1335431) (lf 1335431)) (lf 1360113478899417102) (lf 14832803989) (lf 3408175)) (node (node (lf 7600842271574581174406) (lf 133056611369066) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1515577) (lf 8265136760400524181660) (lf 3277175)) (node (lf 101715094462601) (lf 1876181) (lf 129207851638955) (lf 15704752234)) (node (lf 1400995) (lf 1504246261309063238) (lf 66527500640313) (lf 11677769774))) (node (node (node (lf 10134610055) (lf 128656685744206) (lf 10134610055) (lf 10134610055)) (lf 97318524526737) (lf 1777753) (lf 3260741)) (node (lf 14161207443) (lf 136901614280857) (lf 1859683) (lf 102264245534736)) (node (lf 155037179789330) (lf 8486466154191170060422) (lf 9298240007368016167116) (lf 123155906297886)) (node (lf 10847144912192639614982) (lf 62128917192781) (lf 2072801) (lf 12214640694))) (node (node (node (lf 11476787339) (lf 14630559834) (lf 11476787339) (lf 11476787339)) (lf 8855301943827363070096) (lf 136903762043033) (lf 3359067)) (node (lf 30238650343447) (lf 12550815914) (lf 6912794663) (lf 10939990040)) (node (lf 18144022437905) (lf 8560262142083443769480) (lf 134706483716275) (lf 1597475)) (node (lf 12416524455) (lf 123709085524113) (lf 3326211) (lf 15369453626))) (node (node (node (lf 96216999387271) (lf 15436914790) (lf 96216999387271) (lf 96216999387271)) (lf 16443154611) (lf 1567303803656110156) (lf 3309929)) (node (lf 100615985488007) (lf 1859779) (lf 132506789404873) (lf 136349643374616)) (node (lf 123705863954585) (lf 8634004080183119200394) (lf 9298276040562678857908) (lf 16107462768)) (node (lf 129204227498123) (lf 133605361344659) (lf 3522841) (lf 131954281152576)))) (node (node (node (node (lf 1597579) (lf 16241279043) (lf 1597579) (lf 1597579)) (lf 97318524510351) (lf 5973401623) (lf 3211577)) (node (node (lf 114910844690577) (lf 136355548954736) (lf 114910844690577) (lf 114910844690577)) (lf 66524816023577) (lf 9298167940976408625308) (lf 3449251)) (node (lf 119309428072601) (lf 118211393167559) (lf 129758144315562) (lf 2064540)) (node (lf 1384611) (lf 113813078204559) (lf 16712114361) (lf 131953073193006))) (node (node (node (lf 13355901063) (lf 16913121358) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 53332287332377) (lf 3211591)) (node (lf 86321931657363) (lf 7084382990303170461848) (lf 8929260084949279064226) (lf 113259361976336)) (node (lf 14765260957) (lf 7047159881) (lf 1974385) (lf 131951999451166)) (node (lf 100616656707719) (lf 62128917192721) (lf 2040001) (lf 131953610063926))) (node (node (node (lf 2195532) (lf 131956025983066) (lf 2195532) (lf 2195532)) (lf 102816485367955) (lf 1794139) (lf 3318163)) (node (lf 87421443301523) (lf 12953526449) (lf 127008828350631) (lf 105563317338136)) (node (lf 53328528793617) (lf 12175328519691929477186) (lf 134156727894194) (lf 13825761358)) (node (lf 15637815465) (lf 8855446076609906933904) (lf 3514795) (lf 133053390143546))) (node (node (node (lf 113811198713999) (lf 16241279077) (lf 113811198713999) (lf 113811198713999)) (lf 1499191) (lf 123709890977949) (lf 3506539)) (node (lf 6715326495144419672198) (lf 630857) (lf 128108608430249) (lf 11678220334)) (node (lf 106113677893785) (lf 5436448843) (lf 991287) (lf 16644333688)) (node (lf 129205167022219) (lf 8929206034056095482002) (lf 3473695) (lf 13825065027)))) (node (node (node (node (lf 1105927) (lf 2064451) (lf 1105927) (lf 1105927)) (lf 96768768655502) (lf 119311441748119) (lf 3440961)) (node (node (lf 936845490254913672) (lf 16913465464) (lf 936845490254913672) (lf 936845490254913672)) (lf 136901614297269) (lf 1585320401323098144) (lf 3416479)) (node (lf 7969822186296669536392) (lf 118210990497927) (lf 1639370194860933196) (lf 100066161770526)) (node (lf 1482921) (lf 114363102445710) (lf 136904835801273) (lf 102266795671606))) (node (node (node (lf 84122371432583) (lf 15369683030) (lf 84122371432583) (lf 84122371432583)) (lf 106114751766673) (lf 123709622509781) (lf 3342667)) (node (lf 117108525703317) (lf 9150449853405299277976) (lf 893029) (lf 126453501706256)) (node (lf 1288047087694561294) (lf 15638012103) (lf 1657386792259289136) (lf 11677319203)) (node (lf 127005875364007) (lf 123709085573321) (lf 1135043461647171776) (lf 105565599039546))) (node (node (node (lf 43432789811215) (lf 15369764960) (lf 43432789811215) (lf 43432789811215)) (lf 133603213631667) (lf 120960977617098) (lf 3490145)) (node (lf 100615985504407) (lf 1597507) (lf 127558852591782) (lf 117657945423896)) (node (lf 53330676293657) (lf 129207314784459) (lf 139104933028083) (lf 14631067738)) (node (lf 8560118009301034123400) (lf 120410953392339) (lf 3293449) (lf 13087801408))) (node (node (node (lf 96217938911367) (lf 2064485) (lf 96217938911367) (lf 96217938911367)) (lf 101717107957911) (lf 121510733389981) (lf 3285391)) (node (lf 1253401) (lf 1646787) (lf 9150666052578913616040) (lf 1278019)) (node (lf 8265006124671624773776) (lf 14027432139) (lf 843863) (lf 102266258800686)) (node (lf 8633913990596238000266) (lf 6241820693) (lf 3195173) (lf 14630469699))))) (node (node (node (node (node (lf 1161964990027153414) (lf 1876163) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 129754184655018) (lf 14832836821) (lf 3309863)) (node (node (lf 7600770206283894702214) (lf 136354877866086) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 828762948696850582) (lf 139103053717661) (lf 3506545)) (node (lf 101715094462613) (lf 1876169) (lf 1630362445917274154) (lf 15033663584)) (node (lf 352291) (lf 15906611405) (lf 8121032793) (lf 117659421818926))) (node (node (node (lf 4765048839) (lf 13825253454) (lf 4765048839) (lf 4765048839)) (lf 62125695688721) (lf 972895731106496662) (lf 3178821)) (node (lf 12013707411) (lf 136901614297257) (lf 15101304993) (lf 10939924496)) (node (lf 6107389983) (lf 127008023044231) (lf 139104127639757) (lf 113260301500446)) (node (lf 1026919682631073954) (lf 62128917192783) (lf 139104597410012) (lf 117659958689846))) (node (node (node (lf 900812294115631238) (lf 136353804124246) (lf 900812294115631238) (lf 900812294115631238)) (lf 8855301943827497320616) (lf 123709622509721) (lf 3539279)) (node (lf 1237015) (lf 1532082) (lf 1892455) (lf 16912613392)) (node (lf 87971601760398) (lf 15638143177) (lf 1085497268139327664) (lf 12483584058)) (node (lf 8486322021408760414342) (lf 132505178595473) (lf 3252619) (lf 119859250413626))) (node (node (node (lf 96216999387275) (lf 136354475212896) (lf 96216999387275) (lf 96216999387275)) (lf 8929061900174174208146) (lf 1810525) (lf 3342691)) (node (lf 100615985488019) (lf 1630403) (lf 66528037642313) (lf 128653061865496)) (node (lf 123705863954589) (lf 129206509461643) (lf 134706483601589) (lf 15436374118)) (node (lf 129204361732267) (lf 133605361377491) (lf 3522833) (lf 15369502784)))) (node (node (node (node (lf 1597575) (lf 15705071722) (lf 1597575) (lf 1597575)) (lf 1360113478899384334) (lf 16443416725) (lf 3457327)) (node (node (lf 82209907429036952849072136) (lf 136355146301546) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737953558553) (lf 9298167940976811344028) (lf 3342711)) (node (lf 119309428007063) (lf 1026937276964864194) (lf 129758144512202) (lf 16107405424)) (node (lf 1466531) (lf 1504246261309063182) (lf 13872496542763149099064) (lf 15369355310))) (node (node (node (lf 11208351879) (lf 131955220676686) (lf 11208351879) (lf 11208351879)) (lf 132503030849709) (lf 66526963769431) (lf 3293509)) (node (lf 14161436819) (lf 106115288604825) (lf 106994141352965631956762658) (lf 105562780467216)) (node (lf 10738704532) (lf 1646665) (lf 9298240007368016167084) (lf 15369224222)) (node (lf 100617059377319) (lf 53331750395921) (lf 2072769) (lf 15369420854))) (node (node (node (lf 13624270987) (lf 15369715802) (lf 13624270987) (lf 13624270987)) (lf 102816619602099) (lf 136903762026649) (lf 3391835)) (node (lf 47830836387863) (lf 2588730) (lf 128108608643271) (lf 95667712540696)) (node (lf 35736342749209) (lf 1663051) (lf 134706483585203) (lf 1335363)) (node (lf 11342766217) (lf 132505178546321) (lf 3350935) (lf 126456320278586))) (node (node (node (lf 113809185431687) (lf 15705350250) (lf 113809185431687) (lf 113809185431687)) (lf 12416622741) (lf 123709890978005) (lf 3342697)) (node (lf 118208171532423) (lf 598083) (lf 132506789404841) (lf 16912678936)) (node (lf 106113677910161) (lf 8634058123378647646346) (lf 991347) (lf 16241279011)) (node (lf 102816082649227) (lf 8043744303020015894674) (lf 3277083) (lf 133053792796736)))) (node (node (node (node (lf 1335443) (lf 16241942642) (lf 1335443) (lf 1335443)) (lf 96218744414351) (lf 5839052823) (lf 3244349)) (node (node (lf 792721505079378056) (lf 16913399920) (lf 792721505079378056) (lf 792721505079378056)) (lf 1405189058262908952) (lf 1843297) (lf 3539321)) (node (lf 6789122479188201341064) (lf 127007486189767) (lf 129207784521898) (lf 10603487262)) (node (lf 1417379) (lf 114363102478534) (lf 16712016089) (lf 133052584837166))) (node (node (node (lf 13356032135) (lf 119861129461846) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 66526963769417) (lf 3342663)) (node (lf 99516339626131) (lf 9150449853405433594024) (lf 8929278099347788546210) (lf 117657408552976)) (node (lf 14765236372) (lf 5973286921) (lf 1657386792527921232) (lf 133051511095326)) (node (lf 127005875314855) (lf 123709085573325) (lf 1974497) (lf 133053121708086))) (node (node (node (lf 1171471) (lf 133055537627226) (lf 1171471) (lf 1171471)) (lf 133603213615283) (lf 6241869899) (lf 3375457)) (node (lf 100615582834835) (lf 12953526433) (lf 127558852821190) (lf 10201096216)) (node (lf 53330676293663) (lf 120410416455883) (lf 134156727763122) (lf 14362001443)) (node (lf 12416524425) (lf 8855446076609772716176) (lf 3547567) (lf 136351925076026))) (node (node (node (lf 96217938911371) (lf 16242221170) (lf 96217938911371) (lf 96217938911371)) (lf 3825655847) (lf 139103053766869) (lf 3539307)) (node (lf 7895918115861830975622) (lf 696393) (lf 136904835670185) (lf 12215091254)) (node (lf 123705863938201) (lf 6241755211) (lf 942183) (lf 2064419)) (node (lf 6862972516324592599178) (lf 1744981) (lf 3490079) (lf 13826023502)))) (node (node (node (node (lf 2617319431) (lf 2064579) (lf 2617319431) (lf 2617319431)) (lf 96218677297294) (lf 119311441649815) (lf 3473729)) (node (lf 1204243) (lf 106115288719529) (lf 1585320401323032608) (lf 3383707)) (node (lf 7969822190145161576584) (lf 127007083520135) (lf 1639371844329701452) (lf 102265185058846)) (node (lf 1876137) (lf 113813011087502) (lf 1121530463204868280) (lf 105565330604086))) (node (node (node (lf 110510650499207) (lf 126458199326806) (lf 110510650499207) (lf 110510650499207)) (lf 132504104607917) (lf 136903762043093) (lf 3359055)) (node (lf 117110136316053) (lf 1531963) (lf 1876195) (lf 128652524994576)) (node (lf 87971601760398) (lf 13490512009) (lf 132507057856689) (lf 11678277678)) (node (lf 127005338427527) (lf 132505178595529) (lf 3162371) (lf 12482797626))) (node (node (node (lf 43433863553039) (lf 126458870415456) (lf 43433863553039) (lf 43433863553039)) (lf 133602945163411) (lf 120960977617098) (lf 3514795)) (node (lf 118208171548823) (lf 581699) (lf 127008761233574) (lf 119856968712216)) (node (lf 53330676293649) (lf 120410282221707) (lf 136905641320661) (lf 15033720928)) (node (lf 1400875) (lf 133605092925651) (lf 3293453) (lf 113262583201856))) (node (node (node (lf 113810124955783) (lf 2064613) (lf 113810124955783) (lf 113810124955783)) (lf 101717107859607) (lf 139103053766813) (lf 3375473)) (node (lf 48929945346057) (lf 1679555) (lf 1925227) (lf 1597596)) (node (lf 8265006124671624741008) (lf 14832738507) (lf 843831) (lf 105564793733166)) (node (lf 8633913991695749628042) (lf 14564368595) (lf 3227941) (lf 14631329882))))) (node (node (node (node (node (lf 1138823) (lf 15435874371) (lf 1138823) (lf 1138823)) (lf 1433647) (lf 16443449557) (lf 3326247)) (node (node (lf 7600842263877932630150) (lf 16913317990) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 101167352037526) (lf 139103053652125) (lf 3539313)) (node (lf 119307280507029) (lf 1745101) (lf 1630361895557480490) (lf 1876124)) (node (lf 811043) (lf 1062970472298815690) (lf 8121032761) (lf 119858445107246))) (node (node (node (lf 10134560903) (lf 15369617486) (lf 10134560903) (lf 10134560903)) (lf 62126769446929) (lf 118761685827734) (lf 3195205)) (node (lf 14161191059) (lf 136901614297241) (lf 15101206689) (lf 95667175669776)) (node (lf 6107389971) (lf 7896134315035445444742) (lf 139104127639725) (lf 117658348077086)) (node (lf 1368103) (lf 53331750412305) (lf 2072825) (lf 119858981978166))) (node (node (node (lf 900812294652502150) (lf 16913186902) (lf 900812294652502150) (lf 900812294652502150)) (lf 8855301943827497320592) (lf 136903762043081) (lf 3342675)) (node (lf 17044108140563) (lf 1532074) (lf 7047274567) (lf 10470227992)) (node (lf 10671538318) (lf 14564270217) (lf 1990771) (lf 12886237248)) (node (lf 8486322024707295297670) (lf 123709085556881) (lf 3260675) (lf 123157785346106))) (node (node (node (lf 113809185431691) (lf 16913268832) (lf 113809185431691) (lf 113809185431691)) (lf 12416622771) (lf 53332555817045) (lf 3178857)) (node (lf 118208171532435) (lf 1663171) (lf 13282196222757368004680) (lf 131951596797976)) (node (lf 88521357598865) (lf 129207314768011) (lf 9150688575524852891828) (lf 15704809578)) (node (lf 102815948431499) (lf 120410953375891) (lf 3162391) (lf 126456722931776)))) (node (node (node (node (lf 1204363) (lf 16107044931) (lf 1204363) (lf 1204363)) (lf 1360112928808026126) (lf 1761367) (lf 3506479)) (node (node (lf 114909770817673) (lf 16913350762) (lf 114909770817673) (lf 114909770817673)) (lf 66524816023607) (lf 9298167940976811278492) (lf 3375481)) (node (lf 101715094446217) (lf 1630279) (lf 129758144512170) (lf 16241623154)) (node (lf 1859747) (lf 1504246261309030414) (lf 16712114409) (lf 126455514972206))) (node (node (node (lf 13355835527) (lf 133054732320846) (lf 13355835527) (lf 13355835527)) (lf 106114751783081) (lf 53332287348761) (lf 3342661)) (node (lf 945853788350218387) (lf 136902151184537) (lf 133606435250403) (lf 9664225296)) (node (lf 120957017759892) (lf 5973286983) (lf 9298226494919463764140) (lf 126454441230366)) (node (lf 96218610196615) (lf 62128917192777) (lf 2040049) (lf 126456051843126))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 100617462112403) (lf 136903761928345) (lf 3473755)) (node (lf 47830836371475) (lf 1581121) (lf 128108608643239) (lf 100065759117336)) (node (lf 53328528793625) (lf 58829979639883) (lf 133605898215603) (lf 1597603)) (node (lf 15637749927) (lf 8855446076609906966728) (lf 3449251) (lf 128655343566906))) (node (node (node (lf 96217938927759) (lf 16107044965) (lf 96217938927759) (lf 96217938927759)) (lf 16443187381) (lf 123709890977997) (lf 3359083)) (node (lf 118209782210711) (lf 630851) (lf 136904835915977) (lf 10604478494)) (node (lf 123705863954577) (lf 8634058124478159274122) (lf 991335) (lf 16241680498)) (node (lf 129205167055019) (lf 8929188018558074372242) (lf 3359007) (lf 136352327729216)))) (node (node (node (node (lf 1597587) (lf 16643981379) (lf 1597587) (lf 1597587)) (lf 96768768688294) (lf 12617969311018801217558) (lf 3350935)) (node (node (lf 936836693155233928) (lf 136355683172466) (lf 936836693155233928) (lf 936836693155233928)) (lf 106115288719541) (lf 53332555800657) (lf 3187075)) (node (lf 7969714099905612644488) (lf 113812943986823) (lf 1941613) (lf 10940039198)) (node (lf 1482915) (lf 936862535504150670) (lf 16712016057) (lf 136351119769646))) (node (node (node (lf 7305658333200028598407) (lf 123159664394326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607919) (lf 53332287234073) (lf 3162443)) (node (lf 117108525670547) (lf 9150449853405433594008) (lf 827491) (lf 119856431841296)) (node (lf 120957017759892) (lf 14027399367) (lf 1657386792527921200) (lf 136350046027806)) (node (lf 127004935774343) (lf 132505178595533) (lf 1974465) (lf 136351656640566))) (node (node (node (lf 43431850270727) (lf 136354072559706) (lf 43431850270727) (lf 43431850270727)) (lf 133602810945683) (lf 1558296054712647754) (lf 3440993)) (node (lf 118207768879251) (lf 12953460897) (lf 127558852821158) (lf 13087473688)) (node (lf 35736342700049) (lf 129206509478091) (lf 133605831098546) (lf 14362632278)) (node (lf 15637881001) (lf 1728595) (lf 3383707) (lf 16912957498))) (node (node (node (lf 113810124955787) (lf 16643981413) (lf 113810124955787) (lf 113810124955787)) (lf 3825655831) (lf 121510733455517) (lf 3244397)) (node (lf 7896026202252887867526) (lf 696397) (lf 9150666052579048063144) (lf 12483526714)) (node (lf 106113677893777) (lf 6241787981) (lf 942167) (lf 2064547)) (node (lf 8633913991695816810658) (lf 5704933397) (lf 3522847) (lf 14362001475)))) (node (node (node (node (lf 2617368583) (lf 117661569302606) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 118211661586583) (lf 3506497)) (node (lf 188435) (lf 106115288719513) (lf 1585320401054597152) (lf 83572547584016)) (node (lf 7969822190145161560200) (lf 127008023109831) (lf 139104396091627) (lf 105563719991326)) (node (lf 1482925) (lf 1712209) (lf 16980549869) (lf 12214362166))) (node (node (node (lf 92919001391241) (lf 128657222615126) (lf 92919001391241) (lf 92919001391241)) (lf 106114751733905) (lf 119311441764505) (lf 3408207)) (node (lf 117110136348821) (lf 483371) (lf 1908965) (lf 131951059927056)) (node (lf 87971601760398) (lf 14564335817) (lf 16175177905) (lf 12214255651)) (node (lf 127005875298439) (lf 114912858284177) (lf 3187075) (lf 13087752250))) (node (node (node (lf 25840603750407) (lf 128657893703776) (lf 25840603750407) (lf 25840603750407)) (lf 133603213598867) (lf 14765744338) (lf 3539297)) (node (lf 100615582834823) (lf 614467) (lf 1908841) (lf 123155503644696)) (node (lf 88521357631641) (lf 129206375243915) (lf 136905641320629) (lf 1335397)) (node (lf 58827831894059) (lf 118211795902611) (lf 3326221) (lf 117660629778496))) (node (node (node (lf 113811198697607) (lf 128658296356966) (lf 113811198697607) (lf 113811198697607)) (lf 100617327796375) (lf 123709890928797) (lf 3441009)) (node (lf 84628054252200188107210772) (lf 1745091) (lf 59930565173291) (lf 13825704014)) (node (lf 8265006124671490523280) (lf 15906480331) (lf 712759) (lf 11677491246)) (node (lf 11879686315) (lf 14832804051) (lf 3309861) (lf 15033172035))))) (node (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (lf 1360113478899417126) (lf 16443482325) (lf 3359023)) (node (node (lf 7600842271574581174410) (lf 131957099724906) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 100617260679318) (lf 9298167940976811344076) (lf 3252619)) (node (lf 119307817394327) (lf 1876173) (lf 130307900137643) (lf 15436316774)) (node (lf 1368227) (lf 1695823) (lf 8120901689) (lf 123156980039726))) (node (node (node (lf 13355786375) (lf 126457662455886) (lf 13355786375) (lf 13355786375)) (lf 106114751783085) (lf 118211594469526) (lf 3227973)) (node (lf 12013723795) (lf 106115288703129) (lf 1013430876934635680) (lf 100065222246416)) (node (lf 155035032076306) (lf 8486430125394151096454) (lf 130307900154029) (lf 119857371365406)) (node (lf 56628540203047) (lf 62127843434513) (lf 2072817) (lf 123157516910646))) (node (node (node (lf 900812294652559497) (lf 123159932829786) (lf 900812294652559497) (lf 900812294652559497)) (lf 8855301943827497287824) (lf 119311441666201) (lf 3359063)) (node (lf 17044108140551) (lf 12550815914) (lf 7047274535) (lf 86871619387416)) (node (lf 1318945) (lf 15638012041) (lf 134706483716307) (lf 548899)) (node (lf 11879653543) (lf 132505178579089) (lf 3293443) (lf 12483076154))) (node (node (node (lf 87420906365063) (lf 15435874405) (lf 87420906365063) (lf 87420906365063)) (lf 12148170901) (lf 53332555817037) (lf 3211625)) (node (lf 118209782145171) (lf 1728707) (lf 136905372803303) (lf 133051108442136)) (node (lf 106113677910169) (lf 8043708269824413548682) (lf 9298262528114529304756) (lf 16107044899)) (node (lf 129205167038635) (lf 133605092909203) (lf 3424537) (lf 128655746220096)))) (node (node (node (node (lf 1335435) (lf 16107724912) (lf 1335435) (lf 1335435)) (lf 97318524510375) (lf 5973401671) (lf 3522863)) (node (node (lf 114910844559497) (lf 133057014022256) (lf 114910844559497) (lf 114910844559497)) (lf 66524279136281) (lf 9298154428528259072156) (lf 3424633)) (node (lf 119309428007061) (lf 98531217821732469624815622) (lf 1062978719843958954) (lf 16644276344)) (node (lf 19596607522) (lf 1504245711217672206) (lf 16712114393) (lf 128654538260526))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 66526426882073) (lf 3162439)) (node (lf 1220629) (lf 136901614182553) (lf 8634112179769926238370) (lf 13087408144)) (node (lf 120957017759892) (lf 4899528713) (lf 9298240007367613317292) (lf 128653464518686)) (node (lf 127005338443943) (lf 53331750363153) (lf 2040033) (lf 128655075131446))) (node (node (node (lf 111062084075659) (lf 128657491050586) (lf 111062084075659) (lf 111062084075659)) (lf 133602945179827) (lf 9150593986187708924056) (lf 3244381)) (node (lf 84023517546404981246148614) (lf 1441187618644951072) (lf 128108608413863) (lf 102264782405656)) (node (lf 35736342749201) (lf 12175256455500821782594) (lf 134156727894226) (lf 13825064995)) (node (lf 12416589993) (lf 8855446076609906966672) (lf 3482023) (lf 131953878499386))) (node (node (node (lf 113810124972175) (lf 16108003440) (lf 113810124972175) (lf 113810124972175)) (lf 16443154581) (lf 139103322218715) (lf 3391851)) (node (lf 118209782145159) (lf 696387) (lf 136904835915945) (lf 1335452)) (node (lf 88521223381137) (lf 1679437) (lf 991319) (lf 16643981347)) (node (lf 129204361715851) (lf 8929206032956583854226) (lf 3440927) (lf 16913006656)))) (node (node (node (node (lf 873787397950750854) (lf 16644595832) (lf 873787397950750854) (lf 873787397950750854)) (lf 96768768688270) (lf 119311441748167) (lf 3375425)) (node (node (lf 936845489248256136) (lf 16913416306) (lf 936845489248256136) (lf 936845489248256136)) (lf 101717107974297) (lf 1585320401323098192) (lf 3219847)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 62129722712141) (lf 95668115193886)) (node (lf 1417385) (lf 114363102478478) (lf 16711884985) (lf 16912859182))) (node (node (node (lf 1188989885655097350) (lf 14362124374) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 132503030849681) (lf 66526963769369) (lf 3293515)) (node (lf 99516339658901) (lf 9150449853405433495704) (lf 860261) (lf 123154966773776)) (node (lf 1302559) (lf 14564270279) (lf 1657386792527724592) (lf 16912728094)) (node (lf 100617059360903) (lf 114912858316945) (lf 1843393) (lf 16912924726))) (node (node (node (lf 25840603766799) (lf 16913219674) (lf 25840603766799) (lf 25840603766799)) (lf 102816619585683) (lf 121510733439179) (lf 3473761)) (node (lf 87421443301511) (lf 106115221553312) (lf 1044962122311188646) (lf 113259898847256)) (node (lf 53328528744465) (lf 113813212455051) (lf 2007157) (lf 14630469667)) (node (lf 15637749897) (lf 102158438002440724053245970) (lf 3211529) (lf 12885450816))) (node (node (node (lf 113811198697611) (lf 16644874360) (lf 113811198697611) (lf 113811198697611)) (lf 3691307031) (lf 139103053766861) (lf 3342701)) (node (lf 7896026205551422750854) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 12886179904)) (node (lf 106113677861009) (lf 7315628109) (lf 942135) (lf 100067235512366)) (node (lf 8633859947400709554314) (lf 6241853525) (lf 3178789) (lf 14362894422)))) (node (node (node (node (lf 4764852231) (lf 119860592590926) (lf 4764852231) (lf 4764852231)) (lf 35737416622097) (lf 118761685926086) (lf 3522881)) (node (lf 679955) (lf 136902151184567) (lf 15101305049) (lf 10470162448)) (node (lf 3959676947) (lf 118211393151111) (lf 132507057873101) (lf 10603749406)) (node (lf 1876141) (lf 53331750412365) (lf 16980549853) (lf 13087719478))) (node (node (node (lf 110511187435657) (lf 131955757547606) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607913) (lf 123709622509769) (lf 3457359)) (node (lf 954862087250813074) (lf 12550815914) (lf 1941733) (lf 133050571571216)) (node (lf 10738720918) (lf 15638077641) (lf 16175145169) (lf 12215148598)) (node (lf 6715398561535624495238) (lf 132506252353743) (lf 3195139) (lf 113262180548666))) (node (node (node (lf 43433863667727) (lf 131956428636256) (lf 43433863667727) (lf 43433863667727)) (lf 6863008549520194945170) (lf 14765744330) (lf 3195235)) (node (lf 118207768879239) (lf 680003) (lf 66528037642343) (lf 15369175064)) (node (lf 88521357631633) (lf 129207314800843) (lf 139104664576213) (lf 1876131)) (node (lf 102816082665643) (lf 133605361361107) (lf 3457297) (lf 119859653066816))) (node (node (node (lf 113811198828687) (lf 131956831289446) (lf 113811198828687) (lf 113811198828687)) (lf 101167352135846) (lf 123709890863261) (lf 3457393)) (node (lf 88520954929301) (lf 1679561) (lf 59930564976683) (lf 14362574934)) (node (lf 1335331) (lf 14832771277) (lf 13798705061769037660214) (lf 13087653934)) (node (lf 15906218155) (lf 16443416787) (lf 3326245) (lf 15033983072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1a44dc3e3083d 0x146244ec6b70446 0x8943bd489f8972 0x88435548a18446) (w 0xe22352c8a10d4a 0x15b443f48a18746 0x1694452c8911147 0xcf418548a78b4e)) (q (w 0xe6c1cc83551153 0xe6c19a83969157 0x22be2bc8842915b 0x10941f380df002d) (w 0xd541858311083e 0x1a9429c48b186c6 0x22d62bd87b49167 0x15c10448b79106))) (q (q (w 0x15b4396878d0d72 0x19ec2ea8607116e 0x229c45cc6a50a72 0x2242453c5ab0b4a) (w 0x1a6c2f648bb8b06 0x22f609187ca8bdb 0x137c45fc84d0e5a 0x229c45dc8bb116e)) (q (w 0x7c41cb839d076e 0x36c00b804903de 0x169c2d280e101aa 0x14440ed831f063a) (w 0x151c210859f08b2 0xc4418583550a16 0x10a42ce84c10abe 0x4cc1db817c914f)))) (q (q (q (w 0x3c405f83970282 0x22ea460c00d0092 0x230400b80e50586 0x216c26f88629177) (w 0x231621b86e09187 0x1a6c30b48c789be 0x230c463870e9193 0x217c21b86e4918f)) (q (w 0x4cc46348cb9122 0x144445d80e7017e 0x1f4a45dc8cb06aa 0x215439a88c78246) (w 0x233e2b686e0919b 0x218a468c8cd086e 0x2344469c85b0ada 0x2356024808091a3))) (q (q (w 0x234407381f1002d 0x23541cb839d1172 0x16a446581db0b56 0x5a45cc5a70b4a) (w 0x230607680e51182 0x22ec45c83b70709 0x144446085a70b4a 0x22e62d485ab06aa)) (q (w 0x187a45dc3b7072d 0x235e167861f8ba6 0x231644188c510b5 0x17cc16785d10c39) (w 0x22e40f688d091b3 0x108422c88a71182 0x144428585470a92 0xc4418f830b06aa))))) (q (q (q (q (w 0x16a42d284c1063a 0x157c2cf859d0b56 0x2332453c4290ac2 0x23142b688b98586) (w 0x5c01780eb09b6 0x151c28583631162 0x107c21283e70a96 0x130421488a71136)) (q (w 0x157c2ce85a90b4a 0x1adc11282ce914f 0xe6439483bd0296 0x1f12468c02901d6) (w 0x39439482c30246 0x211c18588d1002e 0x236e1b1835f06aa 0x107c46ec33d089d))) (q (q (w 0x169428583930a8e 0x237e2af859d0b52 0x236a349c5d30d25 0xa444688017014e) (w 0x13041aa830b06c6 0x238625684d291a3 0x217c2d284dd1186 0x5a461c5a70b52)) (q (w 0x107c212802907ce 0x238e19f83430732 0x1ac3c386a50411 0xf9c029801700fa) (w 0x234421284271156 0x16742d5850d03b6 0x175430385a710be 0x1a3c2e686190d1a)))) (q (q (q (w 0xa442ab88c30b16 0x16a443188a70dba 0xd8c260855f0b4a 0x236c213468d91be) (w 0x186434685470a92 0x237c2c5868f0b9a 0x155c26086dd0522 0x169c42f88a70abe)) (q (w 0x230c2d285a910c6 0xd5402485108d1b 0x35406f830b002e 0x107c21384471156) (w 0x2346223830a9187 0x151c28583551162 0x157c2ce84c11186 0x230e34d86069163))) (q (q (w 0x8242c584df0f19 0x17542e686070d1e 0xa4416786170c32 0x1a9445c88cf02b2) (w 0x1f4035807b114a 0x155c26088ab00a6 0x236e0a9849c919f 0x1a8426f82250a71)) (q (w 0x195433e88db0e5a 0x137c148858a8cab 0x213233ec72d0d8e 0xb0c2b688bd917a) (w 0x19542e6868f0cfa 0xe741de88a51172 0x109401280eb0692 0xf9c2a58017119e)))))) (q (q (q (q (q (w 0x16ac2d385a50aae 0x134c1af868d114e 0x157c1aa830b11c6 0x22c446f83630982) (w 0x17362ce850d03b6 0x22ac0538029002d 0x173420f84270aaa 0x237c1b1855f0982)) (q (w 0x17b432945cd9162 0x236c33ec1390cab 0x1b8439681590d1b 0x22d62b688b48d1f) (w 0x22d444185710f59 0xa400b80e7116b 0x151c20f84271156 0x237c1b185cd095a))) (q (q (w 0x157c2d284c11162 0x22ae06d81448b9b 0x22c643f83b10d71 0x22e639883b10d41) (w 0x63c31586510bf9 0x169445a48cf85ee 0x72414048df863a 0x68c00b80e7050e)) (q (w 0x702472c1e703e2 0xa040e481a303c6 0x48c39848e7850e 0x1a3c02b86b891d3) (w 0x23342b6878d0e5a 0x7bc1cb839d076e 0x230407380170092 0x239447380c301c2)))) (q (q (q (w 0x16ac2d485a511be 0x1674288831f063a 0xc2c1aa859f08b2 0x216a347c4c10622) (w 0x1a3c46948c18ada 0xd5428585470a92 0x173418e83110616 0x16a42d284c1114e)) (q (w 0x17362b0855f0b3a 0x1a3e0c4818d0a19 0xac0df825b002d 0xcfc0d1839903c6) (w 0xc4c26d84d3039a 0x23362b6883b114f 0x14342d288430ac2 0xc2c34785cd06c6))) (q (q (w 0x157c2ce850b06aa 0x1a4c2c548df8982 0xa0410682890c1e 0x78c0298783037e) (w 0x137419f81a30732 0x136c26981a5039a 0x76c2ab84c10626 0x162e2b6883a8aaf)) (q (w 0xfac00380a90aae 0x210c2b088df0aaa 0xd54185850d0b4a 0x142c1af84c10abe) (w 0x155e2ce868f0b9a 0xb3c349c8c90c0d 0x1e0c464c221041a 0x78c02981470512))))) (q (q (q (q (w 0x68c1cc81150232 0x6940e6833f068e 0x20ec18984db09a6 0xfac05280a90ada) (w 0x20fc2d288430ac2 0xc2c28681db0b4e 0xd7c260855f06aa 0x167434785cd0a16)) (q (w 0x237c466855491bf 0x155c21484370db2 0x14341b183550616 0x15842af84c10a16) (w 0x16a441a85a51086 0x155e2ce868f0b9a 0x162a466c35f08b1 0x17344218557095a))) (q (q (w 0x155e2ce868f0b4a 0x162e17282e90a15 0x13e22abc59d0aae 0x134c1c981b3067e) (w 0x15b443e831d09b6 0x169444585a70982 0x237e0e684f88b9b 0x222c2e685710f5d)) (q (w 0x17362ab883d0b4a 0xe62472c3e308b1 0x12c00b48e78052 0xde445448eb8052) (w 0x23ac477c39911db 0x23c620f8427014e 0xc74479c56d10f9 0x157c260855511e2)))) (q (q (q (w 0x1694445880b0eca 0x23c62e68557107a 0xc7c1858357002d 0x136c47948f58622) (w 0xde400b83990056 0x23de405876506ae 0x23ca47cc69b0cf5 0x12c1cc833f09a6)) (q (w 0x23d447b836b0616 0x173447883e307ce 0x202c3b2855f0982 0x155c41e85a51116) (w 0x117417f836a8b9b 0x12c47580d5089e 0x109c20f88ed0732 0x1cbc0ad868c91d7))) (q (q (w 0x113c1db80db0d76 0x14c1ce833d0616 0x30c475839b0726 0xc7420f84270852) (w 0x20f42e684af0a8e 0x155c3b2880b10ba 0x167c2d485a50982 0xef418545578abe)) (q (w 0x17f40c745cd876e 0x34c12d82808bfb 0x1d9605881348d1b 0x96c2aa84d1050d) (w 0x23ae1ab830a9017 0x1694478c56f1115 0xd8422f48f38aae 0xe6c456832891eb))))))) (q (q (q (q (q (q (w 0x14442858049095a 0x22da47bc00506c6 0x142c2a482870ade 0xcc018830b06aa) (w 0x16942608321062a 0x103447b80170abe 0x17d218ac59d0d1e 0x1a1c33a45f58ba6)) (q (w 0x146617b85190c4e 0x1786341865b0bc1 0x17ec2e186130595 0x7b410d42cb831e) (w 0x184e0ed82c48b87 0x169445bc5791105 0x96414048fb8aae 0x11642a3850a91fb))) (q (q (w 0x23fe2cf859d06be 0xb02480c8c30cf5 0x15bc47d490384b2 0x229c27c48fb8aae) (w 0x136c2868555039a 0xfac47d84ad09a6 0x169c2d284c1062a 0x23fc34785610abe)) (q (w 0x155c20688f311ee 0x88416743158b3a 0x23fe1d8870a91f7 0x15bc44888c90f29) (w 0xa2415c8115028e 0x78c02981bf0502 0x2a405281a30732 0xcfc1a38343034a)))) (q (q (q (w 0x134c26d8555039a 0xd541858313114e 0x169426084ad0a16 0x15842af85ab0b4e) (w 0x167420688f70d1e 0x220a347c1db000e 0x1a3e34785a50ade 0x17c2453c25d0585)) (q (w 0x1a3a464c60b0d02 0x15b43e9468f8af2 0x15bc45b48f78f96 0x24162b78890916f) (w 0x22da483c56f10c5 0x48c39448b78b4a 0x1cb2485c8471213 0x48c39a490d8246))) (q (q (w 0x23a64748850921f 0x1a3c28684ad116d 0x23cc2ce8557062a 0xc562ce88f30b16) (w 0x16942abc56f0fd9 0x12722c5c5ab062a 0x1f92347c3b102ae 0x238c26988b78ada)) (q (w 0xc2c2c587dd0622 0x1304285836306aa 0x1fb43ec855f0b3a 0xc543f387450b4a) (w 0x12b445b458b8b56 0xc543f387ed0b16 0x109218ac5ab0b4a 0x15bc41d458b81be))))) (q (q (q (q (w 0x22bc44148e38ada 0x15bc3c148af91c6 0x15f43da48f38f2a 0x15c43d149118ade) (w 0xe6a489c9111086 0x137c45948ef91de 0x24560ee82089167 0x245e0a9814f0d6d)) (q (w 0xb3c24e85890a71 0x162630b86530cf6 0x5a48cc1bb09b1 0x51248dc18b04ba) (w 0x10142a7491d81da 0x15a248fc3db0842 0xcf4212492184da 0x99412f4923866a))) (q (q (w 0x249e23787ee924b 0x1352494c7df0fc2 0x15642a9492b8372 0x24be06d813e925b) (w 0x1e8a498c7170f06 0x24ce09f80d901b6 0x5a49ac07f0281 0x1e8249bc7f70eaa)) (q (w 0x5a49cc77700fe 0x1ddc3cf873f00e6 0x24f632d86589277 0x250624d893f8c3a) (w 0x190231fc6810c7d 0x250e30686418cb6 0x19224a2c20b071a 0x1d6400b46498d36)))) (q (q (q (w 0x206c00b47598ff6 0x1d1400b49478eea 0x1ffc00b47458fb2 0x1d0c00b475b8eb6) (w 0xee418547438f7a 0x252e18e83929293 0x117a4a4c46d1291 0x23424a6c47706a6)) (q (w 0x173c30548d1887a 0x253e30d820b0c17 0x25463ad80751041 0x17562ea86070415) (w 0x5a303c3b30615 0xb9c22c475f8ebe 0x1a6c323495385ca 0x21142b788988c8f))) (q (q (w 0x14e42e9868492ab 0x20bc2b887a092af 0x1f742be879a92b3 0x1e7c39f801692b7) (w 0x174e2e9860e8e7f 0x210a4aec1e1042d 0x257e3ee87a3051a 0xa1a4b0c57d0f6d)) (q (w 0x11dc18549638372 0x1e8c21587b492cb 0x191c32949678f4e 0x17462e885f28c8f) (w 0x1e9c3f0828d10c5 0x241e48388348be7 0x1eda4b4c0750281 0x1fc10b496b8b52)))))) (q (q (q (q (q (w 0x20e43aa81a292db 0x188e31182f68eab 0x1dd643d87750345 0x25be3e0856f0fa5) (w 0x1c944b8c56f0e69 0x1c642b8873492e7 0x63c2e585fe92eb 0x17fe0ef82c48b97)) (q (w 0x4fa4bbc0730281 0x13042a8497981a2 0x230c329497b8976 0x10824bfc20b12fb) (w 0x1d43a2498187ca 0x61c0c582869307 0x261e0f68214930b 0x1f6a4c4c0730289))) (q (q (w 0xb9c21349839306 0x7b4288498b85c6 0x263e03f8144931b 0x26463f6856b0fd5) (w 0x264e3cd85710fd9 0x1e9c4cac57110c5 0x1f742ba87ea932f 0x266e2ac85509333)) (q (w 0x18ea4cec4ad0a19 0x2686329899f8d36 0x1a6432549a3871a 0x269627388928c97) (w 0x13624d3c63f0be1 0x2024d4c1af09d6 0x26ae1cc83930096 0x13a4d6c2e30651)))) (q (q (q (w 0xd8422c49af86f6 0x26c60dc84d888b3 0x1344d9c1b90435 0x1dc1cc83970652) (w 0xb8c17484da8653 0x236646c8138936b 0x5a4dbc1eb0589 0x5a4dcc73b0efe)) (q (w 0x5a4c2c98b130a 0x3023a8c7f30ea2 0x13042a749bb84ce 0x7ac10b49bd8976) (w 0x82c4648138937f 0x78c293850e9383 0xf7421049c386aa 0x7024e3c43d138b))) (q (q (w 0x15cc42041c1830e 0x95c14049c98af2 0xde41e949cb81a6 0x27361cc839b067a) (w 0x1e524e7c5cf0cfd 0x14ba4e8c7830856 0xf4a4e9c4bf0702 0x19b24eac301060a)) (q (w 0xc841cc466d8d36 0xadc0cc82b48d37 0xade10f82ce856b 0x14d24ebc94f059d) (w 0x12404949d99202 0x27760ae813e93b7 0x95c16149df81b6 0x1e940d3884c93c3))))) (q (q (q (q (w 0xb94173846093c7 0x14b625f852c93cb 0x16ea4f3c2650585 0x63c00185f70d2a) (w 0x17042df800293d3 0xa2e0c6310b7f 0x26b22ddc5bd0b76 0xc41cc45bd866a)) (q (w 0xe6c2de839693d7 0x27b60fe81f88b7b 0x1ba24f7c0a70585 0x1e52146c28b051a) (w 0xc2a4f8c7d303ba 0x2ac16149f38776 0x63425d84b093eb 0x27de03d81428963))) (q (q (w 0x144a4fcc35f0735 0x14324fdc0490096 0x23e431d49fd8a3a 0x19fc2e7861a8c77) (w 0x19fe06c813e8b9f 0x82247cc47312c9 0x11ec22e496593b2 0x27fe0e3821693b3)) (q (w 0x822337c6990cdd 0x1a5431a46999202 0x240623589488c6b 0x1af24a4c35f08c1) (w 0x884500c791043e 0x1a945004a03840a 0x28162d487ee9403 0x1092503c28f0fd9)))) (q (q (q (w 0xae2504c43f0622 0xf8c2304a0b84da 0x283e18e839a941b 0xc2a508c46d08bd) (w 0x100c1854a1388da 0xdfc4918421142b 0x28661888392942f 0x260e3ed807b1305)) (q (w 0x108250dc41d0289 0xdec22e4a1d866e 0x288650287e0943f 0x1092511c19d0491) (w 0xd141854a258872 0x10fc1854a27880a 0xc7c2134a298872 0xc2c201845c9457))) (q (q (w 0x28be0cb82b8945b 0x284a494c4931251 0x24a422f4a3188d6 0x65c12249298fbe) (w 0x11ec3f74245848e 0x128e2518140848f 0x1182519c3e308b9 0xee43034a3586ca)) (q (w 0x1a6634c85368c0f 0x183a51bc07f0735 0x7240e0460f92ae 0x28e614389578502) (w 0x5a51dc0e3027d 0x502364c6d50d92 0x64400b4a3d80c2 0x28fe12c82868323)))))))) (q (q (q (q (q (q (q (w 0x502520c0eb027d 0x12ba521c06102da 0xcdc19244af8976 0x122c182848c948b) (w 0x12361d8849c8917 0x1a0a523c0750279 0x964161465b8cb6 0x292e1f184209493)) (q (w 0x153a2c5c8d10b15 0xf7c22e8a4d880e 0x29460f882c4949f 0xe4a529c16912f1) (w 0x28742134a5586be 0x295e1bf8096943b 0x155250fca1f08c1 0xcd426c4a5984b2))) (q (q (w 0x268424b4a5b867e 0x11252ec3a30716 0x1eda52fc0270676 0x195424e4a618b4a) (w 0x21942d2886294c7 0x299e0af814094cb 0xb9418583d906cd 0x29ae18e842694d3)) (q (w 0x86a536c3150aa5 0xac4d549ff93fe 0x74c0214a6f8732 0x1de612c877894e3) (w 0x50a539c5230a15 0x196c32c4a7582ca 0x196e12c85508cb3 0xe2253bc55f0f2d)))) (q (q (q (w 0x135253cc49d1342 0x29f60d98a7b89d6 0xbda53bca770a9d 0x19c09d462d8c5a) (w 0x14bc0da8a7a8277 0xcc26a4a7b8346 0x14bc0cb84f694ff 0x9e42cd85ad0b4a)) (q (w 0x156c21d85530842 0x7c44814a81860a 0x2a162b6878c9507 0x2a063c58a810f2a) (w 0x512543c5a50f2d 0x15ec3c64a8980ea 0x2a3603a839a9517 0x1e5a545ca8b0eed))) (q (q (w 0x2a045454a8f8b56 0x2a2e2d487969503 0x15e43c14a918f0e 0x1e52540c78d1502) (w 0x51c09f4a938ada 0x2a5e0f8891a952b 0x108254cc16901e9 0x125a54dc41f0062)) (q (w 0x29da54ec5330cb2 0x2a065408a77895a 0x2a7e54d8327083d 0x702550c3a30a6d) (w 0x2a8e13f8281005e 0x2a9618585230f2d 0x2a063c5877f1502 0x2a4e3c68a871525))))) (q (q (q (q (w 0x9fa553c1cf0509 0x2a41404aa98536 0x2ab60d984d49557 0x93c2a84aaf89de) (w 0x189c17b4ab18aba 0x1dfc3c58aa48c4f 0x13540198324954b 0xc8426d4ab389a6)) (q (w 0x2a941ed88f2956b 0x136a540ca871502 0x14ca46fc4d311be 0xac1cc4aa589ba) (w 0x2ae62ac8796956f 0x113a55dc1cd09ed 0x2af620f842701c2 0x15a2315c62b05ed))) (q (q (w 0x2afe2a7855504d2 0x10340a381531261 0x2b062d387969263 0xf4a561c9a30939) (w 0x1341b34ac580de 0x9fa563c50d0a16 0xe7429c4ac9834a 0x2b3618e841e9597)) (q (w 0x1bc253bca771525 0xc8c00b80a30266 0x1e2c39d88df11e6 0x15542a78ab90efe) (w 0x29dc185837b1582 0x142c026877f0f16 0x2a04549899d095a 0x29de01982868e77)))) (q (q (q (w 0xb3a549c30d0719 0xd645084ab98516 0x12c617484b09423 0x12ba4ddc0a31375) (w 0x62c13144af831a 0x6fe0c381be84c7 0xfaa0e2c1870389 0x13042b243eb85ce)) (q (w 0x159e26085668acb 0xc92259c18d0965 0x62c130432585c6 0xfbe17383ee84c3) (w 0x7d20f9c18903e5 0x6240fc41f58312 0x7de0c481f683f3 0xfb21b3c2e506cd))) (q (q (w 0xb9c1f843ed85ce 0x70e0c381c287e3 0x97a193c2e3064d 0x1304490425f8316) (w 0x15a626085689243 0xdaa0fdc18903f5 0xb941b4436b85ca 0xdb6172836c86d3)) (q (w 0x13d2476c2e511d9 0x12f427b44f5897a 0x13e625e84f889ef 0x14a2297c4bf0a5d) (w 0x12fc2954529897e 0x24960c589248a57 0x289a500c2cd1401 0x6244f64a278982)))))) (q (q (q (q (q (w 0x29161718a4493db 0xd42187c2db061d 0xb741a7435185ba 0x139625b84e4869f) (w 0xf5a28dc4b90a35 0x6040d443d785be 0x6160c284aa8353 0x285a255c0d5138d)) (q (w 0x1d425149c79316 0xca60088328942f 0xa53dc00914f5 0x172400145c78b8e) (w 0xe2e280028b93 0x63a2e2c5f7031d 0x17ec0c745f78bf2 0x17e631282f6831f))) (q (q (w 0x15fa17bc62905ed 0x1a2c2bf45fb8d12 0x179e34885e68aff 0x178a2efc6810bbd) (w 0x18842f445e38c42 0x188634a862e8bd3 0x18022f2c6950bc9 0x1a5c32f46018d2a)) (q (w 0x17de34b85f68c4b 0x63a2fcc6970bf1 0x1a1c313418f8d0e 0xe33c80028c4f) (w 0x176217bc67905ed 0x19442ed45d98ca2 0x18a632886368bb7 0x18aa2e3c6510b8d)))) (q (q (q (w 0x18542ee462b8ca2 0x181630a86048bbb 0x5a2e4c6150b91 0x65400b4187830e) (w 0x6360c68016832b 0x5a0bfc17f002d 0x62c00b41898312 0x64e0c980168317)) (q (w 0x5a30ac74b002d 0x1c5400b462f8eba 0x19463b180168c6f 0x5a32fc76d002d) (w 0x1bbc00b46798ed2 0x1a1e3b880168d03 0x68a00bc6a3002d 0x3c0d140098012))) (q (q (w 0x4e00981a2801f 0x6120d1c74d0345 0x1d7a0c2c4b505c2 0xba425744b59006) (w 0x12ce25d84b2895f 0x5fa0c6c2e90319 0xb6430a417f8e92 0x18be400862e8c2b)) (q (w 0x18da0d1c8030345 0x201c32846378e42 0x197e409865e8ca3 0x1a0233cc80f0cf1) (w 0x205c34346818df6 0x5e35780168d0f 0x29ea194c0050651 0x6f412f4689897e))))) (q (q (q (q (w 0x62c19183ea8d17 0x9e449246918156 0x3c004818a8d2b 0x1a8e01480f48d2f) (w 0x1bbe00380a91471 0x287a38ac35b08bd 0xff4526474b87c6 0x15441ff85548e9b)) (q (w 0x1d7e025836a8ebb 0x237a3b1c3990726 0x38c0c64769861a 0x273c29b476d81d2) (w 0x200e1ea8a6a8ee3 0x7da526c0ab07d5 0x252c3c04a7b8092 0x26e2567c34b069a))) (q (q (w 0x2b4600780130012 0x512569c1a509b1 0x38c1404ad580a6 0x19bc2804ad784b6) (w 0x39c07789b895b3 0x2b76191842695b7 0x18f256fc3df08b9 0x18fc1c74ad995b2)) (q (w 0x2b8e0ff852e95c3 0x30c2124ae58a26 0x2ba6015818695cf 0x117a575c62b0cd1) (w 0xf6422e4aed86be 0x2bc61ea842095df 0x2bce16785cf0a71 0x4b2377c0ab0ddd)))) (q (q (q (w 0xb42134af5820a 0x118c09886f095ef 0xc3c17983d695f3 0x27c2e486330c8a) (w 0xbce4508455003e 0x2b4257dc51b0a01 0xd3422a4ad18f16 0xc3a57fc3d515fb)) (q (w 0xe2c4508b01803e 0x7c2e04b038746 0x2c1606d84208b83 0x2c1e24184850615) (w 0xf54285834b08a9 0x1722584c73b095a 0x18ce00f8633013e 0x297458188a108aa))) (q (q (w 0x2a743c784e3069a 0x1ce43be85151502 0x172c33b4b0b8746 0x2c0c0c28ad8961b) (w 0x17e431586310cc2 0xe243188b0095b3 0x10cc24a85f90716 0x2c3e49886ca9607)) (q (w 0x5bc3bd86a50b11 0x10dc37886cb02e2 0x107a588c147093a 0x228422a830d07aa) (w 0x2c562b587949627 0x109420f80a907dd 0xc5c27484d2962f 0x2c3e0ac8b0e9633))))))) (q (q (q (q (q (q (w 0x134a58dcac10f21 0x2c7e2568b1d862e 0x1e3a590c2ff158d 0xe245848b23869a) (w 0x1454212830d062e 0x1e343bb853301c2 0x273c2b685710b06 0x194c32b899f0c92)) (q (w 0x2a3c3bd4b258852 0xe8c592849b1262 0x2c543c989d10f22 0x24c63ca84370d96) (w 0x1092547c4ad1631 0x2a3c5404b2581b6 0xc8c0de84da964f 0x1cec1ae83e71372))) (q (q (w 0x12b4547850b158e 0x2c041c44b298efe 0x2b044984b018716 0x22843198b009263) (w 0x1e3c1a68a5d08aa 0xcac18b84dd11c2 0x1df428a8b0b153a 0x18ce3c683a30e72)) (q (w 0x1dfc2568b211611 0xbcc52e4a9d88a2 0x18cc54e878f069a 0x194c3c6899f0c92) (w 0x125c2b688f30ade 0xe1c39c877d0746 0x24c458a87930f2a 0x18ce587877a85e7)))) (q (q (q (w 0x2afa179c2f31635 0x2c9c5944739895a 0x2a76256850a9263 0x2c0c1a5834d0f1e) (w 0x119c3be87890f1a 0x2c0a584c42b08ca 0x14cc33d899f08a6 0x1e2424a842b0a2a)) (q (w 0x114e23284670efa 0x2be2585c4630261 0x18fc4cf86571622 0x12543c884531612) (w 0x19bc57d44538f26 0x1e3c1a68b030c7a 0x1ddc22985311262 0x15c42c1878d030a))) (q (q (w 0x18ac33a86610ada 0x2744219842b0c4e 0x1e541c3877d0f12 0x119c58a879308a2) (w 0x2a02219c2f308ca 0x2c041a6878f163e 0x137427185f90c62 0x1df43c485150a66)) (q (w 0x2282229c78d081a 0x2b1c1a582ff0ed2 0x12561c384ad0a16 0x2c8a319c5ab0c65) (w 0x1e342298b01092a 0x11443ca878b0efe 0x18c43c883a3081a 0x114e3be87890bf2))))) (q (q (q (q (w 0x198649e86330939 0x1da62af83db0a9d 0x1362498c0e10849 0x19ec5524af9862e) (w 0x2c043c7899f11c2 0xe8c3c6879315b2 0x1df43c485f90c62 0x2bee2b08550954b)) (q (w 0x13c45688b03849e 0x1e3c25688e10a4a 0xcac18b8aa5069a 0x2a9628a878d0f26) (w 0x138c29986610d05 0x2a043c7834d15b2 0x1df43c48515154a 0x11942338b150f26))) (q (q (w 0x15b421982f30f2e 0x15c43bb856f11e6 0x2b043c883a30f2a 0x267c4e7845289c7) (w 0x18cc24e86530cae 0x114e3c883a30656 0x157c299c5471579 0x29e418688df0b46)) (q (w 0x267c24a878f069a 0x114c319849d0ca6 0x2b043c883a309c6 0x15c4479878d0eee) (w 0x11943cb84330ada 0x1e4c179846308ce 0x1e2c3bf8451162a 0x11a2179c4930f2a)))) (q (q (q (w 0x142a219c6270c9e 0x2b72229c51f06b2 0xddc28c446981de 0x138e1868424892b) (w 0x14061bb83730a01 0x19aa28cc47b0de1 0xc5c20f46278b96 0x198649f84988c9f)) (q (w 0x107a335c8f908b9 0x1cec18b88e10686 0x1e5c28c845c8d07 0x23cc2b5879307c6) (w 0xbce17987850f2a 0x117a28cc47b0261 0x9a42b2473b86ca 0x2a964dd81188f13))) (q (q (w 0x1352568c24b0585 0x153a56cc4db0672 0x134162459f8b3e 0x2a741bd8ac695bb) (w 0xc8c2124b09895a 0x2c4618c8424961f 0x2c6e2b082530aa1 0xfaa58fc30d09a5)) (q (w 0x14ba590c367001a 0x2c8e289850b03ce 0x2c5a593c1e70589 0x2a42594c301062e) (w 0xda422f42f385e6 0x2cae12c827e9523 0x2cb623c84750615 0x142c289838315c5)))))) (q (q (q (q (q (w 0x2cbe0758b0e95c7 0xbce3cb85a505e5 0x6fa575caeb09c9 0x2cc626a84d30066) (w 0xa1c142826504c5 0x2cd607481bd1667 0x109259bc0ed027d 0x2a4a59cc317088a)) (q (w 0x2a4e0a2842500a6 0x142a476c3fb11d9 0x10ec1854b3b8a3e 0x13b42694b3d888a) (w 0x2c762768b1c967f 0x2aca5a0c0ef161d 0xc2a5a1c4d3066e 0x22a2226c44d0896))) (q (q (w 0xc2a454c40306fe 0x3ec09c4b458a46 0xd6453940fb8116 0x2d1e12b828694e7) (w 0xa125a4c03d0235 0x51c0984b4b899a 0x2d2e2cc8b4a969b 0x14125a7c3e90aa9)) (q (w 0x19245894b51857a 0x24f43384b13933e 0x2d4e1bf830a8ce3 0x2d562ae82530aa5) (w 0x29362a78a4d0aa1 0x2c725abc2591545 0x1bc5334b59895a 0x2d6e571845e94cf)))) (q (q (q (w 0x23325aec31d09a5 0xd5418548cd87f6 0x2d860ff81f296bf 0x239e18f88e70849) (w 0x2d8e03580651371 0x14da5b2c35f16b5 0x2cb422f4b678cb2 0xc041888b1696d3)) (q (w 0x2db6024839696d7 0x23325b7c3630a26 0xd5459d48cd8806 0x2dbc47389b89677) (w 0x1e4c5438b149373 0x2dc61808488962b 0xe5a467c3a9119d 0xac0df4b738696))) (q (q (w 0xc2c1aa8a9c96eb 0x1dfc5ac87691502 0xc2a540c4ad0f16 0xdec50a4b59929a) (w 0x2a1e543879496ef 0x1e0456d83611419 0xd0c4dc4b7985e6 0x238446f83e7067e)) (q (w 0xc743c584ad0d06 0x115456d88028d07 0x252c1cc8acf0096 0x1de42a94803863a) (w 0x2af438b855f0246 0x2b34535833d01da 0x16145654779863a 0xe6c5b186a5059e))))) (q (q (q (q (w 0x16ac319834b0ef6 0x1de41ea83e708aa 0x187c32489cf1006 0x1e1c32e86530cae) (w 0x1e0418e8b150b02 0x200e2b8877705e6 0x1e1c40186330931 0x200e2b887768c67)) (q (w 0x1e141f18a6b16f2 0x1e44341878f0c66 0x2c543cb8a870b02 0xc2a319c2f30f02) (w 0x23ca3c7c8f915be 0x2a1454385810c66 0xd8c1cb4633950e 0xf9c07384209373))) (q (q (w 0x2b3e2ad854e9597 0xc744984adb87b6 0x15c43c6877715bf 0x1b2e21b86cb0ada) (w 0x1e04214858113a2 0xd5445d478d85e6 0x18cc3c68a869177 0xd541c946338f0e)) (q (w 0xed61da89f28f1b 0x2746566854716b9 0x10824f9c3bb1431 0x235c32e4a1987ce) (w 0x252c3af839891af 0x974164475f863a 0x18ce5608632950f 0x116a560c4e716b9)))) (q (q (q (w 0x2ad25bcc4270722 0xfa422e4b7b837a 0x6f419084d896fb 0x2e061de86a496ff) (w 0x2b325c1c3fb07dd 0x2e1618e84250152 0x237a5c3c16f025d 0x2cfa5c4c4d30686)) (q (w 0xe041854b3f8626 0x1a0e54086829717 0x168c1c0837d1295 0xc2c5c085369503) (w 0x1de42d183db0a2a 0xe7424e8657139e 0x1e2c3bf8a810ebe 0x1e1c319878508c6))) (q (q (w 0x1a0c3c885a50b56 0x169c1798781162a 0x14cc46f47798f2e 0xcf419f89d08a67) (w 0x157c29982ff0ebe 0xc742d2878b0ef2 0x1e5c58a85a70d06 0x1e5440182f30f02)) (q (w 0x1b2a299c7970b4a 0xbcc3c085330852 0x1e5c2d287950f0e 0x2a143cb85a511e6) (w 0xbce3cb85a50f2a 0x2c5431984631465 0x169447942f385e6 0x14e2179c79705e6))))))))) (q (q (q (q (q (q (q (q (w 0xec424685338cb2 0x1a0e05c812e8cb3 0xc74365c8d11649 0x1bc40a38b0a8ef3) (w 0x4d2179c2f30c66 0x51c09a40b5816a 0x1dfe48d82c28c67 0xbca3c0c311083d)) (q (w 0x2d9c24642f39516 0x14cc24e47858762 0x1e2e06c81428f0f 0x13e23c8c06f0285) (w 0x14e2401c34303a2 0x12b446f48f389ba 0x15a40ce852e93a3 0x2a40c34a818b3a))) (q (q (w 0x3ac0a24a85805e 0x2c5618f84249517 0x2c9626f84d90f59 0x195c4e7853909ba) (w 0x1e9c3da8967093a 0x344030873e96cf 0x1a9c38c86cd0282 0x51c0ad815302b2)) (q (w 0x2e362d387b69703 0x57c3794b8f8f62 0x28325c9c6a71723 0x24ec10b4add95ba) (w 0x2e5610e82210eee 0x2984489831d1169 0x235c24e4b978736 0x1d7c366839d0522)))) (q (q (q (w 0x1ed448988b50ef2 0x1de63d5879f14c2 0x22d435383c30ebd 0x1ddc2d6821f1226) (w 0x8745ca82170f62 0xd5c1b083630ef2 0x1d45cb873f009a 0x29843da475f8e7e)) (q (w 0xb3c29c85850ef3 0x1a9c5c8814091af 0x235c5ca82250092 0x197432b861f139e) (w 0x1e8439f83a3093a 0x2e0409f475f8ebe 0x1a9c38c814100ce 0x235e0a3815b02a6))) (q (q (w 0x1eda5c0ca611221 0x2e5e3cd8b958b56 0x10925ccc96b0f4d 0x16d43cd4b9b8886) (w 0x2e76111821f0f62 0x1ed25cfc163027d 0x8c4f44ba18522 0x230c4cf820b071a)) (q (w 0x1e743d083a30b12 0x8e11087a90e7a 0x178c045801b13d1 0x1234461865d0416) (w 0x1a9c1d882210b12 0x1e6c46b802300de 0x169c2d587b50f62 0x1cf43ce87b70b4a))))) (q (q (q (q (w 0x8e04d80530f52 0x2e1404dc5730f59 0x340038205010a 0x10a421083e70f66) (w 0x8c5c087a301ca 0x1e8c072813f1722 0x1b32011cb991702 0x10dc5498b9181b6)) (q (w 0x16243af899f0852 0x16942d387b50f62 0x2e043d188d70f6e 0x1d43d083a5173a) (w 0x184353896b0f4e 0x8e5cb80230e7e 0x113c29c83431649 0x16d40b387b50f62))) (q (q (w 0x22cc18748d78b62 0x17143da87b10c42 0x235c3db85a50b4e 0x273c045838d065e) (w 0x194c32b85e3133e 0x4fc0a3849d0cba 0x81402987a90e7a 0xfec214802b0032)) (q (w 0x1e8c0148427084a 0x1e841d2802d1702 0x2e744b587a700f6 0x8e01180670d4e) (w 0x109c214830d1585 0x15ac3bc430f8842 0x2a5418783e70f66 0x24e403686a7074a)))) (q (q (q (w 0x1e449d80e500a6 0x2e043d180230eee 0x10dc5c840239732 0xcbe24987b512ce) (w 0xdaa310c4ad0a25 0x23ba39ec39b076e 0x28ac18f842507f6 0xbc5308b668ef3)) (q (w 0x1e6c11284930062 0x5040a383b1172a 0x2e3c011814501d6 0x2e6401181411726) (w 0x235e2d289128f53 0x1edc011814501ca 0xcbc3af87b09273 0x51c0a285a50b4e))) (q (q (w 0x2e543cd80230282 0x24e44b587a70f52 0x1dc1cb40238f6e 0x1ea608f85c88ebf) (w 0xc2a090c1210b8d 0x1cfa49cc47f08fa 0x24ee3d58013001e 0x29aa4b3c1230f31)) (q (w 0x2449d4b2587ce 0x10141fd854e9277 0x2e06034821896cf 0x2d9a5c7c1ed0589) (w 0x4cc0be4b91895a 0x2e5606881449727 0xe6a29fc53f09a5 0xfec1f54b9780ee)))))) (q (q (q (q (q (w 0x27fc0e1821a9733 0x2e8e1af8a0c973b 0x86a509c4031425 0x13524f6c21913da) (w 0x58c0a04ba5835e 0x2ea61bc836a974f 0x2eae286837d06cd 0x24ea5d6c9a10715)) (q (w 0x19439f493b8f56 0x12b45724baf80d6 0xd0c1854ae5953a 0x2d0e2568b911686) (w 0x2ec6129855d0aa1 0xc2a5d9c1af0429 0x25364a68bb58626 0x2ede14285970849))) (q (q (w 0x1b725dcc41d08c1 0x17ce14585f30892 0x2eee18f806b0731 0x2bba5dec5a70e6d) (w 0x22a422d4aef91f2 0xe4a5dfc3610726 0x2a142124bc18776 0x169c4324bc3883e)) (q (w 0x29c014818a978b 0x183e307820a978f 0x10925e4c0e50289 0x29c0c54bcb9706) (w 0x117c1fe8b52979b 0x2f3e19a8b5388c2 0x97a5e8c19703f1 0x2f4e2aa854f04d2)))) (q (q (q (w 0x28dc5d4cba90731 0xe64476842497ab 0x2f5e072813e91db 0x10845ecc337064d) (w 0x2f761f28bdb884e 0x15525efc3e30aa9 0x2f861f1854f04d2 0xf8c5f0825f0aa9)) (q (w 0x2f96088844e97c7 0x2d42545c0791515 0x287c5164b518696 0x2f9e0dc8284945b) (w 0x2fa60c481870435 0x2fae17182e5146d 0x28da11ac23502f9 0x72402681c3063a))) (q (q (w 0x70e03f8219042e 0xe5c18e804d1739 0x7340df4bed8732 0x1b6a5f7c4d309b6) (w 0x17cc3d34bf182b2 0x28ac1fd84248be7 0x2d842854bf3863e 0xd0c26c4b618a26)) (q (w 0x1b6407286c897eb 0x2fe618e84da97ef 0x2f3e1cd8bcf072d 0x296a5fdc3170615) (w 0xc745f74bfd834a 0x724131828097ff 0x300659981c10332 0xf4a601c2230d51))))) (q (q (q (q (w 0x2d744344c0586fe 0x2ae2603c4bb097a 0x23b45354c098442 0xe5a476c31d141e) (w 0xd2c2824c0b86ae 0x303e18e84d8981b 0x30461a183390849 0x166a023c08d008d)) (q (w 0xb45ec408d89ee 0x2cca27bc4270842 0x138a5eccc010056 0x12416244e38852) (w 0xac01684da9827 0x108418b8a2c982b 0x1092516c98b084e 0x11ec22f4c17862e))) (q (q (w 0x3a407189369833 0x307601884da9837 0x117a60fc361179d 0x308623083ed07fa) (w 0x308e002800d01e9 0x2f32612cc1b0289 0x309e142827f01d2 0x154a614c3fd07d9)) (q (w 0x2fc0994c2b8152 0x30be27384d4985b 0x1a6a618c5a910ad 0xc4c5fa4c3380f6) (w 0x14341be8512986b 0x25961108964986f 0x30e602d805f0d41 0x30e439180570d61)))) (q (q (q (w 0x30ee1d385389873 0xe8c5d6cbad0939 0x1c740a886aa987b 0x32446c4c3f8fc2) (w 0x1486290850c9883 0x166a621c3a30715 0x1c72622c33d067e 0x197a623c7db00be)) (q (w 0x3126439800f0012 0x312e11682270d2d 0x1f2400780090e85 0x6240c38214989b) (w 0x313e0d1800f0012 0x31460c4818b0591 0xb12626c0131899 0x4c6274c5383ca))) (q (q (w 0x240078636989f 0x7f41624c558e56 0x1cac0098c5498af 0x3c009874498ab) (w 0x248262cc7e30012 0x1d1262dc5510eba 0x50a62ec07300f2 0x1bda62fcb050222)) (q (w 0xc8401a4c6182ba 0x319656c832498c7 0x1352633c4ad09b5 0x72410a4c69895a) (w 0xff41f54c6b839e 0x287c03f836898db 0x78c4f64c6f88c2 0x84c15f4c718436))))))) (q (q (q (q (q (q (w 0x31d6292850c98e7 0x31de1d283b11055 0x317a63cc46909ed 0x110415c4c5f81b2) (w 0x6e40424c7b82fa 0x10dc36d4c7d89ee 0x16a43ea4c7f90aa 0xc2f581269903)) (q (w 0x320e2d287ee824f 0x267c1c54c858fda 0x32261a68388990f 0x2f6a645c34d0715) (w 0x1b40a04c8d87ce 0x1b40398016991f 0x31cc1434c9180f2 0x287c1b44c7384ae))) (q (q (w 0x31bc5e4436988c2 0x2794545818907ca 0x1932637c1ed03d6 0x2b8622a830d15c2) (w 0xa1a649c0ed1309 0x16645ae4c95836e 0x19c4c24c97970a 0x51264cc0ed00c2)) (q (w 0x5843884c9b810a 0x327e6098140993b 0x327c0a08bc70585 0x327e0258a0c978f) (w 0x1e12650c0b70255 0x3c2651c43702ae 0x862652c4211536 0x2e02653cc150376)))) (q (q (q (w 0xf2418541ad835a 0xbc10c43c9878a 0x1342854ca98052 0x6c01b4cab8a1a) (w 0x17642fe401b8666 0xf4201bc08b0036 0x18da1e7c3cf05fe 0x126a1e8c06500d6)) (q (w 0x1240fc45d98746 0x65c6358cad8432 0x452657c1cf0392 0x32ce0bb8cb1807e) (w 0xc2a65ac34d0e4d 0x1c19343cb8796 0x13e265bc3ef162e 0x32e62cc81d50686))) (q (q (w 0x32ee1a1833711c1 0x2a7465ec5230e6d 0x13bc26a4cbf86aa 0x100409986ec9983) (w 0x2d82661c4ad0e9a 0x6cc0d7825f001a 0x2a5c62a84eb09aa 0x2a742898ae503fe)) (q (w 0x2cc2662c4ad0e42 0x65c0f18cc789f2 0x153c2af87369993 0x32fc1858cc31997) (w 0x12b439587210626 0x330e12d8974997f 0x169c27c81d50509 0x2afc526856104be))))) (q (q (q (q (w 0x1cac1b383050d22 0xc8c55980310066 0x13466186370636 0x33362568721197e) (w 0xd6418583df1995 0x330c31b831b199a 0x134256872b0e42 0xd64527830a9987)) (q (w 0x332e256872b0e42 0x56c1d8842b14f1 0x16a4350871d0e52 0x1a4455f80970b56) (w 0x332c1b3830506f2 0x2acc27581d10e62 0x30540138c550e4a 0x246c0f383230636))) (q (q (w 0x1cac3908cc304a6 0x32fc391830d095a 0x330e026834b0e6a 0x332e192800707d5) (w 0x333619183e70c6d 0x333e18583591995 0xc6c56383e90c6d 0x1d746668ccf05fe)) (q (w 0x141c0268cc30aaa 0x32fc256872b0e42 0xfa41b286369987 0x167455f4b219642) (w 0xc5c18d8b210a9e 0x143465f872b0602 0x2c862568cc3186e 0x1c0538a2d0649)))) (q (q (q (w 0x65c29084f8999f 0x18dc19186891566 0x153c2b1855f199e 0x143465f836507be) (w 0x30dc590830b0eba 0x12b4390872b1986 0xc943b487368abf 0xc2c2af8367000a)) (q (w 0x1c846618c371642 0x157e65f84ad0e56 0x1da42a785631989 0x12b4182875d07b6) (w 0x1a2465e830a8d13 0x1cac3908005064a 0x2c862af8a9d197e 0x33343448b45157d))) (q (q (w 0x12b439587210646 0x2c844b9855f153a 0x1a262b087368abf 0x157e2af831712e5) (w 0x1cda590c5950509 0x157e2af8b458b4a 0x32f628f84e90615 0x32f427c82ff15c9)) (q (w 0x1d742ae8cbf8ac2 0x2fbc62a824f0aa2 0x1340f781e9153a 0x7343958721000a) (w 0x157c47084ad09b6 0x2ac0dd86369987 0x2ec42a7855103e6 0x6ec0f94cc58aba)))))) (q (q (q (q (q (w 0x154405582530c6e 0x158c65f4ccd8a9e 0x141c62a8cc5199a 0x734395872103fe) (w 0x157c47084ad09b6 0x1a2466645639986 0x157c25684db033a 0x1a2c31b46899986)) (q (w 0x1c12d8bee8d17 0x2b1a345c4db0d16 0x1c8427c82ff062a 0x1cdc2ac856309f6) (w 0x1a2c2aa83e90aa2 0x31540f38cc303c6 0x12b426d81cd0d12 0x1ca22b1c55f11c2))) (q (q (w 0x19ec29c83b10b52 0x1a8411182071186 0xd1c31b8c15012e 0x1cc427c8563067e) (w 0x154439b85590b4e 0x78c0f387170d16 0x330c3448c5503fa 0x7340d284dd03b6)) (q (w 0x157c47084ad09b6 0x154412789748ac7 0x16942928c550ac2 0x157c47084db039a) (w 0x1cdc25685630a1a 0x9fc0348bcc8abf 0x13e22b0c219050a 0x6dc01a4563867e)))) (q (q (q (w 0x1b72344c07901d2 0x218a217c42b085e 0x10be21786e9085a 0x1a2e41a84370db1) (w 0x210a38bc4370d8d 0x24da345c42f0d16 0xce454f4ac7930a 0x10b44304cbf883e)) (q (w 0x12bc2aa4cc38dce 0x33360248214998b 0xa1413f80a704c5 0x33462db87ee999f) (w 0x2fb2669c3410085 0x333410c4bed80ee 0x33562af8732999b 0x335e2b6856b0e5a))) (q (q (w 0x33660e881cd0431 0x336e17f836b1159 0xb0c16281eb1799 0x17e400081a899bb) (w 0x139433286670c02 0xcec0214001896e 0x1996212811b0066 0x245c350815b0e51)) (q (w 0x1ec41d187a08ccf 0x337e1c08510922f 0x1bca670c0b70239 0x10fc5094ce388f6) (w 0x34406b873e9427 0x12ce17484b299cb 0x2aea542c2e71509 0x1c45b14abb897a))))) (q (q (q (q (w 0x306e0768c1a96c7 0x2dda61fc667187d 0x1bc1e84b7785ca 0x339606c8ce487a3) (w 0x325234bc0130d2d 0xb9c3484c9581de 0x1de600587788d23 0x30922f9c2cd0be5)) (q (w 0x12fc65e4c25923a 0x162e005858a997b 0x2cd255fc9bd157d 0x140e14b35800e) (w 0x2fb60028bec8387 0x25325a9c9e516a5 0xa463c494d85c6 0x2efe0088bbe98f3))) (q (q (w 0x31f263dc11118f5 0x140444c7d8056 0x1341b34087810e 0x1a5a044c50b0a1a) (w 0x11145b546978346 0x2f5603f8bd496d7 0x1542626c7c91899 0x2bda673c75d0ad2)) (q (w 0x6dc5994af78052 0x12b453f832499d3 0x24f424c4a7f91c2 0x20c41d286c299d7) (w 0xa6c14a8c4e99db 0x4400a874499df 0x33ce2d387ee99e3 0x51267ac5b30fc1)))) (q (q (q (w 0xc9c2124cf781c6 0x38c12d828699f3 0x64a67ecc5d19f7 0x93c12d8c5903c2) (w 0x336c4d64cf199e2 0x16f25eacbd519b7 0x2b6427c4cff809a 0x38c4c74d0189aa)) (q (w 0x3416039891c9a07 0x443c788f90e29 0x1e3e2a684b08e2b 0x1434285804d03e5) (w 0x189e31384e49a0f 0x309e61381b7030d 0x342607180e917d1 0x342e03f8beb131e))) (q (q (w 0x343635b83a71041 0x343e03e80770c6d 0x9fa688c07d13d5 0x169439a4d13849a) (w 0x30dc2974d158e6e 0x4c5f44d178a1a 0x3c00986869a33 0x136a68dc8770012)) (q (w 0xd8c2de4c6598ca 0x15342304d1d800a 0x306c4c54d1f8966 0x1f8260dc00b126e) (w 0xd342824d218b52 0x34960f182149a47 0xa02022c3470089 0x96462d4d2781c2)))))))) (q (q (q (q (q (q (q (w 0x339c0d984ae9a53 0x34b623f8a289a57 0x80a677c4bb19dd 0x17840454d2f8a52) (w 0x3c009818c8bc3 0x1a5a698c4bb0012 0x4c0c34d338496 0x34de1ff85669a6b)) (q (w 0x34e635f83a71059 0xba417282fb1645 0x34ee1f1854e9647 0xa1269ec3e31535) (w 0xbc1404d3f8062 0xa026a0c2591656 0x350e01781b11a66 0x109c4c583371429))) (q (q (w 0xc8c26c4a158842 0xa126a3c4af1a8b 0x159a6a4c02b0052 0x1b1a2b3c2590496) (w 0x8042864d4b81c2 0x1a826a7cd171a9b 0x39c1404d518446 0x35560dc827e9aa7)) (q (w 0xa0414281b31a65 0x356607782849aaf 0x157e399855f0e5d 0x34c26adc0ed17cd) (w 0x28326aec2990546 0x16a43754d5f809a 0x10340758bf69ac3 0x38c07486c897ef)))) (q (q (q (w 0x359620981389ac7 0x359e00980090311 0xa7c14d8d3119cd 0x35ae09187009ad3) (w 0x35b6410834d108d 0x20b26b7c1db0429 0x15ec4404d7180b6 0x1f4409188529ae7)) (q (w 0x35de09186ec9aeb 0x32c3e04d798dea 0x1e826bdc6cf0e36 0x1ada6bec7af1916) (w 0x8226bfc149029a 0x4c624497d92fa 0x36060d389c09893 0x1f2c38d80c900ae))) (q (q (w 0xe2a6c1c6cf0d52 0x11726c2c2091286 0x361e1f18a1f142a 0x362619c83431135) (w 0x362e19a833d1135 0x29c0c58361197d 0x34f444d85530996 0xc2c5bb84070e9a)) (q (w 0x27946c38a0d1b12 0x32fe1f1845d143e 0x36262ec805f0cf9 0x10826c6c89f0a69) (w 0x168422f4d8f979a 0x36461b280490a22 0x7c4289878f0591 0x79c63a478f88c2))))) (q (q (q (q (w 0x34a42c8865a98eb 0x364e20289209a53 0x36560a08029027d 0x365e286853d1a9d) (w 0x30ae12d8c2b0501 0x3c26ccc4c709c9 0x3400282a90532 0x366e09188468553)) (q (w 0x27026cec05f1041 0x15c46c4d9f80be 0x15f44204da1843e 0x1a943f44da38aee) (w 0x3412f4da59406 0xb9c17e8abe9b4f 0x29c2104da985d2 0x28ba6d6c0ab1b57))) (q (q (w 0x6946804a2f833a 0x76c0f98207032e 0x12b454e899d009a 0x169c4224daf840a) (w 0x233c29c4db1907e 0x36ce26188ae919f 0x21125e3cbc7027d 0x29244af4db58b56)) (q (w 0x9745a7495f8b56 0x36e62d288449b6f 0x14546554db39b66 0x36f606e82849b77) (w 0x15146674dbf837a 0x24ce49987249b83 0x2f4255ac1bb1569 0x2f466808215199a)))) (q (q (q (w 0x81c104801d0351 0x13ae2758ba4803b 0x2f426e1c2510585 0x24ac0dc8d0103a2) (w 0x20dc2e54bd19226 0x1b62331c6630ea6 0x198c0c249339266 0x21142d288430ad6)) (q (w 0x56449946639b66 0x14d2499c14702a6 0xc426e8bcd1b76 0x136c26a828504fe) (w 0x36ce26a8d0103aa 0x2f9c13f802d1799 0x7440ea8cd9199a 0x24ac0dc84db1a02))) (q (q (w 0x36e46e2c8af1b77 0x244a6e3c5310fee 0x1c926e3cdc71b72 0xa4409186d901b2) (w 0xa141ef82cf1066 0x1a140ea830b0c3e 0x6cc6d984d515b2 0x15442a7824f0eaa)) (q (w 0x36bc29185250b3a 0x14c43fb88390f82 0x15c449988af1226 0x15ac42085a9106a) (w 0x36be46185a51086 0xea42c286771b19 0x19ec2c482cf0b96 0x21045248daf0c2e)))))) (q (q (q (q (q (w 0x244c2b8856b1266 0x1f743a98837107a 0x16a441a8dc70f06 0x19de42285a51086) (w 0x36362e286010039 0x36be2b688c303ba 0x21046d78a490f81 0x1d4c41b82710ad6)) (q (w 0x244c2d288430f06 0x19dc42285a51b8e 0x19bc1a785049b5f 0x18a4300801d0c12) (w 0x1f042fe85c503ba 0x233c24c895f08ca 0x15ac2c285871082 0xea41d683a30ada))) (q (q (w 0x1fd449988fb0b12 0x20d43318753106e 0x185c2d288430b52 0x36bc2b8867b0ca6) (w 0x21142d288430cee 0xea63ee8dc70f06 0x1aca300c0d3050d 0xe741d8839900e2)) (q (w 0x15ac25688408c53 0x169433bc843115e 0x257e1d4883d108a 0x12726d7c06b0d35) (w 0x273c49e85390b06 0x1e1a6d9c61b0c3a 0x36cc16785850b0e 0x20d442185711266)))) (q (q (q (w 0x36ce42285a90b4a 0x1c4189832913d9 0x20741ce81b90c52 0x18a61d886b30746) (w 0x2454282805316e5 0x2074314878303ba 0x169441a89130746 0x36cc1ce88450b52)) (q (w 0x18a627d86630f82 0x21142d28a491225 0x13ec25984af0c52 0x1f74461866d12be) (w 0x1944dc46298752 0x6342a384588cc7 0x118c4198b7d0b46 0x12646d7851508ca))) (q (q (w 0x20743598535119e 0xe8c1d885850b0e 0x1624167839d075a 0x21142d488351266) (w 0x12bc6dc88430ae2 0x19ec4af84fb0966 0xea431486170ca6 0x1f743a988370fea)) (q (w 0x86403489368753 0x7bc10b4629999a 0x1c4192475393f6 0x86456c84db182a) (w 0x22bc33b8dba906f 0x1fdc41e8db91226 0xea411087830a62 0x18c4df46778fba))))) (q (q (q (q (w 0x18a40dd8936907b 0x2f42499c8a7119f 0x8843c185311b72 0x19dc27d87dd0752) (w 0x36e4457495f8576 0x33342b0495f92be 0x2576031895c8ac3 0x7e412d8601145d)) (q (w 0x85466686290ac2 0x36e43fb89130372 0xaec4af84b3095e 0x1acc1108783043a) (w 0x13ec3ee83a9044a 0x77c54346018cee 0x1e8c6d18bb10eaa 0x20dc46781af0372))) (q (q (w 0x2a142b04629907a 0x1e8c52c8d2911fa 0x18a441d857b1392 0x158641e87f70b4a) (w 0x1fdc2b08dc51225 0x12cc49984ae8ac3 0x18043e0883d0ac2 0x1e0c359867709f6)) (q (w 0xea410e8221044a 0x85a1d4c5310fba 0x3054632456180ee 0xea66da83a88c03) (w 0x27b2314c3650f1d 0xd84542467780fa 0x1e3e1b083968f07 0x33021d4c3a91b61)))) (q (q (q (w 0x20f62568837835e 0x30ea467c3550a21 0x1d741f54933844a 0x14c10c495f8aaa) (w 0x2966058812a937f 0x2dce4568c05072d 0x16ea5e8c9fb179d 0x97a08fc5c5023e)) (q (w 0x23241044c058156 0x330662d82809193 0x17ea694c4ad18c9 0x80428842f785ee) (w 0xf1c1e545fb83fa 0x33346548bcc878f 0xf2e0dc8be704fe 0x24da6d1c56b1081))) (q (q (w 0x7545564db181a6 0x36ce2568b02955b 0x2d3a28dcb0d0a35 0x6ac6674b0d84b6) (w 0x36d6263820a969f 0x22526dcc42b1131 0x12726e2c56f0aea 0x5bc388467d8cfa)) (q (w 0x372603e82189b8f 0x149e0f385270a21 0x1af26e5c07d0435 0x31de63b86b10746) (w 0x159a6e6c4ef09b1 0x15e43d64dcf880e 0x8a410b47ad8afa 0xa345d086cc9ba3))))))) (q (q (q (q (q (q (w 0xa3450386d09743 0x281e02f8138851b 0x374e11781ab0431 0x359e0d1800f1acd) (w 0x2d7a467c523119d 0x2b625afc50b05ca 0x14744454dd5836a 0x26f4439451d9122)) (q (w 0x31264398c489baf 0x9fa550c2211541 0x16c3554dd9830e 0x8846234ddb8fb6) (w 0xe8c29985d89bbb 0x377e23181328a67 0x17646f0c93f11f5 0x215c09187d49bc7))) (q (q (w 0x379e09186a89bcb 0x215a6f4cd6b0de9 0x48c38e4deb8246 0x48c35a4ded8fbe) (w 0x37c602f86fc9bdf 0x1d063e387410595 0x1f123e3c1b3199d 0x48c3ef4d9b9b36)) (q (w 0x37d614482849be7 0x37de10582cf034a 0x37e637985710e1d 0x134a6f6cded0f71) (w 0x318a6fdc2e905c6 0xe406e806b037a 0x37f669982c298c7 0x1a5a675cceb0c19)))) (q (q (q (w 0x48c3a14dff84d2 0x2c1c0964e018eb2 0x4400a89469c07 0x4ba703c00b1c0b) (w 0x2dc0894e09880e 0x37660c58dd89c17 0x222a706c12310a9 0x9d46cf4e0f93e2)) (q (w 0x9dc2ea4e1184e6 0x15ac41645d58c2e 0x2d261508b489c27 0xaec43687670595) (w 0xa5c1278d269c2b 0x386609187409c2f 0x49a70dc1c909a9 0x56c34f409f813e))) (q (q (w 0x37146d18842824f 0x368e06986369087 0x387625781bd0319 0x211270fc42b0dfd) (w 0x15ec3d1496192c2 0x22023d1c7ad1076 0x1eb64e4883b0aea 0x1cd441dc56d0e59)) (q (w 0x388e01f80949c43 0x2d7a712c5791109 0x1ee25afc30b0a46 0x17943114e278246) (w 0x38a60fe8d668bcb 0x1eca04dc5770135 0x1cda6b9c09b1ae6 0x15dc3db4e2b8246))))) (q (q (q (q (w 0x1a5c009895e9c5b 0x38c609187229c5f 0x38ce3e981dd1115 0x38d642a85710f49) (w 0x135271bc1030255 0x1a7a71cc1d1038e 0x6fc6804e3b82a2 0x35466a887309c7b)) (q (w 0x221a704c40b1c11 0x226271fc7cf03ba 0x349a720c7b70ae2 0x1bb2552c0e1154a) (w 0x17c38d4e3b9c76 0x300c3e74e438f7e 0x39162b9887c9807 0x1bd4723cd6b0dd9))) (q (q (w 0x1e642b887d29c93 0x39360d281d89c97 0x1a660ed85150d31 0x642727c56f105d) (w 0x1f4a728c2e506ca 0x242c3e24e539c1a 0x39566f587369217 0x8e43ba4e578faa)) (q (w 0x54c0a686d09cb3 0x54c0ac86c69cb7 0x1ec42b888909cbb 0x3c00487589cbf) (w 0x15bc37f4e618026 0x48c3e74e638e1e 0x1b5c21b882e9ccb 0x39a61d1870a9ccf)))) (q (q (q (w 0x21426f7cdef0d51 0x3982735c7cf0246 0x3134730c1231096 0x39be21b87d29cdb) (w 0x3ee2fa85e301f5 0x1362713ce270fbd 0x7fc54e4e71861a 0x39bc3674e738c42)) (q (w 0x39d617880509cdf 0x39de375842d1089 0x232a3aac56f0ea9 0x126424d8e670746) (w 0x55c36348cb8926 0x53434e4e6782a2 0x2072733ce670d42 0x3894422481d9c9e))) (q (q (w 0x393e21686e09c4b 0x20ce42a856f1065 0x39e640f805b0d69 0x1baa73dc1dd1119) (w 0x39fe3618e7d82ae 0x1dd2482c905107d 0x39cc3f34c5798ae 0x2fa740c34b069a)) (q (w 0x3a0e09581310812 0x5d4742c23905ad 0x3a262d889549d0f 0x31dc33e4e8b881a) (w 0x1a5c4cd4e8d9872 0x3a2e2d58e8a9d1f 0x117c230854d15c5 0x247c13e8bde9d23)))))) (q (q (q (q (q (w 0x26f42568d010e72 0xcc5ed4e9387c6 0x2f3274ac285084e 0x3a540778e9106ca) (w 0x1242551ce931546 0x10a474681750806 0x3a3446e80950926 0x10a4202845d144e)) (q (w 0x118444d835b0096 0x154c06184d1030e 0xa046a9827f0aaa 0xf8c2348da90926) (w 0x17d46f8813882eb 0x232c18b865d165a 0x32fc231827d09b2 0xf8c4de845d1b0e))) (q (q (w 0x13445b38abe944f 0x30c1428a4b084e 0x36a41f18175144e 0x101454f41758b62) (w 0x12bc69d8abf0602 0x361a0bacda902ea 0x1172513c55304f2 0x26f45138921080e)) (q (w 0xf8c551492187c6 0x16c41f181751b52 0x3e410285b50752 0x2112513ce8b029a) (w 0x3a2c513829f1242 0x2f346af8d169243 0x11a42568aa9050a 0xf8c14d81970366)))) (q (q (q (w 0x39c7288460944f 0x36a45138e9501de 0x289e1f1829b0b62 0xf8c51385b102e9) (w 0x248414d85b51d12 0x2e220bac14d01f2 0x2b340738bbf031a 0x24862348a6b063a)) (q (w 0x34f422c8bcd17bd 0x2afc5b3891f0e9a 0x16c46d48921095e 0xf8c4de85b51746) (w 0x5d67458175108a 0x35a222cc1331bd1 0x395a48fc2950d2e 0x2e24212417582ea))) (q (q (w 0x289e2b688849243 0x4cc3884aa39132 0x34f603587789747 0x1c1c6b4c56d0e1d) (w 0x3a26182844e9be3 0x2aa60cc8d2b1551 0x34ae07380ef0319 0x22020baca4902e9)) (q (w 0x225a745c56b0ada 0x377a746c8990ad6 0x2be07e8499015e 0x224a52fca5f012d) (w 0x15ac3604e918746 0x20b41d286be9d27 0x3a5e04883849d2b 0x80a718ce31103d))))) (q (q (q (q (w 0x17c61e4e9983b6 0xc7460389209d37 0x39ee73d87d49243 0x252a74ec3a31061) (w 0x158c5668b290f06 0x301c5ae8b8911be 0x1e0e68084c3063a 0x5d4746c5b11d19)) (q (w 0x2486261892082eb 0x3a2c44a85731105 0x2ccc0198c009d3f 0x6643e34ea18dde) (w 0x3a8e2d888988f8f 0x19f2752c56b0e19 0x12f4269467d8746 0x3aa62b588909d4f))) (q (q (w 0x21fa709ce13105d 0x3ab64478eab8ae6 0x3abe41385731059 0x321e32983a5190d) (w 0x144a758c31d0849 0x48c4264eb383e2 0x1a5c0048a389d6b 0x68c0048d349d6f)) (q (w 0xcdc2274d35801e 0x361a75cc421084e 0x23ba75dc3e3137a 0xc7450788ef85ca) (w 0x1cdc2d581749d7b 0x3afe37581758b56 0x3b06018841b1489 0x15c246822312fd)))) (q (q (q (w 0x3b0e0b882d692ff 0x384762c56f0751 0x6944bf88929d8f 0x16d43618ec7050a) (w 0x25fe2d88ebf1132 0x3b1e3ba8e1712a9 0x5dc74285b11d7e 0x1b0a4bfcebf12fe)) (q (w 0x3a1c7634e8582a2 0x3afc4bf8e850e22 0x3844aa497f8b62 0x3afc4bf81b3050a) (w 0x23bc1cd497f8b62 0x25fe4bf8e8c91df 0x1992742c1230db5 0x387c44c466581c2))) (q (q (w 0x36b405b82629c3f 0x3a360708d27022e 0x98c02182670231 0x4662128dad062e) (w 0x108408b84011375 0x2a926d6c0e11a4e 0x199418b81710086 0xa1421283db0366)) (q (w 0x21140708b410842 0x10a444c842b0dd6 0x385c5258e6c8087 0x226421583a901c2) (w 0xea2332ce870852 0x19945a480e11b72 0x387a332c1770852 0x5dc3328aa59b5a)))))))))) (q (q (q (q (q (w 0x10a40ba80431d7e 0x462021c5b112fe 0x21140708d271682 0x10a444c86eb0856) (w 0x3a3442141198f8e 0x5dc55281770852 0x16c402181190dd6 0x10e0ba897f0852)) (q (w 0x267c10584c90719 0x466342867b0ba6 0x702264c2231876 0x16c455146658066) (w 0x1baa021c7370086 0x16ac0ba8043053a 0x5d611186588087 0x19665918a511bb1))) (q (q (w 0x25fe0d981d109a9 0x25fc5688c5705ad 0x5c416b86590966 0x3a9232cc29d1396) (w 0x30a451a4aa59492 0x19645524ad18e76 0x10c2da8dbf1492 0x196675f829d1d46)) (q (w 0x36a45548a831bb1 0x160412c8b571a82 0x3afc74f829d1396 0x160432c82050086) (w 0x1c92021c5ab1d46 0x15b443446598aea 0x23fe47f869e8e4b 0x272e43f8579107d)))) (q (q (q (w 0x1bfe38385790dfd 0x58409f80ed12a9 0x2472021c5b10086 0x10c3884a8393f6) (w 0x26e603a89b88087 0x4ea552c0531239 0x3b40a14aa981d2 0x1d44764b239932)) (q (w 0x30a603a891c96af 0x51262bc56d1115 0x64c48f4d2780f6 0x12d414d829f1b52) (w 0x1b0402d882e853f 0x35066b886be923f 0x343a022c1d70089 0x8146d24d0f80fe))) (q (q (w 0x2fde06d8bf69ae3 0x32fa6b1c0d91ac5 0x8a44ae4cbf897a 0x306e0088c1a92bb) (w 0x189a6d2c15f1479 0x12e424a4627896e 0x36860a78da0892b 0x2da228dc4b90a35)) (q (w 0x52407d4b6993ca 0xde0c1803681f7 0x306a6d6c4ad0a9d 0x38c0c44c1b802a) (w 0xc145484db981d2 0x2a461b483ed07fa 0x2f2a70bc0610d01 0x359a5e5caf7005a))))) (q (q (q (q (w 0x15bc3604e1f83fe 0x1d5468d46b38d66 0x10e2d580428eab 0x219227bc4f70289) (w 0xb9c2a74e6d8086 0x3a8e6d2875a9d1b 0x31924fbc0e913ed 0x240078013030e)) (q (w 0x6ac4c34ebf8346 0x3b1e12b818a930f 0x3402764c42b1089 0x10ac3e24ecb8372) (w 0x26d41e547c18f82 0x38ec3814ecd8372 0x347603b8d1c9c77 0xd3a764cec910c9))) (q (q (w 0xbf455e434f8c72 0xc34573463985c6 0x1e5e7368796957b 0x2d3a573c0ed1c55) (w 0x7343c14b4f8332 0x1e0e5ae8bf91242 0x3ad2327c64f0615 0x32b410a49218ada)) (q (w 0x39b602d8914995b 0x354a75ac34d1b09 0x5442464ecf84ae 0x3b4e65c84d89da3) (w 0x1e5e2db85ab0f2d 0x18e276ac5ab0e21 0x28d231cc2f905ce 0x13410b4ed787c6)))) (q (q (q (w 0x22642d58a269db3 0x6ac6664a278b56 0x3b7612d8d529db7 0x327e6af8c9f042d) (w 0x16ac76fc12b0e21 0x12ec625826705aa 0x9fc1e58be7014e 0x1e5c0dc89b51b76)) (q (w 0x345a1e5ca270b6a 0x3a0c6f84a278312 0xf2c14e82d3052a 0x154c2028eb8852b) (w 0xf9c565825b01ce 0x22bc74f8295080b 0xa561e5829d0b6e 0x3b7a14ec0e71301))) (q (q (w 0x16ac12d82870142 0x33bc0f184b305a6 0x3b2c16881b9042a 0xf2c14d8797052a) (w 0x11a476240a18b6a 0xa7c65482870a9a 0x12cc66685ab0142 0x6e410a8cef03c6)) (w 0x1e5c14a8ecb05a2 0x22642da83cb0536 0xa18b56 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,1805979736741134342),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1188999232510689289),(14,91284746525816695934017578),(17,12215115830),(27,370243832365260899336543630073174924861454),(33,106115153797167),(34,128103306305670),(35,7711639835105849180297),(67,927837191354318991),(68,8707921672962785788108),(70,616567892894588971334980010152),(77,15436529779),(79,3062456785699311173638),(80,16644579511),(87,7140101474361305286755426404343830),(90,990909026748571795),(125,1072082975572320985181528924174),(140,111527207249060129654824974),(143,3689646084755191750662),(144,14942272563556993196038),(147,702640713217089569),(157,720663361621205127),(186,34155991763778151293124625),(191,80273610948643),(194,194621209362531),(195,873790146729820294),(196,873792345753075846),(197,873796743799586950),(198,124804368777350),(199,26643038242),(200,873791246241448070),(201,873793445264703622),(202,873797843311214726),(209,107214464712872),(212,1324114369164140550),(214,792729753027223687),(223,819750800968704134),(224,1035923583082487942),(225,532376785629993634439898587275),(226,1035927981531652230),(249,837765199746654346),(250,1053944579064430763),(251,1053937981860438154),(252,1053944578930204810),(253,1053944579064422538),(282,596754805312387332284288794768),(290,1080969475564880016),(291,995415927058309184),(303,837769598330101906),(304,1089971177462849682),(305,1089973376486105234),(326,1116998270905163831),(334,986407080079843475),(340,9187311814154826997899),(346,1116998273120780440),(347,11806208971939372072977),(357,6711361570),(377,1425454),(379,19940732384038548716911702532657004598),(391,532377691032703401500782886926),(394,1139545412208287850),(402,963883583378350214),(403,1035941177416278150),(404,64685206127272410331078795),(407,74960116147105199498666038),(423,1837518131225526347),(424,1486246157188956235),(435,981897982156300426),(436,1053962723422486666),(437,1053962173263995018),(438,1053962173398212746),(468,1753174),(474,8892357580805304344770),(483,8892357580805304238225),(484,8412728724089973784721),(487,1080987069898670224),(488,932325396946477086),(491,12470512451469814947858),(501,981902380739747986),(502,1089988771796639890),(503,1089990970819895442),(504,1089990970954113170),(514,74962366942651357987012755),(535,1117015863091470423),(537,30226576990133590396829762),(550,9187505488733100589209),(553,1085496717980950733),(556,990911777272397855),(564,1040449725516931207),(581,1135030266232520860),(582,12987016787981636993041),(586,4021867640762111950914),(593,123709890486414),(597,118211795427475),(599,15705358563),(600,16242229475),(601,16242262243),(602,125903880405126),(612,279805884750195533073965260814),(625,118207567044679),(626,1621361843598311496),(629,1085494518957334697),(634,1117024664621465768),(635,8486470663288825045142),(636,1117024664621220008),(640,1630361895557636173),(652,139102919065757),(653,61579966644258),(654,9335169524304802873450),(656,1085496717980573866),(659,1058458625931436205),(660,1135039063399416012),(661,1135039063399415980),(662,1135037413930401964),(663,1135039063399170220),(665,34155991763780352463994912),(671,1085494518957613254),(683,136352327458880),(687,1040418382992457758),(688,932341891634380939),(689,1117024664621293736),(690,1117027414004367540),(691,9298262511619103187123),(692,1135043461982617780),(703,15053083658781287170102),(708,1020099166546597742856454406176),(709,8412683683694915035271),(719,1139544311555924178),(733,1751936541212688390),(734,8486466158039661658246),(735,1769950939722170374),(736,12064490416065755627535),(737,1058448728514674830),(738,26039058466),(739,1823994135250616326),(740,1842008533760098310),(741,27448344610),(742,8412670175645416308881),(743,3023169),(744,3514655),(745,3547439),(746,11843057419692470886414),(748,12987016787981905813536),(749,3318029),(750,3350797),(751,3481873),(752,111526358554691710335696904),(753,3547409),(754,10293733599277256081474),(755,3449113),(756,3547417),(758,3383583),(761,67707852753721205614714937),(762,3547423),(763,26374602786),(764,14499591248083033849922),(765,129206173704365),(766,27112800290),(767,12550791341),(768,8523413693231168536719),(770,3350823),(771,8412728724089973891266),(773,3481903),(775,34155991687194967395319822),(777,1531947),(778,80273610948675),(783,3547457),(784,1094503917571096746),(785,14315123807345938333762),(786,3219811),(787,540489686490611746),(788,1058472370967634059),(789,14942313105852063088706),(790,15052993570294320398402),(791,80273610948709),(793,120956816359457),(794,3187019),(795,711649014735487006),(796,1117015867320197303),(797,3023183),(799,3481935),(800,3514703),(803,2892119),(804,3383643),(805,3416411),(807,571997214891525551191091675330),(808,1035908187906162790),(810,2892063),(812,117658348314654),(813,1099011914909311159),(815,1089951383434608754),(816,1445708812874612768),(817,1058460275534078091),(818,1035937327380496551),(819,1008893187613794337),(821,9335079442422691332290),(822,3383659),(823,3416427),(824,2974049),(827,70729798237268071574225031),(828,1080944184179867760),(830,279803768576604355822398652430),(831,100616052662425),(832,85771705991302),(833,990909026748571801),(835,1116972981198831736),(836,7305734908138730094727),(837,1117015867252736089),(838,1094475876802961555),(839,12987016787981636935697),(840,69823509818040105039192202),(841,2629935),(842,837771247530205330),(843,1026919683100868776),(844,71635164107590728847581198),(845,1040445877024571527),(849,7896026202252887867535),(850,864786795631353905),(857,136353804320784),(868,684627416971264024),(869,68916704736828746720600217),(887,1035943925054292115),(895,15436791964),(906,9335147001365508194443),(907,5829855740962542395422),(914,15436914809),(924,623996742166823858302160109778),(925,129207382007947),(926,579421832554398342737652990090),(927,819735405792378934),(928,1523770),(929,837749804301860922),(930,864771402066083904),(933,133605361377485),(934,133605831188693),(936,927821796849270862),(937,1058470169058599051),(938,1117010367413059752),(940,981864992377716826),(941,1008886590141939808),(942,133605831123122),(943,936862535503962251),(945,8634058125577939419334),(946,990879889489076371),(948,1139544311555875029),(950,1022417731398590602),(952,1914091971287842864),(954,138550546104488),(956,8412683685340961161351),(959,1094481374629412998),(960,972895731106570441),(961,74962330121229603585056975),(962,34156139337730741036646417),(963,34155991763778153507848224),(964,1117027414004367539),(965,824246703410585742),(966,1058460275534569670),(967,986402681496125579),(968,932333094467453073),(977,15436791990),(980,15089733922307694649350),(982,16242229462),(992,8265105217604838694970),(995,8929264565456276480169),(1025,1117024664621359281),(1029,73450766883216111613165715),(1038,136353804828750),(1049,136354073329754),(1051,1121523315976298665),(1053,126454441386014),(1054,9187573052624927580329),(1057,16644980950),(1101,1094495120471548102),(1102,8264925050529462878257),(1103,200118431989836),(1104,12322934001327489499206),(1105,131956831363184),(1106,136355549855856),(1107,16308986003),(1108,1026942225639678146),(1109,118208171548814),(1110,113813011112078),(1111,16644882646),(1112,8855473062466563088465),(1113,911181903773496907051444265040),(1114,16644882614),(1115,126456723087424),(1116,8855148803293056737310),(1117,1058459725644046478),(1118,1035947773545725983),(1119,1035947773546184806),(1120,126458870571104),(1121,3383599),(1122,9150621011629736509529),(1123,1116994970223075359),(1124,1292559484488859662),(1125,871584749913088801011032358944),(1126,1058466323519676623),(1127,1139539912234213546),(1128,8412692696941886718105),(1129,136354878718048),(1130,6420237140058287759494),(1131,16980295862),(1132,19647110820264355939139598),(1133,12986944725439260139551),(1134,9150593986187708997784),(1135,74962256293719262832951494),(1136,1094503917638443206),(1137,15436791929),(1138,1094495670428688586),(1139,972895730972352647),(1140,1080983767940464699),(1141,68916594069877852527411339),(1142,8523422700980246069390),(1143,8412692695292820635790),(1144,136355146186839),(1145,1657452763560935472),(1146,120960977592459),(1147,136354878406714),(1148,9335079443522806939842),(1149,11806425149669892284448),(1150,1094477526137757846),(1151,1080949682140356689),(1152,68917073748282960456048834),(1153,133603213631658),(1154,136355549724784),(1155,136354475982944),(1156,1008893184392781883),(1157,1008926175781961824),(1158,1035914782559658043),(1159,1116979577060286523),(1160,16644489303),(1161,16644751542),(1162,11142315338119512449038),(1163,8855364996965891448886),(1164,1044962120431952007),(1165,8965991420966902775942),(1166,118209782210702),(1167,9150512881256066572303),(1168,1035947769183297567),(1169,118211527385238),(1170,837771247731761298),(1171,1013431426891644992),(1172,1013420979718406208),(1173,1044962122311065775),(1174,1139547611231568050),(1175,118208238706841),(1176,972895730301067417),(1177,13577312602188029632529),(1178,113811198836895),(1179,963850593868234838),(1180,8412728729037172129949),(1181,819754099772031030),(1182,3514721),(1183,2892097),(1184,1445708812874547232),(1185,2744623),(1186,24181431293134594952708110),(1187,138548264124550),(1188,129207314825423),(1189,1040449725382910154),(1190,76473081513328474905501895),(1191,1445681871819423758),(1192,67705712620638843091812430),(1193,14765744323),(1194,16913465558),(1195,69519986937908557633470598),(1196,136353267761230),(1197,117660630564928),(1198,96218878451851),(1199,8966135553199758000274),(1200,16913186998),(1201,1040432131183337622),(1202,34156139369243293977493518),(1203,837769592356388895),(1204,113810192195723),(1205,15100985398),(1206,932341891634380959),(1207,136353804664890),(1208,136350045757470),(1209,136353804435486),(1210,136351656951838),(1211,96218006151307),(1212,87971601784979),(1213,16309330098),(1214,1589797059895312398),(1215,1040455771018895529),(1217,7084265876919165763648),(1218,7932924192900087103622),(1219,8670811988390934077609),(1220,96217938968715),(1221,14430003350),(1222,1062978718233223343),(1223,113811198828694),(1224,136355683762240),(1225,136352328237120),(1226,136354475016247),(1227,136354475720800),(1228,133055269830720),(1229,1139547611231699122),(1230,1094504467595583658),(1231,3383631),(1232,2892111),(1233,1589814654229069838),(1234,1135044010933280880),(1235,2744607),(1236,1085494517078286505),(1237,62871780463815627174445190),(1238,1035945575462789254),(1239,995408229000396939),(1240,1044962120432017583),(1241,1040432130981970062),(1242,15503745190),(1243,12550791307),(1244,1058460275534192779),(1245,116560246309013),(1246,16309330130),(1247,96768768655375),(1248,14508844000472858901004302),(1249,8670987641972487217325),(1250,972895731307430035),(1251,8412710711340798976150),(1252,16242098279),(1253,131956832125040),(1254,72543814295617704243101838),(1255,3481969),(1256,614091710584585833374241325254),(1257,1135039063399211180),(1258,1080987070167130256),(1259,19647110820272602746191886),(1260,139102919475357),(1261,6494024117452704669832),(1262,87421711753366),(1263,118208171581593),(1264,12550856851),(1265,8486484158686758821927),(1266,1794243),(1267,12550873269),(1268,450396248902615046),(1269,936862532081139847),(1270,8633913992245169733770),(1271,12550594707),(1272,9150422825756194070571),(1273,1085485721589465289),(1274,14161502355),(1275,932345738918355079),(1276,1058466322848465038),(1277,129207784038539),(1278,1139543212648317098),(1279,96218677321870),(1280,1080959577744744497),(1281,1080943079768596527),(1282,15101067328),(1283,10551893420373096783894),(1284,1013428127551529110),(1285,9150688548034176155800),(1286,133605361377482),(1287,1040449725315760270),(1288,129207717552333),(1289,68917073748282960992985282),(1290,8412710711340798935190),(1291,1013431426086068363),(1292,1094493471136465043),(1293,968389931717353614),(1294,118211594494102),(1295,14698561741),(1296,12885688384),(1297,8855301946026721869968),(1298,1013428127954157718),(1299,5111761502371808633840335143911558),(1300,8412728726839155589314),(1301,968389382498336903),(1302,8523422703179806687382),(1303,1116998273120706712),(1304,8412728729038447247554),(1305,133605428519127),(1306,129207314825355),(1307,932356186829086879),(1308,8486326530506415587462),(1309,100616052662419),(1310,87971601719435),(1311,1094477526070509718),(1312,118208238706823),(1313,123705729622155),(1314,977398780709625990),(1315,932333094467453067),(1316,16308986039),(1317,1094495120471548054),(1318,9003105606939157643476),(1319,133605831172309),(1320,15772115083),(1321,123705729687699),(1322,1058466322915647686),(1323,8154384215269987958920),(1324,87971467567251),(1325,127007620407462),(1326,34155733486843123370377230),(1327,62871485216827957081940110),(1328,16711598134),(1329,1292586425275514912),(1330,15033368672),(1331,113810125070481),(1332,564565645462391544464620978314),(1333,1040449725517127830),(1334,9335146991469098057834),(1335,62871780463815627778539664),(1336,900821639964467334),(1337,1139539913509396685),(1338,716156463458951310),(1339,896316943107276935),(1340,29319698112943136233275424),(1341,1053937981860438159),(1342,1085494518957400233),(1343,73450914556265487358607560),(1344,9150688574425945243852),(1345,8670987646369057202315),(1346,116009685147786),(1347,133603213525139),(1348,113810125013131),(1349,118209245339783),(1350,932356186828955787),(1351,8966203116541158547657),(1352,73148646149317541103812746),(1353,100953275899622719740313679),(1354,10671538209),(1355,73450914385104509913620614),(1356,557137701925110516157045162118),(1357,118761685926023),(1358,1094504467595583690),(1359,69521204589670402503540930),(1360,111225344855148633803726895),(1361,16913465574),(1362,118209782210575),(1363,824256049930616982),(1364,824246703410520199),(1365,950360688727310483),(1366,1040455771153162409),(1367,1121523315976364201),(1368,1121529913046130869),(1369,70126220951341723301773506),(1370,1040455772629491847),(1371,936862535235461255),(1372,11806208971389683367961),(1373,1080992019110232231),(1374,118761684787223),(1375,9298276039463033012434),(1376,9187564043226314367183),(1377,29319698112943135964528654),(1378,594278926414552331282430550159),(1379,6752183951195412414550),(1380,101167352135719),(1381,1094493471136735379),(1382,1040450275608510671),(1383,1121529913046376658),(1384,8929282597998740783243),(1385,127558852591655),(1386,10671538191),(1387,1094475876803010707),(1388,127008761258150),(1389,1121529913046393045),(1390,1094495120404209803),(1391,8523368657784717893785),(1392,60147454136610015368790030),(1393,9298240006267967611082),(1394,76171292834334579537576138),(1395,9298127387684946796603),(1396,873790146729861258),(1397,297137347494842347175700660290),(1398,129207382008015),(1399,76472970792329437045653698),(1400,118761685434451),(1401,34155991687204313848217632),(1402,8117544761522809675927),(1403,118211594018951),(1404,1044962121573015718),(1405,1139544311555596466),(1406,12765628834750780817487),(1407,12766097217358431739983),(1408,827042477460455760500823244872),(1409,1139544311555612853),(1410,972895731106177177),(1411,9335079443521531822237),(1412,601710194387062244390360170690),(1413,10738704477),(1414,1094498968963309715),(1415,1040450275608019079),(1416,972895730502123655),(1417,8377170021389043374715695199281226),(1418,972895730904776839),(1419,8929206035155875692742),(1420,1085494518957662409),(1421,1139544311555645621),(1422,1121523315976626377),(1423,127558852821063),(1424,1121524412602171542),(1425,7932924198398517723281),(1426,8966158069548157419667),(1427,15772115117),(1428,8929264583050610270409),(1429,1094477526137757862),(1430,8412710713539151020189),(1431,1040450275608092807),(1432,8560329705972183711912),(1433,8929061901822569136274),(1434,8929264565456209174663),(1435,118209782218911),(1436,1121523315238314134),(1437,1085496717980852429),(1438,9187505488733838868674),(1439,1121523315976560841),(1440,1040450275608289415),(1441,4929207435329698817189611755372738),(1442,16711401502),(1443,842273746773524627),(1444,65288746528717261354746001),(1445,75264229494205337832972438),(1446,14765236257),(1447,8929061902373466005673),(1448,1630414672719790139),(1449,1026941125591122120),(1450,1121529911972421813),(1451,69823878766430176404488331),(1452,76472970792327787375558850),(1453,9298240006267967594698),(1454,1044962122311327951),(1455,626468692683038006252437831874),(1456,8670987639222433071242),(1457,932325396946477102),(1458,9298240006267967594703),(1459,133605831155925),(1460,1026941125121343645),(1461,9187568539678377894089),(1462,936862535503929483),(1463,1058470171206344843),(1464,8265136760399987286172),(1465,72543814313632103021019278),(1466,819750800968704143),(1467,1026942225639629000),(1468,66499000721098271890784399),(1469,1040455772629557383),(1470,133605428519059),(1471,1044962121035997319),(1472,792729752825897095),(1473,1089990971155439762),(1474,1040450275608486035),(1475,990878239953158289),(1476,74962256293719262833090758),(1477,8744783628215627874498),(1478,16174727222),(1479,15772115119),(1480,1094503917571219669),(1481,67707963330591315329187984),(1482,87421443268750),(1483,932356186829086859),(1484,981904030141407378),(1485,1013428126947156118),(1486,8486322025257252274310),(1487,123705729720470),(1488,1116992773347090489),(1489,16913236116),(1490,1044962122311000233),(1491,123705729720462),(1492,70730204160228680669446282),(1493,71032730812578762820239498),(1494,29319698112943136232964110),(1495,7637771781922016583734),(1496,1121529913046163637),(1497,1040428282691272873),(1498,69823878752919380542677186),(1499,9187446931491174793366),(1500,986406529451745431),(1501,968388282986668167),(1502,16174530590),(1503,68916852369334729495330955),(1504,1085481323207401670),(1505,7969961822627082592394),(1506,16175071328),(1507,106665178562719),(1508,118208171499662),(1509,73148055835457595490033799),(1510,873796744135131270),(1511,8412701699742960730254),(1512,581900735574761486513669161099),(1513,8966135548799832473746),(1514,38884584370724171464149310769110007942),(1515,118208238706835),(1516,599232499111764944048062873743),(1517,8486470663288824971398),(1518,69521315270132641979064454),(1519,1094498968963571890),(1520,1094498968963571893),(1521,73450582456316567458594962),(1522,74961665934849711506137249),(1523,1040432681274695830),(1524,7158124910807975280774),(1525,113812541137055),(1526,7933036814229268979851),(1527,8523413684433464967302),(1528,8043465016613079097377),(1529,968391031765778567),(1530,1040450824424702118),(1531,968361341193633816),(1532,1040455773166624934),(1533,69823878766432928203858114),(1534,127007620407335),(1535,69823804979453883109982342),(1536,599232499111764944048062873734),(1537,8855274904080005603375),(1538,950361788171845811),(1539,125908511481958),(1540,96718234826095207838384153),(1541,936862535705018507),(1542,1630414672719790122),(1543,1044962121573064870),(1544,128107534688406),(1545,12550529163),(1546,127008760782983),(1547,1040450275608436886),(1548,139102919409821),(1549,107214665932886),(1550,1040455769877831815),(1551,8412701699742423433355),(1552,1089991520709853330),(1553,963870386017198219),(1554,824246152513798230),(1555,58639691477383589835980938),(1556,968387731620356235),(1557,1099011912090706067),(1558,8117522254519789093010),(1559,1121528813870399654),(1560,15101280346),(1561,1040445877024710791),(1562,1040450824827379878),(1563,129207784546474),(1564,927828394320977935),(1565,13577312602188029493265),(1566,34155733468823776722681870),(1567,1008911880251637793),(1568,160949132097932079029763121166),(1569,12322934001327489499150),(1570,1121530461661241528),(1571,7600923336362504347663),(1572,1089970077414260850),(1574,837768498281513018),(1575,8412526042313250930856),(1576,873801141846098054),(1577,12550774923),(1578,810742502202261534),(1579,136355146186855),(1580,864790096045736000),(1581,9298276039463032791218),(1582,7084337941660231131200),(1583,64987511270063823201181838),(1584,864779649812734016),(1585,8523328107792261324935),(1586,8523413693231168536710),(1587,1094503917571063974),(1588,1094503917638443174),(1589,101716571013289),(1590,995415378779332754),(1591,8080642281020750913695),(1592,6862977020473640075402),(1593,6899906538516516069519),(1594,1139539913509134509),(1595,1080977169931051089),(1596,7933045820878834753671),(1597,4401815256244570643064535781703824),(1598,4361238061868040971532107659731082),(1599,9150566928848098377817),(1600,15101018170),(1601,16711680064),(1602,12885884992),(1603,13023838208638473871374),(1604,12322906976431257542726),(1605,12322906976431257542670),(1606,73450730012249808406995078),(1607,96218006151313),(1608,788217355763310608),(1609,7932924197847889428614),(1610,968374537145409671),(1611,75264155684704447117074579),(1612,7932924197847889485967),(1613,62266099893245867210129542),(1614,138551418429599),(1615,8966104026350548803723),(1616,99516541018265),(1617,36574175493945280184918033),(1618,65289927304997658451706002),(1619,1040455770549117063),(1620,96768768532615),(1621,129758144512139),(1622,8633913992795529773222),(1623,1053944579802652841),(1624,65289410570967669760229521),(1625,65289410719586457463455889),(1626,8043492043707663343646),(1627,4908912642396202648349303235002568),(1628,131957033476281),(1629,1094503917571219657),(1630,72846525446946367144100034),(1631,133606300934359),(1632,76171477315281164491440278),(1633,8929233021562488823895),(1634,1094503367748239538),(1635,614090803558139179633424580776),(1636,5030631863957386563715866889134251),(1637,65894353330339971014918343),(1638,96768768655499),(1639,8929061902373466046630),(1640,16913276992),(1641,941344690761965702),(1642,1058472916629209118),(1643,129203220455454),(1644,128104850071694),(1645,4746653365566915461945481910894726),(1646,873801143792361606),(1647,1058460825156141226),(1648,65288783476248604570755208),(1649,1139532216457936950),(1650,716156463526002742),(1651,9298276039463032750258),(1652,73146875099735434166681735),(1653,1364644019581943840),(1654,1135020365459497041),(1656,4929100957977402469016370397888576),(1657,16174809152),(1658,132504036835392),(1659,100615985455246),(1660,69521204589668203077222534),(1661,1094475325906346131),(1662,601696894284332867983982583872),(1663,69521130766643865874161798),(1664,9150666051479267508390),(1665,932345739924988051),(1666,968374536943952011),(1667,8707921672960638042284),(1668,58639654547857848767987850),(1669,932345739924988042),(1670,8265069165717538734161),(1671,932341339932188702),(1672,936862533691826311),(1673,828762948898177171),(1674,10604183582),(1676,4624869764775942602002249773301894),(1677,1116991675178483832),(1678,8671005660219421614219),(1679,1053967122072944819),(1680,139101106602048),(1681,13355924648408021327914),(1682,1058442681200779430),(1683,113810125013127),(1684,73450914551752541345202310),(1685,1022435325195247754),(1686,68917073748281861346967709),(1687,76171182126831493394571434),(1688,124806650757288),(1689,8412557571359201657000),(1690,1026919682631073959),(1691,1135041812513841332),(1692,8929151952371149840465),(1693,1099011914909573335),(1694,8412683685340961185927),(1695,896317493198766215),(1696,8929151952371149299727),(1697,68915671629080378624761991),(1698,1044962121572728967),(1699,8634121186418619629703),(1700,101167351849095),(1701,7932924197298468274200),(1702,1058470169125691562),(1703,9298240006267967250602),(1704,8855148803289835233310),(1705,968375087236792467),(1706,1040432681274720431),(1707,69823878640316744065187990),(1708,968375087236694151),(1709,8523364137141049614495),(1710,1121521114201645228),(1711,1094495120404078731),(1712,15100739608),(1713,824246153117777944),(1714,10551929462364255281166),(1715,1026919682631098536),(1716,16644276327),(1717,119857236893727),(1718,8265123242997524987979),(1719,96768768655403),(1720,1080969473349263407),(1721,16242229430),(1722,1089990969074270239),(1723,86871888322619),(1724,102265185861723),(1725,7896044219949998620695),(1726,827014676003959742973000204302),(1727,1008885483583037465),(1728,255032272593907155633241767950),(1729,38219077798237607464932362195090923552),(1730,24181431311148993462222862),(1731,1094500068475199638),(1732,279803768724178316658479456278),(1733,1094495120404390089),(1734,747746615026361894596247896098),(1735,65289927305004256930644102),(1736,1139539913039011979),(1737,1135043461982658745),(1738,10738720903),(1739,1135036313881682090),(1740,1621361843598065703),(1741,1008926175781453855),(1742,8265069139324829949967),(1743,23878056036510077672480790),(1744,2398328957001978265617),(1745,55314186107630342338822174),(1746,87421711687819),(1747,837769598330101899),(1748,138555110088899),(1749,972895731106341011),(1750,1099011915513651410),(1751,1040445877024596103),(1752,64684283546847403920375894),(1753,9335147005214604058805),(1754,11142306355109513519118),(1755,1094498968963342483),(1756,7158160953350030549130),(1757,74962256293718161173700783),(1758,828762947891437703),(1759,1040432681274515591),(1760,6863017558368784269427),(1761,12550840467),(1762,16644980823),(1763,138549270880401),(1764,932341891634348167),(1765,932341341542989959),(1766,1121523314097201318),(1767,9298262516566905512115),(1768,788225053955334286),(1769,824254950418817166),(1770,1040455772226789511),(1771,15369650290),(1772,7158165463545855164550),(1773,7600923328665922953231),(1774,62266763971508573785415695),(1775,10537304157),(1776,13023910258534722691104),(1777,279803768724178326555694850080),(1778,138553096355871),(1779,837748701635272720),(1780,119859250954271),(1781,138553095315487),(1782,981890284366577728),(1783,981886983012081680),(1784,16644882588),(1785,981890276178485279),(1786,100616455241785),(1787,6491118844266153468700924303376398),(1788,16644489372),(1789,15571148995),(1790,1026923531660001448),(1791,1103507265045233832),(1792,8043618165941666365471),(1793,76472970706749495696400532),(1794,16913031302),(1795,2064579),(1796,134704469901469),(1797,55617266144289887205113992),(1798,1117012562408857631),(1799,9150639005139001606187),(1800,23878388113937700028153887),(1801,136355683876942),(1802,16107659376),(1803,5866767257255587995782),(1804,12482994207),(1805,1044962122311082153),(1806,8634098644228005576842),(1807,1067478468093370536),(1808,136354878177310),(1809,7674750846159474008206),(1810,16913318102),(1811,981890284365807647),(1812,1026919682966642856),(1813,138549069045819),(1814,16912924787),(1815,601707776203323071159241900200),(1816,981897979068268603),(1817,9150639005135377129515),(1818,136354073067610),(1819,833253902531109015),(1820,127008761061545),(1821,1008893188419747873),(1822,614090803558139169737283010694),(1823,8855491099955487432747),(1824,16913465526),(1825,7600896314764337471503),(1826,128658296430698),(1827,119857371906107),(1828,119859250970780),(1829,136351925583930),(1830,8560118009301033877543),(1831,8486186877131357364311),(1832,8670956114573656211590),(1833,1117012566838542367),(1834,138553096126523),(1835,138553096355998),(1836,9298028306845622665361),(1837,864774697848676383),(1838,711652310518341665),(1839,136355549462640),(1840,8043591158639565955103),(1841,16644751516),(1842,1080966172667240479),(1843,711652313672720417),(1844,1080949678986109007),(1845,1080983769819512863),(1846,91277847339953085911261201),(1847,9150422813660022513722),(1848,127558852329543),(1849,1094503917571096749),(1850,2195529),(1851,1135024764042879065),(1852,8043708236831480209423),(1853,1135035761440448555),(1854,1134990675490906129),(1855,1134990678645547041),(1856,601708681643106455508897849408),(1857,810735904394248338),(1858,981868285610156056),(1859,869295894763380881),(1860,9150593986187239162008),(1861,16242229369),(1862,134156727894211),(1863,626472924476817994559859818664),(1864,1135039054002921551),(1865,136349106462736),(1866,8929151952371149709393),(1867,71334740848004539675320465),(1868,129754184654891),(1869,279803768576604378913216659487),(1870,1135020363379122257),(1871,16644980966),(1872,599232500034174211926862971030),(1873,67705712670180088998838368),(1874,16241623161),(1875,127008962789574),(1876,136355548913776),(1877,131956831314032),(1878,133057014972528),(1879,133056343687246),(1880,1040450275608486038),(1881,1058470170803527819),(1882,264946674421302474197661204494),(1883,569521333595312034896233693334),(1884,74961665925842512922214550),(1885,133605361377430),(1886,69823878775441777262977166),(1887,571997215260455925765106925736),(1888,119310837670039),(1889,869295894964707481),(1890,1753209),(1891,7158178974346951868550),(1892,1135030265761964121),(1893,74962256293718160435437736),(1894,1040432681274704047),(1895,968376736571383955),(1896,12987016787981636984849),(1897,8855477606204808044710),(1898,1581212),(1899,1094503916765896843),(1900,914327493124669579),(1901,824255500577480843),(1902,1094492919300546707)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7214acda50e21 0x1aaa14dce5b1cba 0x3774106429f82ae 0x56c64842d1840e) (w 0x56436742d398ba 0x255c51f43cb8f72 0x57c51d479784b2 0x95c0738a389303)) (q (w 0xe5c10089d29897 0xd8c03b82170a22 0x54c39b4c9183de 0x25e60b2897899df) (w 0x1fba68bc0e1158d 0x1b453a4ddd99de 0xa1c0558b3294eb 0x3b861d18c889dbf))) (q (q (w 0x3b8e05084930b71 0x2fa24abc957168d 0xef41ca4ee597d6 0x118422f841d11f2) (w 0x37f2773c06506c2 0x22da6fec2c503ca 0x3b44574ee98142 0x1e5e3cb8e9e9dd7)) (q (w 0x1ae439682911b41 0x3b9a776c56d0dc2 0x17b409c4ee78022 0x8841d1805f0b12) (w 0x24f405787069ddf 0x23ec30c861d0bce 0x30c2b686e10522 0x2be77482f30f2e)))) (q (q (q (w 0x231230cc31116b1 0x2be24980af0ada 0x56414d86d5178d 0x3ba405080af028e) (w 0x2d6607088ae815f 0x622057c797015e 0xb143cbc2c304ae 0x37d66fa88fa9de3)) (q (w 0x368a6d8c0e11b61 0x2bc70a4da381b2 0x1f6c623867c815f 0x1aac09187df1dce) (w 0x1c7426f843702ea 0x1f8c3f287b90da2 0x15b445f467d8186 0x3b9c7778826917f))) (q (q (w 0x3bb42b688690e5a 0x3bac079867d117e 0x2bc1798ee30142 0x19f65ac80c3001a) (w 0x260c35584df0991 0x23ea5acc0530fca 0xa446f04eeb8c3e 0x15b446286e1093a)) (q (w 0x187c6fa46e18926 0x1c1c17988b30d0a 0x82c0d286e102ba 0xbcc5ac85891186) (w 0x1d463b86a500a6 0x28409f814500c2 0x161477548b3801a 0x88424e87870cba))))) (q (q (q (q (w 0x14e42e788fa96b3 0x173e11085830b0e 0x2bc33e88b3117d 0x37d623d8706917f) (w 0xd2c1b08e9b104d 0x173a74dcdf508be 0xf6430c88270746 0x10ac1d48421084a)) (q (w 0x21a43968e9b0852 0x22cc45f88b70ada 0xbcc77180a10cfa 0x28f434e467d8022) (w 0x54c0ac883b0cfe 0x22ce0a388b702b6 0x19f214fc29f0da1 0x380a33ec0a11166))) (q (q (w 0x5bc08948b3807e 0xd7c5b048bf8162 0x57445886e09c07 0x1f2c4868a3b1302) (w 0x3a7a370c707109a 0x1b846fa845d07d2 0x24366fa845c8dc3 0x3b8c2b686e10ca1)) (q (w 0xbcc774867d015e 0x1b8605888b2815f 0x1b2431b8da3027d 0x22cc51d883a9167) (w 0x2bc0a3815302b2 0xea2057c67d1dd2 0x19f6214842b0842 0x22ba057c0af1145)))) (q (q (q (w 0x20ee0578073123a 0x388449083e31219 0x238c74588f70ada 0x2bc771883b136e) (w 0xb3c2c28538815f 0x20ee0738b468b0b 0x2b2451cd170d91 0x2b2c76e8405021e)) (q (w 0x39c745825b07ce 0x15b43288493115e 0x3e415c40af815e 0x228c6ec8191032a) (w 0x18e6206863901f3 0x228e37b81530dd9 0x22ce3ed81530e45 0x1cb2490c21d1999))) (q (q (w 0x18da68bc7e502a6 0x3a7a6d1c74502a6 0x131c4a24df59492 0x20bc26484c5898a) (w 0x1b0402980750762 0x1fb41108da5123a 0x1f4c457890f0142 0x215438788830f2a)) (q (w 0x243e05788911bea 0x1cd41d1805f1b09 0xd94076882f1c1e 0x28346c3834b06c2) (w 0x21dc4578e9f121e 0x37d444887950442 0x1e5605780a10fda 0x3a7c073825b1471)))))) (q (q (q (q (q (w 0x2bc3ca8687115e 0x3bc2487c9b70f2b 0x243e057890f102e 0x394a4a2c2670265) (w 0x22bc6828735121e 0x1c3a487c0af0f2a 0x34ec527856908f6 0x11741b284af17c2)) (q (w 0x3a7c48783e3141a 0xae2487c0af115e 0x2b40d5826b021e 0xf9c76e8acb050e) (w 0x22bc74f80e704b6 0x2843ca890f0d0e 0x169c38840af815e 0x102e20581328f2b))) (q (q (w 0x33e2487c15d0cfd 0x2f861f7830107f6 0x2db267cc5a7112d 0x15b44264b6d809a) (w 0x255e12b89569beb 0x1f525f0cbe117b5 0x3a6e0918e538b4e 0x3882771c17b025d)) (q (w 0x169c0574ee98246 0x3b6a775c56d110a 0x365c3a94edb8462 0x48c31b4d9783de) (w 0x27f46734eed8e86 0x6340c481950316 0x3bce2d388569ddf 0x3bd611881ab0429)))) (q (q (q (w 0x13477bc00d1841 0x3be64f282c51de2 0x2b4277dc9b71de1 0x2ac5554ad1801a) (w 0x30063778c009557 0x24da77ec3b50725 0x56434e46398c72 0x27643f7493782b6)) (q (w 0x3c063a684869dff 0x1f8a093c1270ded 0x2262395c72b02a6 0x3bac0578f038b4e) (w 0x1b040af870e9e0b 0xb14024891c9e0f 0x2d4c52a4ef99df2 0x16a439b4f0986be))) (q (q (w 0x3c360db86769e17 0x98a787c14f0d85 0x6640cb82831aae 0x3c4625e84f91972) (w 0x1c5f983ef1455 0x2f2e0038bca97e7 0x153426c8cb90505 0x11c4388428397f2)) (q (w 0x1fc772446f88de 0x3c4e02583989dcb 0x3c5612d83e70aa9 0xe4a78bc4010229) (w 0x107a78cc2e305ca 0x1c4278dc2e705c6 0x36415c4f1d82c6 0x61c0c58dd9050e))))) (q (q (q (q (w 0x2f7278fc1950322 0x8844a74bdd81ce 0x3a9c5c4494f91f6 0xbe417188de9713) (w 0x12d60c684b51e3e 0x2e145e1818d17f1 0xf643034ea7863a 0x1f1e55687c69e43)) (q (w 0x3bda6b7c21d1add 0x205c1854ef786c2 0x3c8e220843f10ee 0x4ea792c4411e35) (w 0x5543624f2781d6 0x39450c4f298d3e 0x1af40aa86e49433 0x289e0c98a269e57))) (q (q (w 0x3cb60c381911a01 0x289a797c0310289 0x3c6c5fd4a27831a 0xa2c3db4f319136) (w 0x21bc407830a9e67 0xb9c00a8bd29e6b 0x67c3ba4f3785d2 0x1baa79cc1a10336)) (q (w 0x9ac0604f3b8516 0x3ad2060c1150236 0x20c442b8e7b00b6 0x1e6a75ac88d0d86) (w 0x3ac4a34f3d851a 0xa42124f3f81ca 0x53c34f4f41805a 0x20bc2b688269e87)))) (q (q (q (w 0x10947a08326904f 0x222a7a2c0ed123a 0x126a7a3c7af0ae2 0x56c24d4f49828e) (w 0x1ca27a5c8650fde 0x35fe73386dd1afe 0x1f9a459c8b31041 0x1f7a733c85d02a6)) (q (w 0x1cba7a6c72702a6 0x52c3624e679cce 0x2fc65f887de9e9f 0x19b415e851b0a05) (w 0x223421484990ca6 0x89455c45038ee6 0x2ae602d8d848a37 0xf2a7a8c0eb1799))) (q (q (w 0x1f627a9c147125e 0xc042434f558296 0x321c24d4f5785fe 0x1ada643c3a500b6) (w 0x24de49b86dd02aa 0x142c193854d14ed 0x121c1c1837b1612 0x3b4210842507fa)) (q (w 0x87c75a4a779eae 0xaec75acced0d86 0x3d6e2bd88849eb3 0x390422a80ed15e1) (w 0x1b0c7a586530c92 0x20c41a6886519da 0x251c5978f5a95e3 0x57c5918da50f6e))))))) (q (q (q (q (q (q (w 0x3d2c3614af195e2 0x39027a5c86519da 0x16b4578888d14ee 0x28642d9848b08c6) (w 0x211a2dac5b510ae 0xe0c7804a779e9a 0x18e2578cb09095a 0x10340dc8b41199a)) (q (w 0x16d62da8e549e03 0x1fb2327c9bd0c9d 0xc346444e55916e 0x1a5605386949ebb) (w 0x1ec27afc2250d71 0x39027b0c87f0af6 0xc5c2128ae70b5e 0x215c43d87111272))) (q (q (w 0x341479982ce95cf 0x197411282f30c3e 0x3d2437586c31eb2 0x1cdc0a3815d02be) (w 0x219441883a30246 0x36c3754f5990ae 0x17640308159027a 0x3d6458986531e96)) (q (w 0x1cdc50c8b2f128e 0x2bc4446834d0246 0x118c573848b10ca 0x224c3f788571062) (w 0x16bc5514f4b8b6a 0x15ec3db4f599e96 0x3d5c71588851e8a 0x3d2c42b8f591ec7)))) (q (q (q (w 0x1b0c4ef8e7c9e97 0x286459789471b4a 0x2c4c32985d91c56 0x2194578888d069a) (w 0x215c2318ae70916 0x16d641885b51126 0x16d47b185b71e95 0x153414345b590ae)) (q (w 0x2bdc60a802b15cf 0x1cba715c40d0c72 0x28ec5914afd95fa 0x30ac0f78c269647) (w 0x30ae28885970b1e 0x39f640f83a310a1 0x21ec2da8d2d0e21 0x48c4ef87369e97))) (q (q (w 0x3d5c245844f10ae 0x122e7a585b50806 0x22341a685310a05 0x1bac0ac88571062) (w 0xf5a281c4630892 0x191414580fd07ea 0x109c2e487b70186 0x14c186801f123a)) (q (w 0x140c4498a5d1142 0x49422a873707aa 0x1034446834d0246 0x20c440c87730a8a) (w 0x267c32e85e910ae 0x56424c86530c92 0x118c21484490dd6 0x8846da853887af))))) (q (q (q (q (w 0x30ac48e82f300a6 0x16b444983a31cae 0x19742e98f5716ee 0x56424c8657139e) (w 0xaec418857b0f6e 0x10a423184490dd6 0x122c1eb8af1110a 0x121c1b783830fde)) (q (w 0x16d443d88650806 0x16c424543d79e96 0x3b45e943d787ae 0xf5a1faca190842) (w 0x315c43e448b8b52 0x162e18c858a8a07 0x12ec0cd84bd1661 0x10940298ae08b6b))) (q (q (w 0x140c076891d069a 0x21522f4c463116a 0x17a62f486459bea 0x36ea43ec5a707ad) (w 0x2472570c1b915ce 0x2cdc31c817d00c2 0x2cbc50c840d1bf2 0x2b9e2e78b588c73)) (q (w 0x1c0c63b870f0e16 0xbcc59b81650dee 0x2c1406d8df915c2 0x2cdc6fc46398c72) (w 0x22d231cc639028e 0x122417f8c2b9e8a 0xf5c31c84af0ed2 0x256231cc87d0916)))) (q (q (q (w 0x2c1c18b842501da 0x2c4c3294c57904a 0x3d1c4cb834d0bb2 0x277c36f4db59cbe) (w 0x21dc3f18de30522 0xc5c5838f3510b2 0x3b4570842505e6 0x120c32784631b6a)) (q (w 0x15c437446df890a 0xc3421280db065e 0x194c31f84971142 0x56422a8b130c9a) (w 0x3d1c4cb83a3069a 0x51c59b8e5f1326 0x193c1ea84630dbe 0xcbe62b84850906))) (q (q (w 0xc5c21280ed1c69 0x122c197884b160e 0xcbe1eb863910fa 0xfd41ea85e9104d) (w 0xcbe15d832f095e 0x391a1fac8a30e05 0x29c2aa45e9865e 0x2bf231cc42117a6)) (q (w 0x305c79a464d8246 0x194c46585d901c2 0x38c46da864d0c92 0x120c32783d51212) (w 0x3ba423183d7090a 0xc5c49886dc8907 0x1f843948b070296 0x264a327c859132e)))))) (q (q (q (q (q (w 0x1094070897502a6 0x1cac14d8b07062e 0x54c469464f8c9e 0x193c36fce211caa) (w 0xcbc24583d70906 0xbca241c87d0bd2 0x161410e82211e02 0x187c4e78acb109a)) (q (w 0x197432b8e350ada 0x21447a683a30bb2 0x207c42a87df108e 0x122c197887d0906) (w 0x8dc10c432f88c6 0x2c406a81148907 0x193e2d08b088bd3 0x2302245c48b0e05))) (q (q (w 0x1204431832f0c9e 0x1222451c48b07ae 0x2c2425683830ed2 0x2bf617f8b708913) (w 0xf5c19784891856 0x2dc672388a30926 0x24742d38f41015d 0x228c197864f116a)) (q (w 0x193c1eb4c2b87ae 0x1c8c1d1873098af 0x1c9639288769beb 0x3832588c0ef1621) (w 0x1c945838b111dd6 0x30ac62b88b51c42 0x228c19783d716e2 0x228e79486f6865f)))) (q (q (q (w 0x1f825b8c1531c41 0xcba14fc937053e 0x3382197c3d70b4a 0x2c02492c25f124a) (w 0x32240928c430b82 0x1c4c397856d069a 0xe8c32682df0e6a 0xf5c2d5832e85bf)) (q (w 0x140c57f84f6865f 0x317c0398e2a8b83 0x2f9c57081111476 0x125c32986490b82) (w 0x3842148a7518ee 0x17066fc86fd1aee 0x247434f8f151931 0x7742828c870952))) (q (q (w 0x1264329866d069a 0x19340a3867e8c9b 0x170417987091aee 0x118c2458df90dfa) (w 0x2bf4227887d0852 0x122e197849f0806 0x127c24584891be1 0x1226380832f07ae)) (q (w 0x14c64c8d0d1b09 0x7744848821123a 0x216c4d882f30442 0x35b44cb856d080a) (w 0x2302245c86310ba 0xd0c19b848b1976 0x1f8442f8b0711a2 0x21f4197885910c6))))) (q (q (q (q (w 0xf5c24484850902 0x6140c185048917 0x18c409286250b7e 0x228458082db003e) (w 0x125c329899f0cda 0x130c1a683a314ba 0x22d47a389591cbe 0x12646f082f2803f)) (q (w 0x209c0ac82911362 0x1f6c417882b0dae 0x2bc3448ee8824b 0xaf44be41859362) (w 0x32646b88c77092e 0xaf6231891d00a6 0x192409182df11d1 0x397424c8653133e))) (q (q (w 0xb7e231840d057a 0x2974029891d188d 0xb7c3f387e9069a 0x1014092818505e6) (w 0xd0c1a28337003e 0x118c206844f0656 0x7e20184290a8a 0x26f439284171711)) (q (w 0xcbc00f88d10976 0x1224242848110fa 0xbca00fc48b07ae 0x48c71082bd0d12) (w 0x32ec45a8405015e 0x10a42278345066e 0x2c2439241258806 0x7c09288d1097e)))) (q (q (q (w 0x120443e832f0916 0x7e1eb8489090a 0x213417989b11c69 0x1b6c148856d1bc6) (w 0x23441a1833717e2 0x1f7c4238851160e 0x7c425881f10aa 0x21f42448481090a)) (q (w 0x7e19783d708c6 0xb3a092c9b105e5 0x16ac00f41859742 0x16941eb401f87ae) (w 0x3c94243401f803e 0xaf617d82fd1b52 0x3cdc60d81230e41 0x103415d801f0ff6))) (q (q (w 0x1bdc7a786ec803f 0xcbe11286c285bf 0xb0a1a2c01f0de9 0x7c3ea43d78a9a) (w 0x12167ad87b6880b 0x1aac1a683a71571 0x12266b887e70fd2 0x122e12981df0d2d)) (q (w 0x1dfa24bcdab1949 0x16b4720449f936e 0x7c3ea8a490b83 0x115402a809e8c4b) (w 0x194c4cf86490716 0x1a841a683a50936 0x156397871f0e26 0x27e162848b0585)))))))) (q (q (q (q (q (q (q (w 0x28fa245c1bb1701 0x3902324c1bd01de 0x1c6a326c4051492 0x1ee43e281531ea6) (w 0x1c4e0b08bc68d13 0x1b2243ec34d1879 0xe8c44348c19b4a 0x2466191891891d3)) (q (w 0x6ec6a384ef013d 0x37324bec4bb093e 0x25f43ea4a5d835e 0xc8c0dd84da92fb) (w 0x1f544be849f14eb 0x1ada4bec64d003e 0x82402d86bd1bc6 0x122416786171186))) (q (q (w 0x3a0c6d281471ae2 0x166c14482af194a 0x27bc0fb82c30a92 0xbcc2108b551a62) (w 0x7943bf4ae183b6 0x2a6c52482c515c2 0x1f5420f84cb1062 0x189438885af12fa)) (q (w 0x2b863268463003e 0x1b5c0ac86611811 0x20843ed882b0f42 0x221c60486e28cc3) (w 0x19b469187e70f5e 0x126432e86530c3e 0x3a0c0ed814710ca 0x229c21484a9058a)))) (q (q (q (w 0xe341a688e88dc7 0x250c10448e9871e 0x1b8c33048e991d2 0x16bc2318a4905e6) (w 0x2b84224842916aa 0x1c44326897d0faa 0x1f541eb801f0c4a 0x125c16143d7803e)) (q (w 0x31dc4a08c08892f 0x2f1c0af86d7028e 0x2ae2371c82b13be 0x217c35b834d1a1a) (w 0xa24726494190ba 0x187c2e982cf040e 0x250463b8f490cba 0x7942448d6709de))) (q (q (w 0x35c4020891b03b6 0xb0c1628147048a 0xbcc4ef8bc702be 0x152c70d859a8083) (w 0x152244c4ef194a 0x30c6b88c3f1b3e 0x71c0e5842114ae 0x166c26a854b034a)) (q (w 0x359c2778489055e 0xb1448d804903ca 0x16bc23188a70586 0x1044328bb1060e) (w 0x16bc3ea88311762 0x156179830708c6 0x141918bc309b5 0x1563ea8a4900aa))))) (q (q (q (q (w 0x1b74110805f1881 0x1e9c42f85f30e52 0x32450342af8fc2 0x12263d887310dca) (w 0x378c25b82731b19 0x14ce0c082210a66 0x14cc26b8f5d0fcd 0x12241d182d1034a)) (q (w 0x194c2e985f5133e 0x13bc15784990cba 0x76c0f281471ace 0x1dfc00682c51d06) (w 0xbcc3308bb10986 0x1042248a490852 0x2ec452482f30cc2 0xaba020c4490852))) (q (q (w 0x1f8439486dd0296 0x25046758208855f 0x35c40a281db00a6 0x51c0af80eb058a) (w 0x362413b8d7c8a67 0x17ce1d1873700be 0x12242f9861305a1 0x194c2e985f5133e)) (q (w 0x14cc15784990cba 0xbcc3308e83028e 0x118c02080070c92 0x10a45d883070b5e) (w 0x121c3ea80550892 0x3d5c4be83d70e9a 0x1c4400f864d0b5e 0x2bda020c8570c4a)))) (q (q (q (w 0x13e466c82c30a9a 0xc8c0dd8a7509b2 0x23a202ac7d5093e 0x3b0c10e823d1872) (w 0x125c20f82ab061a 0xabe17982c503b6 0x109c61c830d11d1 0x3b0c082821d047a)) (q (w 0x113c0b882ab0256 0x20c443282af0806 0xb140ed82c30a9a 0x51c6da42af85e6) (w 0xaac71c8ec285a3 0xb0c12988a71d06 0x5c422782d087af 0xabc3a6883107ae))) (q (q (w 0xabe524871308c6 0xabc68d85711275 0x1dfc16281e51492 0x1543ea82c304a6) (w 0x7c31285b71eae 0x113a02ac7110082 0x2a6c213840301be 0xb0c2a688de855f)) (q (w 0xc8c157801f0faa 0xff424383071eae 0x1042db8f57055e 0x215c02a83230c4a) (w 0x622020c0410b62 0x104242405583d6 0x10600f87d51492 0xabe1c1837b1319)))))) (q (q (q (q (q (w 0x2a7a168c1530bb1 0x1c62183c3fd0806 0x1e843d887a705a2 0xf5e2d7864c85a3) (w 0x7c3e5857b0f31 0x12261eb804115e2 0x125e43f81a70f61 0x378a299ccef0bb1)) (q (w 0x14ca2f9c1590516 0x1bac30689df127a 0x8840d385f3040e 0x1fbc44288650f6e) (w 0x14440ed88931062 0x122415782f30b5a 0xe0c326871108c6 0x2bc4183848706f6))) (q (q (w 0x16c41eb8f570082 0x34ac47e42af8c9a 0x101429381f11aba 0xe0c1bd850b0a22) (w 0x3d5c3268307090e 0xabc02083d715e2 0xabe0f78d2a8083 0x1d021c1c64f0081)) (q (w 0x15c443b43d7803e 0x8847088de2880b 0x1cd2244c8910e6a 0x1c62293c86302a6) (w 0x27a299c7a702a6 0x13c624f891909e2 0xa342b88de31121 0x20ba146c9df0dc6)))) (q (q (q (w 0x265414685710912 0x101458384f105e6 0x1042d3848108c6 0xbcc2148b58851b) (w 0xe8c32984f11626 0x1ec4168834d160e 0x1eac3d387af0046 0xa343d287a10f6a)) (q (w 0x12041eb84631612 0x1042d085a71bf2 0x15c4293428d916a 0xf5c0a38bc70a66) (w 0x1046fc8481051a 0xa3602085ab1326 0x3a3a168ccb50e5d 0x169414643d79a62))) (q (q (w 0x24c41e5428d8082 0x194c775849b062e 0xe8c3e98b131622 0x378c09287ca8797) (w 0xcdc36782910ada 0x1f3c1e584470686 0x2c1c3e285a70d12 0x1f341a683450902)) (q (w 0x1f0c3df87d30f72 0x10400f84630f92 0x29241464125851a 0xe0c47b4125824a) (w 0xa34524801f024a 0x7c2d58040803f 0xaf200fc0410b4a 0x7c17482e70b3e))))) (q (q (q (q (w 0x1067a186ec803f 0x7c54f8307196d 0x15c42bb8894824b 0x1ecc2b587b4851b) (w 0x34b459442bd851a 0x39c0c443079272 0x31221a2c287192a 0xba47464383839e)) (q (w 0x10166c187988797 0x38ba244c0331a7d 0x1aaa278ca4d0aba 0x864179459f8292) (w 0x17ce02c81388b43 0x14e2312c5a50e21 0x15c09c46498c4e 0x193e1a9894a8c9b))) (q (q (w 0xedc0328b3d1d4d 0x2f2a330ca0f1296 0x89446c46898052 0x1bb62d887ea8dc7) (w 0x3a9a397c5af07a5 0x175446c474d9e82 0x884708822111f6 0x2af41c645d580be)) (q (w 0x1e962d288968f33 0x11c4183428d851a 0x18b42ee8050860f 0x17760af870c80a3) (w 0x1ebe1a681dd1b09 0x223a43fc93f0939 0x55437348e98b5a 0x1ecc14482a515e6)))) (q (q (q (w 0x183a47ec225051a 0x2f9c0d287931a82 0x1ecc11288fd050a 0x23f669c86bf051a) (w 0x6e43c98d410415 0x24c614687b3034a 0x350449dce710719 0x24cc26e8931105a)) (q (w 0x186c461899f139e 0x89469c882d0c2e 0x5b459149338d7e 0x2ab44c384b29283) (w 0xa1c5178d33039e 0x225a4bec1b917ce 0x1941cc49878b52 0x267c3cc8138931b))) (q (q (w 0x9346a947998bda 0x271607389c4932b 0x1ecc02182210fd5 0x295e4c38861051a) (w 0x371255ec5ad1085 0x2740674ae18f4a 0x33e09c820b0042 0xa12578c0ef1629)) (q (w 0x81c75b81a50546 0x2bf610281db03ca 0x2aec2cd85a51a6d 0x2bf41624aff850a) (w 0x214c773889695fb 0x1b9c56f882c9613 0x22542e784370746 0x210421487a51d3e))))))) (q (q (q (q (q (q (w 0x10c3f5815315c2 0x2184399828d0f66 0xdc42f245cf930e 0x17c1c780cf0f32) (w 0x267c186831d105a 0x185c21285ed1186 0x161c37382cf01c2 0x21c474f8895086e)) (q (w 0x2b8442084291022 0x1ecc02187eb02a6 0x261c4308733051a 0x33e02f838c8087) (w 0x173c44785ad0085 0xe7c233849a8087 0x10841348d3686e3 0x1faa233c5a50502))) (q (q (w 0x1bb414687b30142 0x1796073865e8b9f 0x1792376c9a71885 0x73c5a745e581de) (w 0x1b9c14888d88f33 0x30c07087330536 0x261c4308be71ab6 0x225442185cf059a)) (q (w 0x85410e89b300a6 0x1ecc3d28e9f0372 0xa6c46c4adf851a 0x30c07680e10e66) (w 0x261c430828d0f66 0x1272589c5cf059a 0x2bcc30e8583127a 0x1afc0ad83b1059e)))) (q (q (q (w 0x31241158229111e 0x2c4c14381cf04ca 0x14c10e8adf0512 0x261c43089b3042a) (w 0x6e444a88430b9e 0xa343d987a51d3e 0xe0e0fe838295bf 0x1c340998b07112d)) (q (w 0x2ccc25980a315b2 0xc3a589c1df03c6 0x225c2d3888f0746 0x26c476f831d105a) (w 0x21cc15081d512fa 0x210c166898710c2 0x9941c1821900a6 0x6e41428adf050e))) (q (q (w 0xa343d987a51d3e 0x2c4c624497d8b9e 0x2b7c409887312fa 0x6e4142828704ca) (w 0xa343d987a51d3e 0x1ccc03686be92fb 0x8644be815302b6 0xa1414382650706)) (q (w 0x6e42e7898710c2 0xa343d987a51d3e 0x8dc35f438395be 0x2364765882d00b2) (w 0x12cc10e8a0f0522 0x1ccc373829b0f32 0x7ac0f78ccd009a 0x179407680e10092))))) (q (q (q (q (w 0x6e456f83830186 0x1e9474f8843112a 0x261c430828d0f66 0x4e21c1c5cf059a) (w 0x25f602b88c99192 0x2b7e002800d01e5 0x56439980d90dcd 0x218414687b302a6)) (q (w 0x189a589c5cf130e 0x1afa58ac1751cea 0x176c3868b151b4a 0x21843b588710bfa) (w 0x272458983830f26 0x15bc07180e90cbe 0x261c07688411986 0xa343d9873301b2))) (q (q (w 0x1ccc076884311d2 0x298a2edc28d0f66 0x21024e4ca070746 0x10c40214a6395c2) (w 0x1e4c4c38861086a 0x4845844b158706 0x17f43b5881110e6 0x1742f2876b10e2)) (q (w 0xe0c3c9805f105a 0x176c14687b314c6 0x223c52b8b148243 0xe641ce83c3093a) (w 0x261c4308065063a 0x179409b83830f26 0x1ecc53180e10dce 0x4e42f68653051a)))) (q (q (q (w 0x176c58980c30242 0xbde21882f69613 0x126c1b98437086a 0xbda5aac38b093a) (w 0x1dac2fe42f7886e 0x16b444a45fd90e2 0x18ac1fc80fd0522 0x223c17b84990bfa)) (q (w 0x2d541d183a1073e 0x21c42618b09105a 0x173c4c388611022 0x298c07086e7081a) (w 0x17bc2f3828d0f66 0x17b432985f10c7e 0x2c4c06181210272 0x272447440fd8bb6))) (q (q (w 0x214c44b8ee7105a 0xe0c3c9887308ca 0xa343d98a630bca 0x194c24c80fd1d3e) (w 0x30c09081390bda 0x2c4c4c388610bb6 0x18ac1d688e885ef 0x12641ba82f70bfa)) (q (w 0x21844088871093a 0x4e42f68653130e 0x176c58980c30242 0x23a2090c0fd1d3e) (w 0x1b9c0908b1514ae 0xa343d98a6301c2 0xe0c3c985db026e 0x214a07ec0fd1d3e)))))) (q (q (q (q (q (w 0x26ac1f984650c32 0x3a541d7862d112e 0x2c5424e8499073a 0x21cc07780e10dce) (w 0xa343d988111026 0x172c09b898710c2 0x21c42e7821f0ed6 0x15c09c85ed0ca6)) (q (w 0xe0c3c980fd0d7e 0x2af42ed8b130186 0xec458a80368243 0x261c4308871091a) (w 0x87c4e0897d026e 0x194c2f885df0b9e 0x1afc02b81390bda 0x30c1c1879301fa))) (q (q (w 0x127201bc5db1626 0xbc417a83ab0086 0x194c01b888f0242 0x87c02b81390bda) (w 0x176c09b80fd0d7e 0x261c43080c31626 0xde1c187930b9e 0x82c04e802113d1)) (q (w 0x10e2fa85d30272 0x210414988ed1d15 0x16ec30880cd018a 0x21c443985c50bee) (w 0xdc146876b1022 0x3f61f28a6a819b 0x17ac31684650251 0x190a001c0030b92)))) (q (q (q (w 0x109418680cf0086 0xdc3b5881110e2 0x17c57088410852 0x48639983830f26) (w 0x197a094c9a10935 0x1ecc4ab891d00ea 0x1eb401b8383051a 0x1c3778bda8527)) (q (w 0xbde43f82b685eb 0x19d417881dd113d 0x63c3138d8d0fa2 0x174c16782891aae) (w 0x5d43c2865d0c3e 0x1dac4388873091a 0x261c430828d0f66 0x223c52b80370b9e))) (q (q (w 0x130c1c1879319f2 0x2b847588840831f 0x63c1bac42905e3 0x36321cfc581006e) (w 0x197428a85d31d32 0xdd41d0c48d0f0a 0xa343b58871073e 0x295c01b898710c2)) (q (w 0x1afc2618793111e 0x33e42e782cd048a 0x19ec32443758706 0x23f449883311186) (w 0xa343d9876b050a 0xb3c14484c3006e 0x2b9c44a83751266 0x261c43086bf0762))))) (q (q (q (q (w 0x1e4c67c888f14ae 0x63a1bac5cf0706 0xec457383750742 0x1dac43886bf048a) (w 0xb344c38861051a 0x33e44478a570b9e 0x63e26183830f26 0x275a1bac7a51129)) (q (w 0x30d4148839f834a 0x23441fd830b0dce 0x3ac425980530f1a 0x1e0c4768a6b063a) (w 0x210c1ce83a3105a 0x21cc1ba858116b2 0x173c4c388611026 0x33e44478a57006e))) (q (q (w 0x4fa1bac3830f26 0x4840c780370bba 0xdd41c1879314ae 0x223c4c388610746) (w 0xbc4416412199f2 0xdc1ba84290242 0x28e41258ea08243 0x63e210842515fe)) (q (w 0x1b9c58a82931d41 0x1084188818f054a 0x1ecc2148af1084a 0x223c52b8037051a) (w 0x3a7c1c1879319f2 0x197a149c1210f5a 0x21cc75086ef15fa 0x230c14c842114ae)))) (q (q (q (w 0x63c14488fb0c2e 0x3a7c57884250622 0x1ecc01b81210f5a 0x173c1c18793051a) (w 0x47a178ccf9111e 0xb2c3b5881110e2 0x1e4c02e876b10e2 0x2474399405d8706)) (q (w 0xa343d9805300ba 0x37da02ec1210f5a 0x247208fc61f0ba6 0x1afc09087ad00de) (w 0x17408f865d091a 0xe0c3c9803714ae 0xa4c14687b30b9e 0x261c4308cf9111e))) (q (q (w 0x270406380cc86eb 0xb3c1448285034a 0x295c1ba87330dce 0x1e4c01b8cf9111e) (w 0xa343d985cf0706 0x31400140cd80ba 0x230c09c8915018e 0x222406686170bda)) (q (w 0x1dac40888711176 0xbc459e836f0dce 0x3a7c40987ad10e6 0x12741d684990242) (w 0x47c32e848d0d7e 0x1e4c01b8a5700ba 0xa343d985cf0706 0x218467c888f0526))))))))) (q (q (q (q (q (q (q (q (w 0xe1ba8733130e 0x1bbc4ab8b791ae9 0xc032806b0cbe 0x118c35f83750e66) (w 0x47c32e8499091a 0x218414687b300ba 0x295c01b85cf130e 0xe0c3c98cf9111e)) (q (w 0xe14981210f5a 0x2bc42128311031d 0x1ecc0018449054a 0x33e401b8383051a) (w 0xe0908e9f0f5a 0x2c8202ec4670b35 0x109402e83391576 0x31e22482a5018b))) (q (q (w 0x127427f84310929 0x24f410388a11542 0x131c461899f139e 0x185c30d861d09c2) (w 0xa2447d8de315e6 0x2044212830d018a 0x22043c98a570b9e 0x2184001882d0746)) (q (w 0x3a7c06386e7111e 0xdc67c81210f5a 0xa343d989870706 0x10c32e849c818b) (w 0x21c43998b1500be 0x1e4c52b876b1022 0x2184001882d0746 0x3a7c06386e7111e)))) (q (q (q (w 0xdc67c81210f5a 0xa343d989870706 0x1974552811e818f 0x31c0628429093a) (w 0x1eb4001882d0746 0x33e44478a570242 0x261c430828d0f66 0xdc1c187930b9e)) (q (w 0x1b9c487870c8007 0xc0a981590e66 0x1ecc4c388610b9e 0x22a408e4003851a) (w 0x22a404c4037825a 0x19404a40c5822a 0x168c2d28788818f 0x4862fa8138819b))) (q (q (w 0x4c20c7c19909f1 0xe8c561428d82be 0x59e0b3813e8527 0xbc619e833714a9) (w 0x62a1b7c5a50fd9 0xe6a1bacdcb00ee 0x3bc3a243839752 0x17fc4ff800e8743)) (q (w 0x16bc3f643ab83d6 0xebe31d838a875b 0xda21f9c2a30501 0x6e426d43f993ea) (w 0x11964f382b88863 0x1d12233c09107a5 0xa0224ac0eb01ca 0xd3444544e1852e))))) (q (q (q (q (w 0x171610582f28b77 0x172600780091a31 0x7e4002807719fd 0xd843af45cb83ea) (w 0x176e5d08f3c8b9f 0x2aca2eecf1b0fed 0x1d43c745df9bf6 0x179e1108af28bcb)) (q (w 0x37422f5c2250a6d 0x5cc09a45ef83c6 0x17f65c782f28bef 0x81a2ffcc130129) (w 0x187c2e982cf04e6 0x9d413b89d68c23 0x744029893a84eb 0x18b60d78bb30436))) (q (q (w 0xe5c1cc83531769 0xec424d46498b9a 0x19d61d1849c8cbf 0x1eda35fc06f0731) (w 0x339409f46e788e6 0x55c38c86cd12d2 0x1732377c14702a2 0x1e9c37786a70dce)) (q (w 0x1b9e3d5879f1202 0x19742e98bfd0415 0x1e9c11186ef8936 0xee423186e70f62) (w 0x1a9c5a9845f0776 0x1eac03b80650eee 0xe6c0298393073a 0x296c1f48ae88777)))) (q (q (q (w 0xe6c4f28b5308c2 0xea22dac5b50726 0xeec50686e78afa 0x10b424e43bb8b6a) (w 0xe6419b8b768b6b 0x16c40504733872e 0x86c03182488143 0x1694449476b999a)) (q (w 0x1e162ba80028eef 0x90e0c981910485 0x35ca3c4ce5b0fc1 0x3b4483478f87c6) (w 0x36943814793932e 0x283c2a08ed88f4b 0x1cc0768bed16ba 0x81e11082068f67))) (q (q (w 0x17d410481391aa1 0xcf41e947d18ba6 0x20462b980028fef 0x204e1b181ef0a25) (w 0x2f42416c0bf1dc5 0xebc29b484186be 0xfe600683f8875f 0x22b2429c16f1961)) (q (w 0x39bc33a486186be 0x3341ff85a290e3 0x3102066c47b08ba 0x3746d848738516) (w 0x22064f7814490ff 0xe3a444c0910269 0x15c4e0488f80be 0x19360a7864c912b)))))) (q (q (q (q (q (w 0x225e10e82210b41 0x227e4328c431061 0x22ee00880291df5 0x854474c22b0d2d) (w 0x206a47ec24b1dea 0x24c612b818b0b4a 0x1a82499c5a5128d 0x1e2249dc7311876)) (q (w 0xa6c36e87290296 0x1e163c283a88537 0x1e2649880ef04b2 0x337a498c93b0e45) (w 0x1134079493b86f2 0x2044442444d967a 0x373c205856692af 0x3b43d6440b8e22))) (q (q (w 0x12f46fe498784b2 0x9f44c384d5155e 0x294412c84b30f12 0x204442d49878f12) (w 0x281c4d3888e9023 0x2abc54f87ac9343 0x7c40f284b30d2e 0x163c2608011058a)) (q (w 0x92c69b85670602 0x159e12c85a50f12 0x9f40f588bb0435 0x1cac42c48bb8f12) (w 0x31dc686885e8e57 0x20c44e48810934f 0xfd24e4c7371d5a 0x2fc4e481470256)))) (q (q (q (w 0x10a43d680e10876 0xbcc061859b09aa 0x24c61f49c98966 0x371c07949e9828e) (w 0x2d4c1e68305162e 0x13402489db012e 0x24c252bc005064e 0x30e43e888c90d0a)) (q (w 0x7444f48a571ae2 0x1a5c27984ef03ae 0x272426e84bd0b26 0x76c02481e503e2) (w 0x22ec1798567058a 0x9642d885af0b4a 0x9e4061824b04ae 0x261c2d6878904fa))) (q (q (w 0x1a5c277895689e7 0x1e24125825903ca 0x159e16284bd0b4a 0x166a3e8ca510f11) (w 0xe6c2de841b0816 0x9e41628049009a 0x159c25984d5000a 0x1e2427985a50fa2)) (q (w 0x12ca12cc25904fa 0x102e5fc8a0f06c6 0xe32279c6550931 0x3c643f94567881e) (w 0x1e261d3838c8cab 0x1f460e489e71acd 0x31c2090c0530241 0x6e46328005182a))))) (q (q (q (q (w 0x34740f789b28fe7 0x1fc5f580ed1a12 0x24c62d287d49177 0x255e62781ab1959) (w 0x261e17182e50735 0xde61cd83790731 0x217c44e89c10e51 0x1b0c4be87369393)) (q (w 0x199455b49e99cf6 0x133c55d41c18382 0x199612c8284899f 0xc741f380e7084d) (w 0x10ae215849c94af 0x2bba332c66504fd 0x3a40a24a638602 0x2cf45884ab380f2))) (q (q (w 0xa8c3324ab78616 0x12fc70f4abd8362 0xfa41f180f295c3 0x2bbe4c689aa95d3) (w 0x70257ec2211c7d 0xaac16b41b18362 0x10437b41c1847a 0x2bfe21c8f228083)) (q (w 0x702584c5590a9d 0x1c625417782ee 0x2c460038bdc8383 0x162a589cf1b1785) (w 0x52c439458b85fe 0xc261848a6290e7 0x1862531cf1b153d 0x68c2e4461985c6)))) (q (q (q (w 0x17260028aee8347 0x49254fc07f17a9 0xe9c26441259e36 0xa0e1418a6a8993) (w 0x162a577c5811dd5 0x44420458b8606 0xbd607382f49083 0x13221d5c0730755)) (q (w 0xc7414144c980b6 0xd0e1a18f108507 0x2258ac4290ce9 0xbca5aac2ab054e) (w 0x87c4be4b5980be 0x2de649e867496ef 0x2162376c6ed0271 0x8744df4b818b52))) (q (q (w 0x2e862e68bba937f 0xc740028ebd1625 0x2ece5ff8bf9182a 0x29ec0248f410325) (w 0x22b45c58396976b 0x11565858454915b 0x1af219cc339099d 0xd3442b44cf80b6)) (q (w 0x12c5a94b0b911a 0x2eee34a85529717 0x64a5e1c42d14f1 0x2225e5c0ef01ce) (w 0xa443e94bd18a5e 0x369c0f946cf8d9e 0xf9c12e855497ab 0x2a9e0e38aa684bb))))))) (q (q (q (q (q (q (w 0x20a1b6c04b06d9 0x227a5eec007001a 0x227e41888931616 0xfd2585c2910db9) (w 0x2ff60a38bf18262 0x20c2293c5270fd9 0x38d2615c1dd1a46 0x15c44b348c7918e)) (q (w 0x22fa463ce35118e 0x30f439848bf81aa 0x1ca24b3c7230e52 0x21f471a4c359b3a) (w 0x21f64cb8e5f1e8e 0x197430f82cf1325 0x312606a80ac9883 0x23a2625c12f1bd1))) (q (q (w 0xdd410d48e98462 0x313e0af8aa886eb 0xdd262bce9d0a71 0x6e40698bcd03de) (w 0x144a1bacbe71aaa 0x2da2570c50b15c2 0xefc5b64c5f86c2 0x49e093870298ef)) (q (w 0x321e3f483a30fb5 0x352a3b5c1ef0ed5 0x3c4c4f94ca581da 0xa6a4f9c311076a) (w 0x295c6624cad8b52 0x452658c25b07ce 0x1f0a65ac11b04d6 0x3a1265bcd6b1af2)))) (q (q (q (w 0x53c35a4cc38196 0x53c0214cc58fbe 0x21b44068d710d7a 0x17aa66fc7e90ece) (w 0x88429b45eb874e 0x33965148b2899c3 0x252c1cc804b1d4d 0x28437b4ceb91ce)) (q (w 0xa3e14782910de6 0x7a677c2a51b7d 0x1c6464cf9941a 0xa3e14786c4991b) (w 0x14e267fc5831b31 0xcce19883330bc2 0x34022f0c4c70c4d 0x10f42104aad955a))) (q (q (w 0x51c53c4d0d87b6 0x265c75c83a30226 0x2e940eb8cb90b52 0x106c13480a31a36) (w 0x36b42aa81f30852 0x3c541f38cc90c72 0xc34191868704ba 0xbfc1aa89d1105e)) (q (w 0x1341a584ad10ee 0x44e448899d153a 0xc5c65d8b1315b1 0x2d9c6c7425d895a) (w 0x9a61ed82fd0eba 0x1b1438181590ded 0x2334178830a8c73 0x34662bb879a919b))))) (q (q (q (q (w 0x1e5a3e8c1e70fa1 0x346434487d90092 0x1e5e0a284510a8a 0xac68cca491df1) (w 0x2c9c6994d1b923a 0x14540664d1d8fc6 0x28842498ca302fa 0x1fbc67987e91ae2)) (q (w 0xa8c15087ed0da2 0xa1c524813f1a3a 0x1aac62e82f3050a 0x24740768b471932) (w 0x1f7c3cb82c4819b 0x29243f580cd0543 0xa843f540cd81da 0x332150c0ed1492))) (q (q (w 0xb22150c2a11a36 0x1d1476782570fa2 0x1f8c066802b0542 0x11e409940cd923a) (w 0xfec51780bf156e 0x2bdc6a4811118f6 0x65c64c8745176a 0xb0c53d82570496)) (q (w 0x1243cb87df18de 0x4fc3f580cd058a 0x1f8c076891d1492 0x15ec3cd40cd8fb2) (w 0x1fbc45b836e8543 0xdbe015802d18ce 0x1cea3cbc3e315ed 0x3bfc1f48745048e)))) (q (q (q (w 0x1f92123c6f706de 0x48c3dc8a490542 0xa8638e82470fbe 0x1a6628586990a25) (w 0x2e5a3e8c2a51b79 0x3a9c18e87eb86c6 0x134c2c98b88916f 0x2e4465d830a9443)) (q (w 0x33bc023803494f7 0x260c07489f71866 0xc840de80a1070e 0x6f45908b7e808f) (w 0x1a6c1bc872e956f 0x13b41908ab70052 0x15e43f28b7f09ce 0x1cbe050856f0fda))) (q (q (w 0x141421686710939 0xd2c0ee87e10536 0x27b4179839d0782 0x29246d7839b0f72) (w 0x1b4403584db0952 0x6f463387e718c6 0x11c39780a10642 0x1f945bf84ed09de)) (q (w 0x15bc4cc85790fda 0x11e05087450fba 0xa6a338c0e91a4d 0x1cbe050814713ee) (w 0x33ca55bc47d0d05 0x15c0214b918142 0xfec08a4bb5843e 0x317652487849867)))))) (q (q (q (q (q (w 0x2ed2631c5950cc9 0x1ae4402876110ce 0x51c4fb8c3e90cf 0x33143934bb58142) (w 0x31ee144866498df 0xa1414381d51a65 0x16a44494ca3897a 0x33162d287749977)) (q (w 0x6dc0028c5d18e2 0x3a0c3884cef80fa 0x374c61385a502f6 0x2c0508cef039e) (w 0x6dc10c8005000e 0x2440954c2780fa 0x86405082491a22 0x99c142819900fa))) (q (q (w 0x16b40db829904fe 0x309c03e81b718e2 0x16943888c5d000a 0x2d8213fc1b70fa2) (w 0x169443d4c2786aa 0x1f440de8e2498e3 0x139c5bf47d18b4a 0x3632677c77709cf)) (q (w 0x174c43c87731cf6 0x33bc11085390d0a 0xbcc34d8047073a 0x169433b802901de) (w 0x145248c671642 0x6f42618271000e 0x19de5bf84dd0642 0xc8433b8f090965)))) (q (q (q (w 0x2dfc25e84ed16f6 0x2c3c1418bf299df 0x2dec0de80051a56 0x346e2d28de49a23) (w 0x33bc68886770f09 0x1c67444e789ce 0x1e1601489ea8cef 0x197443386710e59)) (q (w 0x139c2d688b1093a 0xea43e88e4e90cf 0x219c273842915e2 0x82c263878690cf) (w 0x127432e85d319be 0x22c402989cc9163 0x2732458c4290142 0x16bc4588b4500f6))) (q (q (w 0xc7c10285ad1402 0x219c2bc83a915e2 0xe740d88bb69163 0xea4077831f1162) (w 0x219c10284e70af2 0x219e2d288848363 0x34f2458c3a90af2 0x6c463888b101de)) (q (w 0x23c1cc41b189ce 0x3bc18f89cd006a 0x6dc10c827f15e2 0x9fe2d685af00fa) (w 0x6c4273c5a510c9 0x6c62d7827f05e6 0xc7c3bc802b176d 0x6c43f1804701de))))) (q (q (q (q (w 0x6c60508007000a 0x1cbc3e8844915e1 0x22220d8c5af0362 0x173405c81150806) (w 0xfd43958093012a 0x2ed4035803913ee 0x374050800b028e 0x1aac24687e884ff)) (q (w 0x100461944038fc2 0x1f460028f0c8e57 0x28aa3c3c2210f0d 0x9fc397488981de) (w 0x1cbe054894884ff 0xfd44e6c5a90e21 0x302a515c0a113d7 0x165c5654bb580ca))) (q (q (w 0x6645114acb9dba 0x1b14030878a9447 0x51c1fa8159024e 0x302e3128df8976f) (w 0x2eda619c9cd0e05 0x2b9c166c703059a 0x302c38885a90e06 0x30ca5dbc6250e1e)) (q (w 0x2de25dbcbb70746 0xb3c579861d0b06 0x3845f34b798746 0x398c5bc8289051e) (w 0x333410e86250e1e 0x1c0c1668aef0372 0x14312870f0b52 0x1c446058bb70de2)))) (q (q (q (w 0xb3476a86f6859b 0x49c47f8ae6859b 0x1c3c03b806505e6 0xb3437e85310c4a) (w 0x16ac37b85a90e06 0x23fe3128df08de3 0x189447f8a0f1cc5 0x1c4437882cd0dfa)) (q (w 0x24744818e488de3 0x15ac6fc8e630e1a 0x1bc4026804b06c2 0x189438782cd0dfa) (w 0x1bc63ca870a859b 0xf9c73142cd859a 0x96c605470d8c4a 0x3072386c70d0aaa))) (q (q (w 0x18946b448ff805e 0x2ede1128af296f3 0x2ab60de8aad0509 0x302e26a81d51a01) (w 0x1c1c47f8aad1bf1 0x1c34340879516f2 0x13e2386c625059a 0x109a1a3c34703ae)) (q (w 0xa12405c3e71016 0x38745a083231da6 0x34ac256880b0d02 0x15b46fc8e630e0e) (w 0xb34312870f0a62 0x1c3a166c6f10e1a 0xb3616686251d4a 0x1bc647d893f0ce9)))))))) (q (q (q (q (q (q (w 0x1c3607580e50d0d 0x24fe1f182c517a5 0x21dc6c38add0e19 0xea42bb80030ae2) (w 0x6143f64add8afa 0x27c464f821d05aa 0x194c30f866d0a0a 0x222c1a580db0cba)) (q (w 0x357c49f84a906ca 0x5040a38add01ca 0x1c341f184610096 0x15dc00188771b0e) (w 0x15c4138857d0752 0x24fe2d38e4085ab 0x36c25189971196 0x51c1b0845d08c6))) (q (q (w 0xf8c230804b0282 0xc43b8d870e1a 0x9c42be83a90aee 0x4f216ac2d50ae2) (w 0x1bc47644a380c2 0x2b7620e8bd29197 0x169c0894b7997de 0xf9c6d687390b3a)) (q (w 0x97413486870616 0x21dc40b89fb182a 0x12b42be83a90ae2 0x9c445a85770006) (w 0x29941d18af28227 0x13743f685db028e 0x16a410e851d105e 0x204c47085ab12ee)))) (q (q (q (w 0x2de46cb87531956 0x3ac06d870d083a 0x13ec2b88bd3028a 0x22d425681131792) (w 0x15f41d485770006 0x2944386451d84e2 0x14742be83a90ae2 0x134a089c113028a)) (q (w 0x89457984dd15ba 0x15dc001857d0752 0x397a28ec271116a 0x265c1d2851d127e) (w 0x5840b187ed0bb6 0x51c06d870f1e0e 0x15f41d480e50ae2 0x158a28ec14504e2))) (q (q (w 0x2ffc5f68cd90f66 0x1b022cec0eb16ba 0x1d4e1ce83a7012e 0x187c2d58c090fd9) (w 0x1d4c1c486431c82 0x1ba402284f903a2 0x44c445834d01b6 0xbcc0a382d51c6a)) (q (w 0x33745f78317061a 0x20bc28e80eb102e 0x22d40a2870d0b3a 0x2244138857d0752) (w 0x5ac48f40458ae2 0x174c604820d1326 0x1d4c1c486430c3e 0x72c0d282c503b6))))) (q (q (q (q (w 0x11459884d5038e 0xd3406d86e91122 0xb5471a81131116 0x2fbc18682f3028e) (w 0x1474075881719ba 0x514386859d105e 0x9c42be83a9116a 0x504138893f0ae2)) (q (w 0x5ae138893e808b 0x147613881631bf1 0xfdc21a850115d5 0x185c24e865f0cda) (w 0x89457981851882 0x1ba42ed8f070762 0x222c40a88750af6 0x224402284a90226))) (q (q (w 0x14744cb814702d6 0x1162b887ed04e2 0x6162be88ab0751 0x9c402281611bf1) (w 0x348a022c141030a 0x310c31e866f0c26 0xb5471a882f069a 0x14c2b881131116)) (q (w 0x9c42d48997008a 0x1ec03a877e830b 0x205c2bb8003030a 0x1a1a0c2c0450ae2) (w 0x1ec03a870d164a 0x4fc0a3830e8a03 0x1e4386868707ce 0x19bc69189f100e6)))) (q (q (q (w 0x6141d18c430c7a 0xd3402985a9132e 0x22d40228501105e 0x44c445857d0752) (w 0x9c416a8e350ae2 0x21f20c2c5770006 0x10a409f81470b52 0x44c38686871432)) (q (w 0x114280882f00a6 0x14c416a8571116a 0xc138857d0752 0x13f46c2451d8aee) (w 0xbcc1d38223075e 0x18403984fd8d82 0x19c27e459d80a6 0x12a42ce851d14ea))) (q (q (w 0x20bc1a68053030a 0xc45a80450a02 0x222c2be83a90aee 0xb5471a85710226) (w 0x169c72f411384e2 0x59a089c2710226 0x44c720416781b6 0x1cd20c2c2710227)) (q (w 0x44e13885710226 0x269a16ac58f1b59 0x16bc43244fd8b5e 0x169473f45018b4a) (w 0xea42148449187a 0xdb40a2451d8afa 0x14540ed8385133a 0xbcc11183af1b0a)))))) (q (q (q (q (q (w 0xc5c18589471312 0x1b0c43d83db0646 0x16942108425110a 0x124c1e7851d1432) (w 0x13f42bd898b0a02 0xc228801f0a62 0xea408983870aee 0x3664105436d8afa)) (q (w 0x1fba1d7c2230a72 0xbcc4bb81610a36 0x1c443158669075e 0xdc42ec83f7086a) (w 0x251c37581570d1e 0x169436188791032 0x190c2e9861f0ae2 0xe2c4cf867b0ca6))) (q (q (w 0x14041c3853109fa 0xdb407580db01ca 0x5862be83a90226 0x1de20b5c5ad02d5) (w 0x2fe45ff8b75005e 0xdc61bc830a86db 0xc0421d83db14c5 0x22d42bd8866875f)) (q (w 0xd8c513443584e2 0x14060728a6a89fb 0x30ac414805b0d75 0x16c4089451d9cf2) (w 0x18940894531826e 0xf9c280459d826e 0x3af403d8075031a 0x251412f45018976)))) (q (q (q (w 0x154c2ae8c2c8c27 0x39430984190892 0x2cf43a5859d003e 0x10ec28082e90976) (w 0xc21a81370226 0xaec2be83a90aee 0x2454446465f84e2 0x194c2e9866d0a3a)) (q (w 0x269c6b8849d0cba 0x57c251451d82d6 0x128c2d2851c8947 0x1104214898905e6) (w 0x167425684a90a62 0xba425d8b3d0e96 0x4dc089843b0a02 0xc2be83a9086a))) (q (q (w 0x44a251c65f0aee 0x2462347c1370b4a 0x57c09d46bb8b26 0x1a3c35d82f30a3a) (w 0x14c42208429031a 0x128c32f859d0952 0x1d2c256843b0a02 0x44c17484bb167a)) (q (w 0x15dc0018435026e 0x147209dc57d0752 0x14c42208429051a 0x1674256801f0952) (w 0xba425d8b3d0e96 0x4dc089843b0a02 0xc2be83a9086a 0x4dc08985a50aee))))) (q (q (q (w 0x1f6c28d86b0851b 0x267c1c6882b0dae 0x127432e86530c3e 0x27b4029806d134e) (w 0xc34268828d05e6 0x128c09d83e7084e 0xc25685010cbe 0x10d40b582bb0aee)) (q (w 0x10ec22484410852 0x15f41d481370226 0xcbc449413b8a62 0x5ac79d828d859e) (w 0x361c64487de865f 0x128e3f187e70fb6 0x146e2be8bc90751 0x187c4cf832f0945))) (q (q (w 0x269c24e865d0ca6 0x29ac186851b00da 0x39421382d51612 0x5ac2bb800307ce) (w 0x11242208429086a 0x15f41d481370226 0x1fba251c13b0a62 0x127432e861f065e)) (q (w 0x146e0b5832f934e 0x1476603807f1d79 0x1c4428d8da5128d 0x29d4251851d0b4a) (w 0x110421484350af6 0x4dc089843b0892 0x4ec298857d0752 0x947))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,1982578),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1188999232510689289),(14,91284746525816695934017578),(15,1094496220117393614),(17,12215115830),(27,4624906907208693519405783526310024),(32,864778000343892001),(33,8782530966338077492384473463119886),(34,136350113316919),(35,7896138809285666750528),(40,450406147326279746),(42,7158178969948368552070),(46,616567288136468207895427080342),(67,927837191354318991),(68,8707921672962785788108),(70,616567892894588971334980010152),(77,15436529779),(79,1094500066327388328),(80,1581239),(87,9150666050926625734753),(90,990909026748571795),(96,534854175943384603354314457224),(98,37887480772766443279360020708420886664),(99,7674777867756701311112),(102,7932964745640181751872),(103,12322785372643577421855),(124,5030569954562493603929949803167830),(125,1072082975572320985181528924174),(126,8523382168583599734931),(137,16643448862),(140,111527207249060129654824974),(143,1072111387911702669827462397966),(144,1950137255880548374),(146,69521389070625237620080840),(147,1008911880117420065),(148,1508759207657734176),(157,68614546866183866635706400),(176,3225259687867441854286529409826830),(179,118210453299353),(181,1974327),(186,34155991763778151293124625),(187,106114214731921),(191,80273610948643),(194,16644300855),(195,873790146729820294),(196,873792345753075846),(197,873796743799586950),(198,124804368777350),(199,1117024664621220021),(200,873791246241448070),(201,873793445264703622),(202,873797843311214726),(209,8412526041763293757582),(212,1324114369164140550),(214,792729753027223687),(216,136903090692231),(223,819750800968704134),(224,8486470650642897944723),(225,532376785629993634439898587275),(226,1035927981531652230),(249,837765199746654346),(250,1053944579064430763),(251,1053937981860438154),(252,1053944578930204810),(253,1053944579064422538),(259,11142342363015744405542),(282,596754805312387332284288794768),(289,594269858843580798572375916678),(290,1080969475564880016),(291,8966176086144683466816),(300,1121499123834839191),(302,8966176092743297212554),(303,837769598330101906),(304,1089971177462849682),(305,1089973376486105234),(308,8966135551550423122054),(314,19647073926784454924361742),(319,1008920128266493985),(321,4929219814729685833611690047226006),(326,96723363809126563359162400),(327,85772108505145),(329,34155733468823776454246414),(330,138549136597131),(333,1008911880251703329),(334,986407080079843475),(335,1008911879848984609),(336,73450914547236843868512320),(340,9187311814154826997899),(343,71032767692543465094471831),(346,1116998273120780440),(347,11806208971939372072977),(350,16644980918),(357,6711361570),(358,156),(360,8634058098081557733406),(361,58034896418080613427060769),(362,9187573052624927924434),(367,864778000343957537),(376,1058466323519627465),(377,1425454),(378,8486470661088258408595),(379,240186966941167111731060932625),(387,599232802892935526924194168989),(388,1139531116678127810),(391,532377691032703401500782886926),(394,1139545412208287850),(402,963883583378350214),(403,1035941177416278150),(404,64685206127272410331078795),(407,343044507239949359195476270412760145649696),(409,279801350429790208583092281358),(412,131957033328807),(417,41210976806738123073608841993915646098),(418,532372856547274895651708911754),(419,136355549880457),(423,1837518131225526347),(424,1486246157188956235),(435,981897982156300426),(436,1053962723422486666),(437,1053962173263995018),(438,571997215260460429914624344232),(439,8966176071297988091968),(440,68916594069876203125751950),(442,4766938247725361725835215040094342),(444,113813212414094),(449,8634058125027579117706),(463,50475051297868320851886094),(464,64986847178252377344000064),(468,1753174),(469,8412557569709665673355),(470,123707944009792),(471,9187573049875075080398),(474,8892357580805304344770),(477,601708682639383818907426406574),(483,8892357580805304238225),(484,8412728724089973784721),(485,16376553667),(487,1080987069898670224),(488,932325396946477086),(491,76473745663674068514472104),(501,981902380739747986),(502,1089988771796639890),(503,1089990970819895442),(504,1089990970954113170),(505,1121496924475957398),(506,1008911880251736097),(508,1053962723153895571),(513,871582331471090706600543387680),(514,38219077857660543034895253730585075744),(517,73148535450834849361936523),(533,12987052816778589241376),(535,1117015863091470423),(536,1040455772025577647),(537,30226576990133590396829762),(538,1884215),(550,5050884557558932928429125058838662),(553,1085496717980950733),(554,12765867561265159356490),(556,990911777272397855),(562,9150449854505146450072),(563,72543814259587258091184289),(564,1040449725516931207),(567,15101305051),(577,1085463728604979342),(578,16913318070),(580,109413756493959),(581,1040428282691068039),(582,12987016787981636993041),(586,7932964730244871307328),(587,8855473083357954695207),(591,1094481374629716102),(593,65590682790645102096605216),(597,118211795427475),(599,15705358563),(600,16242229475),(601,16242262243),(602,5030631862747021704386161987895430),(610,31738103154494604124217358),(612,4169432591649756012561),(615,8855085735304879267855),(624,824258249557745814),(625,118207567044679),(626,1621361843598311496),(627,16711942240),(629,1085494518957334697),(632,5050921699085469258634026959601832),(633,1292586425544015904),(634,1117024664621465768),(635,8486470663288825045142),(636,1117024664621220008),(638,623994324019910607679446466694),(640,601708682934576767230818246815),(641,136355147202666),(652,139102919065757),(656,1085496717980573866),(659,9150593972440189042721),(660,1135039063399416012),(661,1135039063399415980),(662,1135037413930401964),(663,1135039063399170220),(664,12953313335),(665,8264961087019841667105),(671,1085494518957613254),(683,136352327458880),(687,1040418382992457758),(688,932341891634380939),(689,1117024664621293736),(690,1117027414004367540),(691,12322825909438941618190),(692,1135043461982617780),(703,15053083658781287170102),(706,911220587444230069240163860512),(708,1020099166546597742856454406176),(709,118210990121095),(719,7084198277837396107289),(720,96768164479022),(730,12986944724889504055321),(733,9150638968849547518027),(734,8486466158039661658246),(735,1769950939722170374),(736,16913408182),(737,1058448728514674830),(738,1360182748199043086),(739,1823994135250616326),(740,7674777888649368551563),(741,70730646913613845308473515),(742,8412670175645416308881),(743,986402681496395915),(744,3514655),(745,3547439),(746,34155069282441135797829663),(748,12987016787981905813536),(749,1116998272919207993),(750,14497112150),(751,8560329705974331457736),(752,540489684477075490),(753,3547409),(754,986402681496264843),(755,34155991687204313848209440),(756,65289927079803932852248712),(757,13577312604387052888081),(758,3383583),(759,1058442131310518414),(761,10551893412126692392977),(762,3547423),(763,1013430872974762132),(764,14499591248083033849922),(765,129206173704365),(766,15772114990),(767,7674687795764153901192),(768,8523413693231168536719),(770,3350823),(771,8412728724089973891266),(773,3481903),(775,34155991687194967395319822),(776,130868618297737561342558240),(777,8117405162030465523858),(778,80273610948675),(780,76472970792329436978602183),(783,3547457),(784,1094503917571096746),(785,14315123807345938333762),(786,2039964),(787,540489686490611746),(788,1058472370967634059),(789,14942313105852063088706),(790,100953829121806994521063503),(791,80273610948709),(793,120956816359457),(794,3187019),(795,711649014735487006),(796,1008911880117485601),(797,3023183),(799,3481935),(800,3514703),(802,136354878668890),(803,2892119),(804,571997215002192502084613578894),(805,3416411),(806,10551830369978246414353),(807,8523382168583667310797),(808,1035908187906162790),(810,13960241230),(812,117658348314654),(813,1099011914909311159),(816,5050891988524120531591613591462022),(817,1058460275534078091),(818,1121499123901980838),(819,1008893187613794337),(821,9335079442422691332290),(822,3383659),(823,3416427),(824,113811735699591),(826,12987016787981637378080),(827,8929061901823173116039),(828,1080944184179867760),(830,945838393240854617),(831,100616052662425),(832,85771705991302),(833,990909026748571801),(835,1116972981198831736),(836,1089990971020664967),(837,1117015867252736089),(838,1094475876802961555),(840,69823509818040105039192202),(841,2629935),(842,102266997989527),(843,1026919683100868776),(844,581900130225930512271197724686),(845,1040445877024571527),(849,7896026202252887867535),(850,864786795631353905),(857,136353804320784),(863,936862535235395729),(868,684627416971264024),(869,68916704736828746720600217),(871,9150422813657874776121),(879,9150621011632421322785),(880,5132014189020592667226374608658569),(881,279794095989244148338743451662),(883,1753143),(886,279803768244540444497489870862),(887,38385697899577824667625783032228872206),(888,279803768576604373966018437152),(895,15436791964),(905,873804443132616861),(906,9335147001365508194443),(907,5829855740962542395422),(914,16644882661),(917,7859263322892843270280),(919,1058466322848080019),(921,8412710712440176369806),(924,623996742166823858302160109778),(925,129207382007947),(926,579421832554398342737652990090),(927,819735405792378934),(928,1523770),(929,837749804301860922),(930,864771402066083904),(934,69823436044572409724002442),(936,927821796849270862),(938,1117010367413059752),(940,981864992377716826),(941,1008886590141939808),(942,133605831123122),(943,936862535503962251),(945,8634058125577939419334),(946,990879889489076371),(948,1139544311555875029),(949,594282250333222840224126910603),(950,1022417731398590602),(952,1914091971287842864),(954,138550546104488),(955,16712073328),(959,1094481374629412998),(960,972895731106570441),(961,74962330121229603585056975),(962,114363102060679),(963,279805884528870633537433624608),(964,12322933991431280402446),(965,824246703410585742),(966,1058460275534569670),(967,1035948325248590006),(968,932333094467453073),(969,1117015863561740384),(970,1974428),(971,1094495120403849351),(972,8929061901823307538601),(977,15436791990),(978,1008893737437323360),(980,15089733922307694649350),(982,16242229462),(983,264946674421302480245042307086),(992,8265105217604838694970),(995,8929264587446643253417),(1000,8634008573885799587975),(1013,1058459725174530187),(1017,571996610354788220889556443309),(1019,8855446081008154804368),(1025,1117024664621359281),(1029,8966158069546546806931),(1032,133056343834720),(1033,1058470171138973835),(1038,136353804828750),(1043,136354878570574),(1046,37222846537035059546682126439174783120),(1049,136354073329754),(1051,1121523315976298665),(1053,968376736504135827),(1054,9187573052624927580329),(1056,8670996659618042208395),(1057,16644980950),(1065,65289410557456870878118033),(1072,1058466322848489614),(1075,16711991398),(1080,7140022254965532469084536254709792),(1081,2398324453952106733582),(1087,824242854582894678),(1088,102815008710798),(1092,968389382498607239),(1095,12322780866295170981919),(1098,14508844000472858901004305),(1099,747675611052908593),(1101,1094495120471548102),(1102,8264925050529462878257),(1103,827020117424760866123944673294),(1104,12322934001327489499206),(1105,864776900563828769),(1106,136355549855856),(1107,16308986003),(1108,1026942225639678146),(1110,71637267482341324170477710),(1111,16644882646),(1112,16711991510),(1113,8265069192108837552161),(1114,16644882614),(1115,581901641900173301612312649862),(1116,8855148803293056737310),(1117,8670902060383414247575),(1118,1035947773545725983),(1119,64986551913254707258335368),(1120,48060594291948071934803992),(1121,3383599),(1122,9150621011629736509529),(1123,1117012566839050271),(1124,14508844018487257410486286),(1125,69823878766430176404488337),(1126,71032804604064704868483266),(1127,1139539912234213546),(1128,8412692696941886718105),(1129,136354878718048),(1130,6420237140058287759494),(1131,16980295862),(1132,19647110820264355939139598),(1133,12986944725439260139551),(1134,9150593986187708997784),(1135,74962256293719262832951494),(1136,1094503917638443206),(1137,15436791929),(1138,1094495670428688586),(1139,972895730972352647),(1140,8892357563211104788655),(1141,68916594069877852527411339),(1142,8523422700980246069390),(1143,8412692695292820635790),(1144,136355146186839),(1145,1657452763560935472),(1146,120960977592459),(1147,136354878406714),(1148,9335079443522806939842),(1149,11806425149669892284448),(1150,596756014607177867081553363110),(1151,127008760848519),(1152,68917073748282960456048834),(1153,133603213631658),(1154,136355549724784),(1155,136354475982944),(1156,1008893184392781883),(1157,1008926175781961824),(1158,1139537164260491366),(1159,100615985537177),(1160,16644489303),(1161,16644751542),(1162,11142315338119512449038),(1163,8855364996965891448886),(1165,8965991420966902775942),(1166,118209782210702),(1168,96218408640561),(1169,118211527385238),(1170,4381461043096104420541146531512456),(1171,1013431426891644992),(1172,1013420979718406208),(1173,1044962122311065775),(1174,1139547611231568050),(1175,118208238706841),(1176,16711630906),(1177,136898996682886),(1178,113811198836895),(1179,1008889889078911009),(1180,8412728729037172129949),(1181,129206643695786),(1182,3514721),(1183,16644972726),(1184,1013428125940572305),(1185,2744623),(1187,138548264124550),(1188,129207314825423),(1189,1040449725382910154),(1190,76473081513328474905501895),(1191,34154552733070276633559054),(1192,67705712620638843091812430),(1193,14765744323),(1194,16913465558),(1195,579424854020289055635369484460),(1196,136353267761230),(1197,117660630564928),(1198,96218878451851),(1199,8966135553199758000274),(1200,16913186998),(1201,1040432131183337622),(1202,34156139369243293977493518),(1203,4868332964279510029748641118535694),(1204,113810192195723),(1205,15100985398),(1206,932341891634380959),(1207,136353804664890),(1208,136350045757470),(1209,136353804435486),(1210,136351656951838),(1211,96218006151307),(1212,87421443268753),(1213,16309330098),(1214,14508844018487257410486289),(1215,1040455771018895529),(1216,824246153520504977),(1217,7084265876919165763648),(1218,7932924192900087103622),(1219,13893132430),(1220,96217938968715),(1221,14430003350),(1222,936862535235281035),(1223,113811198828694),(1224,136355683762240),(1225,136352328237120),(1226,968375087236817043),(1227,136354475720800),(1228,133055269830720),(1229,1139547611231699122),(1230,1094504467595583658),(1231,3383631),(1232,23879015370789649801011222),(1233,1589814654229069838),(1234,1135044010933280880),(1235,1080987069696835665),(1236,1085494517078286505),(1237,62871780463815627174445190),(1238,1035945575462789254),(1239,995408229000396939),(1240,1044962120432017583),(1241,1040432130981970062),(1242,15503745190),(1243,12550791307),(1244,1058460275534192779),(1245,116560246309013),(1246,16309330130),(1247,96218407903247),(1248,14508844000472858901004302),(1249,8670987641972487217325),(1250,972895731307700371),(1251,8412710711340798976150),(1252,326708294157513406181957256344753058005006),(1253,131956832125040),(1254,1843356),(1255,3481969),(1256,614091710584585833374241325254),(1257,1135039063399211180),(1258,1080987070167130256),(1259,19647110820272602746191886),(1260,139102919475357),(1261,6494024117452704669832),(1262,87421711753366),(1263,118208171581593),(1264,12550856851),(1265,8486484158686758821927),(1266,1794243),(1267,12550873269),(1268,5111746632279486936555646731157526),(1269,105563720744993),(1270,8633913992245169733770),(1271,12550594707),(1273,596756015640326154993389813899),(1274,14161502355),(1275,932345738918355079),(1276,1058466322848465038),(1277,129207784038539),(1278,1139543212648317098),(1279,96218677321870),(1280,1080959577744744497),(1281,1080943079768596527),(1282,15101067328),(1283,10551893420373096783894),(1284,1013428127551529110),(1285,9150688548034176155800),(1286,133605361377482),(1287,1040449725315760270),(1288,129207717552333),(1289,68917073748282960992985282),(1290,8412710711340798935190),(1291,1013431426086068363),(1292,1094493471136538771),(1293,968389931717353614),(1294,118211594494102),(1295,14698561741),(1296,1080990919330308294),(1297,1080969475833340048),(1298,1013428127954157718),(1299,76171182131329593450250374),(1300,8412728726839155589314),(1301,100615918420001),(1302,8523422703179806687382),(1303,1116998273120706712),(1304,8412728729038447247554),(1305,133605428519127),(1306,129207314825355),(1307,932356186829086879),(1308,8486326530506415587462),(1309,100616052662419),(1310,87971601719435),(1311,1094477526070509718),(1312,118208238706823),(1313,123705729622155),(1314,977398780709625990),(1315,932333094467453067),(1316,16308986039),(1317,1094495120471548054),(1318,9003105606939157643476),(1319,133605831172309),(1320,15772115083),(1321,123705729687699),(1322,1058466322915647686),(1323,8966158069548157690003),(1324,87971467567251),(1325,127007620407462),(1326,1121523314097250473),(1327,62871485216827957081940110),(1328,16711598134),(1330,15033368672),(1331,113810125070481),(1332,564565645462391544464620978314),(1333,1040449725517127830),(1334,9335146991469098057834),(1335,62871780463815627778539664),(1336,900821639964467334),(1337,1139539913509396685),(1338,1040455773166362759),(1339,8265123235304366096417),(1340,29319698112943136233275424),(1341,73450914551760238665105602),(1342,1085494518957400233),(1343,73450914556265487358607560),(1344,9150688574425945243852),(1345,8670987646369057202315),(1346,116009685147786),(1347,133603213525139),(1348,113810125013131),(1349,118209245339783),(1350,932356186828955787),(1351,8966203116541158547657),(1352,73148646149317541103812746),(1353,100953275899622719740313679),(1354,10671538209),(1355,73450914385104509913620614),(1356,557137701925110516157045162118),(1357,118761685926023),(1358,1094504467595583690),(1359,4746653365566915461932288912212102),(1360,111225344855148633803726895),(1361,16913465574),(1362,118209782210575),(1363,100617193595030),(1364,824246703410520199),(1365,116010826260627),(1366,74962256293718160435232903),(1367,1121523315976364201),(1368,1121529913046130869),(1369,100617059295367),(1370,1040455772629491847),(1371,1013427024885424281),(1372,24181431311148993462222865),(1373,1080992019110232231),(1374,1121499123834757255),(1375,9298276039463033012434),(1376,9187564043226314367183),(1377,29319698112943135964528654),(1378,594278926414552331282430550159),(1379,6752183951195412414550),(1380,101167352135719),(1381,1121529912307933331),(1382,1040450275608510671),(1383,1121529913046376658),(1384,1090000317138518155),(1385,127558852591655),(1386,10671538191),(1387,1094475876803010707),(1388,127008761258150),(1389,1121529913046393045),(1391,963857191877664907),(1392,1058470170803470504),(1393,9298240006267967611082),(1394,76171292834334579537576138),(1395,36574175444396339576037408),(1396,73450324165839400142561414),(1398,129207382008015),(1399,1035928528602734689),(1400,972895730905047175),(1401,34155991687204313848217632),(1402,8117544761522809675927),(1403,118211594018951),(1404,1044962121573015718),(1405,1139544311555596466),(1406,72544183090809514660061227),(1407,1013429227600052344),(1408,827042477460455760500823244872),(1409,1139544311555612853),(1410,972895731106177177),(1411,9335079443521531822237),(1412,1139547611231699154),(1413,8264825958692135903289),(1414,1094498968963309715),(1415,1040450275608019079),(1416,8486488680436113793171),(1417,972895730300936330),(1418,12987485171139580911648),(1419,8929206035155875692742),(1420,1085494518957662409),(1421,1139544311555645621),(1422,1121523315976626377),(1423,127558852821063),(1424,1121524412602171542),(1425,968374535937319057),(1427,15772115117),(1428,8929264583050610270409),(1429,1094477526137757862),(1430,8412710713539151020189),(1431,1040450275608092807),(1432,8560329705972183711912),(1433,8929061901822569136274),(1434,8929264565456209174663),(1435,118209782218911),(1436,1121523315238314134),(1437,1085496717980852429),(1438,9187505488733838868674),(1439,1121523315976560841),(1440,1040450275608289415),(1441,4929207435329698817189611755372738),(1442,16711401502),(1443,842273746773524627),(1444,65288746528717261354746001),(1445,75264229494205337832972438),(1446,14765236257),(1447,8929061902373466005673),(1448,1630414672719790139),(1449,1026941125591122120),(1450,8412584594056007590023),(1451,69823878766430176404488331),(1452,95662813470735),(1453,9298240006267967594698),(1454,1044962122311327951),(1455,626468692683038006252437831874),(1456,8670987639222433071242),(1457,932325396946477102),(1458,9298240006267967594703),(1459,133605831155925),(1460,1026941125121343645),(1461,9187568539678377894089),(1462,114363102224523),(1463,1058470171206344843),(1464,9150620975342161502241),(1465,72543814313632103021019278),(1467,19646778751849431402987537),(1468,40379986168199147558125788063388024966),(1469,1040455772629557383),(1470,133605428519059),(1471,1044962121035997319),(1472,16980418656),(1473,1089990971155439762),(1474,1040450275608486035),(1475,990878239953158289),(1476,9150666051479267909830),(1477,8412701700842337722507),(1478,16174727222),(1479,15772115119),(1480,16174735424),(1481,67707963330591315329187984),(1482,87421443268750),(1483,932356186829086859),(1484,981904030141407378),(1485,1013428126947156118),(1486,8486322025257252274310),(1487,123705729720470),(1488,68916704772862491541774471),(1489,16913236116),(1490,1044962122311000233),(1491,123705729720462),(1492,70730204160228680669446282),(1493,71032730812578762820239498),(1494,29319698112943136232964110),(1495,7637771781922016583734),(1496,1121529913046163637),(1497,571997215260460432665081200814),(1498,936862535705043083),(1499,34155991687204313848086545),(1500,986406529451745431),(1501,9003105598140916899991),(1502,16174530590),(1503,68916852369334729495330955),(1504,1085481323207401670),(1505,240186664709775268365698596889),(1506,16175071328),(1507,106665178562719),(1509,7932973750639742083210),(1510,873796744135131270),(1511,8412701699742960730254),(1512,623994324019996184319509495980),(1513,8966135548799832473746),(1514,56221766037669437796352171),(1515,118208238706835),(1516,599232499111764944048062873743),(1517,8486470663288824971398),(1518,927828394523099279),(1519,1094498968963571890),(1520,599232500292500697545736077446),(1521,73450582456316567458594962),(1522,74961665934849711506137249),(1523,1040432681274695830),(1524,7158124910807975280774),(1525,113812541137055),(1527,8523413684433464967302),(1528,8265132242503755612193),(1529,8929206034605582499975),(1530,1040450824424702118),(1531,968361341193633816),(1532,1040455773166624934),(1533,69823878766432928203858114),(1534,1008927275696242721),(1535,69823804979453883109982342),(1536,599232500034115663481835536518),(1537,8855274904080005603375),(1538,950361788171845811),(1539,125908511481958),(1541,9150666051479267647654),(1542,1630414672719790122),(1543,1044962121573064870),(1544,128107534688406),(1545,12550529163),(1546,127008760782983),(1547,1040450275608436886),(1548,139102919409821),(1549,107214665932886),(1551,8412701699742423433355),(1552,1089991520709853330),(1553,963870386017198219),(1554,824246152513798230),(1555,71032730763038616022532234),(1556,968387731620356235),(1558,8117522254519789093010),(1559,1121528813870399654),(1560,15101280346),(1562,8265069173412978876431),(1563,129207784546474),(1564,927828394320977935),(1565,13577312602188029493265),(1567,1008911880251637793),(1569,12322934001327489499150),(1570,1121530461661241528),(1571,7600923336362504347663),(1572,7933045805483658739859),(1573,8117549279416289493023),(1574,837768498281513018),(1575,824246153520488583),(1576,873801141846098054),(1577,12550774923),(1578,810742502202261534),(1579,111230473491362686312390704),(1580,864790096045736000),(1581,9298276039463032791218),(1582,14362828983),(1583,8412701699742826209419),(1584,864779649812734016),(1585,1121524412870746278),(1586,8523413693231168536710),(1587,1094503917571063974),(1588,1094503917638443174),(1589,101716571013289),(1590,995415378779332754),(1591,8043645194136902647841),(1592,2040037),(1593,6899906538516516069519),(1594,1139539913509134509),(1595,1085491219147350155),(1596,7933045820878834753671),(1597,1121499123834732601),(1598,4361238061868040971532107659731082),(1599,9150566928848098377817),(1600,15101018170),(1601,16711680064),(1602,12885884992),(1603,8855365002463449587776),(1604,12322906976431257542726),(1605,12322906976431257542670),(1606,8966153565948462940307),(1607,96218006151313),(1608,9298240006266692165771),(1609,7932924197847889428614),(1610,968374537145409671),(1611,75264155684704447117074579),(1612,7932924197847889485967),(1613,62266099893245867210129542),(1614,138551418429599),(1616,99516541018265),(1617,8597025012095827361942),(1618,968374535332282392),(1619,1040455770549117063),(1620,96768768532615),(1622,1139516269445447713),(1623,1053944579802652841),(1624,8966171580347039801491),(1625,65289410719586457463455889),(1626,7969808679346279465096),(1627,981886983952629791),(1628,131957033476281),(1629,16107970672),(1630,72846525446946367144100034),(1631,133606300934359),(1632,76171477315281164491440278),(1633,8043465011113440305175),(1634,136901278662824),(1635,614090803558139179633424580776),(1636,5030631863957386563715866889134251),(1637,65894353330339971014918343),(1638,96768768655499),(1639,8929061902373466046630),(1640,16913276992),(1641,941344690761965702),(1642,1058472916629209118),(1643,129203220455454),(1644,128104850071694),(1645,4746653365566915461945481910894726),(1648,13577312604387119996975),(1649,1139532216457936950),(1650,4908915121298927823052200421695682),(1651,9298276039463032750258),(1653,69823436044572960352682178),(1654,1135020365459497041),(1656,4929100957977402469016370397888576),(1657,16174809152),(1658,132504036835392),(1659,100615985455246),(1660,1094496219915993290),(1661,1094475325906346131),(1662,601696894284332867983982583872),(1663,1621353596187115559),(1664,9150666051479267508390),(1665,932345739924988051),(1666,968374536943952011),(1667,8707921672960638042284),(1668,58639654547857848767987850),(1669,932345739924988042),(1670,1094492921246458006),(1671,932341339932188702),(1673,828762948898177171),(1674,10604183582),(1675,8486367051903113371681),(1676,8080516178031087280262),(1677,136903828914207),(1679,1053967122072944819),(1680,139101106602048),(1681,13355924648408021327914),(1682,1058442681200779430),(1683,113810125013127),(1684,73450914551752541345202310),(1685,1022435325195247754),(1686,68917073748281861346967709),(1687,76171182126831493394571434),(1688,124806650757288),(1690,1026919682631073959),(1693,1099011914909573335),(1694,8412683685340961185927),(1697,68915671629080378624761991),(1698,1044962121572728967),(1700,101167351849095),(1702,1058470169125691562),(1703,9298240006267967250602),(1704,8855148803289835233310),(1706,1040432681274720431),(1708,968375087236694151),(1709,8523364137141049614495),(1710,1121521114201645228),(1711,1094495120404078731),(1712,15100739608),(1713,824246153117777944),(1714,10551929462364255281166),(1715,1026919682631098536),(1718,8265123242997524987979),(1719,96218407903275),(1720,1080969473349263407),(1725,7896044219949998620695),(1727,1008893188151312417),(1728,255032272593907155633241767950),(1731,1094500068475199638),(1733,1094495120404390089),(1734,747746615026361894596247896098),(1736,1139539913039011979),(1737,1135043461982658745),(1738,10738720903),(1739,1135036313881665675),(1741,1008926175781453855),(1744,2398328957001978265617),(1745,58034269170230913495998497),(1746,87421711687819),(1748,138555110088899),(1750,1099011915513651410),(1751,1040445877024596103),(1753,9335147005214604058805),(1755,1094498968963342483),(1756,7158160953350030549130),(1757,74962256293718161173700783),(1760,6863017558368784269427),(1761,12550840467),(1764,932341891634348167),(1765,932341341542989959),(1769,824254950418817166),(1770,1040455772226789511),(1771,15369650290),(1772,7158165463545855164550),(1773,7600923328665922953231),(1774,1135012669817626657),(1775,10537304157),(1777,279803768724178326555694850080),(1778,138553096355871),(1779,837748701635272720),(1780,119859250954271),(1781,138553095315487),(1782,981890284366577728),(1783,981886983012081680),(1784,16644882588),(1785,981890276178485279),(1786,8855364983771751915550),(1790,1026923531659968651),(1791,1103507265045233832),(1792,8043618165941666365471),(1793,71032730817082911062605962),(1794,16913031302),(1795,2064579),(1796,134704469901469),(1797,55617266144289887205113992),(1799,9150639005139001606187),(1800,23878388113937700028153887),(1801,136355683876942),(1802,16107659376),(1803,5866767257255587995782),(1804,12482994207),(1806,8634098644228005576842),(1808,136354878177310),(1809,7674750846159474008206),(1810,16913318102),(1811,981890284365807647),(1812,1026919682966642856),(1814,16912924787),(1817,9150639005135377129515),(1818,136354073067610),(1819,833253902531109015),(1821,1008893188419747873),(1822,614090803558139169737283010694),(1823,8855491099955487432747),(1824,16913465526),(1825,7600896314764337471503),(1826,128658296430698),(1829,136351925583930),(1832,8670956114573656211590),(1833,16174759994),(1834,136354878455872),(1835,138553096355998),(1836,9298028306845622665361),(1838,711652310518341665),(1839,136355549462640),(1840,8043591158639565955103),(1841,16644751516),(1842,1080966172667240479),(1843,8634085138376321482785),(1844,1080949678986109007),(1845,1080983769819512863),(1846,91277847339953085911261201),(1849,1094503917571096749),(1851,1135024764042879065),(1853,1135035761440448555),(1854,8855419053355559501905),(1856,601708681643106455508897849408),(1859,869295894763380881),(1860,9150593986187239162008),(1864,1135039054002921551),(1865,136349106462736),(1867,71334740848004539675320465),(1869,132503634141215),(1871,16644980966),(1873,67705712670180088998838368),(1875,69823436044572409723961478),(1876,136355548913776),(1877,131956831314032),(1879,133056343687246),(1880,1040450275608486038),(1881,1058470170803527819),(1882,5111746641952664570107720509169711),(1885,133605361377430),(1887,571997215260455925765106925736),(1888,119310837670039),(1889,869295894964707481),(1890,1753209),(1891,7158178974346951868550),(1892,1135030265761964121),(1893,74962256293718160435437736),(1894,1040432681274704047),(1895,968376736571383955),(1896,12987016787981636984849),(1897,8855477606204808044710),(1899,1094503916765896843),(1901,1085468127255666827),(1903,8929174493463661822102),(1904,100949475383920686996774982),(1906,7637740263871517638790),(1910,6862900444434688688219),(1911,614091710621479301175191879814),(1912,873801144329126022),(1913,16175022170),(1915,1089991520709894283),(1918,72846193301955953345216706),(1921,16644972664),(1922,1117019163707097185),(1923,1116981228945211408),(1924,8670996655768946147526),(1925,15100788766),(1927,1134986275296911391),(1930,1094498968694874259),(1931,65289853522512868277403784),(1932,13960339651),(1933,14497276099),(1934,138553565913247),(1935,614076899472173896322188918918),(1936,564568668072129022462250311874),(1939,968361891486376071),(1940,702645114417717281),(1941,8855121781696299016225),(1942,614090803558139176332473483398),(1943,109412078436487),(1944,601708682971479263127449272524),(1945,1135007166018035737),(1947,133603750527158),(1948,2064613),(1951,1135025314268897418),(1952,118761685377159),(1960,7932973748439779303562),(1962,878307482668359705),(1963,1135030266232520905),(1967,8486150854381987700785),(1968,131956831862896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c9c5f78ec1027d 0xea421a871102be 0x128c09d82710afa 0x26f40728a2c8a37) (w 0x2eca28ec3e317c6 0x169428d459d980e 0x15ec21d84a30b3a 0x4dc089813b086a)) (q (w 0xcbc138857d0752 0x4ec251859d0b4a 0x10d40b5857b0a62 0x10ec22484410852) (w 0x15f41d481370226 0x44c22084e704e2 0x4ee2be83a9026e 0x16942568d97144d))) (q (q (w 0xc746038370865f 0x10742c684d286e3 0xb3430981450aa2 0xdc400f8a1917a6) (w 0x44c58e8adb00e6 0x15ec09d85dd026e 0xea415d84350a3a 0x15dc00182710afa)) (q (w 0x4ec5978a19128e 0xea42bb8003086a 0xf6c1b844a38afa 0x2eec2cd451b959a) (w 0xe1411783ce8a3b 0x156c2ae830b0346 0x13400f852b0a3a 0x333410d8d5f03c2)))) (q (q (q (w 0x2b3418b84d10996 0x12ec2d28421083e 0x14c60398a1a870b 0x70c67c81330c49) (w 0x9ac26c820f009a 0x14c421280db0562 0x151c2cd85b1195e 0x63403985af070a)) (q (w 0x17745978a19065e 0x169425182bb02d6 0xea421a81370226 0x15dc00182710afa) (w 0x369431241c38276 0x6740e182170492 0x14c421280db0562 0x151c2cd8caf0b62))) (q (q (w 0xaec03985af070a 0x6340b585dd065e 0x16942518a19165e 0x10d409b81130276) (w 0x15f41d485770006 0x3a5c0a041c384e2 0x784026852b0492 0xc2c666821b003e)) (q (w 0x297427684cd0a36 0xf8c1ed85310386 0x1cc2d785b1070a 0x169425184bb031a) (w 0x5ac15d857b065e 0x2cbc2ee81370226 0xc09d8a19086a 0x70e2be83a90aee))))) (q (q (q (q (w 0x83e0c6807913d9 0x19fa135c1631475 0x93c4af432f82d2 0x128e31d8c3a870b) (w 0x16a42d380af10c5 0x14ae2df85d6899b 0x380a298c30d15a5 0x10dc17b458d9082)) (q (w 0x296217bc1590522 0x4a41c545bf82de 0x118422e834b08c6 0x86424182348253) (w 0xbc01485c2846b 0x175e13289628b87 0xe0a31dc0d917cd 0x2bba32fc39b009a))) (q (q (w 0x2f020dbc1b70372 0xecc3c6468f8626 0x1aee05080cc8d63 0x14442fd853d0491) (w 0x31ac0dc82150142 0x26cc02580631aaa 0x37ca29ec0a10e8a 0x3411480830e5e)) (q (w 0xa642ab45fb8e3a 0x39c3ee85fb18b2 0x854635853d01c6 0x2e3c3dc81b91366) (w 0x14f64b18d550142 0x2524632850908c1 0x1d1405481b9068a 0x258c29e87d903de)))) (q (q (q (w 0x2e3c3dc8df30142 0x7bc3ec8db90e3a 0x14f605089630a7a 0xc464a8c671331) (w 0x6e405089630a7a 0x17ee05089988a7b 0x33c236bccf30ed5 0x3b3410a8ca703aa)) (q (w 0x26720eac1b90142 0x7447148c590402 0x31a4256824f03aa 0x14f40dc80a10fc6) (w 0x12c29d850e83ab 0x1a5c12681950ed6 0x1f644958a751a9a 0x14f40dc80a10fc6))) (q (q (w 0x26cc5c781d50f32 0x352436b8bcc8403 0x1a5c12682651666 0x14f40dc87e30fb2) (w 0x143e0508b8f03aa 0x108e2658cb90845 0x10a422082930fc1 0xc3421081471322)) (q (w 0x20c3ed89b11476 0x340558a6b0846 0x98c3f48695000e 0x6741158229199e) (w 0x26cc02982010a1e 0x1e64050853d0372 0x2cca041cb8f03aa 0x7bc714824d0742)))))) (q (q (q (q (q (w 0x2843f187990106 0x75429e8b8f0372 0x1a5c15189908107 0x3b3410a826503c6) (w 0x14f40ea85fb0106 0x2843bd81b90fc6 0x26440508c828107 0x34c51741d58142)) (q (w 0x7e605081f90326 0x3212100c4a30f11 0x98e3ee824d8ade 0x1dc3a280831962) (w 0x2843bd81d500fa 0xe860508cfc80fb 0x3554766824f11d1 0x153421182628947))) (q (q (w 0x329c01689631362 0x6e466687451952 0x98e05081d50ef6 0x35942b783ad187d) (w 0x322c3ef889b0fba 0x19ec18685f5133e 0x32e461d82010d0a 0x1fa41d3871d09ba)) (q (w 0x3b4469043ad8d56 0x1fbc2d287ed0b06 0x8043c4899f0ca6 0x8741d689b1061a) (w 0xe8438e80830fce 0x1fa43bd81b903aa 0x1aac03e87db1722 0xe845ee82630142)))) (q (q (q (w 0x2e443bd81b903aa 0x30fa100c0a100fa 0x17d42f981231252 0xe9c38e862d0c86) (w 0x30c5c887e90fb6 0x1ee4766821117ce 0x35246ec804b1656 0x7541d08bdd0402)) (q (w 0x1f64355807d0372 0x1f72108c0a10ef6 0x28343c48ed1081e 0x17b43ef863f0ca6) (w 0x1bb42f98e810be2 0x316450287e1187e 0x93c061804b0422 0x35545f38d491bb2))) (q (q (w 0x2f745c887e90402 0x1f43ed83a10e3a 0x7543bd81b90fb2 0x1f7203ec0a10d56) (w 0x348c2b787df141a 0x18f42cd866f0fda 0xc341c387891d82 0x1f74050824c8403)) (q (w 0x8043ed831d0423 0x12245e68549009a 0x73c25489b11aaa 0x9244bf8aa703a2) (w 0x20c3f387d90fd2 0x7f40ed86ab03aa 0x6e403e82191366 0x1f72100c0a10ef6))))) (q (q (q (q (w 0x134507824d8ade 0x247409c871c84c7 0x15bc32e87dd0bea 0xe9421b8157093a) (w 0x98c3ed8cf50142 0x1b442d687ed0d56 0x30c3f184a3052e 0x8c462c824f12c6)) (q (w 0x8644d981fd0402 0x1dec0ea81b900fa 0xd1412643a18142 0x93c2d687ed0742) (w 0x7f4100823118b2 0x1f6403e89b30432 0x2840ea877b0372 0x80602c87da80fb))) (q (q (w 0xe8605085ad0491 0x802108c0a10421 0x3b44d8871d063a 0x8640508aa703a2) (w 0x1c72100c1b900a6 0x98c07687db00b2 0x93c3f68963068a 0x8441008c590742)) (q (w 0x14c4d9821903fa 0x6e43ec86ab00fa 0x1f60ea80a10ef6 0x1ee44d98d5f1be5) (w 0x34ac524871d00c6 0x6e4605896301da 0x7541278d550532 0x8dc114822f18b2)))) (q (q (q (w 0x93403e80a10ef6 0x93c6aa82990fda 0x1dec114822f18b2 0x80603e81d50142) (w 0x320c050846503f1 0x258c06980831d9a 0x33340ea874504b6 0x122c0dc87d9042a)) (q (w 0x2843bd807d0402 0x20c15185568107 0x1d1412d83450fba 0x3b3410a8ccd0916) (w 0x6e40ea807d0402 0x1f605087d90ef6 0x20e2a985911415 0x33aa0eac30113e5))) (q (q (w 0x2e140e041f9863a 0x10347a08ac7010a 0x8462d286ea8403 0x1b22126cc670005) (w 0x98e6d28f2717ae 0xd165548a3b1181 0x1b34131857d0db1 0x1b1472e8147068a)) (q (w 0x1afa131c9370dba 0xd162e6830b0622 0x1e821d0cbdf0005 0xe321d6c6a700b2) (w 0x35b455c44238c86 0x1adc42f8821113a 0x119617989a710ba 0x25f2244c65d0919))))))) (q (q (q (q (q (q (w 0x1bd434f870903ba 0x22141118d808917 0x150a287c0571126 0x13046ff452d8a5a) (w 0x14f62aa80028a77 0x10122a1c4710261 0x4d465b44059806 0x17ee49680028aab)) (q (w 0xa316c5a91131 0x3234001463f950e 0x1afe13186d08d2b 0x1b163a2815b002d) (w 0x1a76350814b0d39 0x1a740aa814f0d8d 0x1b3605087ee8d3b 0x1b5e1b08b2d08b5))) (q (q (w 0x285c188875f0b91 0xd8447a8a311202 0x1b76409858c8db3 0xa267c4cf1055) (w 0x1c5c39a46e9933a 0xf8e1f180028ddb 0xa127c24f0005 0x954001425384a6)) (q (w 0x15762ae800284ab 0xa2a8c5510005 0x154c001454f8a9e 0x12b625680028aa7) (w 0xa2b2c5450ac9 0x151425946f59236 0x15262a480028967 0xa2a6c54d0005)))) (q (q (q (w 0x151413045478a8e 0xfbe2a283ee84c3 0xa2acc5590005 0xf6c0014315862a) (w 0xf7e1ef800287b7 0xfb21f0c3e10005 0x15141f843ed8a8a 0xfa61f4800287e3)) (q (w 0xa1f3c3e70005 0x156c001454b8a96 0x96e12d80028ab7 0x2662386c8a70005) (w 0x15144c847178a8a 0x1d4e50680028e97 0xa258c5450961 0x2afc001475f949e))) (q (q (w 0x1dee54b80028ef3 0xa3c4ca3f0005 0x1ce400147b394da 0x1f762a28b168e73) (w 0xa3b4c7690005 0x238400147e3951e 0x21f656b80029053 0xa3aec75d0005)) (q (w 0x1514594489d953a 0x226e44d8002914f 0xa455c5451669 0x274400148c1949a) (w 0x23a65b3800291c3 0xa480c54516d5 0x2f8c001491996fa 0x247e2a28b329237))))) (q (q (q (q (w 0xa494cae50005 0x15145ec492d9762 0x25165a18002926f 0xa4becc5b0005) (w 0x339c00149919336 0x266e53f80029333 0xa4cecd3b0005 0x196c00147158e2a)) (q (w 0x240e48180028cb7 0xa4decafb0005 0x2f4c00149d19b52 0x27ce6af800293e3) (w 0xa505ccbf0005 0x361c0014a0d9b16 0x286e58d8002942f 0xa518cdb70005))) (q (q (w 0x2c0c0014a3f9b66 0x293e5588002949b 0xa4afc95f0005 0x330400146218c42) (w 0x1a36346800294c7 0x210a41ec83d0005 0x15143d648438a8a 0x29b673980028f5b)) (q (w 0x1e0a53fc5451d3d 0x151475747838a8a 0x2a3e2a28e12950f 0xa54bcdad0005) (w 0x15145a74a9d9d76 0x2ae678a80029563 0x300255fcb0d0005 0x15143444ad38a8a)))) (q (q (q (w 0x2b5e2a28ede8d13 0x2fca56dceef0005 0xa0c0014add8a8a 0x2b962a28be08507) (w 0x1f1a1a1c5450685 0x151477b47c78a8a 0xaf62a282bc95d7 0xa00fc01f0005)) (q (w 0x2394001449f893e 0x2926524800291cb 0xa04fc09f0005 0x3cdc0014afb9e62) (w 0x286650c80029607 0x2b423bfc77f0005 0x15143cc4ad18a8a 0x2a462a28a908f33))) (q (q (w 0xa02ec54500b9 0x2c2400144f189e2 0xf2e1e580029613 0xa586cc690005) (w 0x15145c143bb8776 0x20462a28810962f 0x102a574cae90005 0x25ec001440b8a8a)) (q (w 0x295e52b800292f7 0x3082567cacf0005 0xf5c0014b1b8a8a 0x28ce519800287af) (w 0x339258eccf90005 0x3b5c0014b258a8a 0x2cae65880029653 0xa12ec25d0005)))))) (q (q (q (q (q (w 0x202c0014385870a 0x29ee53d80029017 0xa280c5010005 0x2de40014247848e) (w 0x19de2a28676965f 0xa28ec51d0005 0x9a4001451b8a36 0x292e525800284d3)) (q (w 0xa599cd0d0005 0xebc0014acb9596 0xb5616a8002875f 0xa59accfb0005) (w 0xdbc00142a18542 0x1e5e3cb800286df 0xa183c545060d 0x34a400144a38946))) (q (q (w 0xe04180028a8b 0xea2041c6a50b89 0x2aac42d8c7d0af2 0x38c03f8be7050a) (w 0x171603c80730eb6 0x15e42b986951069 0x165c2104b4390b6 0x2cd40558575106a)) (q (w 0x38c5a181b912c6 0x33dc03685c500fe 0x165e2d58c9c8157 0x24ca2e2c3e306d1) (w 0x4dc2bb81130e1a 0x324c39f48359516 0x51463980229687 0x2a2c41a8b4301ca)))) (q (q (q (w 0x8a40074835936e 0xf945164b4f845e 0x262c4c48186945b 0x1344b649899516) (w 0x2d9e03f8a0f1dca 0x4ca059c0b30265 0x15ac44c40bd817a 0x1c1e2b9870696d7)) (q (w 0x1cc439488b90a6d 0x98e0ac826296eb 0x29e25bccf271d45 0xbfc7444b7d8746) (w 0x2e160b185429707 0xaf25c8c5750751 0x1eda5d8cb910892 0x16ac3cd4bbb99c6))) (q (q (w 0x1bcc24080230a66 0x12063db86f3169a 0x107c67583db0c0d 0x1bce02d87ae8a67) (w 0xd3431e864b08a9 0x192e23f813088ab 0x15825e0cb8f1661 0x368c3ff456183c2)) (q (w 0xb5a5e4c00b0022 0x2fec5f7423f847e 0x2fd25e9c0050022 0x51c5eb4337866e) (w 0x1e24066871697b3 0x256a066c0290056 0xd340b047898f2e 0xdbc3f387890fbe))))) (q (q (q (q (w 0x260c0338053026e 0x3343cd85770f36 0x3346098744819b 0xe840538a16819b) (w 0x2eec51940a79236 0xaf459e83a882c3 0xdbe3d5879f0aea 0x16762b9859d0135)) (q (w 0xdbc4b58a611705 0x33640d1436f9762 0x1e4169875a8f13 0x12f42ef42d380e6) (w 0x56c3a243038606 0x12722efc0170eb6 0x3284007495b8852 0xc0e25d8302942f))) (q (q (w 0x6ee03c81bb0435 0xa8c14c8d5d1d7d 0x331443b43038606 0x124c5c0887a9763) (w 0x2c162218b0490f7 0x2bba5c0c0530251 0x30146eb4bbb8fa2 0x3ce24bdc1a112f6)) (q (w 0x3b844254bdd8b4e 0x19045ae899d104a 0x81c2d2860d0eaa 0x135426981a5061a) (w 0x216425e84c10976 0x6840cd8c5910f6 0x19065ee886f033e 0x1904392c5a50e49)))) (q (q (q (w 0x12ec683886b03ba 0x67c17987c9097e 0x190449587248c83 0x190625e84bb12f6) (w 0x2bc33bc0ef0ced 0x12f425d892b0e4b 0x25ee5ee887b10b2 0x1c162d1847b0e09)) (q (w 0x15dc3d585a512f5 0x19024bdc6411072 0x2b724bdc97b0aea 0x250c6444bdf81de) (w 0x69418683a3040e 0x301c26a84d3104a 0x12ec425857310d2 0x6840cd8c59097a))) (q (q (w 0x21bc43d8859033e 0x20e417981dd17ba 0x341c43587050aea 0x12fc26084bb12f6) (w 0x1dd432087c9033e 0x12f60cf81a10336 0x196c2b58c7110ed 0x12ee25e84c10976)) (q (w 0x12ec3d585711761 0x16ac0cf81a10336 0x67c0cd81a10eea 0x67e2d587748337) (w 0x1940d0cda30eb5 0x2bbc68a44bb987e 0x16944f444bd8052 0x19644b98a4919aa)))))))) (q (q (q (q (q (q (q (w 0x1c74350815b043e 0x12fe17980c30142 0x32941ce82f71a29 0x1c7425e84bf1296) (w 0x18dc02586a10142 0x2a40148d0f05e6 0xc7420c8532897b 0x14d225fc19b05ce)) (q (w 0x2bac1f844c18a2a 0x16b44ea44d39492 0x196e5a289728c83 0x196c1ed856b1a29) (w 0x7544758efc8e0b 0x2d1405741d58336 0x75457885cd03f2 0x169405747ab8336))) (q (q (w 0x169457387348f93 0x1cdc3e489b305e6 0x13402587ab1172 0x3c2c14d87290e3a) (w 0x75439880e10142 0x106457886370e0a 0xb9c32d841d0152 0x1ca425e839a8f57)) (q (w 0x196c20e87ab1e16 0x1942e68394897b 0x1c143d584bd072b 0x1064578841d0c6e) (w 0x66c05482e70cb6 0x196e1eb8946897b 0x19442b9856d0d0e 0x6445e58ea7032a)))) (q (q (q (w 0x2a4173839b00ca 0x1c160cd841915e2 0x221428884c70981 0xe7429b44c193d2) (w 0x140c28883930a2a 0x13042d288f7122a 0x81450188d51382 0x4e42f8860b139e)) (q (w 0x92410a44c180a6 0x2a140c481911796 0x28405482e700ee 0x1302281c41915e2) (w 0x2840618e270d3a 0x292417980e115e2 0x2292260c19b1dfa 0x66c77e84c10eee))) (q (q (w 0x273c4798c0e8983 0x23242f881a51c7e 0xa6c1ce81391382 0x130425f81f90c42) (w 0x3840618a4915d2 0x106457888d500a6 0x28428182f31ae2 0xb9c77e84bd0e0a)) (q (w 0x296c5a944bf8336 0x3912260c19b03f2 0x15cc3e586dd03ba 0x236463d819b0962) (w 0x15cc2608a7f0fca 0x2844e088c9034a 0x66c36c8c3e8983 0x35c425f87dd0982))))) (q (q (q (q (w 0x3bf428182f30102 0x2bc405082e70186 0x14c25e87050832 0x4b43ca44bf8336) (w 0x1c3a1e9c17b07a6 0xff42b581330b5e 0xf4c25f83db0802 0x10041fe80e10142)) (q (w 0x1c1425f8301060a 0x87446c43d38726 0x12fe6ec82150512 0x1ee4260c5731491) (w 0xf4e1e9839a8a07 0x1ae41b084c11bdd 0x199453f44c1802e 0x24543e546d99492))) (q (q (w 0x178236ece450ae6 0xcac71f85390b0a 0x1b741ed830b076a 0x66c0c1839d05ce) (w 0xd8c1af8e008657 0x22540d286d90656 0x273c6d0828916ee 0x17c42f686170c16)) (q (w 0x130410f80570c9a 0x1f7c09185028657 0xcac3a287e506c2 0x167c6b0432b8142) (w 0x1902260cc3f0d3a 0x29243ee874b0b5e 0xd843ef81230f72 0x284260832b1d4e)))) (q (q (q (w 0x12f4070839906f2 0x2bc417380c30152 0x146a281c3d30832 0x167e261840b14b6) (w 0x37ba2f0c21f1129 0x69413e85e1057e 0xd8402685030b3e 0x1304173832b1d4e)) (q (w 0xf4c1bc83990142 0x12f420c8af101c2 0x20b2195c0c30152 0xf6c2d78a4f090e) (w 0x37a42b988f70b4a 0x140e09187cb0142 0x15cc2b689910999 0xafc281884d10ae))) (q (q (w 0x86c13e84af06f2 0xd841b1804d1366 0x106457882e717d2 0x38419582f30152) (w 0x20215fc4bd07a6 0x2a140c48745097e 0x130415f80530096 0x28405482e70186)) (q (w 0x38420c8af1097a 0x16b433c42bf87a6 0x14c5b188d90442 0x17342b983da8657) (w 0xb9c75386510732 0x66c054841915e2 0x1b2415c814b0656 0x30c0c88745032a)))))) (q (q (q (q (q (w 0x12f405080a905ce 0xafc070841915e2 0x244101432b8512 0x3c29482c90aaa) (w 0x9e415482a30b4a 0x10041fe8a7f0336 0x17341e1859f07b6 0x106425e82e70732)) (q (w 0xd5c15f806504f6 0xf4c195836306c2 0xf4c195804d0336 0x15cc36c88bc8407) (w 0xf6c20c82e70b3e 0x166c782881084f3 0xb246f2427b9576 0x9f413d87830b4a))) (q (q (w 0xffc20c8af104f2 0xf0c1de83db0966 0xb9c1cc83c10b9a 0xafc0328203097a) (w 0xf4c026836306c2 0x2bc41018dd90336 0x80e05482e70832 0x2a407981b1115d)) (q (w 0x15e432842798406 0x2a413c80dd10fe 0x296c1ef830a84f3 0x27e43c283790966) (w 0x66c01484db05ce 0x20cc091896e84f7 0x6c462e827b0553 0x2a413c84db031a)))) (q (q (q (w 0x9e65428203097a 0xe6a15fc47111e9 0xd8451582bf0976 0x27aa15fc0050142) (w 0xfac20080a10c66 0x12f215fc2bf18da 0xfac2008c6d08b2 0x2a4101827909a6)) (q (w 0x181c24d87028657 0x66c5cb85c9073a 0xe560cd839487a7 0xf4c32e81210735) (w 0x4861b0845f08c6 0xf4e1528c450725 0x270222cc0a10b71 0x152c1cd80531592))) (q (q (w 0xa945cb82f307a6 0x117c238847b08b2 0xe546b8812118be 0xb9c06183df1dfa) (w 0x12f456f82bf0142 0x2e5c17982030152 0x66c13c832b06c2 0xfb41fe88f48243)) (q (w 0x9e4195812107a7 0x2dda090c2030152 0x1acc3f686211c1e 0x80e1d4856f115e) (w 0xc4c6b88b2d0915 0x2214310819b0b5a 0xbcc2bc82030b4a 0xb9c03280770092))))) (q (q (q (q (w 0x2f3c1d483610142 0x80e0cd836105ce 0xcd419d80c7187d 0x51c5158c5f08e2) (w 0x117c0cd80a10406 0x30c26983d306c2 0x48420e80a9097a 0x2e1c5248de88407)) (q (w 0x31b41f883eb0802 0x134c2fb8de884f3 0xcae1f5840118da 0x2dbc1228d2f001d) (w 0x13bc1948b6d070a 0x16b42cd86410996 0x292415482a50b4a 0xffc4d682790656))) (q (q (w 0xfac1f88301060a 0x12f405082031732 0x1074054803101e6 0x1d52101c19b0242) (w 0x9e60ca81930322 0xb9c13c82a51bb1 0x107401880f30406 0x1b0a079c0a90242)) (q (w 0x2262090c7b70a1e 0x16ac43242039d92 0x9ec07987a284f3 0x2a407b8031005e) (w 0xff409642a981e6 0xf4e11188948657 0x1e8a090c1210e6d 0xdac01783ed849a)))) (q (q (q (w 0xa4002839b060a 0xfc41f580f70062 0xaa607982a90152 0x13d21b5c36b0735) (w 0xd244a389fd07ae 0x64c0ca830b007e 0x3c40c48191031a 0x2e840fc898d0f1a)) (q (w 0x3cc05482e70b9a 0xaa41ed841d0832 0x5441e943d78336 0x1c9c35a885113c6) (w 0x17c43b8849687a7 0x12ea1ffc1391382 0xffe02983ff0b56 0x1cd40d384df0c1d))) (q (q (w 0xffc38c872d0e62 0x12b45f741a780a6 0x2a042a843ff916e 0x37c1ff88b488b3) (w 0x3cc1548419083a 0x236439b448b85ce 0x30fc6b882a1092f 0x311414482ad0b4a)) (q (w 0x14442a383810616 0x23541b189fb03aa 0xf6c17980811356 0x66c02982e707fe) (w 0x6440c9865a8543 0x30c24582a100ee 0x106407980a905ce 0xaa406f83d7083a))))))) (q (q (q (q (q (q (w 0x35c40d342ad8336 0xe744e985150b56 0xe4c28882f30542 0xd8c0ea80770092) (w 0x30c156819d032a 0xffc1eb83db0152 0xaa420c841d01be 0x1d0a0d3c2e701e6)) (q (w 0x2f343ac8123058e 0xe6c1b186370312 0x2a417380df034e 0xf4a0d3c2a9083a) (w 0x35fc202890b0246 0x31d400442a19c42 0x286c12282b503b2 0x66c2d282a10b56))) (q (q (w 0x35fc061812083b3 0x1534164412185e6 0x7641508509048b 0x30c17981210b4a) (w 0xbc126802507ae 0xc2c19f83b50736 0xf6c20e802906f2 0x69c07888e705ce)) (q (w 0xaa420c80a901e6 0x14246e541218336 0x97c18a855083b3 0x37242d584fb1446) (w 0xb9c47383b503b2 0xf5c72b819b07b6 0x1074014839b005e 0x4842e182a90832)))) (q (q (q (w 0x2a407981a701e2 0x69e0798e2d0243 0x69c0ecc5a50579 0x2dd2090c12101e6) (w 0x17d44e781391aa2 0x272424d865d0cae 0x65c4e9847b1c76 0x118c28a81a5037e)) (q (w 0xbcc22f851114b6 0x1fac0248b8b0962 0x27e4029835f1082 0x69e0cd8a55073a) (w 0x69c0c4818d0a25 0x29540148efd0b9a 0xf8c1ec89f906be 0x2a417380c30242))) (q (q (w 0x66c154841d01e6 0x1cfc2bd86508243 0xa865fc809a834f 0x12cc07982ad950a) (w 0xad6154812107c6 0x3cc15a8b970b39 0xf8c25983d9083a 0xab215ac1210552)) (q (w 0xf8c25982b506c2 0xab609082a901e6 0xdc215ac0290705 0x130c542874d14b6) (w 0xb9c20e841919d6 0x1c645a28112858f 0x12cc29f43d381e6 0x1dc32f8b9c87af))))) (q (q (q (q (w 0x1d8c58983d7038a 0x7121ebc7dd060a 0x32dc01789b717fe 0x1d8c1eb89d5170e) (w 0x3cc589802f01e2 0x48425980a907a6 0x1f741fe8401060a 0xab41548419083a)) (q (w 0xaa407984b30542 0x169424241c58242 0x22d21ebc8b50543 0x9145ae43ff8c4a) (w 0xe6c28d804d067e 0x10161738ceb0986 0x1dc024824517fd 0x4cc1ff8005080a))) (q (q (w 0xaa420e81c50832 0x26ec16143ff81e6 0xffc07f813107b6 0x1407882a9038a) (w 0x91207fc0a901e6 0x22d45078bd3009a 0xdfc243849f0b4a 0xb9c1ed80050732)) (q (w 0xab407f8c130336 0x3cc154841d038a 0x38d42d2885681ff 0x392a122c0f3055a) (w 0x3fc12281231262 0xc2a07fc0f307a6 0x1941ca83571c46 0x69a122c19b0b9a)))) (q (q (q (w 0x107407980a9056a 0x3fc1638121055a 0x3fe15481c507b6 0x66c1738f210731) (w 0xe641d9836a8243 0x1d340d341218242 0x2a417381210052 0xaa420e841901e6)) (q (w 0x16cc513412181fe 0x48401481c58b52 0x48617380a901fe 0x1294156c32b0599) (w 0x66c17386070802 0xaa420e81210732 0xaf41ed412181fe 0xb9c2d785c90c0e))) (q (q (w 0x48407f82a9083a 0x2e7215ac19b01e6 0xf6c25985af0f06 0xe640268607077e) (w 0xad43f58077172e 0x107407f8121000a 0x66c17380f30552 0x181c20082ac81ff)) (q (w 0x3fc78e819b05ce 0x2a44a341218b52 0x50420e8a988553 0x1e1415480750732) (w 0x48407f80a90b52 0x1d45d387108243 0x16a42d78f1f0553 0x3a405080a905ce)))))) (q (q (q (q (q (w 0xea2090c0ff0242 0x172a156c0ff01da 0x25b410c85610372 0x307c1f542b580fe) (w 0xca2163c19b05ce 0xb1c180830508ce 0x22ec2698141056a 0x2a4173807f17d2)) (q (w 0x3fc07680e90242 0x3fc6d282cc856b 0xdac4ea82c686d7 0x3fc07681210152) (w 0x15e426a8650858f 0x10b40ac878709ba 0x1db4023875b0cf2 0x4840548a851ac6))) (q (q (w 0xab407f80ed01d2 0xb1a023c2b505e6 0x3fc1ce804700ea 0x12743238414858f) (w 0x1a2c216821086d7 0x15bc532421186d6 0xc340a081470422 0x4841ea80c30732)) (q (w 0x3b403a82ad01b2 0x3c1a108c0ff058e 0x15bc2d289050762 0x31b40a084011746) (w 0x1d415685e507d6 0x3fc16380a901da 0x139c3c942118422 0x48407f8211055b)))) (q (q (q (w 0x1bc52f83988423 0x90c02383b1002e 0x8443ad81910cf2 0x2a417382b5058e) (w 0x3a406c80a10242 0x16b44aa404781fe 0x3fc07680470b4e 0x6462be87a6808f)) (q (w 0x642108c45718d9 0x1120c8c121008e 0xea4075895109ce 0x2a41c387a70322) (w 0x646023812101fe 0x90e2d6818501fd 0x90e12180471719 0x3d41f8803107d9))) (q (q (w 0x2a141af80470152 0x3a9c0d342b586c6 0x3ac02380a905ce 0x25da0d3c41901fe) (w 0x2ffc19f8b6708ce 0x2b9c3da42c796ba 0x44c72f8993067f 0xbcc0df81c9188a)) (q (w 0x311402241c9873a 0x27fc51180230562 0x146c1a281c916ce 0xb1c259854707b6) (w 0xb9c26181f90b3e 0xf5c0cd8075026e 0x69c1b18357009a 0x3fc05480eb0832))))) (q (q (q (q (w 0x90c0c880470242 0x1e8c13d8ba8808b 0x3fc03d802f008e 0x2a407a81218062) (w 0x64602380451846 0x6441af83f107d9 0x11407a802f0062 0x482022c0470152)) (q (w 0x2a407a8c23056a 0x16ac4a340f5808e 0x48607f80eb0152 0x48403a85970281) (w 0x11607f804501ea 0x11c1d4857d0045 0x11607f804501b6 0x2fba07ac78f0f45))) (q (q (w 0x486023839b0052 0x24440c8c57d14c1 0x69e023841d0752 0xe6c01480750319) (w 0x69c51b80a90242 0x1cfa014c0ff008a 0xa432880470af6 0x69c54640298152)) (q (w 0xe6a090c0ff008a 0x3fc090802900f6 0x2eca014c1a7008a 0x15ec1d4865107b6) (w 0x3b940c685770afa 0xa424080ff0152 0x3652022c19b008e 0x11407f8029028e)))) (q (q (q (w 0xa40a38968808b 0x1942014c0ff008a 0x10f447740458ae6 0x1e02054c19b0836) (w 0x28404d40ff8052 0x1407b8029159a 0x38243bc41218142 0x69e52884af0a9e)) (q (w 0x2dc2b489250aa5 0x4c409584090202 0x16c42d581a70393 0xa40508acd02e2) (w 0x1407b80f10242 0x5c409541218142 0x4840fcc105034f 0x486050800501e2))) (q (q (w 0x28400281f901e1 0x90e1f7801e83f3 0x28400281a701e1 0x7c453809a834f) (w 0x2f4c04d427b8142 0x12ba158c19b0966 0xb14158891b15f6 0xdec185827b06ca)) (q (w 0x3a1c0438131009e 0x44050822703fa 0x21e0cd817105ae 0xb144ec85b10391) (w 0x5c405083e313e6 0xd6c72882b08393 0xd22113c0a1000a 0x11c459683cf1772))))))))) (q (q (q (q (q (q (q (q (w 0x440e482270262 0x7440bb80b90202 0xb5c05b800f045a 0x2de0cd81710206) (w 0x40605085b10579 0x4c20e4c9af0261 0x21c05b8101003e 0x7e4090817101ee)) (q (w 0x3c40d380b90206 0x8fa043c0a1000a 0x285a05bc1710556 0x66c0b88ec30476) (w 0x5c404380b71c6e 0x21e050800501e2 0x2de18284790485 0x234207bc19b0615))) (q (q (w 0x66c4e341018336 0x4860cd88f88207 0x28a20b8c19b0c0d 0x66c53441a78336) (w 0x89e0cd88de83f3 0x1ce2116c19b11dd 0x66c009423b8336 0x3e0cd800e8027)) (q (w 0x2cf2004c19b0011 0x66c454423f8336 0xaae0cd8b2c84f7 0x1b2a158c19b11c1) (w 0x66c58342b58336 0xc2e0cd8bbe858f 0x2f3a1a2c19b11d9 0x66c34b43498336)))) (q (q (q (w 0xdae0cd866a86b7 0x25321dfc19b1289 0x66c1e443cf8336 0xed60cd83b48793) (w 0x350a1e9c19b0e29 0x66c50a43ed8336 0xffe0cd8d6687e3 0x2da2202c19b16ad)) (q (w 0x66c77e44098336 0x10660cd8dfc882b 0x186220dc19b1e11 0x66c04f44578336) (w 0x119e0cd8afa813f 0x24e2245c19b1a59 0x66c1e344bd8336 0x12fe0cd8660878f))) (q (q (w 0x68a062c19b0189 0x66c01b41a38336 0x13060cd84f0806f 0x1cca1d5c19b0755) (w 0x66c71444cd8336 0x13c60cd85cc89a7 0x34f227ac19b16bd 0x66c4ab45038336)) (q (w 0x143e0cd8d348a13 0x23f2288c19b1715 0x66c5d9451b8336 0x11360cd844c8a53) (w 0x2d5229fc19b1159 0x66c59245558336 0x166e0cd8c5e8b2f 0x29ea2cec19b0c91))))) (q (q (q (q (w 0x66c1b6459f8336 0x170e0cd88ca86db 0x23322c6c19b0b19 0x66c18345cb8336) (w 0x128e0cd84a2860f 0x2d3a2e6c19b0dad 0x66c51645e18336 0x17c60cd86e08bcb)) (q (w 0x29a299c19b0a65 0x66c50940a78336 0x66e0cd87888bef 0x1992303c26512f9) (w 0xfb60ce829907da 0x14dc25c851700a1 0x146111833307ee 0x8404e852b0035))) (q (q (w 0x82c09c808b0302 0x174c2fa85e301f6 0x123424d80510d0a 0x9dc0d4401b8446) (w 0x2742e38603098e 0x4e429c81810042 0x174c2fa89cf0416 0x88c00d865d0cae)) (q (w 0x8616287ba8037 0x7740104051922a 0x1824337850503b6 0x142010c2e105ba) (w 0x86010820903b6 0x3ac2028c1230ff1 0x2062045cacd0052 0x8fc045409d8b4e)))) (q (q (q (w 0x4be155812e81f7 0x267407b84071465 0x6a625687e308a6 0x2052229c1230e3d) (w 0x169440c44c78b4a 0x15c42e3c8150a57 0x180e0da824c8bc7 0x22a304c4ad0b19)) (q (w 0x16a440c44418882 0x22c47485288c17 0x11ec37c4619895a 0x18ce1f489488c4b) (w 0x1be2320c6b1034d 0x8fa323c71f174e 0x15bc2e3423f943e 0x178c524879c8c93))) (q (q (w 0x196e32487f48c9b 0xf8c40c862508b9 0x3b454e46258cb6 0x8c611882188cc3) (w 0x1ff41d182631785 0x2843eb82dd05b6 0x27440685e30f3a 0x1d4229466b8da6)) (q (w 0xd1407684528d2f 0x178c3ce856d100a 0x18943fc864d0f76 0x14ac40a865b0fe2) (w 0x1eec31287f90d2e 0x142295c7f10c9a 0x14632687bb0c4a 0x185412d8a571471)))))) (q (q (q (q (q (w 0x1c7c076807f00f6 0x1fc42f1879d00a2 0x1e72295c52b0cb6 0x14ac32d85e3123a) (w 0x1eec31287f908a6 0x5743c5452b8c9a 0x1be448e87f50cd6 0x1e74028871f0a56)) (q (w 0x144323466b8bc6 0x461d40518cd6 0x15bc04186ad1402 0x1fd44bb8a430af2) (w 0x28ec07480ed0c2a 0xbac1768163027e 0x174c05087d705de 0x1be44cf867b0c86))) (q (q (w 0x14c1c781230e3e 0x274406852b00a2 0x18943fc82dd05b6 0x178c3ce864d0f76) (w 0x2df421b84c68003 0x196c4ef86d304c6 0x1be400087fd1032 0x1eec29581230e3e)) (q (w 0x1fe404e880d0c9a 0x1f5c16e82db0c4a 0x62f1879d0142 0x171c1d2843714f1) (w 0x277c36982dd05b6 0x4fc0af86ad028e 0x1462f1879d01da 0x10a42d6848d1019)))) (q (q (q (w 0x15ac40288150116 0x87c08f865d0ae6 0x1443f8807f0efa 0x14c00080a10fae) (w 0x57c3568147123a 0x178c3ce80ed027e 0x27604e880c80a3 0x144176c5750fe9)) (q (w 0x14637c87fd0002 0xbbe00085731009 0x1852229c05108a5 0x3f44a582f10a22) (w 0x1fd40d8808b141e 0x1e742b58575102a 0xd7c17780010bc6 0x2522178c4530ff2))) (q (q (w 0x178c3ce82f1008e 0x11e3dd84530ff2 0xd941ac81f908b9 0x1be459c84090556) (w 0x48c40a87f50ff2 0x26842b585750186 0xb6c3dd80470fe2 0x54c00082d905ba)) (q (w 0x2843eb80510e3e 0x178c3ce82ef0ffa 0x7e62d6880c808f 0x190c08f88150442) (w 0xb6c447805f0ad6 0x1c7c0a9800105ba 0x1ff405087d700a2 0x252a178c5e30f3a))))) (q (q (q (q (w 0x3174229c08b04f6 0x178c3ce82d908be 0xbbc17887f106be 0x3477844c7808e) (w 0x22c5358add162e 0x1e74177800105b2 0x31743ce42d98bc6 0xbc43f882d90bc6)) (q (w 0x1fda16cc047098e 0xe6c2e485a700ca 0x22c18e8363119e 0xbc60f882ef00a2) (w 0x54c16e82db1341 0x2843eb80510e3e 0x131e3fe85e30f3a 0x3bc07382f10c29))) (q (q (w 0x206417685e30f3a 0x1fc402382050002 0x11e16c80c3098e 0x13741ce87870139) (w 0x2d7430a84290b92 0x1fd4073808b063a 0x14438f81530c92 0x8143fe80a10fae)) (q (w 0xbbc2f1879d16f6 0x27600080470966 0x2843eb82210041 0x2052010c5e30f3a) (w 0x844068ac10ad6 0xbbc404834500a6 0x27417680010966 0x205204ec0470002)))) (q (q (q (w 0x17c2b5802103f2 0x11c404809d0fe2 0x86028871f0002 0x19ec2828d6f0a71) (w 0xe8c31e899f0cde 0xc7440687f11142 0x15d440a87f5185e 0xb8416e82db0ad6)) (q (w 0x137421881b90ffa 0x427d84b31256 0x843be85e30f3a 0x34ac5a5404785de) (w 0xb3c4df8138813b 0x1fc20fcc61f0bea 0x26cc0298077071e 0x1e7416e82db03de))) (q (q (w 0x27460742d98bc6 0x2760dc8bf90116 0x14c40684830d59 0xe3c450805905c3) (w 0x1fd416c809d0fe2 0x190c2b58575102a 0x1ff400082dd05b6 0x1e740dc80510e3e)) (q (w 0xbbc010877d0bc6 0xb8204ec0471012 0xe241c788a1074a 0x14e216cc2dd05b6) (w 0x120c40686270746 0x16410c86ad043a 0x1c7c175874700a6 0x15ac4cf867b0986))))))) (q (q (q (q (q (q (w 0x1df417781b905b2 0x1e7402887fd0042 0x349216cc0010bc6 0xa8c167835b043a) (w 0x258c5f3828904ca 0x205416c81390186 0x1c7c0a980010ad6 0x1ff405087d700a2)) (q (w 0x1df42f1879d0372 0x11c40482ef0042 0xb6604e85f50c3e 0x15d456b8a6b0fe9) (w 0x1df40dc8001171e 0x178c3ce82ef0042 0xb643f880471012 0x2fe42058d2a808f))) (q (q (w 0x192409c87f500a6 0xb643f880470186 0x1df40dc809d0bea 0x1c7c0a980010042) (w 0x1e7405087d700a2 0x617787fd0bc6 0xc7404584390459 0x630580008043)) (q (w 0x2c4c18083eb0475 0x16cc2d78a210562 0x1c002824d095a 0x365c58940478b52) (w 0x9342d985a91442 0x14602384ad17de 0x2a0428682130731 0xc0449488c106ce)))) (q (q (q (w 0x365c27c856305fe 0x7342d985af0b52 0x12b45f7824d1052 0x8ea028c051008e) (w 0x14942d782b10602 0x153c29e853b0a42 0x93441481cd095a 0x1484158409d8dd2)) (q (w 0xf6c1c2850f0b5e 0x20a40e684ad0602 0x8b6028809d049a 0x1094276827d08b1) (w 0x8b41f580f7197a 0x1ba461b859f013a 0x144414824d095a 0x24a204ec00d0022))) (q (q (w 0x1d7465e84f905fe 0x2b841278a4f149a 0x4404e804d113a 0x93441481cd095a) (w 0x16a44cc409d80a2 0x61c0f9825b033a 0x12b427c82f91492 0x6e40238829039a)) (q (w 0x16cc04e824d00a2 0x96c0c3422d8b5e 0x230216cc2fd0eba 0x167c65e85331502) (w 0x188461b82e506ce 0xb642d7822d0dd2 0x20a40238051013a 0x8ea023c4ad049a))))) (q (q (q (q (w 0x341f585a90b5e 0x3dc189831706ce 0xb8c2568c370c42 0xd8c4cd4051808e) (w 0x340427c8033030e 0xb8c256852f032e 0xf841ed85b3013b 0x11c61b86210dd2)) (q (w 0x16bc25680510602 0x9f45e089f0845b 0x65c2108d0109f2 0x1ba42d9852f013a) (w 0xb8c61b859f0c42 0x1443ae8301008e 0x8b611685af095a 0x353c10b8197198d))) (q (q (w 0xd9c1c885b30a5e 0x1ba4116800d04b6 0xc040238c370c42 0x16bc25680510eba) (w 0xd5407b40518b52 0x97a10bc2e30626 0xf9c0ca422d850a 0x1a4466589990646)) (q (w 0x22417f85af0476 0x11c17184ad042e 0x14444e804d0b52 0xffc0cd8ba4842f) (w 0x96c12a8cc917aa 0xc843bd81c50b5e 0x1d7404485b30722 0x13410b8301060a)))) (q (q (q (w 0x11c17184ad113a 0x16cc494408980a2 0x141c2d48305038b 0x2cc210bc0510112) (w 0x9562568199049e 0x95457081b304bd 0x8b212ac4ad161a 0xce427c8c0b0332)) (q (w 0x331a116c4ad04aa 0x8b44cc8a630332 0xf9c0c48d9703e2 0x8ec665841d0646) (w 0x12b407b851f0b5e 0x141c2d4804705c6 0x8b610b80510112 0x141c2d482ff0389))) (q (q (w 0x15a20e2c0510112 0x29240df81990b5e 0xc842d48213184e 0x230407b838116de) (w 0x8b429f84ad063a 0x141c02382e3038a 0xb6610b80510112 0xb6e0cc84ef0ad1)) (q (w 0x135416d84c11a01 0x2cec18e82d91182 0x85c0e280f7045a 0x1442d4808903fe) (w 0x11e256804705c6 0x1d12028c1af0461 0x2264c08c4f1b4a 0x1c42004cabd0011)))))) (q (q (q (q (q (w 0xd6407b41af8556 0x6f419b83d90812 0x129a0e2cb4108d2 0x19c0a241ff8792) (w 0x19f41868b7c842f 0x2fa45ac422d884e 0x8c602987510c6e 0x62216ccc190599)) (q (w 0x57c59142db87ce 0x121c1fe83f085bb 0xbae2778b0c85c3 0x1b4435581490e39) (w 0x3d5436a41498d3a 0x545e442ed8e42 0x1f640ad86ae85df 0x39c07e42f18ffe))) (q (q (w 0x1c4c08c9a85fb 0x219219cc0e3001a 0x5340a5838f99a2 0x55415b43918e6e) (w 0x3dc2cf8c16856f 0x2c3c16d440b9316 0xac216dc98b0842 0x9340de8593127e)) (q (w 0x2c3c191825d1052 0x4cc166425d800a 0x6241f3853d0146 0x148c44e835d06f6) (w 0x262c3b4840b186e 0x8ea051c25d095a 0x12b400683e704d2 0x97c0c782548563)))) (q (q (q (w 0x26640cc8e3c831f 0x30dc1be81ef031e 0x27c41ed840b05fe 0x262c1588a27095a) (w 0xf6c210418f84ba 0xdee4c5859f0816 0x289c1be8eb3031d 0xdec256898b0a3e)) (q (w 0x39aa0c7c25d0562 0x269c6b88c390d32 0x25fc0eb809706fb 0x11c4cc800f04aa) (w 0x28417984ad13f6 0x9bc5d141d799aa 0x24740eb824f0aa2 0x27ec58e851f031e))) (q (q (w 0x7c444e838116de 0x62402681ef03d2 0x30dc12e898b0562 0x3a0c7c4ad06f6) (w 0x75e2568aaf149e 0x51404b837d19a9 0x16c417581c70396 0x12b44fd8047001e)) (q (w 0x154430987108397 0xe040eb81cb0aba 0x2c7428582f30a3e 0x7bc0f481f1068a) (w 0x30dc00689fb06ba 0x28c0c784ad06f6 0xb6c1f382d48397 0x262c0c781cb0312))))) (q (q (q (q (w 0x12b41bd8c3704ba 0x109a051ca9d0146 0x2c3c1918a210a9a 0x224c2d28904831f) (w 0x75e3368d228397 0x1272004c3ed0011 0x62a0f4c6430ace 0xea40b083a11572)) (q (w 0x7c62bc85730af6 0x2be212acd131b81 0x13c4331426f9822 0xb56191824c8563) (w 0x107c03281a70fed 0xb5216dc39b0726 0x283a017c25d005e 0xc745c4425d9752))) (q (q (w 0x22c224878285ab 0x17a40e9811685d7 0x5ce058844302e6 0x15f409d8a19107d) (w 0x74e06a83f08277 0xd7606889dd0e15 0x28a1bdc1b91669 0xa2c15b437d81ca)) (q (w 0x2ce05982b8856f 0x340c1cdc5770f61 0xe7e144839e87b7 0x2b5c7958a0100a6) (w 0x29ac2e183451556 0x1fa41ed82f31d56 0xaec1ae839b0142 0x2b2c3d98d928737)))) (q (q (q (w 0x96c595855309f6 0xf6e1f38a1910fa 0xe6c1f38a6b1ec2 0x15f441f41cb8396) (w 0x72c07187b101ca 0x20fc5ec813a8397 0x1a5209dc57d0aee 0xc3a1cdc0e306f6)) (q (w 0xe6c75581b915ae 0xaec48e833900a6 0x4ec3d880e31056 0x58c4d3885f028e) (w 0xb3a1cdc1cb02be 0xdec30f82891402 0x16d42ba865d10fa 0x269c1cd883f1396))) (q (q (w 0x51c0af816310be 0x1fa40e5835d0dca 0x28ec09d87b10142 0x4ee385813b0f62) (w 0x4ec3e785770e19 0x35c44c0870a8397 0x1aec14481a513ae 0x1ec40508ecf1076)) (q (w 0xbcc0a380530396 0x39441a8bd7028a 0x1c320e5c13b0f9e 0x1f3c0e5883f0aea) (w 0xf9c624413b8276 0xd7600084328397 0x188a1cdc0010c55 0x42fc43ed8002)))))))) (q (q (q (q (q (q (w 0x102e00087a887e3 0x6a021c0010085 0x3bc14340018002 0x10ce24f82f28037) (w 0x98a043c00d010d 0x222463c42638926 0x120e073880a88b3 0x222121c24318d9)) (q (w 0x28478f40898142 0x127e05084b48927 0x29aa25ac8351721 0x1182263c08b162e) (w 0x13e61b08a890052 0x1c743f080570001 0x1c42000c6ab0fce 0xf3c18985078b36))) (q (q (w 0x11841ef8415079f 0x389220ac01106c2 0x1d4c20a86ff08f6 0x220ac36108be) (w 0x19412386ab0762 0x15e43f2807d0692 0xea427c80110fc2 0x2843f483610ea6)) (q (w 0x249c22f4001882a 0x252123c0a106c2 0x12ec278859b0676 0x51c61f89eb057e) (w 0x4400282470002 0x1d4c27c80a1001a 0x61b0846107be 0xa6c25d84f11c45)))) (q (q (q (w 0x27ac2cd84710cce 0x340088005028e 0x25c0fe81f4848f 0xe5419d804f0b9e) (w 0x4403284f10562 0x441a4409786c2 0xe7437741f586c2 0x219471283130726)) (q (w 0x14c03b8a0105e6 0x292423d809703ea 0x91c20a84630ea6 0x117c23083df0002) (w 0x25e05084f906c2 0x1c2c4a7828f0e1d 0x296c2d280c1034a 0xc4c1c9827b0682))) (q (q (w 0x14c03b82f30dfe 0x1940bc800d0022 0xbfc04b849103ea 0x91c20a80f30ea6) (w 0x117c23083df0002 0x605084f906c2 0x11bc00083d30a0d 0xc2a000c36108be)) (q (w 0xc7404581d507f6 0x25e0008aeb0022 0x2212079c5b3187d 0x25c00081798ae6) (w 0x7566098348812f 0x91e05087990491 0xd8400880770691 0xbfc18882da8493))))) (q (q (q (q (w 0xa3e1b080110b9a 0x2b4a158c9230725 0x4002828f0052 0x41b0800d1636) (w 0xb6e5758000857f 0x12cc175817b0261 0x1d41fd873b02e2 0x114c4a5828f00ca)) (q (w 0xafc16d8a0f0116 0xd8400887110492 0x25e04b80010142 0x25c1b0801103a9) (w 0x48422b82b0812f 0x118422f83090052 0xd8400680111636 0x45a000c0970002))) (q (q (w 0xfec200872b14e2 0xc4422b8506812f 0x1cdc0a88864822f 0x248c288417b8d86) (w 0x7d41b080290726 0xd8423083d9022e 0x118400080f4822f 0xf3c1dd40f586c2)) (q (w 0x2c6c124800101ea 0x117c1fe8117001a 0x4e2000c36108c2 0x155470540f58186) (w 0x24c11e82390eea 0x54c36187ef0072 0x51c432871102a2 0xf2436141178e6e)))) (q (q (q (w 0x90c3f784a7029e 0x2e6c54d831f0b6e 0x206c4a381170886 0x1bac5998737028e) (w 0x133208bca9d0722 0x1c443b2801f06fe 0xf9c50e842101ee 0x2ccc0a3881b022e)) (q (w 0x45e54e83910dd6 0x1fbc0eac0a11c81 0x110c224886502a6 0x1cdc1f3842103eb) (w 0x3d0211ec3910dd6 0x45c11e894703ea 0x45e39b83910dd6 0x53c25e81ff0d85))) (q (q (w 0x110c2db87ef0e22 0x51c40d83910dd6 0x7d618282ff0e6e 0x1fbc2d88b6b022d) (w 0x1cdc0fa886502a6 0x3dc18c8946822f 0x7d640d80b9014a 0x3dc01384ab128d)) (q (w 0x10840fa8853022a 0x4040a38711084a 0xe44375881b022e 0x53c0a8838e822f) (w 0x45e39b81170d86 0x546257854d08d1 0x8220fac05b1759 0x14e20ffc21f00b6)))))) (q (q (q (q (q (w 0x19a208cc119098a 0x926272823d8736 0x1a52147c27b0f19 0x1baa158c0e307b6) (w 0xb8c113414b8296 0x12b44f842bf85f2 0xbae49a82f285b7 0xc263dc81530e35)) (q (w 0x27c2185cd3115c1 0xc660c482e7031a 0x1e7c2188b6103f5 0xb94171818d0aee) (w 0x29b40f9431f8312 0xc7c18c843103f6 0x62417282e3031a 0x18bc0bf82ca83e7))) (q (q (w 0x7ce0f9817f8576 0x3c20fdc3a30251 0xc664c58f1b0886 0x1952022c1f30089) (w 0x16a440d431f8786 0x17742c788168677 0xb9c2bc856d0a9e 0x6240f98651031a)) (q (w 0x7ce0f986510ae6 0x172a0c4c9e50311 0x1e0c04582e91706 0xd2607285e48683) (w 0x194c33a83310c4d 0xe3e2eb8be686c3 0xbca1b0c3610a71 0xe465a43959d9a)))) (q (q (q (w 0x53439b439b81be 0x3c9c4a3414d8b56 0x1c445eb86c31b4a 0x16ac0a68157028e) (w 0x9b41328552829b 0x5342d586ea82af 0x9965eb8b78829b 0x5362db814d04f1)) (q (w 0x4c2136c9e51ea1 0x5418c42798916 0x4ac13382c28633 0xeee2568b3084cf) (w 0x201c2d5857313a1 0x8cc40181bf09ae 0xba405082d70482 0x42c224800b05c6))) (q (q (w 0x5dc4c5840d0bba 0x5de0bb814c8217 0x64c09a810f1e81 0xa9c0bb819e826b) (w 0x67e0a6814705ae 0x162c04982ab0269 0x2620dfc1930072 0x4ac155810d1246)) (q (w 0x67c0df80870262 0x51c16b814d0216 0x4bc2238cb2833f 0x42c0cf80d50162) (w 0x262097c147029a 0x1084098824309e2 0x4ac05c810f021a 0x1d6204cc2d70b7e))))) (q (q (q (w 0x26406f80871dda 0x51c0a6810b0b7e 0xffc1624087825e 0xe434480928133) (w 0x11616281e5008a 0x140c049801f0269 0x1140c980df0072 0x29640df8c531d86)) (q (w 0x3b0c153809918a6 0x51c0a6810b010e 0x16ac72c404582ee 0x1140bb814704ce) (w 0x12042bb80a6810f 0x31547308d310142 0x5340438ca1189a 0x11411c8177028e))) (q (q (w 0x30478b8420808b 0x11602282cc810f 0x2661a280a90115 0x16dc02285ab02f5) (w 0x2662022c14d02ce 0x2192054c18d0316 0x3063f786c302b6 0x4c2085c1471481)) (q (w 0x2c5c213410d816e 0x56c42d410f884a 0x1eba097c7e50d72 0x1fa43ef87e7074e) (w 0x14c4c187b90d56 0x1359ae2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14698537099),(1,63475689912756135013843058),(4,1121499123834781831),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(13,968374537145335943),(14,91284746525816695934017578),(15,995415378846400626),(16,1040455223410811022),(17,12215115830),(20,14161666199),(23,1058472920454586482),(27,517517576112662745810233098376),(32,864778000343892001),(33,1072086298937728802744458010638),(34,14429986849),(35,1058472921126355058),(40,1085494515534733454),(42,7158178969948368552070),(46,616564265231618840321659682931),(62,127005874454574),(65,91280983714334314741415950),(67,534855082637749314326195486856),(68,824246153520488512),(69,127008090284239),(70,616567892894588971334980010152),(75,527426234951974958342899630214),(76,1040449725315358862),(77,15436529779),(78,23021416407076794149391889443272594995096633622642),(79,102816082624626),(80,1581239),(81,1058472920454709362),(83,8338914727845095194738),(84,623996740358795194363834056818),(85,75263897236610637752328288),(87,9150666050926625734753),(89,614084757490010403559619887251),(90,990909026748571795),(91,66801084584032741841150098),(94,120960574726301),(96,1135030264285757473),(98,4482892896340901601519490431066248),(99,7674777867756701311112),(102,58035339139938382456430656),(103,12322785372643577421855),(121,1085473073916936225),(122,1288112508703596558),(123,116561924391106),(124,5030569954562493603929949803167830),(125,9187518998432672481474),(126,8523382168583599734931),(127,972895730905194647),(128,977399330331181209),(129,995413729243439254),(133,118208171401249),(134,64987548258139657490112658),(135,8043748798918967836787),(137,16643448862),(139,9298127373940984725537),(140,34155954793723862473629710),(143,1072111387911702669827462397966),(144,1139532216458084546),(146,69521389070625237620080840),(147,1008911880117420065),(148,66196436693305054948753422),(151,8486511185785705512993),(154,326709956585018352506189132237489018765359),(157,131952066846832),(164,864778000075456545),(165,1134990673343422495),(168,70730536237639808068935794),(171,115461137539186),(176,986406528108871734),(181,1974327),(184,1013426478418354370),(185,68010010214469245141696659),(186,34155991763778151293124625),(188,16913318003),(191,102814136221830),(194,16644300855),(195,873790146729820294),(196,986382336437338246),(197,873796743799586950),(198,124804368777350),(199,72544072541012140537995378),(200,16711598167),(202,873797843311214726),(205,1049437680969285774),(208,67706930159792552986853409),(209,810744151738220686),(211,1013429227600052418),(212,72846451641947976141127794),(214,792729753027223687),(215,1135028616830714050),(216,136903090692231),(219,824254950284402785),(221,1040427732599824519),(224,8486470650642897944723),(225,788217349924118560),(226,581901642010853758907006034055),(228,7563930770129036624011),(229,7932901676551351984242),(233,8154429269961918849171),(234,16913465537),(235,15237492543926395592746),(236,16980033651),(244,1069686582993754852333218693134),(248,8338914716297001484391),(249,94018043199622),(250,240186966941230172021448769553),(251,1053937981860438154),(252,1072108970650359255324858507286),(253,66196436765371994835517454),(255,11142189240628413808657),(256,4381532845129687884114512713998474),(257,1135043460573347929),(259,11142342363015744405542),(263,579424551788798115483334361226),(264,995413179554685074),(267,87421241925767),(275,9150666051479267770566),(278,4361238044940791857438637930659872),(280,62266837758503016538882063),(282,596754805238559823592804253838),(285,76171477279255118197964914),(286,1625854446699905096),(287,9187464956337192583362),(289,8154442781860782784658),(290,524949145873950733104911097995),(291,594267440659900176538755268723),(292,36271648864116497457971272),(294,1058472919313989746),(295,100617462112370),(297,102816485367922),(298,6863017558367844589683),(300,1121499123834839191),(301,100617327632498),(302,579425761895389517357620773002),(303,837769598330101906),(304,819754100241612915),(305,83569393803297),(306,67707778719034290981707872),(308,8338896712343852466290),(309,1013410532143898771),(310,8080642276621630496906),(311,1040449724912812182),(314,19647073926784454924361742),(316,8302012232498958041245),(317,121510599205058),(319,1008920128266493985),(321,4868350298766709493825410859974770),(326,96723363809126563359162400),(327,71032546340634975987613890),(329,34155733468823776454246414),(330,138549136597131),(333,1008911880251703329),(334,986407080079843475),(335,1008911879848984609),(336,16711991478),(340,1135030815048327307),(341,995415927595483293),(342,123155973857376),(343,71032767692543465094471831),(344,8486470648442263855218),(346,7933018794883762348185),(347,11806208971389616201745),(350,16644489331),(351,1117024664487215299),(355,1139532215182966941),(357,6711361570),(358,156),(360,8634058098081557733406),(361,67706930236360894014677025),(362,74962256293718162717466831),(364,16980336842),(365,71032915243979706371031154),(366,968374535870193809),(367,864778000343957537),(368,76170591772482038731997334),(373,113810192195630),(374,878307491057958945),(375,1008913531800895521),(376,1008913531800780833),(377,1425454),(378,8486470661088258408595),(379,36573585072016539659739153),(382,8523382168583600005267),(385,75264155630656302309892268),(387,69823768112991732306780275),(388,7084387480703087362081),(389,1058456975187476648),(391,532377691032703401500782886926),(394,1139545409791606890),(396,8302003214303781699718),(399,1085481322737180750),(402,963883583378350214),(403,1035941177416278150),(404,64685206127272410331078795),(405,959382729845350548),(407,123707340349593),(409,279801350429790208583092281358),(411,127008157278374),(412,7600882812768327278739),(413,1843395),(415,5030488226035647576346263380418592),(416,41210936229538910656258991798093021299),(417,41210936224587150240700897138117329011),(418,1040449725315334286),(419,136355549880457),(420,1040451924875534483),(423,1837518131225526347),(424,1486246157188956235),(429,98968060395688),(430,3689767698990916796488),(432,560846487607681651636061303842871993188384),(435,981897982156300426),(436,1053962723422486666),(437,1139531116342476994),(438,69823804979453883109982376),(439,119309226369078),(440,571993285735001815661434486886),(442,4766938247725361725835215040094342),(444,113813212414094),(445,8523220017003560591474),(446,8671010164365583343730),(449,8634058125027579117706),(450,68312352552513623454531698),(455,1040432131384664214),(456,138549068570649),(458,1040432681274703918),(461,65289927174381174294454407),(463,55918980662457585532928014),(464,1017933926738837618),(468,1753174),(469,842272098110136459),(470,7600878292668978028559),(471,9187514494833447780466),(474,1085484072456282306),(477,71032952232041246404968562),(479,581901641937062285611019812978),(483,1085484072456175761),(484,1013426478418247825),(485,16376160370),(488,932325396946477086),(491,1884342),(493,7933032297433958342770),(496,117112149532786),(497,120410953375858),(499,118211661160562),(500,120410684416114),(501,981902380739747986),(502,1747451636638908488),(503,981901281160478835),(504,1769969634775760968),(505,1121496924475957398),(506,1008911880251736097),(508,1053962723153895571),(511,98967590625448),(513,871582331471090706600543387680),(514,8523364149783822516363),(516,120410080870557),(517,1842004685469507590),(524,102816619495563),(525,1058466322848481478),(529,1945599024791339022),(533,12987052816778589241376),(535,1117015863091470423),(536,1040455772025577647),(537,873801141040594990),(538,1884215),(544,1121523315909517519),(550,616559731316978837805251838086),(553,8523391175782854901954),(554,101253441057952751914991695),(556,968389380887666823),(562,4868357728522676066388554661232682),(563,69823546729544850863652978),(564,1040449725516931207),(567,15101305051),(576,12214255649),(577,1040449723704696946),(578,16913318070),(580,15938495839775165251601),(582,12987016787981636993041),(585,74960558977053760920043654),(586,7932964730244871307328),(587,623969534768035393953360691214),(591,614090803557945502307043065990),(593,8892371076209278574706),(598,129208120270962),(599,15705358563),(600,15436898419),(601,15705333875),(602,102816082550899),(605,554659706595276793534137548833),(606,1013431425616593053),(607,616563962963234429616270745734),(608,616562451916671906465533198450),(611,69823509831548701609443443),(612,4169432591649756012561),(615,8855364976076176875535),(617,98967926169768),(624,824258249557745814),(625,118207567044679),(627,16711942240),(629,1085494518957334697),(632,954878033860771985),(633,1292586425544015904),(634,76473229078270016700874946),(635,8486470663288825045142),(638,623994324019910607679446466694),(640,571996912696964135681015406706),(644,70729023460508926341406892),(647,98967590600871),(652,139102919065757),(653,72844680538322124993282214),(654,616567892599378012461369319538),(659,9150593972440189042721),(660,69823804979456633566838958),(662,623994626214584615929455706284),(663,1135039063399170220),(664,127558851551271),(670,124258908258418),(673,123709756276893),(674,71032915262005098922950770),(675,134705409843314),(676,134705409581170),(677,134704335839346),(678,124808731189362),(680,134155586650226),(681,134154512908402),(683,136352327458880),(684,139104933027954),(685,136905641074802),(687,1040418382992457758),(688,932341891634405515),(690,1117027411990839411),(703,15053083658781287170102),(706,911220587444230069240163860512),(708,1020099166546597742856454406176),(709,118210990121095),(710,8670987648569691291822),(715,571996308270947812115398279283),(718,69823546711526053099217038),(719,8671010165468115255410),(720,96768164479022),(733,9150638968849547518027),(734,8486466158039661658246),(736,16913408182),(737,8523364149783822516369),(738,8634062633025789837426),(740,7674777888649368551563),(744,3514655),(745,3547439),(746,34155069282441135797829663),(748,12987016787981905813536),(749,1116998272919207993),(750,14497112150),(751,67706930105748257946779681),(752,810745251450986635),(755,34155991687204313848209440),(756,65289927079803932852248712),(757,13577312604387052888081),(758,3383583),(759,1058442131310518414),(760,626456298684318981464989507721),(761,10551893412126692392977),(762,3547423),(763,8302030249098034733250),(765,1139547609016713330),(766,15772114990),(767,7674687795764153901192),(768,8523413693231168536719),(769,8671010155020405497970),(770,3350823),(771,9298276030114432458866),(772,71032915284523648158122098),(775,34155991687194967395319822),(776,130868618297737561342558240),(780,71032915266509249380204658),(783,3547457),(784,1058472919582457970),(788,1058472370967634059),(790,16644841592),(793,1058466322848047218),(794,3187019),(795,711649014735487006),(796,1008911880117485601),(797,8523224525002308313241),(799,102815746908274),(800,71032693914591963844755650),(802,136354878668890),(805,123708816752797),(807,8523382168583667310797),(808,1035908187906162790),(812,117658348314654),(815,8634058125027579355278),(816,986406528176349298),(818,1121499123901980838),(822,3383659),(824,113811735699591),(826,12987016787981637378080),(827,7932937721842857205875),(828,1080944184179867760),(831,100616052662425),(832,85771705991302),(833,990909026748571801),(835,1116972981198831736),(837,1117015867252736089),(838,828762947018973298),(839,1085494517682487497),(841,2629935),(842,8486470661086043594866),(844,581900130225930512271197724686),(845,1040445877024571527),(849,7896026202252887867535),(850,864786795631353905),(856,1058469621383405766),(857,136353804320784),(861,968376736504078400),(863,1008911879848075288),(866,58033826439365945212018721),(870,16912932928),(871,9150422813657874776121),(879,9150621011632421322785),(881,279794095989244148338743451662),(883,1753143),(884,1062978720179241074),(886,9150296712870456139806),(888,279803768576604373966018437152),(889,264946674421302480245042307089),(890,7158178972145177116786),(899,15436316787),(902,12550561906),(905,873804443132616861),(907,117660630016064),(914,5030631862445638813233890301206625),(919,1058466322848080019),(925,129207382007947),(926,579421832554398342737652990090),(927,819735405792378934),(928,1523770),(929,837749804301860922),(930,864771402066083904),(933,136352327688256),(937,120410953302130),(940,981864992377716826),(941,1008886590141939808),(942,124259109585010),(943,124259512524914),(945,8634058125577939419334),(946,990879889489076371),(948,1139534964968824946),(949,594282250333222840224126910603),(950,1022417731398590602),(955,16712073328),(959,873801141309194354),(961,74962256293718162583183475),(962,114363102060679),(963,279805884528870633537433624608),(965,824246703410585742),(966,1058460275534569670),(968,932333094467453073),(970,1974428),(971,986406525491798130),(977,15436791990),(978,1008893737437323360),(982,15436791923),(983,264946674421302480245042307086),(992,8265105217604838694970),(995,8523413677836462268531),(1000,8634008573885799587975),(1017,571996610354788220889556443309),(1033,1058470171138973835),(1038,136353804828750),(1043,136354878570574),(1044,1058473471284658290),(1049,136354073329754),(1051,1121523315976298665),(1054,9187537021625127215218),(1057,16644751475),(1072,1058466322848489614),(1075,16711991398),(1080,7140022254965532469084536254709792),(1081,2398324453952106733582),(1086,828762947421626482),(1088,102815008710798),(1099,747675611052908593),(1101,986407080079966322),(1103,827020117424760866123944673294),(1105,864776900563828769),(1106,136355549855856),(1107,8523377665534265466995),(1109,8523233532200489115763),(1111,16644882646),(1112,16711991510),(1113,8265069192108837552161),(1114,16644882614),(1115,581901641900173301612312649862),(1116,8855148803293056737310),(1117,8670902060383414247575),(1119,64986551913254707258335368),(1120,9003029041347177382002),(1121,3383599),(1122,9150621011629736509529),(1123,1117012566839050271),(1124,14508844018487257410486286),(1127,1139539912234213546),(1129,136354878718048),(1130,6420237140058287759494),(1131,16980295862),(1132,19647110820264355939139598),(1133,12986944725439260139551),(1134,9150593986187708997784),(1137,15436791929),(1138,990912328974811250),(1144,136355146186839),(1149,11806425149669892284448),(1151,127008760848519),(1152,9187460451637516640371),(1153,102816619511922),(1154,136355549724784),(1155,136354475982944),(1156,1008893184392781883),(1158,1139537164260491366),(1159,100615985537177),(1161,16644751542),(1162,11142315338119512449038),(1163,8855364996965891448886),(1164,120960977100914),(1166,118209782210702),(1167,6863013045421294633075),(1168,96218408640561),(1173,1044962122311065775),(1174,1121520564580032626),(1175,118208238706841),(1176,16711630906),(1177,136898996682886),(1178,113811198836895),(1179,569508639874179046496250486899),(1181,129206643695786),(1182,3514721),(1184,1013428125940572305),(1187,138548264124550),(1188,129207314825423),(1189,1040449725382910154),(1191,34154552733070276633559054),(1193,14765744323),(1194,16913465558),(1196,136353267761230),(1197,1585386372356243488),(1198,96218878451851),(1199,8338910223695174844530),(1200,16913186998),(1201,1040432131183337622),(1202,34156139369243293977493518),(1203,4868332964279510029748641118535694),(1204,113810192195723),(1205,15100985398),(1207,136353804664890),(1208,136350045757470),(1209,136353804435486),(1210,136351656951838),(1211,96218006151307),(1212,87421443268753),(1215,1040455771018895529),(1216,824246153520504977),(1218,7932924192900087103622),(1219,13893132430),(1220,7932888173449789489298),(1221,14430003350),(1223,113811198828694),(1225,136352328237120),(1226,968375087236817043),(1227,136354475720800),(1229,71032952232058840738758770),(1231,3383631),(1232,23879015370789649801011222),(1233,1589814654229069838),(1234,1135044010933280880),(1235,1080987069696835665),(1236,1085494517078286505),(1237,62871780463815627174445190),(1240,1044962120432017583),(1241,1040432130981970062),(1242,15503745190),(1244,1058460275534192779),(1246,1139534962686836850),(1248,14508844000472858901004302),(1249,8670987641972487217325),(1250,972895731307700371),(1253,131956832125040),(1254,1843356),(1255,3481969),(1256,138555109695602),(1258,1080987070167130256),(1259,19647110820272602746191886),(1260,139102919475357),(1261,6494024117452704669832),(1262,87421711753366),(1263,118208171581593),(1264,12550856851),(1266,1794243),(1267,12550873269),(1269,105563720744993),(1270,8633913992245169733770),(1271,12550594707),(1273,986406527370879090),(1274,14161502355),(1275,932345738918355079),(1277,129207784038539),(1281,1080943079768596527),(1282,15101067328),(1283,10551893420373096783894),(1284,1013428127551529110),(1285,128107803238514),(1286,986406529921523826),(1287,1040449725315760270),(1288,129207717552333),(1293,1139534963089514610),(1294,118211594494102),(1295,14698561741),(1296,1080990919330308294),(1297,1080969475833340048),(1298,1013428127954157718),(1299,76171182131329593450250374),(1303,1116998273120706712),(1304,1017933924859535474),(1305,120960977657970),(1306,129207314825355),(1308,8486326530506415587462),(1309,100616052662419),(1310,87971601719435),(1311,9335110974215340597362),(1313,123705729622155),(1314,977398780709625990),(1315,932333094467453067),(1316,12550856818),(1317,986407080079573106),(1319,1121520564311597170),(1320,15772115083),(1321,123705729687699),(1323,8523364149785433104498),(1324,87971467567251),(1326,1121523314097250473),(1328,16711598134),(1331,113810125070481),(1333,1040449725517127830),(1334,1058472919582482546),(1335,62871780463815627778539664),(1337,1139539913509396685),(1338,1040455773166362759),(1339,8265123235304366096417),(1342,1085494518957400233),(1343,16644882547),(1345,8670987646369057202315),(1347,126457662562382),(1348,113810125013131),(1349,118209245339783),(1351,136353267212366),(1352,70730241085243671257890931),(1353,100953275899622719740313679),(1354,10671538209),(1355,1099007517198532722),(1357,118761685926023),(1358,120410952876146),(1359,4746653365566915461932288912212102),(1360,111225344855148633803726895),(1361,16913465574),(1362,118209782210575),(1363,100617193595030),(1364,824246703410520199),(1365,116010826260627),(1366,74962256293718160435232903),(1367,1121523315976364201),(1368,6863017558368448749683),(1369,100617059295367),(1370,1040455772629491847),(1371,1013427024885424281),(1375,1017933924591100018),(1377,29319698112943135964528654),(1378,594278926414552331282430550159),(1379,6752183951195412414550),(1381,1121514516997365874),(1383,1121520566325100658),(1384,1058466323317743731),(1386,10671538191),(1387,7785363769252576936051),(1388,127008761258150),(1389,614091105937023891002551746674),(1391,963857191877664907),(1392,1058470170803470504),(1393,9298240006267967611082),(1394,569518312461471699435135221875),(1395,36574175444396339576037408),(1398,129207382008015),(1399,1035928528602734689),(1401,34155991687204313848217632),(1402,8117544761522809675927),(1403,118211594018951),(1406,72544183090809514660061227),(1407,1013429227600052344),(1408,827042477460455760500823244872),(1409,107214867447922),(1410,1013428127752511641),(1412,1139547610090717298),(1413,8264825958692135903289),(1414,1058473471284396146),(1416,8486488680436113793171),(1418,12987485171139580911648),(1419,981904029939548275),(1420,1085494518957662409),(1421,986405979695497331),(1423,127558852821063),(1424,1121524412602171542),(1427,15772115117),(1428,1058466323384852594),(1429,8634044614227690414194),(1431,38386042735230309766337391595998986354),(1434,824250001945419890),(1435,118209782218911),(1436,1121523315238314134),(1437,1085496717980852429),(1439,1121523315976560841),(1440,1040450275608289415),(1441,7932816104309470052406),(1442,16711401502),(1443,842273746773524627),(1444,65288746528717261354746001),(1445,75264229494205337832972438),(1446,14765236257),(1448,1630414672719790139),(1453,9298240006267967594698),(1454,1044962122311327951),(1456,8670987639222433071242),(1458,9298240006267967594703),(1461,16913465459),(1462,114363102224523),(1464,9150620975342161502241),(1465,72543814313632103021019278),(1469,1040455772629557383),(1471,1044962121035997319),(1472,66196436900479983724126240),(1473,1117015867454496920),(1474,123709756268701),(1475,990878239953158289),(1476,9150666051479267909830),(1478,16174727222),(1480,1753203),(1481,67707963330591315329187984),(1482,87421443268750),(1485,1013428126947156118),(1487,123705729720470),(1493,71032730812578762820239498),(1494,29319698112943136232964110),(1495,7637771781922016583734),(1498,936862535705043083),(1499,34155991687204313848086545),(1501,579425459257975626493840007265),(1502,16174530590),(1506,16175071328),(1507,106665178562719),(1510,873796744135131270),(1512,623994324019996184319509495980),(1515,118208238706835),(1516,118208171499553),(1517,8486470663288824971398),(1519,8043748803868984664179),(1522,74961665934849711506137249),(1523,1040432681274695830),(1524,7158124910807975280774),(1525,113812541137055),(1527,8523413684433464967302),(1528,8265132242503755612193),(1531,968361341193633816),(1532,1040455773166624934),(1534,1008927275696242721),(1535,69823804979453883109982342),(1541,9150666051479267647654),(1542,1630414672719790122),(1543,1044962121573064870),(1544,128107534688406),(1546,127008760782983),(1549,107214665932886),(1553,963870386017198219),(1554,824246152513798230),(1555,71032730763038616022532234),(1556,968387731620356235),(1558,8117522254519789093010),(1560,15101280346),(1562,8265069173412978876431),(1567,1008911880251637793),(1569,12322934001327489499150),(1571,7600923336362504347663),(1573,8117549279416289493023),(1576,873801141846098054),(1577,12550774923),(1579,111230473491362686312390704),(1584,864779649812734016),(1585,1121524412870746278),(1586,8523413693231168536710),(1591,8043645194136902647841),(1594,1139539913509134509),(1595,1085491219147350155),(1599,9150566928848098377817),(1600,15101018170),(1601,16711680064),(1603,8855365002463449587776),(1604,12322906976431257542726),(1607,96218006151313),(1608,9298240006266692165771),(1609,7932924197847889428614),(1611,75264155684704447117074579),(1612,7932924197847889485967),(1616,99516541018265),(1617,8597025012095827361942),(1618,968374535332282392),(1620,96768768532615),(1622,1139516269445447713),(1623,1053944579802652841),(1628,131957033476281),(1629,16107970672),(1633,8043465011113440305175),(1638,96768768655499),(1641,941344690761965702),(1642,1058472916629209118),(1643,129203220455454),(1645,4746653365566915461945481910894726),(1648,13577312604387119996975),(1654,1135020365459497041),(1657,16174809152),(1663,1621353596187115559),(1664,9150666051479267508390),(1666,968374536943952011),(1667,8707921672960638042284),(1668,58639654547857848767987850),(1669,932345739924988042),(1674,10604183582),(1675,8486367051903113371681),(1676,8080516178031087280262),(1677,136903828914207),(1679,1053967122072944819),(1683,113810125013127),(1685,1022435325195247754),(1698,1044962121572728967),(1700,101167351849095),(1706,1040432681274720431),(1708,968375087236694151),(1709,8523364137141049614495),(1710,1121521114201645228),(1712,15100739608),(1720,1080969473349263407),(1725,7896044219949998620695),(1734,747746615026361894596247896098),(1736,1139539913039011979),(1738,10738720903),(1739,1135036313881665675),(1741,1008926175781453855),(1746,87421711687819),(1751,1040445877024596103),(1757,74962256293718161173700783),(1760,6863017558368784269427),(1761,12550840467),(1769,824254950418817166),(1770,1040455772226789511),(1772,7158165463545855164550),(1773,7600923328665922953231),(1774,1135012669817626657),(1775,10537304157),(1777,279803768724178326555694850080),(1778,138553096355871),(1779,837748701635272720),(1780,119859250954271),(1781,138553095315487),(1782,981890284366577728),(1784,16644882588),(1786,8855364983771751915550),(1794,16913031302),(1795,2064579),(1799,9150639005139001606187),(1800,23878388113937700028153887),(1802,16107659376),(1803,5866767257255587995782),(1804,12482994207),(1806,8634098644228005576842),(1808,136354878177310),(1810,16913318102),(1811,981890284365807647),(1814,16912924787),(1817,9150639005135377129515),(1818,136354073067610),(1824,16913465526),(1825,7600896314764337471503),(1826,128658296430698),(1829,136351925583930),(1832,8670956114573656211590),(1833,16174759994),(1834,136354878455872),(1835,138553096355998),(1839,136355549462640),(1841,16644751516),(1842,1080966172667240479),(1843,8634085138376321482785),(1844,1080949678986109007),(1845,1080983769819512863),(1846,91277847339953085911261201),(1851,1135024764042879065),(1853,1135035761440448555),(1854,8855419053355559501905),(1864,1135039054002921551),(1865,136349106462736),(1869,132503634141215),(1876,136355548913776),(1877,131956831314032),(1881,1058470170803527819),(1882,5111746641952664570107720509169711),(1890,1753209),(1891,7158178974346951868550),(1893,74962256293718160435437736),(1894,1040432681274704047),(1895,968376736571383955),(1897,8855477606204808044710),(1901,1085468127255666827),(1912,873801144329126022),(1913,16175022170),(1921,16644972664),(1922,1117019163707097185),(1925,15100788766),(1927,1134986275296911391),(1932,13960339651),(1933,14497276099),(1939,968361891486376071),(1940,702645114417717281),(1941,8855121781696299016225),(1942,614090803558139176332473483398),(1943,109412078436487),(1945,1135007166018035737),(1951,1135025314268897418),(1952,118761685377159),(1963,1135030266232520905),(1967,8486150854381987700785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2520a6c9ed05e5 0x51c01c815b9e82 0x129c2c584bc82cf 0x1140a38167187e) (w 0x56a0b3c10b0016 0x52425384bd0076 0x1140a381670536 0x21a01dc10b0016)) (q (w 0xb7c02080df0072 0x1c02281470076 0x345c42d403b8216 0x1ac0868af6810f) (w 0x51c01c8095000e 0x30fc1fa800b0202 0x114085803b0886 0x56e18487c4821b))) (q (q (w 0x43414d827905bd 0x2c02281470076 0x2e6c61f403b8216 0x9c08580450292) (w 0x28941e4410d804a 0x9408680390536 0x42c0058045004e 0x16a41c840258076)) (q (w 0xe608580279ac2 0x86410d81cf09a5 0x142d48116821b 0xe6085803901be) (w 0x15942a582870565 0x73c08b85a30b4a 0x2dc01983810126 0x2a6c7a0842501ee)))) (q (q (q (w 0x45405c84f10b16 0x140a3839b0236 0x9401d800b000e 0xa6c06f8c3f07ea) (w 0x96022810b0072 0xec005827b17f9 0x11401c810b004a 0xce6ee8864804b)) (q (w 0x1141fa81470a32 0xe42388b4c8073 0x1a0201cc039139a 0xee0a38bd7004a) (w 0xec4978a3d1e51 0x150c02286f7028e 0x2fdc4ee403b828e 0x1d6c3a281590d7e))) (q (q (w 0x51c5eb8025008a 0xa7a049c0390076 0x24c4ef8147147a 0x24e01c803b008a) (w 0x49c06d8e170279 0x9402280930c72 0xe401d814717ae 0x18e406d8a948073)) (q (w 0x51c132403b808a 0x98c24a40938076 0x144a05bc04501b6 0x2dc54a410b83e6) (w 0x24e01d8da50126 0xf9c259828f0201 0x29ac5ff808b063a 0x94138857b025e))))) (q (q (q (q (w 0x2de02282f1053e 0x1d6c05b8a3b0901 0x36c5238935004a 0x2de0a38045053e) (w 0x291c05b8bd70d89 0xa7c06d8025028e 0x2f642ef40b7808a 0x30208ac045004a)) (q (w 0x2b940878317058e 0x2dc00f8115001a 0xa7c06d82f1004a 0x24c01c8131008a) (w 0x3da01dc03b028e 0xad42108311012e 0x40406d8025028e 0xff458288a28127))) (q (q (w 0x1b0a04bc045091e 0xe9c34c40b782aa 0x12c09a85970962 0x1a9400f87db1bb6) (w 0x25dc4b4814105e6 0x11435587e90e8a 0x12f40a38bd7004a 0x2c1404982428183)) (q (w 0x11f406080b71ac2 0x16cc253809717ae 0x24e0a385a9034e 0x51c23f8279094d) (w 0x24bc02288a2812f 0x24a060c147016f 0x16a440d80c1012e 0x51c25081308127)))) (q (q (q (w 0xe40a380b70126 0x3cfc09f40938076 0x290c01d81470b52 0x9c01dc03b0126) (w 0xf240a38ab68127 0x1144f580110126 0x1144f540938076 0x271407c40978076)) (q (w 0x10341e481a70b5e 0x2de1e28025008a 0x2dc17684431e35 0x2d40c640b7808a) (w 0x7c18c83c904d2 0x2dc01c8025028e 0x25e01d8093012e 0x2dc05ac5770901))) (q (q (w 0x24e04980970076 0x3542f4817319a5 0x25e2218025028e 0x18dc00b814f0e89) (w 0x31bc0a78de6802f 0x11401d80930072 0xe46f6803b1e16 0xfba049c0450076)) (q (w 0x2de182837f0eca 0xfbc18285a70799 0x36e2f885e88183 0x3222060c0c10145) (w 0x36c0608e6708aa 0x51c1ea84170066 0x29dc61f83f5073a 0xb8c18688b30072)))))) (q (q (q (q (q (w 0x38419a8025064e 0x11401d80930536 0x11401d8bfc8183 0xa6c07080c10206) (w 0x30601d80450126 0xec02280930065 0x15c42d2852681b7 0x30424080db008a)) (q (w 0xca060c03b0126 0x151c2d140db808a 0x112436f40f99442 0x36c07c80450536) (w 0xfd40a38427016e 0x10f461f83c704f6 0x11414d81010702 0xfd401c814715ea))) (q (q (w 0x24c14d827b0182 0x107a05bc0450076 0x2ff206dc1470656 0xbbc05b841f0486) (w 0x304022803b0126 0x2e406d40f98072 0xbbc05b83f501f2 0xec049829b0182)) (q (w 0x35421240db808a 0xa6c06080b701b6 0x11401d809305de 0x1c7401c8e268127) (w 0xca05bc03b008a 0x22c5b880c18b4a 0x40405b8909008a 0x56c53b82ef076e)))) (q (q (q (w 0xe4022829b187e 0x1a0a05bc0930076 0x5c0088171097a 0xee40a48041012e) (w 0x51c04980b70782 0x5e01d8025008a 0x12f4020c0ff1411 0x10425e89ea8127)) (q (w 0x5c0228147094e 0xb1c01940418076 0x2de03882f2812f 0x11401d80410dbd) (w 0x1b7a020c0171e32 0xec0208443008a 0x69c04984a68083 0xa6c17682df0c96))) (q (q (w 0xec02281470082 0x9c14d4041802e 0xe400f8b4c8127 0xec53f89eb0082) (w 0x16bc5f84041808a 0x11401d81470082 0x101c084808c81b7 0x31c07b82e1007a)) (q (w 0x36c7ab8125176a 0x30fc01c80250342 0x16bc14d844905de 0x11401d8147002e) (w 0x23602085a50b5a 0x354210857307cd 0xa6c0438449011a 0xec02280410b5e))))) (q (q (q (q (w 0x7c18387108083 0xe40a385a9094e 0x10342ee808b002e 0x229c04b40178082) (w 0xfd420685dd003e 0x22c02280170072 0x5c5fe803b0082 0xbca00bc03b008a)) (q (w 0x25c5fe4039846e 0x110c1fa82ef088e 0x24c022803b002e 0x25200bc0450076) (w 0x68401f8a0d0096 0x1d4c50f81d30556 0x940a383e31466 0xbbc61f83f50536))) (q (q (w 0x2c40e5403b808a 0x5c01281a10dea 0x11417783f50536 0x21e00f8bfc8083) (w 0xec012804f0976 0x13e0228041001a 0xdc05c84f1010d 0xf44ed8095039e)) (q (w 0xbbc0f28049001e 0x10461f8ca10076 0x5c022829b07ea 0xc4407b4087828e) (w 0x72400f80b9048a 0x13c02581310256 0x51c01d8041010e 0xbbc61f83f50536)))) (q (q (q (w 0x314c0d0403b808a 0x5c012814714b2 0x10602283f50536 0x2d22027c2c5002d) (w 0x51c19e80b501c2 0xec0228c3f0536 0x3dc1bf8bfc8077 0x73c01b80b90076)) (q (w 0x13c02489db012a 0x51c650800f007a 0xbbc61f83f50536 0x31201bc041008a) (w 0x4c01e88bf039e 0x3540588ca1025a 0x940a380370342 0xbbc61f83f50536))) (q (q (w 0x108201bc041008a 0x110c00b80d513ea 0xdc01285a9128e 0xf22013c037004e) (w 0x445c384a70172 0x12f401f85fe8077 0x5c0a3803b0942 0xdc22180270022)) (q (w 0xdc0228a04804f 0x358401386c28077 0x1c4439b8391029e 0xda013c03b006e) (w 0x13a013c0270b52 0x9c0a381410092 0x51c5eb802502fe 0xb2200bc017004e))))))) (q (q (q (q (q (q (w 0x24cc0c2402584da 0x3c9c5eb8da50e7e 0x1cf2013c2dd02be 0xde0028daf0642) (w 0xee0e381d109b1 0xbca01ec22b05e5 0x2974179403f83be 0x11604f82f28083)) (q (w 0x13e03180690319 0x1e1a031c7f305e5 0x1f1c765406989ba 0x54172810a810f) (w 0x60c0c0820c811b 0x2560868be68127 0xc9204bcb091035 0xa9431d409f85fe))) (q (q (w 0x17d432981e8816b 0x17cc02c80b98bda 0x15f43538059874a 0x10442098ac2818b) (w 0x1e841d680c5018f 0x2bf410540c58afa 0xe3c04a40db841a 0x3a6c77940958372)) (q (w 0x3fe0c38bf881f3 0xd8c1c28a6d0615 0x20a2080c4ad001a 0x1d7407b831309d2) (w 0x22c0808adb04b6 0x2dec59d89d10b3e 0x26ca080c4ad14fa 0x10c40c680770cbe)))) (q (q (q (w 0x40e18e8a570fa2 0x26ca084c56b0fa5 0x2152085c095055e 0x42608481230ad6) (w 0x34aa08ace191861 0x1e0c1a28a0f06c6 0x2bfc35884b2822f 0x210c045831d0f06)) (q (w 0x3e4735411b8ad6 0x22c18e8640824b 0x4b603286788257 0x1972097c0530131) (w 0x1b3c438813183f2 0x15341a6822c826b 0x2f9c4b187cd1816 0x4f60dc87d30146))) (q (q (w 0x4f406180e10269 0xe8c57382f30372 0x1efc3e987c512de 0x4f61d18360826b) (w 0x4d20a4c09505e5 0x48c72541358246 0x12b46dd4135826a 0xa440988674829f)) (q (w 0x4c642a86db18fe 0x5440c5892111b1 0x14c1448c0b04b6 0x38404a8be712c6) (w 0x1fec0a781b90262 0x302c2a6830e8263 0x2545f3896300a6 0xbcc0dc81310186))))) (q (q (q (q (w 0x20cc71a8e7d15ce 0x4d440f8855108e 0x454092810901f2 0x1aa40358742822b) (w 0xe741d883990b92 0x12b408182f315ce 0x22c18e8a571712 0x4963e987c512de)) (q (w 0x492098c2d50115 0x3e409b8e6b0246 0xa0a092c1150212 0x88446c81a50186) (w 0x14c17986cf129e 0x22c01081030886 0x3994091804712de 0x45408480f9024a))) (q (q (w 0x1ad40358758824b 0xe741d885c90732 0x3032035c2f315ce 0x5c4021894b0ce6) (w 0x211c010843900a6 0xbcc11081dd00d6 0x12a4256884f0206 0x22c18e8a571712)) (q (w 0x1f0c42a88511066 0x4943ab88490ff6 0x45408480f9026e 0x6e44da814e80d7) (w 0x12dc25c853481f3 0x97400680f08213 0x1c401b83450132 0x389c03588c6806f)))) (q (q (q (w 0x4dc640815a80d7 0x328456f411580d6 0x8644f680950bc2 0x48c08a40958372) (w 0x34e0698962822b 0x4dc08a8c3114ed 0x1494374406b80d6 0x6cc103850f03b6)) (q (w 0x25208aca3f034a 0x15ac781407180e2 0x4d633d813c824b 0x11740e283e50d0d) (w 0x1c3c23d88430e76 0xaf4035856b13ca 0x5460ce876a827b 0x4f609e81250b71))) (q (q (w 0x218a0adc08705e5 0x190c62141678ad6 0x88434c80430696 0xea42b78f0282e3) (w 0x169c4e881a902e7 0x5c20bbc13d00d6 0x21d43b788910746 0x1da4233417180be)) (q (w 0x2794539859f1d8a 0x5c42dc806b095a 0x4f425680f905e6 0x29c489417182ee) (w 0x5c40358177895a 0x5ee5e28171827a 0x30c0708b0b11b1 0x17c11089070146)))))) (q (q (q (q (q (w 0x217c43180f905e6 0x4f40b8817b132e 0x9f45058b0c82e3 0x5ee25680a30742) (w 0x4f40b8806b103a 0x5fc0538ec482ff 0x4f42568171105e 0x2b5c4a4413d80d6)) (q (w 0xd7c20441718372 0xd7c34785a70e22 0x106a0bfc13d00d6 0xd04045831d088e) (w 0x4f403588430327 0x1cbc0c6417f82fe 0x2ad431981f2833f 0x5fc25686210b1a))) (q (q (w 0x1ac09e835f0002 0xea20bfc74b027b 0x1ac0bd81a18aae 0x4f44c9817f027a) (w 0x4f4237845e827b 0x61c680417f80d6 0xa745a08e51031a 0x5fc1ac8365034e)) (q (w 0x1ac09e89e50b66 0x6a62d9813c82ff 0x5fe15e817f1085 0x11ac57182110475) (w 0x65c68341bf895a 0x93456c8d01013a 0x2d845138359037a 0x53c2568abf02f6)))) (q (q (q (w 0x16a40df873b013b 0x27940bd8abf0352 0x5fc256806b027a 0x53e256875e827b) (w 0x1ac0bf813d02ed 0x54c00b8906827b 0xe4a0bbc13d02a7 0x5da0bdc313077a)) (q (w 0x3c3c09e417f8b52 0x5c421417f82fe 0xefa0dfc13d0353 0x5fc1e484a71422) (w 0x11c400b8147029e 0x4f40bb89e5059a 0x11c457681bf00d6 0x5de0358177059a))) (q (q (w 0x1fb40bfc0171d89 0xbca09ec13d02ee 0x107456b41778862 0x26cc02689ec837f) (w 0x4d44618208838b 0x2244707805f0442 0xbcc3b7882f10c6 0x130c043856b038f)) (q (w 0xaf4092813d0966 0x61a043c74b0352 0x2dec0008bf905fa 0x6a63c18842830f) (w 0x21c09e84b3024a 0x6e412a8dd8810f 0x5bc02780948393 0x104434580590d66))))) (q (q (q (q (w 0x117a027c3a9026e 0x19d4329866d16a2 0x12a448c8a33009e 0x1c3c2dc8dbb08f6) (w 0x20bc7818891038e 0x205c043806b0986 0x218c3e981370a4e 0x29aa027c13d1116)) (q (w 0x41f181871a56 0x96c069800280b3 0x128c0c68caf07d2 0x1a1a04ac0010fa2) (w 0x34e0008abf16f6 0x6341f489d90b71 0x14120b7c0010fa2 0x10c339840b069e))) (q (q (w 0x3743458786838f 0xc8434d8035073a 0x71a01acb7f09ba 0xd402989650a2e) (w 0x645bf84dd068e 0x11ec48c86871c3a 0xbcc70782211132 0x3c0c448870f02de)) (q (w 0x402c80d30952 0x1ac228804f070e 0x205c3b78875010e 0x218c3e981370a4e) (w 0x28ca00cc13d1116 0x1c3c44c803588f6 0x64043806b1226 0x26cc4f989ec8033)))) (q (q (q (w 0x14c72182f30372 0x1efc09b83e30252 0x394c3e783a312de 0x21c09e87bf0f8a) (w 0x30c54e404f80d6 0xae40708a9c81a7 0xf8c2518caf02ae 0x10a42798a0681bb)) (q (w 0x11e450e84670186 0x117423182ab08ea 0x3861f185a713a2 0xbcc07089d91061) (w 0xf8c09e879501ba 0x3b145e2808700d6 0x119a070c01901bb 0x11dc0908473066e))) (q (q (w 0x3b140abc3e308ba 0x4a20b7c9e50372 0xd437e805f1cd2 0x5bc1798ec507c6) (w 0x6404385b900d6 0x55c483403581c2 0x241a0b7c7ff0372 0x77411088c901a6)) (q (w 0x16e2069c137186a 0x217c06982f302de 0x13c070803510ba 0x54c043813d00d6) (w 0x13e2b88160806b 0x1ac02780351225 0xd601a8019010e 0x2a2027c04f1225)))))))) (q (q (q (q (q (q (q (w 0x128c04a8abf0c0e 0x1d9a04ac0010fa2 0x3b12069c181040e 0xd44f2805980b2) (w 0x13c00c806b010e 0x6603580870032 0xd600c80dd0fd9 0x155c09483e30751)) (q (w 0x1ac0438035190e 0x4dc62387db0fc2 0x1fb40bf801900fa 0x21c4f280590032) (w 0x264c00c87ed00d6 0x15ac31640198032 0x13e2d48018806b 0x119a043c0350031))) (q (q (w 0x28cc235846d0bee 0x64027895513ca 0x2bba00cc06b010e 0x29fa027c2f30cee) (w 0x2eec179406b8032 0x1d040918644810f 0x28cc45740dd8032 0x38644c870f08f6)) (q (w 0x15b41f1890d1109 0x6406e80e111c6 0xec45db401980d6 0x37612784e080d7) (w 0x62070c7d105e5 0x346c00c41298b5a 0x5862d28e5682a7 0x10a0b7c5a50031)))) (q (q (q (w 0x2652021c5d30126 0x39c34a40938532 0x6062d2883082ff 0x71e2f0895d0a11) (w 0x72e2f78dd30345 0x37020e7c1bd1a89 0x19dc2ca81c902a2 0x10c342415189de)) (q (w 0x17c110853910f2 0xbcc0dc815083a3 0x13744d283a303a2 0x6fc5c041518032) (w 0x6e449589b10216 0xfdc31a83ec8217 0x126c196837306a2 0x1974067838b11b6))) (q (q (w 0x74425b80430c86 0x42c179805f0442 0x11440a88e911126 0x54c27d816f0252) (w 0xb9457189528217 0x4a40a9810b05d2 0x17d407a410b82de 0xe3421486430842)) (q (w 0x116a0a8c3a30526 0x6bc0a88053038a 0x10c418681bf134a 0x6427684b30372) (w 0x6fe0df84da82a3 0x74e0b789a50031 0xbcc0e983a303a1 0x5bc0a984dd02a2))))) (q (q (q (q (w 0x2c7c06741518216 0x74425b80430c86 0x17c44983a30442 0x33e259892b05e6) (w 0x42c0678e0702a1 0x6045c8812902de 0x16940d740cf8032 0x1114233410b8032)) (q (w 0x1172094c2ff0602 0x6409483e30216 0xf8c23485a51c0a 0xc4590410b8032) (w 0x289c0de8b0d049a 0x2b841b285a50b5a 0x12b45578abf149e 0x15344d38b808253))) (q (q (w 0x134c3f982291366 0x3b346aa824f06b6 0x27b20a8c4ef0b2a 0x26c41928005005a) (w 0x16b409481b902a2 0x10c32e81e882a3 0xe8c11081d1096e 0x6be179805f1126)) (q (w 0x16b40b783a902a2 0x54c067810b0032 0xe8c4d185d882a3 0x347c6aa41d19126) (w 0x26cc10c81fd0606 0x118c0e88053038a 0xa9456f41d18372 0x15340c68d5512c6)))) (q (q (q (w 0xc6c0e8845d07d2 0x4dc49589b1061a 0x5bc0a881af09da 0xea400c81290b5a) (w 0x6040a980cf0216 0x33e0a9801913ca 0x2ac2085c57310cd 0x42c00c41298546)) (q (w 0x5bc4184151819e 0x7462d3881a835f 0x16942d681fb1125 0x640a8815307c6) (w 0x77e594823083a7 0xe844f9827d0435 0x3bc0ef84af0b8a 0x74c029817f153a))) (q (q (w 0x54c0678151026e 0x31c05c813883a7 0x33c0e988b08173 0x31e0a989e50032) (w 0x11344d0830d1135 0x287c1a580c301de 0xf8c09b8461153a 0x16b44e5417f82fe)) (q (w 0xea402f80b90746 0x31c17989e502fe 0x54c0a880cf0032 0x139c00c40b9835e) (w 0x112407840b98172 0x2c00a898b1e36 0x33e0b787b6818f 0x119a078c5770172)))))) (q (q (q (q (q (w 0x132c28e855b143e 0x29c1f18a4b1136 0x54c1f18b03047e 0x29e00c80f10172) (w 0x2e405381910751 0x16ac0ea40a78032 0x54e0da850e82a3 0x3fa0a8c5b102a1)) (q (w 0x10ec1b840ff831a 0x5be4c384c30116 0x5fe1b7808b1721 0x407e898b01fd) (w 0x35406f80fe81fb 0xa45e6853c81ab 0x64617482be81bf 0x12040d7c0170dcd))) (q (q (w 0x74e00b8b90836b 0xba400580110119 0x1bec238845a811b 0xb9417381230ff6) (w 0xd4c1bf88e48247 0x30540a141df8c9e 0x2b144c341e591fe 0x7a617d82f91e32)) (q (w 0x7ce214808b1189 0x8d20fcc90102dd 0x1a2a0fdc2f300fe 0x63479641f383e6) (w 0x6ae0d582f283fb 0xbca0f7c1ef05e5 0x7b417941e383c6 0x1e603c82f283db)))) (q (q (q (w 0x202042c2050109 0x81446a4081840a 0x84610a82f2841b 0xbca0fbc20503ed) (w 0x7ac17942158436 0x6e60dc82f283d7 0xbca039c07305e5 0x84c179406d80da)) (q (w 0x1de03b82f28427 0xbca03fc07f05e5 0x7841794219845e 0x86e10289aa83c3) (w 0xbca114c32905e5 0x814537422b9386 0x8be4d482f2845b 0x28e2118c20516c1))) (q (q (w 0x2fa41794233840a 0x8de1028bee846b 0x2ffa11cc205126d 0x2fac179423b840a) (w 0x90665782f2847f 0xbca121cccd05e5 0x34241794245931e 0x95668582f2849b)) (q (w 0xbca12ecca905e5 0x26cc179426392ee 0x99e54f82f284cb 0xbca134c92b05e5) (w 0x13ac179426d9ab6 0x9ee6dd82f284f3 0xbca147c2051a0d 0x3b2c1794291907a))))) (q (q (q (q (w 0x70610281c0853b 0xbca153c2050b19 0x341417942ab9922 0xace76d82f2855f) (w 0xbca15acd9705e5 0x29d417942bf906e 0xb2664782f2858f 0xbca16ac20505e9)) (q (w 0xeac17941a38346 0xb7e4b182f285af 0xbca171c81305e5 0x142417942e59566) (w 0xbc66aa82f285db 0x172217ac51b05e5 0x81429442f9840a 0xbf645d82f285f7))) (q (q (w 0xbca180c37505e5 0x8141b641ad835a 0xc1e1028b2e8607 0xbca0e1c1c305e5) (w 0x22dc179420f841e 0xc2e1028c268613 0x1192187ca8b05e5 0x128c1794311840a)) (q (w 0x8061028200862f 0xbca041c2050105 0x15417941b7836e 0xc664c482f280ab) (w 0xbca0cdc19b05e5 0x1784179431b956a 0xc9e2b082f2864b 0xbca0ddc1bb05e5)))) (q (q (q (w 0x12d417940ab8156 0xb4e16982f28653 0xbca195c2050c31 0x81419c405180a2) (w 0xcd61bd82f2865b 0xbca123c24705e5 0x43417940b5816a 0xcde10283ba821b)) (q (w 0x182219cc72505e5 0x72c1794205840a 0x4a609482f28397 0xbca0e2c1c505e5) (w 0xdc179417182e2 0x7260e482f2806f 0xbca081c10305e5 0x19dc1794095812a))) (q (q (w 0x71e0e382f2867b 0xbca038c07105e5 0x5c1d440f981f2 0xd060a382ea85e7) (w 0x502033c0670281 0x5c0a3813f0d46 0x8dc04f8366868f 0xb4c11a409f8462)) (q (w 0xd460a887ee869f 0x395a1a9c16305d5 0x5440194361854e 0xb4e06882d286cf) (w 0x33ca1b6cb651cad 0x4f4089437182a2 0x308a09ec43502a2 0xdf4183437382ca))))))) (q (q (q (q (q (q (w 0xc1e256802f0146 0x1efa1bacbab0c41 0x14d21bdc7cf0de2 0x169409e437f8442) (w 0xd9a1c7c7d50703 0xf8456743678702 0x130411580f68703 0x289c06f80a30702)) (q (w 0x2d94148831b05c6 0xdb2115c4ad167e 0x15dc09e84ad0b4a 0x29c1a842e3886a) (w 0x13ec0a8855f05c6 0x10d42bb813d0b4a 0xc1e18386e685c7 0xc1c17181c3071d))) (q (q (w 0x9c421a857705c6 0x3da171c13d0b5e 0xc1e00683810616 0xc14147c52f051d) (w 0x257c12f83eb033a 0x2cfc115830705b6 0x2c0c25685a516ca 0xc6e1b382e28617)) (q (w 0xb2409f80d1053d 0xc6c15a81e5069e 0x2c0c25685a502a2 0x15dc1388435027a) (w 0x4f42d782e3028e 0x7961b28b5a81a3 0x13b419b8197051d 0x794118835901ee)))) (q (q (q (w 0x2c0c25685a5029e 0xc140ce8bd0829f 0xb6c4af83eb04be 0x3404f4197895a) (w 0x53c2568197000e 0xb8c00b830b01a2 0x9c421a813d0b4a 0x27e09e85ad0aee)) (q (w 0x2dcc0998a23017d 0xb4c14f40d193aa 0x4ce0368147027e 0x54438e8c830031) (w 0x34e0c180d2827b 0xbea0a7c5010115 0x3ec04583050a02 0xe9c27f838a8307))) (q (q (w 0x65e0ff85eb00b6 0x44a111c2231cd9 0x22a118c1510032 0x1694118425f8892) (w 0x1b0a15ac351051f 0xa2c06480530dc6 0x1bac0ef8379006e 0x29c12f80fb063a)) (q (w 0x31c04f81510e6e 0x8c4147857704e2 0x1d040e18435056a 0xa3c449857d0752) (w 0xde40298872806f 0x3ec18e86eb0e6e 0x206c138825f0306 0x81c11e8cfe814f))))) (q (q (q (q (w 0x145c461833107ee 0x2a8409a86750bb2 0x1a14053883118ae 0x21e473d86110cba) (w 0xa3c2bb888d0ee6 0x130c04f82310b02 0xdc15a8221086a 0xa3c449857d0752)) (q (w 0xde0d7828f10ca 0xda04fc5a51325 0x1b0a01bc2310b5e 0x32644680c7832e) (w 0x55636181550dd5 0x91201bc16b006d 0x65e011816b85fa 0x1c6439a80870e51))) (q (q (w 0x21e0a88019006e 0x6be0a880191c41 0x8a0cbc037032e 0x2bc46941c3806e) (w 0x65c04381c301c2 0x6466b8734832f 0xbf40a441df82a2 0x8c60ef807f0386)) (q (w 0x56c15e423d832e 0x8f60cb823d0966 0xa3e07c802319a9 0x16601b80590e31) (w 0x1cd402c810312e5 0x8f414781910e32 0xdc0a88019032e 0x5f215ac1c300b3)))) (q (q (q (w 0x2db4175809101a2 0x7142d080d901a3 0xcd40a48265029a 0x16403f82b50372) (w 0x640cb823d051e 0x95202cc03702a2 0x1620cbc5a50556 0x9560bc823d8b4a)) (q (w 0x912147c0ed0489 0x8fc03f8001049a 0xdc11e87b6847f 0xad6152868c849b) (w 0x2b2c2de835f1cad 0x9542d282ab144e 0x261c12680590362 0x455f82348557))) (q (q (w 0xc9c17642c9930e 0x6c4164816085a7 0x16412a82ab095e 0x16442a94161849a) (w 0x96c39783e90502 0x16940d8808d144e 0x12bc55f89468557 0xaae2d281b10556)) (q (w 0x395a164c077128d 0x16940b080770556 0x58602c8255049a 0x121c61642ab8386) (w 0x9f42a9817d0ab6 0xc9410a802901b2 0xb4c0268357048a 0x16f4133800d04c6)))))) (q (q (q (q (q (w 0x65c2578a4f051e 0xaac0d885a5047e 0x54412a816100fe 0xa640e4404d80b2) (w 0x9942d081ef09a6 0x5860dc89b50252 0x30c6bd8ad714d5 0x1c6c354822511b2)) (q (w 0x39c5a541978f9e 0xc245fc80ff181e 0x7be0dc89b50362 0x5c65b2819f02e1) (w 0x84410e8cc311b1 0x6e4164801303c6 0x5c439b805300fa 0xa640cb81ef0752))) (q (q (w 0x1dc0e48289054a 0x6c40b08053016e 0x6e44da812900fa 0x8f402c804d049a) (w 0x244225811c82e3 0x13c415280bb011e 0x2db456f84d3048e 0x9940a685a103c2)) (q (w 0x2fe44da81290292 0x722047c1b90966 0x135404780770b2a 0x6e44da81710966) (w 0x164026824d0362 0x91a047c1c300ef 0x7841758b6d0122 0x9940b085a1029a)))) (q (q (q (w 0x1fc04781b10372 0x1de02c804d00ee 0x23e07d82ff02dd 0xa048c03714c1) (w 0xfa415a82f10482 0xb7a001c15104b6 0xc0c6818b01be 0x6e44da81b10002)) (q (w 0x4140838c4a8007 0x1cdc5b985490a3a 0xd6c192819b057e 0x2b7c15282f1049e) (w 0x5340e2802903c2 0x40c0a482650b42 0x6e44da822b0006 0x1dc026824d0b4a))) (q (q (w 0x185c146400380b2 0xa2406181390bda 0xb2412d82f105be 0xc02980b70e6e) (w 0x1dc2d2807d0362 0xe026824d00b2 0x16840a681c501a1 0x1fc05a8335042a)) (q (w 0x16944da822b0006 0x13403b824d0372 0x50a001c15100b2 0x1de099805985fa) (w 0x2dc0e582970601 0x26d413f8c3f0536 0x1de0a380770372 0x51c61f807107e9))))) (q (q (q (q (w 0xdc2408077002e 0x134175807182a2 0x25aa001c003028e 0x3c2c001404d806e) (w 0xa03bc1510032 0x16203bc0770b5e 0x16a4001405980fe 0xc03b83530e22)) (q (w 0x1de66d83828007 0x2d601b8b8d0005 0x54400c8bbd0005 0x2ee00185ad016f) (w 0x29fa043c5b3010d 0xb4a068c0030b5a 0xc159800f007a 0x1dc5958234801f))) (q (q (w 0xa3c1c2403d930e 0x8fc01e800d001e 0x1fc0b580e1095e 0x3e05a80d10176) (w 0x1504114403d8462 0x1fc05b40778486 0x2fe456c8077029a 0xc01e84b304d2)) (q (w 0x16b405a800f0372 0x5ac66a403d8006 0x24f424c890680ef 0xb3c05e861d08c6) (w 0x8741da868b03f6 0x53463b82eb01b2 0x16840e28397021a 0x2dc03f8215048a)))) (q (q (q (w 0x6403b80950206 0x6e44da807d02a2 0xf418b82890b4e 0x16b405a8003001e) (w 0x2bbc394400f8006 0x16439a85b304fe 0xd04043403d828e 0x3c2408003007a)) (q (w 0xf60a88019006e 0xf417585b300e1 0x16b400781470006 0x3a410b40038006) (w 0x38c12d8232801f 0x3b45448b42807b 0x6bc01b88af07b6 0x6bc33888b514fe))) (q (q (w 0x1e943ad4059916a 0x174c6c64071853e 0x36bc17c80fe80ef 0x1c84573839d1172) (w 0xa0a03fc31d0e62 0xecc116821b0f0a 0x1ca401081a707a2 0xc740458b2b00fe)) (q (w 0x1c8439a856b12e6 0x1c740ef8bbd0e32 0x6402c80370006 0x5c4b9407f82a2) (w 0x54400c807f010f 0x5fc195891280ff 0x25602c8003006e 0x124a05ac0890ded))))))))) (q (q (q (q (q (q (q (q (w 0x230401483e11512 0x2dec0988315152e 0x54425682050b72 0x1640f484fb0006) (w 0x1224360402980fe 0x14c0378429023e 0x218c08b808b01da 0x3aa42b588430442)) (q (w 0x54404a80290e96 0xa603f80590006 0x1be01b802300fd 0xa404ac0371719) (w 0x25242688ad6816f 0xd7c3b6868f0836 0x16400182a70002 0x2cc0be40bb80fe))) (q (q (w 0x4fc3c6811105c2 0x2b5c55583b50366 0x29ac1fd85c3098e 0xc7404580ed1316) (w 0x1fc02c85a702a2 0x81408040b38176 0x2ee02c85a70006 0x2dc05d80b31085)) (q (w 0x2f9451d40298052 0x109c2638aab07ba 0x3b43c18b19030e 0x210c40b831d0116) (w 0x16401484b30ad6 0x2612059c07f00de 0x2cac202834500f6 0x243c38740b781da)))) (q (q (q (w 0xea42b784c303e6 0xa403780b3016e 0x197205ec05900fe 0x1acc03bc48d00ee) (w 0x8843b7887514ce 0xdc44880bd1cc6 0x5443f689070986 0xea42b780031c66)) (q (w 0x1fc03780b3016e 0x2dc0b9802900b2 0x164014806f0166 0x814023402980fe) (w 0x8ec05d80b680df 0x10fc03d814f044e 0xc7404580210872 0xc2b5856f0752))) (q (q (w 0x86014807f00b2 0xc095884300dd 0x8440b802900b2 0x16a405b895480df) (w 0x1ed403785b30236 0x16401b80290042 0x1e2c31c402180fe 0x28ec4b481fc8053)) (q (w 0x3643c8406f93ee 0x2ce0a381270c72 0x177c24f831f0925 0x27dc1c38a3b12d2) (w 0x64403740bb828e 0x84240807f028e 0x2ec2d98059006e 0x1fc01080370902))))) (q (q (q (q (w 0x2984010c15100b2 0x16940104059806e 0x1fe498802080df 0x1bc00184b106c1) (w 0x43198a268177 0x395c04680210362 0x2ee05d806f00b2 0x484430817b0101)) (q (w 0x234000835f15da 0x233c25f820c8103 0x23407d81f906aa 0x1640d88b910102) (w 0x20605d80030042 0x2bb417484531721 0x2ec00182a706be 0x34604087d4817b))) (q (q (w 0x34405e80811bd5 0x257a040c0810e6e 0xd541b180fb0316 0x2cfc527830715c2) (w 0x12b4102808d155e 0x6c400180bb0102 0x82040c02100b2 0x1bc019408d8b5e)) (q (w 0x2f62b987e48177 0x1cb2068c06f02f1 0x1bc6f240df8ae6 0x19444f281f081c3) (w 0x1640d88001157e 0x34404084af0042 0x40e49e84028203 0x845a2810101c1)))) (q (q (q (w 0x4060a88c8281c3 0x377c24c41058042 0x29ac6f48d9b014a 0x4e406180fd098e) (w 0x36c30685d1127a 0x5bc21481a500a6 0x2cfc1d4808b17f2 0x840d884b30aea)) (q (w 0x20407081050006 0xfa42fd40a580b2 0x62c2a840db84b6 0x6c400080db031a) (w 0x1baa06dc5590796 0x32c38880ad0162 0x1b0a056c8c90186 0x2b402980570b3a))) (q (q (w 0x154c2ad888d03ba 0x295c12d83e90752 0x6c40008947002a 0x379400182210042) (w 0x414052807f00de 0x15e02c808101c2 0x8402c80db1cd5 0x2d1405280571126)) (q (w 0x54405d808d0042 0x842d680210b5e 0x1bc4a38c2900af 0x389401080590362) (w 0x1640d8803d00de 0x15c010800301a2 0x275c081860c807b 0x4ec0d282890106)))))) (q (q (q (q (q (w 0x14c6b88ad71556 0x170c535810f0852 0x22c076808f01fa 0x5442ba83a9063a) (w 0x15c0f4803d0006 0x1fe01080590362 0x2cfc570830709f9 0x1fc2568a4f155e)) (q (w 0x7a402c81b10b4a 0xf402b80210006 0x2060768a6a80ff 0x1c446d280770d85) (w 0x39ec54480d91cee 0x88401b877310f2 0x219444980570006 0x4403a808f020a))) (q (q (w 0x130c02b806f128e 0x1640d8807f007a 0x325c55540758042 0x1de05b80810966) (w 0x230c041ce7b040d 0xa240d288fb0c2e 0xd442ba887d166a 0xea4037813b0006)) (q (w 0x1fc02c807500ee 0x16b40108057007a 0xe01085af0042 0x28ec4b48a670bbd) (w 0x16bc0a389f70166 0x15c00180370902 0x77a001c1510042 0x3c438c40218b4a)))) (q (q (q (w 0xc01b81510f36 0x15e0108350807b 0x1c6202cc0b90e6d 0x1be01b8151019e) (w 0x544037800300b1 0xe32010c0570042 0xea202bc20b0a62 0x1cd44b8815b009e)) (q (w 0x4f405c87290b4a 0x12cc01e81510006 0x4f405c87370042 0x13e01e81510006) (w 0x13c02ccae71a29 0x1c8c39887290746 0x54401e813d0172 0x2e4641403d8006))) (q (q (w 0x1bc00181510032 0x7f40e386a0809f 0x2d040358ca501ba 0x161c2c184370dda) (w 0x1c840a8871d0852 0x15bc1d48e210906 0x1612035c7310e6a 0x14c30f89cf112e)) (q (w 0x19d44b3865d0cae 0x1c740ab82d100d6 0x38840db872102a2 0xe8c39a856f0752) (w 0x1bc39187310e52 0x13c0018021007a 0x13c5a2804f0e6e 0x1ca41d180588043))))) (q (q (q (q (w 0x13c38e87230e62 0x8600181510042 0x1f42ab83390751 0x40401b81510f36) (w 0xc341498a8e807b 0x1084213813b0852 0x52456b891f00a6 0xc19c80ed0372)) (q (w 0x13e01082bd1086 0x13a035c1c30041 0xa4c418406f8216 0x10842138429061a) (w 0x6e40b08ad700a6 0x13c2d2800300de 0x1ac01080ed067a 0x3d7c09a406f9722))) (q (q (w 0x3224383899f05ba 0x138c5d640758ec2 0xd3448e805300ea 0xc6203ac0ed109a) (w 0x391203bc0ed1622 0x269c543857300ea 0x2b5c03b891d00da 0x13c2c0803d17b6)) (q (w 0x3b419e800300de 0x108201ec06b0042 0x9b413481bf0b32 0x84076803d0372) (w 0x1bc259804f00d6 0x1b60018180807b 0x2b9201ec03d1721 0x3b448f81b900ee)))) (q (q (q (w 0x1dda037c003067a 0x59a01ec04f007a 0xdc3d3806f0156 0xf601e80211722) (w 0xd243438d911239 0x43c2688a82809f 0x13c076891f0d0e 0xcb4387404f9156)) (q (w 0xf444c8003009e 0x822027c02100d6 0x230c0278e33154a 0x15cc3b78221026a) (w 0x2a3c2b5874b14fe 0x84001803d02a2 0x1be080804f80d6 0xb5403ac2391239))) (q (q (w 0x2d0a03bc0ed0006 0xdac22f83e50096 0xddc1ae407f8242 0x126c29b833307ee) (w 0x32644d386c3093a 0x1a1432e810908a2 0x247403f8053023e 0x1dc45580ed1672)) (q (w 0xdc010840d1836 0x1ac001806f0442 0x1c42046c04f007a 0x247403f808d065a) (w 0x22ac2068c1b006e 0xf400180771672 0x1ac01080ed009e 0x23600186fc80ef))))))) (q (q (q (q (q (q (w 0x108a052cb151525 0x14c41880ab823e 0x43c4d3830d123a 0x1694388832d05ba) (w 0x13c037822100ee 0x1ac001803d01da 0x2145ca404f8042 0x13e0278b9080df)) (q (w 0x13c09d80750079 0x1d6010806b01da 0x14c64c8d71023d 0x13c754407781da) (w 0x19e46d2870a815b 0x247403f88928163 0x2472059c80f006e 0x1fa450180b79932))) (q (q (w 0x133c05540b98276 0x2e405b882b134e 0x2ce4059810f061a 0xf407680751156) (w 0x8409d81510fd2 0x1ac056804f0006 0x1fc432404f9722 0xdc3d387ff123a)) (q (w 0x1adc02d80aa80eb 0x217c1108821134e 0xcb416e810f061a 0x22ac59c80750e06) (w 0x15ac2b9886310b6 0xdc3d3800301da 0x13c0a887e10042 0x2ba01ecb91007a)))) (q (q (q (w 0x1cc107404f861e 0xcd413681491816 0x3b402780f90372 0x10341578ac6809f) (w 0xac403ac30f01da 0x1fe010803d00d6 0x52403c8073158d 0x1ac076807f066a)) (q (w 0x1fe010803d081a 0x1ac01082e5015d 0x222c0eb8652815b 0x20742b788330cea) (w 0x3640ed842f05b2 0x1cc0a48265038a 0xea413d84a9041e 0x8419a81b900fe))) (q (q (w 0x2b403580f90322 0x5442dc8003007a 0x2ce03f88b1015b 0x18c52786010345) (w 0x6e400184ad0522 0x1e4039818a80c7 0x10205bc14905be 0x134c0cd851d148a)) (q (w 0xbc4127854d0a92 0x90c13281e11aba 0x3a4632820f00e6 0xcd44da8063016e) (w 0x1ac05680b30372 0xf4010800300fe 0xdc53088b480c7 0x1ce0a88e5480d7))))) (q (q (q (q (w 0x2b9c4418aa50231 0x1cc11088270746 0xc031802100d6 0x20c203fc10100e7) (w 0x46444240ad8006 0x269c36180ad00b6 0x8842d2871105ba 0x84035807300fe)) (q (w 0x22bc035c00300c6 0x2cda035c06b1162 0x1ce21b86d118c2 0x88c03fc0b50d55) (w 0x1cc33a865d0ba6 0x1fb407680a30fce 0x5443dc87db0f36 0xcfa039c003006e))) (q (q (w 0xc01b80ad922e 0x269c16e808c8167 0x2cc001882f15ce 0xf4010806300e6) (w 0x230c00e40b980d6 0x15fc71981350c0a 0x2e41d18ae70ede 0x88405980ed0146)) (q (w 0xf4010803700e6 0x103403584c300c6 0x35c46ed87ae803b 0x1f7c039c6f70112) (w 0x3b405187e70cc2 0x1ee43ed879b190e 0x2e6001803702a2 0x227a05dc0910039)))) (q (q (q (w 0x1b0c02d811f0c86 0x1b42d2871105ba 0x2ec07686610146 0x8400e80b90442) (w 0xf4035800300c6 0x4040a881a1003b 0x1f6c03987b88173 0xdc0a8879b0006)) (q (w 0x18c05980b880e7 0x2ee001881c8167 0x16c0a181650d51 0x10ac32e811f00a6) (w 0x1f4c3e0837b0d9e 0x8411083a90006 0x2e405980bb0746 0x2452065c063003a))) (q (q (w 0x222c09a88c315aa 0x33e110856f0ede 0xe8c2c4876f0269 0x2ab408a854481a3) (w 0xc0a884ad0b72 0x32c06888c3019e 0x8841d484c3007a 0x2e405980bb0042)) (q (w 0x32e031806b003a 0x76c0ee86e911e1 0x34c55085151b1a 0x195c25b85d3139e) (w 0x19d43c386cf0cba 0x32c06c842f0de2 0xdc05980bb0746 0x1ac261803d0042)))))) (q (q (q (q (q (w 0x2e4110801d0752 0x24604880b380c6 0x4d2036c06d0165 0x190c4cf85d301a6) (w 0x1a441440bb8442 0xd2c1c4830d081e 0x12b45578a4f15c2 0x2b5405540698746)) (q (w 0x841d18221081e 0xea405c809100da 0x20a065c063003a 0x197414285d3034a) (w 0x32c37886750512 0x273c14a80c88107 0x19d432e86570ba6 0x38c06c89471cee))) (q (q (w 0x2ec03485a501d2 0x1b42c084c30042 0xea405c80b30122 0xf4031806b003a) (w 0x169405d80690106 0x2cc2c0809100da 0x130c00e83a90172 0x7601e806300d6)) (q (w 0xf4448804f1d89 0x8401b801d0f62 0x2292027c01d0eee 0x133c3d74063803a) (w 0x1c2c16e89a71ae2 0x19840518851110e 0x54401b87b101da 0x2414001882b0f9e)))) (q (q (q (w 0x8401e804f00c6 0x7600e8777003a 0x234a027c2dd0e05 0x139a031c01d09ce) (w 0xab405b4069803a 0x1e9c01087ff066a 0x18c01e8037003a 0x774027831080d7)) (q (w 0x3b433080a310ba 0x1f14031806b120e 0xf400e80370f4e 0x7603480030042) (w 0x3c2c00e4021809a 0x7201ec1510032 0x48c390404f8b5e 0x13e027803c80c7))) (q (q (w 0x9ac1318d950925 0x1ae4e6806982c6 0x1b600e804f0042 0x365422f804b0109) (w 0x20e0b184710282 0x1fb426f84c900fd 0x5443f487db0fca 0x58c59b407f8006)) (q (w 0x84457801d0123 0x742d78df1009e 0x16a40f2809c8043 0x8400e84ad008e) (w 0x47c321838a809f 0x1efc35483a700b6 0x2c204ec2210006 0x1cc3f340b19552))))) (q (q (q (q (w 0xe9c33087df008e 0x2d42b786ab0752 0x5443ed874b0fda 0x1b401e804d0006) (w 0x272059c01d0042 0x11c3e6834d1282 0x25bc33080ed0f86 0x27602680030f7e)) (q (w 0x7401a804f0099 0x25042d48954809f 0x2d600e803d009a 0x1a7c38083a70de5) (w 0x244110808d0e12 0x398a046c01d0cc2 0x222c3d78855170a 0x1acc2b783a700b6))) (q (q (w 0x2d404683a9103a 0x88401a809d009e 0x74001804d0166 0x13601e806d0042) (w 0x1ec448280910e15 0x7401b803d009a 0x1ca01ec01d0b5e 0x1aac3ef87e7074e)) (q (w 0x13600181510fb6 0x16bc01081910079 0x64043801d803a 0x3694014402182a2) (w 0x2aa451d849300c2 0x1204010814702a2 0xa7a014c037003a 0x54401ec127121e)))) (q (q (q (w 0xa401b801d0902 0x1fc24040298042 0x124a027c01d006e 0x51c5548a3b1486) (w 0xa401b801d0902 0xcbc240406d8042 0x82039c037003a 0x7401b848100d6)) (q (w 0x1cc0aa406b8052 0x13c036801d0b52 0x13e010802900d6 0x124a035c5a902a9) (w 0x2da039c9811b4a 0x1a451d8f2901b2 0xa2034c14700fa 0xdc2408021065e))) (q (q (w 0x74c00e407f803a 0x11e0418046810f 0x228c0238b850099 0x1ac00e800302a2) (w 0xa4034807f010e 0x1204010804f00da 0x2c2010c037003a 0x64398813b028e)) (q (w 0xdc00e848102a2 0xa433f8f2a8053 0x6439887e9028e 0xdc00e848102a2) (w 0x30400e40218042 0x842d7802102a2 0x2240ac80708053 0x19fc35f86391302)))))))) (q (q (q (q (q (q (w 0x54401e81471552 0xa42d780370902 0xbba010c01d0042 0x1ef400e815100c6) (w 0x127c05740298042 0x54008800b0ffe 0x120401080290676 0x25a005c01d006e)) (q (w 0x2c17382e90aea 0x2e010801d05e6 0x460a88019177a 0x4200ac5a70015) (w 0x1d6a008c00b0b5a 0x254005401995de 0x86092800a803b 0x16c10f83a50155))) (q (q (w 0x2c2d680208053 0x4400780728043 0xde03a8010801f 0x2a00ac0151545) (w 0x19844aa403d86e2 0x7400580210b4e 0xdc4aa40478022 0x5401085a7066a)) (q (w 0xde00e80110016 0x3ad2026c0ed0145 0x255402688650006 0x169c0078037007a) (w 0x7400580150042 0x169c38880470022 0xe00585b30016 0xe00185ad0015)))) (q (q (q (w 0xe00181d10015 0x17f4001400b8576 0x461628002801f 0xa00ac24b0005) (w 0x94c001401d84a2 0xde0f380028043 0xa01ec1ed0005 0xb0400140478dea)) (q (w 0x13e1618002809b 0xa01fc03f0005 0x95c001405b83d6 0x1a6528800280c7) (w 0xa035cb270005 0x24b4001406d8c7e 0x1ce5a3800280e3 0xa03acbc70005))) (q (q (w 0x279c001407f8e1a 0x21e48180028107 0xa044c6290005 0x370c001408d9436) (w 0x25651880028123 0xa005c00b0595 0x106400140978382 0x28e7678002813b)) (q (w 0xa055cc510005 0x10cc00140af9de2 0x2ce52480028163 0xa022c0450005) (w 0x1dfc00140b58e26 0x2e67598002816f 0xa05dc2d70005 0xfe400140c193c2))))) (q (q (q (q (w 0x32e4f780028193 0xa067cc750005 0x96400140d18cca 0x36617a800281a7) (w 0xa06dc8810005 0x318c00140dd9946 0x3c635d800281c3 0xa07ccd190005)) (q (w 0x15400140fd8402 0x406194800280ab 0xa066c0cd0005 0x2400141039d8e) (w 0x41670a80028013 0x6b2001c0250005 0x29fc05940258432 0xa8c0d580d0820f))) (q (q (w 0x6600c86868213 0xf5a08ac7730015 0xa640684107820e 0x42401f821307fe) (w 0x2cc08581068213 0x51c03a410787ae 0xc8c01d825c8233 0x11c0228913031e)) (q (w 0x13c083805b057a 0x4762d3803b8022 0x7402a82c712a9 0xec259827907fe) (w 0x474027803f020e 0x2441ff401d807a 0x74008409180aa 0x144016822e803b)))) (q (q (q (w 0x41c023804500a3 0xec00e804f00b6 0x25fc1ca401d8022 0xee0dc829d1816) (w 0x7401d800f0965 0xee00e80b3020e 0x37401880cb0329 0x29f426a817707fe)) (q (w 0xf401f805b0966 0x41c00e803b0372 0x30c14484968063 0xe416f82f101e6) (w 0x84406c8053043a 0x1f4050803104ca 0x7401d85a70372 0x7600e80b3020e))) (q (q (w 0xf425982bf0121 0xc601f8107003a 0x12cc08382c71721 0xc60088031007a) (w 0x31443240398162 0xc8c1d489a70e6e 0x10401c8321004a 0x16bc2d2803f07fe)) (q (w 0xcc0088107003a 0x742d885af0b4a 0xce0cc8044804b 0x742d68031004a) (w 0x12cc0708268804b 0x4340848087001e 0x740dc80d10532 0x404007c025020e)))))) (q (q (q (q (q (w 0x2c403c8f2e803b 0x7401d83ff0082 0xcc01f800f020e 0x152012c011003a) (w 0xfc1ff805100fe 0xc60128107003a 0xc40dd806d0151 0x41c00785a70176)) (q (w 0x3e012801d0b5a 0x3c0cc801d0089 0x230c4cf8056801f 0x23ec2f3861709ba) (w 0x21e408a401d8442 0x734181402583b2 0x73a018cbf916ba 0x6f40778b410686))) (q (q (w 0x1a4019c0630206 0x210c01285a5009e 0x3840e740398b4a 0x1ac009403b837a) (w 0x40c073809307e6 0x342009c03b144e 0x4a01dc2a30366 0xe405085b900d2)) (q (w 0x6a01ccb91004a 0x1b3200dca27037a 0xf601c80250b52 0x20c0d980370a1d) (w 0xfe1408287009a 0x39c039839f0145 0x253c02f8a8e8083 0x32ec05181a50512)))) (q (q (q (w 0x6a022c0e700e6 0x1a42d785a90066 0x16bc007803d008a 0x16bc42180250072) (w 0x37d402c401b8072 0x1c7400780338e52 0x6c39880250142 0x2200dc01b1e16)) (q (w 0x16940348a2700d6 0x94007801b012e 0x6c3d6801b14fe 0x2d047698d588013) (w 0x2743a281bd0646 0x1d2a00dc0a10182 0x1c5c05e801b0076 0xcc4124401b8142))) (q (q (w 0x338429c83f70a2e 0x1974342849d0936 0x21d443180430746 0x88402f856b1116) (w 0x208c00540398986 0x169453f80390e9e 0x2400780250036 0x6c2d28ea88037)) (q (w 0x24f458a805c8037 0x183c30680c309ba 0x3440d2820b1382 0x17c1d1801d0512) (w 0x7636688650442 0x7401dc5751089 0x6c00780251062 0x20c200ec01b02f2))))) (q (q (q (w 0x29fc050874b0072 0x240078025003a 0x2600d88930036 0x6e2fa80f5023d) (w 0x2200ec5af0011 0x1c72004c01d006a 0x1cc401280a10066 0x24785800f0012)) (q (w 0x169c5b585ad0013 0x1a408140098012 0xbe4024893a803b 0xc7404780fb0026) (w 0x16b400485a5001e 0x1a45134013804a 0xea400980970067 0x3c2d285ad0aea))) (w 0xd601280090362 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14698537099),(1,8080642271673828171914),(4,927848186470359072),(5,819234),(7,1589294),(8,170),(9,616565172479385879000707391520),(10,12282405043),(11,1761313),(12,74961887327287846869483654),(13,1072111384775679615552410869774),(14,1058452577342349446),(15,995415378846400626),(16,12148170866),(17,12215115830),(18,1491059),(19,118208171581585),(20,3712052368799407328170931516604433),(23,1058472920454586482),(24,8523413693780991590447),(25,9298240006265819512966),(26,9187537001283020808224),(27,15772000427),(29,16913186931),(31,1058472918307455126),(32,532369530672596405529186926606),(35,873796743262683250),(38,1458346),(39,178),(49,12282388627),(51,87971601719431),(52,1925259),(55,510079356632272149642579329071),(56,136904365744242),(57,100616455241875),(58,13020430495),(59,589408940708132455269169631046740662935584),(63,1204338),(64,8523364151436311453855),(66,7600707155339020124207),(68,129208053096587),(69,127008090284239),(70,139103388999794),(71,9187518998432672399502),(74,124259511984242),(75,1035946124077326383),(76,1040449725315358862),(77,15436529779),(79,139101107306560),(80,1581239),(81,118209849516179),(82,58492806671706195294264490953024331808),(83,41875732759209444812520951197030809647),(85,106662426919046),(86,41210936157723574940689950654853406752),(87,106664909947014),(89,1499250),(90,106665581207709),(91,106661890015346),(92,129207784521867),(96,1499283),(99,61151262878705701179673389647320850479),(100,128657558978707),(102,7084265876919166050368),(103,139103993348269),(105,136901480046743),(106,69823399115048315708956810),(109,10671513742),(111,126454441336862),(112,136904835522726),(120,118209782210624),(123,116561924391106),(124,986388934379528326),(126,534855083486272515170798485551),(127,69823399115048315239088262),(130,1966192),(133,16711991411),(135,8043748798918967836787),(137,16643448862),(139,5030631863957386514180119345610867),(140,13020422177),(141,9150666051479200718963),(143,1072111387911702669827462397966),(146,16644972659),(149,8671010169866900070594),(150,72543186786529536023511152),(151,1040449725315358735),(152,9150666051479267893455),(157,131952066846832),(165,1134990673343422495),(168,193),(169,1040430481513177223),(179,136354475171936),(186,34155991763778151293124625),(193,5050891984594816411381096799682607),(194,16644300855),(195,69823804997472681343860919),(196,986382336437338246),(201,5030631863957386554719115209728115),(212,9150666051479267827827),(216,136903090692231),(218,1490977),(233,942113),(234,16913465537),(250,240186966941230172021448769553),(251,1053936882281431087),(254,74962256293700565766062214),(255,11142189240628413808657),(257,1135043460573347929),(267,87421241925767),(283,8523413684433464639535),(303,1121523315238363289),(304,819754100241612915),(311,1040449724912812182),(314,19647073926784454924361742),(333,1008911880251703329),(335,1008911879848984609),(336,16711991478),(340,1135030815048327307),(347,11806208971389616201745),(350,16644489331),(358,156),(379,36573585072016539659739153),(380,7674777888648294653999),(405,71032915266509249379713071),(407,123707340349593),(419,819742553557581857),(420,1040451924875534483),(429,98968060395688),(436,1053962723422486666),(439,119309226369078),(441,64684246689392452439253131),(442,581901642269121693334019063922),(446,8671010164365583343730),(447,13577312604388730609711),(468,1753174),(471,9187514494833447780466),(497,120410953375858),(499,118211661160562),(504,1769969634775760968),(511,98967590625448),(544,1121523315909517519),(556,968389380887666823),(578,16913318070),(582,12987016787981636993041),(585,74960558977053760920043654),(598,129208120270962),(601,15705333875),(611,69823509831548701609443443),(634,76473229078270016700874946),(635,8486470663288825045142),(662,623994626214584615929455706284),(678,124808731189362),(733,9150638968849547518027),(736,16913408182),(746,34155069282441135797829663),(749,1116998272919207993),(769,8671010155020405497970),(812,117658348314654),(824,113811735699591),(826,12987016787981637378080),(835,1116972981198831736),(841,2629935),(842,8486470661086043594866),(883,1753143),(886,9150296712870456139806),(888,279803768576604373966018437152),(907,117660630016064),(930,864771402066083904),(933,136352327688256),(942,124259109585010),(943,124259512524914),(945,8634058125577939419334),(961,74962256293718162583183475),(962,114363102060679),(971,986406525491798130),(977,15436791990),(982,15436791923),(1057,16644751475),(1114,16644882614),(1121,3383599),(1131,16980295862),(1132,19647110820264355939139598),(1134,9150593986187708997784),(1149,11806425149669892284448),(1151,127008760848519),(1159,100615985537177),(1161,16644751542),(1163,8855364996965891448886),(1164,120960977100914),(1166,118209782210702),(1182,3514721),(1189,1040449725382910154),(1191,34154552733070276633559054),(1196,136353267761230),(1197,1585386372356243488),(1200,16913186998),(1204,113810192195723),(1205,15100985398),(1210,136351656951838),(1212,87421443268753),(1225,136352328237120),(1227,136354475720800),(1229,71032952232058840738758770),(1231,3383631),(1235,1080987069696835665),(1244,1058460275534192779),(1246,1139534962686836850),(1248,14508844000472858901004302),(1254,1843356),(1255,3481969),(1259,19647110820272602746191886),(1277,129207784038539),(1299,76171182131329593450250374),(1303,1116998273120706712),(1306,129207314825355),(1321,123705729687699),(1328,16711598134),(1333,1040449725517127830),(1343,16644882547),(1347,126457662562382),(1348,113810125013131),(1351,136353267212366),(1352,70730241085243671257890931),(1353,100953275899622719740313679),(1358,120410952876146),(1360,111225344855148633803726895),(1363,100617193595030),(1384,1058466323317743731),(1388,127008761258150),(1395,36574175444396339576037408),(1401,34155991687204313848217632),(1408,827042477460455760500823244872),(1419,981904029939548275),(1421,986405979695497331),(1441,7932816104309470052406),(1442,16711401502),(1453,9298240006267967594698),(1454,1044962122311327951),(1473,1117015867454496920),(1480,1753203),(1481,67707963330591315329187984),(1487,123705729720470),(1495,7637771781922016583734),(1502,16174530590),(1512,623994324019996184319509495980),(1515,118208238706835),(1519,8043748803868984664179),(1532,1040455773166624934),(1544,128107534688406),(1546,127008760782983),(1554,824246152513798230),(1599,9150566928848098377817),(1609,7932924197847889428614),(1612,7932924197847889485967),(1622,1139516269445447713),(1628,131957033476281),(1654,1135020365459497041),(1683,113810125013127),(1700,101167351849095),(1720,1080969473349263407),(1770,1040455772226789511),(1777,279803768724178326555694850080),(1800,23878388113937700028153887),(1814,16912924787),(1824,16913465526),(1839,136355549462640),(1865,136349106462736),(1876,136355548913776),(1877,131956831314032),(1922,1117019163707097185),(1925,15100788766),(1945,1135007166018035737),(1951,1135025314268897418),(1952,118761685377159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577967 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x12dc25c837f10d9 0x600080ae8073 0x5d43a280650d55 0x10a465c84dd0146) (w 0x23c5ae87e10fd2 0x1f9422085ad0116 0x6c4050800f0e2e 0x30c4e0403d8ae6)) (q (w 0x2fe402081a5098e 0x2114021c00f030e 0xf42ba800f0442 0x4b2022c5a50966) (w 0x10c65c8d710146 0x20fc045808f16ba 0x6c4050800f008a 0xf6259803d0aea))) (q (q (w 0xf4029808f1089 0x242d280350aea 0xd608585ad004a 0x197424680651d25) (w 0x6c2148bdf0d0e 0x45c04581930082 0x210c3a588630442 0x3c2b58ea90236)) (q (w 0x9401a80090142 0x14c08b88428037 0x2401280350036 0x6c25981a88037) (w 0x2e200dc0350012 0x6c53f402586c6 0xd4092401b806a 0x15ac39a401b8036)))) (q (q (q (w 0x6c32c801b0026 0x4c2009c01b01be 0x4c259801b168a 0x2ef400d86590012) (w 0x74c00d80df0036 0x4e0af80748013 0xb3200dc0490021 0x502009c0090026)) (q (w 0xd6030814506e6 0x44130819d03ed 0x15dc011403d809e 0x169471640418012) (w 0x1dc110813a8087 0x11602980ed023e 0x1fa2024c0d3009d 0x6c6494051819a))) (q (q (w 0x15d4422891d00ab 0x253c078871680af 0xa040d280530512 0x4ec0718073184a) (w 0x15d402b800d00c6 0xb407084d880a7 0x14c00281bd184a 0x10c2d28009001e)) (q (w 0x256c54940538aea 0x247403b86430cba 0x216c1d1809701da 0x2a1c3d68eab0fca) (w 0x24007857300a6 0xdbc04540438086 0x10c2ba85770752 0x12454440538136))))) (q (q (q (q (w 0x14c0d880c10156 0x22021c0090086 0x10e02180498232 0x14e006897900dd) (w 0x1d2a02bc0430579 0xe8c05240598086 0x2a3c321865d10c6 0x3b448e80450ad6)) (q (w 0x2400780459086 0x3aa402b80590086 0x18c01f40598086 0x22c07684b3162e) (w 0x29fc42180810f06 0x10c00480590002 0x349c022400180ae 0x1c074814500a2))) (q (q (w 0x1b94487870a808b 0x217c44886bd05ee 0x85c4d38051008a 0x1c0748d27028a) (w 0x10c004800f0002 0x6004811900ae 0x1a405540438b5a 0x14602182bc808b)) (q (w 0x7d202bc5a70001 0x80c41886c319da 0x16e02b886480b3 0x1761a480f90925) (w 0x17404b80890031 0x9bc53f4019801e 0xf640888b8301ee 0x352401584591e82)))) (q (q (q (w 0x3b448e813f0032 0x14400080090b5a 0xd2c02b80588033 0x1c07482171636) (w 0x3c00c8ad1015e 0x14400080090b5a 0x3b400e803e8033 0x210c00485ad1e0a)) (q (w 0x7602880010b5a 0x514016810f1085 0x6400e800701d2 0x14400080090b5a) (w 0x3e45a1401980b6 0x2a4200ec0c904e2 0x76064801d01f2 0x28bc6088aa70a59))) (q (q (w 0x2e0c46e844f0572 0x546a481110b5a 0x51409f80fd07b2 0x85c1b48a91009e) (w 0x15c00e800501d2 0x4004800f0192 0x3a4a002c01900a2 0xc340b38a8f0052)) (q (w 0x3c4076810f1932 0x28bc0fb804c802b 0x18c02980a3003b 0x24740218015001a) (w 0x640028009001e 0x10c421401580a2 0x16b44214015802a 0x514016810f0033)))))) (q (q (q (q (q (w 0x1400a800701d2 0x16000800900a2 0x6200aca89015d 0x144000800901da) (w 0x140288009002a 0x2400280510ce2 0x2d438840018092 0x4002c0090b56)) (q (w 0x5600d803c8003 0x1a4009808501b5 0x4e004800f008a 0x26a00cc0850289) (w 0x4c5c880010256 0x25a425289b88037 0x24009801b015e 0x16a400040138002))) (q (q (w 0xa62d780008037 0x2f5c072816d0031 0x6648e8055001a 0x10400c801b0075) (w 0x6600780090002 0x12cc00780310135 0xae5c880190026 0x6400d82a90155)) (q (w 0xa0200cc0090002 0x3403180e3003a 0x4c01580290032 0x19a006c009001e) (w 0x1a4c0ff401382da 0x20c43db86c3056e 0x3c00d87ef0dd6 0x440ed80010026)))) (q (q (q (w 0x1e12009c009001a 0x1ec6938141094a 0x3400080090026 0x3a45cf89cc8027) (w 0x24000800d0026 0x35c0228014801b 0x5a40a08a53027e 0x3c0048001065e)) (q (w 0x2cc000c005001a 0x1ca437686f0800b 0x3679986ea8013 0x265a009c09f0fdd) (w 0x3c2d285d5015a 0x16944ac4015820a 0x4c14d85a7002a 0x4142ea87b6802b))) (q (q (w 0x9dc46c4019801e 0x6e02f8e1113ae 0x20c400cc5c10031 0x5600a80130536) (w 0x169c2d280090209 0xa2c391829b001e 0x5436380130e32 0x16a4004c0150e6e)) (q (w 0x762d78992802b 0x7400c85af12b1 0x1fba00ac009002a 0x2400a85a90296) (w 0x2600280091e16 0xdf42d2802f0065 0x2da00ac0010b5a 0xa7c01a8347000e))))) (q (q (q (q (w 0x1400940078002 0x3ac0c480028027 0xf8c03f8a9d146a 0x660348f3e8007) (w 0x2fc51382171725 0x13c2a6802113f6 0xebc09f814509ee 0x1a54001801f0b4a)) (q (w 0x640008009002a 0xffa001c0090b4a 0xdc0c480f71baa 0x1c404a875f06b2) (w 0x12b40348b5b0022 0xc2d287a30002 0xbfc277899a8023 0x1c401b8bd107fe))) (q (q (w 0x12b40348375095a 0xc2d280110f46 0x23fc0a240038002 0x1a403f81fd182a) (w 0x2445a8001095a 0x9c06340038006 0x1c44461899f139e 0x23ec30b861b111a)) (q (w 0x414007800d002e 0x2400980030b4a 0x1bc2006c5a51062 0x20c4375842d1e66) (w 0x1c2d2889310ca 0xea400780130012 0x2b9c2dd4007801a 0x2c041a5845f18fe)))) (q (q (q (w 0xfdc19883f10c62 0x19d4579846306ee 0x10341d18de31542 0x24f430b899f0442) (w 0x186c4e780390c3a 0x265c4ac801711f6 0xc00780130986 0x22d408280070bb6)) (q (w 0x16b40038913000e 0x4dc08980228007 0xe0048003000f 0x614004400d8b5e) (w 0x14001896b001a 0x3c19588b48007 0x400180b30b4a 0x2b640a982368013))) (q (q (w 0x1d7406784f50626 0x2cc00784ad137a 0xc84301400d8002 0x94067804706b6) (w 0x4256800d011a 0x2cc00487a2801b 0x26001800d0002 0x3fa006c0b31325)) (q (w 0xbe41cc89190f2e 0x12641ce84630ec6 0x265c30e893d093a 0x4145c1800d11f6) (w 0x22c214831d001e 0x400180b30bb6 0x2600485a50b52 0x3600080b31169))))))) (q (q (q (q (w 0x235c2d380090b4a 0x2665680010166 0x1edc00080a7001d 0x1fbc11080010166) (w 0x24001800f020a 0x405989608023 0x462d680090022 0x2400080b30909)) (q (w 0x2472040118022 0x2600080b30022 0x8c00781830dcd 0x400180b30012) (w 0x405980068007 0xa82001c0090006 0x3400080030166 0x2362001c1510006))) (q (q (w 0x20c2003c9c104e6 0x97c08282210036 0x16944b0800f0006 0xa842d685a50fde) (w 0x1e13a80068013 0x265a2800914c1 0x4bc003400d9326 0x397c2ea822112b2)) (q (w 0x24001800d1226 0xf9c5354007801e 0x2640258baf01aa 0x244c00180011296) (w 0xe7448b83b10d4e 0x1e9c3da87b115ce 0x3c00480070f36 0x22d40048e410b4e)))) (q (q (w 0x1400489750012 0x1600080b3036a 0x16bc00240078b52 0x140038e40800b) (w 0xb32000c0010166 0x1d4000400582ba 0x60008003000a 0x16c400081d50b56)) (w 0xe3a480018002 0x2a000c8010001 0x10006 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h59 h62 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4089,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1115 82),(R u98 Z2152 98),Z3498⟩,⟨⟨Z347,Z4155,Z347,Z347⟩,(R (R Z1390 u95 95) u123 123),Z2371,Z3830⟩,⟨Z593,(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),(R Z3951 u14 14)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z3071,Z4022⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4105,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1191,(R (R Z2219 u111 111) u123 123),Z3620⟩,⟨(R u65 Z434 65),Z1428,(R u128 Z2475 128),Z3897⟩,⟨(R u13 Z631 13),Z1791,Z2783,Z3968⟩,⟨(R u82 Z914 82),Z2016,(R u128 Z3217 128),Z4038⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4121,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1228,Z2255,Z3686⟩,⟨(R Z510 u66 66),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R u98 Z1838 98),Z2904,Z3985⟩,⟨Z966,Z2046,Z3320,Z4054⟩⟩,⟨⟨⟨Z328,Z4138,Z328,Z328⟩,Z1285,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3773⟩,⟨Z548,(R u34 (R u1 Z1669 1) 34),Z2653,Z3934⟩,⟨Z806,Z1893,Z2998,Z4005⟩,⟨Z1052,Z2100,Z3397,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3538⟩,⟨⟨Z351,Z4159,Z351,Z351⟩,Z1394,Z2377,Z3855⟩,⟨Z599,(R u98 Z1742 98),Z2745,(R Z3956 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1979 u47 47) u55 55),Z3091,Z4026⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4109,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1211,Z2223,Z3637⟩,⟨(R u65 Z447 65),Z1436,Z2488,Z3902⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),Z1796,Z2800,Z3972⟩,⟨(R Z941 u20 20),Z2025,(R u128 (R u127 Z3293 127) 128),Z4042⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4125,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1234,Z2259,Z3733⟩,⟨Z518,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u59 Z2614 59),Z3921⟩,⟨Z782,Z1850,Z2947,Z3990⟩,⟨(R u82 Z998 82),Z2055,Z3327,Z4058⟩⟩,⟨⟨⟨Z332,Z4142,Z332,Z332⟩,(R u82 Z1323 82),(R (R Z2354 u14 14) u62 62),Z3799⟩,⟨Z555,(R u98 (R u65 Z1695 65) 98),Z2679,Z3938⟩,⟨Z810,Z1901,Z3017,Z4010⟩,⟨Z1059,Z2109,Z3439,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4097,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1158,(R u59 Z2180 59),Z3582⟩,⟨⟨Z399,Z4163,Z399,Z399⟩,Z1413,Z2381,Z3861⟩,⟨Z610,Z1777,(R (R Z2750 u119 119) u125 125),(R (R Z3960 u14 14) u62 62)⟩,⟨(R u82 Z901 82),Z1997,(R u128 Z3110 128),Z4030⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4113 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,Z2236,Z3644⟩,⟨Z486,Z1441,Z2538,Z3906⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u34 Z1813 34),Z2859,Z3977⟩,⟨Z951,Z2031,(R u128 (R u127 Z3297 127) 128),Z4046⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),Z4129,(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22)⟩,Z1267,Z2276,Z3756⟩,⟨Z539,(R u128 Z1650 128),Z2636,Z3925⟩,⟨Z786,(R Z1877 u5 5),(R (R Z2960 u123 123) u125 125),Z3994⟩,⟨(R u82 Z1009 82),Z2062,Z3337,Z4062⟩⟩,⟨⟨⟨Z336,Z4147,Z336,Z336⟩,Z1341,Z2359,Z3808⟩,⟨Z559,(R u34 Z1719 34),Z2683,(R Z3943 u14 14)⟩,⟨Z815,(R u34 Z1906 34),(R u63 (R u59 Z3025 59) 63),Z4014⟩,⟨Z1069,Z2116,Z3464,Z4079⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4101 u62 62),Z88,Z88⟩,(R (R Z1180 u95 95) u119 119),Z2200,Z3616⟩,⟨⟨(R Z405 u70 70),(R Z4167 u62 62),(R Z405 u70 70),(R Z405 u70 70)⟩,Z1424,(R (R Z2458 u47 47) u64 64),Z3875⟩,⟨Z615,Z1781,(R (R Z2778 u22 22) u62 62),Z3964⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),Z3117,Z4034⟩⟩,⟨⟨⟨Z172,Z4117,Z172,Z172⟩,Z1222,Z2250,Z3670⟩,⟨Z498,Z1446,(R u34 (R u18 Z2560 18) 34),Z3912⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1828 98),(R (R Z2884 u55 55) u64 64),Z3981⟩,⟨Z961,Z2042,(R u128 Z3316 128),Z4050⟩⟩,⟨⟨⟨Z309,Z4134,Z309,Z309⟩,Z1274,(R (R Z2323 u111 111) u125 125),Z3762⟩,⟨Z544,Z1659,(R (R Z2645 u119 119) u123 123),Z3929⟩,⟨Z796,Z1886,Z2992,Z3998⟩,⟨Z1021,Z2091,Z3357,Z4066⟩⟩,⟨⟨⟨Z343,(R Z4151 u62 62),Z343,Z343⟩,Z1370,Z2364,Z3823⟩,⟨Z565,(R u98 Z1730 98),Z2699,(R Z3947 u14 14)⟩,⟨Z827,(R u98 Z1932 98),(R u63 (R u59 Z3035 59) 63),Z4018⟩,⟨Z1074,(R u34 Z2135 34),Z3489,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4090,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z1126 u70 70) u94 94),(R u98 Z2154 98),Z3505⟩,⟨⟨Z348,Z4156,Z348,Z348⟩,(R Z1391 u123 123),Z2374,Z3831⟩,⟨Z594,(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),(R Z3952 u14 14)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R u59 Z3079 59),Z4023⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4106,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1192,(R Z2220 u123 123),Z3632⟩,⟨(R u65 Z440 65),Z1429,(R u128 Z2477 128),Z3899⟩,⟨(R u13 Z634 13),Z1792,Z2787,Z3969⟩,⟨(R u82 (R Z916 u66 66) 82),Z2019,(R (R Z3228 u94 94) u125 125),Z4039⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4122,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1230,Z2256,Z3688⟩,⟨Z512,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2594,(R Z3917 u62 62)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1839 98),(R Z2908 u119 119),Z3986⟩,⟨Z967,Z2047,Z3322,Z4055⟩⟩,⟨⟨⟨Z329,Z4139,Z329,Z329⟩,Z1286,Z2329,Z3774⟩,⟨Z550,(R u98 (R u65 Z1689 65) 98),Z2664,Z3935⟩,⟨Z807,Z1894,Z3001,Z4006⟩,⟨Z1053,Z2102,Z3399,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3540⟩,⟨⟨Z378,Z4160,Z378,Z378⟩,Z1400,Z2378,Z3857⟩,⟨Z601,(R u98 (R Z1745 u66 66) 98),(R (R Z2747 u119 119) u125 125),(R Z3957 u14 14)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1982 u47 47) u55 55),(R Z3097 u64 64),Z4027⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4110,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1212,Z2229,Z3639⟩,⟨(R u65 Z452 65),Z1437,Z2512,Z3903⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z1799,Z2801,Z3974⟩,⟨Z948,Z2026,(R u128 (R u127 Z3294 127) 128),Z4043⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4126,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1262,Z2265,Z3735⟩,⟨Z519,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2623,Z3922⟩,⟨Z783,Z1852,Z2948,Z3991⟩,⟨(R u82 Z999 82),Z2056,Z3328,Z4059⟩⟩,⟨⟨⟨Z333,Z4144,Z333,Z333⟩,(R u82 Z1328 82),Z2356,Z3800⟩,⟨Z556,(R u34 Z1714 34),Z2680,(R Z3939 u62 62)⟩,⟨Z811,Z1903,(R u63 (R u59 Z3019 59) 63),Z4011⟩,⟨Z1063,Z2112,Z3446,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1167,(R u59 Z2190 59),Z3601⟩,⟨⟨(R Z400 u70 70),(R Z4164 u62 62),(R Z400 u70 70),(R Z400 u70 70)⟩,(R (R Z1418 u20 20) u26 26),Z2435,Z3864⟩,⟨Z612,Z1778,(R (R Z2752 u119 119) u125 125),Z3961⟩,⟨(R u82 Z902 82),(R (R Z2005 u111 111) u119 119),(R u128 Z3114 128),Z4031⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,Z2240,Z3651⟩,⟨Z491,Z1442,Z2539,Z3907⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u34 Z1814 34),(R (R Z2880 u55 55) u64 64),Z3978⟩,⟨Z952,Z2039,(R u128 (R u127 Z3298 127) 128),Z4047⟩⟩,⟨⟨⟨Z300,Z4130,Z300,Z300⟩,Z1268,(R u13 Z2285 13),Z3758⟩,⟨Z541,(R u128 Z1651 128),(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨Z787,Z1880,(R (R Z2961 u123 123) u125 125),Z3995⟩,⟨(R u82 Z1010 82),Z2063,Z3339,Z4063⟩⟩,⟨⟨⟨Z340,Z4148,Z340,Z340⟩,(R u59 Z1350 59),Z2361,Z3809⟩,⟨Z560,(R u34 Z1720 34),Z2693,(R Z3944 u14 14)⟩,⟨Z816,(R u34 Z1910 34),(R u63 (R u59 Z3029 59) 63),(R Z4015 u62 62)⟩,⟨Z1070,Z2117,Z3465,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4102 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1181 u95 95) u119 119),Z2205,Z3617⟩,⟨Z406,Z1425,(R (R Z2459 u47 47) u64 64),Z3881⟩,⟨Z616,Z1782,(R (R Z2779 u22 22) u62 62),Z3965⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),(R Z3121 u123 123),Z4035⟩⟩,⟨⟨⟨Z174,Z4118,Z174,Z174⟩,Z1223,Z2252,Z3680⟩,⟨Z501,Z1447,(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨(R (R Z771 u77 77) u95 95),(R u98 Z1829 98),Z2898,Z3982⟩,⟨Z962,Z2043,Z3317,Z4051⟩⟩,⟨⟨⟨Z310,Z4135,Z310,Z310⟩,Z1277,(R (R Z2324 u77 77) u111 111),Z3763⟩,⟨Z545,(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),Z3930⟩,⟨Z797,Z1887,Z2994,Z4000⟩,⟨Z1023,Z2093,Z3378,Z4067⟩⟩,⟨⟨⟨Z344,(R Z4152 u62 62),Z344,Z344⟩,Z1375,Z2365,Z3826⟩,⟨Z574,(R u98 Z1731 98),Z2700,(R Z3948 u14 14)⟩,⟨Z828,(R u98 Z1936 98),(R u63 (R u59 Z3036 59) 63),Z4019⟩,⟨Z1075,(R u98 Z2145 98),Z3491,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4091,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1129,(R u98 Z2157 98),Z3506⟩,⟨⟨Z349,(R Z4157 u62 62),Z349,Z349⟩,(R (R Z1392 u95 95) u123 123),Z2375,Z3832⟩,⟨Z595,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),(R Z3954 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1955 u70 70),(R u59 Z3080 59),Z4024⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4107,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1202,(R (R Z2221 u111 111) u123 123),Z3633⟩,⟨(R u65 Z441 65),Z1430,(R u128 Z2481 128),Z3900⟩,⟨(R u13 Z637 13),Z1794,Z2788,Z3970⟩,⟨Z917,Z2020,(R u128 (R u127 Z3291 127) 128),Z4040⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4123 u62 62),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1232,Z2257,Z3706⟩,⟨Z513,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u59 Z2602 59),(R Z3918 u14 14)⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R u98 Z1840 98),Z2912,Z3988⟩,⟨Z969,Z2052,Z3323,Z4056⟩⟩,⟨⟨⟨Z330,(R Z4140 u62 62),Z330,Z330⟩,(R u82 Z1316 82),Z2330,Z3793⟩,⟨Z551,(R u98 (R u65 Z1692 65) 98),(R Z2671 u20 20),Z3936⟩,⟨Z808,Z1898,Z3015,Z4008⟩,⟨Z1057,Z2103,Z3422,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4095,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1155 u31 31) u55 55),Z2170,Z3542⟩,⟨⟨Z397,(R Z4161 u62 62),Z397,Z397⟩,Z1401,Z2379,Z3858⟩,⟨Z605,Z1746,(R (R Z2748 u119 119) u125 125),(R Z3958 u14 14)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1983 u47 47) u55 55),(R u128 Z3108 128),Z4028⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4111,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1213,Z2230,Z3641⟩,⟨(R Z455 u77 77),Z1439,Z2525,Z3904⟩,⟨(R (R Z719 u70 70) u77 77),(R u34 Z1801 34),Z2804,Z3975⟩,⟨Z949,Z2028,(R u128 (R u127 Z3295 127) 128),Z4044⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1264,Z2269,Z3738⟩,⟨Z525,Z1606,Z2624,Z3923⟩,⟨Z784,Z1866,Z2958,Z3992⟩,⟨(R u82 Z1000 82),Z2058,Z3333,Z4060⟩⟩,⟨⟨⟨Z334,Z4145,Z334,Z334⟩,(R u82 Z1329 82),Z2357,Z3801⟩,⟨Z557,(R u34 Z1715 34),Z2681,(R Z3940 u14 14)⟩,⟨Z812,Z1904,(R u63 (R u59 Z3023 59) 63),Z4012⟩,⟨Z1064,Z2114,Z3460,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2192 u47 47),Z3613⟩,⟨⟨(R Z401 u70 70),Z4165,(R Z401 u70 70),(R Z401 u70 70)⟩,Z1421,Z2446,Z3866⟩,⟨Z613,Z1779,Z2753,Z3962⟩,⟨(R u82 Z903 82),(R Z2006 u111 111),(R u128 Z3115 128),Z4032⟩⟩,⟨⟨⟨Z139,Z4115,Z139,Z139⟩,Z1217,Z2241,Z3661⟩,⟨Z492,Z1443,(R u34 (R u18 Z2551 18) 34),Z3908⟩,⟨(R (R Z723 u70 70) u94 94),(R u98 Z1826 98),(R (R Z2881 u55 55) u64 64),Z3979⟩,⟨Z953,Z2040,(R u128 (R u127 Z3299 127) 128),Z4048⟩⟩,⟨⟨⟨Z307,Z4131,Z307,Z307⟩,Z1271,(R (R Z2297 u47 47) u61 61),Z3760⟩,⟨Z542,(R u128 Z1652 128),(R (R Z2642 u119 119) u123 123),Z3927⟩,⟨Z794,Z1881,(R (R Z2964 u123 123) u125 125),Z3996⟩,⟨(R u82 Z1011 82),Z2064,Z3341,(R Z4064 u62 62)⟩⟩,⟨⟨⟨Z341,Z4149,Z341,Z341⟩,(R u59 Z1351 59),Z2362,Z3813⟩,⟨Z562,(R u34 Z1723 34),Z2695,(R Z3945 u14 14)⟩,⟨Z817,(R u34 Z1916 34),(R u63 (R u59 Z3030 59) 63),(R Z4016 u62 62)⟩,⟨Z1071,(R u34 Z2126 34),Z3467,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4103,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,Z2211,Z3618⟩,⟨(R u13 (R u1 Z417 1) 13),Z1426,(R (R Z2460 u47 47) u64 64),Z3895⟩,⟨Z617,Z1789,Z2781,Z3966⟩,⟨(R u82 Z910 82),Z2011,(R u128 Z3214 128),Z4036⟩⟩,⟨⟨⟨Z184,Z4119,Z184,Z184⟩,Z1225,Z2253,Z3682⟩,⟨Z504,(R u30 (R u13 Z1455 13) 30),(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨(R (R Z772 u77 77) u111 111),(R u98 Z1836 98),(R u128 Z2900 128),Z3983⟩,⟨Z963,Z2044,Z3318,Z4052⟩⟩,⟨⟨⟨Z317,Z4136,Z317,Z317⟩,Z1280,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3764⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),Z2647,Z3931⟩,⟨Z804,Z1888,Z2995,Z4003⟩,⟨Z1038,Z2094,Z3380,Z4068⟩⟩,⟨⟨⟨Z345,Z4153,Z345,Z345⟩,Z1381,Z2368,Z3828⟩,⟨Z588,(R u98 Z1732 98),Z2707,(R Z3949 u14 14)⟩,⟨Z829,(R u98 Z1937 98),(R u63 (R u59 Z3037 59) 63),Z4020⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3495,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3536⟩,⟨⟨Z350,Z4158,Z350,Z350⟩,(R (R Z1393 u95 95) u123 123),Z2376,Z3854⟩,⟨Z598,(R u98 Z1740 98),Z2736,(R Z3955 u14 14)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,(R u59 Z3081 59),Z4025⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4108,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1210,(R (R Z2222 u111 111) u123 123),Z3635⟩,⟨(R u65 Z446 65),Z1432,(R Z2483 u111 111),Z3901⟩,⟨(R (R u13 (R Z639 u5 5) 13) u14 14),Z1795,Z2789,Z3971⟩,⟨Z935,Z2021,(R u128 (R u127 Z3292 127) 128),Z4041⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4124,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1233,Z2258,Z3716⟩,⟨Z517,(R (R (R Z1498 u77 77) u94 94) u125 125),(R u59 Z2603 59),Z3919⟩,⟨Z777,(R u98 Z1841 98),Z2946,Z3989⟩,⟨(R u82 Z997 82),Z2053,Z3325,Z4057⟩⟩,⟨⟨⟨Z331,Z4141,Z331,Z331⟩,(R u82 Z1322 82),Z2331,Z3794⟩,⟨Z554,(R u98 (R u65 Z1694 65) 98),Z2678,Z3937⟩,⟨Z809,Z1900,Z3016,Z4009⟩,⟨Z1058,Z2106,Z3434,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4096,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1156,(R u59 Z2178 59),Z3543⟩,⟨⟨Z398,Z4162,Z398,Z398⟩,Z1404,Z2380,Z3860⟩,⟨Z607,Z1770,(R Z2749 u119 119),(R Z3959 u14 14)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R (R Z1984 u47 47) u55 55),(R u128 Z3109 128),Z4029⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,Z2233,Z3642⟩,⟨Z459,Z1440,Z2537,Z3905⟩,⟨(R (R Z720 u77 77) u94 94),(R u34 Z1803 34),Z2805,Z3976⟩,⟨Z950,Z2029,(R u128 (R u127 Z3296 127) 128),Z4045⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),Z4128,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,Z1265,Z2275,Z3745⟩,⟨Z536,(R (R Z1631 u31 31) u64 64),Z2630,Z3924⟩,⟨Z785,(R Z1874 u5 5),(R (R Z2959 u123 123) u125 125),Z3993⟩,⟨(R u82 Z1007 82),Z2061,Z3335,Z4061⟩⟩,⟨⟨⟨Z335,Z4146,Z335,Z335⟩,(R u82 Z1334 82),Z2358,Z3803⟩,⟨Z558,(R u34 Z1716 34),Z2682,(R Z3942 u14 14)⟩,⟨Z814,Z1905,(R u63 (R u59 Z3024 59) 63),Z4013⟩,⟨Z1065,Z2115,Z3463,(R Z4078 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4100,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2198,Z3614⟩,⟨⟨(R Z402 u70 70),(R Z4166 u62 62),(R Z402 u70 70),(R Z402 u70 70)⟩,Z1423,(R (R Z2456 u47 47) u64 64),Z3868⟩,⟨Z614,Z1780,Z2756,Z3963⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),(R u128 Z3116 128),(R Z4033 u62 62)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),Z4116,(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,Z1218,Z2242,Z3668⟩,⟨Z497,Z1445,(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨Z724,(R u98 Z1827 98),(R (R Z2883 u55 55) u64 64),(R Z3980 u62 62)⟩,⟨Z960,Z2041,(R u128 (R u127 Z3300 127) 128),(R Z4049 u62 62)⟩⟩,⟨⟨⟨Z308,(R Z4132 u62 62),Z308,Z308⟩,Z1273,Z2307,Z3761⟩,⟨Z543,(R (R Z1653 u94 94) u95 95),(R Z2644 u123 123),Z3928⟩,⟨Z795,Z1882,Z2965,Z3997⟩,⟨(R u82 Z1012 82),Z2088,Z3352,Z4065⟩⟩,⟨⟨⟨Z342,Z4150,Z342,Z342⟩,(R u59 Z1361 59),Z2363,Z3817⟩,⟨Z564,(R u34 (R Z1729 u2 2) 34),Z2696,(R Z3946 u14 14)⟩,⟨Z820,(R u34 Z1922 34),(R u63 (R u59 Z3031 59) 63),Z4017⟩,⟨Z1072,(R u34 Z2128 34),Z3488,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1190,(R (R Z2217 u111 111) u123 123),Z3619⟩,⟨(R u13 (R u1 Z424 1) 13),Z1427,(R u128 Z2473 128),(R Z3896 u14 14)⟩,⟨(R u13 Z630 13),Z1790,Z2782,Z3967⟩,⟨(R u82 Z912 82),Z2013,(R u128 Z3215 128),Z4037⟩⟩,⟨⟨⟨Z185,Z4120,Z185,Z185⟩,Z1226,Z2254,Z3684⟩,⟨(R Z509 u66 66),(R (R (R Z1494 u77 77) u94 94) u95 95),(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u98 Z1837 98),(R u128 Z2902 128),Z3984⟩,⟨Z964,Z2045,Z3319,Z4053⟩⟩,⟨⟨⟨Z320,Z4137,Z320,Z320⟩,Z1282,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3767⟩,⟨Z547,(R u34 (R u1 Z1668 1) 34),Z2652,Z3933⟩,⟨Z805,Z1892,Z2997,Z4004⟩,⟨Z1051,Z2096,Z3395,Z4069⟩⟩,⟨⟨⟨Z346,Z4154,Z346,Z346⟩,(R (R Z1389 u95 95) u123 123),Z2370,Z3829⟩,⟨Z592,(R u98 Z1735 98),Z2710,(R Z3950 u14 14)⟩,⟨Z830,(R u98 Z1942 98),(R u59 Z3042 59),Z4021⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3496,Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
