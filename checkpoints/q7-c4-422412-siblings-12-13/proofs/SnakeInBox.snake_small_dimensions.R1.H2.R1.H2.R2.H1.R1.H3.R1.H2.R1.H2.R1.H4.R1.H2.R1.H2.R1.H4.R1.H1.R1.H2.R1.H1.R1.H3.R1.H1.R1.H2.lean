import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391851) (lf 90119) (lf 90119)) (lf 10846928731713944436742) (lf 106115490054304) (lf 1908905)) (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 6241755211) (lf 13724904574675183108148)) (node (node (lf 117108525703317) (lf 105564793733166) (lf 117108525703317) (lf 117108525703317)) (lf 102816619585683) (lf 7852433491) (lf 3514795)) (node (node (lf 85232590957988797898440714) (lf 16241279054) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12416639129) (lf 53332555817045) (lf 3244349))) (node (node (node (lf 1543626759) (lf 3391859) (lf 1543626759) (lf 1543626759)) (lf 7046832169) (lf 1630279) (lf 68726792478797)) (node (node (lf 96216999387275) (lf 133051108442136) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 44535523139599) (lf 16376463544)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 12685058227) (lf 1761367) (lf 3424537)) (node (node (lf 103914386186389) (lf 138553095848026) (lf 103914386186389) (lf 103914386186389)) (lf 1414162721943142426) (lf 121510733389981) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 7047159881) (lf 62129856946225)) (node (node (lf 7674638247921714299016) (lf 133051376877596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446959) (lf 62127843434569) (lf 68727329366077)) (node (node (lf 10330573011789929414664) (lf 15369453626) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 65424633258023) (lf 118211661586583) (lf 3326245)) (node (node (lf 106113677893785) (lf 133056611369066) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 778319) (lf 3277139))) (node (node (node (lf 2885902347) (lf 10939924496) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 50033081294923) (lf 63228563054643)) (node (node (lf 14161191059) (lf 14630469667) (lf 14161191059) (lf 14161191059)) (lf 106114751733905) (lf 63228026216531) (lf 8658067553)) (node (node (lf 7969822190145161576584) (lf 639043) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558581) (lf 14564384921) (lf 3162419)) (node (lf 368681) (lf 139101174472861) (lf 958565) (lf 3375457)))) (node (node (node (node (lf 9518817198302440800262) (lf 3244397) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12282306727) (lf 614467) (lf 61030076801067)) (node (node (lf 1171471) (lf 100065759117336) (lf 1171471) (lf 1171471)) (lf 26941189349415) (lf 5436448781) (lf 16980549845)) (node (node (lf 1677910023) (lf 119858445107246) (lf 1677910023) (lf 1677910023)) (lf 8929043885775664726162) (lf 7852499029) (lf 3211529)) (node (node (lf 120407060603019) (lf 14362124374) (lf 120407060603019) (lf 120407060603019)) (lf 106115288604825) (lf 68725718605909) (lf 3375425))) (node (node (node (lf 4764917767) (lf 3539315) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 12027628456416746422278) (lf 68726792233005)) (node (node (lf 95667176464518) (lf 100066027552796) (lf 95667176464518) (lf 95667176464518)) (lf 792729753094504590) (lf 61028197556295) (lf 2072819)) (node (node (lf 118209782145171) (lf 15369420854) (lf 118209782145171) (lf 118209782145171)) (lf 12416622741) (lf 48934106488855) (lf 3490077)) (node (node (lf 8117288054694580748428) (lf 917600) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12550824107) (lf 1135028616763703500) (lf 3424585))) (node (node (node (lf 84122371432583) (lf 3506557) (lf 84122371432583) (lf 84122371432583)) (lf 90067113590792198824411146) (lf 14027399367) (lf 111225898279995991999184944)) (node (node (lf 1204243) (lf 12214255651) (lf 1204243) (lf 1204243)) (lf 62125695672337) (lf 62128917192781) (lf 14020102025498824769596)) (node (node (lf 101715094462613) (lf 138550948364346) (lf 101715094462613) (lf 101715094462613)) (lf 11437512781245968695318) (lf 118761685827734) (lf 3162411)) (node (node (lf 105563922071704) (lf 138554706460786) (lf 105563922071704) (lf 105563922071704)) (lf 95509714830349899516968988) (lf 12987084341976450695248) (lf 3490135))) (node (node (node (lf 10403029131) (lf 105562780467216) (lf 10403029131) (lf 10403029131)) (lf 4094042157) (lf 50033081278475) (lf 13651122102529593851954)) (node (node (lf 12013756563) (lf 1876003) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 102158438002440724053245970) (lf 8657838145)) (node (node (lf 1946378251) (lf 1876035) (lf 1946378251) (lf 1946378251)) (lf 35737953542169) (lf 1794139) (lf 3506487)) (node (lf 1482915) (lf 9298010295745849426076) (lf 2007269) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (lf 12282290311) (lf 630857) (lf 13355938164155175485482)) (node (node (lf 5301739535) (lf 10201186328) (lf 5301739535) (lf 5301739535)) (lf 61026184060943) (lf 13758980237) (lf 7986896983)) (node (node (lf 3691175955) (lf 128654538260526) (lf 3691175955) (lf 3691175955)) (lf 4094074931) (lf 16443416787) (lf 3326221)) (node (node (lf 981886983818403986) (lf 133055269191766) (lf 981886983818403986) (lf 981886983818403986)) (lf 7084382990303170461848) (lf 53332555767837) (lf 3506497))) (node (node (node (lf 11208302727) (lf 3162487) (lf 11208302727) (lf 11208302727)) (lf 12416589993) (lf 117661167575174) (lf 1135037413930598572)) (node (node (lf 10035389090457605750796) (lf 10469621788) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 96768768655502) (lf 100949364644900102929465414) (lf 1990891)) (node (node (lf 963870386017198226) (lf 138550679928886) (lf 963870386017198226) (lf 963870386017198226)) (lf 9002857885867424759956) (lf 65426780905495) (lf 3473695)) (node (node (lf 8117414157133615890572) (lf 15705350250) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1548349) (lf 6510338135) (lf 3342667))) (node (node (node (lf 900812294115631238) (lf 3408255) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664843) (lf 14564335817) (lf 65428794531939)) (node (node (lf 3422740499) (lf 12885426211) (lf 3422740499) (lf 3422740499)) (lf 91882494582086001678942224) (lf 62128917192721) (lf 1139544861982818492)) (node (node (lf 101715094462601) (lf 119859653066816) (lf 101715094462601) (lf 101715094462601)) (lf 101717107957911) (lf 53332287348809) (lf 3326251)) (node (lf 417827) (lf 139101174472891) (lf 13060772240729089523746) (lf 3391835))) (node (node (node (lf 11476885643) (lf 119856431841296) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 99740291179273090748661770) (lf 134706483716275)) (node (node (lf 1220629) (lf 917539) (lf 1220629) (lf 1220629)) (lf 63225878470707) (lf 133605361377491) (lf 3227907)) (node (node (lf 50031738724379) (lf 16912449603) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719541) (lf 12765570287955625000986) (lf 3326265)) (node (lf 1482925) (lf 11806492703664571351088) (lf 15571108006) (lf 3195235)))) (node (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 1876169) (lf 1941613)) (node (node (lf 3154239495) (lf 10201374744) (lf 3154239495) (lf 3154239495)) (lf 11142328842871013457958) (lf 14832738445) (lf 16443580633)) (node (node (lf 5838921751) (lf 102266795671606) (lf 5838921751) (lf 5838921751)) (lf 7852204085) (lf 14564368533) (lf 3522833)) (node (node (lf 51131384569883) (lf 15369715802) (lf 51131384569883) (lf 51131384569883)) (lf 33539064422427) (lf 105181121517887267174711324) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3309943) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 7047028807) (lf 7584210991)) (node (node (lf 88520417992841) (lf 10469810204) (lf 88520417992841) (lf 88520417992841)) (lf 62125695688749) (lf 1712209) (lf 1925307)) (node (node (lf 48929945346057) (lf 117660227125306) (lf 48929945346057) (lf 48929945346057)) (lf 31339772698647) (lf 103367511432038389123694614) (lf 3195173)) (node (node (lf 157236471218190) (lf 16242221170) (lf 157236471218190) (lf 157236471218190)) (lf 68723839311931) (lf 6376087631) (lf 3490127))) (node (node (node (lf 5033271307) (lf 3539327) (lf 5033271307) (lf 5033271307)) (lf 129205167055019) (lf 14564270217) (lf 64329148424243)) (node (node (lf 5570453523) (lf 639011) (lf 5570453523) (lf 5570453523)) (lf 106114751783081) (lf 14027391120) (lf 974943)) (node (node (lf 6789122479188201341064) (lf 128655746220096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167352135830) (lf 12691760790363645214744) (lf 3506479)) (node (lf 1466531) (lf 106115557138589) (lf 1876069) (lf 3539291))) (node (node (node (lf 86321394720907) (lf 128652524994576) (lf 86321394720907) (lf 86321394720907)) (lf 12685025453) (lf 129207314768011) (lf 1099011914909499570)) (node (node (lf 99516071190675) (lf 16912449571) (lf 99516071190675) (lf 99516071190675)) (lf 102816619602099) (lf 981902380739747986) (lf 3350935)) (node (node (lf 6107127819) (lf 827470) (lf 6107127819) (lf 6107127819)) (lf 106115288719513) (lf 121510733439131) (lf 3473723)) (node (lf 1368103) (lf 106115557171377) (lf 1908841) (lf 3211625))))) (node (node (node (node (node (lf 155655) (lf 3457387) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 106115489988768) (lf 1925227)) (node (node (lf 112710479126669) (lf 10200834072) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 7315497035) (lf 13724936101521842143284)) (node (node (lf 954862087250813074) (lf 11677491246) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213631667) (lf 6241853525) (lf 3547567)) (node (node (lf 102814874558611) (lf 16912449614) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703129) (lf 53332555817037) (lf 3277117))) (node (node (node (lf 2617368583) (lf 3424627) (lf 2617368583) (lf 2617368583)) (lf 3825541129) (lf 47834058006599) (lf 68726792478765)) (node (node (lf 96216999387271) (lf 138548666662936) (lf 96216999387271) (lf 96216999387271)) (lf 97318524510351) (lf 61028331806791) (lf 16376332472)) (node (node (lf 100615582834823) (lf 119858981978166) (lf 100615582834823) (lf 100615582834823)) (lf 12148170901) (lf 65426915254355) (lf 3522841)) (node (node (lf 103914386186381) (lf 827488) (lf 103914386186381) (lf 103914386186381)) (lf 12685107379) (lf 139103053766813) (lf 3162439))) (node (node (node (lf 40133852209159) (lf 3375485) (lf 40133852209159) (lf 40133852209159)) (lf 32438747488267) (lf 5973286921) (lf 62129856716849)) (node (node (lf 7674638256168252850316) (lf 138548935098396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688721) (lf 62128917192783) (lf 68726792364093)) (node (node (lf 10330573028832560988180) (lf 128655343566906) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 65424633258007) (lf 118761685926086) (lf 3162407)) (node (node (lf 106113677893777) (lf 138554169589866) (lf 106113677893777) (lf 106113677893777)) (lf 68723839311917) (lf 53332555800657) (lf 3342675))) (node (node (node (lf 5033385995) (lf 95667175669776) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 58829174317131) (lf 13651122103080490647634)) (node (node (lf 10403111059) (lf 14631067738) (lf 10403111059) (lf 10403111059)) (lf 864788446912544936) (lf 50033618214931) (lf 8658067521)) (node (node (lf 7969822190145161560200) (lf 14362001475) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558569) (lf 14564368537) (lf 3326259)) (node (lf 10773348927599370633250) (lf 139100905971869) (lf 1876195) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 680003) (lf 13355938164705535475786)) (node (node (lf 1140973579) (lf 102264782405656) (lf 1140973579) (lf 1140973579)) (lf 26941189349391) (lf 7315628109) (lf 16980549813)) (node (node (lf 3691192343) (lf 11677728814) (lf 3691192343) (lf 3691192343)) (lf 8929061900174174208146) (lf 7852433429) (lf 3326217)) (node (node (lf 120409073885339) (lf 15369683030) (lf 120409073885339) (lf 120409073885339)) (lf 12953526441) (lf 68725718605901) (lf 3408193))) (node (node (node (lf 4765048839) (lf 3178869) (lf 4765048839) (lf 4765048839)) (lf 12416524455) (lf 12027664485213765386246) (lf 110016382146554406048989228)) (node (node (lf 95667109314694) (lf 102265050841116) (lf 95667109314694) (lf 95667109314694)) (lf 96768768688294) (lf 43435743043599) (lf 2072811)) (node (node (lf 118209782145159) (lf 128655075131446) (lf 118209782145159) (lf 118209782145159)) (lf 16443187381) (lf 65426915254295) (lf 3359007)) (node (node (lf 8117414157133615939732) (lf 16241279072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12550824091) (lf 1135028616763703452) (lf 3162443))) (node (node (node (lf 92919001325703) (lf 3539325) (lf 92919001325703) (lf 92919001325703)) (lf 90068884478223274941366282) (lf 14564270279) (lf 111225898279995991998988336)) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 53331750395921) (lf 14020102025498287898684)) (node (node (lf 119307280507029) (lf 12885450816) (lf 119307280507029) (lf 119307280507029)) (lf 11437512781245968597014) (lf 118211594469526) (lf 3195179)) (node (lf 105563922038928) (lf 106115557187765) (lf 12987084341976450662480) (lf 3539287))) (node (node (node (lf 10403045515) (lf 9664225296) (lf 10403045515) (lf 10403045515)) (lf 3288702989) (lf 58829174300683) (lf 16443662563)) (node (node (lf 14161240211) (lf 1335397) (lf 14161240211) (lf 14161240211)) (lf 32439284441139) (lf 120410953392339) (lf 3162371)) (node (node (lf 3959660571) (lf 15704342595) (lf 3959660571) (lf 3959660571)) (lf 35737953443865) (lf 51133398212635) (lf 3522871)) (node (lf 1417385) (lf 9298023808193998979228) (lf 15638225063) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 11953940565911115726914) (lf 15906726115)) (node (node (lf 43433863553039) (lf 117657945423896) (lf 43433863553039) (lf 43433863553039)) (lf 25841409253391) (lf 14832771277) (lf 7986896951)) (node (node (lf 5838659603) (lf 11677859886) (lf 5838659603) (lf 5838659603)) (lf 7852171315) (lf 14295916693) (lf 3244303)) (node (node (lf 981886983818403978) (lf 138552827412566) (lf 981886983818403978) (lf 981886983818403978)) (lf 1531963) (lf 68725987057741) (lf 3522881))) (node (node (node (lf 13355786375) (lf 3211639) (lf 13355786375) (lf 13355786375)) (lf 11879653513) (lf 1646665) (lf 1067481769849749676)) (node (node (lf 10035389090457605750792) (lf 117658213859356) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 96218677297294) (lf 100949364644900102929465358) (lf 1990875)) (node (node (lf 963870386017198214) (lf 105565599039546) (lf 963870386017198214) (lf 963870386017198214)) (lf 1499191) (lf 103367511432038939215151174) (lf 3490079)) (node (node (lf 1812127759) (lf 917605) (lf 1812127759) (lf 1812127759)) (lf 35738222026805) (lf 6510338127) (lf 3359055))) (node (node (node (lf 900812294652502150) (lf 3441023) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361732267) (lf 15638077641) (lf 65428794531923)) (node (node (lf 5570224147) (lf 12886237248) (lf 5570224147) (lf 5570224147)) (lf 91882494649641645356941328) (lf 101553901283135817486237712) (lf 1056887)) (node (node (lf 101715631349909) (lf 12885688384) (lf 101715631349909) (lf 101715631349909)) (lf 101717107859607) (lf 53332287348761) (lf 3359023)) (node (lf 811043) (lf 103916399665309) (lf 13060808269526108487714) (lf 3440987))) (node (node (node (lf 13624500363) (lf 9664462864) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 99740291233316286277107722) (lf 134706483585203)) (node (node (lf 29138736029715) (lf 1335408) (lf 29138736029715) (lf 29138736029715)) (lf 63225610002451) (lf 120410953375891) (lf 3260675)) (node (node (lf 3959644179) (lf 14362001486) (lf 3959644179) (lf 3959644179)) (lf 101717107974297) (lf 12765570287955624935450) (lf 3359035)) (node (lf 1876141) (lf 1441222253865304120) (lf 127558517047462) (lf 3309923)))) (node (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 1745101) (lf 68727060930667)) (node (node (lf 5301723143) (lf 15369175064) (lf 5301723143) (lf 5301723143)) (lf 11142328842871013457934) (lf 8707854109071898132620) (lf 16443580601)) (node (node (lf 47832446984199) (lf 105565330604086) (lf 47832446984199) (lf 47832446984199)) (lf 4094074901) (lf 16443482325) (lf 3424531)) (node (node (lf 10478164998020038606868) (lf 128657491050586) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1414163272303001642) (lf 139103053766869) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3342711) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 4899528713) (lf 7449960527)) (node (node (lf 114910844690577) (lf 15369207836) (lf 114910844690577) (lf 114910844690577)) (lf 35737416622121) (lf 53331750412365) (lf 1794235)) (node (node (lf 48932092846103) (lf 119859250413626) (lf 48932092846103) (lf 48932092846103)) (lf 65424767508519) (lf 119311441748167) (lf 3227941)) (node (node (lf 157236471185422) (lf 16912449637) (lf 157236471185422) (lf 157236471185422)) (lf 68723570860085) (lf 778331) (lf 3539279))) (node (node (node (lf 1812062219) (lf 83572547584016) (lf 1812062219) (lf 1812062219)) (lf 129204361715851) (lf 15638012041) (lf 65428660183123)) (node (node (lf 82814444134824463330082835) (lf 1335374) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524493969) (lf 1728595) (lf 909407)) (node (node (lf 7969714099905612644488) (lf 12885819456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167352037526) (lf 14564384981) (lf 3522863)) (node (lf 1859747) (lf 139101174472885) (lf 827491) (lf 3244381))) (node (node (node (lf 112709673787531) (lf 9664593936) (lf 112709673787531) (lf 112709673787531)) (lf 11879686285) (lf 128656552321162) (lf 2007157)) (node (node (lf 99516339626131) (lf 16912769148) (lf 99516339626131) (lf 99516339626131)) (lf 100617462112403) (lf 1089990970819895442) (lf 3416479)) (node (node (lf 6107389979) (lf 1876046) (lf 6107389979) (lf 6107389979)) (lf 12953526455) (lf 14698569931) (lf 3506491)) (node (lf 30239724216359) (lf 106115557105825) (lf 62129453998121) (lf 3309929))))) (node (node (node (node (node (lf 286727) (lf 3539307) (lf 286727) (lf 286727)) (lf 96218610196615) (lf 106115221553312) (lf 59930565173291)) (node (node (lf 112711552868493) (lf 10939990040) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488486540) (lf 5167996941) (lf 16980549875)) (node (node (lf 1237015) (lf 11677581358) (lf 1237015) (lf 1237015)) (lf 133602945163411) (lf 7852466261) (lf 3383707)) (node (node (lf 120407060603027) (lf 119861129461846) (lf 120407060603027) (lf 120407060603027)) (lf 12953526453) (lf 68725987057755) (lf 3326269))) (node (node (node (lf 4764852231) (lf 3473779) (lf 4764852231) (lf 4764852231)) (lf 7046897705) (lf 43435608825863) (lf 68727060930637)) (node (node (lf 79174434898054) (lf 10469269532) (lf 79174434898054) (lf 79174434898054)) (lf 97318524477583) (lf 44535523106831) (lf 134155989614776)) (node (node (lf 118207768879239) (lf 12214599734) (lf 118207768879239) (lf 118207768879239)) (lf 16443154611) (lf 48934106587159) (lf 3244315)) (node (node (lf 121508719763613) (lf 1876064) (lf 121508719763613) (lf 121508719763613)) (lf 103916399583387) (lf 139103053717661) (lf 3211591))) (node (node (node (lf 9740205152083120300038) (lf 3391869) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 58827831894059) (lf 7047028745) (lf 62129722499121)) (node (node (lf 7674638256168252850312) (lf 11677319203) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605713) (lf 53331750412305) (lf 14020102025498824900700)) (node (node (lf 10330573028832560988168) (lf 12483166266) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 65424633159703) (lf 118761685926038) (lf 3211559)) (node (node (lf 106113677861009) (lf 16241279088) (lf 106113677861009) (lf 106113677861009)) (lf 68723839311901) (lf 106390194929471084095537232) (lf 3359063))) (node (node (node (lf 5033517067) (lf 100065222246416) (lf 5033517067) (lf 5033517067)) (lf 4094009387) (lf 58829979623499) (lf 13651122103080490647602)) (node (node (lf 12013723795) (lf 786467) (lf 12013723795) (lf 12013723795)) (lf 797232803100295312) (lf 63228026183699) (lf 8657969249)) (node (node (lf 1269787) (lf 14630469699) (lf 1269787) (lf 1269787)) (lf 35737953558553) (lf 14564270233) (lf 3359031)) (node (lf 1384611) (lf 139100905906333) (lf 1908965) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 12282355879) (lf 811075) (lf 13355938164705535475754)) (node (node (lf 1140973575) (lf 105563317338136) (lf 1140973575) (lf 1140973575)) (lf 61026184060971) (lf 14027432139) (lf 16443416757)) (node (node (lf 5838675991) (lf 11677769774) (lf 5838675991) (lf 5838675991)) (lf 1482805) (lf 14564368595) (lf 3195149)) (node (node (lf 120409073868947) (lf 128657222615126) (lf 120409073868947) (lf 120409073868947)) (lf 12953526425) (lf 68725718605853) (lf 3440961))) (node (node (node (lf 79187223900077411688054791) (lf 3309941) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11342766217) (lf 14430052551) (lf 110016824868412175078228012)) (node (node (lf 1187857) (lf 105563585773596) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 61028197556239) (lf 2072795)) (node (node (lf 819738705199775878) (lf 12214730806) (lf 819738705199775878) (lf 819738705199775878)) (lf 16443220149) (lf 47834326425623) (lf 3408159)) (node (node (lf 8117414157133615939724) (lf 16912449632) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12550758555) (lf 1135028616763637916) (lf 3195211))) (node (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (lf 90068884532266470469812234) (lf 15638012103) (lf 111225898279995991730552880)) (node (node (lf 1812111379) (lf 12482723875) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 62128917192777) (lf 16980549869)) (node (node (lf 101715631349911) (lf 12885540928) (lf 101715631349911) (lf 101715631349911)) (lf 11437512780695877238806) (lf 1777753) (lf 3244331)) (node (lf 319523) (lf 106115557187757) (lf 12987084341976316444752) (lf 3211609))) (node (node (node (lf 11476787339) (lf 9664315408) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 58829979607051) (lf 16443662547)) (node (node (lf 14161436819) (lf 15704342563) (lf 14161436819) (lf 14161436819)) (lf 63225878454323) (lf 118211795902611) (lf 3187075)) (node (node (lf 6107144219) (lf 917571) (lf 6107144219) (lf 6107144219)) (lf 11511025036863824265240) (lf 50033349713947) (lf 3211577)) (node (lf 1482921) (lf 1581121) (lf 15637995687) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 1679561) (lf 15772442827)) (node (node (lf 3154239499) (lf 119856968712216) (lf 3154239499) (lf 3154239499)) (lf 61026049810447) (lf 14027432077) (lf 7986667575)) (node (node (lf 3691175943) (lf 133052584837166) (lf 3691175943) (lf 3691175943)) (lf 4094107701) (lf 14832836821) (lf 3457297)) (node (node (lf 981886983751221386) (lf 14630518874) (lf 981886983751221386) (lf 981886983751221386)) (lf 33539064487979) (lf 68725987057693) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 5436416071) (lf 7584211051)) (node (node (lf 79724190736521) (lf 119857237147676) (lf 79724190736521) (lf 79724190736521)) (lf 1450033) (lf 100949364644900102929432590) (lf 1990843)) (node (node (lf 963870385950048390) (lf 12482797626) (lf 963870385950048390) (lf 963870385950048390)) (lf 31339772796951) (lf 103367511432038939215151126) (lf 3522847)) (node (node (lf 1288081172219478030) (lf 1876080) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 35738222026797) (lf 794719) (lf 3408207))) (node (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 14027399305) (lf 65428794531891)) (node (node (lf 3422773267) (lf 548899) (lf 3422773267) (lf 3422773267)) (lf 106114751783085) (lf 14027423944) (lf 1056879)) (node (node (lf 119307817394325) (lf 12885729344) (lf 119307817394325) (lf 119307817394325)) (lf 100617327796375) (lf 53332287332377) (lf 3408175)) (node (lf 1368227) (lf 103916399599773) (lf 16309379299) (lf 3473755))) (node (node (node (lf 7453250302387237781643) (lf 9664503824) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11611234445) (lf 129207314784459) (lf 16309313715)) (node (node (lf 10182981059645553156114) (lf 16241279011) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 63225878437907) (lf 133605092909203) (lf 3293443)) (node (node (lf 6107127827) (lf 14630469710) (lf 6107127827) (lf 6107127827)) (lf 12416639157) (lf 12765570287405265141786) (lf 3391803)) (node (lf 1876149) (lf 1441222253865304112) (lf 15570878630) (lf 3342691)))) (node (node (node (node (lf 1543577607) (lf 3539313) (lf 1543577607) (lf 1543577607)) (lf 3825606697) (lf 1876181) (lf 62129722712141)) (node (node (lf 5301985295) (lf 128653061865496) (lf 5301985295) (lf 5301985295)) (lf 11142328842871013425166) (lf 44535523139655) (lf 15638143161)) (node (node (lf 84023517546404981246148614) (lf 12214362166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852236853) (lf 14832803989) (lf 3277077)) (node (node (lf 10478164998020038606860) (lf 14630649946) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1414163272303001626) (lf 121510733455517) (lf 3260741))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 5973352521) (lf 7449960495)) (node (node (lf 6493974569610265067656) (lf 128653330300956) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688745) (lf 62127843434573) (lf 1135040162709586106)) (node (node (lf 48932092846089) (lf 12483035194) (lf 48932092846089) (lf 48932092846089)) (lf 65424767508503) (lf 119311441748119) (lf 3260709)) (node (node (lf 1288081172219478030) (lf 16913309820) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 68723570860077) (lf 6376054863) (lf 3244369))) (node (node (node (lf 2885804043) (lf 85771570872336) (lf 2885804043) (lf 2885804043)) (lf 8633859947400709554314) (lf 8560262142083443769480) (lf 65428660183091)) (node (node (lf 10134659219) (lf 14362001443) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 63227757764691) (lf 1720445434319454302)) (node (node (lf 7969822190145161576596) (lf 133053792796736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617260679318) (lf 119311441764505) (lf 3178801)) (node (lf 368675) (lf 106115557073053) (lf 860261) (lf 3342685))) (node (node (node (lf 95118293049483) (lf 133050571571216) (lf 95118293049483) (lf 95118293049483)) (lf 15906250925) (lf 1679437) (lf 68727329415253)) (node (node (lf 117110136283283) (lf 100067235512366) (lf 117110136283283) (lf 117110136283283)) (lf 133602945179827) (lf 5973385299) (lf 3449251)) (node (node (lf 50031738707987) (lf 15704342606) (lf 50031738707987) (lf 50031738707987)) (lf 101717107875993) (lf 990912328639266970) (lf 3522875)) (node (lf 30239724199943) (lf 869298094524989600) (lf 1621353596925313064) (lf 3342697))))) (node (node (node (node (node (lf 548871) (lf 3178861) (lf 548871) (lf 548871)) (lf 11745435815) (lf 581699) (lf 59930564976683)) (node (node (lf 112711552966797) (lf 95667712540696) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 6241787981) (lf 16443662517)) (node (node (lf 1677910035) (lf 117659421818926) (lf 1677910035) (lf 1677910035)) (lf 8929061901273753084066) (lf 5973385237) (lf 3424519)) (node (node (lf 102814874558603) (lf 14362083414) (lf 102814874558603) (lf 102814874558603)) (lf 12416622745) (lf 53332555816989) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3506547) (lf 2617434119) (lf 2617434119)) (lf 7046766601) (lf 47834057990151) (lf 68727060930605)) (node (node (lf 95667176464522) (lf 95667980976156) (lf 95667176464522) (lf 95667176464522)) (lf 96218744414351) (lf 61028331806735) (lf 15571026104)) (node (node (lf 118209782161559) (lf 12214640694) (lf 118209782161559) (lf 118209782161559)) (lf 12685090997) (lf 65426915254343) (lf 3391773)) (node (node (lf 6936696433977169445004) (lf 15704342624) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12685107371) (lf 139103053652125) (lf 3342663))) (node (node (node (lf 9740205152083657170950) (lf 3416479) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 58827831861259) (lf 99135754527527676485877768) (lf 111225898279995991999184976)) (node (node (lf 7674638256168252833928) (lf 11678277678) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 62127843434513) (lf 14020102025498824900668)) (node (node (lf 84122774184073) (lf 133053390143546) (lf 84122774184073) (lf 84122774184073)) (lf 11437512781245968695334) (lf 972895731106496662) (lf 3309863)) (node (node (lf 88521156264080) (lf 16912449648) (lf 88521156264080) (lf 88521156264080)) (lf 95509714816837451367415836) (lf 12987084341976450695256) (lf 3424599))) (node (node (node (lf 9597722763) (lf 102264245534736) (lf 9597722763) (lf 9597722763)) (lf 7315234859) (lf 58829979639883) (lf 13651122103080490516530)) (node (node (lf 14161207443) (lf 1335392) (lf 14161207443) (lf 14161207443)) (lf 864788446778294416) (lf 102157552558725185994768402) (lf 8657969217)) (node (node (lf 1946378259) (lf 786499) (lf 1946378259) (lf 1946378259)) (lf 31339772715033) (lf 977398781112287384) (lf 3424567)) (node (lf 1417379) (lf 9298023808194401697964) (lf 1941733) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 11745419399) (lf 598083) (lf 13355938164705535279146)) (node (node (lf 3154255887) (lf 10201096216) (lf 3154255887) (lf 3154255887)) (lf 26941189316623) (lf 14832738507) (lf 9298262528114529304756)) (node (node (lf 47832447000599) (lf 15369355310) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 14832804051) (lf 3244301)) (node (node (lf 981870491076804746) (lf 14362214486) (lf 981870491076804746) (lf 981870491076804746)) (lf 12416524441) (lf 68725987057749) (lf 3473729))) (node (node (node (lf 9597689991) (lf 3342709) (lf 9597689991) (lf 9597689991)) (lf 15637749927) (lf 14430036103) (lf 139104127393965)) (node (node (lf 10035389073414974177288) (lf 10469531676) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 96768768688270) (lf 61028197523471) (lf 2072763)) (node (node (lf 963853893275631750) (lf 133053121708086) (lf 963853893275631750) (lf 963853893275631750)) (lf 16443154581) (lf 65426781003799) (lf 3440927)) (node (node (lf 8117414155484147122316) (lf 15704342629) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 846779546229620890) (lf 6510338139) (lf 3244363))) (node (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 13490512009) (lf 1990771)) (node (node (lf 1812127763) (lf 12483584058) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 53331750363153) (lf 16980549821)) (node (node (lf 119307817394327) (lf 117660629778496) (lf 119307817394327) (lf 119307817394327)) (lf 101717107957927) (lf 53332287348821) (lf 3309867)) (node (lf 352291) (lf 106115557187741) (lf 1859683) (lf 3359067))) (node (node (node (lf 13624270987) (lf 117657408552976) (lf 13624270987) (lf 13624270987)) (lf 7315365933) (lf 99739700883462732043010058) (lf 16443662515)) (node (node (lf 7748434236364146507923) (lf 15704809578) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32439284424723) (lf 120410819158163) (lf 3195139)) (node (node (lf 32437539397651) (lf 16241279043) (lf 32437539397651) (lf 32437539397651)) (lf 11511056563710483300376) (lf 12765570287955625001034) (lf 3277113)) (node (lf 1876137) (lf 35738222010417) (lf 15571108038) (lf 3162467)))) (node (node (node (node (lf 89070240874630) (lf 3457393) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 1745097) (lf 15772442795)) (node (node (lf 5301723147) (lf 10201333784) (lf 5301723147) (lf 5301723147)) (lf 61026049777679) (lf 15906611405) (lf 1684411689229533238)) (node (node (lf 5838659591) (lf 138550143057966) (lf 5838659591) (lf 5838659591)) (lf 3825639445) (lf 16443449557) (lf 3490065)) (node (node (lf 1286173) (lf 14630559834) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 68725718556701) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3277175) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 5973286983) (lf 7584211023)) (node (node (lf 114908697059469) (lf 10469769244) (lf 114908697059469) (lf 114908697059469)) (lf 35737416622125) (lf 100949364644899552838074382) (lf 1925339)) (node (node (lf 1253401) (lf 12482887738) (lf 1253401) (lf 1253401)) (lf 65424767508531) (lf 103367511432038939215052822) (lf 3178789)) (node (node (lf 157236471218198) (lf 16241279077) (lf 157236471218198) (lf 157236471218198)) (lf 35738222026781) (lf 6376087639) (lf 3457359))) (node (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (lf 102816082649227) (lf 15638143177) (lf 64329148555315)) (node (node (lf 5570256915) (lf 1335363) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 14027423888) (lf 974959)) (node (node (lf 101715094446217) (lf 15369502784) (lf 101715094446217) (lf 101715094446217)) (lf 101167352135846) (lf 53332287234073) (lf 3457327)) (node (lf 1400995) (lf 139100906021021) (lf 1089999767986790562) (lf 3490139))) (node (node (node (lf 9887797121271134789642) (lf 15369109520) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 15906218155) (lf 120410282221707) (lf 16309182643)) (node (node (lf 86321931657363) (lf 16241680498) (lf 86321931657363) (lf 86321931657363)) (lf 92487031301390908245950482) (lf 1089990970954121427) (lf 3326211)) (node (node (lf 3959644171) (lf 786510) (lf 3959644171) (lf 3959644171)) (lf 106115288719529) (lf 14832853203) (lf 3440955)) (node (lf 1026919682631073954) (lf 1441222253865271344) (lf 15168225446) (lf 3178857)))) (node (node (node (node (lf 4764803079) (lf 3359091) (lf 4764803079) (lf 4764803079)) (lf 3288670217) (lf 125358554317000) (lf 62129722712109)) (node (node (lf 81605370723237347941498886) (lf 10201464856) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11142328842320922066958) (lf 61028331806795) (lf 16376463576)) (node (node (lf 100615582834835) (lf 12214452278) (lf 100615582834835) (lf 100615582834835)) (lf 12416622771) (lf 16443416725) (lf 3211543)) (node (node (lf 86322065875085) (lf 133055537627226) (lf 86322065875085) (lf 86322065875085)) (lf 1414163272302936090) (lf 139103053766861) (lf 3293509))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 32438747504683) (lf 7047094345) (lf 7449731119)) (node (node (lf 7674566190327676371080) (lf 10469900316) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622097) (lf 53331750412361) (lf 2072701)) (node (node (lf 10330428896601853558792) (lf 12483076154) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 30239992635415) (lf 119311441649815) (lf 3309861)) (node (node (lf 88521223381137) (lf 15704391786) (lf 88521223381137) (lf 88521223381137)) (lf 68723570860061) (lf 778327) (lf 3162451))) (node (node (node (lf 5033287691) (lf 9663963152) (lf 5033287691) (lf 5033287691)) (lf 8633913990596238000266) (lf 1663051) (lf 65428660052019)) (node (node (lf 12013707411) (lf 14362632278) (lf 12013707411) (lf 12013707411)) (lf 106114751766673) (lf 63228026200147) (lf 8658067569)) (node (node (lf 7969822186296669536392) (lf 138551351017536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 14564384969) (lf 3211569)) (node (lf 434211) (lf 139101174472877) (lf 893029) (lf 3318163))) (node (node (node (lf 112710479093899) (lf 138548129792016) (lf 112710479093899) (lf 112710479093899)) (lf 12684992653) (lf 5436448843) (lf 68727329415221)) (node (node (lf 99516339658901) (lf 102266258800686) (lf 99516339658901) (lf 99516339658901)) (lf 102816485367955) (lf 6241820755) (lf 3482023)) (node (node (lf 50031738707979) (lf 917582) (lf 50031738707979) (lf 50031738707979)) (lf 12416639145) (lf 1810525) (lf 3178813)) (node (lf 10846892702916925472774) (lf 106115490054320) (lf 1908937) (lf 3359083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x272e43982c31215 0x24024e6c5df0c59 0x21a24e7c2c3059e 0x273e4e788630582) (w 0x130c31b85b30961 0x274e228841e93a3 0x1e244eac84f0e55 0x1e224ecc1b713af)) (q (w 0x275c1fa49db909e 0x1e4e381879293bb 0x1c043c849df87ee 0x24f24f0c73307ee) (w 0x17542f749e382f6 0x279e427875293cb 0x1f824f4c5b50b95 0x27b60dd89eb93aa))) (q (q (w 0x27be382884d0db9 0x21324f8c84f0fc1 0x27ce36e87e1109e 0x213c3b949f58b96) (w 0x27de4ed87528ee7 0x20424fcc35f06b1 0x27f642689fb909e 0x20224ffc7030e69)) (q (w 0x104c316879b106a 0x1c5e3f587168c5b 0x2042500c2590565 0xb041fb4a0393ce) (w 0x26742c388be940b 0x282642b86dc940f 0x1cd436e870310b1 0x1d5c40c87308e6b)))) (q (q (q (w 0x28361db88be9417 0x6e2507c4d10b95 0x91414d4a1182f6 0x1cdc41f87609427) (w 0xfc23b0c1e305ee 0xc40294a158772 0x285e50581b88063 0x1e2250cc10b0375)) (q (w 0xfcc1cd8a1b8ee6 0x17c250ec6e10772 0x15843534a1f841a 0xfd44eb81ba9443) (w 0x211442387e29447 0x289e46f8016944b 0x1fa2514c7051085 0x28b63c88a2b8fd6))) (q (q (w 0x20643db4a2f8b92 0x1ee63f587b88f6f 0x1bf43b34a318eb2 0x1d9e514872a8dfb) (w 0x6d4514c9eb0b91 0x211c3c541b58b6a 0x62400b4a33908a 0x213c3e74a35830a)) (q (w 0x1dea51cc7e1146f 0x211c3ba4a3b8e02 0x1f5a51fc72d147b 0x1b8c4d64a3b9476) (w 0x233c51a893a9483 0x238e4718016946b 0x28d40c58183030e 0x290e51b8842946b))))) (q (q (q (q (w 0x5a522c8fb002d 0x239c00b48d391a6 0x233e467801691cf 0x1d0420986f90f41) (w 0x214e42986dc948f 0x150a524c20d0555 0x1bfc3ab4a4b89e2 0x29363c7829d0eaf)) (q (w 0x1d4e38287530539 0x6460c980110321 0x1e240c9c84f0ec9 0x293e38087688ecb) (w 0x1f1a528c7330696 0x294e39787c7907a 0x1caa3e2c84f0f89 0x1bf4397472b93f6))) (q (q (w 0x1934381881c94ab 0x232e465801694af 0x100a52cc7030eb5 0x29761ef8a5b85aa) (w 0xd7252fc6951261 0x167c20f4a61841a 0x29963e287e094c7 0x1cca533c8471089)) (q (w 0x158435147018e02 0x1db4420873894d3 0xb540fb476d83c6 0x262c46f81f694d7) (w 0x29b63cb841291bf 0x23ee4de88fb03ed 0x29be4ad86371299 0x1be60f186f90e81)))) (q (q (q (w 0xc5e20983170f42 0x29aa3a0c6850d45 0x279c3f04a6b85b2 0xfd2539c29d14e3) (w 0x13cc2a24a75945a 0x7540ec835c94ef 0x253c348895c94f3 0x29f652683f494f7)) (q (w 0x1f8453fc84f0f65 0x2a0e42387d09503 0x12d4542c7b70e61 0x7540ec8356950f) (w 0x2a2e54381ba9513 0xc841ab4a8d92fe 0x29ae544820d14d6 0x2a262df85bb1309))) (q (q (w 0xaca547c20d0be9 0xedc4614a91841a 0x276c4264a938772 0xf1454ac6dd07ea) (w 0x23041db8946952f 0x22f41e289c29533 0x240431f894c9537 0x27864f081ba953b)) (q (w 0x5a1b6c76d06d9 0x29e400b48c7918e 0x236e46d801694f3 0x265254fc5a10351) (w 0xaba550c8b702da 0x282c0dd4aa384ae 0xf940d74aa5853a 0x13b42a24aa78b4e)))))) (q (q (q (q (q (w 0x19bc185455d8aba 0x1fac42b4aa9864a 0x1cd40dd47338e66 0x17942f486a090af) (w 0x2ab637f88169557 0x2abe4df863d1225 0x2abc31c86351221 0x26b42c68994955f)) (q (w 0x213c3ff4ab1916e 0xefc122839e9567 0x2ade15f83f6956b 0x208a55cca4d07ed) (w 0x27ec3ff4823907a 0x207e427881e9577 0xe7255ec78907e5 0x2b061f98abf9436))) (q (q (w 0x1cdc561c83f0dd5 0x2082562c1e30012 0x91414f4821908e 0x2b2622c8050958f) (w 0x2b2e14d89f707e9 0x1bae37686eb0011 0x204a376c7ff0c1d 0x1c1437647ff94ce)) (q (w 0x1c163ab82988ddb 0x1d52566c27104bd 0xe7a567c775108e 0x1c0c3be4ad19436) (w 0x1df63b988428e07 0x1e3a3d9c9fb0f65 0x17044bb46ff8dfe 0x1bfc40b49fb8b6a)))) (q (q (q (w 0x166e2cd8a628dff 0xaba401c8191005 0xe7240bc27304f2 0x9143074a6385e2) (w 0x2006423880095a7 0x1bec1d88775073d 0x1dd6381839a8df7 0x1efa501ca030535)) (q (w 0x20fc3d547bf907e 0x104c23787970f57 0x244c15f887a95ab 0x2b6614382c115af) (w 0x1b2a56bc9cf15ad 0x186c3254adb8c36 0x2b7e1df88ac95bb 0x1a7a570c515083d))) (q (q (w 0x7c41734ae38cf6 0x2b9e174835c95cb 0x1a7c353832b0d1d 0x2b8e2fc8ae295d3) (w 0x1a9a575c5f90d4d 0x200c3074aed846a 0x1d6e52b875a95df 0x100a442c885002d)) (q (w 0x1e5a52bc405064e 0x2b0e20980091586 0x2bc617582ef1589 0x2bce03e83dd034d) (w 0x2ba20f2c1e5002d 0x107a57ac69f0bd2 0xc0c1ae4af788a6 0x291e52381e295f3))))) (q (q (q (q (w 0x2bee20282790801 0x2bf637086e912bd 0x171a57fc44b0861 0x106c2d64a7594ea) (w 0x1fac40d45ab8b56 0x13c627885448b5b 0x2c0624984990181 0x171a581c2dd055d)) (q (w 0x2c1e0db8b0593d6 0x171a584c8470e59 0x2a0c42849f393e6 0x2c3636e856f1617) (w 0x2c3e2d786e10b0a 0x2c4623084691585 0x2c4e1a48a550375 0x2c5637183c507e5))) (q (q (w 0x130c2598a810b89 0x186c3054b178c6e 0x113c0294b198c6a 0x29942e5444f8066) (w 0x5ec0db4b1b8a6e 0x2c7e0e08400963b 0x2c743e8cb090fa1 0x15ca584c17b0ae6)) (q (w 0x13ea590c46702da 0x172a591c6b70d62 0x2c9e0dc8b2593d6 0x14a594c16b036d) (w 0xbe06380c3005e 0x171a595c5850ae5 0x6e2596c5711472 0x1cce04e86dd0e66)))) (q (q (q (w 0x11c437b87870f61 0x16b43f44b2f8012 0x172c54084b08b5b 0x293e52787c88fd3) (w 0x6dc598ca550691 0x2cd659281b69667 0x1d259bc4c30c8d 0x130c4894b3980f2)) (q (w 0x2cf63f185c69677 0x27ca59fc8510db9 0x16144f94b418b2a 0x2d161e78b1e9687) (w 0x1b74422884710a1 0x1e8420948518d8a 0x2d1e42186c68f43 0xee41f98a330d95))) (q (q (w 0x2d2e3f085c89693 0x27c642689f10b89 0x21623e4c7eb0f91 0x1b741d08b4d8e06) (w 0x2d464f581b6969f 0x21643b5c7950ed5 0x15125a9c6dd0692 0xe725aac543007a)) (q (w 0x16b42e24b57877e 0x1ecc3234b598c8e 0x2d7626189d116b7 0x6e25afc76b0699) (w 0x2d8e2e48b6193d6 0x17225b2c4c30c95 0x4640db4b679472 0x27f64fe86dc96d3))))))) (q (q (q (q (q (q (w 0x104c3f7883f0f2d 0x2dae118835a8f2f 0x1a9a5b6c0e706b1 0x2dbe30085f10456) (w 0x18045b8c2090be1 0x21144238b3c96e7 0x1e6e3cd8412908b 0x10c259ec1190691)) (q (w 0x2dd62f785f1007e 0xe825bbc37b06b5 0x213c5a54b7982f6 0x1614426c6dd109a) (w 0x2dee0bd8572909f 0x1b723cfc79f0825 0x2a042e449f193e2 0x2dfe04884b316fb))) (q (q (w 0x1b723ebc7eb0fad 0x276c3e74b4d969a 0x276e5a6839c8f9f 0x15c25a6c3b107fd) (w 0x6e2585c6dd1616 0x108425a4b818122 0x24454381b89707 0x2e161bd86a2950f)) (q (w 0xc2a018c22d0061 0x754109422d83b2 0xc2e2f4868e8427 0xc222ebc1db0bad) (w 0x75c12f430983b2 0x9760eb825c84bf 0x18ca183c1d9060d 0x179c31846338bce)))) (q (q (q (w 0x18c60ec8aa88bcf 0x2b32347c3ed15ad 0x73c1254aa983ae 0x2b3637489e88497) (w 0x11ca215c4070855 0x102423844738812 0x11be204846e88e3 0x17f2126c1cf0499)) (q (w 0x178434145fd8bba 0x1a062f086808d07 0x18aa17bc1d105ed 0x102c273462b8bbe) (w 0x13a620584e889cf 0x802124c1cf0491 0x7340ff4201839a 0x10a6203842883ff))) (q (q (w 0x17422e9c1d30ba5 0x16d450c45d183a6 0x1576090855c9433 0x2c72553c087154d) (w 0x16bc5954ad78b76 0x283e3728a0e963b 0x1d82595c5b51421 0xfe4535476183a2)) (q (w 0x29ae3728b1687f3 0x2cba58bc6e516b9 0x16c458d4b2f8812 0x2c462048b108b63) (w 0x1fa253ac6e914e9 0x16bc5a147e98b66 0x2cd62da8b349637 0x2cb25a1c6e516b1))))) (q (q (q (q (w 0x17045434b2d8b5e 0x2a5e3718a96950f 0x22427c5b5109d 0x1bdc00446f58dea) (w 0x1bbe37780088def 0x22378c6f10011 0x1c1c01640098de6 0x36e38d80da805b)) (q (w 0x78a379c73703c5 0x1cec0f147078e72 0x1cde39e81e28e37 0x104a0f1c73f03c5) (w 0x1e7420947398f32 0x111e3d484468827 0x1a5a39dc8370d2d 0x20e434b473d9066))) (q (q (w 0x1e6641d86968e7f 0x1b7234bc8310d2d 0x215436e479d90b2 0x1c9e42387268dbb) (w 0xb2390c83d0e41 0x20f406d402d907a 0x111e41e844681b7 0x1ca238ac8190e29)) (q (w 0x1e5438c47298fd6 0x1c8e3ca87228e33 0x1e8a3cac83f0fdd 0x20fc3a147a3907e) (w 0x1d2641f87488e87 0x1fc234bc83f0d2d 0x210438647a99082 0x1d2e420874a8e1b)))) (q (q (q (w 0x1bba3d6c8410f59 0x210438346ef9082 0x1ce642087388e0f 0x1c6a378c8350de1) (w 0x20d43cd471b906a 0x2640780088f37 0x104a39bc80f0e6d 0x1f7c37a4413901e)) (q (w 0x1e7e3ef879e8deb 0x1c42385c7870e15 0x1e1c3a847118f0e 0x1d8e3c387628ea3) (w 0x1e123b8c7870ee1 0x1e1c37b47858f0e 0x7560ea80168def 0x5a0f4c1e9002d))) (q (q (w 0x75c00b41db83b6 0x7660ec801683af 0x5a0f3c1e7002d 0x23ac00b478791ae) (w 0x1fae47b80168fbf 0x5a3f7c8f3002d 0x218400b47f191de 0x3e00781f6802f)) (q (w 0x7da009c01303ed 0x10342e94015802a 0x174620685d083ef 0x17420fbc5db03ed) (w 0x178c2eb45d18bb6 0x175e3718a148ba7 0x29aa407c5bf16d1 0x18dc58b48198b66)))))) (q (q (q (q (q (w 0x20ce2dd8b089063 0x213a41ac6e11635 0x6cc25b48378dc2 0x1f1c3db85750a72) (w 0x2cfc42986dd1506 0x20ee54187b49073 0x2d5a41eca3d0739 0x27fc56b483f82e2)) (q (w 0x3c0ec4841903a 0xedc1f948478026 0x21564f78788909f 0x183a42cc9fd0c95) (w 0x1bfc32548618732 0x23ae3e881b891af 0x1cb2477c1f906b5 0x5b4407483d907a))) (q (q (w 0x23de54281b891e7 0x44c37b4a15896e 0x1be2535c1bb022e 0x290c2b94b098786) (w 0xefc2c681710d96 0x109c2118ac2962f 0x2d5e1ee84029637 0x2d661dc86ff07e9)) (q (w 0x192a5aec58d1641 0x39c27c4b69955a 0x7dc37b87f4970f 0x235e46b83f49713) (w 0x231a5c5c85507ed 0x2e360098015001e 0x24426388f70965 0x291e1208a4691ef)))) (q (q (q (w 0x2d324fcc2e913f1 0x186c42c4b4d86be 0x2e3e217854a90b3 0x2e465048701036d) (w 0x2e4e15a83b10805 0xfca5cac4e51621 0x21541f94b978f26 0x2e663e8857090ab)) (q (w 0x1b2441f86590ae1 0x2e6e32c86c8907f 0x1522599c2f11665 0xdc0ea4b9d820a) (w 0x2e863cf87fa973f 0xb925d1c483165d 0x2e96202840104f2 0x191a4fec9fd0c8d))) (q (q (w 0x1e9c2144ba78c36 0x136c2a24ba98dee 0x2eb633d86a29757 0x5c441f4baf86be) (w 0x1bfc326483f8b1a 0xd4c2f84bb187ee 0x5b42c685709767 0x2ede1bc8b1e976b)) (q (w 0x2e325dcc7a50855 0x119c5864b8d921e 0x12742e24b0d8c76 0x2a0c51585330ade) (w 0x214c59f8a090f8e 0x14cc25185c4893b 0x1f4c54187c70fc6 0x171453285328fa7))))) (q (q (q (q (w 0x1f4c2b7849f0952 0x94215449d893a 0x18dc25989d10953 0x28ac2e247d38986) (w 0x18dc26189f094cb 0x1276270849c93e3 0x16c01286f70f4d 0x274425987d309ca)) (q (w 0x1f4e261856f0ae6 0x16962d285a7083d 0x150a2d3c61b0d89 0x15bc5ddc42109b6) (w 0x150c07384fa977b 0x20243154bbf8a92 0x2f0621685ee8c57 0x12a625984a90961))) (q (q (w 0x16c01280d71711 0x12cc2b9856f0c16 0x29fc51b8ab30962 0x2e2623385c50fc2) (w 0x2f0e24384810961 0x12c402f80210ded 0x1f6c2cc4bc5896a 0x62446347db8f36)) (q (w 0x2f261ec8012978f 0x12d4258805f08e5 0x2e3e0958b8e9797 0x1ff25e6c0010855) (w 0x21143644bcf8df2 0x2f463a381fe908b 0x2f4e2fb844d0be1 0x2f5608289ff036d)))) (q (q (q (w 0x29d25e8c6f517a1 0x16542e34bd7876e 0x2f6e15a80c497b3 0x6da5eec42f0a91) (w 0x1e241fb4bdf9452 0x2f8e21085ee97c3 0x2a525f2c5f90bdd 0x18943234be78772)) (q (w 0x10b45df4be9897a 0x4145d54beb882e 0x2fbe26d866697db 0x244a5f8c30306ad) (w 0x2fb42b84bf38c6e 0x2e665cc81b697eb 0x2ba25fbc6f9105d 0x167420f4bf9882e))) (q (q (w 0x1d34125459d8b42 0x2e842fe4bfb8e36 0x11042c785931743 0x17242e5822117fb) (w 0x2ab451586470c96 0xffa5ffc6dd1412 0x28943654c0186f6 0x16541df85c91807)) (q (w 0x17bc01f8212980b 0xc7c1164c078be2 0x229a604c35d06b6 0x9242198c050b3a) (w 0x1ff43a6846b0bfa 0x1be438d8b190c1a 0x884134867f0ca2 0x191c32586c50d96)))))))) (q (q (q (q (q (q (q (w 0x2314486890f0c36 0x2ab43f08ab30c76 0x17243f18a670fce 0x157c2a444338afe) (w 0xd7c1fb4c0b885a 0x303e59d85c8981b 0x30465048a2b0afe 0x304e2af855b083d)) (q (w 0x2f725e0c5ff1781 0x1adc4844c158256 0x17bc2258b74982f 0x30363c98c0c8897) (w 0x158e2b28563083d 0x27d260cca2b0b95 0x307631b8c1b8986 0x274a60fc38d0809))) (q (q (w 0x30724e9c5150926 0xe343534c1d8a9a 0x240c4868bfe9843 0x2cc09c81ba9847) (w 0x221c15a88630122 0x100458f83ff0386 0x1b1c1d883b91202 0x1c644ff86a30cf6)) (q (w 0x4e64098a67103a 0x2404431c3b907e5 0x1e4c09c835f06f6 0x1fec2fe4139903a) (w 0x309e1108ba0984b 0x4e4323864b0882 0x164c45386bb11fe 0x17242e585950b1e)))) (q (q (q (w 0x1a4c47e8903121a 0x245448b84c31846 0x30a62f6835a8273 0x2ecc2a24c2b8a92) (w 0x17e457486a709d6 0x4e43f38aad0c8e 0x1a44483869311fa 0x243c48984c31846)) (q (w 0x244c30d8915122e 0x2f1a09cc9170c76 0xee41fa4bb3830a 0x117c5d9857c978f) (w 0x108429d842f0fd2 0x30142fc88a70bde 0x2ab448388ff0c8e 0x2ffc3f386910d76))) (q (q (w 0x244c261861b0b96 0x240c48681390a9a 0x244431d85d3122a 0x305c4858909122e) (w 0x8ac1a982128273 0x2ece2a485f30076 0x4e648486ad0271 0x2ffe34583750d41)) (q (w 0x244c219861b1845 0x244431d89151676 0x2ecc3534433922e 0x241c60985ff085a) (w 0x166c2cf8c110d22 0x174c31d81390866 0x24544878c171222 0x7fa09cc90b1212))))) (q (q (q (q (w 0x22406044338e8a 0x105c2298ae88b37 0x167e32286ca882f 0x2ece42988230cc5) (w 0x303a608c4c30b91 0x6da607c9ef0fc2 0x10844e84bf597ea 0x305e26d856d0a86)) (q (w 0x109c2618bc50a71 0x19a406a8b111226 0x138434888c50ba2 0x11843cf87f30f42) (w 0x208c2b88903121a 0x2c3c3dc87c90fae 0x153c5f98a0910a6 0x1a44270849d0aa2))) (q (q (w 0x245c2c28603122a 0x151a24ec90b0272 0x1a8c1ad85110bda 0x151e1c081270d4e) (w 0x2ab43628ae30c8d 0x2b8e3f18a670fce 0xc2a587c3750d45 0x28dc5fa4c23865a)) (q (w 0x17243f687e113fe 0x241c48984c302f6 0x4e448b8585093a 0x127635c88ff1216) (w 0x2fd6300837f0d4d 0x193224ec6ab0939 0x2b8c2e44b5996b2 0x244c616c4c30c36)))) (q (q (q (w 0x4e42c289110c76 0x30be24e890b122e 0x1e8402d817d0ded 0x9427084230aea) (w 0xf8c1f28b8c9863 0x1b443448bbe9867 0x23fc61889071866 0x16042c388a70d5e)) (q (w 0x2314481890d0afe 0x30c62108569122a 0x27c427084370fa5 0x186430e8c31161a) (w 0x130c4e886470966 0x231448186011226 0x17e4617890b08ce 0x1f5c3dc89ef1022))) (q (q (w 0x1274488863b1412 0x9223e9c9150272 0x1f4319424982f6 0x13b420d88c7035e) (w 0x150c5df8c150a26 0x182c32d857502ca 0x10844088a371566 0x15a430c88310c8e)) (q (w 0x241c48884670c76 0x245434988fd0d22 0x18c2305c9130986 0x17b41ad83570252) (w 0x1b44344869b177e 0x229c619860b0d5e 0x17e42b4857f0b0e 0x1a4c47e8691120e)))))) (q (q (q (q (q (w 0x15ba305c9150c02 0x2d9c418c573182e 0x130c30588c796fa 0x1f4c34889071226) (w 0x12744888467122a 0x182e617890b0272 0x192c3238439184d 0x186448984c313a2)) (q (w 0x17ca3e9c903121a 0x12cc2108c310456 0x1f4c48984c313a2 0x1f5c2c085830d4e) (w 0x27bc50488110f72 0x2444233863b0ba6 0x30bc4858139093a 0x38455347d38c16))) (q (q (w 0xd4c2a284fb01d6 0x2e345f5841f0be2 0x23f4344868b17ea 0x1a4c34f86a7120e) (w 0x161c45387d30d22 0x4e42b48915121e 0x30bc485849d0ba6 0x20c4489460b8c16)) (q (w 0x1ee43eb84e1120e 0x18ec48a8a09161a 0x4e424e891108ce 0x231a3e9c60b1216) (w 0x1a4448389130986 0x244423389150fa6 0x182c4858139093a 0x182e26f8b94893b)))) (q (q (q (w 0x12742a689f11225 0x3d23e9c1390b0a 0x5b40a28141062a 0x4140db40f5820a) (w 0x20c6614854a8283 0x1c74536843b01e9 0x24375854b0d92 0x136c32984df09ca)) (q (w 0x15bc210802500b6 0x299c25884b3163a 0x1f8c3918a7f146e 0x24342e287ed0fc2) (w 0x1b5c2c288c51206 0x153448a8691120e 0x10942fd844681eb 0x1bc43cd871b0086))) (q (q (w 0x189c1dd824b0e9a 0x15b436286c90742 0x194c26f84e50cbe 0x119c4628903121a) (w 0xee453a404388d2 0x10ee0bd8570884b 0x243c609847d0086 0x1a444838561110e)) (q (w 0x1fb438187e5122a 0x1f8c53387e1146e 0x153409c85850b8a 0x1ae447f8913093a) (w 0x2cec07a84671222 0x304c23e8561110e 0x243c48a8691120e 0x10e09c849d0fa6))))) (q (q (q (q (w 0x1bd4308874f0491 0x9402d84e50cb6 0x2acc25885730ade 0x187c3f08a7f146e) (w 0x240c40c8b430b8a 0x3d626186d7118a 0x191c124cc191035 0x30cc3688619088f)) (q (w 0x3d42bf8587114e 0x244c26186ab1222 0x4e42fc86990c02 0x242c02189170a9a) (w 0x3d624e89150dae 0x11a602186ab122d 0x15342f784210fd1 0x11a42e98b3b0dae))) (q (q (w 0x3d624e890b01ea 0x2442234ca390ae5 0x4e407a84670d56 0x10e4858043122e) (w 0x10c4898c1d0939 0x1a1c58740439216 0x4e6358804281eb 0x2e2224ec53d06b1)) (q (w 0x244c2c284c30c36 0x193c4628903122e 0x244436b890b0086 0x10c354854d0272) (w 0x244c2c28c2c8adb 0x17ee48b89110dae 0x17ea32dc3b1172d 0x242c021856d0d52)))) (q (q (q (w 0x42c0db41398272 0x17ee3cb81f68adb 0x242238ec1890351 0x10c09c87978d66) (w 0x1f4e2618ba68273 0x242c2c28139181d 0x10c3cb891717e6 0x1e5e04080bc8273)) (q (w 0x10e02186a90271 0x20fa09cc3cd07fd 0x19ec35047e5877e 0x1e9c2088428907f) (w 0x18c06786f7165e 0x14cc2b785710052 0x1a3435148878a6a 0xb44383875e914f))) (q (q (w 0x29b43d5847085a3 0x19ec1af86a48ebf 0x6e40b48a6a8f57 0x231e2d6864a918b) (w 0x14d429980290851 0x221e27088868853 0x242616382cd0df1 0x1922486c1190375)) (q (w 0x1a841ff85f9056a 0x24460e18400921f 0x1a0248bc37b0801 0x2b824f8c79f105a) (w 0x2fdc3404b0f891e 0xc7428289f09677 0x1fb25a1c6cb0d8a 0xcb420049df93be))))))) (q (q (q (q (q (q (w 0x1f1451b888696cf 0x221e34885c70fc2 0x209a5bec50d09f5 0xe3c3534b898f92) (w 0x91c5624b8d8c02 0x2e9e1148212972b 0x1932319c41b0c65 0x13445078bf38b5a)) (q (w 0x303e270853497ef 0xe7a60bc4e10a65 0x10c4824a3b9476 0x241634586a28087) (w 0x244e48586e51225 0x2d7260cc10b1625 0x1c0c1cf48eb91d6 0x10e4898042983b))) (q (q (w 0x1a9a489c6b315d1 0x1bd44164c278716 0x30a615a83fe905b 0x1a8428bc5170615) (w 0x13444638a0e985b 0x30be0b88570918f 0x752618c5f90c99 0xac2619c03b01ce)) (q (w 0x18ec48f4c35841e 0x16142124c379256 0x12242838316884b 0x6740cd821d04d6) (w 0x29fc5c1854884d7 0x16145178bc6862f 0x2e0e11e82ae945f 0x1bfc56ec63515b9)))) (q (q (q (w 0x27de4fb829a9873 0x30ee0b981770ded 0xf041f983190d91 0xadc15d86f2987b) (w 0xee45688bc6987f 0x5d40bc86f49883 0x2f5e2c38bd69887 0x31161d9836907e5)) (q (w 0x311e15b82bb03c5 0x24a400a80131195 0x312e31b892c9893 0x2e9e01b82a5174d) (w 0x3122625cc4b123d 0x28c1584c49801e 0x5ec23485c4989b 0x313e28684f888d3))) (q (q (w 0x2cba628c7e11599 0x2aa41594c5380be 0x81c2f84aa98562 0x14362868b8698ab) (w 0x31225c3ca810965 0xb7c5ab4c499252 0x315e1ec840096af 0x113a62cc6e91411)) (q (w 0x8ce05f80c30466 0x316e1ee83d91891 0x31c11c845b005d 0x317e261891e98bb) (w 0x3122630c2070555 0x303a631c3cd0796 0x16ec0dc4c0f8d22 0x158444b4c6582da))))) (q (q (q (q (w 0x1df456d4c6786ca 0x15223bec3bf156a 0xa72619c5431866 0x914501475b8eb6) (w 0x2b441fa4a0395ba 0x31a65be854895a3 0x2b12635c0e503b1 0x30e45e34c6d84ca)) (q (w 0x11ec2be4c39859e 0x31c6106835a98df 0x31ce0eb81d50565 0x17bc2fb822f0425) (w 0x31d61228298845f 0x249263bc245134d 0x31dc49e4c6798ce 0x31e621785f698ef))) (q (q (w 0x107a63dc4d110dd 0x31a42a54c7d885a 0x2b742d685cc98d3 0x31fe2ca877c8b9b) (w 0x199a640c2f10ccd 0xbc41a34c839042 0x10342ed8ac4990b 0x115c2268548990f)) (q (w 0x3226049829c889b 0x322e01b80390bed 0xa62646c0ed0a89 0xe6a647c2b503f2) (w 0x2b9a648c2eb0776 0x23c4364ae783f2 0x131c3264c93813a 0x1b942618446992b)))) (q (q (q (w 0x325e04e8856888f 0x1b942618b870b95 0x46434a8534970f 0x24dc0b588b09933) (w 0x111e31b84469937 0x32764a2816b117d 0x327e49186951309 0x271a589c1191625)) (q (w 0x1b7c3234ca18dce 0x329626184b29947 0x2cda653c2c11299 0x1dd43ce4b378dca) (w 0x2532654c3b90eeb 0x96c1594cab813a 0x21f416e895c995b 0x4c00787ea995f))) (q (q (w 0xb540074cb19372 0xb544234cb385b2 0x3c4674cb585b2 0xaaa65bc9410026) (w 0x4c00781d703aa 0xaac0358b9e9973 0xc5c3f04b9f855e 0x32de00a8cb6862f)) (q (w 0x32ee1d786b50611 0x13ea65cc0151971 0x234a2bcc5790a1e 0x255c0078013002a) (w 0x32fe2338950997b 0x17c2660cbd30861 0x8ac1554cc38baa 0x10842fb4cc58462)))))) (q (q (q (q (q (w 0xacc1298aa8998f 0x1314268897e9993 0x16142c388c29997 0x24f42c388aa999b) (w 0x1be43fa81f6999f 0x334e23384b099a3 0xd7266ac4670965 0x16ac24d4cd78416)) (q (w 0x22d42ca89a099b3 0x1ad46344ccd999a 0xebc0728cba98d3 0x33761e5840099b7) (w 0x1012558cccd1561 0x2d540964ccd8716 0x322c61a4cdf8a8a 0x1ad42e985f0986b))) (q (q (w 0xec1584ce18d72 0x18e43264ce3806a 0x135c20a84d899cb 0xac4036825e89af) (w 0x8ac0f58cc509b3 0xf441ff4ce78462 0x110c00f804699d3 0x131405985cb096a)) (q (w 0x33ae2338572808f 0x27f636f861b13f9 0xe7a212c9fb0849 0x279c3b9829b00b6) (w 0x1832676c2450c7a 0x18042f84cef848a 0x10c400684f899e3 0x33ce1bd813889f3)))) (q (q (q (w 0x290657e8a4112a5 0x33d62d283e50da1 0x2e2e37483651715 0x1a9a01fc03f1865) (w 0xddc2024cf786f6 0x19cc076822c99f3 0x119c4e14673864a 0x22442a9897299f7)) (q (w 0x33fe192835699fb 0x34064d385531139 0x340e45085531355 0x341616a83df07fd) (w 0x8b2683c06d0555 0x34261ad835701ca 0x19a2683cd070561 0x342e2708c0f1712))) (q (q (w 0x802686c7510f61 0x1fe43a18739000e 0x177410d85fd0fee 0xe341e78400800f) (w 0x343e04e891e8fef 0x58a62fcc5f1259 0x19ec1984d1181fe 0xe7436480f105d2)) (q (w 0x1c9c51e8a670336 0x18f450940f1877e 0x158c1c38d109427 0x105420d85669a27) (w 0x143629e850c9a2b 0x1fda2bcc0eb0af1 0x1b8c5e347f78382 0x2dee2dd8b7a978f))))) (q (q (q (q (w 0x2cda56ec6df15b9 0x544234b378c6e 0x2b6e36f8ada908f 0x303a64cc5bf1931) (w 0x4ac66b4c0f8b6e 0x2c862dc8b2099af 0x2e025dac5bb1769 0x16e45ae4b818b82)) (q (w 0x2fa631b8be896bb 0x2faa508c5bb1421 0x1a4460b4d178abe 0x34664fd8042982f) (w 0x3162486c5bf1219 0x18dc6524c598b6a 0x111e2d98446994b 0x3042643c1d3190d))) (q (q (w 0x18dc64a4c118dca 0x346e37483f2992b 0x27c25a4c6e11691 0x1b943e949f18bc2) (w 0x1d7e204875e8fa7 0x1df25c3c637170d 0x1b9c61c477d8dbe 0x31fe3728c7e9873)) (q (w 0x344a67ac1f319e9 0x170447b4d1383ea 0x151e2ad854691ef 0x28ba5acc6df16b1) (w 0x1b944634a2f8b5e 0x30f63718c3c918f 0x27f22e6c6df0b99 0x16fc53549fd8c6a)))) (q (q (q (w 0x347637489f294d7 0x20e2501c63d1405 0x1b7c57148398b82 0x221e2d7888695c7) (w 0x2a2023c5b3008d 0x4ca053c0a70016 0x2fa2054c131001a 0x16dc60b41318dbe)) (q (w 0x2fa62d98ca48267 0x304260bc6bb18d1 0x18f46774c118b66 0x1f4e31d87d298d3) (w 0x2f5a489c6ad1225 0x1b8c6204bd78b5e 0x2e1e2d98b869883 0x23da586c5b91619))) (q (q (w 0x1b8460248f78c6e 0x28be3748a2e980b 0x32a25f3c6e317cd 0x1b7c5014ca58dc6) (w 0x1bc4389809e9407 0x1c4e4a08cb6813f 0x3022399c73311fd 0x28ac2e34ca98416)) (q (w 0x9dc12f4cb78b2a 0xffa677c2ab1a0e 0x7e41584d1f86e2 0x30144c94d218112) (w 0x2b6a691c8b3130e 0x186c3064d2594ce 0x34a600981d49a4f 0x17f2695c6170ba5))))))))) (q (q (q (q (q (q (q (q (w 0x131c4bb4bcf979e 0xc941ac4d2d90e6 0x8341ab4d2f8d42 0x31ca699c2fd1a63) (w 0xb646598013002a 0x33042fb4cb385aa 0x265460789869983 0x119c3084d359356)) (q (w 0x34e6071818e9a6f 0xac468380350149 0x34f622d80529a77 0x32e269fc55b1709) (w 0xd626a0c3cd0796 0x13843314d43824e 0x4c00a81da8cc7 0x211a6a2c5e3001e))) (q (q (w 0xb5409c4d4785f2 0x352e288830a9a93 0x353643e84c71301 0x1e0a6a7c091123d) (w 0xb641ff4d518e6e 0x59c37b4d538716 0x42437b4d5582d2 0x356626885c89aaf)) (q (w 0x356e3f185951a49 0x35763f38aad19c9 0x1ffe56d87ff15b9 0x357e16f82e11a8d) (w 0x1e826b0c183075d 0xd41ad4d639212 0x2e243334037806e 0xc0c17c830a9713)))) (q (q (q (w 0x359e10582b29acb 0x351a6b4c12906b1 0x35ae1ac835b0412 0x1a9a616cc2d19ed) (w 0x18046b6c6a10a2e 0xd226b8c38b1adf 0xdfc6a24d7385e2 0x544424d7586ea)) (q (w 0x226c007889b0026 0x35de29881ba910b 0x54009800f0fe1 0x3c0eb4d799362) (w 0x3c46d4d7b802a 0x35f64bd80150026 0x22d26bfc2fb06ad 0x6e45088d8182d6))) (q (q (w 0x1a1634286a09b07 0x36164bb84671329 0x20ca6c0c17b1b01 0x8f41554d8788ce) (w 0x24843498c189b13 0x224a6c5c9911126 0x239a6c6c1190216 0x363e0098015001e)) (q (w 0x334a01fc00b007d 0x5b44554cd38c76 0x222c08689389b23 0x222408689209b27) (w 0x335448f4d8d9b1a 0x282c5084cd59256 0x4c00b4d958536 0x363e4d28d8e802f))))) (q (q (q (q (w 0x1002538ca710535 0x546584d9787b6 0xa6c51884b29963 0x36660478d949463) (w 0x366e608809d13d9 0x1cca50ac5c11429 0x1cce47f863f0b82 0xd2a47fc6df0db9)) (q (w 0x5ac2b64d9d8232 0x368616083f49b3f 0x17f26d1c36507e5 0xdec1ab4da58436) (w 0x48409281d69b4f 0x309e3008c269b53 0x2a926d5c09d12ed 0x6ea6d6c63f013a))) (q (q (w 0x36c64fd8daf813a 0x36ce4d686df1351 0x6ac0d380830b51 0x36de04a86f49b6b) (w 0x320269ac7c91a69 0x18d44d44c8189c2 0x1d8c4174db9934e 0xbde18982f70d02)) (q (w 0x264c189c6ad1309 0x1a4c34a89908ec7 0x17a42f2869e9b77 0x2b644e7895a9b7b) (w 0x175c65083f0939f 0x18fc31e897c95b3 0x36fe30d8c689943 0x100a6e0c2dd0805)))) (q (q (q (w 0x28ec2b94dc385be 0x36343498b329477 0x18d44c74b339242 0x1aac6e3c98d1b8b) (w 0x5ec04781b89b93 0x18f41228d989b97 0x37362c7879e9b33 0x1e82584c3c11611)) (q (w 0x24244174dcf8992 0x374e02e824c9ba3 0x237a2cfc59f1099 0x1e826eac2d705b6) (w 0x1a026ebc5930b1e 0x25ca6e8c3191ba2 0x374c14e4dd98986 0x18dc4b94dd38532))) (q (q (w 0x164c6e64ddb931e 0x1e246ed89ee9b9b 0x377e31c898e9bbb 0x263a6f0c2c1120d) (w 0x193c6844de38582 0x379e3f981f69bcb 0x8026f4c225179d 0x37ae14c829b0046)) (q (w 0x163c32884cd0bf5 0x2b6c3638add0b26 0x1e2c3c78a67155a 0x11042e545fb87ea) (w 0x1b6436b84cd0c8e 0x17ee30d85fa9bdb 0x27326f7c02703fd 0x339432484c904ce)))))) (q (q (q (q (q (w 0xf46604df18c72 0x130c56a4df38bee 0x37b42c285930b1e 0x2ab45158adb15ba) (w 0x1e2c3c7879114ce 0x289a56ac61b07ea 0x2744b94df58306 0x37e66ec864c9bef)) (q (w 0x1924325843f0bf9 0x1bcc3a18dea9bf7 0x37f64fd89ee9bd7 0x1b0e32586c30b91) (w 0x10c2316c48b0c59 0x37fe5e985f71916 0x1832551c0a11545 0x16142e44e019006))) (q (q (w 0x216631a88589c07 0x10aa702c6f71bad 0x22ca703c6f70f4e 0xec41e78adb0b2a) (w 0x382e0bb86ea9c13 0x33c2706c44712e5 0x1c6c3154cf1840e 0x186c70088fe8c57)) (q (w 0x30743ce4e018c6a 0x21562da8854983b 0x261a707c9fb1949 0x253c1dc86e310aa) (w 0x139a708c9211b76 0x19a439b867d0f82 0x9040b9817b0cca 0x2cfc65289db1042)))) (q (q (q (w 0x139a709c3b90dc6 0x199433487c30cfa 0x454304817b1876 0x35cc1cd839d0222) (w 0x1e240c98773103e 0xbc41dc86e307e6 0xd3401188568f87 0x9040b98c87022a)) (q (w 0x276c709876b048e 0x26244fd879d194a 0xbc41dc86e311ba 0x1e2c692898e994b) (w 0x261c371858507e6 0xcd45c84d258772 0x20f456b4e1393b6 0x3494709833d066e))) (q (q (w 0x2a244c6817b1b8e 0x248435986b1130a 0x20f64a783b90dc6 0x261255ec7731579) (w 0x26340bd8d258d6e 0x384455e87c3073a 0xee437188dd12c6 0x24844c882f11b76)) (q (w 0x5ec4ed47c3929e 0x263255ec9851512 0x376c55e86b7194a 0xbc43e1836306c2) (w 0x248441e89911b76 0x24e44a783b90dc6 0x20f61678c948f87 0x329636586070ae5))))) (q (q (q (q (w 0x237a581c23d1605 0xe0c6594dc787ba 0x2240e08b1f0806 0x262c56b8a111b1a) (w 0xe7c0448b829c23 0xe2446f4b838372 0x384e201840507ba 0x2c7a70ac0890561)) (q (w 0x384c70bc3d90706 0x1f846084e138382 0x386e6e681e29c33 0x1ffa70ec32d07d1) (w 0xb744c7886f09a2 0x1c0c5c147ff856a 0x2b6c4c74b8393fe 0x16143ff8b831096))) (q (q (w 0x26144c6898702f6 0x263a3ffc6b10d66 0x119421e8b430c36 0x161458e85c70b92) (w 0x261c4c489630dc2 0x27545418a670fc2 0xefc4598e110e5a 0x26340bd87ff0762)) (q (w 0x1acc35889851512 0x11963e189390c9e 0x21bc6c5809112e5 0xffc70981c306be) (w 0x24844c882f10806 0x237a36dc6db1272 0x384c70b82d905aa 0x1e843a8824a8fff)))) (q (q (q (w 0x140c2c984410c4e 0x2b74326864b0736 0x2ab438189f5109a 0x23fc3ce84d102ee) (w 0x258c4fd898713b6 0x263c43786df1312 0xbc414382b505ba 0x26444908dbb1bb6)) (q (w 0x7e415447519272 0x363450c834d0112 0xe6c3ff823d1126 0x27fc3b587031166) (w 0x1b844ed879d02d6 0xbc46dd89fb130e 0x376c3a889211322 0x28ac36147519272))) (q (q (w 0x23fc50484d1155a 0x21bc36f89fb130e 0x1b0e15a82dd131e 0x27ec4c386e116a5) (w 0x363436183ff06be 0xec41df88b30ffe 0xbc46dd8ddb0ea2 0x1b0e49c89211322)) (q (w 0x1b0a3a8c3d91b8d 0x6f2232c7c308ca 0x1f0e1cf86c3947e 0x2a2634383850d45) (w 0x362e36f84d11c05 0x261c26885951099 0x1baa6e3c6df13f6 0x26c3754e03822a))))))) (q (q (q (q (q (q (w 0x158c04180bc9c23 0x8421e8ac29c27 0x122402b850b0196 0x6dc2e385c90d92) (w 0x210c0ce819b0372 0x1dcc39487011456 0x5ac2ca839d0ef6 0x32e37085b5077e)) (q (w 0x16d40bd858517bd 0xf9446f450b8dc2 0x1aa44c94e1f87c6 0x344c46f4e2188ca) (w 0x358e2648d629c47 0x2c82712cb8112e5 0xe5c5a94b218fa2 0x38a6373898e9c4f))) (q (q (w 0xfd2715c6010d09 0x27ec4c386e91bba 0xad44908dbb129e 0x1a0e28086829bbb) (w 0x1bca716cdc91325 0x1aac4c64e2f8e86 0x45402e86ea9c63 0x2b5c5088b4f0222)) (q (w 0xd8c379876302f6 0x1e74380879307ee 0x261c3748e2d18b2 0x23744c4896313f6) (w 0x24844c882f11b76 0x253c1d983b5056a 0x2241574ddd9bba 0x2d3c380823d1422)))) (q (q (q (w 0x2614714817b1412 0x36ec4c882f10d5a 0x11944c9894f1242 0x7e41a34e299272) (w 0x37746ed8e289c5b 0x3884232893913f6 0x2fbe33d8bee9bb7 0x1baa55fc16b157d)) (q (w 0x6e4088811500ae 0x2e5202bc16b1652 0xcdc1ce4b958482 0x1dcc531433787e6) (w 0x2b5c4c24ddd8f12 0x38863ff85a31b1a 0x1cd631b87351701 0x2e0c4c787ed1ab1))) (q (q (w 0x356649c816b0b0e 0x261a5e6cbcd08e5 0x1a8c2a689fb118e 0xe143688dc90c32) (w 0x21bc46f83db0d16 0xad416c82dd05aa 0x27ec6ac4e29931e 0x2e426acc9870dca)) (q (w 0x21bc0e28d8d1b92 0x263c37289fb1ab2 0x237c66683b1130e 0x22cc0b583db07be) (w 0x376c232899307c2 0x264c71483131272 0x36ea6accddb08ca 0x264c4908d590d52))))) (q (q (q (q (w 0x1b6c4594d5988ca 0xbc45998b5302d6 0xe344c88dbb1b1a 0x35641ff86a906be) (w 0x27ec49c8e291242 0x264c4c789870dca 0x237a36dcddb08ca 0x5ac7124b3387be)) (q (w 0x1fb44ff8e211166 0xb7443784d10b92 0x263c37289fb0afe 0x10f45364d59930e) (w 0x172428380570912 0x28ac0cd819d0b8e 0x15e0b587290e02 0x1dec5318e2b1321))) (q (q (w 0x22cc1c5816b00ae 0xf6c1ef83e111be 0x23744c489630762 0x1b944fd857f1242) (w 0x376c36d8987131e 0x15e49c84651326 0x21bc0bd84d117bd 0x15fc2d181c3130a)) (q (w 0x2f7a0cdc6e513f6 0x66c459816b1bb2 0x100c1ff838d1b1a 0x261c3728d5900ae) (w 0x15fc6ed898f1272 0x11944c986db13f6 0x1b8c2fd8dbe80af 0x241a0cdc2c10772)))) (q (q (q (w 0x1ac44c6419d9bbe 0x36ec559819b08cb 0xb045e38be70f12 0x27ec4c38ddf131e) (w 0x241c490898912c6 0x15c49c8993129e 0x67602b819c8337 0x12260b982ef169d)) (q (w 0x141e14f81b30699 0x1bac37982b9131d 0xa6c14f81fd03f6 0x26244b181771bee) (w 0xcfc0de45a391ba 0x2d3c4b9809d053e 0x122402b89070b46 0x324452c8a090e02))) (q (q (w 0x2484370879d0e06 0x6ea19fc9391326 0x28f4380839b0686 0x263a244c7550eb2) (w 0x200c2d1c1f71b7e 0xe6c61d87790fea 0x7f41a283410f86 0x23744b18489053e)) (q (w 0x26346fb864f1326 0x24e402b89070d62 0x382a244c921067e 0x1b0c1d045fb82e6) (w 0xd040fd86f30bf6 0x6f2361c1fd068a 0x168a1cbc3970686 0x23744b18c3b0fea)))))) (q (q (q (q (q (w 0x19222d1c64f120e 0x45455246db8c36 0xad41cb83a10b46 0x224c1c681c107fa) (w 0x28f440087011432 0x1b0c14f87550eb2 0x241c46e898912c6 0xeec1de83b11242)) (q (w 0x26346fb83bf1166 0x241c19f84890d62 0x66c49c899300ae 0xe646fb81b88337) (w 0x66c1228464867f 0x27ec02b89071272 0x17ec379419b930e 0xef40fe81fb072f))) (q (q (w 0x2d3c1cd8c910a0e 0x1e74381876b14b2 0x263435b8abc8913 0x23741788489048a) (w 0xcfc37089631312 0xbc450487010912 0x6740cd89911b76 0x258c4fd89870dc2)) (q (w 0x241c49088dd1312 0x66e49c899300ae 0x10020cec1111c05 0x1614364433f870a) (w 0x168e15a829a8a0f 0x1b0e31e82450ee9 0x66a1f8c28907e1 0x1a0c33447298d52)))) (q (q (q (w 0x20bc2e886838cca 0x1bcc37c87950eeb 0x2af61b183610f87 0x8fc55e83f1068d) (w 0x20843c9876b0736 0x377c59f879d147a 0x26446dd82f10d86 0x24e446e89890e52)) (q (w 0x1afc02b89071242 0x261c37489fb0336 0x31d455e43f1929e 0xbc41da834707de) (w 0x5fe0bf8312957b 0x5fc37a817d0ec5 0x1a0c2e88245169e 0x1bcc37c8795105e))) (q (q (w 0x2af40fe81fb03c6 0x1e744108a590ed6 0x36ec1788ddf167e 0x26244b186a91322) (w 0x1ba44fd86bf11ba 0xfc41d983b5130e 0x241c4908939129e 0x2cca0bec19b00ae)) (q (w 0xad414e431387b6 0xbc43618e3087e3 0x24e439489911b76 0x15c48389fb1242) (w 0x261c0cd898f0dca 0x1e5604c8db68ec7 0x2af6134823f0531 0x2cce5a781b3053d))))) (q (q (q (q (w 0xf2263ac79d14b2 0x26423c1c78302de 0x356649082f10d52 0x201a3bac7f50ee9) (w 0x8741128df1033a 0x91412187750df2 0xd1c1a6831518ea 0x23744c48963157a)) (q (w 0x1dac52c8b3f1042 0x1b944f788110f3a 0xe340e283fc900f 0xad4161886f1b1a) (w 0x30ea55ec1b30536 0x37ea63ac8dd12c6 0x321a6dbc26904de 0x5fc6db87370f06))) (q (q (w 0x31d43fe882f0d06 0x2d3c55e8e27062a 0x1afc49088dd1312 0x20844c783b107da) (w 0x27bc408879d14b2 0x5fe6ef8b3f1ab2 0x1bdc18a80d31ae5 0x199433385d10fea)) (q (w 0x90c11f87c3063a 0x7f40fd817f048a 0x35643948991100e 0x2cfc3ce88210ed6) (w 0x24e446e898912c6 0x1d8c4fd86bf1242 0x1b9402b89071bbe 0x261c0be819b131e)))) (q (q (q (w 0x15c3948dba80af 0x282c14d40579242 0x299c652839e82fb 0x1e243c58773146e) (w 0x5fe0bd858508ca 0x1f640cdc46716f5 0x5ec3588b83131a 0x5fc5e382b51272)) (q (w 0xee437489fb0b0a 0x25cc4c389391326 0x90e359898482ff 0x30444c7417f82fe) (w 0xdd41bf88de863b 0x1ca6209873a88cb 0x156639c87cd0ab1 0x186c6768ad50c1d))) (q (q (w 0xfd43c48ab3048a 0x1cee37483b90582 0x1b2428080d905ed 0x2a0c533839d0ae2) (w 0x5ec508872d147a 0x25cc04e82430b0a 0x27ec199817f120e 0x264c1dc89870dd2)) (q (w 0x36632780571272 0x34920bfc2450735 0x27ec16b886f1b16 0x1e445158a49130e) (w 0xd7c23283f304a6 0x264c1dc89870dd2 0x263c02b89071272 0x22411e8a908487)))))))) (q (q (q (q (q (q (q (w 0x4141748a230736 0x1dcc1068c7106ae 0x1ba44fd83f50f12 0x24e44c983b9130e) (w 0x338c513476380ae 0x31c46848d071afe 0x90c3b182b5041a 0x90e02b890701b2)) (q (w 0x19fc2fc89090c91 0x1b1c6f68a1f0f42 0x2ab451585930b1e 0x1e3c3c88b4914ce) (w 0xd7c1f988550f16 0x1ba446e898912c6 0x264402b89390772 0x1e0e2fc8a1e8ec7))) (q (q (w 0xfd43c78aad0c92 0x24e41dc89870dd2 0x3642e9890700ae 0x90c4c6861b0c6a) (w 0x31aa3e6c98f1326 0x31c41ab8d0719c6 0x261c3b187f5841a 0x3642e98057120e)) (q (w 0x90c4c6861b0c6a 0x263c3e682b51326 0x3442648b2e81b3 0x30441ce8099012a) (w 0x284456b8a2f16f6 0x1dcc4ea858502f6 0x1e445158789146e 0x1ba41dc82c107ea)))) (q (q (q (w 0x2374301898f1a4a 0x36449c8993130e 0x1cec5f34243929e 0x263431e898f0582) (w 0x24e44c489630486 0x3644c9898713f6 0x1e0c32640d9929e 0x1e3c26885d3155a)) (q (w 0x37541fb886f0d52 0x18d402b86e9056a 0x174c6ff4243931a 0x83412182b10d52) (w 0x90e02b835f06ea 0x15342fc8bf710dd 0x34cc3a086851baa 0x174c6f94763856a))) (q (q (w 0x83463887f50ec6 0x1aac4c686350486 0x27ec02b8907131e 0x3644a789870dd2) (w 0x8de11b8b708487 0x1bdc2e9864f0f31 0x7e401180d50be2 0x33b414c839f0736)) (q (w 0x2b2c3c489e70ee6 0x1d8e12283f5152a 0x11ba3e6c6ab01b1 0x187426188b302e2) (w 0x19243268e1f0c22 0x1cfc2fc86010cba 0x1bd437887af0ec6 0xe7c1cd802301aa))))) (q (q (q (q (w 0x2acc6768aad0532 0x1e243c789e70ee6 0xec41fa8a951596 0x1ba419988dd12c6) (w 0x914160863900ae 0xd5a403c939131a 0xa641cd81f905d2 0xfd43c489e70ee6)) (q (w 0x91416086390dd2 0x15c2328939131a 0x1b4430c8e0c90ab 0x17fc35185a50a9a) (w 0x237c5ff868b0bf2 0x22cc35485d316e6 0x262c2328855076e 0x261c02b898f100e))) (q (q (w 0x11ba232c93913f6 0x1ebc32e861102f6 0x130c37a86f10e7e 0x193401180d50c3a) (w 0xa641cf839b0c92 0x1dcc5598ced155a 0x1e243c785f913ce 0xfd454a8acb0ec6)) (q (w 0x91416086390dd2 0xd7c22586a688df 0xa644f3878907ee 0x261c37485f103f2) (w 0x18764c782c10c72 0xa644f388111bf1 0x33d434d8d0903f2 0x1ba430e85f90bfe)))) (q (q (q (w 0xb0431c8057130e 0x187635481f1131e 0xfdc3248ded1bd1 0x28ac3c488110dba) (w 0x1ba43ac89e70eae 0x20746068d088cbb 0x7e42f885f90c92 0x187430c865d0532)) (q (w 0xecc45986a90ba6 0x7c4130846f076e 0x1f344c6824508ca 0x90c4c786390582) (w 0x24e446e898912c6 0x1ba44fd80570666 0x36606c894f130e 0xe042ff85650d4d))) (q (q (w 0xc8419383568487 0x18e41608be688cb 0x187604e8a1088df 0x197631f846715a5) (w 0xe7a3b1c2031a11 0x1f361228a13159e 0x370a387c6f10e1d 0xdc41bb88df0626)) (q (w 0xc4a403c05701b2 0x201c200840505c2 0x27b42e5480781b2 0x2926261887a90ab) (w 0x60637887250301 0x1bc60dd8a0b053d 0x14e2392c63d13e5 0x10a505c4070816)))))) (q (q (q (q (q (w 0x2240fc828f0562 0x2cc44074abd856a 0x14bc5a84acf8232 0x2e62297cb2d0b8e) (w 0x148e29785230a56 0x27fc53f8d770969 0x14be36b87ed0fc2 0x172c29585271515)) (q (w 0x35441e3452f8a5e 0x2b4e1e288b09517 0x271a56ac4c31389 0xd843794b2f8c6e) (w 0x25c04d81809663 0x18fc31c897e9693 0x154425f85b096a3 0x32ac42b4b718846))) (q (q (w 0x325a54ec043153a 0x18d44ce4b838c7e 0x30362a68c269733 0x260a63ac3250d45) (w 0x1b944e34c87965e 0x18d44bf4c978dc2 0x116c0284ce38c76 0x332c524886c88b7)) (q (w 0x12d2665c5c91493 0x27d442b87b90a52 0x5b45834ced9412 0x349630085f4960f) (w 0x3592699c63b10ad 0x2446994d518a36 0x145422b85669a67 0xaba22bc6a30d42)))) (q (q (q (w 0x221a6acc24f05ae 0x25d44c085850e4a 0x36ba392c96111b2 0x80c1584887821a) (w 0xb0454a4d8b85b6 0x35ee0098d7a9b93 0x375634583870d45 0x15c26edcd550f41)) (q (w 0x63a6efc7d70a4a 0x303a0c7c0150026 0x8a46034de994a6 0x28246ef8b909be3) (w 0x2c1a291c52313e6 0x26e46584b078b0e 0x1ba4372895a9963 0x254c37389a89bbf))) (q (q (w 0x130c4964ddf9bbe 0x164446287a09bf3 0x27d44f989ff0976 0xb045b245918f3a) (w 0x2d960ea8356918b 0x37ee46285ad1821 0x16b660885ad166d 0x2fce2618bf31821)) (q (w 0x21c2701c4671639 0x26a2705c87f0b0a 0xf144e34e0d9a5a 0x5b44ce4e1f917e) (w 0x28b45024e21917e 0x2c846324e259822 0x27fc6324b218b0e 0x38a60bd85229c4f))))) (q (q (q (q (w 0xfd2715c17b1721 0x28f43c4839f051a 0x1e82146c72d13aa 0x1c0453585910a9e) (w 0x28240b484bf0976 0x24d4466873319da 0x10c04e863f127e 0x1cce04e897e8b23)) (q (w 0x3422535c6911181 0xa546204ced8412 0x5ec1468a110522 0xa2c5084c418772) (w 0x28245f38c1d0e02 0x31060bd83b91882 0xfdc0fc835f06b5 0x1c240234e31853a))) (q (q (w 0x261408c8922808f 0x38ce0ba8ac28e13 0x88e37582230de5 0x2134541847f0ae5) (w 0x25fa71ac583167e 0x5b42914e378582 0x37d271cc99f1182 0x12e405f4df5830e)) (q (w 0x3c00a80169c77 0x38f62ca88c0802f 0x6a271fc17b1231 0x7645b24e418106) (w 0xcec19e8dac96cb 0x1e241a287529c87 0x47638f811c8ea7 0xcda38fc4c31289)))) (q (q (q (w 0x1cb44ea8a3d0f12 0xdcc17e8d42866f 0x391e21f89f09c8b 0x1b1a620c6e31881) (w 0x1b9c6e44e498632 0x1a4c17889da9b93 0x15cc30585709c97 0xe1c34386a28c17)) (q (w 0x393e02e86f49c9b 0x39464be861b12fd 0x3042729c9d30351 0x20446184e55945a) (w 0x395e1e988de9863 0x1c4a52fca5f1325 0x22ca1f1c3e507c6 0x543f74a6b94d6))) (q (q (w 0x266a72cc013001e 0x6a272dc9c30b0a 0x2f272ec3e704fe 0x2f9459b4e5f84fa) (w 0x1db41b74be58842 0x398634386a08edb 0x15d25bcc24516f1 0x1b12236c17908da)) (q (w 0x9c46bd4e639486 0x5434987ea9ccb 0x399e624800f0026 0x24b2734c16b0371) (w 0x2194233816d11ee 0x1f62735c92b1152 0x5b447b4e279c4e 0x2747344e6d88ce))))))) (q (q (q (q (q (q (w 0x39a64a1897d117a 0x24ec4ba809d1b05 0x161c5148c649cdf 0x39ce6328e6e9ce3) (w 0x39d64a28245137d 0x280a73bca111291 0x25dc4398d2d0126 0x389e7138b5c9cf3)) (q (w 0x39ee0f681f105c9 0x24da73ecdad12f9 0x27464d4e7f813a 0x3a0e2ca8d9a9d03) (w 0x263c4c988b312e6 0x21b2742c105024e 0x2e02743c97f0586 0x3a260e088b702d6))) (q (q (w 0x1c047378d83199d 0x22aa737ca09109a 0x30426c1cd831ce6 0x5ac42e4e738b2a) (w 0x3a2e64e82c310ce 0x370a746ce8910e5 0x36442914dc3879a 0x41459445239c52)) (q (w 0x4c00788e29d1f 0x26d472c4e91802a 0x221c2618b249cb3 0x130c0b58b26964b) (w 0x227c448888b013a 0x26647484b279102 0x3a4e1ba89049d23 0x260a00bc877002d)))) (q (q (q (w 0x2e0a74ac8b10b2a 0x165445f4e97821a 0x154c4c94e99938e 0xb7c72c4e9b9146) (w 0x8d45f88c2c9d3b 0x39cc44f4e9f8452 0x70c6664e739102 0x180467b4ea185c2)) (q (w 0xddc0f68e9e9d47 0x3a9672889829d3f 0x1b2a753c4651a11 0x502754c9831ca2) (w 0x5ac07883590e5a 0x119c358895881e3 0xa7c10b82008283 0x14740814eab8536))) (q (q (w 0x2b5a28ec1a7035a 0x2602582c585160a 0x1acc4e24ead8d66 0x172c3488ead0986) (w 0x3ac616f8a489d5f 0x25404c81731c09 0x25fc42b8b91099a 0x258446c897916a2)) (q (w 0x3abc74b8937021a 0x1a447564e978b96 0x3ab45a889ee9d5b 0x1fb44ff87e1110e) (w 0x211a74bce971d5b 0xb7c1fe4eaf9556 0x3ab42e34eb38386 0x2c944c14e979d2e))))) (q (q (q (q (w 0x3a5e74b8ead938e 0x24dc3f689ff110d 0x3ad62c28e290b8e 0x3ad44ba8b251339) (w 0xf647484eb58dae 0x38a44a24eb787ba 0x3a5c75a4eb9933a 0xd5c6478c009d6b)) (q (w 0x2de41cf82e90762 0x396c51e8757048a 0x5ec358872d0e62 0x26844e48e2915ae) (w 0x1a441bd8eb51292 0x323e0868e970dae 0x2c1649b8b0512e9 0x3ad66498a4910a9))) (q (q (w 0x271275dc3e11221 0x2c962a98981164a 0x154c64786910d52 0x1a4435a8b24991f) (w 0x2e0c5824b25991e 0x4342a98e971d5a 0x326c5c84c8f964a 0x3ad475d8e979706)) (q (w 0x4342a98c8f16a2 0x2b5a647c37b164a 0x323a75ecc0f14a6 0x1aec6474ebf8d6a) (w 0x154c3928eac9d83 0x2c94760810d1706 0x1c9664786af1d7e 0xffa592c1ed19d9)))) (q (q (q (w 0x280c69182b50ea2 0x263c04e861b0986 0x264c49c8973131a 0x6ec74081b68ea3) (w 0x13441618a02991f 0x1f8418e4ced811e 0x25cc2c2861d13aa 0xc764c289931272)) (q (w 0x6ba691c5851b35 0x3a061ee83ff04f6 0x39dc4d04ead838e 0x3ace1ee8eb29cef) (w 0x19b433b849d1709 0x1a842f58678893b 0x2a941ee8c288cef 0xa1c5d28c93038e))) (q (q (w 0x150c34c85ee9853 0x14fc2f68cf69d7f 0x369c33b866b1d7e 0x17da335c49d06b2) (w 0x20c41aa8ebf8a7e 0x19d43378b850d42 0xc7424ec49d0cd6 0xc761bd87250d66)) (q (w 0x19ae4a4817b1341 0x34a2337c50b0e25 0x3acc0e1840107b2 0x23ec3378e909063) (w 0x2d5e0e18b568cdf 0x219a4f6c08913d9 0x6dc047887102f6 0x4ac0ed4d298376)))))) (q (q (q (q (q (w 0x1ad418e41db8252 0x142c6ec898e863b 0x3b064c98939130a 0x238c46d8d230fdd) (w 0xf6468f4ec3948a 0x7c45d282e5038e 0x13342aa875e9d8b 0x20cc582850b0992)) (q (w 0x25d44bc898312fe 0x1954283475f926e 0x1cb41df80cb14ce 0x25b447889b3117e) (w 0x271c4ce89c5128a 0x1d7c04e8d9b1b06 0x1d7e5a88ab11d2e 0x29246148ec50cdd))) (q (q (w 0x3b0c02a875f1062 0xc7409b828716a2 0x35a40fc837b1556 0x1c9430186b71d82) (w 0x1d42337c37b1b4e 0x274378475186f6 0x233c46d87f1048a 0x30a4009475f9942)) (q (w 0x22c2419c2871d8a 0x25fc74a8c9b0efa 0x36b4467c9371306 0x3a0c45e4b059cfa) (w 0x30a64e1897d137e 0x15f425c81651669 0x27b42e34d838936 0x1ec6c1857f1602)))) (q (q (q (w 0x153429e8c1308ee 0x179c68f832d170a 0x252223bc10503e2 0xa7c73a82450fa6) (w 0x6ec3988aad0eae 0x30b42fc88cf013a 0x2c1415a8c2908ee 0x14c3af88331062)) (q (w 0x32843a88d691782 0x174c0fc837b1556 0x4146d3803b0d7a 0x16540b5877c88ef) (w 0xec33784768a7b 0xc7439281371b4e 0x70c7624477820a 0x262449c80cb1166))) (q (q (w 0xa1c4c988dd12c6 0x2ec0e18cd88cdf 0x18543098ec500f6 0x2aac2fb81e91826) (w 0x14fc35b8b8506f6 0xdec143866f0256 0xdec337475f970a 0x2e143af85d31d7e)) (q (w 0xc841928c01122e 0xba40728355045a 0xc74392813708ee 0x1d7e1ee8bc888ef) (w 0x152c22b851b0615 0x3a406f80ed1d02 0x30b4757822d0bda 0xd645d28ec5038e))))) (q (q (q (q (w 0x152a3bec37b06b6 0x17b4337855b1646 0xbec6978917170a 0xba41ad8321064a) (w 0x22ca337c37b06b2 0x258c4c489390196 0x3b42a5899311ba 0x3abc11685ed1d66)) (q (w 0xa1c3be866f185a 0xdec1ac82e906b6 0xdec6978c2c8cdf 0x2604262887c9067) (w 0x245c05d849a919f 0x7c419085e71802 0x304c1168a7900f6 0x1524076857b0aee))) (q (q (w 0x1af41bd83590a96 0x1df410885ed0ea2 0x2aac1ad866f1066 0x267203dc28706f6) (w 0x3a5205dc9451422 0x15de2e385cb0986 0x1ea2bdc09d170d 0xc74392813708ee)) (q (w 0x13342aa87a088ef 0xddc592466f8992 0x11de18e84770d7b 0x25cc04e84c310a9) (w 0x357c6794751931e 0x5b44ba48559a8e 0x6ec0db809d1162 0x2ac42e387ed13fe)))) (q (q (q (w 0x21546d388310d76 0x3ad43a8812b0252 0x27b61bd8aab020a 0xad44378bf7131d) (w 0xc0442a8cf3182e 0x35ac1ad85f90bda 0xdec555883306b2 0xa1c4f686b9155e)) (q (w 0x351c6af813893db 0x29641f883fe94f3 0x172c0e387ed079e 0xa1c6498a49174a) (w 0x2aac53c43f196a2 0xd641ad81f907e2 0xc7439289ec87e3 0x7b46b849ed88ee))) (q (q (w 0x27b618e89ed1603 0x33f44c28d23131d 0x17b45df4b239326 0x351c0098da70d1a) (w 0xdec3518cf71556 0x71c0c381ae970f 0xb7c13d851b0a3e 0xf34679830b122e)) (q (w 0x4a47618b8703e2 0x41435d8b23182a 0x9ee1bd854d0d46 0x35945d2851f1d59) (w 0x35ac42a83ab1aa2 0x2aac351827b06b2 0x9ee2a6828706f6 0x27b423b831d026e)))))))))) (q (q (q (q (w 0xc764f68c0d0e4a 0x130c4ba8b071161 0x5ec4ba43ab940e 0x6ec0db809d1cfe) (w 0x29643a38eaa88ef 0x172c23587ed0dea 0x91404e84c30af6 0x26344b981070212)) (q (w 0x258c4c787511272 0x1aa418e474791ba 0x172c35683aa8ea3 0x323c4ea87e10b8e) (w 0xdec0828eb51d76 0x34fc27d43ab863a 0x71a2e5c0ed0ce6 0x300448b8aa705be))) (q (q (w 0x211c36780e901be 0x17b45ff86a1045a 0x172c2a2854b1826 0xd6c1ac8b250d5a) (w 0x1aac3a385cb9556 0xc7439281370666 0xdec1d58b510ea2 0x1de415a87048757)) (q (w 0x26145bc8c01048a 0x172c49c8313131a 0xba459286ad0d56 0xc4e1ad81f906b2) (w 0x2efc15a8dad19f9 0x4140fc85ed1802 0x1ab41898d090d9e 0x33dc351868b0d12)))) (q (q (w 0x1aac55781370a9a 0x1c941d5837b050e 0xc743578751063a 0xc7665b877a8627) (w 0x220417e859501e1 0x245c16f81c3110a 0xf6444240f19802 0x3c429e88811d66)) (q (w 0x227444f8ced10b6 0x3c6189888b1146 0x21ec1df808f0f99 0x25144df8c9d117e) (w 0x3ab938e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3874194599633979097127),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,810742502202146832),(22,127242025229758921382625287),(23,515043509127709532471063355532),(24,109962371203209),(27,101167351849095),(31,118761685573767),(33,11677712430),(35,35810715500424501440314468410134650400990786887694),(43,117660227911766),(61,2810223320417436363900342564835673742234009647),(79,1582191371073917348503010435743750),(83,11678122127),(84,117659959230615),(93,1288149352678555662),(101,309515236545801054768156917789),(108,117660630597718),(109,127242468005662085500534803),(120,23021360647039709268800249130426778027889607295023),(122,133605159788725),(142,118477903405421912725274630),(152,13577366650333038239821),(153,12618090910408166268998),(156,869297544769175725),(160,8965982360984378499136),(190,10588926520659726909454),(191,11585037196439035723823),(192,1825580289944514897476308764278790),(199,68916815309192502525001883),(200,119859250954395),(201,3383607),(205,12765628834750780792891),(206,14351864157160289263626),(218,38689205310393581171818510),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,1022435325195247754),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(251,23757471843),(255,1324083581899038726),(256,1324087979945549830),(265,819750800968704134),(273,16616688727486171559200521059907477510),(278,1089973376486105234),(279,1017922379652120710),(281,62871485144761566481203340),(283,124257230577833),(289,13490380953),(292,13614273640482575417424),(293,10994736874783114616842),(294,10994736881380184383498),(302,1053937981860438154),(303,1053944578930204810),(309,25942769225122153660684405521167855167062856146970),(317,2810223320417456646309946216267405259631673391),(326,710616272271505897254296084506),(360,2271877479334687806636249575604240),(379,4317051569788667977746),(387,1089973376620331187),(388,1089971177462849682),(389,1135041812513849524),(393,58337422881250920301453337),(395,7160225445171308266888208558186510),(398,95207631224138203197538333),(411,710616272566653802433648975898),(415,106115490029728),(438,247605237042488134778759692312),(459,2028404386283927211470834052063238),(469,623992508823170550490055704623),(497,9334903783892463099962),(504,2152276473444617995133198665624935053918928943),(508,8412584596255769239727),(521,14794739153262386675778),(523,9298249009618260467913),(530,37782510941183410327478320),(532,6937391257021265415811213686325320),(533,1468220762355195910),(537,1765436345381347334),(541,12765570287955625001019),(547,4169450606599229603919),(549,127558517203158),(550,128107534688406),(551,109412682498185),(555,1098999819476074648),(557,1049431081818857606),(562,103916131229862),(564,2596388618048186549767876729454651),(566,12765628835850292445195),(567,37783285803516996465680431),(568,12175328513094859710474),(569,12175328519691929477130),(571,10552519497141520293910),(580,11693407055853687609674535034093227788670758895650),(590,1094492919904534711),(596,6775131977774200404179329579827272),(619,1712272),(620,70729023428980979902275750),(627,12470404365078758055954),(628,12470512451469814947858),(632,1094495120471548054),(636,8043744303020015943879),(643,114852675792886372848328764),(645,4612122917624391098390),(646,119861331779735),(651,1135041812513890484),(654,465519862336850895076083253388),(657,3772914462261152685765154034114647),(663,2596443092245802865909475211599886),(670,37783101309056310470631453),(675,118211795673241),(684,247614909629780805311978291224),(686,118211795427475),(689,125358889861273),(694,1288081174165667865),(699,871585955739504109045590769752),(700,133055739748507),(701,4169401058206027431983),(712,30908080358218646383494999406755135517),(717,7674638247921580048399),(718,1026942225773822109),(719,517250467903352411580239141657872133750833),(721,11142630618130907742222),(722,1139536064882999453),(723,114852675792886373922201692),(725,138553297944732),(726,4169450606599229636687),(728,316948316947800696835816341526),(742,309519165923789313520106602544),(744,23757406307),(745,16242262243),(747,11806479192865622130736),(755,138554371817644),(765,14351864159359312551942),(766,197919140020264),(773,470969905499491962500187657180306317983750),(782,1288079526509109295),(789,2271899778577775211286597128749090),(790,2515288693821595332952751874785324),(792,134702658117778),(793,130307833110700),(813,1950162551090716728),(814,109411771653779054783848495),(817,111829992268435379385491543),(821,1135026965348057115),(823,1010193227901060130431339872281),(825,134704335896755),(827,9003105598140782624935),(832,1675403390463148084),(833,921139219441961295988102955058),(834,139104530268344),(839,95667175825457),(843,1751965683640090678),(862,1089977225179488425),(865,316948317316762585062955171887),(877,911162559152462536124947824688),(878,1909596618669015134),(885,14351864145614343323654),(886,15237506060223909543978),(887,14499438098204019736582),(888,33248928238980434481037326),(889,14315123789751604543522),(890,14942159955973048975366),(891,15089733908562725388294),(892,15089887040847405711394),(893,1878104952422088730),(894,3449143),(895,3023169),(896,3514655),(897,3547451),(899,14499591230488700059682),(900,981902378725490711),(901,3350793),(902,3219725),(903,9924645567924050935814),(904,3350797),(905,837768498281513018),(906,3481873),(907,3514641),(908,3547409),(909,14647165183078376472610),(910,66499000473371151367766155),(911,837722862441324602),(912,3449113),(913,3547417),(915,3416349),(916,2413889023389824555842962287247414),(917,3023135),(921,7516577807),(922,38689980168227969285963793),(923,14794739135668052885538),(924,14499591248083033849922),(925,170160958019091196719033749803947413430319),(926,1765476482522202166),(927,1819519678050648118),(928,139104530137272),(929,3186983),(932,3186987),(933,3219755),(937,794793474822879092290225365006),(939,3481903),(941,2596428236965589632691370880974862),(943,8412584596254762442891),(944,282280554095039643588122443794),(945,73146875104243433854066857),(946,2629943),(947,3121439),(949,3547447),(950,247607352773352924822072737816),(952,3350841),(953,3383611),(954,1010270902270508675781376770098),(958,41875590688250010667773433683364724880),(961,124257096294505),(962,3350845),(963,80273610948675),(969,3547457),(970,14942159963120948363279),(971,53199119357155448965939336),(972,1837534076560130102),(973,14647165200672710262850),(974,1945625415687979102),(975,14942313105852063088706),(976,15052993570294320398402),(977,3187015),(980,3219811),(981,127557845295161),(982,3219787),(985,3023183),(987,3481935),(988,3514703),(991,3187027),(993,503638508470532683601980978314540155732002),(994,3383639),(995,3449175),(996,3514711),(998,32340979549718945017839630),(999,2842945),(1000,2842911),(1001,111225787599529900205940815),(1003,3514715),(1005,2515266406971510306941989988876316),(1007,80273610948709),(1010,63145348290971402350547985950191345693),(1012,316945899096161463729109155910),(1013,1089951383434608754),(1015,80273610948720),(1016,1053922586415644778),(1018,101167352119471),(1019,106115422724249),(1023,7896075754493575372886),(1024,3416427),(1025,3481963),(1027,9335016373882610393174),(1031,157236001693722),(1035,103915594293390),(1036,34155733486843123370377230),(1039,3383667),(1040,3416435),(1041,3449203),(1046,13761568335255637671942),(1048,4624867290104531573915252033724550),(1049,9298249011815740006550),(1050,4612217503663067455576),(1051,4612217503663067455568),(1052,2596440616365502902692094660919366),(1053,2842959),(1054,111225898279992691517825041),(1055,15570763893),(1056,202866002714646),(1058,316950433269001833483577524284),(1059,1026919683100868776),(1062,38689980154718820678467664),(1063,11806492703664504242205),(1064,316950433342874386968502583388),(1065,1891582220159533150),(1067,4722897968105122873358),(1068,316950433342860874519413391408),(1072,896301837887633367096686501915),(1073,11806492736650255753272),(1090,810742502202212376),(1091,10551960996360894144537),(1107,118761551495349),(1122,7464243680950084947614544307953711),(1123,279807698323468965197577060369),(1125,819735405792378934),(1127,1089950282312065105),(1129,864771402066083904),(1131,316946806270231592609046298672),(1133,80273610948686),(1135,963869287847886934),(1137,981864992377716826),(1139,80273610948704),(1141,309517352055417516911346532366),(1143,101167351906343),(1145,1288079527045947421),(1147,508950193568432145),(1149,1135006073687965820),(1151,15643401989337891323998),(1154,139102717935797),(1156,123616834470152191827386402),(1158,157236001693710),(1159,7464530907220593582497019481407596),(1160,869298094524833937),(1161,1044960472574132436),(1163,106115490046112),(1253,783705507583754289),(1254,13429788191944845393964),(1255,864786795630829615),(1256,12322934001327489499206),(1257,125359158403281),(1258,3383583),(1259,2629919),(1260,176477924704278),(1261,316948317427443049505212481562),(1262,1292603466162077744),(1263,1589841041568497712),(1264,38689094508318756312367118),(1265,102261024579611),(1266,133606435258566),(1267,3383599),(1268,1585337444088873040),(1269,2892063),(1271,1860057022767939678),(1272,35365286459720864111280180),(1273,38689980154718820678467672),(1274,38689980154718820678434896),(1275,11843305117671976419342),(1276,100615380738099),(1277,95),(1278,37783285803524145908793424),(1279,3547423),(1280,1058448728514674830),(1281,309519165923712734181814820878),(1282,11806492730053185962031),(1283,981870488190722141),(1284,1927611017178497118),(1285,12618104422856248549398),(1286,702623118883528763),(1287,12987016787982040104977),(1288,157236270161934),(1289,11142315338119512449038),(1290,4058639521273291685902),(1291,166582320054286),(1292,1288082823433101326),(1293,2629947),(1294,37782510824073876493189162),(1295,127558516924591),(1296,127557778735257),(1297,38689094508320955335622670),(1298,3121505),(1299,963850593868234838),(1300,10589007612394208985168),(1301,3514721),(1302,2892097),(1303,37782510941179012280967216),(1304,2231297813310500709274872139038734),(1305,3121473),(1306,707150362641645626),(1307,3383643),(1308,2892123),(1309,232760536037143348928926007322),(1310,3416379),(1311,2580767),(1312,16913006721),(1313,3121499),(1314,1134987379708313724),(1315,145657470096019569166547312004427082432546),(1316,9664471121),(1317,1094495120471548102),(1318,11843305117671976386574),(1319,2810167),(1320,10588962553855329222678),(1321,2810143),(1322,2547999),(1323,106115020226720),(1324,3547439),(1325,869298093920985248),(1326,1139516820342284448),(1327,1135024766056366199),(1328,100617260753046),(1329,11585073225236054728730),(1330,129662016957052695708631120),(1331,3416445),(1332,134154848501913),(1333,1089988768037789724),(1334,14315123807345938333762),(1335,12885811264),(1336,13023896738389387722766),(1337,13023896738389387689998),(1338,29319919527920163474604080),(1339,986407080079573139),(1340,564558995484840857727816499345),(1341,1089988770453708864),(1342,316945897915443724627797655566),(1343,3383631),(1344,2892111),(1345,3416411),(1346,2744607),(1347,4058644027621698125841),(1348,133605159870645),(1349,2515266397298923014271456770277404),(1350,33853981656288183128866830),(1351,127556637876399),(1352,100617059385486),(1353,1134992872366907451),(1354,38689980154717169464606768),(1355,37783285790006197583478813),(1356,8929061886975671803965),(1357,9298212941231439749181),(1358,58034859384965481108078614),(1359,66196252509633430609363084),(1360,119857237196827),(1361,842269899086766219),(1362,33248928243486782887477262),(1363,9334975834338937225364),(1364,8633913992245169733770),(1365,1876152),(1366,3481969),(1367,15704899695),(1368,138553096110173),(1369,3383659),(1370,94905289007684416478355482),(1371,11806492703664302841873),(1372,316945897915425710229288173582),(1373,3023211),(1374,51680335159311),(1375,1445688469694595101),(1376,38688024574646132826062874),(1377,2028448957264014187361744988487686),(1378,2028404384168011861222355525255174),(1379,91277958146518317667762190),(1380,977373487780929670),(1381,316945897915443724627797688334),(1382,1585320401054597185),(1383,4353823445353052389402),(1384,38688024574646132289126426),(1385,702630266581557309),(1386,1089933788496666703),(1387,157236270161942),(1388,96723363020950448678305840),(1389,14020088508102268911676),(1390,13577366650333239574576),(1391,7084252354570109820987),(1392,1026942225639637192),(1393,874050954341932649719884644432),(1394,864790646137094288),(1395,100615380688935),(1396,9298249011818089087188),(1397,14497022057),(1398,118759605280937),(1399,15680227917992938782762),(1400,16616688732438838669006218255830958086),(1401,58337054090517623562469515),(1402,1135040162575352020),(1403,1049464071731683532),(1404,1094477526070509718),(1405,106115221528736),(1406,138551351058529),(1407,119311374540934),(1408,138554707026089),(1409,869290945081884715),(1410,41875428411632950787567273911978868758),(1411,38689205319406831901319190),(1412,123617277192009961460531234),(1413,316948317427443067099546271770),(1414,38689980141205272815878223),(1415,1026942225639629000),(1416,2028466290842674116885172300431366),(1417,35666780058361375647744014),(1418,1441220604597829661),(1419,316950432973840415854866948125),(1420,13356005721448725102666),(1421,16617114724944771795730637837180223498),(1422,12765709902292852490266),(1423,869298094524833945),(1424,3948040130970779885582),(1426,1089973376754573481),(1427,3772914469515371686239582357413912),(1428,1288081174434127894),(1429,1288082825849298958),(1430,38689205310399632647012378),(1431,138546787508303),(1432,960671696029278924051612762146),(1433,411082369282022930969196582327099987378199),(1434,4722803380417380696086),(1435,13577312604388730871887),(1436,61057026490673648194666635),(1437,289712427268365146958739079202),(1438,11437512798288466075698),(1439,1873567821650051166),(1440,316950433342847358222973206557),(1441,517250467903342506548398626695164291776578),(1442,869297544769020057),(1443,15200693646216236204092),(1444,1825612478804273427330400673480719),(1445,15200693630821596889168),(1446,106114683740217),(1447,316948317427443048954852622362),(1448,909359),(1449,316948317427443047305920790550),(1450,118761685926023),(1451,106114483200145),(1452,309519166034501296561142063152),(1453,101252260268175301307859024),(1454,12765709907790410670109),(1455,15975411822828426936342),(1456,194070110748686),(1457,38689205319407381120237582),(1458,828762946549137542),(1459,1103488023927365792),(1460,128453091209504457738551344),(1461,824256049930616982),(1462,950360688727310483),(1463,15168372905),(1464,38689980096166526957723670),(1465,15168102569),(1466,127558517178568),(1467,106115154362518),(1468,11585037213481465954351),(1469,1558296054712582203),(1470,1089990971155439762),(1471,2596420805395976125841492339671057),(1472,157235464585233),(1473,4722897959308023422998),(1474,134154915684535),(1476,12654997923100174729266),(1477,292187098310480871580942860313),(1478,14496899225),(1479,118211594346631),(1480,4722897968105122906134),(1481,106113609998385),(1482,17780452848009533727295386665674227718),(1483,1950129011758170168),(1484,119854217388122),(1485,940873120095320660024565923891),(1486,118761685827607),(1487,792729753094414482),(1488,31737992492042912719716392),(1489,269902967976462551764787347462),(1490,7121271970452110311568),(1491,100067437764751),(1492,193140409413007300944476585990),(1493,118761685434451),(1494,14497022069),(1495,14496473145),(1496,316946806270213578210536783920),(1497,316948317648898581472310181970),(1498,1558314196654506013),(1499,869298094457725081),(1500,1765458337761648646),(1501,118761684885575),(1502,856719797112265680849350508615),(1503,8929206035155875692742),(1504,15168364745),(1505,100949364644907249755070534),(1506,556757449782777159774275282973507859963922),(1507,1441220604597854256),(1509,55501962291568291390370549320192196678),(1510,6694002338150520328914122431856711),(1511,31737992437986521172475938),(1512,163421989308510949497330810886),(1513,15168250022),(1514,238054401622042),(1515,29319808829428677921341469),(1516,106390195055573523063570461),(1517,7674566190327676338225),(1518,118761685434503),(1519,38689205319407381120237590),(1520,1855553419583356976),(1521,15571107911),(1522,111229513841833338821271623),(1523,37783285790006197583568944),(1524,12322934001327489499150),(1525,1089990971088363721),(1526,118761684885527),(1527,13651694112460170485810),(1528,1094477526137757862),(1529,316946806270213587558197747760),(1530,14497013929),(1531,2596428236965589709277856065257489),(1532,9298249011818089087177),(1533,2150183021712667094620374800023562),(1534,309516747813895667779646275624),(1535,139103791669429),(1536,106115490046128),(1537,13023977845517972111420),(1538,37782916796577929243353117),(1539,1044959370579132584),(1540,8929061901822569136274),(1541,14430052502),(1543,12618090910408166268950),(1544,1585329197751697487),(1545,125358889951436),(1546,118761685704839),(1547,968382784086392978),(1548,35666779918749237107695630),(1549,316948317538195591884821954639),(1550,316948317427443049505212416026),(1551,106114684551321),(1552,127557845917849),(1553,1135041812513849533),(1554,222108395831336),(1555,14497095849),(1557,8597155634078012596374),(1559,104575551798932480008347677),(1560,124527956179568035738812464),(1561,972895730300936330),(1562,124256626532487),(1563,128655075172406),(1564,37783101309046965024546833),(1565,15089733922307694616582),(1566,14020966716625669070901),(1567,117269494144196338226946082),(1568,37783285717946954278199343),(1569,14942272563556993163270),(1570,11806492703664504217625),(1571,122105197422654854925770786),(1572,819754099772031030),(1573,12214722614),(1574,792729752825897095),(1575,981904030141407378),(1576,1855536378696826945),(1577,262466865186225991416331493382),(1578,127558516859049),(1579,869295895300276381),(1580,1927605519083380801),(1581,7121294492848293650486),(1582,70427603630808318149271692),(1583,100062068351030),(1584,96768768688297),(1585,7121294495598012334134),(1586,157236269916174),(1587,8006855301971831169081),(1588,13355929156955920621615),(1589,98416425255046),(1590,16616688737389691836617105506075492358),(1591,70730278001252019729547402),(1592,101167352111254),(1593,788210208669253766),(1594,118759605313715),(1595,1053944573828915243),(1596,124259243704455),(1597,7895855044022946676817),(1598,1026938926769209543),(1599,309519165923789295375412863002),(1600,916111296663022624077387358263),(1601,15385116046009188368434),(1602,93696104969681552993083430),(1603,16912449647),(1604,91277958020411480787435537),(1605,15167774855),(1606,972895729025728659),(1607,10552375365460770021398),(1608,11585118260682304167978),(1609,9664061455),(1610,111225898279992691517685777),(1611,16912490593),(1612,1540279456911474743),(1613,102265051004955),(1614,102265051283483),(1615,981902378725728346),(1616,15704383535),(1617,111225787599531549741875280),(1618,517286689427102108695301729244003095109658),(1619,864753256096997423),(1620,73146875099735434166681735),(1621,105557411618831),(1622,1058442130840731787),(1623,8929021365024385925136),(1624,1089970077414260850),(1625,8412584591307564245134),(1626,68915892971992665942253714),(1628,8412526042313250930856),(1629,56826413423925238221193362),(1630,864790096045736000),(1631,8043645166094993940544),(1632,124259176595590),(1633,133606435258534),(1634,101716571013289),(1635,15167963207),(1636,6862977020473640075402),(1637,12987156416613120196700),(1638,106114684625056),(1639,837755298839748666),(1640,34458075653716626754568226),(1641,100949253964441708053258310),(1642,6774904218568226979117276391194638),(1643,968374537145409671),(1645,56826413423925238221193367),(1646,869297544769216672),(1647,7969961829223346929810),(1648,15570788518),(1649,909419),(1650,111225898279992691584794671),(1651,1053944579802652841),(1652,1139516821147680944),(1653,104576031423286146071388186),(1654,37783101309056310470631441),(1655,8744810635517526139046),(1656,15168037033),(1657,869297544702066861),(1658,9335151509361906786461),(1659,127557845917879),(1660,869295345208991904),(1661,9298212923638247186507),(1663,1103483076057931942),(1664,1053925882802675799),(1665,1089954680358510679),(1666,1139516820946280621),(1667,96768768655499),(1668,8929061902373466046630),(1669,2393609089062083725809225067544598),(1670,2711851),(1671,100059182391311),(1672,65288783476248604570755208),(1673,7527086821577518686344),(1674,119311374590104),(1675,133055538454729),(1676,1425454),(1677,1441205211435073592),(1678,35667370399228623831367745),(1679,869298094457921712),(1680,96768767614991),(1682,13288939686),(1683,109412398870109605912657962),(1684,86446239720610825192726550),(1685,16242204843),(1686,79172421288017),(1688,101167352135855),(1689,38689980141206371521708049),(1690,129666223359703027364331542),(1691,109411845440759198718222378),(1692,981870491076845706),(1693,792729752825946256),(1694,1049431082355728518),(1696,68915893012529460567990440),(1697,968375087236792473),(1698,124806650757288),(1699,8412557571359201657000),(1700,869297544769167533),(1701,1135041812513841332),(1702,1089950282312196177),(1703,100059182145551),(1704,9298262516566905512115),(1705,106115489980585),(1706,15089733908563463725062),(1707,123615100178949695544115210),(1708,842269349196734606),(1709,106692315775975040330727453),(1710,106692426456437832179646511),(1711,68915893003520062491336849),(1712,6936818042713054355603),(1713,153824247165813226898073070772647151149090),(1714,9298262511619103187123),(1715,824254950485901447),(1716,968375087236792467),(1717,8412557571909225906326),(1718,1135040162575089844),(1719,1135040159353831593),(1721,93696104969681552993083414),(1722,124806986391724),(1723,10552073590200406171662),(1724,1053941280395296874),(1725,1026919682631098536),(1726,98967590600782),(1727,828762948898177171),(1728,119857236893723),(1730,119853948862539),(1731,3948017612972643278870),(1732,96768768655403),(1733,824254950418817166),(1734,117659959230487),(1735,98967590600800),(1736,837755298705260571),(1737,963872585039691799),(1738,33248817612562486891200526),(1739,1139516820946329760),(1740,3948013091778749390865),(1741,34155733495852521648152598),(1742,11437512798288466075686),(1743,10551960980966120595481),(1744,11806492730053185994799),(1745,11806492703664571342873),(1746,197919140020263),(1747,106115154460838),(1748,968367938397724810),(1749,6442835983),(1750,3468343696619391467542),(1751,1288081175776452630),(1752,157235464757270),(1753,16912490592),(1754,5111707026057354508643886771110033),(1755,911232676960680649056250601512),(1756,15704383584),(1757,133055269232695),(1758,1876184),(1759,109412398870107956040917039),(1760,869298093920878737),(1761,869297544030847121),(1762,117655194132566),(1763,529876120099946283450792910865),(1764,35667481138239859432325167),(1765,10551960998558575222801),(1766,122408351372412926619615298),(1767,1010193227901060127682560852034),(1768,2373324208112046637570628149190690),(1769,6126025545815589565057008316809254),(1770,139102717911193),(1771,123315045737123898500644930),(1772,963832449174519889),(1773,2028448957264014187361745726824454),(1774,11843327642267988451354),(1775,1572993),(1776,7895990152011029422129),(1777,963817603619758127),(1778,6863017558368784269427),(1779,27112915043),(1780,10588949062300115591190),(1781,411079378153810380064225570703699037454370),(1782,911230259109068443048087396425),(1783,1324083581899038743),(1784,8560307163784455504039),(1785,124259176595607),(1786,7896048723000072126550),(1787,117653515919375),(1788,819708463931842614),(1789,2596428236965737283229345626202159),(1790,227057742037102),(1791,124259176595599),(1792,37783285803524145506140202),(1793,104576695564622343550132250),(1794,20771215915288153484462596383238602758),(1795,212947450041573385342862573574),(1796,63142670713340669229180433065040420950),(1797,9298140877039728304144),(1798,9664462929),(1799,37783285789990254262239274),(1800,117570950840342601661538314),(1801,4624926708808270439995814125355144),(1802,96768768655375),(1803,106115020071065),(1804,1855545175393927247),(1805,20771215915288153484462606280588328994),(1806,9298262498974652268700),(1807,1134992875521056829),(1808,119857237327899),(1809,4340940786707494975976953850429526),(1810,316946805790544188548804182063),(1811,4612167953620597448718),(1812,316945899096188491924748558395),(1813,38689980154717171209429014),(1814,11437733491712637460530),(1815,10884029392041627942946),(1816,53175245572228331540166958254238588942),(1817,16617195854582279560451134473835200518),(1818,316948317427456578997939970074),(1819,42885315960879),(1820,40213568824063283309111996073789587543),(1821,5903611203607747166289),(1822,8928926761944420720733),(1823,837769592356388891),(1824,66498483964537087903039633),(1825,35969011477236785678254127),(1826,1094492919233421465),(1827,289712427452832603640900894772),(1828,114852675792881972318511157),(1829,316947410733078338533331492890),(1830,133605159772313),(1831,122406174399872410482499590),(1832,128651249950798),(1833,564566249851307184059699069068),(1834,1445717609303212111),(1835,64684505060910222651138134),(1836,98967590600816),(1837,9298212975316300472413),(1838,41875144472763757057525538908229812372),(1839,71635238106271946609098888),(1840,133606233538741),(1841,12802616916633994494044),(1842,1026919682966642856),(1843,73148424621736776397291639),(1844,86446830016427781773836335),(1845,70728875764939349811650614),(1846,4169446095851568209937),(1847,296757131670333185921195713909421800546318),(1848,38689205319406831364448270),(1849,106391228194854234101506072),(1850,1053944574902657067),(1851,10552672637127211581454),(1852,356564514415498574931662602287),(1853,99517682008208),(1855,102258474082319),(1858,5111620353328351744769289695707183),(1859,79170072092719),(1860,708160039082574618359302152209),(1861,6862891436129948917787),(1862,708160039082574644748722233403),(1863,1288112512864575517),(1864,981883686357368922),(1865,139102717927605),(1867,460560847444024400905410830358),(1868,1134992875521319005),(1869,9298122867041077305433),(1870,7121253957702868148336),(1871,9298028310694316089513),(1872,106114214764689),(1873,118760209309865),(1874,138554169466958),(1875,8929075414271926919334),(1876,114857251076315608934629436),(1879,828761299496566952),(1880,869292046472192081),(1881,869295894763380881),(1883,8043649714780571410522),(1884,4422025845980437107672699418411095),(1885,1139516820946133137),(1886,4243161012903638163478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac0478b61141d 0x172e4a188bd10f2 0x231c433853d10b9 0x29c450746cf8c36) (w 0x252443f8245011e 0x7141d585cb0d9e 0x2c7c6008917056a 0x385c1ee8e588757)) (q (w 0x22fc18e8ab48b97 0x25144df85cb193a 0xf746bc431d938e 0x27fc74745cb9c2e) (w 0x171c17487ed06b2 0x172c45e85950196 0x270c4b588ed135e 0x7546d345cb9286))) (q (q (w 0x211c0078705802a 0x1c9670b83dd0026 0x19dc08f86b3189d 0xbf4343846506b2) (w 0x217233bce4501ea 0xb0c745886718fe 0xb0c3e646cf8d9e 0x230c43f816b011e)) (q (w 0x714367c6cf1292 0x19dc1f48279183e 0xec418e85cb0e4a 0x1ac455580f10756) (w 0xf429f8afe81e3 0x1a8433885f30cef 0x309c300835b1b4e 0x328407845f38412)))) (q (q (q (w 0x29ca078c6b10be6 0x18e40478a0f0586 0x1d1e26188908be7 0x22fa172c27d05c9) (w 0x25b447889b30196 0x1fb23a8c9c7128a 0x38a42e3807b17aa 0x225431c858502f6)) (q (w 0xc4c44588a3113e 0x1f363488e3880f7 0x21d442f80cb10b9 0x17cc43f886710d6) (w 0xd6c17481f90ea2 0x27fc694810506b2 0x70455885c70fda 0x323a3a8c287174a))) (q (q (w 0x1fb41ac89ff020a 0x2ac41f485c70642 0x245c202872504f2 0x1ec5558751038a) (w 0x1ee0788b250d6e 0x22ac3a8c16d1275 0x70c62b888490ab 0x14f442d88811d66)) (q (w 0x228c44f889d19da 0x1c9458f453d9116 0x41458247259556 0x119419081f906b2) (w 0x101415a82df07d2 0x172c18e86cf038a 0xa1c55783ab0762 0xc4c03d853d0e4a))))) (q (q (q (q (w 0xffa03dc0f1164a 0x372c15a872d0df6 0x24e40bd82451b32 0x3c64c6886f130a) (w 0x41404784d10369 0x227c143877d10b6 0x70c5b38884836b 0x16140bd81b51d66)) (q (w 0x222c35186b7112a 0x15343588b251146 0x22420dac31300f6 0xba41ac81051b36) (w 0x6d444085950196 0x223c44588a3113e 0x6d618988991106 0xc763588b250e49))) (q (q (w 0xeae73d832d1801 0x292473787cd1d09 0x1440af8b511926 0x342418582110a3e) (w 0x1ac459282870756 0x2ac4121854d0d46 0x1ec0da831d0d6e 0x245c13c8e1c8487)) (q (w 0x90c232c1c5183e 0x6d418e854d0d46 0x33b449d41b580f6 0x3ae44d0899b10e2) (w 0xa1c5578ab10a46 0x309c29e87250d66 0xc4c0da807b0a9a 0x264c67689388487)))) (q (q (q (w 0xc764c7898d10de 0x90e0da849d0486 0x307c48b82df07d1 0x1c9407a8243038a) (w 0x1ec2a68c270a7a 0x3a1a121c313036a 0x41442b8aa50a5e 0xc740af8c931492)) (q (w 0x8442a3851f00a2 0xeac684830b03f2 0x17fc3518287155e 0x1534613853d19ee) (w 0x90c18981b500f6 0x1a8c29e872508ca 0x1ec2a68313184e 0x134456e407b836a))) (q (q (w 0x49c6158a20836b 0x1ea185c5610487 0xc76354807b86f6 0x15344f38c3119ed) (w 0x34240fc85f3053a 0xc74268808f0c72 0x3aec15a885b1cf6 0x2edc44f828707fe)) (q (w 0xdec189807b07c2 0x2e142a68b2688cb 0x71c16f88850d16 0x119403d840107fe) (w 0x127618e8313164a 0x12741ef83db1109 0xc4c18e807b164a 0x914599449d86f6)))))) (q (q (q (q (q (w 0xd6c73482e903f2 0x4143808a5906b2 0x148e74b8a090f3a 0x267a29ec2c317ed) (w 0x151e3e686910b0e 0x151c07881c5100d 0xde4356830b14d6 0x3c614386ab155e)) (q (w 0x260404e84c30a5d 0x22d2297c691138a 0x148a2a3cb2915ae 0x1aac24e837908ca) (w 0x164449b452380f6 0x148c455830b1272 0xa1c3558aaf01e2 0x119424e831d06f2))) (q (q (w 0x1a4413d407b80f6 0x216c46384d110b2 0xffc0e182b51d3e 0x18f41bd83cf0802) (w 0x1ad444f861b1142 0x228c03d86b9113a 0x2c041f840f18626 0x366c57181050a9a)) (q (w 0xdec4488e730986 0x1ad444f861b0c7a 0x165403d86b9113a 0xc4c45180f11102) (w 0x17e415a8bf281e3 0x16546b588330272 0x264c4c78e8512e6 0xa1c35c8aaf0a5e)))) (q (q (q (w 0xc2c03d87f714d6 0x3a644f9427b86f2 0xc4e4f787e10aee 0xf2c74e8d9b1d51) (w 0x100420281050762 0x332c53c81c506b2 0x1fdc1bc86bb1562 0x9ec4f788430fc2)) (q (w 0x1ec35c8287155e 0x2abc189854d184e 0x1ec3fb82870d72 0x186c428427b84f6) (w 0x1ad4555827a8627 0x3c603d80f106f2 0x9ee10482350be1 0x1ea18eca170535))) (q (q (w 0x263a03dc0f10d5e 0x2672078c89f0aa6 0x34044c6437995b6 0x222c2a9893887e3) (w 0x30c22a805288cb 0x8e469e4455817a 0x148e14389ce893b 0x244a1ebc3d707c5)) (q (w 0x1a4c64243e39b7a 0x15de2dc8cd28a5f 0x11b22c8c6e71079 0x1a546ce446d8b76) (w 0x172e3498d728b77 0x28122f9c5c11b59 0x1b646bb46cf8dce 0x1c9634a8b3c8df7))))) (q (q (q (q (w 0x2f3a20bc419082d 0x1b946f644198bba 0x16fe2df8b128efb 0x18b2315c5df0c55) (w 0x18dc5f9462d8bbe 0x201e31f88c48f9b 0x390a2dec5bd110d 0x16d45ef46d98db2)) (q (w 0x20f63488d0a8b6b 0x2fda428c63f1461 0x16cc6cd486b8dca 0x221e0f08db68b67) (w 0x37ea462c1d115e1 0x1ba471249138c6e 0x273e2d78b069273 0xa324f6c5c11705))) (q (q (w 0x16bc738428d8daa 0x17062e087348b5f 0x141a39ac63d0e75 0x16e467545078dc2) (w 0x105e22884168e77 0x16fa228c6951901 0x1b943e645bf8d2a 0x281634a8ace8f9b)) (q (w 0x20f2403c6e7100d 0x1b7c42c45b78b6e 0x21663738912907b 0x12ca2dcc5b90c15) (w 0x161c42e460b898a 0x9dc6bd485d90e2 0xf6c73d8d1e84ef 0x285e1708cf89227)))) (q (q (q (w 0x269a518c3711b2d 0x17e436d4a6b8c36 0x29c61ec8d8e8db7 0x3abc00780130e09) (w 0x2aac1e58e9f001f 0x280a382c27906f6 0x282c4b14a73898e 0x29e618081d89417)) (q (w 0x296a33ac67506ad 0x2444c04a5b87ba 0x2b3e2108b9c955f 0xffa3b1c1ed0ec5) (w 0x29ca578c3dd05aa 0x5ac1ce4a738586 0x269a583c3bf160b 0x1fd2589c93d1cf2))) (q (q (w 0x2cd21bbc37705b2 0x2eaa591ca4902f6 0xdc462b4b278a9a 0x1d1400182009667) (w 0xe0e887070ec2 0xc2ed85df18d1 0xa7c1348311042e 0x9145098b79073e)) (q (w 0x1cc451e88010eae 0xe0bd863d0e5a 0x347a188c187075d 0x13641554b3d87b6) (w 0x2d8616c840489b3 0x161c6088a390e75 0x7e45544b6782e2 0x274001861c9707))))))) (q (q (q (q (q (q (w 0x2e161808d688007 0x32d25c3c24f1af5 0xd5c3fa830105f2 0x4a453b4b9d841a) (w 0xabc13a845494ef 0xd740768c0884eb 0x2f3e26185769793 0x2f5649b8e2b12e9)) (q (w 0x562124c24919c9 0x69a5efc0f7037e 0x2b240ac4bf3837e 0x847274ac982ba) (w 0x16142cf4bf783c6 0x27bc4218be70772 0x27be72483f28b3f 0x1f5c4f98b270ae1))) (q (q (w 0x26c5884c0d9412 0x2e440828c0c9623 0x147e28f81ae981b 0x30a60e881d30cd1) (w 0xe725b6c0ed16d9 0x1e443bd83f313f2 0xacc1188b8693f3 0xb045264b878562)) (q (w 0x2c1c49b4a4d8d9e 0x1c42be4c2b9162 0x8dc5924c2d9552 0x440718c6e9863) (w 0x315e15a8d88989f 0x29ca376c23d0dd9 0xf1456d4a738126 0x31be63e8a4a98d3)))) (q (q (q (w 0x7d40f783911555 0x21942c8892c98ff 0x31a44c94c81923e 0x31a6459898d131e) (w 0x107a5c9cb9315b9 0x1cec4d04c85936a 0x26fa647c9c31306 0x266a65bcce30c6e)) (q (w 0x323c2b8837986f2 0x332e4fd8a671506 0x17843e0821d0e6d 0x13a45e38c3d04c6) (w 0x1cde1f986c90a02 0x334e01c80350a91 0x38ac42b809110e1 0x42c44d4cd993f6))) (q (q (w 0x33645ea489b9252 0x27ec21d4bd593f6 0x3366048887e8877 0x33ae56b87d10875) (w 0x29fc51b8bbd0aed 0x25d25dec9fb08ce 0x2d2a676c9770a16 0x3443b04b4b977a)) (q (w 0x874163830f067a 0x2f1c1f98ad7073a 0x212c3c989ff0e06 0x167c0bd83b91d52) (w 0x25fc4ba894d19c6 0x29044bb897912fa 0x290c56d40d193f6 0x269c6c283b916f6))))) (q (q (q (q (w 0xc3e4a989a9132a 0x256a2cfc9fb1695 0x1f6419e879310c6 0x5ec6c38b7b181a) (w 0x119c2cf84c3125a 0x186c571476193f6 0x26742618c111697 0x1f5c4fc47618ec2)) (q (w 0x361c5bd83b9020a 0x167c261895b02f6 0xee460149f988ce 0x26744a88c110c36) (w 0x332a3b0c76113f2 0x16d43f181051756 0x5ec1dc84c31822 0x1d844cd8959137e))) (q (q (w 0x290432780d1196e 0x15fc358830f0d52 0x27e6261859e8ec3 0x270c4c189a1138e) (w 0x15fc5208761135a 0x26723b0c6a90d62 0x1b842e4859f1696 0x136c21d4a4193f6)) (q (w 0x4143f08545146e 0x27ec370850b0b92 0xcfe1ec833e9697 0x2d5c0e18c271afa) (w 0x25dc4ba8b4b1492 0x22458180429757 0x21cc508861d0c1e 0x1f5447b89ff1006)))) (q (q (q (w 0x186c5bd817b0fb2 0x26a44ca89a71b0a 0x30a47bc9fb196e 0x224021849905ba) (w 0x143c508861d0b52 0x4143ec854513fe 0x29240e18d8716f6 0x15fc2cf84670972)) (q (w 0x29022cfc9fb0b56 0x15fc2cf899d0986 0x130c5a5459f8dc2 0x23dc2cf899b137e) (w 0x1ac42bf8bab196e 0x27e22cfc6a90b56 0x260c4d089c7192e 0x1d842cf89ad1386))) (q (q (w 0x167e35486b10afe 0x252437089f91289 0x24f449d89371286 0x1ac4354857f0b3e) (w 0xc3c4d6459f8d6a 0xc3e35886a90afe 0x27ec0b883bf1475 0x23dc4bb476188ce)) (q (w 0x1ac4354857f135a 0x130c2e6430f861e 0x2cea212c42512b6 0x23c44d985010c46) (w 0x2b6c28386cb043a 0x23de1dc8c3d10c6 0x256c56d861b10c1 0x119c2b7842511ee)))))) (q (q (q (q (q (w 0x28dc3f687930e76 0x1f8c53387e11566 0xde2212c9fb0b8e 0x212247bc9510772) (w 0x267447b84c314ca 0x3444c149f993f6 0xe7c069873681a3 0x5ec56b843b0772)) (q (w 0x299c21288ed12b2 0x1e4c4ff8703146e 0x171c3f687e10fc6 0x130c234442593f6) (w 0x109621289f888d3 0x26844e3846708d1 0x32dc21284699386 0x15fc2908afd01a2))) (q (q (w 0x153435886a90c9e 0x3464fd830f0b3e 0x173475883851af9 0x10042018231056a) (w 0x1f8c5338ea90762 0x25fc4c18c970b8e 0x247a212c9fb12fa 0x192c08582b51802)) (q (w 0x29244488aad19da 0x6940e181c10fce 0x15342bf84250b8e 0x260c7288c970b56) (w 0x27ec4be8ce312fe 0x66e0cd899c884b 0x28dc23388610e75 0x24450c47379566)))) (q (q (q (w 0xad460088711246 0x6940e18a4915ba 0x1f9c55687ed13fe 0x6942618b92834b) (w 0x186c56d8737112a 0x1f8451b85610336 0x1f8c53387e7155a 0x27ec2bf854d0b8e)) (q (w 0xb740e180c28337 0x10c04488790187 0x5ec30e8a111702 0x1fb44ff819b1336) (w 0x32dc2a6857f0b8e 0x325c212846913f6 0x16a4249849901a2 0x1aa42bf830f0b56))) (q (q (w 0x167c28a854d0d62 0x1bb415740d193f6 0x10c04487e1056a 0x216440c8c110b9a) (w 0x251430d893d0986 0x167c2a6857f1266 0x24ec23386a91292 0x24dc35889430c76)) (q (w 0x66e4fd86b501a2 0x24402180c310cd 0x126440c80891cfe 0x25142d585a9127a) (w 0x250c4e984670336 0x3444a0893b126e 0x15fc2cf854d0a2a 0x27ec35a86b10d52))))) (q (q (q (q (w 0x30e12287608087 0x27ec6d1810b13b1 0x253431d895881a3 0x6965cc899a8337) (w 0x1872187c7d10e75 0x2e02212c78913aa 0x11a64fd84c51452 0x124e6718cb712f9)) (q (w 0x145630d8e630e75 0x1cea2cfc3811a85 0x16ca2d4cadb1486 0x2bb466645ab8216) (w 0x28dc70c45cd8716 0x1cde53589a88ddb 0x19723b0c3651a35 0x1c343fc465d8c36))) (q (q (w 0x25d4261899c8e1b 0x21664fd89f29033 0x2c62430c38916c1 0x18744ca49d988ce) (w 0x7bc2f28c0693e7 0x5ec1ce49f98bc6 0x29060e18dc09453 0x171a506ca0d12b5)) (q (w 0xb8466645c793f6 0x299656989829487 0x23aa535cbb51161 0x23ae4fd89bf1c42) (w 0x39444bf86df0d89 0x2bf62628b7e95a7 0x2bf2581c12517b9 0x83c6264afd93f6)))) (q (q (q (w 0x27ec18781b89633 0x1e4040825c861f 0x44408a818084bb 0x25dc37089829677) (w 0x1f5440189d89697 0x2dfe26189be96c3 0x17da5c9c2071a49 0x2dfa5ccc42f041e)) (q (w 0x27ec25b84b508ce 0x2eae39b89ac96ff 0x2ef60c3818311b5 0x24b444f810b1b5d) (w 0x95c0eb4c0393f6 0x313664b8db2981b 0x325e1608e7f0535 0xc5a0edc25b03b5))) (q (q (w 0x18fc2d98c11020a 0x36ba18bc9fb0986 0x2782528c9fb14a2 0x332e4fd8091059e) (w 0x21ca585c9fb1615 0x22dc4d389a91cda 0x61c0d34ccd932a 0x1436286835899db)) (q (w 0x27ec256849f16c5 0x6e425385c8893f 0x1f6451b89ff0fc2 0x127e4fd849f0ae6) (w 0xd7466b812903ad 0xd7c1748ac083af 0x2d8e1068c7106ba 0x6ea0dbc9fb036d)))))))) (q (q (q (q (q (q (q (w 0x27ec29941bb93f6 0x6e64fd81b88a67 0x15ca0dec9fb0379 0x27ec2b8457393f6) (w 0x15be4fd856e8ae3 0x17122e4c9fb0b91 0x27ec29b45c593f6 0x14e64fd85388a6f)) (q (w 0x15d229ac9fb0a69 0x27ec259457593f6 0x12d64fd84b48967 0x12da258c9fb0961) (w 0x27ec51144b793f6 0x215e4fd88569447 0x2a92546c9fb1519 0x27ec4f04aa593f6))) (q (q (w 0x2a5e4fd8a9693c3 0x283a53ac9fb14e9 0x27ec5944a0f93f6 0x2d4e4fd8b529653) (w 0x214a3cec9fb0f39 0x27ec59f485393f6 0x28264fd8a08967f 0x2f2a36ec9fb0db9)) (q (w 0x27ec2544bcb93f6 0x2f164fd8bc48953 0x2e425a7c9fb169d 0x27ec3f24b9193f6) (w 0x2c5e4fd8b168fcb 0x30125e1c9fb1785 0x27ec4634c0593f6 0x10a64fd8428918f)))) (q (q (q (w 0x27d25f3c9fb17cd 0x27ec61749f593f6 0x27f64fd89fc985f 0x34725d9c9fb1765) (w 0x27ec5c54cf993f6 0x21364fd884c9717 0x33522b6c9fb0ad9 0x27ec4284cd593f6)) (q (w 0x21ae4fd886a90a3 0x28ea4edc9fb13b5 0x27ec6cf4a3b93f6 0x23fe4fd88fe99fb) (w 0x3292680c9fb1c01 0x27ec3614ca593f6 0x20f64fd883c8d87 0x2a52237c9fb08dd))) (q (q (w 0x27ec2444a9593f6 0x342e4fd8e288913 0x2a7255ec9fb1579 0x27ec71a4a9d93f6) (w 0x30764fd8c1c9a3b 0x310268fc9fb1a65 0x27ec60c4c4193f6 0x348e4fd8dc89833)) (q (w 0xc72692c9fb1c95 0x27ec03d431d93f6 0x14f64fd853c80f7 0x1bc2189c9fb0625) (w 0x27ec30546f193f6 0x151e4fd85468c17 0x3a5a5ecc9fb17b1 0x27ec23b4d2993f6))))) (q (q (q (q (w 0x2d064fd8b4088ef 0x922505c9fb1415 0x27ec422424993f6 0x306e4fd8c1a908b) (w 0x359a4fdc9fb1c55 0x1f5c5044d2f806a 0x34f637289c49a67 0x229a69fc2af1a31)) (q (w 0x1f2429b48a7870a 0x359e17e8eae9a87 0x3462286c50d0cf1 0x294c29c46798562) (w 0x1cb4541857094a7 0xe2c1c28cb89ad7 0x25d42708a6a9ae3 0x24aa6b9c9731306))) (q (q (w 0x2b5c6c84d7788ce 0x23c4374d83836e 0x364604881ba9b13 0x1934325826f0831) (w 0x251c35d899e9b2f 0x130c2da816b02da 0x2304450810b1302 0x1b4c0e181c51356)) (q (w 0x17e40fc85f49b33 0x1b3c3a989e09b37 0x1d4e36b86d30582 0xad41608c1f12b9) (w 0x367e1968e669b3b 0x27416086d90ea5 0x20744ff8db08db3 0x1d4e3ad864d068a)))) (q (q (q (w 0x1b4c43e8d4d0586 0x36b64c0809d0dae 0x1d4a6d7c4c31355 0x1d4e04e86d70da6) (w 0x36b40e28daf1b3a 0x271461085f91302 0x367a6cecdbb0ac2 0x309c60f840105aa)) (q (w 0x15841c686a30666 0x5ac2344d9f9b76 0x272435d8595128e 0x2442d7899f0d5a) (w 0x21f46a689ab1182 0x34646cf81c50382 0x1b4c4dc89c51b3a 0x27fc6c844699302))) (q (q (w 0x16445d8881d067a 0x1b4c43e8d4d059e 0x11a44ae89810dae 0x6640db4d4d938a) (w 0xcf43c989ff07ea 0x19343e68bb1103a 0x66626186d70da6 0x16544cf86ad1391)) (q (w 0xf143644d9d8b0e 0x59c7084d9f8da6 0x6dc0dd86f302d2 0xa120b3c33d06c2) (w 0xec454c8169849e 0x399c042816707e6 0x2724344868b083e 0x299c32386191b3e)))))) (q (q (q (q (q (w 0x1f8c3c989ff155a 0x367460887ed0fce 0x66415a82c7059a 0x6fc46089ab0986) (w 0x25bc4db89b91a9a 0x260436b86d311ea 0x27145c6846912ba 0x17fc2fc86a30cf6)) (q (w 0xccc6dd85610d4e 0x6663698336810b 0x2ca41a1833d1581 0x230454c816b0332) (w 0x2722142c9470da6 0x1eec553879310c6 0x10b427584b5083e 0x267c2a485450842))) (q (q (w 0x1b5c36989b91422 0x25746dd85611302 0x323465d433788d2 0x251c1ea824f075e) (w 0xccc5c08165066e 0x26040488dbb0ac2 0x12042818558866f 0x12cc56685c9086e)) (q (w 0x27543db87e1096a 0x233c04883370e62 0x26dc0df89ab10fa 0x1a5436b86d312de) (w 0x11a44ae81371302 0x191e35789c8866f 0x2d744e04ac1962a 0x272435d86b9133e)))) (q (q (q (w 0x2b043c48a370d5e 0x11a44ae8981050a 0x399c19b8ac19182 0xd7c1c3814d02a6) (w 0xccc5c689b9010a 0x2712042cdbb0ac2 0x260404289150db2 0x12d2042c46912ba)) (q (w 0x27ac2e4414d959e 0x1b4c2ca816702a7 0x1c1c023416786c6 0xf0c38a87b70fc2) (w 0x3644511873113aa 0x1b5c3698091059e 0x1fac03582ac808f 0x6a40d880eb04e6))) (q (q (w 0x1fac05080bc84e7 0x1fb20abc0e102ae 0x15e42e481a70cb6 0x2040ab82730afe) (w 0x2ec415a82cf10fa 0x2b0434f85f90bda 0x36ec2b086d70da6 0x1b6468c84c3010a)) (q (w 0xd7c4c0846912ba 0x26e4199838f1cce 0x1a8c35f8d4b138a 0x15142a48bdd1a96) (w 0x55e6dd85610d7e 0xe1c0ae832f0d45 0x2146dd856102ae 0xfcc72a89c482af))))) (q (q (q (q (w 0x251a139c9810da6 0xf141dc88c10622 0x1f438e43118762 0x16542c288c1133e) (w 0x1f467643378afe 0xf141dc88c1128e 0x399c19b82730762 0xd7c1c3838f0292)) (q (w 0x11a44ae83331372 0x49409087eb010a 0x336a19bcdbb02ae 0x95c0c3831118ea) (w 0xf141dc88c1128e 0x31d41d743118762 0x11a2bcc3d304ae 0x1e4139887d06c6))) (q (q (w 0x26dc0d581a70afe 0x414042813711ea 0x271436c8d190622 0x4843f583371302) (w 0x11a44ae8157024a 0x11e1998dbb0ac2 0x167432dc0790351 0xcb435285ff00a2)) (q (w 0x251c285899f008e 0x1fac08289b90af2 0x130c0ab81250242 0x25744e286d91a32) (w 0xc340f6898108d2 0xcdc0428d1101fe 0x267a023cdbb0ac2 0x5940c485b50b0a)))) (q (q (q (w 0x1fac08286d3008e 0x130c0ab81250242 0x11e4c08dbb138a 0x1f9c31382c716d1) (w 0x16541398c1102ce 0x1b4c47a896f136e 0x59e4c084c30dae 0x1f8c5338bad0d91)) (q (w 0x346418886d31822 0xcdc4c089c50db2 0x55c09281210fd6 0x36ec2b0846912ba) (w 0xb6c73342738666 0x6a40a380bd05ae 0x288a0a3c0790142 0x51c43e8091059e))) (q (q (w 0x15fc2c2899f0312 0x59c460804704e6 0x271436c8d190622 0x48409287eb066e) (w 0x1b4c4dc8157020a 0x25746dd85611302 0x26ac199808508d2 0x2f0435585d2808f)) (q (w 0x36ec02389c9028f 0x2574357828482af 0x27240ab85a508d2 0x15d20abc9b9008e) (w 0x27fc54181b717da 0x119c2bb87bb0f6a 0x251c4cf842102f6 0x36ec35786ad177e))))))) (q (q (q (q (q (q (w 0xe1c73341679302 0x2e344dc8cf50d46 0x6a66dd85610666 0x1aac34481671381) (w 0x257435782850352 0x26ac4e284c308d2 0x36ec2b080471392 0x6b414241679302)) (q (w 0x107c357855d173e 0x18bc141827d0502 0x1b6468c816704ee 0x11a44ae8981138a) (w 0x37547338157010a 0xccc02389c9171a 0x51c4dc8dbb0ac2 0x11e6dd80471392))) (q (q (w 0x1bdc02280f3027d 0x155c3d0870b1212 0x2b3404b809b0aaa 0x27543908a2b1432) (w 0x42c3c4878d0f22 0x21616684c306ca 0x51e2aa85570f41 0x26c18d80cd1589)) (q (w 0x1c8c50c8143012e 0x2cd44f487ed13fe 0x251a0abc10b0da6 0x59e1d989c90d5e) (w 0x51c0d4c9091612 0xb340428da302ae 0x23d44b789b7058e 0x11c45083650da6)))) (q (q (q (w 0x11f44c089ab0986 0x1afc0ba87da84e7 0x51c5748d550dee 0x2b342a685550aae) (w 0x275451581b71822 0x26c3c487910bf2 0x27841fb8bb1012e 0x26e420d847d04e6)) (q (w 0x1b4c47a896f136e 0x22841b2810b0dae 0x26044d584c3008e 0x1e7c10a8c2484e7) (w 0x122c2aa85570722 0x192c6088acd0656 0x2ab451586a70d3e 0x2ec43c787910bf2))) (q (q (w 0xfb436b86d307ee 0x6a46d142778986 0x1b4c47a8085028e 0x9cc6098277059a) (w 0xd944d58dbb1372 0xccc4c080471142 0x1722042c9b712de 0x2c246eb862515c6)) (q (w 0x2cda0d4c6d70da6 0x29fc55684a90906 0xa0e26187e10fce 0x12042458b5b0951) (w 0x1ff42fe82831822 0x130c36b86d30f4e 0x368c0d481668507 0xa0c48484c30da6))))) (q (q (q (q (w 0x9dc47a8695059a 0x27146dd89b91826 0x11c45083651356 0x26dc4b783331302) (w 0x114066813e82cf 0x6dc04b809b0dee 0x1e344ea87211432 0xa0c38581670f12)) (q (w 0x1a5447a8557010a 0x304c13b82cd0216 0x26ac6dd89b904e6 0x260402388a106ca) (w 0x27144db896f0666 0x1fb43c98da2808b 0xb3402289e902ae 0x9cc6098277058e))) (q (q (w 0x26e405689c50986 0x1b4c47a896f136e 0x22841b289811b76 0x11619989ab008e) (w 0x2712042c32b0721 0xd94022887d1996 0x228408589810da6 0x108425a4045808e)) (q (w 0x2ba420d84d4827f 0x2c6422a4157882e 0x22404e8d19195e 0x1e945e6416790fa) (w 0x155c3cd87390f5e 0x30444f4858f0b0a 0x1f843e984b50966 0x1cc44ea8aad0f6e)))) (q (q (q (w 0x6a636b86d30376 0x9ce0e18e3d1b31 0x12544d581a902ce 0x55c2fc84d508fa) (w 0x26dc4dc84b9082e 0x42c4c0869512de 0x21f44e280471142 0x2724022895d184e)) (q (w 0x2c6413a8d7082af 0x27468c8caf080a 0x21f44ae89b90112 0xbc62e8bf882cf) (w 0x10146b8827f005f 0x25744dc8caf1b82 0x16542d541a990fa 0x9d604088c11356))) (q (q (w 0x229c3518c2307f9 0xbc13a8e67070a 0x11c45089811372 0x27241998c27138a) (w 0x1a9c2fc8752805f 0xad416f8e67070a 0xccc61389b9005e 0xbe4c089c51b5e)) (q (w 0x11c01781a91a31 0xbe4ae8c2710fa 0x55c01782731355 0x1144ae89c51392) (w 0x1ab44cf402f90fa 0x26ac460858702af 0x25744e281c31b32 0x181c4e641a9808a)))))) (q (q (q (q (q (w 0xaf415c85fd166e 0x9ce36b85f30de2 0x32bc2028a5d1ae1 0x10ac01582731a32) (w 0x1ce43fd880b0f4a 0x12042aa85570f3e 0x12d42598c1113d2 0x275455687b70fc2)) (q (w 0x59c4d58a190e62 0xbc35f81a91b5e 0x25bc4db89b9184e 0x260434a86d70da6) (w 0x271402388a10216 0xbe43e804512ba 0x70c6cc8d9d1181 0x32bc158820702ce))) (q (q (w 0x28646d880891a32 0x130c4f487ed13fe 0x21f4017854d1356 0x228408589810da6) (w 0x1144ae89c5008e 0x2bc1648076805f 0x10ac000801f0166 0x1e8439c87110f4a)) (q (w 0x65c2aa85570902 0x26ac0e389e91822 0x2b4450896f136e 0xcfc733401f898e) (w 0x30446ce88c114b6 0x26e45c989ab003e 0x1f8438a86950da6 0x12d421084b313aa)))) (q (q (q (w 0x42c0dd87310f6e 0x131c04880471142 0x1144ae89c5005e 0x7e4c086d70666) (w 0xb0c6d68d9b0be5 0x12d4210801f122a 0x131c0dd87310f6e 0x271401780ad0122)) (q (w 0x228408589810dae 0x914428401f808e 0x1fd468c402f88ce 0xd7c023c2b5008b) (w 0xad41618044815f 0x368405783f2808b 0xc541b640af87ea 0xfd41fb826f0432))) (q (q (w 0x1d5c3c48649053a 0xb0439889d5155a 0xdd467f86a282cf 0x330412985d28353) (w 0x9ce16b8b190556 0x32c41bf82db0fe9 0x7c497820d04e6 0x9d62e985f684e7)) (q (w 0x9de36b86d31571 0x29fc13fc14d0375 0x35a2141c6d713aa 0xb044ae428585f6) (w 0x7c49786d300f6 0x2040e442c99356 0x89c5d041c98182 0x193405985c90916))))) (q (q (q (q (w 0x2ab438a87e10c96 0x13440dd873113aa 0x26dc43e8045155e 0x26ac36b86d312de) (w 0x7c4978381138a 0x330412d85d2808b 0x31c41ab812318d6 0x27468c820d1522)) (q (w 0x89e00f892f1302 0x3462188c1a91a11 0x245c03d8c1f07f2 0x3684023432b838a) (w 0x2f1c4e4404787ea 0x32c46a38dd5128e 0xd5c15a82d705b6 0x25741c0820d0fea))) (q (q (w 0x7c49789ab0656 0x365a19bc9b90da6 0x86c00383150992 0xb2455281670d9e) (w 0x1e240238337122a 0x6ec39889d5155a 0x271436b88f5136e 0x26ac195895d0702)) (q (w 0x26e4369801f125e 0x11c0448226808f 0x154c2a8854d008a 0x148429589ab0a9e) (w 0x7c4978d030702 0x1724245864a808b 0x11e26487e11022 0x19220b3c09d1301)))) (q (q (q (w 0x27425a422795d6 0x12ec2c185c88657 0xf540408168866f 0x8345ce8310867f) (w 0x1a842fc886a8623 0xad46578d09064a 0x8343fa8b9d06ae 0x1ec68c86d71372)) (q (w 0x25741bd89ab0da6 0xdb62a6801f125e 0x1ec68c89b90621 0x25741bd89ab0da6) (w 0xc461b6801f125e 0x27121b6c2530555 0x4a43f543118622 0x2cc09e89e88723))) (q (q (w 0xb3c66587150fc2 0x233c4c0873113aa 0x22405081bb10fa 0x4f618889ab0da6) (w 0x2fa21fcc48d09a9 0x4ac1c84417950a 0x34bc69585f68723 0x8341ab8c6b007a)) (q (w 0x314222ac01f125e 0x2840dd88cf13aa 0x174c12d8a910112 0x2644022820d1982) (w 0x26ac188801f125e 0x14fc0d444698016 0x96c11685d30bee 0x271409e8a9104ae))))))))) (q (q (q (q (q (q (q (q (w 0x2284008820d06ae 0x41422a8469024e 0x24bc638801f125e 0x304c2a2413d803e) (w 0xd441a78bc91372 0x115600f892f027a 0x24bc09e837504e5 0x277c5074273803e)) (q (w 0x340c139887d059e 0xd7c36984551322 0x24bc18889ab0702 0x346a22ac13d003e) (w 0x2a9c4608a99157e 0x3a406f89c508aa 0xc444d582e9045a 0xdfc1ba8cb106be))) (q (q (w 0x251c00f892f027a 0x21f416789c488ab 0x22413989e108d3 0xd7408283911992) (w 0xdd4658835f0da6 0x7c497813d06fe 0x11541c8c20d0622 0x1156357801f125e)) (q (w 0x72c2d7851d1181 0x2240508067119e 0xc441f689ab0da6 0x24bc09e838106ea) (w 0x24ba241c011003e 0x120a24ac01f1522 0x1ab44cf849500d6 0xdd4658845504a2)))) (q (q (q (w 0x7c497813d06fe 0x12a60b581b88907 0x1e244ea8a910112 0xec41f28d1b1182) (w 0x94435789470906 0xdd4658835f08aa 0x7c497813d06fe 0x2a421f2c3111356)) (q (w 0xdfc1ba8cb104a2 0x115600f892f027a 0xfcc46083b10a39 0x120e18886d3162a) (w 0x41c08485571c09 0x28ac6c889e90b92 0x120c3c4879113aa 0x21f40e58981119e))) (q (q (w 0x1154050806b00ce 0x25bc4db801100aa 0xd7c1f686d311ea 0x4f41c088a106ea) (w 0xc444d5801f125e 0x1bda22ac3e51392 0x155c6eb8483820e 0x17240dc81bb00c6)) (q (w 0x260446784b313d2 0x25bc4db80190146 0x26ac36b86d311ea 0x1e2453f89d50112) (w 0x1bda26ac7911456 0x17242598dd700c6 0x25bc4db855715aa 0x228436b86d311ea))))) (q (q (q (q (w 0x7c497813d0702 0x14761f289c91356 0x171c25f8dcd0e7d 0x6ec084851d159a) (w 0x9cc4c085210372 0x26ac369896f136e 0x29fc4ea80890622 0x3243c88a2b0f12)) (q (w 0xf944e484d50fd6 0x24bc09e83811142 0x13540528455003e 0x24bc09e83811142) (w 0x11541f289c9003e 0x13561808d6084e7 0x13543f580a308d1 0x23044a383b1049e))) (q (q (w 0xfdc58a886307e6 0x32c41af86d304e6 0x24bc09e837f06ea 0xf944e48311003e) (w 0xe42139c49508aa 0x1e243b9839b05d2 0x93c4a383b910c6 0x272422a8273047a)) (q (w 0x32c41af86d307ca 0x24bc09e837f06ea 0x1d8a09ec311003e 0x5f40dd42738462) (w 0xe46261898082fb 0xf964ea87e113d1 0x260422acdb10986 0x4f448a8105008a)))) (q (q (q (w 0x2b0a234c6d31356 0xa6206bc4ff01ae 0x11a44e244958432 0x59c48a44699322) (w 0x15543944167827a 0x27a42e484810aae 0x2b5436b86d30966 0x26ac4b789b71302)) (q (w 0x11a409388a10a42 0x1cc43db801f125e 0x59c0dd89d50fc2 0x741114167820a) (w 0x9c10c8c6c803b 0xa7414d80cf00c2 0x27fc52c81bb0372 0x2c244f74223862a))) (q (q (w 0x1bda234cdd70df2 0xa6c067802700c2 0x279c6d881b9053a 0x31226ac09d13aa) (w 0x88c3dd41c98392 0x1e2419583f707ea 0x26dc2a482830842 0x1b5c36988f512de)) (q (w 0x26442a681670622 0x4f448a809d008a 0x9145e389cc808b 0x374c30d86468507) (w 0x245416486d70726 0xa0c4a388ef027a 0x1be42088749101a 0x9bc6f58d970de6)))))) (q (q (q (q (q (w 0x192c1af8315044a 0x296455683f707ea 0x27a43f687e70f26 0x1b4c47a89b70492) (w 0x26ac00f892f0dae 0x271416481670622 0x10620b3c13d122a 0x12546f54311844a)) (q (w 0x26ac1c881668823 0x130c0224167938a 0x24544e282c91356 0x1164c08167027a) (w 0x1e4c1fb822307e9 0x50c06681b6827b 0x296471840cd820e 0x27fc3ce41678f26))) (q (q (w 0xb265338b3e8447 0x6ea1c8c76b0b75 0x1164029449593fe 0x14761228b4e89ff) (w 0x27a42bcca810969 0x18e469145bb8986 0xfcc10b8b088c8f 0x16142b746d987ee)) (q (w 0x1c463d984b48e17 0x2fc238acb6116b9 0x4ac469471d841a 0x1ca63d984b28e43) (w 0x15d239fc20d0bed 0x1f442ba474989c2 0x1d8e14e8d188ea7 0x1e363dd89ff0371)))) (q (q (q (w 0xe1e1c783871af5 0x1cea3d3c2f11289 0x99c1cf47af8fae 0x108425b47d184de) (w 0x1a7450f47eb8bee 0xd32405c92d18e2 0x287c68c485185e2 0x12cc5428b8090d7)) (q (w 0x1e363c684b290fb 0x2842450ca85096d 0x2f82453c17b0ea6 0x22455448cf9bfa) (w 0x151c6c1893a91df 0x2d441608bb08a8f 0x24be55686dc922b 0x12042388d0d0495))) (q (q (w 0x10ec2ba826500ca 0x1c0c3eb83a1073a 0x5ec3348829104e 0x11c63e4853880cb) (w 0x38ca4a3cc83167d 0x162c2c4857508da 0x2c3421384231506 0x108e2338839167e)) (q (w 0x109e2f085db1765 0x16260e781d30c21 0x20e421384070845 0x2cfc400858909c2) (w 0x12ac29c442388ce 0x15b2213c575037a 0x10842fa44ab82da 0x16265cb879c8a73))))) (q (q (q (q (w 0x162e05180490189 0x69c1d786b904b9 0x1b7212ec329063e 0x1ec4c3483995de) (w 0xf844c9898f0dbe 0x15c3ff8bb7120e 0xe3c0ac495d81b2 0x2f4154868e9323)) (q (w 0x27543c483f5056a 0x41401d8035036e 0x253c46f804b1322 0x6841d281a31bbe) (w 0xec41e783d507a6 0x171a0d1cdf502ca 0x20c2b143a58b0a 0x26e635789929323))) (q (q (w 0x58c2a68987074a 0x37d4025818b130a 0x4140db89d50fc2 0x25745a28ddf02ca) (w 0x27340a58b8c939b 0xe944c3414b871e 0x27363f08ddf0a9a 0x27344efc38f02c1)) (q (w 0x12c0c5898513aa 0x27ae0a5895d1bea 0xf0c1fa826d0d95 0x299c37a8c3d03c6) (w 0x1fb43f1805f0f26 0x261c1d28585163a 0x5842a689cd146e 0x6e40db8111071e)))) (q (q (q (w 0x26246ef894f13d6 0x640b2896311ba 0x37d402582151242 0x25740c589850296) (w 0x52e1c48b448097 0x25740a5804b1371 0x67c72f88de8097 0x19641a3421581fe)) (q (w 0xfdc27482170d26 0xf0c1af87c10de6 0x564004819d0a02 0x1b1461e86cb042a) (w 0x224082811100be 0x6dc2b9879314ce 0x28dc3f687e30372 0xe9459689d50326))) (q (q (w 0x1abc4c98585139a 0x258c46e89890a9a 0x640c5898502ca 0x37d4024804b1242) (w 0x253c6ef898712ba 0x8540ad40098c32 0x6e40db8089020a 0x162c68c421582ca)) (q (w 0xd8c1fb82b50576 0x10f423f87a11612 0xe942e484fd0972 0x16142b985710d96) (w 0x67c01a815a88ff 0x13a602480c7018a 0x26e22c5cde1131d 0x299c3c487e108fe))))))) (q (q (q (q (q (q (w 0x85439689d51506 0x23744c486190012 0x62c4c2816512c6 0x37d4024804b1242) (w 0x253c6ef898712ba 0xd471d85b48013 0x22471d4215820a 0x275451581b90b92)) (q (w 0xd7c1fb87890f22 0x264c2c2821502c2 0x26140b2819f0d5e 0x8566fa80490316) (w 0x4141fb89d7036d 0x8540b1815b06be 0x8566fa804902ca 0x1e444c98a2b0749))) (q (q (w 0x377c1af83f70d5e 0x26e223fc54d129e 0x4140db89d5139a 0x25740c5898502ca) (w 0x6741b186f28f83 0x2c743c9805f07ee 0x1fb41e081b9036e 0xe9453a89d5146e)) (q (w 0x9844c98585139a 0x56407f88df0d5e 0x8542a6847f0f82 0x5944b188dd1312) (w 0x12c490818b130a 0x261c4ae8df50092 0x162a10ac94f1bbe 0x3fc0cf88df02d2)))) (q (q (q (w 0x2247094169856a 0x264c4e689d50372 0x62c4c281650d5e 0xad44c58df50092) (w 0x26e20cfc95d042a 0x41425c85b50b0a 0x5a40cf815b09d2 0x253c0048215056a)) (q (w 0x62c4c281651bbe 0x37d4024804b0346 0x237a004c98712ba 0x12c0048b571c2e) (w 0x119c31d8afc8013 0x56e3c486ce8097 0x220b4c3d51cad 0x2dc729418b837e))) (q (q (w 0x67e1c78162816f 0x67c07b813513bd 0x277a0d1c1bf009a 0x1340df81a3006a) (w 0x856261898e8347 0x262409e87ed13d2 0x377c4c3896311ba 0x153402b814b129e)) (q (w 0x25cc6f1838f8c7e 0x52c4a780a3120e 0x264223fc08900ae 0x241a274c1a31316) (w 0x7943c980a11b42 0x6b407b87ed0762 0x12e44e980b7159a 0x262c4c784e9018e))))) (q (q (q (q (w 0x377c0268987037e 0x62c02b814b129e 0x2de0d1847f0a9a 0xb6c483838f12e5) (w 0x2240d180b7056a 0x261c6ec89e8816f 0x68e02b814b1bbe 0x68c3f68df70279)) (q (w 0x377c4b188dd1312 0xad402b814b129e 0x68e16d89070c72 0x1b3c672835f15d5) (w 0xe3e4a78ddf0582 0x81402081490475 0x107c0f284530892 0x34640cf810101ee))) (q (q (w 0x1fb43c9898b071e 0x12e456687e7155a 0x158c02b814b129e 0x31405e80790106) (w 0x261c0df898b0346 0x52e4c780b7009a 0x153402681bf033d 0x1124020419f8296)) (q (w 0x1e404181e5083e 0x524118822b017a 0x3dc080804d037e 0x8ec0418af68083) (w 0x4d401d8aed017a 0x6fc4c5804102c2 0x52c2a680b7009a 0xee0cf80f70202)))) (q (q (q (w 0x79420f803d08b9 0x8d403c808302c2 0xec06280bf0462 0x15340cf810101ee) (w 0x6fc4c580b70296 0x1264689403b809a 0x237c07f81ab034e 0xec0b480491ab2)) (q (w 0x1060df800900ae 0x20dc46784b917b5 0xcc41af81511b8a 0x143c51382ff01de) (w 0x69c6da80790a36 0x264c46f80ff0356 0x35644c2898d1b76 0x1aec35c86b50d5e))) (q (q (w 0x253c6ef89871242 0x15c01d81691b82 0x10602081bf0012 0x25cc4a7835f1271) (w 0x274c16f8161131e 0x6b405f80bd0afe 0x262c07f88df0102 0x97446f404d837e)) (q (w 0x6fc0d3815d0102 0x95451340b782d2 0x13465d88df0092 0x5a405b80f701fe) (w 0x21642a680090076 0x241c35c898d0c7a 0x248435a8dbb0082 0x264c2c286e1037e)))))) (q (q (q (q (q (w 0x15c35d89850d5e 0x27b44b94009930e 0x264c3708009020a 0x241c35a86af1b76) (w 0x15c4c389210082 0x20405a8e228013 0x6fc0d581a70932 0x2402b803b02d2)) (q (w 0x26343588dba8083 0x29fc25984671412 0x24842e487e11456 0x1fb46f1813c8093) (w 0x25cc31f82150b92 0x23744c480a3120e 0x6e2026c08912c6 0x1fb44ff81bb1676))) (q (q (w 0x258c46e85c90092 0x85402b83931242 0x2844b989070c7e 0x253c0268a2700aa) (w 0x6b42bf8b571bbe 0x3dc07f88df0102 0x24044818b0082 0x6fc4c3803b02d2)) (q (w 0x24aa004c057032e 0x224a01dc98d0d2a 0x7c417140418012 0x1ad402b404983da) (w 0x2064908dbb009b 0x237a051c3851cc1 0x1a9a05ac3cb079a 0xffa042c69f010a)))) (q (q (q (w 0x200c36e40b7870a 0x1b7c6fe8b46817b 0x33c468c40c58c36 0x1b3c04e89f68297) (w 0x4fc2fa41518582 0xb8405a8400827f 0x19bc2e440b5880a 0x62e2c28c1082d3)) (q (w 0x36345a28dc71165 0x18e404086df10ae 0x241c6c4886f00ae 0x373a0cfc0571372) (w 0x10f42aa80991aaa 0x2d0442b8b91109a 0x22cc35789930b2a 0x70c4498d8d0dca))) (q (q (w 0x67c05a81c5130e 0x258c46e898900ae 0x2d648386390102 0x233c45983650081) (w 0x18e40408921152e 0x2d44a782c11bbe 0xd944f04041920e 0x67e49088931b1a)) (q (w 0x26e20d1c0ed0611 0x1722020c0570082 0x11042ac41e589a2 0x192c67285030916) (w 0x261c50784d103ca 0x67c3f6881d026e 0x1044378d89027a 0x2d46ef894f0582))))) (q (q (q (q (w 0x18e44b188dd1312 0x1abc02b4041920e 0x174c1158c06816b 0x29420cfc6b919c2) (w 0x81604089211b1a 0x215a10ac38d0081 0x18e4040828f1b1a 0x241c10a89930dbe)) (q (w 0x1b6c4c6422b816a 0x10402b86b9033e 0x18e404086dd155a 0x2d44c986df120e) (w 0x25ca026c04d0456 0x241c10a804d040a 0x233a026c04106be 0x1b7c026894f0582))) (q (q (w 0x1041af80b51326 0x10604089070c72 0x261c026c4c313d1 0x18dc6fe419f8a9a) (w 0x37f2102cddf0102 0x25ca10ac98d0c6a 0x1ae402b4205840a 0x1b1c1f782268457)) (q (w 0x18d430d86a30cf6 0xd7c6ef822b131a 0x8144218811129e 0x67c4b942279326) (w 0x8143f08ddf044e 0x246c6419f816a 0x1dac459886f0696 0x233c3ce8b15059e)))) (q (q (q (w 0x263410a86350f12 0x67c05a89930d72 0x2044908ddf129e 0x1ffc6c6419f80ae) (w 0x89e0e28dc0840b 0x18d46e38e0910de 0x22cc6c689b9130e 0x248402b834b040a)) (q (w 0x214c37e819f0082 0x854421898d0c6a 0x31ec56e42058102 0x38241ff82b505ba) (w 0xd7c4c686af1326 0x2ab44218205130e 0x10404086dd042a 0x263431a819f00ae))) (q (q (w 0x8163728986833f 0x67e02b86b9033e 0x261a11dcd7107fd 0xb5415542558b0a) (w 0x243c1c288df049e 0x354c12a83130cf6 0x264c4c288110c36 0x1abc35d8205042a)) (q (w 0x7e402b80410102 0x8ac4c68635033e 0x264c7048986840b 0x814115898d07a2) (w 0x18d404082c900ae 0x8141e889930dbe 0x816115898d00ae 0x22cc4c9859518d1)))))))) (q (q (q (q (q (q (w 0x5a60b48cf88457 0x956266855713d1 0x11a20dac2cf0369 0xb34163816904aa) (w 0x224c1b28b8b0db2 0x186c0da886f0012 0x262405a89930456 0x204490896311ba)) (q (w 0x8144a78ddf033e 0x1f843c486350c06 0x8544c388431022 0x8146ef80810c06) (w 0x233c19c88568013 0xaac15a89730c6e 0x7e4500808904b2 0x377c4a78009131a))) (q (q (w 0x15c020819f040a 0x2822004c9210102 0x119c41c40418f72 0x244c740578c76) (w 0xf541e98cb88013 0x2d6640891a8103 0x1b2a0b4c4670ae9 0x17c561419f8592)) (q (w 0x30bc5bd80d309fa 0x6e401087d71a3a 0x5ac5c88a090e02 0x6d64268859087a) (w 0x8162a785510f41 0x1e8210ac09110f9 0x2132115c4c1097a 0x282212ac6e10b2a)))) (q (q (q (w 0x18dc60d425d9a86 0x9a418d8ac4851f 0x3340a1821f0036 0x6e0dd814507ee) (w 0x29b2066c3b9033d 0x377a0a1c4cb099e 0x39ec1ff414595f6 0x124c2338214833f)) (q (w 0x21ec4df897f1492 0xb261bd8dde843f 0xc260c181870fdd 0xaac66282791cb1) (w 0x29fc3f54313864e 0x124c4ce878908ce 0x1aec1fb89bf0ba6 0x32d44bf895b0d72))) (q (q (w 0xacc1558089056a 0xd7c0088af9136a 0x95c638835d05f2 0xb2663882c9041a) (w 0x2a4218dc20d16ed 0x2be42e9838f9916 0x31c41bf8e59049e 0xb2418087ef05f2)) (q (w 0x3962164c6b9041a 0x29821b9c37306fa 0x6c1f942c98592 0xacc05082e68037) (w 0xdfc72c437d9a0e 0x1ac69c444986ea 0xc4c69783af0612 0xd4c4da86bb170e))))) (q (q (q (q (w 0x93c0f882c906a2 0xc4e38e83098892 0x1484164820d1be5 0x1fba189c3130ba6) (w 0x263a1a9c1290256 0x1ae416483530626 0x11266ef8b3e8627 0x21ec23388a11b21)) (q (w 0x10844ce897f0926 0x17dc35d80890142 0x1ae44df85d31522 0xc4c12b82c9020a) (w 0xb26106830917e2 0x1842184c3b91475 0x5ec4a240bd817a 0x2d7c3ce4313933a))) (q (q (w 0x1a4c1788b4e88bb 0x11fe160829888d3 0x101224cc6d71a4d 0x132e1bd89170e0a) (w 0x33f4267ca3f160d 0x293c2e544e985e2 0x28fc0de44fd8a6e 0x218a287cb0702d6)) (q (w 0x14da28dc5cb0eca 0x1424340458b895e 0x210c1dc80cd0d8e 0x1bfc403466f9bfa) (w 0x1b6631b89808d03 0xd8c1da83970371 0x2a544ff811506c2 0x377c3ce8857119e)))) (q (q (q (w 0xecc37946db87da 0x1bfe0d9819d073a 0x2e445a985fb1661 0x1e7438188c50dfe) (w 0x26c37fc3ed1bbe 0x1b6c1da8363012e 0x37f43c483f507ee 0xfca382c3ed1bbe)) (q (w 0x85c10e8347072a 0x6da1cac3ed1bbe 0x1ca4325471d820a 0x1d9608589fa8e53) (w 0x36823e0cad51301 0xb740e346818d02 0x57422c8ae08fd7 0x2e40ae445982b2))) (q (q (w 0x27425b40b982be 0x26b45f489828fff 0xb3c4ee8b809073 0x35246af80a690df) (w 0xbe475188470272 0x9d243ec3511556 0x53c09786b90a7e 0x4e46a48d5f174a)) (q (w 0xbe41808303108e 0xd44555803506aa 0x1abc580413990fa 0x34b209cc3030272) (w 0x1cc4556864d1492 0x338424985f90376 0x1fd415a82c90d72 0x2846ef8089020a)))))) (q (q (q (q (w 0x4e609c835506a2 0x14d20a7c4c31079 0x23ac4ce487d9712 0x261c2db89949127) (w 0x1a444f645b79356 0x22864d5898712ee 0x112459c2c115b9 0x1ae413a48c58d22)) (q (w 0xc0c1aa8a79007a 0x304c2b1812e91bb 0x354428f8d64825f 0x158e6ef8a088a3f) (w 0x13ea078c0f11351 0x4e454845118a22 0x4e668c88dd04ae 0x237e4df830f1339))) (q (q (w 0x1f344d3830f1329 0x17da187c09d11be 0x3544351867706aa 0xc0c35785d306a2) (w 0x55428c810291d7 0x147c0d781ad0d46 0x35ba0aac2f90602 0xc0c35782f906a2)) (q (w 0x388418b8aa08a33 0x36141ff8958862f 0x285415a82c10b66 0x27418b830f11be) (w 0x1d9c0db430f96a2 0x22c44c1816d15a6 0x19ec558830f12ea 0x108433b86a30d76)))) (q (q (q (w 0x33042fb85f9020a 0xc3e00585d31ada 0xc3c0c3807d02a9 0xc0c4758519108e) (w 0x2aac46e835505f2 0x1ae4357813906a2 0x256c70f83f48273 0xbe6653897e82ab)) (q (w 0xc0e5be85110d45 0x1ffa09cc3a30271 0x3832187cdb1150a 0x114c1fc43179492) (w 0x29240a981ba86a3 0x12d21d1ccad0112 0xdec3fa43f98a4e 0x119c3c6445385aa))) (q (w 0x284228fc9a70a33 0xb743fa42238446 0x12e2c2804a8a4f 0x26b44bb80c3116d) (w 0x2ac449e8995134e 0x22fc04e88928187 0x24ca3b3c97f138e 0x8938d6a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,34458333872119706083049519),(3,3874194599633979097127),(4,14362787926),(7,68915892990009263676293288),(9,1026919682631073931),(10,1026919682631073939),(11,810742502202146832),(13,29233222134318968871025431756740292259702395551754),(14,16616688727486171559200523809223426057),(15,133048893849655),(22,127242025229758921382625287),(23,264946674421302480245042307086),(24,109962371203209),(27,101167351849095),(29,1053959972763656298),(31,118761685573767),(32,184176788553838),(33,133605495619799),(34,16241320050),(35,124524082295756912182534192),(36,105565264421038),(37,38690238395625053528645649),(38,12987084350772745011279),(43,38689980145717118780432426),(50,19608445677404839436187844235923701806),(61,869295341987176495),(64,68915745429563624255717533),(66,8560262133286075433112),(79,1582191371073917348503010435743750),(81,133606233612469),(83,11678122127),(84,117659959230615),(87,11806740436282249846844),(90,13577668429443907780662),(91,106115490029744),(92,65288783350142316842197135),(93,1288149352678555662),(94,38689980154724318504894506),(97,76170960693835117894565935),(98,37783285817038243728547900),(101,309515236545801054768156917789),(102,316950433342847364270152753211),(104,4722659249834464329753),(107,16617236416925606785221221818539524102),(108,117660630597718),(109,127242468005662085500534803),(120,117657945636953),(122,133605159788725),(142,118477903405421912725274630),(151,8412692690891015602310),(152,13577366650333038239821),(153,12618090910408166268998),(156,102816619585687),(158,71947061692664873258269826689886601230),(159,100953865974729753972301838),(160,8965982360984378499136),(161,117269494288329120636485649),(162,101166680899713),(163,123314123386405014953541657),(165,15167987758),(166,827009236169488605247933964302),(167,37783285803524145438908464),(168,34156213043629598735458346),(169,1292603468309823568),(170,96723363592960382543462448),(171,139104462192730),(173,1855545173246148655),(179,8782736489774992840212932943273998),(180,12765628834200420999194),(190,4058499894839557144590),(191,11585037196439035723823),(192,1825580289944514897476308764278790),(197,12987070839973862924367),(199,68916815309192502525001883),(200,119859250954395),(201,3383607),(204,86744818175206151246241818),(205,128655746261056),(206,14351864157160289263626),(207,7121289990349050462352),(209,1089987120515678387),(210,128657491091546),(212,118759538204838),(218,174244180207770994531759689276555903909917),(219,19193348118),(220,19193348110),(221,19193315342),(222,157231907782670),(228,515041091276092816812334497928),(234,91819019944070),(235,64986515114354248252702858),(236,98416089710726),(237,71032767692543465094471831),(241,14905419600110310195234),(242,12987084350772745043985),(243,95117554827398),(244,99515601338502),(251,23757471843),(255,1324083581899038726),(256,1324087979945549830),(258,123314123386405015691821122),(265,819750800968704134),(266,4058644027621966561297),(271,8633724806421572968474),(273,4722897968104921849870),(275,869298093920821393),(277,123314603015258981840576578),(278,1089973376486105234),(279,1017922379652120710),(281,62871485144761566481203340),(283,124257230577833),(285,8412584595705543647404),(289,972895729361543321),(292,316946806048821128527683649583),(293,10994736874783114616842),(294,10994736881380184383498),(298,4612217503663067365405),(302,38689980154713872406200342),(303,1053944578930204810),(309,25942769225122153660684405521167855167062856146970),(313,8929061901823307538601),(314,133056612057254),(315,35967941462492770755461134),(317,124257096310953),(319,827030392408698243859526311950),(321,60486364449180741304786930597185814571),(322,968375087236817043),(326,86744523027300971893350426),(327,4722897969754592182351),(356,102816619552880),(360,2271877479334687806636249575604240),(370,1067450430144184464),(379,4317051569788667977746),(380,105558351159343),(385,1089990970752565394),(387,1089973376620331187),(388,309512818472836928721450778650),(389,118209849516185),(391,4058639521273291857942),(392,3874140545991747928098),(393,119859250593819),(395,1179729),(397,106115154436246),(398,4058499894839557177358),(405,12322920481182758518831),(411,12987084341976249262157),(415,71333523232276441975726225),(424,15638077643),(425,968374535333167216),(438,1058442681200779430),(441,833266547921461360),(443,106115154436265),(444,114856586921469712085499964),(446,58034896476640604400697483),(451,1026922431410167961),(455,1017914132845117575),(456,1950106471165780006),(458,6491138631658601492537318637396009),(459,2028404386283927211470834052063238),(465,4766799586047627235094881305853974),(466,12987084357369814802520),(469,9039773891463224869008),(491,1139514620849135674),(497,127558047432916),(498,1292603468309790800),(504,1053959970750283865),(508,826979915844452123267624984590),(520,411079378153817808309071771250501725012002),(521,14794739153262386675778),(523,10588940058398791647246),(524,3874140543242431954978),(529,2596457949944790084557275786829903),(530,1445705513467076655),(531,57496048109919429514990073788015788054),(532,846849518679326666305661681736),(533,1468220762355195910),(537,1765436345381347334),(541,1558296054712647739),(547,4169450606599229603919),(548,228711304446062),(549,127558517203158),(550,128107534688406),(551,109412682498185),(552,111829918476942290041921591),(553,106115154436269),(554,38689795628726339617808406),(555,1098999819476074648),(556,564567458592767445992035500180),(557,1049431081818857606),(558,38689980154695727981051926),(562,7896044216647773003834),(564,38689869474233485082574874),(566,1558304301049856011),(567,4612217505310187151407),(568,15827837887833084313622),(569,12175328519691929477130),(571,1288149352678023190),(575,91278068840496857342099494),(577,123615100178949695544049670),(580,1427417853497764600781885775894221886650138658),(585,1917039),(586,29058318350),(588,109412398897132852944322602),(590,128103306305670),(591,38689721841752244608426010),(596,157234122432526),(597,1288079524898250777),(600,12322920481182758551622),(601,12322920481182758551566),(602,12322920481182758518798),(603,12322920480632667160590),(613,1135013221520302240),(615,1292601816491900957),(618,1022662089173419219773559267362),(619,1712272),(620,8633913992795529773222),(627,12470404365078758055954),(628,4612203964823819755545),(632,1094495120471548054),(636,8043744303020015943879),(638,2393609086039510827764083023339542),(639,977373488317800582),(643,14020088509750865256508),(645,4612122917624391098390),(646,604188189753717388217981264050),(647,4611951758295139794958),(648,1103514964244193426),(650,2596457949340253374254621141884954),(651,1135041812513890484),(652,33249408052505628006105102),(653,316950433231964210904212889622),(654,316948317427501595750008479770),(655,579389187387782104659186106382),(657,105562780344367),(659,869295895434616977),(663,11437499272096421175334),(665,12618104419557713788998),(666,12618104419557713788950),(667,12618104419557713690646),(668,15570616391),(670,316946806270213587557929050129),(675,1288149352678916118),(684,247614909629780805311978291224),(686,118211795427475),(689,235308374212718),(694,157233853972505),(695,1558296054712647754),(696,1558296054712647706),(697,1558296054712582170),(698,1558295504352788506),(699,12322906976431257542726),(700,13023896755983721480206),(701,4169401058206027431983),(708,4722897968103177027640),(709,846786654278452288556441452559),(712,13577312602188029632529),(717,7674638247921580048399),(718,1026942225773822109),(719,118209782366361),(721,11142630618130907742222),(722,1139536064882999453),(723,114852675792886373922201692),(724,309519165923766794971609792538),(725,34155733486838173957218329),(726,4169450606599229636687),(727,4722803382066648162318),(728,316948316947800696835816341526),(729,4169401060405050466326),(730,4722803382616403951638),(731,599228873366940919434832134166),(732,57491443542417847953778846112267059206),(733,316946806270182057412131340302),(734,1288077327485755417),(735,391843957598208014),(736,4722897969753383714833),(738,12987084341976316444752),(739,1585337444088905816),(740,1585337444088905808),(741,11437499272096421175318),(742,118760209195168),(744,23757406307),(745,16242262243),(747,11806479192865622130736),(755,138554371817644),(761,355810761995763734),(765,14351864159359312551942),(766,197919140020264),(773,100949364658410351719751694),(782,1288079526509109295),(789,277331515939561726010775109666),(790,307042076882487431396084695084),(792,134702658117778),(793,130307833110700),(803,531486882799255599),(813,66496823744058005491163275),(814,896306371543924372040243961903),(817,111829992268435379385491543),(821,1135026965348057115),(823,61811698261948532843218097979414503476),(825,134704335896755),(826,1094499516370313382),(827,14564253847),(828,96768164479022),(832,316946806196395076168551202863),(833,921139219441961295988102955058),(834,139104530268344),(839,95667175825457),(843,1751965683640090678),(862,1089977225179488425),(865,38689980141187678482087983),(871,1441214007528063023),(876,133048558297199),(877,19608344250491868340519956898031878158),(878,233105055989870),(885,14351864145614343323654),(886,1562811199614845007),(887,14499438098204019736582),(888,4058495388490882269198),(889,14315123789751604543522),(890,14942159955973048975366),(891,15089733908562725388294),(892,15089887040847405711394),(893,1288094920208867342),(894,3449143),(895,10779801252425242423868288833436648082124751060998),(896,3514655),(897,3547451),(898,19608344250495797386354216387526131746),(899,14499591230488700059682),(900,981902378725490711),(901,12765709902292852555850),(902,2957581),(903,9924645567924050935814),(904,13614192566342427131918),(905,837768498281513018),(906,37783101309056862374191133),(907,3514641),(908,3547409),(909,14647165183078376472610),(910,19194372122),(911,837722862441324602),(912,64986847178252377344000064),(913,3547417),(914,1396163716999209010),(915,3416349),(916,2596428236965737206661004799639566),(917,3023135),(921,7516577807),(922,20771601320688936396858768691420422191),(923,128651249950816),(924,14499591248083033849922),(925,12765628834750780792858),(926,1765476482522202166),(927,124258102993071),(928,139104530137272),(929,3186983),(931,684609272277508120),(932,12765664862997775466522),(933,3219755),(936,981886977240703003),(937,1292583126337929242),(939,3481903),(941,2596428236965589632691370880974862),(943,8412584596254762442891),(944,11806353092076122857497),(945,11142617107332092706830),(946,38689980154715519794470937),(947,9298212975319656038447),(949,3547447),(950,247607352773352924822072737816),(952,3350841),(953,3383611),(954,1010270902270508675781376770098),(958,111234162448364260909916233),(961,124257096294505),(962,3350845),(963,80273610948675),(966,4058644027621966561294),(969,3547457),(970,14942159963120948363279),(971,53199119357155448965939336),(972,1837534076560130102),(973,14647165200672710262850),(974,237503102500974),(975,14942313105852063088706),(976,15052993570294320398402),(977,3187015),(979,837732760126152755),(980,3219811),(981,127557845295161),(982,3219787),(983,15827788350986566361114),(985,3023183),(987,3481935),(988,3514703),(991,3187027),(992,133048558166097),(993,503638508470532683601980978314540155732002),(994,3383639),(995,3449175),(996,3514711),(998,4169432588352093806640),(999,2842945),(1000,1414190210337841178),(1001,111225787599529900205940815),(1003,3514715),(1005,2515266406971510306941989988876316),(1007,80273610948709),(1010,7708172398800220013494626989596701),(1012,316945899096161463729109155910),(1013,7121240445804004737176),(1015,80273610948720),(1016,1053922586415644778),(1018,101167352119471),(1019,106115422724249),(1023,12322920480632667160623),(1024,3416427),(1025,3481963),(1027,111225344855148633803726895),(1029,8338905698653191405622),(1031,157236001693722),(1035,103915594293390),(1036,119853277724753),(1039,3383667),(1040,3416435),(1041,3449203),(1046,13761568335255637671942),(1048,4624867290104531573915252033724550),(1049,9298249011815740006550),(1050,4612217503663067455576),(1051,4612217503663067455568),(1052,12323560016521382674446),(1053,2842959),(1054,4612217505313005895728),(1055,15570763893),(1056,202866002714646),(1058,38690238436157450242162748),(1059,1026919683100868776),(1062,4722897968105324773456),(1063,11806492703664504242205),(1064,93696104969681552925835286),(1065,230906032734318),(1066,981886983817609243),(1067,576525630871617550),(1068,4722897968105324773464),(1070,8043483056850581823504),(1072,869290946692645017),(1073,11806492736650255753272),(1077,127558516924462),(1079,38689795547648900666179601),(1086,292188912363266070676924416022),(1090,810742502202212376),(1091,111234457636801837042999341),(1097,133603548201018),(1101,125906296438807),(1104,8929187972370867281942),(1107,409872651033993230),(1113,111225787599529898595065903),(1122,16241320023),(1123,34156213174251582262738961),(1125,819735405792378934),(1127,4722897968103176994864),(1129,864771402066083904),(1131,316946806270231592609046298672),(1133,80273610948686),(1137,981864992377716826),(1139,80273610948704),(1143,8633913992245169700879),(1145,1288079527045947421),(1147,940905160060981640721525850171),(1149,1135006073687965820),(1151,1909594969401598062),(1154,139102717935797),(1156,123616834470152191827386402),(1158,157236001693710),(1159,7464530907220593582497019481407596),(1160,869298094524833937),(1161,9334921796642577694864),(1162,38689795660247138023440431),(1163,106115490046112),(1175,202868486226030),(1187,38689980181750315121000498),(1253,783705507583754289),(1255,4722803382067185033238),(1256,12322934001327489499206),(1258,3383583),(1259,2629919),(1260,109412398870107956041179215),(1261,38689980154698477364199450),(1264,4722659247634971279374),(1265,102261024579611),(1266,133606435258566),(1267,3383599),(1268,1585337444088873040),(1270,576525628791447574),(1272,35365286459720864111280180),(1273,10552519447662490509359),(1274,4722897968105324740688),(1276,15369420974),(1277,4722897968104921849878),(1278,4612217505313006092368),(1279,3547423),(1280,1058448728514674830),(1281,309519165923712734181814820878),(1282,391843957598208026),(1283,981870488190722141),(1284,235304079245422),(1285,1540348728224276502),(1286,864776897878794299),(1287,1585329197751664657),(1288,157236270161934),(1289,11142315338119512449038),(1290,4058639521273291685902),(1291,869295344739156113),(1292,1288082823433101326),(1293,2629947),(1294,37782510824073876493189162),(1295,127558516924591),(1296,127557778735257),(1298,3121505),(1300,1414180314800414770),(1301,3514721),(1302,2892097),(1303,37782510941179012280967216),(1304,1139516820879220896),(1305,3121473),(1306,707150362641645626),(1307,3383643),(1308,2892123),(1310,3416379),(1311,2580767),(1312,869298093920854161),(1313,106114214789265),(1314,1134987379708313724),(1315,145657470096019569166547312004427082432546),(1316,9664471121),(1317,1094495120471548102),(1318,34156212980574255545892878),(1321,10588962570899571654678),(1322,2547999),(1323,106115020226720),(1324,3547439),(1325,869290946961080477),(1326,1139516820342284448),(1327,1135024766056366199),(1328,100617260753046),(1329,11585073225236054728730),(1330,1134992873239355453),(1331,3416445),(1332,134154848501913),(1333,12765849529274463830094),(1334,14315123807345938333762),(1335,12885811264),(1336,7121294487350735511648),(1337,37783101309046414865981457),(1338,3579082729848245289008),(1339,986407080079843475),(1340,842273747645841542),(1341,1089988770453708864),(1342,316945897915443724627797655566),(1343,3383631),(1345,3416411),(1347,4058644027621698125841),(1348,133605159870645),(1349,2515266397298923014271456770277404),(1350,4132566112455113228302),(1351,127556637876399),(1352,100617059385486),(1353,1134992872366907451),(1354,4722897968103177027632),(1357,9298212941231439749181),(1358,7084333421016293834774),(1359,66196252509633430609363084),(1360,119857237196827),(1361,842269899086766219),(1362,4058499894839288709134),(1364,8633913992245169733770),(1365,1876152),(1366,3481969),(1368,138553096110173),(1369,3383659),(1370,94905289007684416478355482),(1371,11806492703664302841873),(1373,3023211),(1374,3288653839),(1379,91277958146518317667762190),(1380,455612715245090992391564951686),(1381,316945897915443724627797688334),(1382,1585320401054597185),(1384,38688024574646132289126426),(1387,157236270161942),(1388,96723363020950448678305840),(1389,14020088508102268911676),(1390,13577366650333239574576),(1391,7084252354570109820987),(1393,874050954341932649719884644432),(1394,864790646137094288),(1395,100615380688935),(1400,869295894897729693),(1401,58337054090517623562469515),(1402,1135040162575352020),(1405,106115221528736),(1407,119311374540934),(1408,138554707026089),(1409,118761685459079),(1410,1414163272303001629),(1411,1414199006430904349),(1412,123617277192009961460531234),(1413,38689980154716071697989658),(1414,38689980141205272815878223),(1415,1026942225639629000),(1416,2028466290842674116885172300431375),(1417,579412158749395354220035964975),(1418,1441220604597829661),(1419,38690238400125353480118301),(1420,96768768483463),(1421,16617114724944771795730637837180223498),(1422,12765709902292852490266),(1423,869298094524833945),(1424,3948040130970779885582),(1425,43526052309508717474701334),(1426,1089973376754573481),(1427,118207567044691),(1428,157234122432534),(1429,1288082825849298958),(1430,38689205310399632647012378),(1431,138546787508303),(1433,869295345544462493),(1434,4722803380417380696086),(1435,13577312604388730871887),(1436,61057026490673648194666635),(1438,1139516820879220912),(1439,228707009478766),(1440,38690238445171796658028573),(1441,517250467903342506548398626695164291776578),(1444,1825612478804273427330400673480719),(1445,16912490574),(1446,106114683740217),(1447,38689980154697927004340250),(1448,909359),(1449,38689980154696278072508438),(1450,118761685926023),(1451,106114483200145),(1452,309519166034501296561142063152),(1457,453138950417657039242796687386),(1458,828762946549137542),(1459,34156102444244244965580829),(1461,824256049930616982),(1462,116010826260627),(1463,15168372905),(1464,38689980096166526957723670),(1465,15168102569),(1466,127558517178568),(1468,11585037213481465954351),(1470,1089990971155439762),(1471,827014672461802074852372824078),(1472,157235464585233),(1473,8633913992243559088167),(1474,968376736571383955),(1477,35667370399212678429409305),(1478,14496899225),(1479,118211594346631),(1480,576525630871650326),(1482,17780452848009533727295386665674227718),(1484,124259243778183),(1485,940873120095320660024565923891),(1486,8412584595156324769967),(1489,269902967976462551764787347462),(1491,100067437764751),(1492,193140409413007300944476585990),(1493,138554169466976),(1494,14497022069),(1495,14496473145),(1496,316946806270213578210536783920),(1498,1558314196654506013),(1500,1765458337761648646),(1501,118761684885575),(1502,842259452384034894),(1503,8929206035155875692742),(1504,15168364745),(1505,12322920488329584156742),(1506,67963555881682433734205539306254295058),(1508,8929174493463661822102),(1509,6775141881294957427093696311558214),(1511,100949475383920686996774982),(1512,163421989308510949497330810886),(1513,15168250022),(1514,539798077492276698971864784918),(1515,29319808829428677921341469),(1516,12987084357369814777885),(1518,118761685434503),(1519,55616380669045303061651592),(1521,15571107911),(1522,111229513841833338821271623),(1523,4612217503660919709744),(1524,12322934001327489499150),(1525,1089990971088363721),(1526,118761684885527),(1527,13651694112460170485810),(1529,56825306493165181198278796),(1530,14497013929),(1531,16616688715104353277841031299877453839),(1533,2150183021712667094620374800023562),(1534,309516747813895667779646275624),(1535,139103791669429),(1536,106115490046128),(1537,10552357348864445505583),(1538,4612172460518827057181),(1539,1044959370579132584),(1540,8929061901822569136274),(1541,14430052502),(1542,842269349062525062),(1543,12618090910408166268950),(1544,1585329197751697487),(1545,125358889951436),(1546,118761685704839),(1547,968382784086392978),(1548,4353683833214512341006),(1550,38689980154698477364133914),(1551,106114684551321),(1552,127557845917849),(1555,14497095849),(1556,1666396741031313443),(1557,11585393033590585540658),(1558,38884381549102805915778324874065657998),(1560,1089995367121346729),(1561,972895730300936330),(1562,124256626532487),(1563,128655075172406),(1564,37783101309046965024546833),(1565,15089733922307694616582),(1566,14020966716625669070901),(1567,117269494144196338226946082),(1568,4612217493215559245871),(1569,14942272563556993163270),(1570,11806492703664504217625),(1571,122105197422654854925770786),(1572,819754099772031030),(1573,12214722614),(1574,2064513),(1575,70730278001252019729522835),(1577,262466865186225991416331493382),(1578,127558516859049),(1579,96218407903275),(1580,1927605519083380801),(1581,7121294492848293650486),(1583,100062068351030),(1584,96768768688297),(1585,7121294495598012334134),(1586,157236269916174),(1587,8006855301971831169081),(1589,98416425255046),(1591,73450656243293413999018188),(1592,101167352111254),(1593,788210208669253766),(1595,1053944573828915243),(1596,124259243704455),(1598,1026938926769209543),(1599,125906967773336),(1602,116561924391024),(1603,16912449647),(1604,91277958020411480787435537),(1605,15167774855),(1606,972895729025728659),(1607,104581381609640741120475162),(1608,11585118260682304167978),(1609,9664061455),(1610,111225898279992691517685777),(1611,747772002948441358651084890154),(1612,1540279456911474743),(1613,102265051004955),(1614,102265051283483),(1615,981902378725728346),(1616,15704383535),(1617,111225787599531549741875280),(1618,63145347830456800377835441619514777626),(1620,73146875099735434166681735),(1621,105557411618831),(1622,1058442130840731787),(1625,8412584591307564245134),(1626,68915892971992665942253714),(1627,15704383567),(1628,8412526042313250930856),(1629,56826413423925238221193362),(1630,864790096045736000),(1631,8043645166094993940544),(1632,124259176595590),(1633,133606435258534),(1634,101716571013289),(1635,15167963207),(1636,6862977020473640075402),(1638,8634058096986408353871),(1639,837755298839748666),(1640,34458075653716626754568226),(1641,118761685377159),(1642,827014675118191768261771051022),(1643,968374537145409671),(1644,1134986279256711183),(1645,56826413423925238221193367),(1646,869297544769216672),(1647,7969961829223346929810),(1649,909419),(1650,111225898279992691584794671),(1651,1053944579802652841),(1652,1139516821147680944),(1653,414381199000559638),(1655,8744810635517526139046),(1656,15168037033),(1657,869297544702066861),(1658,9335151509361906786461),(1659,127557845917879),(1660,4353927050686953619521),(1661,9298212923638247186507),(1662,1288061932712206361),(1664,4612217505313006043178),(1666,1139516820946280621),(1667,96768768655499),(1668,8929061902373466046630),(1669,38689684948264097189388347),(1671,100059182391311),(1674,119311374590104),(1675,133055538454729),(1676,1425454),(1678,38689980154718820477018138),(1679,4722897966454848798737),(1680,96768767614991),(1682,38689869474234035106930714),(1684,56220806572756884875763734),(1686,79172421288017),(1687,824254950485975175),(1688,101167352135855),(1689,190773858320494),(1690,129666223359703027364331542),(1691,109411845440759198718222378),(1693,792729752825946256),(1694,133049564938337),(1695,96768432914478),(1696,68915893012529460567990440),(1698,124806650757288),(1699,8412557571359201657000),(1701,1135041812513841332),(1703,100059182145551),(1705,106115489980585),(1706,15089733908563463725062),(1707,123615100178949695544115210),(1708,842269349196734606),(1709,106692315775975040330727453),(1710,106692426456437832179646511),(1713,153824247165813226898073070772647151149090),(1715,8965946382771606093992),(1716,968375087236792467),(1717,1292583676697788442),(1720,8412584594056276205740),(1721,104581381537580950206963790),(1722,124806986391724),(1723,8633895931661332865078),(1724,1053941280395296874),(1725,1026919682631098536),(1726,98967590600782),(1727,828762948898177171),(1728,119857236893723),(1730,119853948862539),(1731,3948017612972643278870),(1733,824254950418817166),(1735,98967590600800),(1736,157235464552465),(1737,963872585039691799),(1738,33248817612562486891200526),(1744,11806492730053185994799),(1745,11806492703664571342873),(1746,197919140020263),(1747,106115154460838),(1748,968367938397724810),(1749,6442835983),(1752,157235464757270),(1756,15704383584),(1758,1876184),(1759,109412398870107956040917039),(1760,869298093920878737),(1761,869297544030847121),(1768,2373324208112046637570628149190690),(1770,139102717911193),(1771,123315045737123898500644930),(1773,2028448957264014187361745726824454),(1774,11843327642267988451354),(1775,1572993),(1778,6863017558368784269427),(1779,27112915043),(1780,10588949062300115591190),(1783,1324083581899038743),(1784,8560307163784455504039),(1788,819708463931842614),(1790,227057742037102),(1791,124259176595599),(1793,104576695564622343550132250),(1795,212947450041573385342862573574),(1797,9298140877039728304144),(1799,37783285789990254262239274),(1802,96768768655375),(1803,106115020071065),(1804,1855545175393927247),(1805,20771215915288153484462606280588328994),(1808,119857237327899),(1811,4612167953620597448718),(1814,11437733491712637460530),(1815,10884029392041627942946),(1819,42885315960879),(1823,837769592356388891),(1824,66498483964537087903039633),(1827,289712427452832603640900894772),(1830,133605159772313),(1832,128651249950798),(1836,98967590600816),(1837,9298212975316300472413),(1838,41875144472763757057525538908229812372),(1840,133606233538741),(1842,1026919682966642856),(1843,73148424621736776397291639),(1845,70728875764939349811650614),(1850,1053944574902657067),(1851,10552672637127211581454),(1855,102258474082319),(1860,708160039082574618359302152209),(1862,708160039082574644748722233403),(1864,981883686357368922),(1865,139102717927605),(1868,1134992875521319005),(1869,9298122867041077305433),(1872,106114214764689),(1874,138554169466958),(1875,8929075414271926919334),(1876,114857251076315608934629436),(1881,869295894763380881),(1883,8043649714780571410522),(1885,1139516820946133137),(1886,4243161012903638163478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254c46ec5851a15 0x231444986d71bbe 0x237e4ea871c9127 0x12d2475c6b51189) (w 0x10fc1884907898e 0x186c45986491243 0x1d341008001049a 0x864383871b0e8a)) (q (w 0x36840be8aa50782 0x1cc455682c10d9e 0x60dd89d50f12 0x3512383cd4f10c9) (w 0x35d410485eb1cc2 0x1d3633b85f48bd7 0x17ae6ba85eb0ce9 0x2462000ce7f0001))) (q (q (w 0x1a8a33ac69506ae 0x125249cc8c50ce2 0x1924548881d0112 0x25763fa82b504e2) (w 0x17e44ae80011a31 0x233434a89190dae 0x4143a68261127e 0x39fc09e4001928a)) (q (w 0x1d361608649103a 0x186c49c800106b5 0x1a5448c8675128a 0x646285d51286) (w 0x6ec00d805d0c19 0x1e4c4ff87231566 0x11942e387ed0fc2 0x24d446686d70b0a)))) (q (q (q (w 0x186c49e888b127e 0x41c08d9306be 0x250c34a89190bd6 0x23ac2e788c50baa) (w 0x25146ef85211126 0x4f4402400191d6 0x233449b8e7f13b2 0x1b5c160893f126a)) (q (w 0x23142ea89430b9e 0x410689451a32 0x1a5448c88931bbe 0x143407a400191d6) (w 0x6e1ba82fd0d0e 0x4f43f6818b1279 0x24d446689371cfe 0x287c68c82c1127e))) (q (q (w 0x1a5448c89450dae 0x24d4466874c81eb 0x322c664450d927e 0x17ae1068cc10016) (w 0x143430d86b11285 0x180438985eb1a32 0x251400d80f50bf2 0x377c47589190002)) (q (w 0x231434a85210dae 0x14da000c8930ad2 0x8ea00dc553021e 0x3d61578d41049e) (w 0x8ee48b83d10995 0x1adc4ba8b2312ed 0x153433b85f70ba6 0xb6465a8d670352))))) (q (q (q (q (w 0x4141bd8aab05ba 0x8343fa8da701ca 0xc6c1bd893708a6 0x976462825c81cb) (w 0x26a44e586391549 0x3a9c13c8d668637 0xdec50b8917080a 0x133c59444539b4e)) (q (w 0x133e5588ada8997 0x143668c807b12ed 0x1b944bb40e581ca 0x3002072c0e512fe) (w 0x141a2f5c3df05be 0xe7432cc43b0cb2 0x1cb451e8a8314ce 0x19d62c28a1102f6))) (q (q (w 0xf6459981c3033d 0x1abc072419f86e2 0xdc4626850c86e3 0x3941bd8aab173a) (w 0x4e609c835a81cb 0x33c21b8c37b1b4e 0xe043fa43d98ba6 0x4e609c83568a1b)) (q (w 0x7a1abc4c312f9 0x1b845ec401f8d26 0x1c4e37188628d0f 0xcaa391c6e71b41) (w 0x1b940f2432b8c7e 0xe9637083a483cb 0x241a3a6c63f0ffd 0x1a5400d47ff8c6e)))) (q (q (q (w 0x136372804c8037 0x114a023c6e5008d 0x1b9429e44538476 0x92637282488a7b) (w 0x313a422c6e11089 0x32dc5bf40e781ce 0x16ee31b85ba90c7 0x13f2449c1cf17f5)) (q (w 0x1ba434044fd8d22 0x1ba631b87288d03 0x3aa228dc6e30a35 0x1b845a047299696) (w 0x241e3738bb091d7 0x11523adc6390eb5 0x1b9c05744558dca 0x35e20580d6815f))) (q (q (w 0x5520a8c63702a1 0x1cd423741559bbe 0x127e36a849e8e6b 0xa0a48bc639192d) (w 0x1b9c48a426784ce 0x135631f84d48507 0xfd2211c63b0845 0x1e24373c3ed1bbe)) (q (w 0x34da48ac1bb13aa 0x18e423f49398c76 0x14f631c853c88ff 0x3322ddc6e50b75) (w 0x18d406240cd8dc6 0x1b8e31c8a4c818b 0x1452147c6e5051d 0x377c54e45158dbe)))))) (q (q (q (q (q (w 0x108e348842292bb 0x34624c8c54d0099 0x105c0dd49b9813a 0x273615a8e14882f) (w 0x26b23a8cd810ea1 0x1af24e9c6df0dca 0x1af61bd86010d0a 0x3e1bd8aab001d)) (q (w 0x277600786af0d79 0x159c35586330da1 0x115e1bd81c508ae 0x17dc35685cf0b6d) (w 0x41433b82e905fa 0x244c638820d1a62 0xf6c2ff854d08ae 0x27743458bff120a))) (q (q (w 0x115e29086e506f6 0x28c42b3c6bd001d 0x274c22b823b0b6f 0x18ce38081b888af) (w 0x21cc49e8e89038d 0x1d6438086e501ca 0x1abc68481f9053a 0xffc68c82b50d52)) (q (w 0x1b542f583df1a0a 0x115c0a281f1032e 0x1b7c37289ad06f6 0x17ae3578c4c88af) (w 0x2cf41ef86bd1b1d 0x274e3728c4d1802 0x284c53487eb1215 0x1aac00789a70d16)))) (q (q (q (w 0xad449e837b0d7a 0x1aac50989a68fd7 0xad43f58d051a32 0x12a4398875713a6) (w 0xdec626893d130e 0x65c22b85eb0dca 0x5142db89ac88af 0x1b941bd84570476)) (q (w 0x34144dc44578dbe 0x21ca3f5c37b01ca 0x274048890b1b16 0x26e2485c08901ca) (w 0x1aac3568ccd05ba 0x242c0078b3d01ca 0x1b7c37289ad0fd6 0x39222bc19708ae))) (q (q (w 0x149c68c46df8122 0x39436f887b013a 0x34142b3452786f6 0x2c844ce46df86f6) (w 0x26a435586ad137e 0x115e22b852701ca 0x1b5415a82d50ec5 0x115e22b8c4c8a4f)) (q (w 0x8ec0a285b71899 0x834489414586f6 0x16438780768477 0x1ee405884b3090a) (w 0x121608481070e2e 0x149c68c831b0eb2 0x8a4007826115e2 0x225c1ff8091056a))))) (q (q (q (q (w 0x7041f088731a5a 0x239445b8ebb0476 0x3943728c4d12ce 0x7e422b86d506f6) (w 0x12142f9431b828a 0x2bc42938d190eb2 0xad4114800f04c2 0x24411d83e107fe)) (q (w 0x21ec4d48c4d098a 0x23c40e081c3113e 0x51418d88bf12da 0x1b541bd80e503f2) (w 0x1aa4684414588ae 0x159c1b8837b03e2 0xa3c45f423b86e2 0x24140cf854d116e))) (q (q (w 0x1b4c1bd80e50476 0x8ee0a28c4d08ae 0x241417e867704e9 0xc6e1bd835b1b4e) (w 0x313411d86ab0dbe 0x2aa20a2c14506e2 0x8ee69785f70c2e 0x33cc60083cb001d)) (q (w 0x21cc4e58c8888af 0x30041ef8566890b 0x149e1bd8ce9167a 0x834355831b001d) (w 0x3e35e837b1a0a 0x365412286ab134d 0xad43568995013a 0x24f4072863f0a4e)))) (q (q (q (w 0x5140078d1900f6 0x70c229400f8d5e 0x1ac44d38a7310e6 0x143c45b819f1a12) (w 0xba449e8105013a 0x3946d3837106b6 0x1ec4d689a906f6 0x67e00781451a32)) (q (w 0x12145ab8b07116d 0x23fc59f8757147a 0x17b42a58987118a 0xbec419893d002a) (w 0xba41aa83050602 0x26a4072863f1556 0x51468c807b135a 0xdec5b681f9001e))) (q (q (w 0x91435889a68603 0x1bc415a8457127a 0x41404e85f31142 0x239c18083591ad2) (w 0x67c0fc82090422 0x39468c807b0c7e 0x8ea180c14506f6 0xdc46358037007a)) (q (w 0xdec1068d3118e2 0xc6e30d8c048477 0x85211dc23b0601 0xc064ca8d8502f6) (w 0x21cc4ca88411929 0x15fc1d189a9127a 0x32b409780670936 0x174c30986150d6e))))))) (q (q (q (q (q (q (w 0x1a8433b85f90bee 0x18c46b384d70352 0xad416a82dd196a 0x4140cf87f506ee) (w 0x3946d3837106b6 0x2c0a2837b1556 0x145a033c23b0022 0x33dc21083ab13ca)) (q (w 0x1ee42fc84b50d42 0x121404987590eb6 0x272c4398d2d1626 0x39431f81f906f6) (w 0x346403d89ad1352 0x5140078067041a 0x26ac3f28994825f 0x2a0c53386b10d6e))) (q (q (w 0x274254872d147a 0x22dc49e89ad01ca 0x2c104812f1062 0xdec555823b0022) (w 0x19c1068d1900f6 0xbda0cfc145001e 0x1b1c0b785970cae 0x2ad40bf8dbf15b6)) (q (w 0xefc51e880114ce 0x1d5404e829e82df 0x1cdc4d3824502de 0x4bc41888b7033e) (w 0xdec5558333127a 0x7e411d80110016 0x26a4072863f0412 0x83468c807b135a)))) (q (q (q (w 0x4be007814500ce 0x27471386bb1329 0x1ae44d389ad01ca 0x3c1068d1900f6) (w 0x5be0978067028a 0x20c44088d2d15b9 0x5bc14e88b713ce 0x115c4d382b5013a)) (q (w 0x26a44d6812f0d72 0x83468c807b0c7e 0x4403381f90412 0x514007823b0016) (w 0x3e1bd8aab01ca 0x25da033c30110e5 0x161444a407b93e6 0x27a42e485531d36))) (q (q (w 0x4a40f340e58a42 0x136c2b8412f8256 0x5be5a88d18828b 0x67e44a810b1245) (w 0x6540c880690361 0x64672e81aa80d3 0x57c0ae81c500a1 0x57e0e08a5a80a3)) (q (w 0x65662a823518c1 0x34620d8c10b1b61 0x1bb42b842099ab2 0x21fc51788708477) (w 0x24da17bc86710d2 0x2672180c97502f6 0x5ec0b4421f843e 0xd661148b6a86ab))))) (q (q (q (q (w 0x25dc4d380671279 0x3400880a480cf 0xdde67d89a086e3 0x25dc4d38bab00ad) (w 0x20e21bdcc4d132a 0xe8e4c189c706ee 0x25da0dac5870369 0x8521d5c9950a3e)) (q (w 0x25dc4d488731a5a 0x26544bb89a708ce 0x114e1b08908842b 0x17243f18a6711ed) (w 0x292417b44579bbe 0xf940dc42f790e6 0x12161678a9487cb 0x3ba287c5851305))) (q (q (w 0xf144a445178242 0x6aa28fca931156 0x143c4ba406980d2 0x19242618ea48a1f) (w 0x18f428e45278c9a 0x36400780088a3b 0x256c261894c81b3 0x165e04d81ba8acf)) (q (w 0x375a1bec25b06f9 0x16de2e389e9097e 0x1b2c61e826d0de5 0x9b61fa83f3043a) (w 0x224a2f9c4411bad 0xe741cd806104c6 0x9ae21e826a8c27 0x10f64a286351285)))) (q (q (q (w 0x12ca30acd330e75 0x186c651461788ce 0x1af66c088548c63 0x253236fcd6b036d) (w 0x298a376c8b1076e 0x1cb451e85cb169a 0xcaa387c72f0dfa 0x38fc49147178842)) (q (w 0x377c291813c8eab 0x256c47889b312da 0x1f9663289228ec7 0x1a0a3f5c2c10c95) (w 0x2241e486db0c12 0xacc15a882f0f02 0x86415586f90e36 0x8f41208d1903f2))) (q (q (w 0x2de42e5834d062a 0x208437e8a290742 0x151c396872f147a 0x1afc45288b9115e) (w 0x1ab435e88b5003e 0x230417886ab117a 0x2b3200fc8ab0d52 0x1f1c36b85370946)) (q (w 0x18264ea87e10e5e 0xfcc2e4826b0b8d 0x1c9c3c487e107ea 0x9ae1db872d13aa) (w 0x2ba393c4370f41 0x22460c4781945a 0x13842728e069063 0x1cec2b7802500b6)))))) (q (q (q (q (q (w 0x29fc51b86170962 0x8e422d456f88ce 0x20ce04884b488b7 0x15d241cc4c513e9) (w 0x2156270884182f6 0x21fe15f808f0279 0x265c4db86631311 0x21ea331c5e10bb6)) (q (w 0x27d469a4893811e 0x21fc3ce48a19412 0x26a423789ac90ff 0x275c56b48c1927a) (w 0x3465448c58e26 0x242e160824891ef 0x332489c20d1a31 0x19165f3884d0c8a))) (q (q (w 0x233a4c4c7730735 0x2b924e5c2c10c72 0x28b402649d383da 0x48e09188f693bb) (w 0x190c3658a250b91 0x379a320c6e10c82 0x3342321ca130f2a 0x36fc32182b9057a)) (q (w 0x33946d2829c8c87 0x1b8636b86d30586 0x1e5643c82cf12b1 0x12c20ccc3b90331) (w 0x2b5a4efc7e114fe 0x1cd446949e58216 0x1fbc3ef87870fe2 0x1aa44d647df948a)))) (q (q (q (w 0x27be33b808493d7 0x4fa1fdc3fb1a81 0x325209fc089054a 0x24e447642a58f66) (w 0x18523d9c1cf03a6 0x18564d389771b72 0x19ba49ccd5d0b91 0x383c4848657105e)) (q (w 0x200c30d8c910c1a 0x18d43ce870311fe 0x1922337c3b9018a 0x383c33786571c8e) (w 0x200c5568c910c1a 0x14243ce870311fe 0x33424383b9018a 0x291a32bc6350c36))) (q (q (w 0xd8c2438657087e 0x2ab42eb883d0c92 0x14243ce879311fe 0x186c06683b9018a) (w 0x2342fd443f8c6a 0xa7a32bc1bb036e 0x28f43ab83a115ce 0x19be0dc872d0e62)) (q (w 0x27d42c084bf0f41 0x28ac19b814710b2 0x34c2ba48ff9412 0x28243eb81751722) (w 0x33c0bc801c93ef 0x6e40598c3d0786 0x299c55b83f50376 0x1f8c3c989ff0e32))))) (q (q (q (q (w 0xafc2c285c90fda 0x1b644e2401d811e 0x2c1c51f84a8857f 0x18dc261825487eb) (w 0x138c08984268db3 0x138e29484b4884f 0x298250bc28f0986 0x27dc37b4a23863e)) (q (w 0x119c30b80970136 0x15dc39386dd0f6e 0x27044c086dd0f6e 0x140c4db896f11ea) (w 0x34f44fa884d0b06 0x16144e486ab008a 0x1c9e69e8045109a 0x55a241c483028d))) (q (q (w 0xc642c441578e4e 0x23d64848b09018a 0x25bc4268bfd13e9 0x204456e89fd0442) (w 0x27040ab89c91bfa 0x1adc4db80451a7a 0x1f044e28727133e 0x4fa022c9ab057e)) (q (w 0x131c64a813f8bf2 0x2ab43db895b0c6e 0x25440bd81bd0e62 0x2844a688690d6e) (w 0x1ae44998ddf11a6 0xaac15a8089020a 0x3c5308a91041a 0x4416b80a482af)))) (q (q (q (w 0x6f41ba8cbc837b 0x2a441558cc502ae 0x55e698800f041a 0x94c6988d751981) (w 0x55c12d820d03ae 0x33246ba85f682af 0x55c005803d006a 0x1ae41068a611a62)) (q (w 0x1edc09f864c806b 0x131c6fe86dd1022 0x21a44a682b50c6e 0x332415582d712b6) (w 0x34241bf8cbd04a6 0x8346ef801105f6 0x3c53d86b9006a 0xe6c3608664827f))) (q (q (w 0x1c0c41087750c92 0x1e7459f8c3b1022 0x17e42e78b4f1bfa 0x17d42fb823d0c6e) (w 0x6401e8d2f129a 0x256c1be82b511a6 0x7c418683750fea 0x4fc1168c0903da)) (q (w 0x8344a588d11bbe 0xd417489330c06 0x3c53d86b9008a 0x31aa09fc00f1202) (w 0xc7c604803706fa 0x8344ab884705f6 0x3c35c86b1006a 0xb5c1b8822c806f)))))))) (q (q (q (q (q (q (q (w 0xd4548803703e2 0xde35c86b104e6 0x399417d87211811 0x255c139803704b6) (w 0xd435c820d001e 0xdfc42340378d62 0x1fd4155831f04a6 0xd4358813f006e)) (q (w 0x3c480820d12ae 0x12dc53b8cbe806b 0x2564106894d1982 0x240439f8421006a) (w 0x18d436e87b7001e 0x25646ef869d12b6 0x174c6458089143e 0x3c48087f5006a))) (q (q (w 0x29ec34e8544806f 0x79c63580ed006e 0x1b464587f504be 0xd42e98a1f0546) (w 0x6a201bc00f1202 0x174c39f820d0cee 0x30240078901006a 0xac45548e650022)) (q (w 0x8344ab8c31006e 0x3c48080350ba6 0x75c66040378752 0x255c1ba8e651a0e) (w 0x1cfc530803d041a 0x174c01b8d31046e 0xde0078901006a 0xf610681291981)))) (q (q (q (w 0x21a4036c2a50ffd 0x234c050813f929a 0x17e46ef895b007a 0xe3c39f8421143e) (w 0x2a4404480350ba6 0x83401b82ab056a 0x256a01ec00f1202 0xc7c65e82d7027e)) (q (w 0xad401e8c7114c2 0x2a4415581950112 0x1cfc2fc8421006e 0x8346ef85d3143e) (w 0xde00780351202 0x340424c8abb0c61 0x4fe354895e807b 0x173c54785f9007a))) (q (q (w 0x8f44698c350072 0x240410682ab1a0e 0x256c01b803512b2 0x1bec4a74039801e) (w 0x37f430b89511496 0x204421089ff14fe 0x1a7464a806d103a 0x256c2638ddf0bf2)) (q (w 0x2b7409f403d90d2 0x10843ff8a7f1022 0x256415a803d151e 0x240401b80350336) (w 0x21a44a6895b098e 0xd40cd8039001e 0x25344ad84c706e2 0x254201cc00f10d2))))) (q (q (q (q (w 0x254c20b81410d66 0x256c01c8c71020a 0x3c01b8901129a 0xf633b86a48073) (w 0xf2036c61b118d 0x8c45478d310ce2 0xb9c13d8359046a 0xac45488271006e)) (q (w 0x3c480820d0072 0x3c048894c8073 0xe6007803910d2 0x32f417e83751a61) (w 0x3c48082d705b6 0x201201ec039006e 0x257c30d860d092a 0x8f44ac86a912b6))) (q (q (w 0x41401a819b0112 0x75c66085cf14c2 0x341c01b88d3060a 0x2c6410682b10556) (w 0x3c4808039007a 0xe61748d30806f 0xf631d80410aed 0x106048814d1b21)) (q (w 0x29b209fc5850611 0x17120a0c5810b06 0xa241cd414d93be 0x12220abc2f10a5e) (w 0x190a0cdc63d048a 0x200c17882eb05de 0x1e7436e819b14b2 0x1b9444f41bd8c7a)))) (q (q (q (w 0x8b635b82748443 0x8de49686e51249 0x2652110c221112d 0x24b212fc99d0dca) (w 0x171a087c89f021e 0x31da13aca0f10ba 0x9ee2f58e750dca 0x1512144c6b50089)) (q (w 0x1c3c0db42a38ce6 0xafe3578940854b 0x24f2175c6a90089 0x22da177c9450dca) (w 0x363a17ec8bf0dca 0x224a182ce590dca 0x23e04788730dca 0x377c16f82e10609))) (q (q (w 0xd666f885f08613 0x23c110810b02f9 0x1a2c34d8309163e 0xad413d8ddf0daa) (w 0x1ab40bd825e86fb 0x3aea1c7c6af05de 0x1b441728309070a 0xa1c6ef837d0b4a)) (q (w 0x23e184808e85cb 0x882184cddf070a 0x4cc0048a690956 0x97c18486a30a9a) (w 0xb9417e80450d5a 0x174c1ac86010bfe 0x3c14389f90d52 0x1a2c04742e59bbe)))))) (q (q (q (q (q (w 0x7e42fb842105ca 0x1c043e4829b0532 0xe843bc877b0eae 0x1b5417782f1071e) (w 0x174c02282b504f6 0x7a047c6af0d52 0x279200fc8810216 0x377c085817b0e1e)) (q (w 0x114356825f0533 0x377c1c682210d52 0x23c1ff86af05de 0x377c00782371bbe) (w 0x377c0078236811f 0x15942b08b748537 0x33f41108b6f0c02 0xbc41cd877b0e02))) (q (q (w 0xbf435480450ba6 0xec413d82ef060a 0xf841e883db07be 0x313414d8ddf011e) (w 0xe2c1c28304811f 0x1aac626427b9bbe 0xe14482408f811e 0xc5c3728a8c8537)) (q (w 0x17dc0448421042a 0xd3411e81f90566 0x1cbc51e86fd0742 0x88408589e50e5a) (w 0x174c2b486d50da6 0xbbc178817b05ba 0x1140478d190d5e 0x377c00782370d52)))) (q (q (q (w 0x4646f488f285cb 0x158458f800905fa 0x9ec14d854d05ca 0x1aa40228305046e) (w 0x34646a9800f05aa 0xbba13dcddf011e 0x3c11b82990d5e 0xe3411082eb1bbe)) (q (w 0x8866ef827b07fe 0x1aac11086ad04bd 0xc1435483d88443 0xf6c1ef808f1a32) (w 0x31343558ddf0442 0x8863198a08811f 0x25144ad8a0d1529 0x210c5cd4237811e))) (q (q (w 0x23c6fe89db1616 0x1f142c5890c84bf 0x4643f687e113fe 0x18fc04e822084f7) (w 0xb7460f4221811e 0x271c211899c8533 0x1932172c08f137e 0xbbe0478637125e)) (q (w 0xe7217ec70719a9 0x109a182c17b0772 0xd84309430982ea 0x16c21acc21d05e2) (w 0x18240dd84af094e 0x23c36b810d0aa6 0x13140a98d9086fb 0x28459c4153811e))))) (q (q (q (q (w 0xbc4149845c871f 0xea604784690d26 0x1121e8c2df1925 0x1b44c143d98d62) (w 0x224c436897712fa 0xb842a68cc30d0a 0x309c11a82290462 0x1acc4ba406d856a)) (q (w 0x260c40d8a2b074a 0x25dc35886a90a4e 0x2a242fc854d12fe 0xad40368d7d0146) (w 0x27404786d707a2 0x1143498d0e80db 0x3372036c00f00da 0x15840ae4229870a))) (q (q (w 0x42c004889101fe 0xe6a0aec1050232 0xa4c3fe86f3110e 0xd3461d85fb0432) (w 0x25fc0ae83a90b96 0x2644b0897911b2 0xbc41c2830d013a 0x39fc6fe88111a1e)) (q (w 0x1e7438188530dfa 0x23c0078b510452 0x1a2c534800882bb 0xea44c188910232) (w 0x22c464d8c2b19fa 0x2746878e7f05e2 0x1e74380870302ba 0x2d441c282291412)))) (q (q (q (w 0x376a0aec08f001e 0x2e442aa8557008e 0x11e04788eb1bfa 0x11c4c186af1a51) (w 0x25fc45888910216 0x2644b0897911b2 0x70c0e28dab013a 0x3c5a88d0f02ba)) (q (w 0x23c022806d056a 0x1acc02240479926 0x5762ea804480db 0xfda1d4c64f0ba5) (w 0x193c27d43d1811e 0xfde04789e887bf 0x13da213c08f0b8d 0x13d4022445d8c9e))) (q (q (w 0x125633680448913 0x1b1224cc08f0c95 0x23c36544ab811e 0x131e0478648895f) (w 0x172227ac08f0d8d 0x23c36444f7811e 0xc1e327830689f7 0x19321f9c08f07e5)) (q (w 0x23c42b4565811e 0x16c63278a7a8b17 0x2bd22e2c08f13c1 0x23c42c45c78c9e) (w 0x173e04787e88b93 0x2cd22e9c08f16a5 0x23c59645d5811e 0x18263278bbe8bd7))))))) (q (q (q (q (q (q (w 0x1e72306c08f1bf9 0x23c4294633811e 0x190e0478b3e8c7b 0x1b72324c08f1411) (w 0x23c586464b811e 0x19b60478b908c9b 0x2faa338c08f162d 0x23c5a146738c9e)) (q (w 0x1a963278d168d0b 0x2b2a354c08f1889 0x193c60446b1811e 0x1ad604789f48d67) (w 0x16d2360c08f1099 0x193c58045b5811e 0x1b1e04789da8d8b 0x3292364c08f1b45))) (q (q (w 0x23c36146cb811e 0x1b4e0478a948d87 0x221a36ac7410089 0x23c2e046dd811e) (w 0x1b960478d0a8b83 0x27b237dc08f139d 0x23c68e470f811e 0x1c9e0478c1c8e43)) (q (w 0x347a3a0c08f16e1 0x23c53e4779811e 0x1f063278e668f3b 0x34922d7c08f0b5d) (w 0x193c59247c5811e 0x201604789fa8fd3 0x30c2426c64f1791 0x23c06848538c9e)))) (q (q (q (w 0x215e0478b6281a3 0x112021c0430089 0x23c585485998de 0x21a60478bd490bb) (w 0xcda3adc08f0eb5 0x23c09e4337811e 0x9ce3278272827b 0x59a443c08f119d)) (q (w 0x2a240224167811e 0x233e3278d4a9127 0x11a2427c08f109d 0x23c3b24469811e) (w 0x1ba604786e88ecb 0x112211c08f0845 0x23c05e40a38146 0x15e0478056817b))) (q (q (w 0x243a0dac08f0369 0x23c12e48f3811e 0x23c46e425d8c9e 0x39604780e491bb) (w 0x2df2181c64f0605 0x23c4a349018c9e 0x21be047886e921f 0xf92288c64f0a21)) (q (w 0x23c02543e5811e 0x121604784848097 0x235a2c4c08f0b11 0x23c28e48d7811e) (w 0x169e04785a68a3b 0x16da111c08f0445 0x23c29345b7811e 0x9ae047826a8a4f))))) (q (q (q (q (w 0x72136c08f04d9 0x23c43f401d811e 0x24be4f5804490ff 0x272a30ac08f0c29) (w 0x23c49c4947811e 0x191604786449273 0x198a21fc08f087d 0x23c47f46638c9e)) (q (w 0x23de32788f691ff 0x112091c64f0245 0x23c3f544f189e2 0x68e32781a28fd7) (w 0x228241cc08f1071 0x2b42450c08f0c9e 0x23c47a4957811e 0xf6047803c91eb))) (q (q (w 0x66a0a6c08f0299 0x23c0de419b811e 0x8b6327822c837b 0x112047c08f04e9) (w 0x193c02340459c9a 0x9d65068944808f 0x2a7a327c8c112a5 0x91423f48c1837e)) (q (w 0x11fe49d899d1336 0xa8a185c3810615 0x29a42cf81270ac2 0x10e42bb42a38702) (w 0x1f842d68a7f0ade 0x24ac49884f70c36 0x249448f8923125a 0x124c349891d1192)))) (q (q (q (w 0x16343d786488adf 0x1a64304459f8c76 0xefc365839e8f5f 0x6ba0b8c1710b1a) (w 0x136c1aa40fb81f6 0x25be16e84048d97 0x260635586af09b1 0x8344a8847f1a31)) (q (w 0x1b3a23fc1f9001e 0xe340cf499f8f26 0x6cc50982b507fe 0x5fc1d8899f12a2) (w 0x18cc3818a590a3a 0x11a40bb86ee933f 0x79c11e87450192 0x341c1558c3503fe))) (q (q (w 0xea415a82171302 0xbac47089650d56 0x1abc49d8d1903f2 0x20644ca49ab8d5a) (w 0x1a4c3258aad0aca 0x267435581a505d6 0x17e44cf89ab0d5a 0xd240fc80270be2)) (q (w 0x26744cd83a90a5e 0x18cc3b582f10666 0x1aac0d282eb0d26 0x9e35686af1276) (w 0x19a434180d31059 0x126449084c6905b 0x46c3df84e69243 0x1404069811b9056)))))) (q (q (q (q (q (w 0x19943348683105a 0x90418a89210c0a 0xbc423487c5048e 0x190c410864b155a) (w 0x140408d40d38d26 0x19943348683105a 0x46e34989210c0a 0xd847488d0512a1)) (q (w 0x46a273c35f061a 0x2ab417882470482 0x1a4c32188210c96 0x265208dc0d3019e) (w 0x15342ff85a5011e 0x1a2c14d86a10da2 0x34141ff82dd1d22 0xea467886ad1332))) (q (q (w 0x2542047c6ab05d6 0x265c47089650db6 0x186436688f28537 0xe6c1d8829b011e) (w 0x1afc06981b30236 0xbc44cd88e112ca 0x192451586330e06 0x24ec349864b155a)) (q (w 0x33c4273835f0d5e 0x1ab435582eb0752 0xffc1ed8e9081a7 0x67208dc6ad1a0a) (w 0xfbc379839b048e 0x87408d8951058e 0x33c427380d3056a 0x265c47089650752)))) (q (q (q (w 0x1c0c17886ab1336 0x24ec17586930c66 0x34e1af86ad0d5e 0x346456381b30a39) (w 0x1aac4cd833901a6 0x1a4c3198a5905e2 0x1ab4357893b05d6 0x131c30f839681a7)) (q (w 0x265c4708965157a 0x254214dc64b155a 0x284c15a82c107fe 0x5fc1d883150536) (w 0x1c0c52c81fd0a3a 0x1dac1a6821906be 0xfbc1cd429b8c66 0x46c1558951047a))) (q (q (w 0x1ab4357893b056a 0x8c36d411b86be 0xe6c1d8808f12a2 0x20bc0ff86830c0a) (w 0x187c37986f90e86 0x139c08d84c70c32 0x17e4300829b1a32 0xd340fc82190be2)) (q (w 0x1afc013835f01a6 0x265c47089650752 0x1dac178899d1336 0x192451586330e06) (w 0x190c410864b155a 0x1aac0d282eb0d26 0x9e35686af1276 0x1084296854b01b1))))) (q (q (q (q (w 0x22d2047c10509b6 0xedc68c8cef19ea 0x221c2c48947056a 0x1ab4357893b0d56) (w 0x238c0978c8c81a7 0x46e1558d0703ae 0xb5c0ebc317120d 0x1a742fc811b056a)) (q (w 0x34c34880d9085e 0x3a445e985f10d36 0x25441af885306ea 0x6940138923001e) (w 0xea42fb86af133a 0x34e35686ab05d6 0x34c68c824502a1 0x267449d899b12ea))) (q (q (w 0x1aac357835f12a2 0x1ab40138923001e 0x279c0ad8d1881a7 0xd7c069847f041a) (w 0x25444ce86ab0d5e 0x1ab40138923001e 0x46e2f687ae81a7 0x25d42a6804d1329)) (q (w 0x1b44344811b0d4e 0x248445a86190b4a 0x1aa41d883b5076e 0xa8c44a86cf0e46) (w 0xb0434880d91782 0x28ac3c488110c96 0x1d644f387571a32 0xbac1d4847f041a)))) (q (q (q (w 0x6944ce88e11332 0x2544357893b0d56 0x1ab40138923001e 0x97406c411b81a6) (w 0x4140d4854d0a7e 0x17dc1ad8de50842 0x9c49180d30236 0xea435686af034a)) (q (w 0x124a013c6ab05d6 0x4cc3e486490d56 0x1aac1d485f70842 0x1abc06c86910a9a) (w 0x358a069c2eb004e 0x1aa42c0811b899a 0x1e4c67c8b8b0d6a 0x18bc67a41518c66))) (q (q (w 0x69662488a902b7 0x7c085815b1109 0x201444d841f034a 0x22bc0a841a58d5e) (w 0x220445288a91172 0x216a0a8c587140e 0x7a0d4cebb0eca 0x1d9444f401f8d5e)) (q (w 0x161c00f81a9141e 0x192451580270b92 0x6a626185ce803f 0x1a4c147429b88ce) (w 0x251449e8919126e 0x173c3498d76872f 0x7a217c4c3051e 0x247a00fc2eb0d26))))))))) (q (q (q (q (q (q (q (q (w 0x7c217c92d085e 0x1aac249802705d6 0x24943498764803f 0xe5c00f847f912e) (w 0xbac35580270926 0x11fc013401f8d5e 0x15341cb86ab0926 0x30223fc6af05d6)) (q (w 0x22411e82b30092 0x5ec11181a508d2 0x29242c381510106 0x1ad42e484b90ace) (w 0x9c35682eb0d26 0x11fc21786ab0926 0x107c1ad801f072e 0x108422786770926))) (q (q (w 0x1794300869d0d32 0x15842ad85f10bee 0x1abc2a680d30abe 0x9c35582eb0752) (w 0x1a4c17885d2803f 0x256c44f892d06ca 0x24b45e7891e8093 0xbc428e40d39256)) (q (w 0x69630c84f482a3 0x15341adc28f123d 0x113e35d8922885f 0x1f843298a37176a) (w 0xf142ca8687108a 0x153421786af1262 0xf1649689251152 0xe140e382dd07fd)))) (q (q (q (w 0x2243f241c78452 0x93c16a82af0d76 0x27fc63181c71892 0x24c434387ed0d8a) (w 0x15341e2891b0d5e 0x71e49285611152 0x113c68c8d0f18c9 0x24c434387ed13fe)) (q (w 0x22a42a689250d5e 0xa3c49641c7838e 0x15341ad892c878b 0x356c343442f924a) (w 0x15343568931077e 0x22a449281c71232 0x2d9c48f444f9256 0x24ac496844f1246))) (q (q (w 0x22a449281c71232 0x1954583444f8d56 0x16543f688450e06 0x113c49883bf0d0e) (w 0x2464454854d085e 0xd6a0e3c925038e 0x71c2a680090d22 0x18f20e3c925125a)) (q (w 0xd6e3488c0f0f8e 0x15ba02fc05f0e91 0x24b448f84c30d72 0x1abc4988585106a) (w 0x312c2a686bb1246 0xbc49543bf924a 0x9e613c83e6805f 0xf9e30d84670dd1))))) (q (q (q (q (w 0x113e4ea8a7f0081 0x13d205ac5f90169 0x139e3c5847f94ce 0x13da280c35f0b89) (w 0x13da28ec7911456 0x18a4257452d8fc2 0xd246f783468a7f 0xe0c1c480128ab7)) (q (w 0x2c63e822e8707 0xe261c28d8e845f 0x1c4a1edc3db1b1d 0x304c004456f86be) (w 0x1ad2302c9290d22 0x1814217461998be 0x247c6fc89248c0b 0x10a627084288c3f))) (q (q (w 0x2a2a1e2c3c51249 0x242c1378225062a 0x130c40386cf0e46 0x1f9c55687ed0f26) (w 0x1a442174225809a 0x1ab449846298012 0x27fc30e891e8c5f 0x248c30f83f70fda)) (q (w 0x24942a689190c5e 0x187e49886af11fa 0x17d40fc8d0f0539 0x23f415a82490bf2) (w 0x1343f68a590986 0x246c62d89108c5f 0x17e434e86011216 0x70c20146838a9a)))) (q (q (q (w 0xb0448d86c518b6 0x343c2fa81f9053a 0x1fb452c88fd0c5e 0x343c25a462f809a) (w 0x135c341862f0842 0x1afc47e81c71896 0x1f8453f84c30c3e 0x15344968925009a)) (q (w 0x2fc01885f489af 0xc406340bf8466 0x16ec21085f5174e 0x4f2018c0bf0112) (w 0x70c48d8d0f0582 0x249c04186830062 0x1054625891d1192 0x153402687ed0986))) (q (q (w 0x1dc38686e08063 0x182c222862700b2 0x231c04980b10166 0xc4432853d0586) (w 0x1c6453f8aad09ae 0x1fb43f087e714b2 0x312c2a684c3009a 0x11f449281c7032e)) (q (w 0x158430f88fd0c0a 0x10bc49686910012 0x17e43184031923e 0x17e43e9892c80b3) (w 0x6140c488ca80ef 0x88c04b891e8127 0x23fc0a1809e8163 0x41c05886f70dd6)))))) (q (q (q (q (q (w 0x88c40285810212 0x232449385c90d6a 0x23c0d440b1923a 0x1343f08a370aea) (w 0x119c355892a811f 0x1614498808f0167 0xe84132824a811f 0x10ec39d865f073a)) (q (w 0x28dc37a874f011e 0x1fb43f081070e06 0x24b4261804d0baa 0x232448f809b012e) (w 0x2224058817b123a 0xefc48c86290ac2 0x15346258925050e 0x317c1f2408f8062))) (q (q (w 0x24942a6817b011e 0x24aa047c3bf1232 0x1ffa058cadd0d6e 0x1c1c34e85ef0842) (w 0x29041ff83a910ca 0x71c3628c5b0d6e 0x2fe496891f0062 0x186c2fc883f09e9)) (q (w 0x299c3f38aad0fa6 0x69424d40c78fc6 0x24ac30984750caa 0x219404180c7124e) (w 0x1c4c16682cf06be 0x2fc48d86a90772 0xa1c49880b1056a 0x71c2d085611112)))) (q (q (q (w 0x2ab43f08a7f0e06 0x247c3f18a670fce 0xfdc3f68793125a 0x1814018862918be) (w 0x23c49189250a9a 0x248c35683bf1232 0x16449640b1811e 0x24c2be853b0bde)) (q (w 0x1adc49583a91732 0x2ab40e385a11896 0xc462f83f70fce 0x24c4492854d0c0a) (w 0x1814058848d0d5a 0x1864314808f1246 0xc64928c4b0a9a 0x251202cc321060d))) (q (q (w 0x1a541bd408f8c6e 0xf1448f40b1924a 0x26542288924817f 0x6961da87c2818f) (w 0x59a0d4ca3909ed 0x2b7c4af41c7820a 0x299c32142338a3e 0x192a161c63515b6)) (q (w 0x18dc4bd43218f6e 0x23da1e2c9b5077f 0x158463f412b8256 0x287c494442f9b7a) (w 0x11460fc85f0888b 0x111223ac35f1555 0x108414d44458d26 0x36f42f7897b0a9a))))) (q (q (q (q (w 0x18d44d285e50bc6 0x1aac01389b1136a 0x26d42378d188537 0x7bc65e829b11f6) (w 0x135e4a081f303ea 0x1dac1a3835f0d41 0x17c40fc85e90c66 0xefc49485e30bca)) (q (w 0x135c50f892905e2 0x25044da85e50bc6 0x16140368998868f 0xee44da89a50586) (w 0x7bc65e829b11f6 0xd1c4a081f303ea 0xefc1ec89b0877f 0x27744bd4347868e))) (q (q (w 0x171c1af854d15b2 0x346416083d91556 0x26d44d285e5083a 0x32f414d88fb0772) (w 0x25040f981f503de 0x17942f18444877f 0xd1c1df83d9083b 0x1a54217898a877f)) (q (w 0x17942f18a1f1252 0x1cd468c4347868e 0x23ec1df89b1068e 0x25a42ec89410536) (w 0x7cc0fa81ef197a 0x288214dc9b5134a 0xafc4de43478702 0x1343f38aad1166)))) (q (q (q (w 0x1ae44d88dbd0a9a 0xe4c4d2897b0986 0x7d40f78cbd0536 0xafe68c89b503e6) (w 0xa6c15f841d0511 0xb3447a85f2857f 0x53c1478c110fa6 0x32f44b488e90bb2)) (q (w 0x26940f981f503de 0x26d431a860d1022 0x3164515897b057e 0x7cc0fa81ef197a) (w 0x1ae44d88635134a 0x53e15f89b50536 0xa6c0a786af1379 0x26d431a89b0829f))) (q (q (w 0x10845e7429b8d56 0x17942f185ef12f6 0x1aac4d8864b0f6e 0xa6e4da829b004e) (w 0xbaa15fc16b0f89 0x3c494829b0d26 0x130c0a6429b829e 0x119c4da854d0842)) (q (w 0x36f42f7897b0b0a 0x1b41ec89991362 0x17942f186d70d26 0x23ec0a7800f1252) (w 0x7d40f981ef0536 0x29040f28876829b 0x178c16183b1180e 0x22ec3f085850bca))))))) (q (q (q (q (q (q (w 0x2664306884302e2 0x2a0c1ec89b100da 0x18cc38189410c86 0x23ec0a7800f029a) (w 0x7d40f981ef0536 0x18d44da41e5936a 0x7961ec89b103ca 0x178c23a84510a5d)) (q (w 0x7944a089290bca 0x5341e286330ed6 0x20d20a7c14f001e 0x26d431a8dbd0a9a) (w 0x1aec35c89991362 0xa6c47d814d029e 0x26940fa81f303de 0x2b5c0bd8752829b))) (q (q (w 0x7964ca893d029f 0x196a0f7c4710c91 0x147c49941f3837e 0x382c27b41f58466) (w 0x195c536423390e6 0x259447089971276 0x1c0433585850b26 0x19b435a85031c16)) (q (w 0x252214dc6c10c92 0x21c20a7c9a1029e 0x13da1dfc8670876 0x142c49843c595c6) (w 0x107649289231232 0x2c09685610269 0x4b4610842f801e 0x111611c800f0016)))) (q (q (q (w 0x3082228c14d0ebd 0x11440d3807908b6 0x2c09681c1088a 0xe0a222c42f001e) (w 0x704222816315e6 0x10bc007800b025a 0x19cc0214445829a 0x5341d4822e8087)) (q (w 0x107c021847910b2 0x29c0d68075091e 0xb5403e82711d66 0x5340e083fd001e) (w 0x4c11a8c208087 0x70409a83fd0086 0x40407f8149085e 0x3c005812d088a))) (q (q (w 0x309c2284043829a 0x3082021c043085e 0x6841c181630472 0x5340e083dd08a2) (w 0x2c1c6812c80eb 0x10c03a8b1f001e 0x3c005812d085e 0x1d60a6841e8087)) (q (w 0x4a00ac14d0029 0x5346094013829a 0x29e0a6859c80fb 0x211a09ac14d0b49) (w 0x5345874149829a 0x6860a68cb882c7 0x351a117c14d1965 0x5346a04235829a))))) (q (q (q (q (w 0x63e0a6818e8473 0x1f02138c14d1af5 0x5341c34383829a 0xf760a68d70870f) (w 0x3992040c14d0101 0x53422c441f829a 0x3d60a680f4885f 0x19a0a6c14d07f5)) (q (w 0x339c0d043fb9b72 0x100416c83da888b 0x29c21edcd05080a 0x296c202840105b2) (w 0x1144673838888a3 0x24f40b888b714b6 0x1a4c03689950512 0x1c0c51b860d14ce))) (q (q (w 0x269c40e88111026 0xe264d6800f124a 0x299c0b8806d1329 0x33f43968a3d1506) (w 0x22dc1e6893d09d2 0x363c16a8a5b0806 0xe141c6838b112e 0x24f20b8c00f124a)) (q (w 0x17e41e580a3057e 0xec445b84c71b1e 0x114415a82d905aa 0xe240b884050802) (w 0x3c49289ad1756 0x28e4d389a90c6a 0x29741c2838b1b1d 0x162a051c0a307b6)))) (q (q (q (w 0x3d444b80890216 0x24941ff838d0716 0x3d64d48635001e 0xea407a8cf10299) (w 0x3d614480a3134e 0xad416e83171079 0x26b44d389a901ea 0x536349828881eb)) (q (w 0x24940a686af01e9 0xd9c0ff40f5801e 0x1b417885cb069a 0x21cc04686ef0e8a) (w 0x22dc0e081c3112e 0x2ca40bb8173132a 0x239433688050b16 0x24f4007892512ce))) (q (q (w 0x18f437e86490e02 0x2364d389a90c6a 0x19c410a81c3116d 0x1cdc4ca8d8502f6) (w 0x26a431a892f00da 0x714746414d934e 0x234380810b112e 0x18d400789250c92)) (q (w 0x23649e89a71352 0x25dc04686930299 0x249414380f5127a 0xcfa046c0a3001e) (w 0x14246e840a385ae 0x31416185890da6 0xce444340f58c6a 0x295c222414d868a)))))) (q (q (q (q (q (w 0x6aa0b8ca5b080a 0x21020d5c0a7030a 0x1c2a0ffc40b0812 0x258210ac40b0812) (w 0x1b44b242bf93a2 0xb664e889668587 0x18dc4b043398f6e 0x258219fc96d0c92)) (q (w 0x25b4204840705b2 0xcfe19f87b905b3 0x8543ea87b7057d 0x102420382eb12e2) (w 0xb0c19f869312da 0x8564b3833f0d26 0x101c0ff83390fa9 0x24d403689650812))) (q (q (w 0x7fe4b689610512 0x31c4481863912d9 0x4142a9888f0702 0x101c4b18a0b0a66) (w 0x1b5c10a891d0816 0xb0e1db8b04857f 0x1eec0b382c112d9 0x101c31f874d013a)) (q (w 0x2474007894b0812 0xc3a0b3c961042a 0x258420484070c7e 0x15920b3c167020a) (w 0x2004408861118ae 0x274426187b514fe 0x1024203896d12c2 0x17e41068967081a)))) (q (q (q (w 0x7fc30183a9143e 0x59c4818215123a 0xc3c31a896c861f 0xce64e8896c861f) (w 0xb6219fc409080e 0xba433488250f6e 0x1b5c0ff840b081a 0xf444e681ba85b3)) (q (w 0x17121b3c79313fe 0x341c54882b50112 0x335c094878704b6 0xd7c1b387cb057e) (w 0xb645308d31020a 0x8344b3800f1296 0x59c4818215123a 0x2582094c30f12d6))) (q (q (w 0x102420387bb0672 0x130c2b2425b92ce 0xf44186896d0622 0xad420f86e7076a) (w 0x2804158893504e6 0x103c46a80891522 0x1e4c187896b1296 0xcfc53f881104b6)) (q (w 0x259c0b38903041a 0x85448e800f0252 0xad41b6412983fe 0xc7c1bf83d10292) (w 0x4145308c7106be 0x3c4a581290376 0x240c10a891d041a 0x1e4c187896b02ce))))) (q (q (q (q (w 0x4a64b0825b13fe 0x6e20a4c53b09f1 0x355a0b3c09702f2 0xea20bcc129020e) (w 0x381a0ffc2890d72 0x33c014843900c6 0x15ec22a85bb07ca 0x33e09484c3013a)) (q (w 0x85644b810b0cd9 0xf4212dc2cf110d 0x26e215fc1b913ae 0xb6604488db18e6) (w 0xc3e4d4863712ed 0xabc44a835f1061 0xce6129815f15e2 0xffc75b83e10d89))) (q (q (w 0x5ec6c0833907ba 0xa9636b82f1054a 0xa6e35a85510535 0x4f219cc0d70a69) (w 0xa740e6814d124e 0x1d5c319870f013a 0x2ea219fc1290c96 0x154402d8175004a)) (q (w 0xd6c2c5866d03de 0xd9e09484e10d22 0xf121b6c561113d 0xbac72d43858c36) (w 0x18cc1fc83f68713 0x128c31943c58f76 0x1f1c4ff86950036 0x9ec35a401b8e5e)))) (q (q (q (w 0xa6213dc3f70d2a 0x6740a04299838a 0x172438084bf02ce 0xf6e09486490d6a) (w 0x12dc37784bf1771 0x162c3dc81150966 0x2c6a1eec1290c92 0x35fc6f243f98252)) (q (w 0xd2452a81b68807 0xcac3dc8562880f 0xb744ad44098c7e 0x10365308d188817) (w 0x1aa41cf821d1729 0x1e4c381884f0dce 0x1ab474c440f8252 0x103c3f68445884e))) (q (q (w 0x24b4007895b04ea 0x23c4064810b0212 0x6344a281651366 0x1112207c185117e) (w 0x103c0db89d50fc2 0x5944df85450a9a 0x1adc0c280eb01c6 0x256c13a8588881f)) (q (w 0x103e20789a8888b 0x3464ad827501a1 0x26a2228c6ad138d 0x23c435689c70196) (w 0x251417888bf1366 0x24b4094818d030a 0x1c0439984a888ab 0xf6473a839f0ef6)))))))) (q (q (q (q (q (q (w 0x9d445f894502ca 0xe7e68c8185031a 0x1c9c380828b0951 0x22fc4a28649046e) (w 0xdb42a2428b84ea 0x38c348898f081e 0xa544ab436d81d6 0xa2c14684a90522)) (q (w 0x22fc4a2816506da 0x6144ad818d04ea 0x12a2145cd19073e 0xbb4131821d17ee) (w 0x1c9c22282370e02 0x23c4324866d0d8e 0x9d445f89451366 0xf64249421d8252))) (q (q (w 0x38c5308454846f 0x8dc0b7828d81d2 0x3464110897e82df 0x24b40368693051a) (w 0x1b1a146c165001e 0x25143368445066a 0x1584278429584ea 0x227c14a8695131e)) (q (w 0x298422a892d01a2 0x38c0b2828d0516 0x6140b7818d01d2 0x39d404e866e81a3) (w 0x25fc1d4880b1a32 0x263c53b83530d6e 0x44496806d0d22 0x1b2071c9450dae)))) (q (q (q (w 0x38e07180e98d26 0x39d404e82b50d61 0x346405583170182 0x214c40585cf09fe) (w 0xea422f8491091a 0x25fc21083b90afa 0x271c05389a90d6e 0x157c2b0807d0a96)) (q (w 0xd4c4ad86ad0a9a 0x263c00784f314ee 0x1b43498691125a 0x344a280e3193a) (w 0x1aec36b80d10022 0x4a432b814281c7 0x5be0418bf28287 0x63612e84a50d69))) (q (q (w 0x4341be858b01e2 0xa2e4d4898f113e 0x251413a8c9d10ad 0x10ba13ac00f12b6) (w 0x6fc0c885a10702 0x4463580df0323 0x1ab417d800f001a 0x834664428d81a2)) (q (w 0xdcc3f442958022 0xa341b882951cb2 0x340088c6b04ea 0x64213ac2fb00da) (w 0x1d8c16188bf0d5a 0x1ccc3218633147a 0x34413a8d1916a2 0x31ac06f82e901c6))))) (q (q (q (q (w 0xbec4a2800d0022 0x11420c8c00f12b6 0x251445f809107ea 0x386a13ac87b12fe) (w 0x1d040a982c50596 0x46404883b9122a 0x7044e3895b1352 0x21ec56482750d5a)) (q (w 0x38c4d988f1001a 0x4a4496897f128a 0xa3626588be84eb 0x6ac1464295837e) (w 0xba414a8159009e 0x340088c6b01be 0xba413a811908a2 0x340088c6b01be))) (q (q (w 0x7b402c892d128a 0x1b4183831f061a 0x8b20acc98f0322 0x3410986a315fe) (w 0x1b4183831f03da 0x3c441c887a8323 0x6ae1ff82dd1352 0x6ac109c6b7196d)) (q (w 0x84c02441ab92fe 0x43c18f81910356 0x25140718059060e 0x5644c7897f00da) (w 0x646109897e821f 0xfe41a788ef096d 0x19f4310860718e2 0x23c406484fb095e)))) (q (q (q (w 0x340088c6b1366 0x91c007895b0772 0x1cfa0d5c9bf128a 0x15f423d84150862) (w 0x271c70781ab0afe 0x1ee435b83a9004e 0x64430686491086 0xba407180d10ad2)) (q (w 0x2514076800d0022 0x256c4c7897f00da 0x16f20c8c10f001e 0x34645a885630e02) (w 0x227c087800f0322 0x25fc071898f02b2 0x39d44058d18821f 0xea424989c71c1e))) (q (q (w 0x29dc4ad86b7004e 0x38c2b48333001e 0x31ac4a282e900da 0x227a0c8c00d0022) (w 0xee42b089a90ec2 0x24b40138545138e 0xc5c1fb41ab8ad2 0x151416e854d1352)) (q (w 0x1f840d5895b07fe 0x2514071860d0f12 0x8b635b84928427 0xffc73a80470b45) (w 0x34640d5895b0d6e 0x192c10987890eae 0xc1c18f822d0c1a 0x38c087819100b2)))))) (q (q (q (q (w 0x3b4006801118d6 0x87202cc06d128a 0x42c28d40ed993a 0x1641928306821f) (w 0xd94087405980da 0x256c0ac828a821f 0x38c02c800f0322 0x16603686bb12fe)) (q (w 0x6320accb510819 0x9ec00d8a19094e 0x4344ad800f125a 0x25fc44f828b01e2) (w 0x2f4200dc9a9131e 0x19b42c581770136 0x3c610c81290e1e 0x18f42e986fd069a))) (q (q (w 0x38c4bf88f10192 0x1b435d894505e2 0x636116898f0232 0x2f7c15a879706e5) (w 0x1d8c09e81bf009e 0x3468c80ab0e66 0x47c4d988f10022 0x36094800f12b6)) (q (w 0x1ccc3b180831181 0x13bc68c800d00ea 0x3b407b80ef14c2 0x3c08f81590c66) (w 0x32400d818d125a 0x1b435d80e301a2 0x15bc4e3400d80b2 0x3c4ad86ad1ad2)))) (q (q (q (w 0x18343c4800d00b2 0x6e35d894501c6 0x70c601896f1a31 0x12445f887b06be) (w 0x42c67e8d910ba6 0xbc43248701113e 0xec41134049925a 0x884363887b1a32)) (q (w 0x3dc64e80ed1702 0x24b417880490a2e 0x32432487010036 0x25144bf80e301a2) (w 0x13cc02c806d0d76 0x185a006c22d001a 0x6e4bf89bf0926 0x1262c2851d0e25))) (q (q (w 0x251418982f1080d 0x22c269404f8d26 0x1e6c0ce87bd02ce 0x16609485810282) (w 0x1bda055c1290de9 0x4a43ed40d18252 0x3b6094841281c7 0x29b208fc1290f3d)) (q (w 0x4a43d041598252 0x6460948738831b 0x1bba0d5c1290dd5 0x4a45e242138252) (w 0x89e0948684843b 0x310a13ac12913e1 0x4a461d427b8252 0xa360948d548517))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084112739684938604602),(1,34458333872119706083049519),(3,3874194599633979097127),(4,14362787926),(6,14698045552),(7,1581239),(9,98967590600843),(10,98967590600851),(11,810742502202146832),(13,12323478945129543893006),(14,20771215915287549316700711292380659729),(15,16980320422),(19,2072666),(22,127242025229758921382625287),(23,38883610500585922467636323242228441102),(24,119309226369078),(26,129204897710126),(27,12281446446),(28,101167352111155),(29,1053959972763656298),(30,4353913536588731244614),(31,118761685573767),(32,827030392408698243859526311953),(33,869281049879920779),(34,118759403757682),(35,7121258461298937946127),(36,37782510941179012280967224),(37,4612167956919938048017),(38,1585329197751664719),(39,65893319875768243531997206),(40,4381495708741934918596408827347078),(43,4353918048985189834794),(44,26125590745150072922100492585642994139889985052687),(47,104576326557677773400432651),(50,19608445677404839436187844235923701806),(51,70730204065620646995689552),(52,544759510679549847462585991314),(54,1794162),(58,14228750536),(59,911194295558210286089262456886),(61,1288149346638323759),(62,14564384972),(64,6973711529761297465501),(66,8560262133286075433112),(70,128655813894240),(71,102262031114298),(73,8080493645739030790198),(79,1582191371073917348503010435743750),(81,8707705472140105195665),(83,121510733349021),(84,117659959230615),(85,1823976541990764550),(87,1441252493656334396),(88,76170960693832914844704810),(89,9334872206462295826486),(90,13577853082528738574390),(91,106115490029744),(92,65288783350142316842197135),(93,1288149352678555662),(94,4353927056184914296874),(95,100063477694518),(97,76170960693835117894565935),(98,4612217506962676211772),(99,916141522243487724330786938939),(101,309515236545801054768156917789),(102,37783285790013895976951867),(103,279806186760325540494201708578),(104,1841990940500246534),(105,100953939833756496760979510),(107,2028471242300489109506482273075206),(108,14362820694),(109,127242468005662085500534803),(113,307039356319764441765379637276),(114,106394770266968805148909648),(115,8634067138824306352275),(116,14697816119),(118,1805998431794724936),(120,2393596703918001803602498905358354),(122,2535593388764285457856012514459682),(125,66497856869814173953056908),(135,4612203968122623287321),(141,18777373921608059924054163248659177506),(142,118477903405421912725274630),(143,1824012830304206920),(145,6863013050369298194547),(148,67),(149,7932937721842857205875),(151,968374536809668746),(152,13577366650333038239821),(153,12618090910408166268998),(154,139103053611165),(156,102816686727334),(158,8782555735415396830573463855185934),(159,309514329630111447007919161370),(160,117269494288334069109948482),(161,5801016763971785360787042075852817),(162,1558361475721682970),(163,123314123386405014953541657),(164,8043757813818898055367),(165,15167987758),(166,4058576460431671746583),(167,76170370253875481286361110),(168,35667554911686113263738906),(169,436899746691596305),(170,11807051219843796566064),(171,6369444173129812637842476311650351),(172,1747451636638908488),(173,9335151492319476555933),(174,15772442738),(175,869290946961055897),(177,121510599155912),(179,157236270325771),(180,12765628834200420999194),(183,61964384938171274156474513),(184,70729281728434558066753693),(188,1841990940970115082),(190,4058499894839557144590),(191,11585037196439035723823),(192,1825580289944514897476308764278790),(197,12987070839973862924367),(198,1837523629186318408),(199,8043591158639566749851),(200,1769969634775760968),(201,3383607),(202,124256559382697),(204,86745039779332164417937434),(205,20771581023421935399029715997913636898),(206,14351864157160289263626),(207,981884784526180375),(208,810744701695393960),(209,950359589014364275),(210,33798608170111825871400375533712234211316724989986),(212,190771777732688),(213,1751918947952836614),(216,1288072927828631577),(218,2393596710266264462266136413880349),(219,19193348118),(220,19193348110),(221,19193315342),(222,20771581038279332745048729306758766626),(227,1072111386435963143930698194958),(228,515041091276092816812334497928),(234,91819019944070),(235,43525498965740446626021424),(236,98416089710726),(237,71032767692543465094471831),(241,14905419600110310195234),(242,8043618138450117083158),(243,95117554827398),(244,99515601338502),(247,4353927045188724244502),(249,66496713050082214595928203),(250,1135012671697158205),(251,23757471843),(255,1859771),(256,1324087979945549830),(258,123314123386405015691821122),(260,842268247806033966),(265,1769933346462318598),(266,5608341683643315839002),(270,8296332505088187711695009974771730),(271,8634058090387191111706),(272,64876488024090),(273,531485235276636174),(274,168798831366707087146609887580291774824476),(275,7707625168855826912316079257256008),(276,106115422920864),(277,123314603015258981840576578),(278,1794159),(279,869293696008708238),(281,12987642854854053462032),(282,842273747646120104),(283,933999),(284,7121294495597609738408),(285,34155733486844772839186458),(289,972895729361543321),(292,34155991763778153507848239),(293,10994736874783114616842),(294,10994736881380184383498),(298,4612217503663067365405),(301,4353940568630849110033),(302,4243246581296558293014),(303,2535593389066406164736285002391578),(307,7383589410300383460056998363914283),(309,47688082829932397457944366957449158682),(310,7870515857365382719099762832277538),(312,98967590625448),(313,6863013051470286495859),(314,4317051569790144544820),(315,35967941462492770755461134),(316,9298023808194401697969),(317,1824007879146037254),(319,827030392408698243859526311950),(321,4169432579004432842799),(322,968375087236817043),(324,1532018),(325,1842004685469474822),(326,1841990941238583302),(327,531486884946968655),(332,106114617385105),(333,41875103893075666358216982498992848918),(337,118209983733913),(338,39050494419373554187799983473610383382),(351,292764765326098446),(356,102816619552880),(360,2271877479334687806636249575604240),(364,80273610948623),(370,76170960693796082278916175),(373,2072690),(375,4353940565333321048112),(379,76170370280931168071581712),(380,105558351159343),(382,827014675118344901095200522294),(384,119859250315291),(385,981900729592725619),(386,11585118278275161350194),(388,856757880895129285976142766099),(389,14429905049),(391,909408),(392,3874140545991747928098),(393,119859250593819),(395,1179729),(397,37783101309056311880015901),(398,4058499894839557177358),(400,22482436206),(405,1504246261309030447),(411,1585320401255915597),(412,31240913378043164012262968599490695965248724221958),(415,55010478719506416985833519),(419,127557778727065),(424,15638077643),(425,968374535333167216),(426,12765628834200420999227),(427,1053904442325999697),(428,427413762655321143917864083924467887513646),(429,4243246582945892982806),(435,284759458074755091228837298198),(440,9866182799),(443,9298212975317508284491),(444,114856586921469712085499964),(445,9298212975317105770538),(449,6715425585332478730355),(450,534827880072606851365883052112),(451,101716369694873),(452,8634058073894114041949),(455,61057211016662830317445259),(456,1950106471165780006),(458,6491138631658601492537318637396009),(459,837769593967280186),(465,12323560077001569042446),(466,1585335794821455960),(468,15705333875),(469,70730203723320685022625806),(479,104580127014830262679388176),(482,1069686583473415238094298931214),(488,175926222979120),(491,1139514620849135674),(492,1925234),(493,19608344250501238474983279690835574807),(494,160631556039231678467949661813547099865098),(495,981901281160478835),(497,127558047432916),(498,436897547735482382),(499,309519165923762285324668370958),(504,1053959970750283865),(505,175926223011896),(507,193520556769360),(509,8634058113479082770512),(513,6863017558367844589683),(516,7084081193046264823855),(517,797233351043711040),(520,411079378153817808309071771250501725012002),(523,4169401053257889136654),(524,3874140543242431954978),(526,76170370253907366989185046),(527,98967926169768),(529,4612203991214515216463),(530,1445705513467076655),(531,193520556802136),(532,6937391257022040192573658460962888),(533,1468220762355195910),(537,1765436345381347334),(541,1558296054712647739),(542,128655343607866),(543,1393957206962866535198222069799036032590938146),(547,4169450606599229603919),(548,228711304446062),(549,127558517203158),(550,128107534688406),(551,124829560836984703208251409),(553,1012669107979486758199131250722),(555,4746623647144670769423888023158843),(557,128102769434758),(558,981902380739747955),(562,7896044216647773003834),(564,4243246565351491977242),(566,1558304301049856011),(567,4612217505310187151407),(569,12175328519691929477130),(571,1288149352678023190),(575,1878069771875745852),(577,16617317561419301641822431885672923142),(578,4353940568630849142801),(580,118211661160562),(585,1917039),(586,16443400306),(588,13577312605488510795824),(590,128103306305670),(591,4095614084111017828378),(596,157234122432526),(597,1711436585663037532),(599,1711436585126035516),(600,12322920481182758551622),(601,12322920481182758551566),(602,12322920481182758518798),(611,13577312605488510992432),(615,940910600227007776967636115516),(618,124836680667683414369230882),(620,8633913992795529773222),(625,826977194986585728208567721998),(627,1445724207648178236),(634,1711436585663037500),(635,193520556802128),(637,1711436585662906428),(638,284752808613717738307371589654),(640,833201668412850190),(643,14020088509750865256508),(645,4612122917624391098390),(646,100617126535321),(647,1135026959375114318),(648,1103501769634365555),(650,309520072839559989372977274906),(652,33249408052505628006105102),(657,105562780344367),(659,911200039874260797697844584496),(662,226505905635408),(663,11437499272096421175334),(666,12618104419557713788950),(667,12618104419557713690646),(668,15570616391),(671,14020088496555383291949),(675,1288149352678916118),(684,247614909629780805311978291224),(685,767611684758361278896310435880),(686,118211795427475),(690,13577312605488242360368),(691,105559626489920),(694,157233853972505),(696,1558296054712647706),(697,1558296054712582170),(699,12322906976431257542726),(700,13023896755983721480206),(708,531485233531813944),(709,64878568194062),(712,13577312602188029632529),(715,157235464552455),(717,7674638247921580048399),(719,37783285776493750373294106),(723,14020088509751939129436),(724,309519165923766794971609792538),(725,34155733486838173957218329),(726,4169450606599229636687),(727,436899197002948622),(728,963875881360449600),(729,4169401060405050466326),(730,436899746758737942),(731,1010265462141132823407404638274),(732,57491443542417847953778846112267059206),(733,4169401058206027399182),(735,391843957598208014),(736,531486883738501137),(738,292764765326065678),(739,1135034663943438451),(740,531485235679559768),(741,11437499272096421175318),(742,118760209195168),(744,23757406307),(745,4353927028144481910806),(746,436897547735482390),(747,11806479192865622130736),(755,138554371817644),(757,3579082731499056414746),(765,14351864159359312551942),(766,197919140020264),(772,8043753311868605218931),(774,27716927598),(778,8633607704034832769050),(779,100949364703452945466384398),(782,1288079526509109295),(789,277331515939561726010775109666),(790,307042076882487431396084695084),(792,111225787599531549674766416),(793,28991996014),(798,28186689646),(800,37783101327070711194812465),(801,27918254190),(802,309520677302483310235292803131),(803,531486882799255599),(804,28723560558),(805,28455125102),(806,4353913537139225280591),(807,9298023806540570165295),(811,117578587792402862385053713),(812,63145347823026137458639241922992365619),(814,896306371543924372040243961903),(817,13651572516919498924133),(821,1135026965348057115),(822,64878568226838),(825,981903480452620403),(826,37783175050993310567456782),(827,14564253847),(828,96768164479022),(832,34156139337725794375401519),(839,95667175825457),(843,1751965683640090678),(850,119861197480051),(856,33247858386374253621886990),(857,6863013045421294633075),(858,531485235679526992),(862,119859250954267),(864,531485235679559760),(865,4353913519544891490351),(866,138551418495091),(867,4353927030343773601818),(868,1441187618913443865),(869,12766097217358364532795),(871,1441214007528063023),(873,531485233531813936),(874,139102717935730),(876,4612217505312334798877),(878,13578424996245872812077),(879,414381199000289302),(881,4169256925423617753102),(882,4058720595963598790715),(883,175926223011888),(886,864776895597092923),(888,4058495388490882269198),(889,14315123789751604543522),(892,15089887040847405711394),(893,436899197539819542),(894,3449143),(895,10779801252425242423868288833436648082124751060998),(896,3514655),(897,3547451),(898,19608344250495797386354216387526131746),(899,100065222246415),(900,981902378725490711),(903,64876488024086),(904,13614192566342427131918),(905,1441220604597854264),(906,37783101309056862374191133),(907,1504311682318065711),(909,14647165183078376472610),(910,19194372122),(911,837722862441324602),(912,4353927050686886420506),(913,1441214007528095791),(914,1396163716999209010),(916,14020660531774391697468),(917,3023135),(921,7516577807),(922,2535581007247792759327058047754287),(925,12765628834750780792858),(926,1765476482522202166),(927,124258102993071),(928,4353868498393367126038),(931,684609272277508120),(932,12765664862997775466522),(933,3219755),(934,1504245711217672239),(936,981886983817371675),(938,981886985562406939),(941,34155991687194967395319822),(946,4353927047386203873305),(947,9298212975319656038447),(949,3547447),(950,247607352773352924822072737816),(952,3350841),(953,3383611),(954,1010270902270508675781376770098),(956,531483585203585041),(958,111234162448364260909916233),(960,1589871281359560764),(961,124257096294505),(962,3350845),(966,4058644027621966561294),(969,3547457),(970,8633940996796946661425),(972,1837534076560130102),(974,33247858386374253621854222),(977,3187015),(979,837732760126152755),(980,3219811),(981,127557845295161),(982,3219787),(985,1630431714076123171),(987,3481935),(988,3514703),(994,4243246565901516333082),(995,3449175),(996,3514711),(998,4169432588352093806640),(999,2842945),(1000,1414190210337841178),(1001,111225787599529900205940815),(1003,3514715),(1007,5111746634092432917145506055413807),(1013,111225344864161880439529519),(1015,80273610948720),(1016,1053922586415644778),(1018,101167352119471),(1019,106115422724249),(1023,12322933991431280402446),(1024,3416427),(1025,3481963),(1026,531485235276636182),(1027,111225344855148633803726895),(1031,157236001693722),(1035,103915594293390),(1036,119853277724753),(1039,3383667),(1040,3416435),(1041,3449203),(1049,12322920481182758518801),(1050,4612217503663067455576),(1051,4612217503663067455568),(1053,2842959),(1062,7785363769252576936051),(1063,1441187618846343197),(1064,93696104969681552925835286),(1066,12765664862997775466555),(1067,55314813283370765346365466),(1070,4353927047938107392026),(1072,869290946692645017),(1073,100953939450947229094297614),(1076,65893320006375934884536342),(1077,127558516924462),(1079,4169319980767075581969),(1086,292188912363266070676924416022),(1087,292187098421035235233096810513),(1091,531485233531781168),(1097,118760209293426),(1104,539806539013724758348512493590),(1107,409872651033993230),(1113,111225787599529898595065903),(1122,4612095881731566403606),(1125,819735405792378934),(1127,1135041810433212531),(1129,864771402066083904),(1131,34156213174242234870497328),(1134,4612181467718820225083),(1135,27717197850),(1137,981864992377716826),(1139,80273610948704),(1141,4612217503663067430941),(1145,911197620510326365049899040876),(1149,1135006073687965820),(1151,8275515305388302707831595868897305),(1152,981904029939548275),(1154,139102717935797),(1155,34156213156227836360982576),(1156,123616834470152191827386402),(1157,34155991763778153507987503),(1158,157236001693710),(1159,4353954082181530402866),(1161,12282290222),(1162,292766964349321230),(1163,91280762078642418556985386),(1168,7464206541842138004810708526923810),(1180,34155991763780352531103791),(1187,531486882799222831),(1195,2398346977998698528794),(1198,864786793886122006),(1216,1139507474493440166),(1220,1860019635412680746),(1224,1585386373430124623),(1244,11677589519),(1257,105565264421008),(1258,3383583),(1260,109412398870107956041179215),(1265,102261024579611),(1267,3383599),(1271,70125040206581023823298711),(1273,10552519447662490509359),(1278,4612217505313006092368),(1279,3547423),(1281,309519165923712734181814820878),(1282,391843957598208026),(1288,157236270161934),(1289,11142315338119512449038),(1290,4058639521273291685902),(1291,6774616995625142396049746322186254),(1292,1288082823433101326),(1293,2629947),(1294,37782510824073876493189162),(1295,127558516924591),(1296,127557778735257),(1297,833266548525621398),(1301,3514721),(1303,37782510941179012280967216),(1305,3121473),(1306,707150362641645626),(1307,3383643),(1308,2892123),(1310,3416379),(1312,869298093920854161),(1313,106114214789265),(1321,10588962570899571654678),(1323,106115020226720),(1324,3547439),(1325,869290946961080477),(1327,1135024766056366199),(1329,11585073225236054728730),(1330,1134992873239355453),(1331,3416445),(1332,134154848501913),(1333,12765849529274463830094),(1335,12885811264),(1337,37783101309046414865981457),(1338,3579082729848245289008),(1339,986407080079843475),(1340,842273747645841542),(1343,3383631),(1345,3416411),(1347,4058644027621698125841),(1351,127556637876399),(1352,100617059385486),(1357,9298212941231439749181),(1360,119857237196827),(1361,842269899086766219),(1362,4058499894839288709134),(1364,8633913992245169733770),(1366,3481969),(1368,138553096110173),(1369,3383659),(1379,91277958146518317667762190),(1382,1585320401054597185),(1387,157236270161942),(1405,106115221528736),(1409,118761685459079),(1412,123617277192009961460531234),(1416,2028466290842674116885172300431375),(1418,1441220604597829661),(1422,12765709902292852490266),(1427,118207567044691),(1428,157234122432534),(1429,1288082825849298958),(1431,138546787508303),(1435,13577312604388730871887),(1444,1825612478804273427330400673480719),(1448,909359),(1450,118761685926023),(1451,106114483200145),(1452,309519166034501296561142063152),(1458,828762946549137542),(1465,15168102569),(1468,11585037213481465954351),(1472,157235464585233),(1473,8633913992243559088167),(1474,968376736571383955),(1478,14496899225),(1479,118211594346631),(1484,124259243778183),(1489,269902967976462551764787347462),(1493,138554169466976),(1494,14497022069),(1495,14496473145),(1501,118761684885575),(1502,842259452384034894),(1504,15168364745),(1505,12322920488329584156742),(1509,6775141881294957427093696311558214),(1513,15168250022),(1515,29319808829428677921341469),(1518,118761685434503),(1521,15571107911),(1522,111229513841833338821271623),(1523,4612217503660919709744),(1524,12322934001327489499150),(1526,118761684885527),(1527,13651694112460170485810),(1530,14497013929),(1541,14430052502),(1542,842269349062525062),(1544,1585329197751697487),(1546,118761685704839),(1547,968382784086392978),(1552,127557845917849),(1555,14497095849),(1556,1666396741031313443),(1558,38884381549102805915778324874065657998),(1561,972895730300936330),(1562,124256626532487),(1563,128655075172406),(1564,37783101309046965024546833),(1566,14020966716625669070901),(1567,117269494144196338226946082),(1568,4612217493215559245871),(1571,122105197422654854925770786),(1573,12214722614),(1577,262466865186225991416331493382),(1581,7121294492848293650486),(1583,100062068351030),(1587,8006855301971831169081),(1592,101167352111254),(1593,788210208669253766),(1596,124259243704455),(1602,116561924391024),(1603,16912449647),(1605,15167774855),(1607,104581381609640741120475162),(1608,11585118260682304167978),(1609,9664061455),(1612,1540279456911474743),(1613,102265051004955),(1614,102265051283483),(1615,981902378725728346),(1616,15704383535),(1621,105557411618831),(1629,56826413423925238221193362),(1632,124259176595590),(1635,15167963207),(1638,8634058096986408353871),(1639,837755298839748666),(1641,118761685377159),(1642,827014675118191768261771051022),(1644,1134986279256711183),(1645,56826413423925238221193367),(1647,7969961829223346929810),(1649,909419),(1653,414381199000559638),(1655,8744810635517526139046),(1658,9335151509361906786461),(1664,4612217505313006043178),(1667,96768768655499),(1671,100059182391311),(1674,119311374590104),(1676,1425454),(1680,96768767614991),(1693,792729752825946256),(1695,96768432914478),(1721,104581381537580950206963790),(1724,1053941280395296874),(1726,98967590600782),(1730,119853948862539),(1731,3948017612972643278870),(1735,98967590600800),(1736,157235464552465),(1746,197919140020263),(1748,968367938397724810),(1749,6442835983),(1752,157235464757270),(1756,15704383584),(1760,869298093920878737),(1761,869297544030847121),(1770,139102717911193),(1771,123315045737123898500644930),(1774,11843327642267988451354),(1778,6863017558368784269427),(1791,124259176595599),(1793,104576695564622343550132250),(1797,9298140877039728304144),(1799,37783285789990254262239274),(1803,106115020071065),(1804,1855545175393927247),(1808,119857237327899),(1811,4612167953620597448718),(1814,11437733491712637460530),(1815,10884029392041627942946),(1819,42885315960879),(1824,66498483964537087903039633),(1832,128651249950798),(1836,98967590600816),(1837,9298212975316300472413),(1845,70728875764939349811650614),(1850,1053944574902657067),(1851,10552672637127211581454),(1855,102258474082319),(1864,981883686357368922),(1865,139102717927605),(1868,1134992875521319005),(1869,9298122867041077305433),(1872,106114214764689),(1874,138554169466958),(1881,869295894763380881),(1883,8043649714780571410522),(1886,4243161012903638163478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd214ac1291bad 0x4a406542c38252 0x676094819c8197 0x18b2162c1290bf5) (w 0x4a40c042cb8252 0xbb60948b488303 0x51a09ec1290279 0x4a426a41478252)) (q (w 0xc1e09486fe85f7 0x15621a7c1290e09 0x4a410243658252 0x8ae094822a840b) (w 0x27a0dac1290369 0x4a408d409f8252 0xdb609485b68237 0x72135c12904d5))) (q (q (w 0x4a443f401d8252 0xdf6094843e86e7 0x195a1cfc12911fd 0x4a40de43f58252) (w 0x5060948140837b 0x66a1fcc1290905 0xf644df41298252 0x101e0078c5a8337)) (q (w 0x10a0cbc1970ea1 0x18ec30b40438022 0x103e31a8630881b 0x21a20a8c69302a1) (w 0x36e41d544138726 0x105631b8a168757 0x10be08c8a53101d 0x22a4498831b1249)))) (q (q (q (w 0xfa218dc92b1232 0xb746e08a5702e2 0x1e24178898887d3 0x16241f9843d186e) (w 0x10f64ea852c8863 0x6ea21fc4a50a6d 0xc841d14445820a 0x114619788ce8643)) (q (w 0x2ac40b684e10dbd 0x35a22ac8c31342 0xe7222cc435090e 0x19b2030c39b00c2) (w 0x1b9a19ac6c7066a 0xe54183439d9bba 0x88c3c4876b048e 0xd3c306863308d2))) (q (q (w 0x23c44d9897f0926 0x10c2123c9bf0d26 0x26fc12383b50482 0x4544ce86930666) (w 0x13e4a28313009e 0x3443ba813f061d 0xbc43498167095a 0x6dc08881b90042)) (q (w 0x2674478826312fe 0xfcc1b087771046 0x1dec38087730f12 0x25143e2839d14c6) (w 0x22c0ce413f8626 0xd8409f86f305a2 0x6dc1f9829106c6 0x1dcc38087890372))))) (q (q (q (q (w 0x1f14531839d0ef6 0xc4c4a288f11366 0xef43e884ae8117 0x9060d586f2827f) (w 0x385c52d8861002d 0x91e30d85ac802f 0xa462c2843d1421 0x496092856117b9)) (q (w 0xc42168c7a71259 0xf4402683150882 0xe563c487e10dce 0xee40bd849f1299) (w 0x23e04789368863 0x10f64ba86371339 0x10f42c28b2f0a1d 0x11c65118c7088bf))) (q (q (w 0xd7c5488089057d 0x9cc15a8de5083e 0xd7c7164273841a 0xec411e83ff0556) (w 0x1da43bd8a630742 0x3441cf43ff85e2 0x42408388c9124e 0x1c040b3870f0362)) (q (w 0x5d406844758c92 0x5e42c5866d0136 0x59c4648927073e 0x1b0223cc6490e02) (w 0x1ee425d84b30902 0x5d40d544838c92 0x5e42c5866d0136 0x1236324870102ce)))) (q (q (q (w 0x123e0dc809b0b71 0xfe43c281df078d 0x4242c28583028e 0x11843d1815883bf) (w 0x29fc25a84b30856 0xb1c0ef84f70fc2 0x42409d83d107e6 0x27fc0b38a110376)) (q (w 0x16bc2ab85550f26 0xb2c59b41df8986 0x118616682c70bfa 0x159424c826f0729) (w 0x1e2423086e70947 0x6e421589d5000a 0x16142b587a30ff2 0xcdc27b81590322))) (q (q (w 0x207425a84b3081a 0x15540ef87bb0fda 0x1262002c4c30aae 0x1eec40e85770596) (w 0x4ec56b83c683bf 0x27fc37383d106d2 0x6da0efc1df0f26 0x17f40ba85650e56)) (q (w 0x7740f0817901a2 0x1e143fc842b03be 0x5040a381910f46 0x15542c285870b06) (w 0x26c04b84c30aae 0x28e42dc41dd800a 0x36c39741df89ee 0x5e40db40db81e6)))))) (q (q (q (q (q (w 0x41c05540f382ce 0x15542ab82ca83c3 0x207402684f7100e 0x274160813d0fda) (w 0x206425a42cb8986 0x5ec49943c790c6 0x164247440d92a2 0x50202cc66d0372)) (q (w 0x9421b84618356 0x5d42b584b10966 0x84c08e448f82ce 0x126633d8a68823b) (w 0x12ec25f84c300b1 0x1a4c32487d70e02 0x12b61608d1880b3 0x1722257c21118f1))) (q (q (w 0xe2c1fe44b79562 0x15846ea42e185c2 0x10b621680748717 0x5842a4803308b5) (w 0x58670583be8067 0x107a1dfc6ab0119 0x8c615882b30462 0x61627981850af9)) (q (w 0x7cc0d680ff04f1 0x2a0c1aa40ff80f2 0x7ca0d6c5770f6a 0x8643b641018202) (w 0x1d40758e4083e7 0x48407b855d0a8a 0x3de1c0824281d7 0x30f425f850504e9)))) (q (q (q (w 0x20dc41a850704be 0x299c39083b90b0a 0x90e30687890c86 0x6ba12fcdab0755) (w 0x14c08180c100d6 0x18ca035c00b0022 0x18e41608103827a 0x17341968d7884eb)) (q (w 0x386213cc4010d46 0x21e445e844f0b2a 0x130c57d81c50382 0x35e44e1897d137e) (w 0xe3461380450daa 0x1b5c349803b0ac2 0x266a01dc00f1256 0x26fc261883700da))) (q (q (w 0x270c01d897d0926 0xeae2b0838d0daa 0x124c4028bed121d 0x3c495894305e2) (w 0x217220fc99b0cf6 0x124c22dc66d17da 0x1fdc45e816d0b0e 0x29a401d899b083e)) (q (w 0x1aec1d58561071a 0x1fc402188bc883f 0x2d5408281211652 0xbc448784db0a8a) (w 0x1924380841f1286 0x29a433d83ab0926 0x3c4958561071a 0xe2424f41218076))))) (q (q (q (q (w 0x25f44cd880502f6 0x24ac090898d0232 0x1b021d5c03b001e 0x396c4df84930986) (w 0x25f41d589430d5e 0x1fdc45e43ab8076 0x1abc72d86df02da 0x1384007892b0232)) (q (w 0x4844c6899b0756 0x7041f08400883f 0x396c2c3835f117a 0xbc40bd8ceb140a) (w 0xeac270841f1286 0x4844c681191336 0x1ab41d5c00f1256 0xd341dd81f287c3))) (q (q (w 0x299c37e8a63027e 0x2814396872f147a 0x4fe1788119101e 0x1dbc1de853f01d9) (w 0x13ea076c36f0eda 0x3b607683150632 0x109c10c854f0aa2 0x1bf43f085cb069a)) (q (w 0x1cb439789d514ce 0x153c43e41f385e2 0x25f218cc4dd0cfa 0x263408c803b0e82) (w 0x1006007892b0242 0x8c2538143013d 0x28ac1a684f7052e 0x210c424876b0c1a)))) (q (q (q (w 0x129c4be41439096 0x28ac319841f89ee 0x8641a687690ed6 0x24340a1840101da) (w 0x4fc0b9817703e6 0x270c18c83ed026e 0x4644a182f107c2 0x24ac01d8121131a)) (q (w 0x3b647689af001e 0x174c3b48a2b083d 0x7cc48680ed0e4a 0x4dc1f689af11da) (w 0x250c17883e11386 0x2634007892b0232 0x3462076c03b0242 0x26443c813f8532))) (q (q (w 0x8140ac828b07ea 0x4644d788ed0aa2 0x3c4958121131a 0x10d401280d68287) (w 0x13f464c80d787ee 0x28142df805b0232 0x1c943b48a2b0f92 0x1da4380814305e2)) (q (w 0x23b439285bf140a 0x250c1788319135e 0x2634007892b0232 0x3b42c9803b0242) (w 0x203a0f9c3e11386 0x2634007892b0286 0x8bc1ff41438242 0xdbc68c828b061a))))))) (q (q (q (q (q (q (w 0xd3410c82970046 0x1cbc38086fd0c92 0x23b410287710286 0xc6409b83ed135e) (w 0x24ac08c894305e2 0xec090898d001e 0xf844e180ed0b26 0x25f20a1c08903e6)) (q (w 0x1f8429b83f7094a 0xc6639789d50f8e 0x8c1b7c2130865 0x19241a68219052e) (w 0x35c29b42978ed2 0xa5c3e48a2b1932 0xc64407817302ee 0x263408c803b0286))) (q (q (w 0xbc44d788ed0242 0x164c007892b1286 0x7cc1f089c301da 0x14dc21a83f681af) (w 0x50e2c98295040a 0x34642a6815f04f1 0xec01581fd0a6e 0x24ac090898d0232)) (q (w 0x1be2015c1c1001e 0xa2c53183bd0776 0xd3410c81430056 0x28f437e87c70fc2) (w 0x2434396872f13aa 0x3b40f9835f01ae 0xf844e180cb117a 0x26bc476894305e2)))) (q (q (q (w 0x4844c681190076 0xd32015c00f1256 0x27540c9890d0046 0x1aec015403b8232) (w 0xae1d5806d0756 0x2aa206bc0d10409 0xfe005803f19a6 0x634076c09b0515)) (q (w 0x124c23e858b0cda 0x4b4226807512fa 0x23b466f84eb07c6 0x250c0368693135e) (w 0x2274495810b0d76 0x2245c1834c8243 0x124c319858b0ed6 0x155408581210022))) (q (q (w 0x250c17886930aae 0xfc007892b00da 0xac1f8889d0d76 0xa3c4df40118a9a) (w 0x24ac03686930243 0x464be8011001e 0x502090c12112f9 0x130c1cf86c1091a)) (q (w 0x26bc476897d0926 0x22744df85571336 0x48600881210056 0x26fc08583570a15) (w 0xa2417589431386 0x444cd81210d26 0xac44e800f1256 0x192438081b08023))))) (q (q (q (q (w 0xac44e800f1256 0x4468c8ca112fa 0x3a6007892b01d2 0x4468c83890b55) (w 0x3c49580e912fa 0x1a4c4df802b113a 0x266c23a800f1256 0x3c4be8ca101d2)) (q (w 0x4468c802b113a 0x3a60ba866c8057 0x872090c1190699 0x3c20a1c1130a52) (w 0x203c2e5834d02e6 0x64e1278d1881e3 0x1b9a0d8c11f0fe5 0xad426c41f3876a))) (q (q (w 0x162c3e4843e843b 0xce2127c6b50c92 0x10d4012805b090e 0x19b42c585c90f92) (w 0x22844ca864904ba 0x9e61ad88e1132e 0x1ad44bc88d908b1 0x16c012824f0b92)) (q (w 0x1f2429a866d0b16 0x33aa012c25d0c92 0x50212ec4e10b0a 0x4cc21a84290f46) (w 0x19242e486b50f92 0xc6601589a6852f 0x265219cc8351145 0x314c0dc435793c6)))) (q (q (q (w 0x1f5c38087210e92 0xd621adc6910c92 0xe262e5835987de 0x1fba1d5c11910a1) (w 0xe241a743e1801a 0x25dc49e89250232 0x28f44a988e51346 0xe26319876b0c86)) (q (w 0x3421f8c1191d79 0x1c841028113022e 0x11b21fac29706ce 0xffe32483f50fae) (w 0x1e245f383590e25 0xd663218a3d0c1a 0x100649584231245 0xa7a20fc46f06b1))) (q (q (w 0x88a14fc1cf039a 0x24643aa83f500be 0x30a432487d7124a 0x1a4427086431042) (w 0x203c1b3835680bf 0x198c614805f0232 0x192432187011042 0x17e00484e10d22)) (q (w 0x2bc42b88df0f11 0xd9e45b89a9076e 0x3d21fac23118e1 0x1f841e240f58772) (w 0x244214c9d513fe 0xfda219c4c51b22 0x38bc2ad443f8af2 0x14ac298843e889b)))))) (q (q (q (q (q (w 0x11660a18204887f 0xfd6106847107e9 0x246445481b51245 0x15ca236c9271192) (w 0x2492238c6c10942 0x2241fa446d88da 0x6e4243c10508eb 0x123632487010cda)) (q (w 0xc449586cb0a89 0x24f47018942894b 0x12fe0828856894f 0xe21b8c3710d65) (w 0x28f4462830506be 0xee425f8ad70e5a 0x310468c803982f6 0xfd40ed8a90897f))) (q (q (w 0x8842468d1883b7 0x132e0ce86f2891b 0x3ac1ef851300d1 0x1a60df85450ce6) (w 0x274c6f240eb8762 0x34641af820d0fea 0x24fc433837304b6 0x15921b9c945119a)) (q (w 0x1e621cac4c3072a 0xecc1ca8909040a 0x2ab43c480af076a 0x175439889d50b06) (w 0xccc36b8ad70b6a 0x34621efc4c302f6 0x119c001878d08ea 0x47a23ac17b0666)))) (q (q (q (w 0xfd208fc1e30b02 0x13da1b8c20d06e2 0xdb21fac4bb0b26 0xfd41b486f9028e) (w 0x804623879c8977 0xdb2100c36b06d2 0x1e4451583f507f2 0x2ac3a282010e26)) (q (w 0xee408481790426 0x92c055874e8403 0x1ee42a680408427 0x18cc32486b513fe) (w 0x18dc40883948497 0xa2c1fa8204872b 0x1834336809b0fc2 0xc1a269c58b049e))) (q (q (w 0xb1c16680970136 0x135631b834f0b16 0x7ce3c481f30729 0x1c4a1cac5411099) (w 0x135e3c487e10976 0x1ce54880731551 0x92a26cc20506d9 0x36ac13a44c5898a)) (q (w 0x122c5f28bc289bb 0x17742ef8b3689d3 0x9ac0828b2889df 0xee40b5859510ae) (w 0x8342018b6489e3 0xedc19a884e8807 0xcd6306878902d6 0x4f21dbc199036d))))) (q (q (q (q (w 0x13e668c809d0582 0x19b227dc1150375 0x342076c58b01da 0x3b607681150222) (w 0x219c04884e30ef1 0x19243dc89371286 0x13f604e827489c7 0x23344a28e7f04e9)) (q (w 0x11bc4c144ff927e 0x1426399809d0a0b 0x1d22289c6151329 0x118228bc9951b0a) (w 0x138404a84351852 0x19243e482230266 0x1ad42e4863d1046 0x10d615a86d28267))) (q (q (w 0x5ec16289970de5 0x146e2c1818c88c3 0x13764d188e509b9 0x28dc53386590609) (w 0xee43c4878b0ee6 0x139e27383f28a3b 0x2e8a084c10903c1 0x2c74255811500ba)) (q (w 0x210c0db81b90742 0x207c4ff87030fae 0x7862c28829104e 0x147e261848f1821) (w 0x19243eb858708e1 0x1344167890688e3 0xb3416383068a5b 0x247a298c34f012e)))) (q (q (q (w 0x5a6491892b02d2 0x116a23fc47f0e59 0x14ce2c288350a9a 0x14d62f085df09e9) (w 0x174c2c580d505d9 0x15c459383a481ab 0x1cb44ea8a830fc2 0x9ac0dc45378b0a)) (q (w 0x1f9c55680b484d7 0x14f636084f70d26 0x219448f844f1021 0xc4c10f40b5816a) (w 0x21c401e886c843f 0x20442b282cf0f2a 0x379405a453f8c1a 0x10842f6853f0d26))) (q (q (w 0x104a2a0c5f90c12 0x1ad429f84e30a52 0x1a242a0453f8d22 0x8c22a0c6a3120a) (w 0xc1a2acce93041a 0x26c2ac80b50d26 0x5ec3c68089012e 0x21b443a885f08ce)) (q (w 0xb1c3ca886710e2 0x241c296868f059a 0x14fc06c854106be 0x1512296c21f0bf2) (w 0x17140fc8105072a 0x34643478c930dc6 0x2a1a2a0c35f143e 0x156e432891f0eaa)))))))) (q (q (q (q (q (q (q (w 0x1e54438857710d9 0x1924443825b0f72 0x10842a0855b0d26 0x15061af83a90c12) (w 0xcdc56b81430319 0x138c438886d10be 0x1c043dc854f0aa2 0x1ad412d85dd0fc2)) (q (w 0x1a4429f860d0c92 0xd7c344854101b2 0x87c29686a70d3e 0x96e18b86ab00ce) (w 0x926124831307c9 0x26a409e881d0b21 0x23944d1897710e6 0x34643478c930492))) (q (q (w 0xd5c10a4249862e 0x7a271c6b5042b 0x1a4c018801f841a 0x92435580670d6a) (w 0x96c2a683170bf2 0x296414f813c8a5b 0xc434984e28a7f 0xd5c5c0887289c7)) (q (w 0x192435a870112ee 0x324c2ee853e8a83 0x346434782490fda 0xea40338a1f159a) (w 0x150434980310d56 0xc5c12d854d0a5a 0xd7c483831280cf 0xad44e98de504e6)))) (q (q (q (w 0x96e10683711a76 0x271c47889b30039 0x113c287401d933a 0x742b289391022) (w 0xc5c68c868f05ee 0x143c1258e0a8a5b 0x96c05a853d0d26 0x17e403383170a5a)) (q (w 0x26a41dc886e816b 0x25dc1ab8873135a 0x14a4419424b927a 0xa6c3dc850f1c16) (w 0x1a4432486b50d82 0xa6c05a80d88537 0x2d618b80670496 0x274c04485011bc9))) (q (q (w 0x41469d81db056a 0xdc61068371143e 0x1c1c49182911231 0x10470545019262) (w 0x1b0438087b90a1e 0x4ec55240418c92 0x140c003836504ee 0x2b3427b848b0882)) (q (w 0x743f6881d0fd6 0x324c17b85dd0a7e 0x10468c868f0a5a 0x7618b824b01b2) (w 0xdc413bc3a9143d 0x1a4c280801d05ef 0xa6c06c80b50082 0x7618b80670496))))) (q (q (q (q (w 0x1a4c018825b0491 0x7418b854d0a82 0x1a3c649853e8083 0x17742fc82f71a32) (w 0x1a4c3f680310082 0x742a68541159a 0x19c125829b01b2 0x130c6be401d862e)) (q (w 0x2842a28353025e 0x379439f8559072a 0x3a4c355820d0752 0x23c44d980588083) (w 0x19e40c831312fe 0x22c4448857f01d5 0x116c3e280b5820a 0xc0440283350eca))) (q (q (w 0x1a4c03384c3126e 0x197c5bc40eb9032 0x119c39688a7147a 0x25144df87330c3a) (w 0x17b46f2424992fe 0x33d4344869b0c12 0x22437681c904fa 0x25f4122831d12ae)) (q (w 0xb0449b83011afa 0x34642ff84b90986 0x10460a849d0d56 0x317c74980f70c02) (w 0x12320e4c01d01d6 0x724189897f0492 0x317c0208d190d56 0x180400e881901d6)))) (q (q (q (w 0x33bc34d8cf48393 0x8341b382731bca 0x363c49e85ff0d56 0x2024133424b8c02) (w 0x1e24263825b8e36 0x275440e836b06d2 0xb0418e813d057e 0x92c68c8dab13e6)) (q (w 0x3dc6c7889704c2 0x24f430085f91d26 0xd5c4bb89a311ca 0x84298424b9352) (w 0x1a4c26a82738446 0x12f4125827d924a 0x268c4bb89951352 0x7260e4893d11ca))) (q (q (w 0xea46ff82311bc9 0xa5a125c6ab041a 0x13fc372861d0b86 0xa5e34886490e02) (w 0x19a125ce930495 0x92c02f8c5f0986 0x198c40c82971a32 0x364348863d1046)) (q (w 0x18742468388852f 0x25dc4ca83570a2e 0x1c043eb8297127a 0x72406c86910c92) (w 0x92635582488393 0x20642618313091a 0x12742cd831c8537 0x24044be8b8f048a)))))) (q (q (q (q (q (w 0xb8c6be82850d56 0x2f5c458815b0106 0x24dc1808e3700fa 0x17fc25c88190536) (w 0x1a7434c854d0c02 0x56e00f8d190ac2 0xdac1b4825b1241 0xafc5568789047e)) (q (w 0xb0439889d5063a 0x26a444b8a11097a 0x268c4bb899506ae 0x96e6d5893d11ca) (w 0x7400f8d1902b6 0x1d1a0adc1c90ac2 0x1a4c40c80670eca 0xc41cb8693042a))) (q (q (w 0x15342b0815b042b 0x4cc40c415b8392 0x13744d441338d22 0x346427f8133050b) (w 0x44c331803118e2 0x208c0828119022e 0x364348863d04f2 0x7242a6869d02b6)) (q (w 0x726124881882b7 0xfe40d58141084d 0x27545158ad7020e 0x1e243c880950132) (w 0x23641808891057e 0xb043678979126e 0x1232124c4c3099a 0x726189897f0392)))) (q (q (q (w 0x20640208d190492 0x9da020cbf501ee 0xb0415f42778d56 0x26a413b8d191b56) (w 0xd7c00e804106ae 0x19cc03a847d0d4e 0x1060ad869f0d12 0x26a2075c0eb18bd)) (q (w 0x268c4bb899504fa 0x3ac14dc93d11ca 0x47a020c01d0082 0x3ae4ab8a75047e) (w 0x63426f85810bd5 0xda407583b50df2 0xc04448824906d6 0xb044bc893711b2))) (q (q (w 0x72426184c9099a 0x346412d854d1032 0x8540208561003e 0x106020854d0ac2) (w 0x1a9c14b8381112d 0x9dc68c8477021a 0x36434886490e02 0x1534099807a81d7)) (q (w 0x11dc08b811301d6 0x1c0413b8d1909fe 0x18f441186630c92 0x24f203dc0d90d22) (w 0x1a7c14b867b018e 0x364348863d1046 0x46413c40c780f6 0x1ec063854d0062))))) (q (q (q (q (w 0x56c02080d90d22 0x4bc10e85c48083 0x2240508545020a 0x8c42fb839506be) (w 0x1aac10683a91bca 0x222c002822480f7 0x27449f88cd128a 0xa0c355801a818f)) (q (w 0x182434486a306be 0x1cc43db84b50842 0x1afc2d780c70c3a 0x6e04e80f70a42) (w 0xb2c09d824502f9 0x98448582830582 0x265c7488895133a 0x27400d893b11c2))) (q (q (w 0x3dc7498bf50d7e 0x24e437c851a8037 0x155c2aa836b06d2 0x242c14182c104c2) (w 0x25fc46c88911afa 0x2fd400d897512f2 0x2ea00dc0f71d26 0x1eec3c989ff0d9e)) (q (w 0x2b3205dc09d0656 0x2754515847707f2 0x1e243c880950132 0x224416086cf057e) (w 0x2ec4bf88d90602 0x182403a842108fa 0x1a9c34f835f0d12 0x19cc00d85dd0bf2)))) (q (q (q (w 0x1aac12f401b81ee 0x346400d80bb86ae 0xf9200dce9300f6 0x99a03dc3130e66) (w 0x22440bc8411101a 0x39fc04e809511b2 0x177418a826f0a7e 0x242c36787230fd6)) (q (w 0x1f423e807b0582 0x29644ff8aad08ee 0x2b343f687e70f26 0x346405d85610a9a) (w 0x6e199801b003e 0x25d418083ff06b5 0x14a4292832b1852 0x208c33187b90d6a))) (q (q (w 0x11dc08981170c7a 0x36434886490e02 0x1ee06c8691050a 0x1ec68c801f0495) (w 0x1aac027401b8036 0x1f14349834f07de 0x251447889b3125a 0x222a00fc31312fe)) (q (w 0xf5c082810b00d2 0x15fc667848f036e 0x192436087010f72 0x24ec48c83970d26) (w 0x1662027c93f119a 0x6cc03dc7dd0906 0x1b0426a80ed0a06 0x1a4c47089970d6a))))))) (q (q (q (q (q (q (w 0x65c3aa817702f6 0x139417a80da8177 0xfe40d580f31212 0x7742c18141031a) (w 0x155404b809b03be 0x1e32002c557000a 0x1aac06940b38166 0x160c3db8365086e)) (q (w 0x2b5c2da87310b02 0x232c12882ac818f 0x4742a480c90bda 0x25c04d80c7020a) (w 0xe0c16b80b30112 0x14444838b024a 0x180429086931192 0x3ae129827081b7))) (q (q (w 0xad42a485ed0561 0x20141778089020a 0x36e2fc80db0446 0x249c40886930c19) (w 0x1aac252410d89de 0x1a4c3f08105146e 0x36c35a8acd0baa 0x1a40cf40db821a)) (q (w 0x22d41d8857f020a 0xcd43e286c109aa 0x36c47089230d26 0x180402780bb021a) (w 0x260206dc01b0d7e 0x44e0f5820705b6 0x1442027c01b009e 0x41408e85450192)))) (q (q (q (w 0x31c2ea411d8a42 0x2cc04b809b023a 0x1a7c2908085026e 0x44c34988c91246) (w 0xfe408e4085821a 0x26c26d8c290a62 0x4140dc8545012e 0x1ad433687011046)) (q (w 0x43404286490c7a 0x1d423e804f0176 0x1afc06d869f0d12 0x10400d801f0ce6) (w 0x2d4336404f803a 0xcd43b287c50d82 0x24dc180891f0d26 0x10400d804f12ea))) (q (q (w 0x9f44ca404f803a 0x24f447289a312ee 0x248c0178918810b 0xbe04e833f0d26) (w 0xc0448f815112f9 0xb04355802f126e 0x7c042804f1a32 0x7e00e80410036)) (q (w 0x7c2a6856109c5 0x7e00e80410036 0x251448c851f101d 0x88a017c8cd1276) (w 0x232418488551622 0x1f5c3e487011246 0xc4a027c6910c92 0xbc027880f0176))))) (q (q (q (q (w 0x1ee4380860d0fc2 0x1ad42a8854f0c92 0x17c4ba402f8d22 0x13c017829a809f) (w 0x1a4431e88230cc6 0x10400d801f01b2 0x19d200dc01d0d7e 0x25141dc80391372)) (q (w 0x2ba00ec4c3138e 0x260c28783b90a3a 0x7400fc97f126e 0x109468c401d9032) (w 0x26a41dc8039015e 0x24f44bb8995135a 0x14340a3888a805f 0x159409882b51212))) (q (q (w 0xf42020c8cd127e 0xc4420c804f859a 0xf0c46680410882 0xdd40754041815e) (w 0xad44a187f50556 0x17e43008565081e 0x2242dd405f841a 0x2a3c1d4842103b6)) (q (w 0x13e4020805f143e 0x1e4c5568a67187a 0x13dc3f687e70fc6 0x24ec4a489450b0a) (w 0x26e2020c93f119a 0x271c042c2910072 0x121c1f240b3933a 0x3dc45140b58baa)))) (q (q (q (w 0x23e405a854d000a 0x5ec29080391376 0x275447c81f2800b 0x3464160861d145e) (w 0x5e42cb4005800a 0x215a05dc1770516 0x22540a380bb0e3a 0x15344cb88e101ee)) (q (w 0x2d6421c82948177 0x346416082fb0656 0x2b3427b83f50176 0x1e444ea8a7f1456) (w 0x26841dc80af0f12 0x2cc00288e1132e 0x7c4ba40058082 0x20dc1dc893a803f))) (q (q (w 0x1e243358313015e 0x364348860d091a 0xbc00e801f000a 0x260c1788304800b) (w 0x18cc2618703126e 0x317c40c869300ce 0x24b41dc87c4803b 0x7e18989c7128a)) (q (w 0x252448c8693106d 0x9cc33640419276 0x23e4498866b0d26 0x28dc0a240679342) (w 0x41401887e10a8a 0x142c3e280d909ee 0x2ce0bd88dd0b0a 0x45405dc36108c1)))))) (q (q (q (q (q (w 0x13542c482cd058e 0x248c34987c5069e 0x19c1dc80b311c2 0x2ca033c041021a) (w 0x19c4ba89830772 0xa6c00e801f0082 0x24da002c01b000a 0x1c2426a401d8e3e)) (q (w 0xc0cd401f993e 0x25fc4e380391a32 0xf644be40678666 0x260c01c8d190586) (w 0x7403384c312f2 0x1e0c68c40b39032 0x242448b815d0f9a 0x30f41e1824d1286))) (q (q (w 0x299c057816713b2 0x1e4c52c89ff1566 0x1fb43f087e303ee 0x1e6427b87a90e96) (w 0x20dc2c280010e7a 0x23344a48937128a 0x502000c333127e 0x16d445189bb0aae)) (q (w 0x414093850b0baa 0x2144e140c782f6 0x1a5c06383d908ea 0x14840bd8333091a) (w 0xe42568a2e810b 0x10fc05a89b88073 0x2141ef80d90a56 0x260c4dd88f9091a)))) (q (q (q (w 0x4033817b0072 0x11042078bca8003 0xe63d68191086e 0x26c0ac82c5036d) (w 0x1cf41e285510a56 0x13dc1fa858f0072 0x18345568a2b159a 0x1e443c989d514fe)) (q (w 0xee405787890f1e 0x265c4ba89a1133a 0x2cc000893b11c2 0x141758333005e) (w 0x2c743e787128003 0x2cac56b84a1067a 0x130c4e382430332 0x28cc389402f82f6))) (q (q (w 0x2b5c1ec833d0e52 0x260c1dc817b0332 0x25fc4c1850f0c8a 0x317c40c801d005e) (w 0x13e1b1804e805f 0x1fec0f186dd04d9 0x5d461e827b0356 0x21604d84fa80cf)) (q (w 0x21403383d9094d 0x2ab45338167009e 0x1f8c3c989ff146e 0x13dc3f687e10fce) (w 0x24dc4a289190b0a 0x19e49f88cd1292 0x16142d483d91255 0x24c448f892d0772))))) (q (q (q (q (w 0xcf428540b382f6 0x12c2024c8370092 0xf641bb814f1776 0x1754398854d0f6e) (w 0x2d6024817b15ae 0x152426d84210359 0x270c45185610a8a 0x2d408283d90216)) (q (w 0x46426a40b58092 0x26ec05a80d914be 0x271c4c1804911f2 0xbc03380b30092) (w 0xb440a404985d6 0x10dc221877d0136 0xd8419d836508c2 0xb61dc87130d92))) (q (q (w 0x2143be828b0319 0x1e243c789d5155a 0x2ea016cacd005a 0x1e4c4ff8713010a) (w 0x163c1db802d0fda 0xb3416384570b26 0xf644cd861b11ae 0x26744cb88e109aa)) (q (w 0xb6290893b0772 0x28415485ed0d3d 0x2874471867b047a 0xd0c24482b509ce) (w 0x235c68c8871067a 0x3d45ee85450a92 0x158430d82c31872 0x4141ec819f1336)))) (q (q (q (w 0x248c4cb88e1005a 0x7c49d83b9133a 0x25d44d08923133a 0x12449d88e1132e) (w 0x400282eb005e 0x2b5c0cc8804803f 0x1c4c50d8304805b 0x269c07a833d0686)) (q (w 0x26a4492802d07b2 0x268c4ca8357135a 0x400f893d11ca 0x1eaa000c00505d6) (w 0x27f406287130bf2 0x27fc13f40058772 0x7e3f08a7f0fda 0x1c42016c6b70001))) (q (q (w 0x287c39f805f0842 0x22cc09e881c805f 0x24fc0178d190582 0x15fc2be402f919a) (w 0x17e41ca8071048e 0x1cfc54880731552 0x39fc68c820d143e 0x1ab44a4802f0112)) (q (w 0x24dc01689430752 0xbe000801d128a 0x7d420181bf01fd 0xe04091850d0496) (w 0x15342328d19015e 0x13fc3c481650afe 0x12341b986c10d6a 0xbc06c86910c1a))))))))) (q (q (q (q (q (q (q (q (w 0x1b400e8945126e 0x9ac45f402f8002 0x202fcc9d0093 0x7d43c040678d5a) (w 0x1c62bf80a71822 0x15944dd853f1039 0x2ce04e82c116b2 0x24542be808900e5)) (q (w 0x22fc15a8189014e 0xee42788d07020a 0x26cc4e387ef0d66 0x8342ff800d11e2) (w 0x15144ff8444801b 0x16ec25a854d0f76 0x1cc61640b58986 0x1c405a80891522))) (q (q (w 0x1cfc2108395001a 0x17fc1d4820d0256 0x15fc053805e801b 0x12202fc9b311e2) (w 0x26cc4788c9d1d32 0x1c625783e08093 0x179c14081f100d5 0x15f42758c850936)) (q (w 0x1e40c480c100de 0x17da005c00b00a6 0x41c1004053872a 0x14c0fc86f100d7) (w 0x227c00583510afa 0x1c402a81890546 0xad4291805f0092 0x271c73a83b90d62)))) (q (q (q (w 0x2dcc19988f11366 0x346404e85ff0752 0xbc033802d001a 0x130c059400b8002) (w 0x17e40068d190016 0xb4033802f0002 0x36c44ea84d68017 0x1ac403582bb056e)) (q (w 0x1c444f83b900aa 0x23c44d98e75138e 0x3604e83a90666 0x14fc3dd8be30655) (w 0x130c16080b30bba 0x34641a3809d001a 0xb400583a9143e 0x2e017800100ce))) (q (q (w 0xfd408b828b09b1 0x23c44d989c709a6 0x118c245860e801b 0xee41cc80e31386) (w 0x3044277854f0aa2 0x1ab4006828f015e 0x20443f087890ad2 0x1a44246816b0c1a)) (q (w 0x1124400802d01b2 0x400580d90d22 0x19fc08d400b805e 0x13d420785270b1e) (w 0x299c55685f90e52 0x34643c5878f143e 0xee4161861b015e 0xea44be86ad1306))))) (q (q (q (q (w 0x23644bf89790d6e 0x1b401780010016 0x10542c5400b8002 0x6ea006c6490f72) (w 0x8aa016c43f0852 0x19fc20784c71212 0x287c27a85f90cfa 0x1adc4d383a91756)) (q (w 0x299c4bb89a311ca 0x2bc3c78aad0f16 0x435689ad0772 0xbe00589a9127a) (w 0xb0450986b7134d 0x279c0178d191b56 0x26b41dc80af0f12 0x24f400089a90d5a))) (q (q (w 0x2e000806d0016 0x3c2017c0d50cd9 0x192438082f10232 0x270a024c63d0dfa) (w 0x1b4a029c9af06b2 0x17e30688110946 0x1ae167844f03e5 0x18341a781f31365)) (q (w 0x14c414581b880df 0x1c63248701010a 0x5dc04c83b5060d 0x13c0a882750c8e) (w 0x1ea039c60d0f12 0x304429880710a06 0x18343f0810d051e 0x19243808085066a)))) (q (q (q (w 0x1e635b83a880e3 0x3044220858f000d 0x7c067879d0c4a 0x27405982c10d02) (w 0x11ea03dc3b90a42 0x15f4073812d0202 0x29c03a84eb0a8a 0x1c4c5d784f48167)) (q (w 0x2074409879314ce 0xee42e385f90fa6 0x24c059841b0c36 0x2e6435b892b0636) (w 0x1ec68c80791782 0x24b462f806b10ca 0x246446480311262 0x2c0338001123e))) (q (q (w 0x27f422085fc80d7 0xe43fc86b71286 0xfd40278c110b1e 0x25241cb8945003a) (w 0x1f843c48569127e 0x19243dc860d1022 0x1a4c000800b00ce 0x5cc120403980d6)) (q (w 0x1841b1836104c6 0xee43898e0f0f8a 0x23c44d989c700de 0x18cc381860d0f12) (w 0x1a4c3248701010a 0x14029406f85e2 0x18343c484fd00e2 0x1c608684c30d26)))))) (q (q (q (q (q (w 0x74c4768d0111f1 0x15340384079839e 0x1adc037828f00f2 0x1ac34985690072) (w 0xe6000800b00ce 0xd842b0811b0009 0x2f9c389858f1122 0x25fc087841f0c8a)) (q (w 0x25e449b88d91306 0x1a4c30687890072 0x1162002c06700d6 0x2fc62f84d307ea) (w 0x249c48c88c91262 0x1ee430687e1123e 0x114c10240398c92 0x1b641fa805f005e))) (q (q (w 0x23344a48945003a 0x46430687e1127e 0xeac0e68048805f 0x9431e86fd005e) (w 0x27a012c6910232 0x5cc1dc84850046 0x260c4bf83ab0a12 0x16c012893711b2)) (q (w 0x1bf401c890d101e 0x1a44324863d0e02 0x42b4800501b2 0x2002c0670016) (w 0x96002800180da 0xbe10c81cd06dd 0x15242a184890259 0x1af455885b48073)))) (q (q (q (w 0x10840af80388093 0x119c3db87ff1d22 0x7c20b87310466 0x21c201cc00f0376) (w 0xe40488cd90a16 0x4418b821f0092 0x361c40c4039811a 0x6845ab8ab10092)) (q (w 0x234008803905ba 0x29cc10f4011807e 0xc5c1fd82330056 0x30c2d987668057) (w 0x197474840399562 0xe45ab8d791cb2 0x1edc3f083a30056 0x1cb439889d51002))) (q (q (w 0x4468c8db1013a 0x461ec8c271126 0x5fc64883bd08c1 0x7f40fd83a30742) (w 0x28f43db81cd0682 0x91439687310de2 0x2062015cdb1013a 0xe8c01cc3f7074a)) (q (w 0x1cc44ea87b70fc2 0x3a8475b40498376 0x2b5c2a388711482 0x13401c89c680bf) (w 0x24402f89d50fc2 0xac68c808d0092 0x442a683d90632 0x89c1ec8e508023))))) (q (q (q (q (w 0x275453387e1084e 0x161426484cd0e5a 0x260c4bf8ad70a16 0x444ba897912ee) (w 0x1ee41e389f28023 0x27456387590e02 0x5ec29b8a108057 0x8c40cf88a30112)) (q (w 0x1a7c35185ed071a 0xac68c808d092a 0x224c2a285490842 0xae18c8105001e) (w 0x161439d8a390099 0x225c451889f02f6 0xac2a68561033e 0xca015c319001e))) (q (q (w 0x30846be81c11d66 0x1145c6838d1162 0x260c44880cb0ac2 0xac4bc897711b2) (w 0xf6408583450686 0x461758011020a 0xae00e83851289 0x11dc68c82dd02e1)) (q (w 0x22ac3f681c313fe 0xac2a686fb074a 0x24dc0a988670632 0xbac4a4893b0b0a) (w 0xaa022c3d9127a 0x42c18c888b0ac2 0x25242c2804507b2 0xae175893d1276)))) (q (q (q (w 0x11dc056805f1a31 0x11632487010826 0xe340e282df0809 0x67c74884c502c2) (w 0x151426d8355132a 0x1f5c0078893184e 0x225a024c1050c92 0x15342b0819f0672)) (q (w 0x260c2c2843a80bf 0x12426d897512ee 0x42c18c805f0a8a 0x1f5c022810507b2) (w 0xbac01580110c92 0xcdc06b4011801e 0x24ec127808501d2 0x1f84380893f119a))) (q (q (w 0x1141ab830100b6 0x162c336860d0c92 0x4406c81190d2a 0xae0468d188023) (w 0xbac4928c5f0839 0xa644444049801e 0x3464079886500cf 0x24c400185370096)) (q (w 0xf643cc82eb1256 0x1d5448f89230a42 0xe00788c91232 0x36446e82eb1261) (w 0x246449189250006 0x440248105001e 0x222409f87068007 0xc23c82230442))))))) (q (q (q (q (q (q (w 0x248c48f87551232 0xe0078011124a 0x225c451817b0a65 0x19ec351838d033e) (w 0x17c2a284db0cce 0x41431e8823001e 0x8bc18683c88023 0x67415784710efe)) (q (w 0x73c11e8265077e 0x11a43e280891a32 0x5ec11181670c3a 0x1a4c324870107da) (w 0x42c00880270d7e 0xca024c69305e2 0xec409a81c100d2 0xe342b08a211162))) (q (q (w 0xc0444881b50f8a 0x25d44bc897711b2 0x36460580110092 0x11408281190216) (w 0x46001869305e2 0x219c1cf82991115 0x3a46c88d1901a2 0x59c466893f0e1e)) (q (w 0xc0a019c6490e02 0x15145ee805101c2 0x1534605838d184e 0x42c1ed80d91116) (w 0x21401981050232 0x233449e893b126e 0x19243808011127e 0x3462008c0030d26)))) (q (q (q (w 0x88420387071482 0x247c491846d0446 0xce00789190eaa 0x24c42c2823b1259) (w 0x20ec069404589b6 0x114355892302d2 0x15142a484db0842 0x3c018891f1246)) (q (w 0x1260078c5e808b 0x3c3558a4105f9 0x2743558cd48097 0x22a4203804b1a32) (w 0x12420e85b50b0e 0x41456b87310f6e 0xcc34880d9008a 0x1d5448c8031184e))) (q (q (w 0x444928923123e 0x1662001c00f0006 0x6f41478c110a06 0x7ec13482d3021a) (w 0x11cc3618ac71426 0x1ec43ee875d07ba 0x12a414582c502ee 0x27414f82210906)) (q (w 0x1524275842c8023 0x2fbc2a240338a8a 0x1161c6856114d2 0x1a4c49e889705e2) (w 0x216c0e080168097 0x70c5ab83e8802f 0x32c4404017802e 0x17e45188991106))))) (q (q (q (q (w 0x1514028c45100a1 0x17c1c6856114d2 0x1b141d48b99002e 0x5e60586ad0d6e) (w 0xbc400b80111a31 0x1f842b4800f07da 0x2143198a590c1a 0x36426286490e02)) (q (w 0x7438b40118d26 0x158414c85491a32 0x1314008888b10ce 0x44408580d90096) (w 0x1ee400181050232 0x1a4c31e88230c92 0x5cc017834c8023 0x5e34982f10b96))) (q (q (w 0xbcc16886d905d9 0xb7415881f9069a 0x5c46688671292 0x346435686b7011a) (w 0x1c3c6c88089012e 0x214008858b0cda 0x1c040018569001e 0x1a4c31e86fd0c92)) (q (w 0x36402288908023 0x1a4c08281190216 0x35f2017c93705e2 0xec41fe82e1008e) (w 0xa4c75981c30736 0xd7c01180171926 0x172c1a6805b1936 0xbc4017858b0cda)))) (q (q (q (w 0x208c3818011126e 0x1a4c31e86330dfa 0x2192008c00300da 0x341c40882dd089e) (w 0x17e449685ed0fa6 0x1ab449583e31262 0x24c2011c00f0d6e 0x1ab41f1892b00ee)) (q (w 0xcac53f88110d6e 0x13cc46580231a32 0x15242a2841b0842 0x3c48f8bdd0066) (w 0x2f0c0c640238092 0x153c2a885290286 0x192436086b50f72 0x41401180d90d22))) (q (q (w 0x2324493891f0006 0x3c49280490062 0x16542da40338022 0x12440d7404582d6) (w 0x232c06e818501ce 0x24c20380a70086 0x24c45e080451152 0x1adc35683a9007e)) (q (w 0xc461380491232 0x64096403f801e 0x13cc3d281370856 0x12042a1819106ca) (w 0xcac2598421086e 0x13dc1fb87b70a06 0x343c6d8801f0e62 0x1484011803f1a32)))))) (q (q (q (q (q (w 0xc4493891f0006 0x4400789250092 0x19c68c40198066 0x10cc387855310ca) (w 0x6406c8691049e 0x4448f89250066 0xe001806d001e 0x5dc00b4011845a)) (q (w 0x1f842ea876b0076 0x225407285530fda 0x32c26888b51c2e 0x26744d088711d22) (w 0x46417888e1132e 0x23ec70b8454802f 0x5c1f8825d1d36 0x6c42e840178232))) (q (q (w 0x1942408503086e 0xfc40f28ceb085e 0x26541ab89a309c2 0xa9416e82d5002e) (w 0xa1c36b80d90232 0x126200bc2f10c06 0xbc44881e1071a 0xbc40bd81110216)) (q (w 0xb7418b401991b2 0x5c00c82a50b6a 0xc3c22f849f1306 0x1aac0078c4b19c6) (w 0x5ec2498b511a32 0x1aac3628011087a 0xc04780030926 0x4411b80028023)))) (q (q (q (w 0x17413282128007 0x1f142348111039e 0x34841a640118042 0x5e31e86fd0b16) (w 0x25c0dc806317d1 0x7600e80408033 0x3462010c2dd1a31 0x96468c40238406)) (q (w 0xce1058d18805f 0x346201dc20f1a31 0xacc68c403f8556 0x10e12b8d188083) (w 0x3462022c2a71a31 0xb6c68c40478142 0x12e16b8d188093 0x346202ec2a11a31))) (q (q (w 0x205c68c405f85aa 0x1966398d1880c7 0x2572033c2391a31 0x2e6468c4069850e) (w 0x1be0408d1880d7 0x3462038c2c91a31 0x65468c40779546 0x20661a8d1880f7)) (q (w 0x3462046c38f1a31 0x28c68c4093981a 0x27e1188d18812f 0x3462050c40b1a31) (w 0x6a439d4017802e 0x17842ed86648147 0x2b6320839c814f 0x39dc33580110cd9))))) (q (q (q (q (w 0x27fc41180a706b2 0x4617886330c7a 0x257c2b3883712a1 0x2ee31580cc8167) (w 0xecc10b81cd0899 0x1624443852f076a 0x208c05386330ed6 0x175a05fc2f10c7a)) (q (w 0x1e4c3b5870302ae 0xc00240c18772 0x31e16084c68187 0xc49980c31279) (w 0x32e282897e8187 0x7649e808f0039 0xc00880b312a5 0x1aac00e86930c06))) (q (q (w 0x5ec05640118666 0x29bc22f84310116 0x4421e830f190e 0x1aac00e86030006) (w 0x2ca008c6b70666 0x2682045c95314de 0x208c053899d083e 0x2b634982f10c7a)) (q (w 0x191c02783610349 0x29c47c89c7128e 0x2ea027c69305e2 0x23c411f82bb06c2) (w 0x383c5f380c10b0a 0x2b4027846f066e 0x7404582f10196 0x180c19980030c9e)))) (q (q (q (w 0x1f843c486330d56 0x2d4431e88230c1a 0x4635b80110d26 0x7649b863f0185) (w 0x18cc4ff801901d9 0x14e2027c6490f72 0x441ec408b83f2 0x10dc01e80268023)) (q (w 0x13c0c6403d8d26 0x304428184e9007a 0x254c4a68567009a 0x20443f0895511a2) (w 0x18d432487b90c1a 0x24cc1d4869312b6 0xf6008800312b2 0xf400186ad0035))) (q (q (w 0xa5200dc0110926 0x304400c80ed0882 0x254c4a68b37009a 0x27fc30688110fc2) (w 0x234432487b90c66 0x256c4ac861b12b6 0x29c00d800312be 0x18f441180c305e2)) (q (w 0x132a00cc6930022 0xee426a82c700c2 0x26a44d6897706fa 0x1c0c001802511ca) (w 0x208c17880a70c66 0xd8c1b086930c7a 0x2fc00d801100a6 0x124c06180190d26)))))))) (q (q (q (q (q (w 0x9c4af40198022 0x256417881bd16f2 0x24cc468895512b6 0x328431987030006) (w 0x9e00886930032 0x270a01ec01d0031 0x29c03c846f00e6 0x1a4c31e882305e2)) (q (w 0x271c09489be809b 0xbc4053804d11e2 0x18f4411801b007a 0x1a4c00880191942) (w 0xf0c4904019804e 0x2044490401b8c36 0x191c30683610786 0xbaa013c2c1128e))) (q (q (w 0x124c012403d8032 0x28a026c0110006 0x1b44a8840d0b0a 0x256400c894d0ace) (w 0x254c01e895f0022 0x136026803d8006 0x26a44d386350001 0x4400c8003009a)) (q (w 0x3144af4001807a 0x1e4c369815512b2 0xc5400d40118c66 0x6e3ef88e68033) (w 0x246c4928c4b0009 0xd4002c0010006 0x14001800a807b 0x1adc21e404d807a)))) (q (q (q (w 0x1b5c643808f097e 0x1aac002803d009a 0x24946258024807b 0x600080031236) (w 0x2c0004025806a 0x10f201ac0250006 0x321c04784bf00da 0x401280350dae)) (q (w 0x362012c6ab007a 0x4142a684210a92 0x1a41478409001a 0xd60018cab129a) (w 0x257c14886b712a1 0x254c2b38cab0d56 0x76012801d0006 0xf614e808b0969))) (q (q (w 0xc002800b0039 0x761ec802516a2 0x2534206851912a1 0xeec23f40258006) (w 0x5e437c81bb0cfe 0x51c00f83f4809b 0x33c223404f8a9a 0x154026804e80a7)) (q (w 0xc2c60a801b111a 0xae4029854d14ee 0x257c30d8a03057a 0xb42d880250d5a) (w 0x159c01b8cab006a 0x256c4a6895312b2 0x1400188d112aa 0x2c00e84930186))))) (q (w 0x742498003000a 0xc0058036800b 0x6e000801d0926 0x159c655806d0049) (w 0xc005895312b2 0x14000801d0926 0x23ac4c140018036 0x1c9771162)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,186),(1,9297861639570052546638),(3,3874194599633979097127),(4,14362787926),(6,35667481138241510176317454),(7,1581239),(8,5111746634092801761945092966809648),(9,98967590600843),(10,98967590600851),(11,53197089990071278077591574),(12,61147023387114284898809461897366470690),(15,106695673542765265587658766),(16,106114751537198),(17,100616656707630),(19,2535593388461943326972270466162722),(21,128655813247022),(23,129205167022126),(24,119309226369078),(25,100616522227758),(27,12281446446),(28,1585386923991244888),(29,11208286254),(30,6775072593525142472960533355421710),(31,96768433111086),(32,93469629595694),(33,102815813951534),(34,94019452526638),(35,79724190720046),(36,97318121644078),(37,97318390079534),(40,2810227407627877005381146854438243982740865139),(41,279807093454690251466082738210),(43,4353918048985189834794),(44,19109883752081895022612826845838852122),(46,97318256042030),(47,106114751766574),(49,103915459821614),(50,657603620183785518),(51,7121294495597609680942),(53,124259243450414),(55,6973711529760827613230),(56,102816619036718),(58,14228750536),(59,842269897073451054),(61,124256223830062),(62,14564384972),(64,124256626204718),(66,157235464822791),(70,61057026490673648194641966),(73,842267148361449518),(75,8707705471039519727662),(79,833264898251276334),(80,797216856154308654),(84,117659959230615),(85,1823976541990764550),(87,1441252493656334396),(88,76170960693832914844704810),(90,532377689667702896187281031182),(91,106115490029744),(92,65288783350142316842197135),(94,4353927056184914296874),(99,111225344864161882050142255),(104,1841990940500246534),(125,66497856869814173953056908),(129,292187098421030722287620603918),(132,1823976542460633098),(144,11437512798288398925862),(156,102816686727334),(163,15052993577442018426905),(164,8043757813818898055367),(165,15167987758),(166,4058576460431671746583),(170,11807051219843796566064),(177,121510599155912),(183,61964384938171274156474513),(192,222846737750257574251306500102),(197,12987070839973862924367),(199,8043591158639566749851),(201,102815948431406),(206,1751930493898776586),(207,981884784526180375),(209,950359589014364275),(220,19193348110),(221,19193315342),(227,1072111386435963143930698194958),(234,91819019944070),(235,43525498965740446626021424),(236,98416089710726),(241,14905419600110310195234),(243,95117554827398),(244,99515601338502),(247,4353927045188724244502),(255,1859771),(260,842268247806033966),(276,106115422920864),(281,12987642854854053462032),(282,842273747646120104),(291,37783101309060161311834191),(298,4612217503663067365405),(312,98967590625448),(314,35667481093187919031844878),(317,1824007879146037254),(321,4169432579004432842799),(324,1532018),(326,1841990941238583302),(327,531486884946968655),(335,1360147563759820814),(364,80273610948623),(370,76170960693796082278916175),(380,105558351159343),(381,15238852620565615075362),(395,1179729),(396,15705055338),(400,76170960693801030484082702),(419,127557778727065),(438,123323420671525002857349199),(444,114856586921469712085499964),(445,9298212975317105770538),(449,6715425585332478730355),(451,101716369694873),(456,1950106471165780006),(468,15705333875),(483,827014676446357344867326672910),(488,175926222979120),(499,309519165923762285324668370958),(505,175926223011896),(506,1585335794821357645),(512,579421831557904821954267439158),(516,7084081193046264823855),(529,4612203991214515216463),(531,193520556802136),(538,797202012613124156),(549,127558517203158),(558,981902380739747955),(583,3724613749461285041430103975931019344799350811),(585,1917039),(597,1711436585663037532),(603,76170370118764195809599576),(605,479138343840596640478417246265181223534617),(611,13577312605488510992432),(615,940910600227007776967636115516),(627,4612208495362153349176),(631,1657386792058101839),(643,14020088509750865256508),(647,1135026959375114318),(649,8634058076092466167834),(650,309520072839559989372977274906),(659,911200039874260797697844584496),(665,64984375021789981207912474),(666,208915598712892),(671,130870278707375524349861902),(691,105559626489920),(694,157233853972505),(696,1558296054712647706),(699,12322906976431257542726),(709,64878568194062),(719,37783285776493750373294106),(723,14020088509751939129436),(728,963875881360449600),(736,531486883738501137),(738,292764765326065678),(739,1135034663943438451),(740,531485235679559768),(772,8043753311868605218931),(774,27716927598),(793,28991996014),(798,28186689646),(803,531486882799255599),(804,28723560558),(805,28455125102),(806,4353913537139225280591),(817,13651572516919498924133),(822,64878568226838),(827,14564253847),(828,96768164479022),(850,119861197480051),(864,531485235679559760),(871,1441214007528063023),(873,531485233531813936),(878,13578424996245872812077),(881,4169256925423617753102),(883,175926223011888),(892,15089887040847405711394),(896,3514655),(903,64876488024086),(906,37783101309056862374191133),(916,14020660531774391697468),(921,7516577807),(934,1504245711217672239),(941,34155991687194967395319822),(949,3547447),(958,111234162448364260909916233),(969,3547457),(974,33247858386374253621854222),(985,1630431714076123171),(988,3514703),(998,4169432588352093806640),(1003,3514715),(1013,111225344864161880439529519),(1015,80273610948720),(1016,1053922586415644778),(1019,106115422724249),(1025,3481963),(1031,157236001693722),(1036,119853277724753),(1041,3449203),(1051,4612217503663067455568),(1073,100953939450947229094297614),(1077,127558516924462),(1091,531485233531781168),(1129,864771402066083904),(1145,911197620510326365049899040876),(1158,157236001693710),(1161,12282290222),(1168,7464206541842138004810708526923810),(1187,531486882799222831),(1224,1585386373430124623),(1267,3383599),(1271,70125040206581023823298711),(1279,3547423),(1290,4058639521273291685902),(1292,1288082823433101326),(1301,3514721),(1306,707150362641645626),(1313,106114214789265),(1324,3547439),(1330,1134992873239355453),(1331,3416445),(1332,134154848501913),(1333,12765849529274463830094),(1340,842273747645841542),(1343,3383631),(1357,9298212941231439749181),(1360,119857237196827),(1368,138553096110173),(1409,118761685459079),(1412,123617277192009961460531234),(1418,1441220604597829661),(1448,909359),(1474,968376736571383955),(1493,138554169466976),(1494,14497022069),(1502,842259452384034894),(1513,15168250022),(1541,14430052502),(1544,1585329197751697487),(1547,968382784086392978),(1555,14497095849),(1561,972895730300936330),(1567,117269494144196338226946082),(1571,122105197422654854925770786),(1583,100062068351030),(1587,8006855301971831169081),(1605,15167774855),(1607,104581381609640741120475162),(1609,9664061455),(1616,15704383535),(1621,105557411618831),(1629,56826413423925238221193362),(1632,124259176595590),(1635,15167963207),(1638,8634058096986408353871),(1644,1134986279256711183),(1645,56826413423925238221193367),(1671,100059182391311),(1674,119311374590104),(1695,96768432914478),(1721,104581381537580950206963790),(1726,98967590600782),(1746,197919140020263),(1748,968367938397724810),(1749,6442835983),(1761,869297544030847121),(1808,119857237327899),(1811,4612167953620597448718),(1845,70728875764939349811650614),(1874,138554169466958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2002c3930001 0xbfc000400b8d5e 0x761e580008037 0x2012c3d30001) (w 0xbc000402d8d72 0xd60c38000805f 0x2026c3ad0001 0x60c000404f879e)) (q (w 0x1a61d7800080c3 0x2036c6bb0001 0xe9c00040738512 0x22e0c9800080f3) (w 0x2021c0430001 0xf54000408f879a 0x29e0028a348147 0x2056cc170001))) (q (q (w 0x8d400040b399b6 0x2fe3fb80008177 0x602033c0670001 0x8240004005800a) (w 0x30e6e180008183 0x2062cb850001 0x1bc00040cb977a 0x1c6038800080df)) (q (w 0x2066c1390001 0x8a4000407780ee 0x24e0498000819f 0x204bc0970001) (w 0x7fc00040d394f2 0x665d800081ab 0x8e1bf80230199 0x24c206bc4ef12f1)))) (q (q (q (w 0x36662f8923106e 0x36e11e802f06f5 0xa3c60887b3091d 0x1f8431989ff0986) (w 0x200c32487b90c1a 0x204406b80e38c96 0x1840f440d78c1a 0xdd406640e5806a)) (q (w 0x8c045804504e2 0x22b42cf895e8047 0x1164ac894d12a2 0x126024804b0175) (w 0x1dc01f803301a5 0x5b44a840338092 0x24c4200891e8093 0x22b402480448097))) (q (q (w 0x22a40b6859e808b 0x24ac498891f1246 0x2544211894c8093 0x19203bc95f12b2) (w 0x1a3422e4065814a 0x2ee00d833101de 0x152c34c80e10661 0x1a8a069c01b0a92)) (q (w 0x3e419780751a2a 0x17fc06980bb01fa 0xea40a582710bde 0x1e4036808b005e) (w 0x112c29d80ee8177 0x17b435086a7065e 0x52c138801b0176 0x2ee045802f0752))))) (q (q (q (q (w 0x1b0411980910a1d 0x28ac0b780b1062e 0x42048c4930c92 0x1ff40f186dd058e) (w 0x35cc04d80d10156 0x198c1b180911c42 0x208c0e8805b0696 0x162c3eb876b1022)) (q (w 0x18f402580170cda 0x1dc32486330c1a 0x182400480a90d22 0x17bc2ff869900ea) (w 0x2c064830d047a 0x124c03c80b700da 0x1a3433d80dd020a 0xbc1d4814b04e2))) (q (q (w 0x19dc35340118116 0x37419880110bda 0x9c403c801b0176 0xbc04583a90296) (w 0xe44025401183f2 0x5e24986910c66 0x16e2f7869d0a91 0x16c2f681490b8d)) (q (w 0x16e35280ef09da 0x1de2f7869d1865 0x16c03b85ed13dd 0xe1c19480170012) (w 0x10c0fc801106be 0x2dc036801b0016 0xea40a5827100f2 0x2242008c08b005e)))) (q (q (q (w 0x36450c819f10c6 0x36c2c587010f72 0x5e01784930c92 0x24c44928247123d) (w 0x5c349892d1256 0x2c04180fb0afe 0xbc1d4814b04e2 0x389c48f405b8116)) (q (w 0x24ac49889231152 0x16c03bc0170d26 0xcbc03a80b90107 0x9c400586a30d1a) (w 0x22c01783a90296 0x246044807900da 0xc42b08693002d 0x36a404180748137))) (q (q (w 0x10c35180910d1a 0xea40a582710016 0x1e4036808b005e 0xbc03b40838112) (w 0x247c05a892480ef 0x1d434984ed125a 0xe1c03b805b002e 0x224052809b0106)) (q (w 0x19e466085f90842 0x442f88bd30bee 0x10c03680790926 0xbc1d480930016) (w 0xd8c05040118116 0xc5c0f181b30692 0x161413d864d0cc2 0x188c04283c700b2)))))) (q (q (q (q (q (w 0x119c05e80570aee 0x26fc4bf89c7133a 0x36429388f11366 0x1c043dc876b1022) (w 0x1924319860d01b6 0xbc24982b5047a 0x24942c287cc802f 0x24b44988923123e)) (q (w 0x5e15a80170d26 0x5b4021c6510a29 0x22a448f87150b1a 0x15e49589311246) (w 0x17e4210806d002d 0x4402e85f10bee 0x52c138830d0016 0x46045802f0752))) (q (q (w 0x26844ce861b098d 0x4640f784e11336 0x1a4430688110096 0x2415a85f90842) (w 0x17c42fb849300da 0x2c01d806b0102 0x134008802f0752 0xe0c21a88d28023)) (q (w 0x28c027806f0026 0x72a000c0010762 0x125c2e480970056 0x1a4c0d381af0afe) (w 0x1f42a68031010e 0x5e05185450ac2 0xbe34881210095 0x1a440fc86330ed6)))) (q (q (q (w 0x37c00b80091982 0x1a405982e90346 0x1ec00080150146 0x2c01683a90926) (w 0x192000c06d0022 0x19c010808f0026 0xc5c3608ccc8027 0xfac0f38063008e)) (q (w 0x210c1d887290026 0x2c55884930c1a 0x2a840718e208027 0xc840dc83790a6a) (w 0x4c00a80630112 0x192438083b10e52 0x2ac4249860d1086 0x2a8428940138016))) (q (q (w 0x15142a68427002b 0x4c03480b30346 0x1ec000800b1562 0x192451580110752) (w 0x5e036802d0926 0x39ac71380890181 0x24c449188a9123e 0x8634983831256)) (q (w 0x4010801300d1 0xea403d800b00da 0xba009c011005a 0x33040fc801305d2) (w 0x18cc00b876b0012 0xea4249807b0042 0x440058001005a 0xac173400180da))))) (q (q (q (q (w 0x58c01f85c9011a 0x2b40d785ed0afe 0x29a403e812d00fe 0x17fc03481d9005a) (w 0x4e351854d0d42 0x2466081f9005d 0x1a4c319876b0026 0xc9418f86a30062)) (q (w 0x1a4174801b0646 0x7b4036800b004a 0xb424980d503e2 0x319a009c0110002) (w 0x2200bc54d096e 0x34fc0448017121a 0x1a8c36983f3056a 0x74193832d008a))) (q (q (w 0x192438080490762 0x5e24986330f26 0x124c55885c90029 0xc9418f86a30a9a) (w 0xb4005801700d2 0x1a4c02b892c802b 0x40168013002a 0x6008800b00da)) (q (w 0xb642338cc71429 0x29c06581d50fe2 0x4e0b28061006a 0x336430d885f1241) (w 0x299454d83610b82 0x55402286d3110e 0x34fc06082b500be 0x1c0413081b90112)))) (q (q (q (w 0x204431987930c92 0x63c02484930c1a 0x124c03d80130042 0x594005802d0752) (w 0x4e008800100da 0x144c36085331031 0x19243eb8ab1191e 0x203c00481650926)) (q (w 0x59402486490e02 0x10c38a40158926 0x248c454891f0b1a 0x1a4c496892b1262) (w 0x4c072802d002a 0x2c000816500da 0x10406a8c8a8003 0x1cc00880010076))) (q (q (w 0xcc24981d68003 0x17e42e2810506ba 0x1cc01683a910d6 0xad4044835f006e) (w 0xdd404f8023007e 0x40388913019a 0x4626783188003 0x186c2d3867b11e5)) (q (w 0x4e1c683191562 0x5652180c31af9 0xa7200bc06d12a1 0x29fc01e401b829a) (w 0xa0c3c485f913ce 0x7616086390d9e 0x15141c680510d45 0x15844af8c271606))))))) (q (q (q (q (q (w 0x26ec4e388a304ea 0x130c4a940219816 0x15842a484210812 0x8e000895b111a) (w 0x1461f83611629 0x1d342358467033a 0x227c2b085490842 0x6c16089b3137e)) (q (w 0x42c0888105053e 0x35c44a4005822a 0xec4008401b912e 0x204400d80bf0026) (w 0x227a008c60d1086 0x1b40088e21017e 0x1e4c3dc80050046 0x243400480210372))) (q (q (w 0x41408586490e02 0x18cc52c829f0b16 0x2c349802d1942 0x29ac4ba40058002) (w 0x151405f806d09b6 0x224413a8561129a 0x84002897912fe 0xa7c082810b0012)) (q (w 0x1c04005858b121a 0x18cc52c86490fae 0xb434980011942 0x460678014800b) (w 0xa3412a84c9028d 0x22c46d580030ada 0x440e281c31122 0x260c75280271956)))) (q (q (q (w 0x274399897911b2 0x2c0028c930132 0x465086490e02 0x62a001c02d0d26) (w 0x244928c5f003e 0x24b403689230096 0x247c31f89310062 0x4687802d0002)) (q (w 0x1c3a001c00b0006 0x1604e8633038e 0x32ac4a9800d129d 0x16c45a8895b129a) (w 0x7c0c580168013 0x159c30d80530a9a 0x257c468895912a6 0x148404e8b51001e))) (q (q (w 0x28ac4c886a6801b 0xa743ad87590bf2 0x741af80cd03f2 0x46160809d0986) (w 0xb043ce80190dc5 0xd7c58484e68027 0x86c066867d0ffa 0x4c0fc80071b4a)) (q (w 0x1fac06384c1097a 0x269c4d6853f103a 0x4447289a31756 0x2d44199800d0582) (w 0xf9c4c2400d813a 0x261c4c9806d0986 0xb040028691131a 0x3c04e800d0012))))) (q (q (q (q (w 0x163c255400596a2 0x4c26480070cfa 0x212c29387eb0efa 0x40c29f87ed103a) (w 0x204400c400796a2 0x2630689470c8e 0x34432981750ae1 0xe428781470b4e)) (q (w 0xd1c448806d12ea 0x149c3f585f90992 0x1f643f6881d1096 0x3a940038099012a) (w 0x24199897912ee 0x3c4a682f912fa 0x1e5a888d91306 0x143c2a68bad0b4d))) (q (q (w 0x28ac533806d0072 0xd7c00c881b1026 0x1c3c980af0d9e 0x25344c188d916a2) (w 0x25dc000800f05f2 0x1a444b9400792fa 0xbe44be8009000e 0x1446c8983129a)) (q (w 0x45a88003001e 0x332002c00b005a 0x15241c083470bda 0xdb40a3854d113e) (w 0x227a003c9a91366 0xdb40a38007024e 0x1e4d483f51366 0x1b433f85071339)))) (q (q (q (w 0x212c0038b090df2 0x271c47889b30fda 0x256c15d82b71352 0x9ea004c001001e) (w 0x1b44ce83c70052 0x311c00387e114fe 0x6ec0dc83c11612 0x243c989ff07e6)) (q (w 0x25fc47889b316a2 0x256c15d89a9138e 0x1522004c001001e 0x15841a381270bda) (w 0x27fc08481ba801b 0xda425d8c470fda 0x1fbc02a800d113e 0xd7c06680c50422))) (q (q (w 0x415b82bb0012 0x271c4bf88f11366 0x264d4800f12b6 0xdac066800d113d) (w 0x1b9c1e88b0906be 0x1fb400382fb0f12 0x45a880090a7e 0x271c4bf88f11366)) (q (w 0xb92003c00f12b6 0x1c4bf898f00da 0xc00580050e66 0x39802d0002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h16 h31 h79 h97 h103 h112 h115 h120 h124 h125
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3803,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z941 u51 51),(R (R Z1655 u95 95) u128 128),(R u124 (R u115 Z2682 115) 124)⟩,⟨⟨Z287,Z3918,Z287,Z287⟩,(R u82 Z1120 82),(R u34 Z1910 34),(R Z2989 u60 60)⟩,⟨⟨Z498,Z4019,Z498,Z498⟩,Z1273,(R u34 Z2125 34),Z3337⟩,⟨⟨Z643,(R Z4111 u103 103),Z643,Z643⟩,(R u124 Z1430 124),Z2330,Z3601⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3835,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z983 18),Z1746,Z2761⟩,⟨⟨Z329,Z3937,Z329,Z329⟩,Z1156,Z1962,(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨Z542,Z4039,Z542,Z542⟩,(R u82 Z1319 82),Z2170,Z3434⟩,⟨⟨Z703,Z4132,Z703,Z703⟩,(R (R Z1473 u31 31) u61 61),Z2364,Z3641⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,Z1032,(R u34 Z1813 34),Z2863⟩,⟨⟨Z402,Z3958,Z402,Z402⟩,Z1191,Z2017,Z3195⟩,⟨⟨(R Z587 u16 16),Z4058,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1356,Z2211,Z3496⟩,⟨⟨Z815,Z4159,Z815,Z815⟩,Z1513,(R u63 (R u15 Z2402 15) 63),Z3703⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3899,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,Z1854,Z2932⟩,⟨⟨(R u65 Z441 65),Z3997,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1225,Z2076,(R u63 Z3267 63)⟩,⟨⟨Z616,(R Z4079 u103 103),Z616,Z616⟩,Z1395,(R u124 Z2259 124),Z3553⟩,⟨(R u18 Z890 18),Z1542,(R u34 (R u18 Z2561 18) 34),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3813,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u115 Z952 115),(R u34 (R u1 Z1666 1) 34),Z2713⟩,⟨⟨Z300,Z3923,Z300,Z300⟩,Z1130,(R u34 Z1918 34),(R u124 Z3003 124)⟩,⟨⟨(R u15 Z517 15),Z4024,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1285,(R u34 Z2134 34),Z3352⟩,⟨⟨Z653,Z4116,Z653,Z653⟩,Z1437,Z2335,Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3841,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z997 82),(R Z1769 u51 51),Z2773⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3944,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R Z1176 u95 95),Z1970,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z554,Z4043,Z554,Z554⟩,(R u82 Z1328 82),Z2179,Z3456⟩,⟨⟨Z719,(R (R Z4137 u112 112) u120 120),Z719,Z719⟩,(R u125 Z1491 125),(R Z2376 u112 112),Z3654⟩⟩,⟨⟨⟨Z172,Z3878,Z172,Z172⟩,Z1044,(R u98 Z1826 98),Z2881⟩,⟨⟨Z406,Z3983,Z406,Z406⟩,Z1198,Z2025,(R Z3200 u61 61)⟩,⟨⟨Z594,Z4064,Z594,Z594⟩,(R Z1364 u31 31),(R (R Z2221 u111 111) u123 123),Z3517⟩,⟨⟨(R (R Z826 u79 79) u112 112),Z4166,(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,Z1526,(R Z2459 u16 16),Z3722⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3903,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1087 18),Z1867,(R Z2938 u61 61)⟩,⟨⟨(R u65 Z449 65),Z4002,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,Z2088,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z620 15),Z4088,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1406,Z2276,Z3578⟩,⟨(R u82 Z903 82),Z1551,(R u98 (R u82 Z2587 82) 98),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u115 Z963 115),(R u34 Z1719 34),(R Z2726 u61 61)⟩,⟨⟨(R u15 Z309 15),(R Z3928 u103 103),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1139,(R u98 Z1938 98),(R u63 Z3030 63)⟩,⟨⟨(R u15 Z524 15),Z4029,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u18 Z1293 18),(R u98 Z2151 98),Z3380⟩,⟨⟨(R Z667 u79 79),Z4121,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1441,Z2342,Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3850,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1007 82),(R (R Z1794 u97 97) u103 103),(R Z2801 u120 120)⟩,⟨⟨(R Z377 u16 16),(R Z3949 u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1180 u95 95) u119 119),Z1979,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R Z561 u79 79),Z4049,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1337,Z2190,Z3464⟩,⟨⟨Z723,Z4144,Z723,Z723⟩,Z1500,(R u63 Z2388 63),Z3670⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3882,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1052,(R u98 Z1836 98),Z2914⟩,⟨⟨(R u1 Z420 1),Z3987,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1205,Z2031,(R Z3229 u128 128)⟩,⟨⟨Z599,Z4069,Z599,Z599⟩,Z1370,Z2228,Z3525⟩,⟨(R u18 (R u1 Z838 1) 18),Z1530,(R Z2511 u51 51),Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3908,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),Z1875,Z2947⟩,⟨⟨Z459,(R Z4009 u120 120),Z459,Z459⟩,Z1248,Z2102,Z3321⟩,⟨⟨Z628,Z4101,Z628,Z628⟩,Z1421,(R Z2299 u61 61),Z3587⟩,⟨(R u82 Z910 82),(R Z1628 u31 31),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3767⟩⟩⟩,⟨⟨⟨⟨Z88,Z3830,Z88,Z88⟩,(R u18 Z972 18),(R u98 Z1737 98),Z2753⟩,⟨⟨(R u15 Z317 15),Z3932,(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1151 u31 31),(R u98 Z1949 98),(R u124 Z3111 124)⟩,⟨⟨(R u15 Z531 15),Z4034,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u18 Z1303 18),(R u98 Z2158 98),Z3399⟩,⟨⟨Z681,Z4126,Z681,Z681⟩,Z1455,Z2354,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3856,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u34 Z1802 34),(R u63 Z2815 63)⟩,⟨⟨Z384,Z3953,Z384,Z384⟩,Z1186,Z2011,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z574,Z4054,Z574,Z574⟩,Z1349,Z2196,Z3489⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z4148,(R (R (R u15 Z748 15) u16 16) u31 31),(R (R (R u15 Z748 15) u16 16) u31 31)⟩,Z1504,(R u63 Z2396 63),Z3686⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3886,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1064,(R u98 Z1840 98),Z2922⟩,⟨⟨(R u1 Z426 1),(R Z3993 u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1213,(R (R (R Z2062 u103 103) u112 112) u120 120),(R u63 Z3242 63)⟩,⟨⟨Z612,Z4074,Z612,Z612⟩,(R (R Z1390 u95 95) u123 123),(R Z2247 u60 60),Z3542⟩,⟨(R u82 (R u65 Z864 65) 82),Z1538,Z2541,Z3741⟩⟩,⟨⟨⟨Z275,Z3913,Z275,Z275⟩,(R u82 Z1113 82),Z1898,(R Z2962 u123 123)⟩,⟨⟨Z488,Z4015,Z488,Z488⟩,Z1262,(R Z2112 u97 97),Z3328⟩,⟨⟨(R u15 Z633 15),(R Z4106 u103 103),(R u15 Z633 15),(R u15 Z633 15)⟩,Z1426,Z2309,Z3594⟩,⟨Z917,Z1643,Z2647,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R u1 Z9 1),(R u1 Z9 1)⟩,Z948,(R (R Z1656 u95 95) u128 128),Z2700⟩,⟨⟨Z288,Z3920,Z288,Z288⟩,(R u82 Z1121 82),(R u34 Z1911 34),(R Z2991 u60 60)⟩,⟨⟨(R Z509 u66 66),Z4020,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1274,(R u34 Z2128 34),Z3339⟩,⟨⟨Z650,(R Z4113 u103 103),Z650,Z650⟩,Z1432,Z2331,Z3602⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3837,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z984 18),Z1751,Z2762⟩,⟨⟨Z332,Z3939,Z332,Z332⟩,Z1158,Z1964,(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨⟨Z546,Z4040,Z546,Z546⟩,(R u82 Z1322 82),Z2173,Z3439⟩,⟨⟨Z705,(R Z4133 u112 112),Z705,Z705⟩,(R u125 Z1480 125),Z2365,Z3642⟩⟩,⟨⟨⟨Z150,Z3873,Z150,Z150⟩,Z1037,(R u34 Z1814 34),Z2869⟩,⟨⟨Z403,Z3960,Z403,Z403⟩,Z1192,Z2019,Z3197⟩,⟨⟨(R Z588 u16 16),Z4060,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1357,(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨⟨Z817,Z4161,Z817,Z817⟩,Z1515,Z2446,Z3706⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3900,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),Z1855,(R Z2933 u61 61)⟩,⟨⟨(R u65 Z443 65),Z3998,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1230 u120 120),Z2077,(R u63 Z3268 63)⟩,⟨⟨Z617,Z4081,Z617,Z617⟩,Z1399,(R u124 Z2265 124),Z3561⟩,⟨(R u18 (R Z900 u2 2) 18),Z1545,(R u98 (R u82 Z2577 82) 98),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,(R u34 (R u1 Z1668 1) 34),(R Z2721 u61 61)⟩,⟨⟨(R u15 Z302 15),Z3924,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1132,(R u34 Z1922 34),(R u124 Z3004 124)⟩,⟨⟨(R u15 Z518 15),(R Z4025 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1286,(R u34 Z2137 34),Z3359⟩,⟨⟨Z654,Z4117,Z654,Z654⟩,(R u124 Z1438 124),Z2337,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z998 82),(R Z1770 u51 51),Z2776⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3945,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R (R Z1177 u95 95) u119 119),Z1971,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z558,Z4045,Z558,Z558⟩,(R u82 Z1329 82),Z2180,Z3460⟩,⟨⟨Z720,(R Z4138 u112 112),Z720,Z720⟩,(R u125 Z1492 125),(R Z2378 u112 112),Z3661⟩⟩,⟨⟨⟨Z175,Z3879,Z175,Z175⟩,Z1046,(R u98 Z1827 98),Z2883⟩,⟨⟨(R u1 Z408 1),Z3984,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,Z2026,(R Z3201 u61 61)⟩,⟨⟨Z595,Z4065,Z595,Z595⟩,(R Z1366 u31 31),(R (R Z2222 u111 111) u123 123),Z3519⟩,⟨(R (R Z828 u79 79) u112 112),Z1527,(R Z2460 u16 16),Z3724⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3904,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1088 18),Z1868,(R u125 Z2943 125)⟩,⟨⟨(R u65 Z450 65),Z4003,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1236,Z2091,Z3317⟩,⟨⟨(R u15 Z621 15),Z4093,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1411,Z2285,Z3579⟩,⟨(R u82 Z906 82),Z1552,(R u115 Z2624 115),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,(R u34 (R Z1729 u2 2) 34),(R u125 Z2731 125)⟩,⟨⟨Z310,Z3929,Z310,Z310⟩,Z1141,(R u98 Z1942 98),(R u63 Z3031 63)⟩,⟨⟨(R u15 Z525 15),(R Z4030 u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u18 Z1297 18),(R u98 Z2152 98),Z3385⟩,⟨⟨(R Z668 u79 79),Z4123,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1447,Z2343,Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3852,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1008 82),Z1799,(R Z2802 u120 120)⟩,⟨⟨(R Z378 u16 16),Z3950,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1181 u95 95) u119 119),Z1982,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R Z563 u79 79),Z4050,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1341,Z2191,Z3465⟩,⟨⟨(R u15 Z735 15),(R Z4145 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,Z1501,(R u63 Z2390 63),Z3680⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3883,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1053,(R u98 Z1837 98),Z2915⟩,⟨⟨(R u1 Z421 1),Z3988,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1208,Z2034,(R u63 Z3233 63)⟩,⟨⟨Z603,(R Z4070 u112 112),Z603,Z603⟩,Z1375,Z2230,Z3536⟩,⟨(R u18 (R u1 Z840 1) 18),Z1532,(R Z2512 u51 51),Z3737⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3909 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),Z1877,Z2948⟩,⟨⟨Z462,(R Z4010 u120 120),Z462,Z462⟩,Z1251,Z2103,Z3323⟩,⟨⟨(R u15 Z630 15),(R Z4103 u103 103),(R u15 Z630 15),(R u15 Z630 15)⟩,Z1423,(R Z2300 u61 61),Z3589⟩,⟨(R u82 Z912 82),(R (R Z1629 u16 16) u31 31),(R (R u115 Z2644 115) u123 123),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),(R u98 Z1739 98),Z2755⟩,⟨⟨(R u15 Z318 15),Z3933,(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1153 u31 31),Z1955,(R u124 Z3112 124)⟩,⟨⟨Z532,Z4035,Z532,Z532⟩,(R u18 Z1305 18),(R u98 Z2160 98),Z3405⟩,⟨⟨(R Z694 u16 16),Z4128,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1469 u31 31) u61 61),Z2361,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,(R u34 Z1803 34),(R u63 Z2820 63)⟩,⟨⟨Z399,Z3954,Z399,Z399⟩,Z1187,Z2013,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z575,Z4055,Z575,Z575⟩,Z1350,Z2198,Z3491⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z4151,(R (R (R u15 Z749 15) u16 16) u31 31),(R (R (R u15 Z749 15) u16 16) u31 31)⟩,Z1507,(R u63 (R u15 Z2398 15) 63),Z3688⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3895,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1065,(R u98 Z1841 98),Z2926⟩,⟨⟨Z429,(R Z3994 u103 103),Z429,Z429⟩,Z1214,Z2064,(R u63 Z3244 63)⟩,⟨⟨Z613,(R Z4075 u120 120),Z613,Z613⟩,(R (R Z1392 u95 95) u123 123),(R u124 Z2252 124),Z3543⟩,⟨(R u82 (R u65 Z866 65) 82),Z1539,(R u34 (R u18 Z2551 18) 34),Z3745⟩⟩,⟨⟨⟨Z277,(R Z3914 u120 120),Z277,Z277⟩,(R u82 Z1114 82),(R (R Z1901 u97 97) u103 103),Z2965⟩,⟨⟨Z491,Z4016,Z491,Z491⟩,Z1264,(R Z2115 u97 97),Z3331⟩,⟨⟨(R u15 Z634 15),(R Z4107 u103 103),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u124 Z1427 124),(R u125 Z2319 125),Z3595⟩,⟨Z922,Z1646,Z2666,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3809,(R u1 Z10 1),(R u1 Z10 1)⟩,Z949,(R (R Z1657 u95 95) u128 128),Z2707⟩,⟨⟨Z289,Z3921,Z289,Z289⟩,Z1126,(R u34 Z1912 34),(R u124 Z2992 124)⟩,⟨⟨Z512,(R Z4022 u103 103),Z512,Z512⟩,Z1277,(R u34 Z2131 34),Z3341⟩,⟨⟨Z651,Z4114,Z651,Z651⟩,(R u124 Z1433 124),Z2332,Z3604⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3839,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z985 18),Z1753,Z2767⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3941,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1161,Z1965,(R u124 (R Z3121 u123 123) 124)⟩,⟨⟨Z547,(R Z4041 u112 112),Z547,Z547⟩,(R u82 Z1323 82),Z2174,Z3445⟩,⟨⟨Z713,(R Z4134 u112 112),Z713,Z713⟩,Z1481,Z2374,Z3644⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3874,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1038,(R u34 Z1815 34),Z2875⟩,⟨⟨Z404,Z3981,Z404,Z404⟩,Z1196,Z2020,(R Z3198 u61 61)⟩,⟨⟨(R Z590 u16 16),(R Z4061 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1361,(R (R Z2219 u111 111) u123 123),Z3500⟩,⟨⟨Z820,(R Z4162 u120 120),Z820,Z820⟩,Z1516,Z2456,Z3716⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3901,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1081 18),Z1860,(R Z2934 u61 61)⟩,⟨⟨(R u65 Z446 65),(R Z3999 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1231 u120 120),Z2083,(R u63 Z3272 63)⟩,⟨⟨Z618,Z4083,Z618,Z618⟩,Z1400,(R u124 Z2269 124),Z3572⟩,⟨(R u82 Z901 82),Z1546,(R u98 (R u82 Z2583 82) 98),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u115 Z961 115),(R u34 (R u1 Z1669 1) 34),(R Z2722 u61 61)⟩,⟨⟨(R u15 Z305 15),Z3925,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1133,(R u98 Z1932 98),(R u124 Z3007 124)⟩,⟨⟨(R u15 Z519 15),Z4026,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1288,(R u98 Z2145 98),Z3373⟩,⟨⟨Z663,Z4119,Z663,Z663⟩,(R u124 Z1439 124),Z2339,Z3616⟩⟩,⟨⟨⟨Z113,Z3848,Z113,Z113⟩,(R u82 Z999 82),(R u115 Z1780 115),Z2778⟩,⟨⟨Z353,Z3946,Z353,Z353⟩,(R Z1178 u119 119),Z1974,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R Z559 u79 79),(R Z4046 u120 120),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1332 82),Z2185,Z3462⟩,⟨⟨Z721,(R Z4140 u112 112),Z721,Z721⟩,(R u125 Z1493 125),(R Z2379 u112 112),Z3663⟩⟩,⟨⟨⟨Z184,Z3880,Z184,Z184⟩,Z1048,(R u98 Z1828 98),Z2884⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1200,Z2028,(R u125 Z3208 125)⟩,⟨⟨Z597,(R Z4067 u103 103),Z597,Z597⟩,(R Z1367 u31 31),Z2223,Z3521⟩,⟨(R u18 (R u1 Z833 1) 18),Z1528,(R Z2461 u16 16),Z3726⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3906 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),Z1872,(R u125 Z2944 125)⟩,⟨⟨(R u65 Z452 65),Z4007,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1242,Z2094,Z3318⟩,⟨⟨(R u15 Z622 15),(R Z4095 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1418 u60 60),Z2294,Z3582⟩,⟨(R u82 Z907 82),Z1606,(R u115 Z2630 115),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u98 Z1735 98),(R u125 Z2743 125)⟩,⟨⟨(R u15 Z314 15),Z3930,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1145,(R u98 Z1944 98),(R u63 Z3037 63)⟩,⟨⟨(R u15 Z529 15),Z4031,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u18 Z1299 18),(R u98 Z2154 98),Z3395⟩,⟨⟨(R Z670 u79 79),(R Z4124 u112 112),(R Z670 u79 79),(R Z670 u79 79)⟩,Z1452,Z2345,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1009 82),(R u34 Z1800 34),(R u63 Z2808 63)⟩,⟨⟨Z380,Z3951,Z380,Z380⟩,Z1182,Z1983,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R Z564 u79 79),Z4051,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1344,Z2193,Z3467⟩,⟨⟨(R (R u15 Z746 15) u16 16),(R Z4146 u120 120),(R (R u15 Z746 15) u16 16),(R (R u15 Z746 15) u16 16)⟩,Z1502,(R u63 (R u15 Z2392 15) 63),Z3682⟩⟩,⟨⟨⟨Z194,Z3884,Z194,Z194⟩,Z1057,(R u98 Z1838 98),Z2916⟩,⟨⟨(R u1 Z423 1),Z3989,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1210,(R (R (R Z2058 u103 103) u112 112) u120 120),(R u63 Z3234 63)⟩,⟨⟨Z604,Z4071,Z604,Z604⟩,Z1381,Z2236,Z3538⟩,⟨(R u82 (R u65 Z859 65) 82),Z1534,(R u115 Z2525 115),Z3738⟩⟩,⟨⟨⟨Z244,Z3910,Z244,Z244⟩,(R u82 Z1108 82),Z1886,(R u125 Z2956 125)⟩,⟨⟨(R Z484 u2 2),Z4011,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1254,Z2106,Z3325⟩,⟨⟨(R u15 Z631 15),(R Z4104 u103 103),(R u15 Z631 15),(R u15 Z631 15)⟩,(R u124 Z1424 124),(R Z2302 u61 61),Z3591⟩,⟨(R u82 Z914 82),(R (R Z1630 u16 16) u31 31),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3832,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z981 18),(R u98 Z1742 98),Z2756⟩,⟨⟨(R u15 Z320 15),Z3935,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1154 u31 31),Z1959,(R u124 Z3117 124)⟩,⟨⟨Z536,Z4036,Z536,Z536⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z3417⟩,⟨⟨(R Z695 u16 16),(R Z4129 u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,(R (R Z1470 u31 31) u61 61),Z2362,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,(R u34 Z1810 34),(R u63 Z2821 63)⟩,⟨⟨Z400,Z3956,Z400,Z400⟩,Z1189,Z2014,(R u125 Z3175 125)⟩,⟨⟨Z585,(R Z4056 u112 112),Z585,Z585⟩,Z1351,Z2200,Z3493⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z4152,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,Z1509,(R u63 Z2399 63),Z3691⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3896,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1072,Z1850,Z2927⟩,⟨⟨(R u65 Z434 65),Z3995,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,Z2067,(R u63 (R (R Z3247 u31 31) u61 61) 63)⟩,⟨⟨Z614,Z4076,Z614,Z614⟩,(R (R Z1393 u95 95) u123 123),Z2253,Z3545⟩,⟨(R u18 Z886 18),Z1540,(R u34 (R u18 Z2557 18) 34),Z3749⟩⟩,⟨⟨⟨Z281,Z3915,Z281,Z281⟩,(R u82 Z1115 82),Z1905,Z2971⟩,⟨⟨Z495,Z4017,Z495,Z495⟩,Z1265,(R u34 Z2119 34),Z3333⟩,⟨⟨Z637,(R Z4109 u103 103),Z637,Z637⟩,Z1428,(R Z2324 u111 111),Z3596⟩,⟨Z934,(R Z1653 u95 95),(R (R Z2671 u51 51) u60 60),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3810,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u115 Z950 115),(R u34 (R u1 Z1663 1) 34),Z2710⟩,⟨⟨Z293,Z3922,Z293,Z293⟩,Z1129,(R u34 Z1916 34),(R u124 Z2995 124)⟩,⟨⟨(R u15 Z513 15),Z4023,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1283,(R u34 Z2132 34),Z3343⟩,⟨⟨Z652,(R Z4115 u112 112),Z652,Z652⟩,(R u124 Z1436 124),Z2333,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3840,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z986 18),Z1764,Z2768⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3943,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1167,Z1968,(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨⟨Z548,Z4042,Z548,Z548⟩,(R u82 Z1325 82),Z2178,Z3452⟩,⟨⟨Z718,(R Z4136 u112 112),Z718,Z718⟩,(R u125 Z1482 125),Z2375,Z3651⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3875,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1043,Z1824,Z2880⟩,⟨⟨Z405,Z3982,Z405,Z405⟩,Z1197,Z2021,(R Z3199 u61 61)⟩,⟨⟨Z593,Z4062,Z593,Z593⟩,(R Z1363 u31 31),(R Z2220 u123 123),Z3505⟩,⟨⟨(R (R Z825 u79 79) u112 112),(R Z4164 u120 120),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,Z1525,(R Z2458 u16 16),Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3902,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1083 18),Z1866,(R Z2935 u61 61)⟩,⟨⟨(R u65 Z447 65),(R Z4000 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1234 u120 120),Z2086,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z619 15),(R Z4085 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,Z1402,(R Z2271 u112 112),Z3575⟩,⟨(R u82 Z902 82),Z1548,(R u98 (R u82 Z2586 82) 98),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u115 Z962 115),(R u34 Z1714 34),(R Z2724 u61 61)⟩,⟨⟨(R u15 Z308 15),Z3926,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1135,(R u98 Z1936 98),Z3016⟩,⟨⟨Z522,Z4027,Z522,Z522⟩,(R u18 Z1290 18),(R u98 Z2148 98),Z3375⟩,⟨⟨(R Z666 u79 79),(R Z4120 u120 120),(R Z666 u79 79),(R Z666 u79 79)⟩,(R u124 Z1440 124),Z2341,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1000 82),(R u115 Z1792 115),Z2799⟩,⟨⟨(R Z375 u16 16),Z3947,(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R Z1179 u95 95) u119 119),Z1977,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R Z560 u79 79),Z4047,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u82 Z1334 82),Z2186,Z3463⟩,⟨⟨Z722,Z4143,Z722,Z722⟩,(R Z1494 u95 95),(R u63 Z2385 63),Z3665⟩⟩,⟨⟨⟨Z185,Z3881,Z185,Z185⟩,Z1051,(R u98 Z1829 98),Z2912⟩,⟨⟨(R u1 Z417 1),Z3986,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,Z2029,(R u125 Z3210 125)⟩,⟨⟨Z598,Z4068,Z598,Z598⟩,Z1369,Z2224,Z3524⟩,⟨(R u18 (R u1 Z836 1) 18),Z1529,Z2488,Z3733⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3907,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1094 18),Z1874,(R u125 Z2945 125)⟩,⟨⟨Z455,Z4008,Z455,Z455⟩,Z1247,Z2097,Z3319⟩,⟨⟨Z624,Z4097,Z624,Z624⟩,(R Z1420 u60 60),(R Z2297 u61 61),Z3585⟩,⟨(R u82 Z909 82),Z1617,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3829,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),(R u98 Z1736 98),(R u125 Z2744 125)⟩,⟨⟨(R u15 Z315 15),(R Z3931 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1148,(R u98 Z1948 98),(R (R Z3042 u51 51) u60 60)⟩,⟨⟨(R u15 Z530 15),Z4033,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u18 Z1302 18),(R u98 Z2157 98),Z3397⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,Z1453,Z2348,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3855,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u34 Z1801 34),(R u63 Z2814 63)⟩,⟨⟨Z383,(R Z3952 u112 112),Z383,Z383⟩,Z1184,Z1984,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z565,(R Z4053 u103 103),Z565,Z565⟩,Z1345,Z2195,Z3488⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z4147,(R (R (R u15 Z747 15) u16 16) u31 31),(R (R (R u15 Z747 15) u16 16) u31 31)⟩,Z1503,(R u63 Z2394 63),Z3684⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1063,(R u98 Z1839 98),Z2921⟩,⟨⟨(R u1 Z424 1),Z3991,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,(R (R (R Z2061 u103 103) u112 112) u120 120),(R u63 Z3241 63)⟩,⟨⟨Z605,Z4072,Z605,Z605⟩,(R (R Z1389 u95 95) u123 123),Z2241,Z3540⟩,⟨(R u82 (R u65 Z862 65) 82),Z1536,(R Z2539 u97 97),Z3739⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3911,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1109 82),Z1887,(R u125 Z2957 125)⟩,⟨⟨Z486,Z4012,Z486,Z486⟩,Z1259,(R Z2111 u97 97),Z3327⟩,⟨⟨(R u15 Z632 15),(R (R Z4105 u103 103) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,Z1425,(R u125 Z2308 125),Z3593⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1631 u16 16) u31 31),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3833,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z982 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2757⟩,⟨⟨Z323,(R Z3936 u120 120),Z323,Z323⟩,(R Z1155 u31 31),Z1961,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z541,(R Z4038 u103 103),Z541,Z541⟩,(R u82 Z1316 82),(R u98 Z2163 98),Z3424⟩,⟨⟨Z702,Z4130,Z702,Z702⟩,(R (R Z1471 u31 31) u61 61),Z2363,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1025,(R u34 Z1811 34),(R u63 Z2826 63)⟩,⟨⟨Z401,(R Z3957 u120 120),Z401,Z401⟩,Z1190,Z2016,Z3177⟩,⟨⟨(R Z586 u16 16),Z4057,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1355,Z2205,Z3495⟩,⟨⟨Z814,(R Z4158 u120 120),Z814,Z814⟩,Z1510,(R u63 (R u15 Z2401 15) 63),Z3697⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3898,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1074,Z1852,Z2928⟩,⟨⟨(R u65 Z440 65),Z3996,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1222,Z2070,(R u63 Z3266 63)⟩,⟨⟨Z615,Z4078,Z615,Z615⟩,Z1394,(R u124 Z2257 124),Z3546⟩,⟨(R u18 Z887 18),Z1541,(R u34 (R u18 Z2560 18) 34),Z3756⟩⟩,⟨⟨⟨Z282,Z3917,Z282,Z282⟩,(R u82 Z1119 82),(R u34 Z1906 34),Z2972⟩,⟨⟨Z497,Z4018,Z497,Z497⟩,Z1267,(R u34 Z2122 34),Z3335⟩,⟨⟨Z638,(R (R Z4110 u103 103) u120 120),Z638,Z638⟩,(R u124 Z1429 124),Z2329,Z3598⟩,⟨(R Z940 u51 51),(R (R Z1654 u95 95) u128 128),(R u124 (R u115 Z2681 115) 124),Z3801⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
