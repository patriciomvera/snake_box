import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s1556528 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (lf 8117414157133615939724) (lf 11585104750433446281258) (lf 104576584825607806998102042)) (node (node (lf 24740957921293) (lf 3178861) (lf 24740957921293) (lf 24740957921293)) (lf 368681) (lf 106115221553312) (lf 123709555343520)) (node (node (lf 7674566190327676371080) (lf 102265185058846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094042157) (lf 7315497035) (lf 62129856716849)) (node (lf 7969714099905612644488) (lf 132504104607889) (lf 8855446076609906966672) (lf 8658067521))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (lf 87971601760398) (lf 35738222026781) (lf 53332555767837)) (node (node (lf 25839664226311) (lf 3162491) (lf 25839664226311) (lf 25839664226311)) (lf 1384489) (lf 13826064583) (lf 1925227)) (node (node (lf 10403111059) (lf 119859250413626) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 8707854109071898132620) (lf 1085497268139327664)) (node (lf 50031738740763) (lf 3825639475) (lf 5973385237) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 3162451) (lf 84122371432583) (lf 84122371432583)) (lf 35736342732817) (lf 106115557187757) (lf 139103322218701)) (node (node (lf 96216999387271) (lf 85771570872336) (lf 96216999387271) (lf 96216999387271)) (lf 15637815465) (lf 14564335817) (lf 62129722712109)) (node (node (lf 954862087519248530) (lf 131955220676686) (lf 954862087519248530) (lf 954862087519248530)) (lf 1450033) (lf 1712209) (lf 8389615675)) (node (lf 120407194820747) (lf 16443220149) (lf 1540282755513368598) (lf 3244315))) (node (node (node (lf 2885902347) (lf 3440993) (lf 2885902347) (lf 2885902347)) (lf 123708011454623) (lf 9298010295745849426076) (lf 778319)) (node (node (lf 44533509398537) (lf 119856968712216) (lf 44533509398537) (lf 44533509398537)) (lf 102815948431499) (lf 12175328519691929477130) (lf 1080994218401956012)) (node (lf 86871620378770) (lf 91882494582086001678942224) (lf 123709085573321) (lf 139104127525053)) (node (lf 85837127663781805736230924) (lf 35737953443865) (lf 14564270233) (lf 3309867)))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (lf 18144022454287) (lf 103916399648939) (lf 120960977617098)) (node (node (lf 86321394720907) (lf 3285391) (lf 86321394720907) (lf 86321394720907)) (lf 1482921) (lf 1745097) (lf 1612349146718289958)) (node (node (lf 7674638256168252833928) (lf 128653464518686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315365933) (lf 5436448781) (lf 111225898279995991999184976)) (node (lf 7969822190145161560200) (lf 8855301943827497320592) (lf 6107603027) (lf 3162371))) (node (node (node (lf 10134610055) (lf 3342661) (lf 10134610055) (lf 10134610055)) (lf 18144022470673) (lf 33539064438813) (lf 105181121517887267174711324)) (node (node (lf 43433863553039) (lf 3342715) (lf 43433863553039) (lf 43433863553039)) (lf 7046766631) (lf 5973286983) (lf 59930564976683)) (node (node (lf 14161240211) (lf 1523770) (lf 14161240211) (lf 14161240211)) (lf 26941189316623) (lf 61028197556295) (lf 16980549813)) (node (lf 87421711769747) (lf 3825639445) (lf 16443416787) (lf 3457291))) (node (node (node (lf 110511187435657) (lf 3424599) (lf 110511187435657) (lf 110511187435657)) (lf 53328528744465) (lf 139100906021045) (lf 139103053652125)) (node (node (lf 113811198713999) (lf 105562780467216) (lf 113811198713999) (lf 113811198713999)) (lf 8560118009301034123400) (lf 14564270217) (lf 68727060930605)) (node (node (lf 2080579607) (lf 128657491050586) (lf 2080579607) (lf 2080579607)) (lf 35737416622121) (lf 62128917192783) (lf 13946297033705294348346)) (node (lf 6862900449933387776138) (lf 3825524759) (lf 5973385241) (lf 3408159))) (node (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (lf 106113677893777) (lf 11806492703664571351088) (lf 53332555800657)) (node (node (lf 79724190736521) (lf 1245208) (lf 79724190736521) (lf 79724190736521)) (lf 129205167055019) (lf 120410282221707) (lf 925807)) (node (lf 1253401) (lf 106114751783081) (lf 123709085573265) (lf 139104060407996)) (node (lf 103914386186389) (lf 106115288604825) (lf 67626206978131) (lf 3457327)))) (node (node (node (node (lf 1543577607) (lf 3375425) (lf 1543577607) (lf 1543577607)) (lf 10551960966121102950414) (lf 103366643826858) (lf 120410617757850)) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (lf 3154452519) (lf 5302198343) (lf 7584161865)) (node (node (lf 1812127763) (lf 113261375242286) (lf 1812127763) (lf 1812127763)) (lf 11611234445) (lf 14832738507) (lf 132507057856721)) (node (lf 32437673631771) (lf 3959857203) (lf 14631469267) (lf 3285391))) (node (node (node (lf 13355901063) (lf 3359055) (lf 13355901063) (lf 13355901063)) (lf 35736342749209) (lf 68723839311925) (lf 123709890977949)) (node (node (lf 25840603750407) (lf 3359103) (lf 25840603750407) (lf 25840603750407)) (lf 3825541129) (lf 7047094345) (lf 130307900137643)) (node (node (lf 46732801187861) (lf 123158187999296) (lf 46732801187861) (lf 46732801187861)) (lf 11142328842871013425166) (lf 100949364644899552838074382) (lf 2007257)) (node (lf 102814874558611) (lf 12416622771) (lf 14564368533) (lf 3490065))) (node (node (node (lf 900812294115631238) (lf 3359067) (lf 900812294115631238) (lf 900812294115631238)) (lf 88521357631633) (lf 106115557138589) (lf 9298167940976408625308)) (node (node (lf 96217938911367) (lf 131951059927056) (lf 96217938911367) (lf 96217938911367)) (lf 58827831894059) (lf 50033081294923) (lf 132507057873101)) (node (node (lf 2080563219) (lf 128657893703776) (lf 2080563219) (lf 2080563219)) (lf 62126769446959) (lf 53331750395921) (lf 68726792364093)) (node (lf 8043618171440365453450) (lf 170427658059798) (lf 53332287332377) (lf 3522847))) (node (node (node (lf 10403045515) (lf 3359079) (lf 10403045515) (lf 10403045515)) (lf 123705863905425) (lf 106115557171377) (lf 106390194929471084095471648)) (node (node (lf 97316511015049) (lf 105563585773596) (lf 97316511015049) (lf 97316511015049)) (lf 1053944579064430763) (lf 129207314768011) (lf 7449960527)) (node (lf 84628054252200188107210760) (lf 132504104607919) (lf 132505178579089) (lf 1056879)) (node (lf 121508719763613) (lf 864792845361676440) (lf 67626206978075) (lf 3244337)))) (node (node (node (node (lf 4764852231) (lf 3506497) (lf 4764852231) (lf 4764852231)) (lf 88521357582479) (lf 102816283967642) (lf 68725987057755)) (node (node (lf 17043571204107) (lf 3309941) (lf 17043571204107) (lf 17043571204107)) (lf 319495) (lf 5302181895) (lf 16175145129)) (node (node (lf 10134659219) (lf 131953073193006) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 15906513101) (lf 132506990739664)) (node (lf 32437673615379) (lf 12483723443) (lf 6241820755) (lf 3449251))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 13745036271623) (lf 13745036271623)) (lf 53330676293663) (lf 68723570810909) (lf 121510733389981)) (node (node (lf 87420906365067) (lf 3473791) (lf 87420906365067) (lf 87420906365067)) (lf 11342766217) (lf 14027399367) (lf 129758144315562)) (node (node (lf 117108525703317) (lf 138551351017536) (lf 117108525703317) (lf 117108525703317)) (lf 96768768688294) (lf 114363102478534) (lf 16443580633)) (node (lf 120409073885339) (lf 12685090997) (lf 9003002018649834406036) (lf 3375385))) (node (node (node (lf 2885787659) (lf 3244381) (lf 2885787659) (lf 2885787659)) (lf 106113677910169) (lf 139101174472861) (lf 6510338079)) (node (node (lf 6420178585566483398790) (lf 95667712540696) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 10994736881380184383498) (lf 50033081278475) (lf 139104396091597)) (node (node (lf 188423) (lf 131957099724906) (lf 188423) (lf 188423)) (lf 35737416572945) (lf 101553901283135817486237712) (lf 114852675792889672121417788)) (node (lf 51131384569883) (lf 4362543145) (lf 14564368537) (lf 3309861))) (node (node (node (lf 13624369291) (lf 3309929) (lf 13624369291) (lf 13624369291)) (lf 8264866511433774596240) (lf 869298094524989600) (lf 123709622460577)) (node (node (lf 97316510998665) (lf 128653330300956) (lf 97316510998665) (lf 97316510998665)) (lf 3288703019) (lf 1053962173263995018) (lf 7449731119)) (node (lf 101715094462601) (lf 132503030833297) (lf 132506252353681) (lf 909407)) (node (lf 121508719730829) (lf 67624059232299) (lf 104576584825608357357961290) (lf 3359031))))) (node (node (node (node (node (lf 141838208024582) (lf 3391803) (lf 141838208024582) (lf 141838208024582)) (lf 8117414155484147122316) (lf 11585104750433446281242) (lf 121510733439179)) (node (node (lf 42333143965709) (lf 3244397) (lf 42333143965709) (lf 42333143965709)) (lf 434221) (lf 696397) (lf 23757406307)) (node (node (lf 7674638247921714299016) (lf 105563719991326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288702989) (lf 5167996941) (lf 62129722695729)) (node (lf 7969822190145161576596) (lf 7084346957107568115856) (lf 8855446076609906933904) (lf 8657969249))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (lf 87421510402190) (lf 68723839311931) (lf 68725987057741)) (node (node (lf 43431850270727) (lf 3187075) (lf 43431850270727) (lf 43431850270727)) (lf 3288670247) (lf 13423403142) (lf 61030211084363)) (node (node (lf 12013723795) (lf 123157785346106) (lf 12013723795) (lf 12013723795)) (lf 26941189349415) (lf 1695823) (lf 2007157)) (node (lf 50031738707987) (lf 4094074931) (lf 7852433429) (lf 3424519))) (node (node (node (lf 92919001325703) (lf 3277139) (lf 92919001325703) (lf 92919001325703)) (lf 53328528777233) (lf 106115557187741) (lf 123709890863261)) (node (node (lf 113809185431687) (lf 86871082516496) (lf 113809185431687) (lf 113809185431687)) (lf 12416524425) (lf 15638077641) (lf 68726792478797)) (node (node (lf 1237015) (lf 1687630) (lf 1237015) (lf 1237015)) (lf 35737416622125) (lf 53331750412365) (lf 8255266907)) (node (lf 120409073901723) (lf 16443154581) (lf 1540282755110715414) (lf 3391773))) (node (node (node (lf 5033385995) (lf 3473761) (lf 5033385995) (lf 5033385995)) (lf 88521223381137) (lf 9298023808193998979228) (lf 778271)) (node (node (lf 82208726765350394861289480) (lf 123155503644696) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 129205167038635) (lf 120410416455883) (lf 1135037413930401964)) (node (lf 83573018345606) (lf 106114751783085) (lf 132505178595529) (lf 139104597410012)) (node (lf 103914654638235) (lf 106115288703129) (lf 1008925627771322520) (lf 3326251)))) (node (node (node (node (lf 9799024774) (lf 3277117) (lf 9799024774) (lf 9799024774)) (lf 17044242358287) (lf 103916399583387) (lf 990912328639266970)) (node (node (lf 112711552835723) (lf 3375473) (lf 112711552835723) (lf 112711552835723)) (lf 1482925) (lf 1745101) (lf 1612349146718060582)) (node (node (lf 1204243) (lf 131951999451166) (lf 1204243) (lf 1204243)) (lf 7315234829) (lf 7315628109) (lf 111225898279995991999184944)) (node (lf 1269787) (lf 8855301943827497287824) (lf 6107586579) (lf 3187075))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (lf 35736342749213) (lf 68723570860077) (lf 123709890978005)) (node (node (lf 25840603750411) (lf 3375485) (lf 25840603750411) (lf 25840603750411)) (lf 3825606697) (lf 7047028807) (lf 58830516477995)) (node (node (lf 14161436819) (lf 138550948364346) (lf 14161436819) (lf 14161436819)) (lf 25841409253391) (lf 100949364644900102929465414) (lf 139104664330421)) (node (lf 87421711769739) (lf 7852204085) (lf 14295916693) (lf 3178765))) (node (node (node (lf 110512261177481) (lf 3473751) (lf 110512261177481) (lf 110512261177481)) (lf 53330676293657) (lf 103916399599773) (lf 9298167940976811344076)) (node (node (lf 96217938911371) (lf 113259361976336) (lf 96217938911371) (lf 96217938911371)) (lf 1400875) (lf 15638012041) (lf 13429734148749316948012)) (node (node (lf 2080579607) (lf 131956025983066) (lf 2080579607) (lf 2080579607)) (lf 26941189333009) (lf 53331750412305) (lf 2072701)) (node (lf 8043492070650799079562) (lf 170428060811302) (lf 6510288969) (lf 3440927))) (node (node (node (lf 10403029131) (lf 3162467) (lf 10403029131) (lf 10403029131)) (lf 123705863938193) (lf 11806492703664571351072) (lf 106390194929471084095537232)) (node (node (lf 97316511015053) (lf 138548666662936) (lf 97316511015053) (lf 97316511015053)) (lf 129204361715851) (lf 129207314800843) (lf 7584211023)) (node (lf 48932092846103) (lf 97318524493969) (lf 132505178595473) (lf 1139544861982818492)) (node (lf 121506572230805) (lf 12953526441) (lf 51133398278171) (lf 3506479)))) (node (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (lf 10551960965571011592206) (lf 103366643826842) (lf 1810525)) (node (node (lf 918828891648401546) (lf 3506545) (lf 918828891648401546) (lf 918828891648401546)) (lf 335911) (lf 5302198343) (lf 7584161833)) (node (node (lf 3422740499) (lf 119858445107246) (lf 3422740499) (lf 3422740499)) (lf 15906218155) (lf 15906480331) (lf 132507057856689)) (node (lf 50029859676187) (lf 3959840787) (lf 14228807826) (lf 3293443))) (node (node (node (lf 13356032135) (lf 3408207) (lf 13356032135) (lf 13356032135)) (lf 53328528793625) (lf 35738221912093) (lf 139103053766869)) (node (node (lf 43432789794823) (lf 3383707) (lf 43432789794823) (lf 43432789794823)) (lf 7046897705) (lf 7047159881) (lf 15839617226)) (node (node (lf 10182981059645284720658) (lf 128655746220096) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11142328842320922066958) (lf 114912858300615) (lf 2007225)) (node (lf 120407060603027) (lf 12685058227) (lf 16443482325) (lf 3522833))) (node (node (node (lf 900812294652502150) (lf 3391835) (lf 900812294652502150) (lf 900812294652502150)) (lf 106113677910173) (lf 139101174472885) (lf 6510338139)) (node (node (lf 113810124955783) (lf 1179664) (lf 113810124955783) (lf 113810124955783)) (lf 58827831861259) (lf 58829174317131) (lf 132507057873069)) (node (node (lf 2080563219) (lf 131956428636256) (lf 2080563219) (lf 2080563219)) (lf 62125695688721) (lf 62128917192777) (lf 114852675792889672658419804)) (node (lf 8043618172539877081226) (lf 1515577) (lf 53332287234073) (lf 3178789))) (node (node (node (lf 11476787339) (lf 3424615) (lf 11476787339) (lf 11476787339)) (lf 123708011454617) (lf 106115557171361) (lf 106390194929471083827036192)) (node (node (lf 114908697059465) (lf 113260167282716) (lf 114908697059465) (lf 114908697059465)) (lf 1053937981860438154) (lf 1053962173398221003) (lf 7449960495)) (node (lf 84122774184073) (lf 132503030849681) (lf 132506252353737) (lf 1056863)) (node (lf 103914386137229) (lf 1531963) (lf 67626072694859) (lf 3309873)))) (node (node (node (node (lf 2617434119) (lf 3522881) (lf 2617434119) (lf 2617434119)) (lf 720663361889681550) (lf 1548349) (lf 53332555816989)) (node (node (lf 25839664226315) (lf 3342709) (lf 25839664226315) (lf 25839664226315)) (lf 96218610196615) (lf 5302181895) (lf 132506789159081)) (node (node (lf 10403094675) (lf 1425454) (lf 10403094675) (lf 10403094675)) (lf 12684992653) (lf 14027432077) (lf 132506990739632)) (node (lf 50029859659795) (lf 12081062034) (lf 5704933397) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 3539279) (lf 22541666230281) (lf 22541666230281)) (lf 18143888220177) (lf 68723570745373) (lf 139103053766813)) (node (node (lf 96216999387275) (lf 3506559) (lf 96216999387275) (lf 96216999387275)) (lf 15637749927) (lf 14564270279) (lf 15772237994)) (node (node (lf 117110136316053) (lf 119860592590926) (lf 117110136316053) (lf 117110136316053)) (lf 96768768688270) (lf 114363102478478) (lf 134155989614776)) (node (lf 102815008776339) (lf 12416622741) (lf 5973368855) (lf 3424537))) (node (node (node (lf 1812062219) (lf 3318163) (lf 1812062219) (lf 1812062219)) (lf 123705863954585) (lf 139100905971869) (lf 778331)) (node (node (lf 7600770206283894702214) (lf 102264782405656) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 102816082665643) (lf 58829174300683) (lf 139104396091565)) (node (node (lf 87421443301523) (lf 1917034) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446953) (lf 123709085573325) (lf 139104664527069)) (node (lf 85837127537679366701088780) (lf 4362543129) (lf 15101272265) (lf 3326245))) (node (node (node (lf 13624500363) (lf 3342697) (lf 13624500363) (lf 13624500363)) (lf 8265006124671624773784) (lf 106115490054320) (lf 123709823844560)) (node (node (lf 114910844559497) (lf 131951865233436) (lf 114910844559497) (lf 114910844559497)) (lf 4094009387) (lf 1679437) (lf 1974385)) (node (lf 119307280507017) (lf 106114751733905) (lf 8855446076609906966728) (lf 1720445434587889758)) (node (lf 6936696433977169445004) (lf 67624059232283) (lf 104575551798932480008470554) (lf 3424567))))) (node (node (node (node (node (lf 1138823) (lf 3473723) (lf 1138823) (lf 1138823)) (lf 8117414157133615890572) (lf 11585104750433446215706) (lf 121510733373595)) (node (node (lf 9887797121270329483274) (lf 3309933) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 160532187676712) (lf 178126521466952) (lf 7047012391)) (node (node (lf 7674638256168252850316) (lf 113260301500446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315267629) (lf 6241787981) (lf 62129722499121)) (node (lf 7969822186296669536392) (lf 8855301943827497320616) (lf 8855446076609772716176) (lf 8657969217))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (lf 1318945) (lf 33539064504349) (lf 53332555702301)) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (lf 3825541159) (lf 1646665) (lf 61030211084331)) (node (node (lf 14161207443) (lf 128655343566906) (lf 14161207443) (lf 14161207443)) (lf 26941189349391) (lf 44535523139655) (lf 204517015191604)) (node (lf 50031738707979) (lf 7852171315) (lf 14564368595) (lf 3211529))) (node (node (node (lf 110511187370119) (lf 3359063) (lf 110511187370119) (lf 110511187370119)) (lf 53330676293661) (lf 139101174472891) (lf 139103322218653)) (node (node (lf 96217938927759) (lf 95667175669776) (lf 96217938927759) (lf 96217938927759)) (lf 15637881001) (lf 14027399305) (lf 68726792478765)) (node (node (lf 17044108140563) (lf 138552290541646) (lf 17044108140563) (lf 17044108140563)) (lf 26941189365777) (lf 44535523155985) (lf 8255266875)) (node (lf 120409073868947) (lf 9002857885867424759956) (lf 1777753) (lf 3490077))) (node (node (node (lf 5033517067) (lf 3490145) (lf 5033517067) (lf 5033517067)) (lf 106113677893785) (lf 1581121) (lf 6375989279)) (node (node (lf 82209907429036952849072140) (lf 128653061865496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 129204227498123) (lf 129206509478091) (lf 1135039063399170220)) (node (lf 86871620378758) (lf 97318524526737) (lf 114912858284177) (lf 139104597409980)) (node (lf 121506840682651) (lf 12953526453) (lf 1794139) (lf 3359023)))) (node (node (node (node (lf 1105927) (lf 3309885) (lf 1105927) (lf 1105927)) (lf 10551960966121102983190) (lf 102816351084699) (lf 120960977617050)) (node (node (lf 95118293082253) (lf 3408241) (lf 95118293082253) (lf 95118293082253)) (lf 12081004712) (lf 14228750536) (lf 1612349146315407398)) (node (node (lf 1543675923) (lf 1294366) (lf 1543675923) (lf 1543675923)) (lf 11879686315) (lf 6241755149) (lf 111225898279995991998988336)) (node (lf 17044376608787) (lf 8855301943827363070096) (lf 1522266157712302098) (lf 3195139))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (lf 53328528793629) (lf 68723570860061) (lf 123709890977997)) (node (node (lf 43432789794827) (lf 3391869) (lf 43432789794827) (lf 43432789794827)) (lf 3288670217) (lf 4899528713) (lf 67627146371115)) (node (node (lf 7748434236364146507923) (lf 113262583201856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11142328842871013457958) (lf 100949364644900102929465358) (lf 138554908508340)) (node (lf 102815008792731) (lf 4094074901) (lf 14832836821) (lf 3293453))) (node (node (node (lf 110512261243017) (lf 3490135) (lf 110512261243017) (lf 110512261243017)) (lf 53330676293649) (lf 139100906021037) (lf 8265136760400524181660)) (node (node (lf 113810124955787) (lf 119856431841296) (lf 113810124955787) (lf 113810124955787)) (lf 32438747504683) (lf 8560262142083443769480) (lf 13429788191944845393964)) (node (node (lf 1677910023) (lf 1785946) (lf 1677910023) (lf 1677910023)) (lf 62125695688745) (lf 62127843434513) (lf 68727732019293)) (node (lf 8043618172539944263826) (lf 170428060811286) (lf 6510288921) (lf 3473695))) (node (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (lf 123708011454621) (lf 11806492703664571285536) (lf 106389051217826615441096736)) (node (node (lf 114908697059469) (lf 86871887822876) (lf 114908697059469) (lf 114908697059469)) (lf 129205167022219) (lf 120410416439435) (lf 7584210991)) (node (lf 48932092846089) (lf 132503030849705) (lf 132506252353741) (lf 1139544861982818492)) (node (lf 103914386186381) (lf 12953526425) (lf 67626206978123) (lf 3522863)))) (node (node (node (node (lf 1543626759) (lf 3440961) (lf 1543626759) (lf 1543626759)) (lf 88521357615255) (lf 103366643761306) (lf 53332555817045)) (node (node (lf 918828892453707914) (lf 3539313) (lf 918828892453707914) (lf 918828892453707914)) (lf 3154436103) (lf 598087) (lf 1621357445551554600)) (node (node (lf 5570224147) (lf 123156980039726) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 13758980237) (lf 132507057660081)) (node (lf 50029725442059) (lf 1378133375302656018) (lf 14631461010) (lf 3326211))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35736342749201) (lf 68723839311917) (lf 121510733455517)) (node (node (lf 43433863536647) (lf 3408255) (lf 43433863536647) (lf 43433863536647)) (lf 11879653543) (lf 5973286921) (lf 15839617194)) (node (node (lf 86321931657363) (lf 131954281152576) (lf 86321931657363) (lf 86321931657363)) (lf 97318524510351) (lf 114912858300559) (lf 1908953)) (node (lf 102814874558603) (lf 12148170901) (lf 14832803989) (lf 3277077))) (node (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (lf 123705863954589) (lf 106115557073053) (lf 794719)) (node (node (lf 113811198697607) (lf 85772107743256) (lf 113811198697607) (lf 113811198697607)) (lf 10994520702001000833034) (lf 58829979623499) (lf 139104127639757)) (node (node (lf 2080563207) (lf 1835104) (lf 2080563207) (lf 2080563207)) (lf 35737416605713) (lf 53331750363153) (lf 114852675792889672658419772)) (node (lf 1286173) (lf 4362543157) (lf 15101272277) (lf 3227941))) (node (node (node (lf 13624270987) (lf 3457383) (lf 13624270987) (lf 13624270987)) (lf 123708011454609) (lf 106115557105825) (lf 123709890961569)) (node (node (lf 97317584773263) (lf 119857237147676) (lf 97317584773263) (lf 97317584773263)) (lf 1053944578930204810) (lf 981897982156300426) (lf 909391)) (node (lf 101715094462613) (lf 106114751766673) (lf 123709085524113) (lf 1007727)) (node (lf 121506572181645) (lf 33539064487963) (lf 67626072694811) (lf 3277107)))) (node (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (lf 87971601793174) (lf 35738222026805) (lf 68725718605853)) (node (node (lf 43431850270731) (lf 3252619) (lf 43431850270731) (lf 43431850270731)) (lf 11275657350) (lf 581639) (lf 15638012073)) (node (node (lf 12013707411) (lf 105565599039546) (lf 12013707411) (lf 12013707411)) (lf 15906349229) (lf 15906611405) (lf 132506990543024)) (node (lf 32437673615371) (lf 12483715218) (lf 6241853525) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 3178833) (lf 40133852274697) (lf 40133852274697)) (lf 35736342732825) (lf 95509714816837451367415836) (lf 139103322218709)) (node (node (lf 113809185431691) (lf 3539327) (lf 113809185431691) (lf 113809185431691)) (lf 12416589993) (lf 15638012103) (lf 1941613)) (node (node (lf 954848893111279762) (lf 123159127523406) (lf 954848893111279762) (lf 954848893111279762)) (lf 96768768655502) (lf 114363102445710) (lf 8389615723)) (node (lf 120407194820755) (lf 16443187381) (lf 1540282755513466950) (lf 3490073))) (node (node (node (lf 2885804043) (lf 3375457) (lf 2885804043) (lf 2885804043)) (lf 106113677910161) (lf 139100905906333) (lf 6376087631)) (node (node (lf 7600842263877932630150) (lf 105563317338136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 96218878664843) (lf 58829979607051) (lf 132507057627309)) (node (node (lf 87421443301511) (lf 1966192) (lf 87421443301511) (lf 87421443301511)) (lf 62125695639569) (lf 132505178595533) (lf 139104664527037)) (node (lf 85837127663781805736280084) (lf 3825541145) (lf 123709622395033) (lf 3162411))) (node (node (node (lf 7453250302387237781643) (lf 3391851) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8265006124671624773776) (lf 106115490054304) (lf 123709823844512)) (node (node (lf 114910844690577) (lf 1277980) (lf 114910844690577) (lf 114910844690577)) (lf 3020251149) (lf 5436448843) (lf 62129856946257)) (node (lf 119307280490633) (lf 132504104607913) (lf 8265082710607389065360) (lf 8658067569)) (node (lf 8117288054694580748428) (lf 32439015923739) (lf 104576584825608357357961242) (lf 3506487))))) (node (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (lf 1302559) (lf 11585104749883086422042) (lf 120410684874907)) (node (node (lf 9887797121271134789642) (lf 3342701) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1417385) (lf 1679561) (lf 1612349146718289990)) (node (node (lf 7674638256168252850312) (lf 123155906297886) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094009357) (lf 7315529805) (lf 62129454063665)) (node (lf 7969822190145161576584) (lf 8855234388183685070992) (lf 1728595) (lf 8657838145))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (lf 18144022470681) (lf 68723570860085) (lf 68725987057693)) (node (node (lf 43432789811215) (lf 3309947) (lf 43432789811215) (lf 43432789811215)) (lf 2751782921) (lf 5436416071) (lf 67627280851019)) (node (node (lf 12013756563) (lf 131953878499386) (lf 12013756563) (lf 12013756563)) (lf 61026184060971) (lf 44535523106831) (lf 16980549845)) (node (lf 85232590957988797898440714) (lf 4094107701) (lf 14832804051) (lf 3326217))) (node (node (node (lf 92919001391241) (lf 3408215) (lf 92919001391241) (lf 92919001391241)) (lf 35736342700049) (lf 103916399665309) (lf 139103053717661)) (node (node (lf 113810124972175) (lf 102264245534736) (lf 113810124972175) (lf 113810124972175)) (lf 15637749897) (lf 15638143177) (lf 68727060930637)) (node (node (lf 17044108140551) (lf 123159932829786) (lf 17044108140551) (lf 17044108140551)) (lf 62125695688749) (lf 53331750412361) (lf 8255135803)) (node (lf 120409073868939) (lf 3825623063) (lf 6510288981) (lf 3359007))) (node (node (node (lf 80396297311661228071944203) (lf 3514795) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 123705863938201) (lf 11806208974138999439392) (lf 1843297)) (node (node (lf 82209907429036952849072136) (lf 131951596797976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 102816082649227) (lf 129207314784459) (lf 7584211051)) (node (lf 86871553228934) (lf 132503030849709) (lf 132506252353743) (lf 139104597278908)) (node (lf 86322065875085) (lf 12416622745) (lf 51133398278219) (lf 3408175)))) (node (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (lf 10551960966121102983182) (lf 846779546229620890) (lf 120960977551514)) (node (node (lf 112710479126669) (lf 3457393) (lf 112710479126669) (lf 112710479126669)) (lf 1368103) (lf 1630279) (lf 1908841)) (node (node (lf 1812111379) (lf 105564793733166) (lf 1812111379) (lf 1812111379)) (lf 12684992683) (lf 14027432139) (lf 111225898279995991730552880)) (node (lf 17044376608779) (lf 1466419) (lf 120410819158163) (lf 3227907))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (lf 18144022437905) (lf 35738221977629) (lf 139103322218715)) (node (node (lf 43433863536651) (lf 3416479) (lf 43433863536651) (lf 43433863536651)) (lf 7046832169) (lf 5973352521) (lf 109412288176133265261412394)) (node (node (lf 1220629) (lf 119859653066816) (lf 1220629) (lf 1220629)) (lf 11142328842871013457934) (lf 100949364644900102929432590) (lf 2007273)) (node (lf 120407194837147) (lf 7852236853) (lf 16443449557) (lf 3457297))) (node (node (node (lf 900803498022609030) (lf 3539287) (lf 900803498022609030) (lf 900803498022609030)) (lf 88521357631641) (lf 139100906021021) (lf 9298154428528259072156)) (node (node (lf 113811198697611) (lf 123154966773776) (lf 113811198697611) (lf 113811198697611)) (lf 32438747488267) (lf 1663051) (lf 139104396091627)) (node (node (lf 204823) (lf 138553095848026) (lf 204823) (lf 204823)) (lf 35737416622097) (lf 62128917192781) (lf 68727731888189)) (node (lf 8043618172539944263818) (lf 170428060712982) (lf 5973286937) (lf 3490079))) (node (node (node (lf 13624254603) (lf 3342691) (lf 13624254603) (lf 13624254603)) (lf 106113677861009) (lf 11806492703664302850080) (lf 106390194929471084095537184)) (node (node (lf 88520417992841) (lf 102265050841116) (lf 88520417992841) (lf 88520417992841)) (lf 837765199746654346) (lf 129206509461643) (lf 909419)) (node (lf 84628054252200188107210772) (lf 106114751783057) (lf 123709085556881) (lf 1056891)) (node (lf 103914654638229) (lf 12416524441) (lf 51133398212635) (lf 3178801)))) (node (node (node (node (lf 2617368583) (lf 3473729) (lf 2617368583) (lf 2617368583)) (lf 88521357615247) (lf 846779546229620890) (lf 53332555817037)) (node (node (lf 1171471) (lf 3178869) (lf 1171471) (lf 1171471)) (lf 385063) (lf 647239) (lf 16175145161)) (node (node (lf 3422773267) (lf 128654538260526) (lf 3422773267) (lf 3422773267)) (lf 11879686285) (lf 14832771277) (lf 132506789224625)) (node (lf 50031738724379) (lf 102816485367955) (lf 1744981) (lf 3350935))) (node (node (node (lf 1122313) (lf 3457359) (lf 1122313) (lf 1122313)) (lf 53328528793617) (lf 68723839311901) (lf 139103053766861)) (node (node (lf 43433863667727) (lf 3441023) (lf 43433863667727) (lf 43433863667727)) (lf 12416524455) (lf 7047028745) (lf 129758144315562)) (node (node (lf 99516339658901) (lf 1572928) (lf 99516339658901) (lf 99516339658901)) (lf 792729753094504590) (lf 113813078204559) (lf 1908921)) (node (lf 120407060603019) (lf 16443154611) (lf 16443416725) (lf 3293461))) (node (node (node (lf 1812045835) (lf 3539291) (lf 1812045835) (lf 1812045835)) (lf 88521357598865) (lf 139101174472877) (lf 6510338127)) (node (node (lf 113811198828687) (lf 86871619387416) (lf 113811198828687) (lf 113811198828687)) (lf 10994736874783114616842) (lf 58829979639883) (lf 139104127639725)) (node (node (lf 253975) (lf 138553498501216) (lf 253975) (lf 253975)) (lf 62126769446957) (lf 62128917192721) (lf 114852675792889672658288700)) (node (lf 51129237069837) (lf 3825639449) (lf 123709622493337) (lf 3260709))) (node (node (node (lf 11476885643) (lf 3211625) (lf 11476885643) (lf 11476885643)) (lf 7084274890716363292816) (lf 106115288670369) (lf 123709890896033)) (node (node (lf 114909770817679) (lf 123155772080156) (lf 114909770817679) (lf 114909770817679)) (lf 1417261) (lf 1053955576194228362) (lf 909359)) (node (lf 101715631349911) (lf 132504104607917) (lf 132505178546321) (lf 1007711)) (node (lf 121508719730837) (lf 67624059232307) (lf 67626072629275) (lf 3309875)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3178821) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 87971601793166) (lf 35738222026797) (lf 68725987057749)) (node (node (lf 17043571204103) (lf 3449251) (lf 17043571204103) (lf 17043571204103)) (lf 11678310534) (lf 113812943986823) (lf 131957033337000)) (node (node (lf 14161191059) (lf 113262180548666) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488486540) (lf 14832738445) (lf 132506722107568)) (node (lf 50029859659787) (lf 1482805) (lf 7852466261) (lf 3547567))) (node (node (node (lf 9740205152083657170950) (lf 3211601) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 53328528777241) (lf 106115557187765) (lf 123709890928797)) (node (node (lf 87420906365063) (lf 83572547584016) (lf 87420906365063) (lf 87420906365063)) (lf 11879653513) (lf 13490512009) (lf 68727060930667)) (node (node (lf 954862087250813074) (lf 128656685744206) (lf 954862087250813074) (lf 954862087250813074)) (lf 96218677297294) (lf 113813011087502) (lf 8389615707)) (node (lf 102815008776331) (lf 12685058197) (lf 1540282755513466902) (lf 3522841))) (node (node (node (lf 5033287691) (lf 3408225) (lf 5033287691) (lf 5033287691)) (lf 123705863954577) (lf 7084401006900703232156) (lf 6376087583)) (node (node (lf 1187857) (lf 113259898847256) (lf 1187857) (lf 1187857)) (lf 129204361732267) (lf 12175328513094859710474) (lf 1135039063399416012)) (node (node (lf 711652314142883974) (lf 2064508) (lf 711652314142883974) (lf 711652314142883974)) (lf 62126769446929) (lf 114912858316945) (lf 139104664395965)) (node (lf 85837127663781805736280076) (lf 35737953542169) (lf 15101272217) (lf 3244331))) (node (node (node (lf 15944059559947) (lf 3457387) (lf 15944059559947) (lf 15944059559947)) (lf 8265006124671490523280) (lf 106115489988768) (lf 123709823778976)) (node (node (lf 6493974569610265067656) (lf 138548935098396) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234859) (lf 6241755211) (lf 62129856946225)) (node (lf 6789122479188201341064) (lf 132503030800529) (lf 8855378520966094717072) (lf 8658067553)) (node (lf 8117414157133615939732) (lf 67623924883483) (lf 104576584825608357357895706) (lf 3522871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245646783531229 0x243e1a9835f121d 0x243c46283511191 0x1bac32b852a918b) (w 0x1304246490f8a92 0x14fc25c853a92c3 0x1ba437b891892c7 0x259e052832e92cb)) (q (w 0x1f1a438c8b310e1 0x25ae40889699166 0x22cc408496d841a 0x36603980d892df) (w 0x3244b8c55f0a75 0x206e3cf881a92e7 0x1e7440c497588de 0x11ba4bbc7cf08de))) (q (q (w 0x22cc3f2497986be 0x8e432c867292f7 0x25fe4b4885c92fb 0x22c43bd49818422) (w 0x22cc42e49838f42 0x217445988b0930b 0x19cc4c4c77b130f 0x200645988009317)) (q (w 0x1f9243ac79b10e9 0x13ac30447e592de 0x263e2878960931b 0x22cc44549918a7a) (w 0x12324cac8b11327 0x1f424cbc55f0aca 0x227444149998f3e 0x266e24286cd1046)))) (q (q (q (w 0x224c3d8c8670f61 0x267e174833e933b 0x222a4d0c2970659 0xd4423749a392f6) (w 0x269e45d877a934b 0x1f443bd879f1179 0x1fa444887cc8fa3 0x26ae0ae82209353)) (q (w 0x26b62ab82490ce5 0x26be3a187451241 0x8e44d8c1a1041d 0x26464c8853e9367) (w 0x233a4dac2d1065d 0x8824dbc239046a 0x26a410749b984be 0x8cc0a482109377))) (q (q (w 0xc3c1898764937b 0x27064008810937f 0x1c624e1c2610441 0x16944c749c58d9e) (w 0x183c306867d0cfe 0x11b44b58210938f 0x24e4221892a9393 0x24e61f1828c9257)) (q (w 0x24724e5c5dd0d01 0x24764958459089e 0x24ae45688af10bd 0x87a4e6c5670d01) (w 0x219c43249cf81ae 0x19c44e9c81913a3 0x20de448883693ab 0x20e24ebc5730d01))))) (q (q (q (q (w 0x27663f5883990ce 0xf3c3ccc7990ff5 0x276e4bf86708ff7 0x277645688af1025) (w 0x201a4efc8b310a1 0x22bc40149e18f3a 0x21524f2c7c913c7 0x277c45549e193c2)) (q (w 0x27564ea846c93cf 0x11f4240831508c1 0x12143cb882893d3 0x158424649eb8fb6) (w 0x1a04320863d13db 0x18b44f649ef8cfa 0x22de45b877a93db 0x1234320855b0cfd))) (q (q (w 0x27c64f785dd0bae 0x27ce320863d0919 0x1da44fac31908fd 0xfa449c49f788ae) (w 0x18dc271860e93f3 0x244c06b893a93f7 0x27f631789c69227 0xcc44ffc79b0fd1)) (q (w 0x240e64a01902e 0x156c24641cd839e 0x280e45987f8839f 0x281e1e78a059022) (w 0x1f3c1e7879d0ff9 0x212644f88489413 0x28362e08a0b8f96 0x1f1a507c8b31089)))) (q (q (q (w 0x1e643e547c79326 0x284e09081669423 0x1dec3f488911171 0x1fb250ac3310fd3) (w 0x212441a47ed8f3e 0x28661b1847e942f 0x18dc2464a1b88ae 0x287e507885c943b)) (q (w 0x1f3a510c8af1159 0x25bc4224a238f3a 0x1e744328670908b 0x289e066821e944b) (w 0xcea514c3630519 0x1e743f54a2b81ae 0x1fd23cec7cf0662 0x1e463eb83950f22))) (q (q (w 0x1f6a3e7c81f0909 0x20a43cbc2850f2e 0x183a1d4c4850752 0x49430647db89da) (w 0x28b6065821e8feb 0x6ec517c15b0439 0x28ce1b48a289463 0x217251ac4450825)) (q (w 0x28e61988a3792f6 0x88a4e9c9d308d9 0xba419c4a3b8386 0x28fe0658222947b) (w 0xba435b4a41837e 0x291606b82229487 0x11b2523c37108f5 0x22cc4184a019402)))))) (q (q (q (q (q (w 0x214a524c85d1167 0x211e4238a4b915e 0x14bc526c8370f99 0x29461bb847e949f) (w 0xefc2da81f70281 0x2956506821094a7 0x26bc49287471291 0x295e08c8a52935f)) (q (w 0x144431681cd00f9 0x46c0f4814080fb 0x296e276860894b3 0x1dec236896f1161) (w 0x23f4210892894bb 0x25de4bb821094bf 0x46c2da81eb0281 0x2986173833a83d7))) (q (q (w 0x26a41084a63819e 0x1ba44ac4a658662 0x219c45d49598dde 0x299e3e882109177) (w 0x29a626084c70e3d 0x251a535c79b111d 0x255e47b89570c3a 0x29b6187831d0d6d)) (q (w 0x1612537c5190dc9 0x1012538c4890916 0x11ba539c42d05a2 0x93c10e4a75869e) (w 0x29e615e838294ef 0x257253dc38f0821 0xee42094a7d8e3a 0x19544aa4a7f8762)))) (q (q (q (w 0x2a0e408846a9503 0x104c20c830f05e5 0x2a1e4518788950b 0x2a2614280030fa6) (w 0x502545c5350e3d 0x13240284a8d8b62 0xcbc3f2846c951f 0x1e2c3c480029523)) (q (w 0x1e2e25c84a28f13 0x2a4e002800902c5 0x6bc54ac253043d 0x2236510888c952f) (w 0xa7254cca930445 0xc429e4a9b8066 0x6f43fa8222953b 0x2a7e0e08a988feb))) (q (q (w 0x14ea550c39b0831 0xbd23c5c53f0f16 0x22bc3f34aa3861a 0xa32401c8030fcf) (w 0x2a8c19e4aa586da 0x169c3284aa3867e 0x27064e08404954f 0x1232554c1c30c19)) (q (w 0x1e7c4044aab8ac6 0x20260a182228f3f 0x1aea556c8011155 0x14fa557c07700f2) (w 0x1d435d4ab189d6 0x1b3c35a4ab380e6 0x20c64c98830956b 0xcf23cdc79b102d))))) (q (q (q (q (w 0xba419d49938066 0x1e6e3cd888e956f 0xcba447c6cf0ec5 0x1cc10f4ab9812e) (w 0x18cc50e4abb80ee 0x87255ec609143b 0x28141e64abf824a 0x7143064ac188d6)) (q (w 0x21fe448887e9587 0xf043b14805900a 0xc6419d4ac58ed2 0xc5419d4ac78626) (w 0x2b1c3b48ac9861e 0x2b2e15a833a958f 0xcfc15a802f0539 0xb443574acd8676))) (q (q (w 0x1abc4028404959f 0x2b46457887c900b 0x3fa569c5a90b25 0x158c29e4ad586f6) (w 0x2b662b2827e95af 0x1b8256dc3b70735 0x56c0054add8e2a 0xdac19e4adf82ba)) (q (w 0x2b8e35e876895c3 0x1e7c2004ae58836 0x268e4d1832e95cf 0x10623f3c7e710f9) (w 0x228c420487d8386 0x20ae451882a9083 0x27b2574c2610439 0x159c33d49ed8c56)))) (q (q (q (w 0x2bb6069800a95d7 0x2444577c0d10015 0x1c448981bd15da 0x26aa489c221043a) (w 0x132408449ab81a6 0x25e63b9897895e3 0x1d9a579c4450ecd 0x2bde2228af58e4e)) (q (w 0xb2257cc3410e19 0x234257dc4bf097a 0x23164628919069e 0x88a48cc6bf0eb1) (w 0x88a57ec0d3005e 0x1afc3864aff8c0e 0x21ce44f88729603 0x1232581c62d0919))) (q (q (w 0x35c29d4b058b5a 0x2c262d7848c960f 0x1232585c2550cfd 0x12ec2464b0d8bb6) (w 0x2c46095860c961f 0xe22589c62b1605 0x10621c4c38b050e 0xbac19f438b871e)) (q (w 0x2c5e43f86ae962b 0x1d8c3b3831d0dc1 0x73e2b081ce9633 0x27d258dc9a30e19) (w 0x14fa4faca6f063a 0xee423f4b1d81ae 0x2a1c40f4b1f8902 0x2a2240fc4850006))))))) (q (q (q (q (q (q (w 0x1232543c3910726 0x2e410f4b218ae6 0x1a0428b867c9647 0x87c09089c2964b) (w 0x27ae4f58284964f 0x2ca6240831508f9 0x2cae33f84c10cf9 0x24fa596c5af0ec5)) (q (w 0x19844654b2f8cc2 0x244633089109663 0x246a599c6611281 0x1fe41e78b35852e) (w 0x1dcc23788110f42 0x1fe632d88e08f43 0x238605c825f043d 0x2cde3af83c108c5))) (q (q (w 0x19ba59cc04b0919 0x155c3394b3b93a6 0x2cfe4338892967b 0x2d0631b84e70c1d) (w 0x28c2560c76f1581 0x13ac29c4b4384b6 0x1dbc2e6866e968b 0x18bc3b34b478eee)) (q (w 0x1e463c882849693 0x1ddc1068a0b0b7d 0x1844288860c9697 0x2d3e0a5820c969b) (w 0x22bc3e44b518cc6 0x9d42b7867e96a7 0x26264c4866e96ab 0x17e45abca4b1169)))) (q (q (q (w 0x1dfc30c8b598ef6 0x136440f4b5b8ca6 0x27942024b5d89a2 0x2d860c88b5116bf) (w 0x13da5b1c31d0ec5 0x2d96306860900f2 0x28461e68a110421 0x2d9e3c0843708d5)) (q (w 0x19ec33e826b0afd 0x1b8a5b4c48b0912 0x70c2094b6b8a3a 0x2dbe1be871a96db) (w 0xb0c01384bf00a5 0x170450f86728587 0x2dce0d0820c96e3 0x2dcc429cb5310a5))) (q (q (w 0x207a5a9c1a10bfe 0x12325bac58b0b12 0x2c325bbc5dd0bae 0x15b45904b0d8baa) (w 0x135c0c985fe9643 0xc645b54b798e86 0x10425bdc71f0e32 0x19ca5bec3b70782)) (q (w 0x29c2a5820f12fe 0x2e060c8820c96ff 0x2d440a585cd1419 0x22fc11488d49707) (w 0x4140108052970b 0x18642ff40538212 0x2b2c19f4b878e7e 0x1e4038853a9597))))) (q (q (q (q (w 0x1e54407882e9713 0x1aca26fc00309be 0x95c1104b8b8daa 0x219659f8864971b) (w 0x1a4634885530e11 0x86a59fc1af043d 0x14aa5c7c0b904ae 0x1c225c8c6731492)) (q (w 0x28341064b938a92 0x12025cac157141b 0x116423e4b9786f6 0x1dec45d884c9733) (w 0x22d43bd48bb8b82 0x2e7631389889737 0x22d25cfc6191311 0x1d4c3bd88ad115e))) (q (q (w 0x20a64148484915b 0x3fa45ac73f173d 0x27743ac417982f2 0x2e7e13989f093bb) (w 0x2e860a7824b16e1 0x22c645889850cd5 0x22ea426c8671099 0x1e7c45e48bb82ae)) (q (w 0x2e8e3bd8407130b 0x2e96434881b16cd 0x1ffa5d3c225043d 0xf3445e87ff903a) (w 0x92c4c44ba98ef6 0x14ec01685389757 0x2ebe2168402975b 0x2ec611180310a7d)))) (q (q (q (w 0x11f25d9c5671759 0x2eb42514bb584e6 0x15243864bb78a72 0x2eee0ab820c9773) (w 0x2ef628e85190cf5 0x16fa4cac9950ef5 0x1212430c8611092 0x13945db48239046)) (q (w 0x18225dfc48d039e 0x17fa5e0c4e70c5a 0x287c3354bc38342 0x209c2424bc58b82) (w 0x1cfc32f877a904f 0x2f261308b24978f 0x1a1c34682a90d29 0x22c6458877a8553))) (q (q (w 0x29c2968a490ce1 0x215643388549797 0x1dea5e6c1c70c21 0x25bc4284985930a) (w 0x25be0ab83cc90a3 0x13d25d2cba50cdd 0x2f3e35a86b300f6 0x19c24c2c9850805)) (q (w 0x261e30c8bc7130e 0x2d5e3bd8b570bf9 0x2f1e33f85ad0d01 0x6b45e8c4430825) (w 0x2f5624b852a97a7 0x1d5a5ebc497121d 0x29c1074bd9955a 0x2f761ed846e97b7)))))) (q (q (q (q (q (w 0x293e0538a4f041d 0x25f2462c4651189 0x19644de497d8f0e 0x2dce32f8b72937b) (w 0x2e1a58ac0cb1629 0x1e0c4d64b878ca6 0x2a7e0668a9e935b 0x26ca59ec7831679)) (q (w 0x1d0453949b38cb2 0x2d6e39f8b5a94e7 0x2d4a5b4c63f16d1 0x190c03e4b538e8e) (w 0x2dc632a8b7080fb 0x2e4259dc7871675 0x19945bf4b918cae 0x22d632988b496ff))) (q (q (w 0x2f125c1c6591705 0x19945274bc58caa 0x261e32c8986949f 0xa5d0c5cd1741) (w 0x1e5400147938f26 0x1e363c680028f2b 0x7a001c78f0005 0x1ea4033401f8f46)) (q (w 0x1e3e3e9828480cf 0xa123d1c7d50509 0x1f6414247a98fae 0x1f4e4108484850b) (w 0x1d22242c8250909 0x22a43a447d5914e 0x1d2645087488faf 0x1dea3ecc8bd0ef5)))) (q (q (q (w 0x22bc3e1477b9172 0x1eee44f87ba8f87 0x1eba00fc89f003d 0x224403347af9122) (w 0x1ef643387bc80cf 0x1eca3e2c8670f89 0x20743df47b3903a 0x2076451886a8f7f)) (q (w 0x1d223eec8a30fb9 0x22943c647499146 0x1f4e45287d28f1b 0x1e8a001c89d0005) (w 0x227441147a3913a 0x1ea644487a89043 0x1eb2242c8890909 0x216c3db47ad90b6))) (q (q (w 0x208e42d882c8f6f 0x209a3c9c85b0f25 0x203c3d3482590b6 0x1f8e40787e28f4f) (w 0x2b723cac80f0f29 0x198c5dd480f8a32 0x20b632f8b52904f 0x2d8203ec51f00f9)) (q (w 0x8dc5bf451f844e 0x219e3bf88b490b7 0x22ea435c2331705 0x1dfc4c348898cc6) (w 0x22761da813e9123 0x227e37784d717a9 0x11aa450c197175d 0x147438e48a38842))))) (q (q (q (q (w 0x229e0148162914b 0x2a12454c07705e5 0x2042457c0090252 0x265438648b59306) (w 0x22ee3cd870c9173 0x2eda45ec7930fed 0x64c413498789c6 0x2d4e526820e95bb)) (q (w 0x14f429c807509f1 0x1c7c18c86e296c3 0x10d43cb4b7f8e32 0x2ebe01882209707) (w 0x2de25ddc45508fd 0x29ac3864bd58c3a 0x2f864ee846c97bf 0x80408c83bf027d))) (q (q (w 0x19fa5f1c21d03fa 0x2f96321856f04d6 0x11b25f3c07305e5 0x22d423748bb9176) (w 0x2fae408846c97d3 0x7425a9cb530a59 0x15345a94bed800e 0x64c5a84b53814e)) (q (w 0x2fc61178b5297df 0x22e25f9c4450ed1 0x2d2c3e848b98d7e 0x8323e8c14b16a2) (w 0x11fa5fac9a71446 0x14ba5fbc3410836 0x126e37a80a30936 0x11f25fcc81b08d5)))) (q (q (q (w 0xfac1464bfb87a6 0x11aa5ffc3e517fb 0x1af438e4c01916a 0x14251853c9807) (w 0x2edc27c8c0580ea 0x1c24418852a980f 0x1af457c4c098dd6 0x302e35e86b295f3)) (q (w 0x1d9a606c5a90ecd 0xc4c3724c0f889e 0x304e35986bb1823 0x2a60ac14f0b7d) (w 0x20944424c178056 0x13ac3074c198d96 0x307605f82209837 0x181c5c48bad0015))) (q (q (w 0xddc220847e983f 0x26564ca87089843 0x183a611c7271631 0x1c9c3b14c258316) (w 0x161c2678608984f 0x304e2758c129853 0x2d62615c3c10ed1 0x22c25acc6f109ae)) (q (w 0x1232458c6eb0a92 0x2cb2616c6470c92 0x92c2354b2d8b5a 0x30c60d4800a985f) (w 0x11fa619c8830d95 0x12e438c4c358702 0x130c38d4c37897a 0xe0438f4c398e3a)))))))) (q (q (q (q (q (q (q (w 0x17c00a87949877 0x163261ec52f0a56 0x30fe2de85c1022a 0x2a620c51309ed) (w 0xdec1464c43824a 0x208442c8628988b 0x1b4427386b28c53 0x2166228828c9043)) (q (w 0x14bc295805f09c1 0x31263678c36988f 0x312e0e384f10c1d 0x313620c844d05e5) (w 0x19ba627c4450829 0x1ec179486190c2 0x314e1d9839a98a3 0x315e20c8c55882a))) (q (q (w 0x271262cc9db0419 0x11ba62dc4c1098e 0x6d420a4c5d9022 0x164a630c2ed18bf) (w 0x2f04631c60f0252 0x2f06245862d09ce 0x2972632cb210cfd 0x4ac4574c678846)) (q (w 0x1b92634c593115f 0x31ae35d86b305c6 0x11f40c38a570311 0x1104171841494af) (w 0x31be267860e98db 0x4a4638c4f70c1d 0x31ce5b285930012 0x50263ac6cf179d)))) (q (q (q (w 0x31de0c381890232 0x11aa63cc7971135 0x18d42464c7b87a6 0xe0424046398c72) (w 0x1aec28e8c1098fb 0x1f7c16b4c118d66 0x20ac3e74c7f8f46 0x28944d34c81988e)) (q (w 0x320e34b89c4944b 0x1d62642c3ed14ad 0x189c21686711256 0x322604b821e990f) (w 0x1aca645c6d90ec5 0x1a5c2464c8d8da2 0x17842ec848c991f 0x324e1f684809923))) (q (q (w 0x25862d6851712c1 0x182264ac6d10e31 0x29b43b44c6398c6 0x108c2354a6d8dae) (w 0x3266211846c992f 0x1da25c5c4e71715 0x1d9a64dc6d7089a 0xe6a64ec7290892)) (q (w 0x327e2088415024e 0x1da2396c3c10e59 0xa32650c6d708ba 0xc341c14ca38e52) (w 0x329e59089c4994b 0x3252654c4231675 0x145c2464c959642 0x32b636d87649957))))) (q (q (q (q (w 0x87a657c44108f5 0x318a658c0c704a2 0x32ce6098c110916 0x2eda48bc6ef122d) (w 0x263265ac5390976 0x138c6314cb78b4a 0x32ee272848c9973 0x2a65ec31305dd)) (q (w 0x263265fc0c3017a 0x3052660c5b30b52 0x308c2464c158b9a 0x32e62458cb89847) (w 0x309e50e8c270919 0x1cea659c4eb1965 0x9c0c24cc38e46 0x1c32662c4a30062))) (q (q (w 0x18e43074cc790ca 0x332e039853a9993 0x323265bc5ad196d 0x4a460f4c8d89ca) (w 0x307e275898d0c1e 0x333622b84530519 0x1e5a667c4890c99 0x842668c35706b6)) (q (w 0x133c29d4cd382ae 0x209444c872499ab 0x16fc2fa820c99af 0x2c162888b048beb) (w 0x33664d388550bfd 0x1c9266dc0970a75 0x167c66b4c7998f2 0x12f429c43af875e)))) (q (q (q (w 0x337e277853a99bb 0xebe3ac83af0ea5 0x1c623a9c4e512e1 0x157455549718a26) (w 0x338634b8b7e9557 0x1232671c48d0ac6 0x2cb63678c5b165a 0x2dca672c079043d)) (q (w 0x25c45bf4ce782ae 0x33ae129847e99d3 0x6842ff88530425 0x33be37e875899db) (w 0x33c638488650ce5 0x1832078c0f100a1 0x14642464cf38b1e 0x33de24f853c99eb))) (q (q (w 0x170a67cc45103f5 0x10122fcc5f9108e 0x316c5b0484793c2 0x1d9a4f0c4870976) (w 0x33ee1468ccd0e52 0x27ca67ecbff08f5 0x1a0433f8cff8bb6 0x340e36a87629a03)) (q (w 0x2842527c497149d 0x1e7c2024d058292 0x34263ff83ce9a0f 0x164a685c6db17fd) (w 0x156c5864d0d8256 0x34463178aea9a1f 0x1b643b187390e31 0x344e18c87648e73)))))) (q (q (q (q (q (w 0x2cf235cc4cf0d71 0x24a663c557198e 0x11045ff4d158a2a 0x310e0178c429a2f) (w 0x34663c787dd05b1 0xea2654c6191951 0xaac18185090b42 0xcba1d4c1df03ba)) (q (w 0x189c5d24d1b8596 0x10dc3138b3a974b 0x347e17484189a3b 0x2c02690c42d0eb1) (w 0x277464c4b018dce 0x348e176841893bb 0x2c0248cc73d1231 0x6743ca4d258f36))) (q (q (w 0xeac3ab4d278332 0x1e3a1d5c43108d6 0x3262694c3430692 0x34ae21187411382) (w 0x2ada5e1c7471785 0x67c3c94d2d8192 0x18fc246419f8336 0x34c633d8d2f8c86)) (q (w 0x34ce20e83df08d5 0x34d61a183490509 0x106269bc1c30c21 0x10845f54d398766) (w 0x34ee38a853c97d7 0xce269ec1b90829 0x113c3b44d3f86e2 0x350e17484149a83)))) (q (q (q (w 0xcfa6a2c0cf0a7d 0x1d9a6a3cacb053a 0x16b45814d498766 0x183c09486089607) (w 0x29560a58a549a97 0x32562ea8c951619 0x35360d68255043d 0x353e2d685a50c19)) (q (w 0x13e26a8c0d70a79 0x144c27a4d538a1e 0x14b26aac6bb0d6a 0x1d046334d579492) (w 0x35662b4867e98cf 0x11446adc3e308f9 0x2eee1ba8bba9abb 0x14ec29e8511161d))) (q (q (w 0x113c0d881fe961f 0x3586228847c9abf 0x14a6b1c0c90679 0xb1e08482c70996) (w 0x132e18a83190ed1 0xa726b2c03102c5 0x9742404d678576 0x105409384109ad3)) (q (w 0x35b618a871c9ad7 0x7f40ff831b0125 0x64c32f820e9adf 0x29cc55689189ae3) (w 0x28743064aad885a 0x48c014800a9ae7 0x2c0416889a29aeb 0x35de4e0846c9347))))) (q (q (q (q (w 0x11ba6bcc3b308c5 0x48c0054a07940e 0x183c2d38caa9af7 0xa1c17a4cab8c22) (w 0x35f65518d47053a 0x2c746a9cd530a79 0x360617d8a889aff 0x32626c1c2e718ad)) (q (w 0x281a692c35f1a4a 0x9042364a0787b6 0x91c4bc4d858842 0x254c2b588ce9b0f) (w 0x41a4a9c351069e 0x10fc1cd4d8986fe 0x11f26c5c4150832 0x1aca6c6c387057a))) (q (q (w 0x1aba65ec6bb197a 0x12e465547e78fce 0x1aea6c7c53f0a76 0x189c5564d9189d6) (w 0xf44165838a955b 0x1f743c7438b865a 0x365628b85849b27 0x2f726cbc7ed0659)) (q (w 0x1f941964d9986a2 0x36761bb8cae9b37 0x367e4088a030795 0x2572396c75f0e59) (w 0x29a42464da18aae 0x36962c986109b47 0x369e0de81250445 0x36a60d7863b0c1d)))) (q (q (q (w 0x183a626cc4d0825 0x36ae5e685930b4e 0x2ae26d6c6130c1d 0x169c2c94ab98596) (w 0x2b5e24f8ad69b5f 0x2dfc6d8c4bd0a79 0x30346b94db38ac6 0x88a606c4890c66)) (q (w 0x109c2004db5812e 0x2f1c5874db78722 0x196c4a64db98d02 0x27bc6878d009b77) (w 0x19f4687867e9b7b 0x1a2a6e0ca811b7f 0x12f42514dc3852e 0x371e0d5821e9b8b))) (q (q (w 0x1fe03f80811511 0x1aea040c6970e31 0x230a6e4c6b50a26 0x232a6e5c0a9016e) (w 0x232e6e58905014a 0x33c2482c54d0e1d 0x299a678c7830a92 0x355c3394dcb816e)) (q (w 0x23226abc7830a92 0x37364988903046e 0x19ba678c6eb19e1 0x1b4c35a4dcf8c4e) (w 0x374e2a4852c9ba3 0x1f625c9c7831725 0x2dc4814ae795ce 0x1e4c3f0492d925a))))))) (q (q (q (q (q (q (w 0xdbc49b42d585aa 0x3441104dd591a6 0x6f45174dd782ba 0xce40388c16945f) (w 0x11041464c178676 0x376e0df84149bb3 0x377620a8d6b182d 0xb6c1464ddf85b6)) (q (w 0x1c7c28c86e29bc3 0x32c57746e38e36 0x378e095861095df 0x10426f2c3190d69) (w 0xadc19c4de78772 0x95c60e4de9857a 0xcf415e8de0983b 0x113464f4de1867e))) (q (q (w 0x37b61f7828c9bd7 0xb7c6f7c6d70d69 0xb6c56484149be3 0x379e1d88de69be7) (w 0x37d615e82b7066d 0x23fe30c861b11fd 0x14b26fbcb210e3d 0x1b3c38d4df99166)) (q (w 0x37f615b829c9bf7 0x8126ffc4d70a55 0x3806321867f0a36 0x87c6fa807705e9) (w 0x18445a684f69beb 0x38160e184149c07 0x88a703c39b0825 0x381a704cd7b01ba)))) (q (q (q (w 0x189c4a74e0794fe 0x105247fc8ff11ea 0x253e0df821f00e6 0x35d610f8d750825) (w 0x252705c733137d 0x383607f81070a36 0x37626bac94f1ae9 0x13645ba4dd9887e)) (q (w 0x2a340bf4e0f89a2 0x2a360ae8043030e 0xba4708c51d0dc1 0xef46f387670eca) (w 0x2c0df821e9c27 0x385e6bd821c9c2b 0x355270cc2b70679 0xbc1104e1b85d2))) (q (q (w 0xba435d4e1d933e 0x3886017899e9c3f 0x387600580d11c39 0x11143b3873308f9) (w 0x38962e68bc49c47 0x190c24685db0d01 0x380a321c67f0c7e 0x193a55fc009157e)) (q (w 0x290a713c4870912 0xcd423f4e298d7a 0x255a715c445189e 0x389c59548ff91fe) (w 0x389e1f5848092af 0xf9423e4e2d851a 0x1d9470887669c5f 0x10fc709847c9c23))))) (q (q (q (q (w 0xa6c06083369c27 0x15d4246433786d6 0xbc19e4e318ade 0x28743264e338052) (w 0x16cc616851713e6 0x13c40db860e9c6b 0x38e6376870e9c6f 0x4e25a8013007d)) (q (w 0x16062c084870b05 0x1c6a2c1c48b0af9 0x15243384e3b857a 0xcf403982f49c7b) (w 0xaf415b82871bd2 0x39061bf828c9c7f 0x14aa721c0490301 0x34f250bc5bd142e))) (q (q (w 0x111423d4d3d889e 0x1b3c615888e9c8b 0x1d9471a87689857 0x1ca422487649c6b) (w 0x39261f58e449c8f 0x1d92725cb210cf5 0x1c443b14e4d8d9e 0x394615e871e9c9f)) (q (w 0x1232729c4d70bfd 0x6e43064e558aee 0x1df435f89949caf 0x199c5408ca8932b) (w 0x39664ec83309953 0x1da272dc7410ef5 0x13ac29d4e5d8c26 0x15a4064853a9cbf)))) (q (q (q (w 0x2fbc4bf866c9cc3 0x19b62e687730c36 0x92c3c383db17d1 0x2fa6130868092ff) (w 0x15fa66cc19719b1 0x2552731c4890916 0x11ea732c8e90b9a 0xce2733c36308ae)) (q (w 0x1b843b64e6980e6 0x1423b6c48b0c7a 0x39a419e4e6b898a 0x121c5bb89d69cd3) (w 0x39be1f2828c9cdb 0x39c616082bb0679 0x258a6d9c4871b65 0x1b8a739c48709f2))) (q (q (w 0x89c5a746e38d32 0x39d61f68bb4969f 0x121c5bd863b16c1 0x32c5304b7b898e) (w 0x10541738d7a9cef 0x183447f4e798826 0x110c23e48ff8c26 0x9344834e7b87da)) (q (w 0x2524dbc9b71186 0x1d1c6764e7d80de 0x39fe09b818899db 0x4bc1c787230789) (w 0x28840ee84030eae 0x1d0421687c313c6 0x26d637989b49d03 0x2756210824513a9)))))) (q (q (q (q (q (w 0x3a0e64883e71cfd 0x13e4243848b0bc5 0xc644074e859526 0x1cb62d9872c901f) (w 0x373268ac06f1a29 0x9946ae49b7936e 0x4e15380129abb 0x3262153c2651cf5)) (q (w 0x197c5e14c998f02 0x2c063be8b009787 0x36da5c9c6eb1725 0x158c0404db78e82) (w 0x24663be89189b9b 0x2de260ec15d1839 0x1ba43484b798cba 0x227e32e889e8d23))) (q (q (w 0x2f6a450c73f1141 0x19745ea4bdb8cca 0x26c632f89b097ab 0x27825f7c22717dd) (w 0x198c66949e18982 0x374e3758dd29cf7 0x38f2678c65719e1 0x1bac4824e3d8f06)) (q (w 0x30be3c38c2e920b 0x355a5d0c6551741 0x1e146924d578dd6 0x2c3e2d68b0e9a4b) (w 0x384a556c7831559 0x91468e4e138516 0x19b6113866c9a3b 0x2afa546c2891519)))) (q (q (q (w 0xa1c3714abf837a 0x261e24389868dc7 0x2d62458c7831161 0x19945a94b598e86) (w 0x2fc63758bf096a7 0x331a643c741190d 0x196c2fc4cc78f06 0xeae3c083aa8bf3)) (q (w 0x265232dc66314a9 0x198450b49958dce 0x29563a38cd8942f 0x268a5d5c7871755) (w 0x198c3e849a38de6 0x58400381648fa3 0x5963c1869082c3 0x374a32ac6551829))) (q (q (w 0x195c71e46918cae 0x2e863c38ba0982b 0x355a66cc7811a55 0x25845874d2b8cae) (w 0x360e0048d829aaf 0x2a326ccc7851b31 0x197c6764a8d800e 0x22c632b88b08cbf)) (q (w 0x2d4a5acc65d16b1 0x19945f84b538dd6 0x321e3bf8c8697e3 0x35fa676c48718e9) (w 0x1e046334d7f81ae 0x265639e899498cf 0x29724d1c77d1345 0x1b826e9c7450842))))) (q (q (q (q (w 0x9bc0b04e3d8626 0x181427c4e8784ba 0xdcc6fb4e8980f2 0x3a363178d4a9d17) (w 0x2fb2404c0971011 0x13ac6c74bed800a 0x3a460198d669d1f 0x23ca749c45308f5)) (q (w 0xbd274ac8c10a96 0x1ac403d8e978626 0xce47348e969d33 0x3a6e24b868a9d2f) (w 0x305a74ec07b0f15 0x2c1433f4e9f80ee 0x1acc03d82ee9d43 0x28c0734ea38d6a))) (q (q (w 0x2e661298b989d4b 0x3582238c4710ec9 0x34c56b4d6184a6 0x26e606289b89d4f) (w 0x2a72754c0cf0015 0x19dc3b34eab81aa 0x1b92756c45308fa 0x1e2a757c6b51b92)) (q (w 0x2552277c00509de 0x143c4b84eb184c2 0x3ad61748ddc9d67 0x3ade2b5856704f1) (w 0x1aca75cc0c90205 0x104a75dc71d0a6a 0x1b3c5f94ebd8242 0x3b0621d82849d7f)))) (q (q (q (w 0x250a4cec99d01cd 0x2532761c8d30a9a 0x202a762c8fd0c3a 0x1a3c39d47a98f52) (w 0x3544c9853e9017 0x3b1e5198cfc9327 0x3b261f5836908f5 0x1cec33d84c30d3d)) (q (w 0x105403c81ca9d97 0x130c66e4ecd9ad6 0x378c2094cdd8d3e 0xba435a4de3838a) (w 0x63c0c687949d9f 0x3b4e0a788d69da3 0x38e276ac1b90c1d 0x2f3276bc86314d6))) (q (q (w 0x22345804bcd89e2 0xdcc19d488d9232 0x3b6e5358b009db3 0x78276ec0c1067d) (w 0x9a423f4edf810a 0x3b8e3028ecc9dc3 0x267a772c4ff1049 0x37947574ee79566)) (q (w 0x3ade75b871e9bcb 0x2eda774c1c5182d 0xafc52b4eeb89d6 0x3bb613984810cfa) (w 0x3bbe39686750e75 0x2802778c4490825 0xd4c46e8297086e 0x1a04473822504c2))))))))) (q (q (q (q (q (q (q (q (w 0x2a043bc877319c6 0x35c46c809711d6 0x198c46b80c7117e 0x10dc1af8be09de7) (w 0x239c45f88dd0d7e 0x36cc112825f04c2 0x13ac4728ef30d02 0x23543bb87730c26)) (q (w 0x18b4315848d0c62 0x235c540862f11d6 0x1afc4724be18cc6 0x1af438c86b711ce) (w 0xb2c4098a210eb2 0x10dc1a78a9108da 0x1a04112826111ba 0x12f404b80c7117e))) (q (q (w 0x2c1c29c853b11b2 0x1de43b9861317c2 0x123431888d50eee 0x18bc475862d0c56) (w 0x2c3433188d71502 0x1dde6dd8a810c5a 0x2a043bb89ed0ff1 0x1ddc33088de8eef)) (q (w 0x1de65b187668eef 0x15f2158c2b113d5 0x15f638d871f0db2 0x23d23fcc37d08f5) (w 0xf1414648d98322 0x26d209ec39d027a 0x1bcc3a282d10fce 0x256c26780971252)))) (q (q (q (w 0x4641cec6110446 0x1f9e0de83c5023e 0x1f9c091812b0739 0x246c09e828d037a) (w 0x1ec6d2413d8b5a 0x38140e182f30012 0x16b43268279027a 0x1dbc3378954827b)) (q (w 0x288c669439d9502 0x2a04379832f0fd6 0xb4420a89288fcf 0x232c4ad87e70596) (w 0x7945bd890d1236 0x123425d813d1732 0x324458687670b5a 0x1b6440787130e76))) (q (q (w 0x8943b286bd0d9e 0xd043fc8a4708fa 0x328c23d83770702 0x4f623d83770ff2) (w 0x35c6be47e7999a 0x9e402782c9053e 0x240038dfb0afa 0x2d940e6812c809f)) (q (w 0x13c2b5825d1d0e 0x324424685b10b4a 0x1d8439d8a690cf2 0x1c7c1cc875d0db2) (w 0x114c22c84450e36 0x4f434c8e271bf6 0x15f2027c7e706fa 0x2dba1ccc73b0bc2))))) (q (q (q (q (w 0x9e41cc85e18eba 0x1f9c1be86991c4e 0x1cea1ccc13d08b2 0x1c6c3ae87f99922) (w 0x9e41cc871f0aba 0xdf409e8e2708b2 0x14fa1ccc7e70d32 0x74406982231aca)) (q (w 0x3343c548eb8016 0x88a475c8eb000a 0x13e403c85351d0a 0x1bcc40248eb91d6) (w 0x24a44ad874505a2 0xbd40c58c171236 0x182452d860d099e 0x1cec2f185a511d6))) (q (q (w 0x1c6c35e875d0ec2 0x106c38f855d0ac6 0x37ec22c8457088a 0x389c1cc8259009e) (w 0x1f9c1be813d0d32 0x1cec534857c809f 0x15f63a284048733 0x4f402785e10731)) (q (w 0x13e3f3869906fa 0x1f9c34c85e10279 0x178624b886a8733 0x23940c88eb7127e) (w 0x11144a8892511f2 0x24341378dfb08b2 0x1a64713804f04ba 0x201609e87e706fa)))) (q (q (q (w 0x178647485e112a9 0x23cc46f866d1315 0x1bbc2f0893d1276 0x68446c45e19502) (w 0x26bc49485e10cdb 0x15042f185a516ca 0x29a475b86d90ec2 0x1cec2e2871b0e3e)) (q (w 0x8946fd8459088a 0x13c12e890d04de 0x1f9c1be86991c4e 0x13e1cc8805027a) (w 0x1c7c3ae86790e75 0x1a64713804f0e36 0x13e09e87e706fa 0x13a09ec6db0519))) (q (q (w 0x11c438d43999a16 0x13c39b87330732 0xe662228410809f 0x39a2238c4450ec9) (w 0x250a2f0c00b053a 0x8fc45f45e38152 0xbd419d47e78486 0x37fa402c0050056)) (q (w 0x64c47748d98de2 0xcbc4d489b091bf 0x29414b8a6491d7 0x236c46389010292) (w 0xcbc4ec852c91b7 0x23ae05288ea91df 0x1c7a480cd970fb1 0x2dc4c0493b8ad6)))))) (q (q (q (q (q (w 0x1df472d493d982a 0x25461a7846c927f 0x2d3a4c0c157079d 0x97423f49af8322) (w 0x296e014821c93b3 0x11aa5b1c35108d9 0xb5a5b7c3db0462 0x2dee200840300c2)) (q (w 0x2f8637c80b714c9 0x7fc0fd808f0c95 0x131407980508c97 0x333615e838481e7) (w 0x41408082bf0709 0x342e1b7847e99a7 0x14ba6b2c37508fd 0x272a6bec4970dea))) (q (q (w 0x34c67b49cb84b6 0x211c2ff4d97839e 0x98410f48478e8e 0x1bcc16888ea9b4b) (w 0x36ce30f882491d7 0x8725c1c4311705 0xb2c3574d759aea 0x396e02e82d89bff)) (q (w 0x187e311861f1051 0xcc2742c4f10d75 0x36ca72dc32d1cb6 0x133c5e14db38c46) (w 0x306e0dc8c1a9d0f 0x87a75bc09719a9 0x142c4cd4ef3818a 0x298605d8a609337)))) (q (q (q (w 0xcea45cc6e71171 0x1cf445c4ef5819e 0x3bde3ca861e9173 0x2c8a77cc4cf0d21) (w 0x13ac5d64b238356 0x3bf63ff83ca9df7 0x2f477fc4ed0a75 0x6760ce87889e03)) (q (w 0x30ca781c4eb1765 0x1ac429d4c338f46 0x341e68387d89e0b 0x300632c82391801) (w 0x38c2783c5690d01 0x2ddc340867d0c7e 0x226c3924f0997ca 0x3c2e12d86809137))) (q (q (w 0x86e0ad81a90435 0x261a786c28f07a1 0x36cc1424f0f8ab6 0x5543c44f118d26) (w 0x19c435e8e5c9e27 0x206453589d10e1a 0x4d40b34e5d902e 0x3c5e54d853c9e2b)) (q (w 0x60c0bf8025151d 0x2872547c3b9077e 0xac6b34f199872 0xfbc34c873a9e37) (w 0x3c7e34b8df69e3b 0x3194790c5d50cf9 0x16c62d882049e47 0x19f433f85d71c61))))) (q (q (q (q (w 0x258c6ca853a9e4b 0xf8e1f18bb49b2b 0x2ed63a3861b1449 0x1a2434684ab0d29) (w 0x29a428e848c8957 0xe0449d46958e3a 0x6760cc819c9277 0x5447894a698f1e)) (q (w 0xa541488a869e27 0x1d5a793c2cd059e 0xb4457343a5874a 0x25c1984ae78de6) (w 0x3cae58689d69e53 0x1a02796cb0d0d01 0x1c9c5554f2f8af2 0x2c405587929e63))) (q (q (w 0x3cd6367871c9e67 0x3cde12f85790cfd 0x1a526acc2751ab1 0x159c38f46958b5a) (w 0x3cee4f9867c9e73 0x363a79ec9a9065d 0x3cfe35d8ab300ee 0x3d0618683190d6d)) (q (w 0x1c7438f86dd191d 0x39562b88e54991f 0x1d927a1c08d0209 0x309a7a2c3bd0772) (w 0x2ddc33d4f479042 0x3d2e05b89b09e93 0x2b3a7a6c69b0919 0x3d3e37c874709ae)))) (q (q (q (w 0x19f275bceb70d5d 0x3d4e2b78f51961a 0x19fa7aac56f1619 0x15d44f94f539ea6) (w 0x3d5e6808f539ea6 0x271a792c2711e49 0x15f27acc255035e 0x200e16889b51006)) (q (w 0x205a0bdc17b0201 0x1bc44a14edb9db6 0x22f41ca4f5b92b6 0x3d760128184917b) (w 0x69a62fc2e718bd 0xcca0d3c0030f82 0x26223e0c2111352 0xcf27afc6f30e7a))) (q (q (w 0xcf448d4f6181aa 0xd0404b828f0652 0x45e08b88bc8653 0x22f61ec835908dd) (w 0x2d2a3d4c7a90879 0x1cfc3ab45e98bd2 0x2944e44b4b8c32 0x1cfe39f894c9ec7)) (q (w 0x1e3a7b2c73d12b5 0xba476e4f6787aa 0x172c2a38b709dbb 0x35419f4b718922) (w 0x3c363cc8f0c9ed3 0x372a7b1c34f1ec5 0x3c343e54dcb8df2 0x3dae39f895e9e1b))))))) (q (q (q (q (q (q (w 0x3db605386f114cd 0x1c7a7b7c5cd11b9 0x3dc62b5869906fe 0x3dce16d83650675) (w 0x842769c1571da5 0x3dde0a58f75816e 0x18a27bcc35114b9 0xfbc0c245998b32)) (q (w 0x1d0c4ad4f7b808e 0x32ee65d86b29efb 0x3dfe7be8c610015 0x3e0622684490519) (w 0x285637b82971429 0x2fd442685eb0b7d 0x2a422f5c9a71312 0x25027c1c34f0152))) (q (q (w 0x1f327c2c6f90dda 0x1ac46204bdf97be 0x2ee27c3c07b1883 0x219460a4bb986a2) (w 0x21945c94f899772 0xd444964865982a 0x46c2db8140925b 0x23ec0c9894a8283)) (q (w 0x22063c488809f17 0x20a27c6c04d0309 0x2fd2312c6250c42 0x35f27c7c1a10e8e) (w 0x189272cc2971cb2 0x3cd447c4f918f2e 0x28144c04f9391f6 0x3d0e1bc8f42940b)))) (q (q (q (w 0x11ba2f4c5f10bd1 0x281611c8787140a 0x21744cc8a0f0be9 0x17a433745f590d2) (w 0x186c47e45e98bea 0x3df67be894c8beb 0x187a7cac04701fd 0x189c47e4f979706)) (q (w 0x1400381d29f33 0x3e6e028818883a7 0x3e7631a813903f9 0x187a7cfc6131855) (w 0x1e147bc4d279a4e 0xb8c369831e9ef3 0x11c0bf46d3811a 0x91412688c09f43))) (q (q (w 0x3a6e14b8e9a9f47 0x242a5c7c1ab171d 0x6943c94fa58d9e 0x150c5ba41a38346) (w 0x247648e88f09f4f 0x23c27d4ca4d1cf5 0xc341464fab845a 0x24a43a2895a9f5b)) (q (w 0x135c0c98b529f5f 0x186c4ed8d709f63 0xa2c2298e109f67 0x3ede0c88a729f6b) (w 0x3ee6144828b070d 0x257a7ddc26f18f9 0x3efe4948fbd8e82 0x2c6e16586bd1635))))) (q (q (q (q (w 0x24627e0c4f10015 0x11046b24fc39156 0x3f1e3a389289f8b 0x3f2611c823311b9) (w 0x235a7e5cfc71299 0x17a27e6c2390496 0x17340a585eb0b9a 0x17ae3a18e528bd3)) (q (w 0x2762729c3530e19 0x9244604fcf86ea 0x389a3f3c7e711aa 0x22c27e8c37b04d2) (w 0xdd423c4fd38c32 0x31f27ebc2691fab 0x9a461a4c7d84d2 0x3f6e3678ea29fb3))) (q (q (w 0x257a7eecab309dd 0x30346864f659eca 0x6e431d8e570826 0x3f862a4898a9fbf) (w 0x2eea7ebc4551fad 0x6844634bbb84d2 0x84410680a5119a 0x233622a8858918f)) (q (w 0x234a305c1b70c15 0x34aa7f1c9430a96 0x9a423c4fe5816e 0x152c6fc4fe78886) (w 0x344c7084df990ba 0x3fa60c989209a27 0x23d65c08b7311e9 0x2f327f5c19111f9)))) (q (q (q (w 0x3dac7b28c4b1b5e 0x2e5e1378b96979b 0x18424ddc9bb065d 0x13ac553c60f154e) (w 0x139c6088c629fdb 0x99423c4fef8916 0x11047ea4ff18886 0x18408881a69fab)) (q (w 0x3fce0d58a26834f 0x87a177cabb05dd 0x339255dc0b90382 0x11545284ce58172) (w 0x178e2f188d294a3 0x3a227fac0cd0445 0x840794e898a22 0x5061e1814081e7))) (q (q (w 0x23621e1c6611af9 0x93c10d48d98cba 0x2c8e1288b228437 0x2f826bec1231d79) (w 0xfa47764be18cca 0x26963c289a49d7b 0x1b4a547c289151d 0x245e646d386f2)) (q (w 0x34863a08d20979b 0x3c7a3a2c74515cd 0x98c7844ae78912 0x2ee637c8bb89ddb) (w 0x2e52784c6611eed 0x3dfc7e34b958cc6 0x3dde37c8f829e3f 0x3a6a7b1c2351ec5)))))) (q (q (q (q (q (w 0x8a47d84e9b8dea 0x27563c389d49eff 0x23ba32cc65918b1 0x195c49e48ef8df2) (w 0x24f63c38c008caf 0x2e92600c6eb1f11 0x19946e54ba58efe 0x194e3298fb28ccb)) (q (w 0x105262cc44f1fbd 0xa1c6fa4dcb9dc6 0x365e2448d969beb 0x3d7a2f0c2870bc1) (w 0x1bd472c4ee38efe 0x39763c18e5c9cb3 0x2d2a593c261164d 0x112c3694b4b8efe))) (q (q (w 0x17ae32e85ea8da7 0x2ee232ecbcd1f7d 0x1df445c4bb98f0a 0x2f363c28c009173) (w 0x194a5d2c2451749 0x20847f74653845a 0x30062a5852c9043 0x160a7afc0751b55)) (q (w 0x122c63845838912 0x169e70185930b4e 0xbca638c3130519 0x247af4f83861a) (w 0x3e262208fce9ebf 0x19f27d8c07101b9 0x23022d8c63f0b62 0x8a46b84fb3845e)))) (q (q (q (w 0x234c4a688fd014a 0x2e1446b4fdf921a 0x3fbe4c78c62970b 0x2ddc3404ff78cfe) (w 0x3fee22884789ff3 0x3ece5c282271f65 0x319633e85d718c9 0x3ec64e18fb115d1)) (q (w 0x268a7fec54d0785 0x2bc402949a38a9a 0xc7475740538d02 0x3abe317867e95e3) (w 0x250637486f51281 0x2a7ffc6ef12b5 0x33c27750019a96 0x1a04735818889df))) (q (q (w 0x286622a8a189cd7 0x23e2492c6ef1249 0x1bbc4a448f98dde 0x400e2f786ae9293) (w 0x268a802c3350a75 0x64420149a386a6 0x89c47e5007885a 0x3edc4ad500991d2)) (q (w 0x14827dbc8fd1252 0x12c081408b8116 0x23b411d88c28097 0x249a461cfb3170a) (w 0x2643ca4b858dd2 0x402e1b484809f67 0x51e0a381451f65 0x11e26b2c4571ac9))))) (q (q (q (q (w 0x3f344814fb386f6 0x19740054fc99f92 0x403612488c89f9b 0x24b6196892d0665) (w 0x2e32807c2571461 0x1af43b54b8d818a 0x404e0d68d74a023 0x104c165841b1521)) (q (w 0x366c23650158832 0x161c30988609b37 0x337a430c6110c1e 0x403446e5017817a) (w 0x4d4131817ea01b 0x406e2758cbca033 0x18927d5cfab1205 0x3a1280ecc1519a2))) (q (q (w 0x8e44764e8585d6 0x18327d5cfab048a 0x44c3c4501f8c76 0x31ee20d8c7aa043) (w 0x1b603685b70405 0x29d2811c4971285 0x1bbc49948b5916a 0x332e03d8cca9267)) (q (w 0x1702812c0bb1db1 0xc3c7ed5027a046 0x1d8478c5029956a 0x35261db8d489e33) (w 0x28fe51f8a4509ed 0x40ae34d8b390999 0x40b64b480971ae1 0x1e2a484c6ef1211)))) (q (q (q (w 0x13d2817c07900e2 0x92c45f50318a6a 0x15ac80b5033849a 0x23c412188c8a06b) (w 0x12fc60248c99f46 0x2f43c5853d0202 0x15ac78050378ad6 0x40e62b0867a9e03)) (q (w 0x361281dc4e31619 0x1480d49c19382 0x35646ab8f06a07b 0x27cc33d503f84ea) (w 0x240e38daaa083 0x410e168857c9b57 0x1f6a679c1bd19e5 0x144c63147db8382))) (q (q (w 0x71c30750458916 0x2e2430744e989d2 0x33466f504789da 0x198e331890c99bf) (w 0x202a824c4ed1b55 0x1b044f5504b87a6 0x27ae3b08ecc8d83 0x35d24d1c0a91345)) (q (w 0x19844a2504d8386 0x14dc5c48a98928b 0x2232827cb6109f2 0x1984479505186be) (w 0xc5e18b809491e7 0x250a829c101020e 0x10dc48c50558cc2 0xbd41438a9aa0af)))))))) (q (q (q (q (q (q (q (w 0xee47774aa39546 0x2a8c2098df308c6 0x351c0058a450246 0x2c1c24f84bd0c0a) (w 0x98412a80d71aa2 0x96c6dd8a9f0c5e 0x2a8e82a86631502 0x97c462814f0f41)) (q (w 0x198c1308937044a 0x338c12d87771502 0x36ec317862d0c56 0xf6c540866320aa) (w 0x96c3bb8261126e 0x29123bbca810cc6 0x2a8c25186050062 0x198c3bb8d51160e))) (q (q (w 0x378a3bbcdbb20aa 0xc4c0058a791dde 0x1acc65e84bd15ce 0x3bac5838bb30d76) (w 0x1ddc2758b451826 0x36ec317862d153e 0x198c130825f04b6 0x318a3bbd0551502)) (q (w 0x175482a8dbb2076 0x1dde54087770cf6 0x1a042ed8b130cfd 0x1dde6dd8a810eee) (w 0x15041af8edb1b0d 0x98433e47a18eee 0x235254fc6631502 0x25e423683db086e)))) (q (q (q (w 0x1dcc58088951036 0x1dce1af87770a82 0x234c4ad8d251251 0x256c3d088e892f3) (w 0x10dc82847a191a6 0x32f603a82229547 0x22fc46a82410ee5 0x15044bc477391ca)) (q (w 0x25744af82250eee 0x25e64f68dc0917f 0x2a042b48567117d 0x36ea45fd0550eee) (w 0x25e63bb8a8112f2 0x1ddc54089ed1b75 0x415445f897899c7 0xa3471985e0917f))) (q (q (w 0x2c7c71389111226 0x223455f834106a6 0x23cc5998b31085a 0x18ac3188b211c62) (w 0x17943bb85410c26 0x2a0433182611b76 0x17547fb45e1965e 0x251448f85e10cfa)) (q (w 0x24dc13086611b76 0x25e45408663117e 0x198c45f893704c2 0x2afc45345e19502) (w 0x198c0e1821f043a 0x2a4c65e46619b76 0x19dc307850f09ee 0x70c3bb8a810cc2))))) (q (q (q (q (w 0x2572330cdbb0cc6 0x19843bb8a810ace 0xf6c3d0488d8bc2 0x24dc6a685690ee6) (w 0x183c29a8a811b4a 0x70c3308ce30eee 0x22343318dbb0bc2 0x158461145e192be)) (q (w 0x18bc3bb855b0ace 0x178482a8dbb1502 0x2a8c64289368bc3 0x38c42628b331662) (w 0x2514479848d1642 0x2c943bb8541165e 0x18c4315862f0c26 0x178412d85df0cfa))) (q (q (w 0x25e46dd8a810cc6 0x198c54085e104b6 0x17846098dba8bc3 0x2a0482a85670ab6) (w 0x3d6433146618eee 0x1dce54086610c5e 0xcc1c6833d2079 0x117c55882890016)) (q (w 0x19f454f8b49042e 0x70c0e78cb71982 0x352c3078a6d0fb6 0x36ec275862f0ee6) (w 0x198482a85670ad2 0x2a0433187770bc2 0x13ce28884f28bc3 0x2302330ce970e39)))) (q (q (q (w 0x238a331c2350456 0x38ba3b9c9310462 0x2fdc48c477788a2 0x237411389028f43) (w 0x8c446a488d91e2 0x65c2168846914f 0xf946b048478bc2 0x23761bd8108917f)) (q (w 0x275a3d0c7a11601 0x25b2478cd2f04aa 0x23ce2f08b6f0292 0x152c0548df90ce1) (w 0x91c46749118bc2 0x389a467d03311c6 0x1fa419948e386fa 0x2f6a3f4c5e1052e))) (q (q (w 0x244e2f0854b13b6 0x14447a085171149 0x24644f385ea8a2f 0x229e11588a6914b) (w 0x3d3a48fc3691c4d 0xfa480549458d7e 0x25e62ba868092db 0x276e2ba82710d01)) (q (w 0x24c447b822b120d 0xdcc19e49079f56 0x1784504820c94db 0x2a7e3678c389503) (w 0x24c2551c487199d 0x25e255fc8cf201a 0x9a4685497984ea 0x235c11e88ec965f)))))) (q (q (q (q (q (w 0x2f2a446c88d114e 0x404a453c5e10a96 0x62246bc44304a6 0x8dc4534b3187de) (w 0x2cce12a9012914f 0x37721f4c3e91fe1 0x2f2e23583410836 0x3dd25fbc17503f5)) (q (w 0x1a02504c5e11412 0x11ba642c57504be 0x17845ab4bcb9796 0x1a042bc88d296af) (w 0x83265ec2250482 0x1784108420d8bc2 0x16f62f085bc8423 0x19ba339c5e10ce5))) (q (q (w 0x1784107466f8bc2 0x84e2f08212841f 0x17fa4d6c5e11359 0x17842fe45ff8bc2) (w 0x17ee2f085fa8bfb 0x19aa338c5e10ce1 0x17842e0466b8bc2 0x170e2f085c28b83)) (q (w 0x18022dfc5e10b7d 0x178429646018bc2 0x14be2f0852e8a5b 0x14c2295c5e10a55) (w 0x17844e445318bc2 0x299e2f08a669393 0x25da532c5e114c9 0x178450849778bc2)))) (q (q (q (w 0x26262f089889423 0x2cf259dc5e11675 0x17845c04b3d8bc2 0x2ea62f08ba89703) (w 0x260a604c5e11811 0x17843ec49838bc2 0x22de2f088b68fb3 0x269a5cdc5e11735)) (q (w 0x17843bd49a78bc2 0x311e2f08c468ef7 0x2e8a61ec5e11879 0x178461f4ba38bc2) (w 0x2fd62f08bf4987f 0x321a24dc5e10935 0x17846404c878bc2 0x331e2f08cc69903))) (q (q (w 0x262a633c5e118cd 0x178468e498b8bc2 0x29562f08a54999f 0x2eaa4cac5e11329) (w 0x17844bf4bab8bc2 0x338e2f08dd292ff 0x28924eac5e113a9 0x17845a74a258bc2)) (q (w 0x23be2f088ee969f 0x236a456c5e11159 0x17844c248db8bc2 0x26be2f089ae930b) (w 0x1d1249fc5e1127d 0x178445c47458bc2 0x29762f08a5c9173 0x39725dac5e11769))))) (q (q (q (q (w 0x17847714d1d8bc2 0x24062f089009a4b 0x396250ac5e11429 0x17845d24d878bc2) (w 0x341e2f08d06974b 0x3db26ddc5e11ec5 0x17842f44dc18bc2 0x34162f08d048bd3)) (q (w 0x26ea6e9c5e11ef1 0x17843e049bb8bc2 0x30062f08c008f83 0x231a47ac5e111e9) (w 0x17846e748c78bc2 0x2e762f08b9c9b9f 0x409a45ac5e11169 0x17847f04df98bc2))) (q (q (w 0x28362f08a0c9cb3 0x3dd272ec5e11f1d 0x17844304edb8bc2 0x218642a89a68bc3) (w 0x151404e80a316e9 0x125c26b889f0a62 0xa640ca8116813b 0xf3c1e685eb0842)) (q (w 0x206c3ff8a4b08ce 0x17e404e883b1066 0x1dc43b784d7092e 0x2b34111409d8482) (w 0x35c7398ccb1712 0x9dc0a7809d1286 0xf4c1f389d711d2 0xa3439d88d3073e)))) (q (q (q (w 0x3a2c1a0836d12b6 0x23f44e286db0eb6 0x15cc040869715ce 0x253449b84a50bb6) (w 0x13c4f9863d0c8a 0x13c4af409d8c5e 0x1e0c3bf895d0bf3 0x1ce639c8b0c93af)) (q (w 0x243476981931501 0xf4c53c89db190a 0x23f448d873b052e 0x191404e875b129a) (w 0x1a5c2ed862f009e 0x299204ec6130632 0x3b4c48d80a5052e 0xdc413988d3121a))) (q (q (w 0x1e0449b838117d2 0xd04112809d12be 0x2b9c0408aeb139a 0x29e62b387710bb6) (w 0x64c56e88530bfd 0x2fa44a68225121a 0x2c1458988fd139a 0x133c2b386131a5e)) (q (w 0x2c3439a8970959b 0x1e0449b49718ace 0x2bac4f98acd12be 0x1dbc53c8bb712e2) (w 0x98448649718ace 0x23f465e809c94f3 0x176c02789370c8a 0x2b3615e828c813b))))))) (q (q (q (q (q (q (w 0x2b9c040809d0cf5 0x1ce4820409d8bb6 0xaa204ec09d13e6 0x1bec3b88bd50d06) (w 0x1ce6439894312be 0x138434b86a116fd 0x18240008b130c5a 0x20ac39c894d0b1a)) (q (w 0x1f3c43b8843103a 0x161c2a287d3090a 0x14c42e1852f099e 0x1dc42e785c9092e) (w 0x250c13a88d3014e 0x9cc474814b12e2 0x1e0449b8261121a 0x1516424809d12be))) (q (q (w 0x15142c6c4970cb5 0x1f2c3e68a4b106e 0x23a40a582110f92 0x9d446980a704e6) (w 0x98448689711286 0x2744af8781126e 0x1cd438c4545844a 0x1a0433f8b0d0a3a)) (q (w 0x1ddc14645458a8a 0x190a2e4c8e314a2 0x24dc2a288fd04da 0x27604e895f0f02) (w 0x15cc6978f211641 0x29c7d483c28a8b 0x15141128255121a 0x234c2a089711286)))) (q (q (q (w 0x135c35745458af2 0x2d9419c894d0596 0x170c1a785871236 0x206c568884908ce) (w 0x1dbc41d8833106a 0x119e4ad89430ee2 0x25c0548de11235 0x23a40a784670786)) (q (w 0xa3422f82b707de 0x106c39d83d30772 0x1af440787110db6 0x250c3b18767092e) (w 0x24dc120888f0a82 0x27cc39388fd009e 0x234c2b6857312e2 0x151459085d50af2))) (q (q (w 0x34fc48d4467813a 0x1a3c3458e9b051e 0xddc18e830f0e36 0x246a2a2c4970ee2) (w 0x173e1a083711b0e 0x8941308e7b1219 0x2c7c471828c8cb7 0x21cc2a285cf0cb6)) (q (w 0xf0c41d88351332 0x2742a089711286 0x119c4af8781126e 0x11fc4cc865a8a8b) (w 0x15141e185cf1076 0x2742a089711286 0x119c4af8781126e 0x11fc564828c8a8b))))) (q (q (q (q (w 0xdc41308b1f11c6 0x2a4053891b121a 0x1e0449b8545012e 0x15e4469846712be) (w 0x2764b88943013a 0x211a233c84d0b81 0x282c2e145458c3a 0xaf45b587208b9f)) (q (w 0x84266461d850e 0x3424427465b805a 0x1dde52682108e73 0x207619d802b0539) (w 0x20ae3e48a4b0bf9 0xcea421cc950e75 0x237a423c3391e36 0x327a43bc20d16e6))) (q (q (w 0x237e722844507ca 0x237c16d8bff1c89 0x25743be895f12e3 0x1ddc1e14a0b813a) (w 0x25744a18ec3014e 0x8423bbc90d11a6 0x1df44ae4ac9814e 0x2dce394895e95a3)) (q (w 0x2f561748ecd0d75 0x2f544af8ca31c21 0x257c6518b48992b 0x2741368261192a) (w 0x282c1b4836308ea 0x19c2505c09d15a2 0x174c4144ad193a6 0xb444774c958ba2)))) (q (q (q (w 0x178c1984ca389ae 0x34264b5820e997b 0x1a0269fc1911b0a 0x32644af4de18d2a) (w 0x142c3864e8b9252 0x153c42e888b0ce2 0x3b8e05b852e9d37 0x19c2045c6dd0115)) (q (w 0x23f278dc5430c2e 0x14ba790c95f086e 0xd7c4694f4f949a 0x3d8e08f82029eb3) (w 0x83a68ecd1d08dd 0xc345664f6d8322 0x3cf679e8210959b 0x21743394f75814a))) (q (q (w 0xa946c04f7992d2 0xcbc08880610036 0x1fb4108820f0662 0x1e526c0c3a71332) (w 0xcbc088801b00c2 0x25ec76d820f0662 0x35b2030c0b712d2 0x29243384d6d8db6)) (q (w 0x6b4128821c9f1f 0x3eae3b4895e9f53 0x184c20d86bd0ea2 0x3fc6275894c9fc3) (w 0x206c2378d8108d9 0x5bc087820c9b03 0x30c410e410f828a 0x2e3e5c78c1d1863)))))) (q (q (q (q (q (w 0xa141ea841d08d1 0xa5416682cf0f26 0x1fb4198832f0522 0xb1414644699036) (w 0x2fc05c800aa017 0x9345c788d2817f 0x92c474824511fa 0x40361128239121a)) (q (w 0x3efc7d784f11b51 0x3e742c950279f96 0x574591800a9f3b 0x234c806903382b6) (w 0x93448688e911fa 0x93611c824b048a 0x40364d389d10cd5 0x275c64983411429))) (q (q (w 0x40f446b9026a07b 0x32c124891b11d2 0x2c8c6e388d3012e 0x40f61268937044a) (w 0x3f447e788bf0519 0x7b456a828ca0a3 0x41440f6c45508a2 0x2fc005821f0046)) (q (w 0x234c1268937044a 0x40f456f88e90492 0x7ec07589d895ab 0x11447e8828ca0a3) (w 0x48410f905108aa 0x9244698ad50232 0x89481e8adf11d2 0x3eea56ac24d126e)))) (q (q (q (w 0x19aa0bcc38102f2 0x269c66f89d10a82 0x1bb43bf8aad12b6 0x335a556c8b11286) (w 0x1d5c55686c70b96 0x106c229895f0eb2 0x1bb44c188ab073e 0x2d5c2c48d5b0f06)) (q (w 0x246c3768783051a 0x324c1b7837506f6 0x186c494817912ba 0x62c0df806b1f8e) (w 0x2e455d821f129a 0x90c47488d315be 0x89456a88fd047e 0x311205cc24d126e))) (q (q (w 0x5d409b80ff1fae 0x14509417382e6 0xdec49c818882eb 0x3fc102896106ea) (w 0x250a07fc1730202 0x357414641799fa6 0x23f4046837b0d8f 0x284c4fc84789427)) (q (w 0x8c0f680ff011a 0x4840ba800b0052 0x23f446988e9126e 0x5d617f8a8681ff) (w 0x7b60118c910311 0x1d6402f801902e9 0x84c20184050bfe 0x26643cf89df1442))))) (q (q (q (q (w 0x2f14434885d10be 0x25340d086190cd6 0x4942a085c50c1a 0x11c00581070312) (w 0x3efc150877f03da 0x11640fc828d12be 0x24a420d845103e6 0x2240a18fe708f2)) (q (w 0x6604689f9011e 0x3e40bace830519 0x234047801906f6 0x3e5200cc8fd121a) (w 0x1154228828d06f6 0x23f400c817303f6 0x7f44b081888033 0x253443f894482e7))) (q (q (w 0x1adc307893f12b6 0x29bc48d89431f0a 0x2f4039807512ba 0x294c0058e550176) (w 0x4240b981190272 0x250a05dc95f0052 0x14a424781738a72 0x288c42489a70b82)) (q (w 0x197c10984cf0f96 0x18344a686190342 0x2c0c481250b8a 0x1a407681f303f2) (w 0x257c023877f0176 0x114422c8fbd051a 0x50c7f384791252 0x2ee4fc8029012e)))) (q (q (q (w 0xdec146813719f1 0x3f5a05dc0bb01d6 0x2ec046845517ee 0x234c47e80ff0032) (w 0x8cc11b822d11d2 0x24dc11280b9121a 0x5e44a64019849a 0x1234655895d0abe)) (q (w 0x263c72a895f1f7e 0x42422c85c50982 0xfa40238479030e 0x4e409b828d06f6) (w 0x216205ccbbb13f2 0x2e40bf81fb008e 0xa3205ccbbb13f2 0x4dc0f980bb9f66))) (q (q (w 0x3fec14640eb93f2 0x3ac0bf804701f2 0x23f45dd89f90172 0x243411b822d11a6) (w 0x93449b8225043a 0x11c36340b98032 0x2ea075c9f902fe 0x27e407581e9026e)) (q (w 0x3e8414640bb9776 0x234c05d88fc81d7 0x24dc1128237045a 0x2ee05c8019049a) (w 0x17143bf86192019 0xfb45cc818712be 0x246c4a18fe30df2 0x3f2c06880d30042)))))))))) (q (q (q (q (q (q (w 0x6bc5c7800b129a 0x88403881a9035a 0x3fe1ba8c9281db 0x60c4ae85c51161) (w 0x186c07f89f91f76 0x46c0de894d1f96 0x31c05f89430376 0x3b447e824311a6)) (q (w 0x2e405d890d0442 0x641268937044a 0x6a405f82208173 0x243446988fd043a) (w 0x23a41198249047e 0x6611280190172 0x34ba05ccc450901 0x1f6205dc67d12f2))) (q (q (w 0x395c7b540ed9332 0x2c3405d40ff9f7e 0x644aa822517ca 0x6432189548177) (w 0x247c146411b844a 0x8940bcca19117e 0x2ec469822f121a 0x1adc4ad41e991d2)) (q (w 0x115440182ef03db 0x4fc4948e010836 0x2f8c0c581a9035a 0x143c28c851b0bc6) (w 0x22fc58685d51a1e 0x243400c8955044a 0x46c4b088e9045e 0x234c0f4891b06a6)))) (q (q (q (w 0xdf434a411b8176 0x46c2e4895c827f 0x1a14297411b844a 0xd4c2f18331120a) (w 0x7a64a186eb11a6 0x222c0f481791235 0x1f644c188390fda 0x8bc4868225134e)) (q (w 0x1df43188f6b11a6 0x644aa864512be 0x15844ae89430dd6 0x1a0469788f10a82) (w 0x8bc486811b0cfa 0x255411280bb11a6 0x256a05dc8e90032 0x222c45587a1179e))) (q (q (w 0x15044a186eb1306 0x1d2c37d89f50ade 0x19f4315873f0c26 0x8ec4698e31044a) (w 0x255447480bb11fa 0x255471885d50032 0x23f411d88d30032 0x376208dc8e90176)) (q (w 0x13246ba809511ba 0x2c0c0e18abb0c5a 0x234c7df8f6b1f12 0x243447488fd0476) (w 0x19fc34080bb2012 0x5e6112801912aa 0x383c5ba81950bfd 0x17042df84910932))))) (q (q (q (q (w 0x53c4d3884d10aa 0x2c3427d862d129a 0x19fc2e2861302f2 0x8943a5811b0d02) (w 0x23a447e801912aa 0x46e4a186eb0176 0x644aa82251a01 0x644aa82251ea6)) (q (w 0x2ec47e823b11a6 0x46e08d895f11d2 0x8943be8f5712bd 0x40fa0bcc01912aa) (w 0x25540bc811b018e 0x234c804890d0032 0x23a405d88fd0476 0xa3418d80528237))) (q (q (w 0x30d458f8681027e 0x25741c085791e6e 0x8ec48688d30236 0x23a405d88fd2012) (w 0x14e00c8955044a 0x1fb405dcf270661 0x1be43ec89851a0e 0x1a0208dc9430bc6)) (q (w 0x2554112813f8bbe 0x39aa0cac0530032 0xfb40aec18302ba 0x23f4114890d1d7a) (w 0x175c33e8d2f0b6a 0x6542bc8b2111a6 0x644aa82251cda 0x7ac0c0419580a6)))) (q (q (q (w 0xfb402941eb8cfa 0x7e61128b2903e7 0x572116c1bf1a45 0x3af452b8a5301f6) (w 0x56c2ef867d0d02 0x7e44fc847d0902 0x89400c895500a6 0x3af40798a5681f7)) (q (w 0x3c2079c67d0d02 0xa341df817f0042 0xafc52c817e81e3 0x17742eb80f10512) (w 0x3ec4e1821d01e6 0x7e44fc848108fa 0x14c00c8955044a 0x3ee2ef8ebc81e7))) (q (q (w 0x57600c895500a6 0x4b4165807d0015 0x1bb42c881cd1a0e 0x3c94020891b0c5a) (w 0x175c4698dd501e2 0x8a43be8b770bba 0x3efc0c1817f0322 0xefc49488fd12be)) (q (w 0x376422884530766 0x106c18a815d051a 0x1194112848108fa 0x2574029801912aa) (w 0xfb4079890d032a 0x1d4c5bb407d80a6 0x25c05b89431e0e 0x288c3cf82131f6e)))))) (q (q (q (q (q (w 0x269c3ec895f0322 0x1bb422989291f7e 0xdec48d828d1bb2 0x8a44698dd502f2) (w 0x2574029846511fa 0x50c079890d032a 0x120423e831500fa 0x89400c895503e6)) (q (w 0x357407d828c80fb 0x120423e831500fa 0x644aa822503e6 0x276c469405380a6) (w 0x27cc47e85dd0482 0x24dc00c89550c8a 0x133c608407d80a6 0x125c41c895b0a56))) (q (q (w 0x250c37589a71172 0x1e044e585410ac2 0x3dac11a890d12be 0x25741af807d0c62) (w 0x90447e8d2f1cda 0x24dc00c8955044a 0x2e3a078c8d300a6 0x1af435b40f3a066)) (q (w 0x260c4558d2102bb 0x3dac452892912b6 0x62c03b81bf129a 0x25544708abb19ca) (w 0x10dc3c086130032 0x89407880f311fa 0x14c49b807d12be 0x11a43ec40f38dd6)))) (q (q (q (w 0x246c4948fcb06a2 0x42c0dd81bd012e 0x2c110821d171a 0x1e0437580f315be) (w 0x257c11280f1183a 0x1f6029893700fa 0x2b7c035817b1e0d 0x31c2b4821f0442)) (q (w 0x2554112807d1286 0x23f2035c0f10032 0x2434115807d9dda 0x24dc00c895500d6) (w 0x4fa035c0f100a6 0x3c4035895d0af2 0x1ae00c8955044a 0x3a7a078ca211735))) (q (q (w 0x5f408440f38012 0x19f209fc08f03fa 0x255403582250bbe 0x49405f406b8032) (w 0x5ee719800a82f3 0x89431f8e310c85 0x91c469801912aa 0x1ac474823d11fa)) (q (w 0x8947a88053126e 0x234c00c895517ca 0x23a411e88fd048e 0x14e029893700d6) (w 0x19cc42e88b317ad 0x250c2ea89550a92 0x3ebc44784eb12ba 0x14c55e8e57099e))))) (q (q (q (q (w 0x16bc244876f0b8a 0x3f2a035c5a501fe 0x16bc035817d981e 0x24a035c5a501fe) (w 0x1b3c7b5419584a2 0x1ac4663860f12ba 0x7363ba80530d7a 0x250c2f18fe311dd)) (q (w 0x3dac30784eb099e 0x246c1a781cd0ed2 0x94416582e911a6 0x2ccc809841512aa) (w 0x73646b8937035a 0x9447d48179043d 0xba45654179835a 0xd3c04b891b03e7))) (q (q (w 0x206c459846d0a5a 0x3f8c339886910ba 0x234c4a187750ede 0x2ddc12a8be283f3) (w 0x5e468a81f912aa 0x183c27584cf09ce 0x113c14680ff1ed6 0x14c0e6841b088e)) (q (w 0x235c49b81ad0b8a 0x8f6686841283f3 0x3d947be844f203e 0x7e60d6806b03f2) (w 0x73418987691ec9 0x6b40fc844b082a 0x6540ff41cd8b8a 0x36d469541958406)))) (q (q (q (w 0x164c0928b0b12aa 0x407c4a18b2d12ba 0x13ac26784e7131e 0x3efc7d78da9035e) (w 0x171402981cd1f96 0x125c5c841cd80d6 0x250c596895d0a92 0x3f2c7d784eb09ce)) (q (w 0x1dd43b785c500a6 0x324447441f9899e 0x14c4a685e9047f 0x73448687750ede) (w 0x395c0dc823c849b 0x1b543b4423d889e 0x8f47be824d05df 0x255403581f9089e))) (q (q (w 0x246c7f2895c83f3 0x133c20c82e90e32 0x9343588418849b 0x4ac2468943098e) (w 0x164c30384e709d6 0x3fc7df8f651ed6 0x1714029895503f2 0x1ac4c781cd121a)) (q (w 0x250c053858c83f3 0x3df2126c8d30b8a 0x93458684e51e1e 0x19fc135826711d2) (w 0x734486805303f2 0xe6c06b131e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(9,1188999232510689289),(12,794657),(15,127242025229758921382625287),(37,62871559003804801206173836),(39,16980517057),(41,33),(48,1022662089173419209877887385631),(51,128451098641342737766514699),(53,990911229328597115),(54,606657118029074885454175879307),(62,123705326968860),(63,15717511525130361974661126),(64,132506990543049),(69,72845898136035275971076235),(78,16175079553),(92,7121271973750913630353),(93,747749031365354599011531972622),(95,87420973490319),(108,6420237140058287759494),(117,455616342465303220894911594641),(118,157788509519982),(120,209465556025454),(121,96768768565387),(125,123708011520153),(127,1135028066470568059),(135,708186330525489717430808944659),(139,2140056527770289782790),(141,4178532943773685800322839890747418),(158,1139543212782157992),(159,36558171682014199202284711022618157201),(160,134700644655253),(163,15089576277628300697615),(174,129206173646957),(176,10604445847),(178,1657386792527863881),(185,114362766901326),(186,61661563237000152861581448),(188,950362336383967377),(189,792729751819272330),(190,9335151500567021592699),(202,4462635249165255846428144173219978),(206,1751932692720738310),(207,1824007878944710662),(209,1824007880823758854),(211,27202970957311885690724358),(230,990911228657508475),(231,123709286916303),(233,981886983952621703),(244,7464753769371557438087814783303727),(245,557138306314228841378277933192),(246,129755929460842),(249,1058448728514699406),(262,1288047087694594070),(263,1288047087694594062),(264,1288047087694561294),(265,1288046537603203086),(269,716158662683549838),(278,1058448728715944075),(286,9335043413625806479517),(287,14564294680),(322,222104838832168),(339,106115422724249),(340,108816532138537039744794694),(344,25390246441296929262764041),(353,109413823348873),(355,70427603630808318149271692),(362,17531121683048928624328710),(375,1139539913106628796),(395,918831641232777354),(404,3288653839),(411,788223404620783751),(452,1080969475564880016),(453,6288294749438710360690653873356822),(460,1139516821147631786),(462,12987516701834195173408),(466,940873120095352185220413956147),(468,386576056749472643801173466243810168381466),(469,940931148534693687421135396896),(471,7707632599821125173400819768852552),(481,183623811194894),(497,1013416031648391321),(563,235851150311446),(568,1139544861982597307),(578,220457719136328),(589,1504246261308596231),(597,108816532138537039744532518),(613,139102986313901),(623,32039412254177976394006534),(628,990912328303599755),(631,129206509232267),(633,1053963823470985419),(651,1085496717645291693),(655,36874451373270504814387225),(661,12322920481182758551622),(662,12322920481182758551566),(663,12322920481182758518798),(664,12322920480632667160590),(674,4612095886679368613917),(702,11585037196439035658266),(704,1080987069898670224),(705,1008923428546789520),(716,37480131907820815689252892),(723,8634062628074497917066),(728,8301994203254759858316),(734,188022394601542),(735,188022394601494),(736,188022394503190),(737,188021991850006),(743,157785422086166),(752,542278793643060787966204182550),(753,113259361722383),(756,38689684948263543473692697),(757,12765628834750780792858),(762,85768417288283),(764,16174817404),(765,12765561280206010400794),(766,12765696388745191374874),(767,12765696388745191309338),(768,12765696388194831515674),(773,8117553796212875042955),(782,623994626214584623076549796009),(783,1837537373954220104),(786,1837521980522823709),(788,37480131907821365445066780),(796,121510733349021),(801,123709018079389),(805,41875225666782005104206695762565955729),(809,38689205305889981880049678),(810,188022998581273),(811,279803768724178316658479456278),(812,316941969902744220258676195350),(813,8560262142083443318919),(814,16912572539),(816,72846414644858892733243558),(817,702640711069343775),(818,38690127589032329954451478),(821,12987084341976316444752),(822,981870484633411611),(823,12987084341976316444704),(824,12987084341976316379168),(825,12987084341976047943712),(840,12322934001327489499150),(842,1085489020795486384),(860,129758144053323),(864,279807396055062016701030105128),(873,8892389092256384262289),(881,1135039612953428137),(918,16443482301),(924,188570002571286),(927,14630756475),(930,4722848401019082522671),(932,14352125403326904483898),(937,1058459725644046478),(950,626471413208890032881357258924),(953,8265006119719660691487),(955,8855364983774905630742),(956,139104597278893),(957,233105056022638),(964,213856219643910),(965,113813010628742),(966,216055242899462),(967,213308745809960),(968,2140056527771430879250),(969,222652312666118),(970,224851335921670),(971,224853617901608),(972,3449143),(973,3023169),(974,10588926520659726876686),(975,3547451),(976,7708226831593123118503808989888592),(977,218256548134952),(979,3350793),(980,37478951172067865624117276),(982,3318029),(983,3481873),(984,3514641),(985,3547409),(987,3318037),(989,3449113),(990,3514649),(991,3547417),(992,272361015070861788942319140878),(993,3416349),(994,3514653),(995,3023135),(999,213310893555784),(1000,316945898764093022413072318489),(1001,216059672625224),(1002,14905527725538191032378),(1003,15053101678127867445306),(1004,237503102533742),(1005,990912328437588107),(1006,3186987),(1009,3350827),(1010,2629935),(1011,702645114417979425),(1012,4722915982500478402574),(1014,3547439),(1018,990912325216264334),(1020,1099005866118938777),(1021,231450956054550),(1023,3547447),(1024,3383611),(1025,32340979549718945017839630),(1026,70729023428980979902242951),(1028,87421509361679),(1029,134154915610729),(1031,130307833077937),(1037,3547457),(1038,792729753094520999),(1039,3099395317538511470598),(1040,138554237477069),(1041,3318091),(1042,222656742391880),(1043,157232310509594),(1044,224306009833544),(1045,10588980588047464284186),(1046,27808651491856696322809878),(1048,3023183),(1051,3481935),(1052,3514703),(1056,3187027),(1057,9003096604688644841656),(1058,2810177),(1059,128104917229738),(1060,3449175),(1062,3514711),(1064,2842945),(1065,2842911),(1066,3514715),(1069,38689205292378633242099729),(1072,190773858353262),(1074,34156139369260889183739936),(1075,4612181467718820233248),(1077,436887648842498073),(1080,3383655),(1081,3449191),(1082,3481959),(1083,86445058993852977741291542),(1086,986391134678106271),(1087,3481963),(1088,200662080110598),(1092,4722915982503230095391),(1094,864778000343957537),(1095,1139544862318485724),(1096,37782990583552574813896735),(1101,224308224491572),(1102,954861537494999186),(1103,1504261105521393743),(1104,11585118278274758623261),(1105,96718788228419618752167965),(1107,316945899096179477577526927377),(1108,1053937981860438171),(1110,38690238463189494574973020),(1111,1053958323832209555),(1113,3383631),(1114,316949526353132057545364733969),(1115,230906032767086),(1116,563012083009585200),(1117,2596428236965737206653307278721056),(1118,11806492703663296086033),(1119,106115020087453),(1121,711654513233231905),(1122,1080959577744744497),(1123,708167595791243854139286085654),(1124,864776900026572833),(1125,927828394320977935),(1126,106115557032093),(1127,1008889889078911009),(1131,106115422740637),(1132,12322906976431257542726),(1133,3772919421276119182098041921724448),(1135,1139516821147615402),(1137,132504104542368),(1141,264946673646399610962649014289),(1143,24181431311148993462222862),(1145,38688024574631287741169689),(1146,86446239585456102966550550),(1148,128653330341916),(1151,9298167934925336166493),(1152,38690127728644469165473830),(1155,1008911880251736097),(1156,128653464559646),(1159,12322934001327489499206),(1160,2596420805395902280315101662937105),(1161,316941969902739716659048824849),(1162,8264925050529462878257),(1163,128654538301486),(1164,14020088508102268911676),(1166,7084400972808057208860),(1170,128655343607866),(1173,3121505),(1174,6125797789633259066302055118618662),(1177,128655746261056),(1180,869296444452176025),(1181,1085495067438227601),(1182,36876296218827307939725343),(1183,1909594969066029115),(1184,16107815023),(1188,128657491091546),(1191,846779545021571211),(1192,96718788228420167904002065),(1193,67707557569739948162424879),(1195,9298172442926029996188),(1196,16108044399),(1200,14832836817),(1201,113813011112078),(1202,16107552879),(1203,91277957880799342247534609),(1204,3383583),(1205,2629919),(1206,869290946692645017),(1207,170428060811295),(1208,1139516821147615407),(1209,932357836364963985),(1210,15975456864322661515296),(1211,316932297167877614730114940942),(1212,1013428676904624273),(1213,3383599),(1214,12986944725439260139551),(1215,4501501003274817765401),(1216,170428060712991),(1217,227057742069870),(1218,38690127728651067040612378),(1219,120410483581133),(1220,38690127728671410220630048),(1221,38690127728671409952129056),(1222,1058466873409683663),(1224,977397681265098894),(1225,932356185352691847),(1226,563012083009781840),(1227,116562259992721),(1228,3547423),(1229,37480722275694266527842348),(1230,111526358554691710335696904),(1231,1058448728514674830),(1232,1360147563827028010),(1233,37783101309046414865981457),(1234,11806425149669892284448),(1235,235304079278190),(1236,2482463),(1237,932333094467477639),(1238,12987016787981636935697),(1239,1288061931101593625),(1240,10551947470165694996494),(1241,86441775180659589822799886),(1242,11142315338119512449038),(1243,1008911880251637793),(1244,1013406134097330321),(1245,272361317486802147735217848334),(1246,1288082821822488590),(1247,139104596893867),(1248,21270122547480640641578286275180576785),(1249,1013416029701980302),(1250,1139543212648366288),(1251,1013430877135569050),(1252,316932297315451567319791353870),(1253,1013424278857834649),(1254,1085491219751624864),(1255,932341340871843994),(1256,3514721),(1257,13023977812529401692192),(1258,29319845686888028321480733),(1259,12953067617),(1260,869298093987979409),(1261,1013428676904296593),(1262,21270183535849124402519964961644871712),(1263,3383643),(1264,9335137988668561154249),(1265,3416379),(1266,2580767),(1267,3121499),(1268,76169447916704787734986908),(1269,5132036480103689115966896130474140),(1270,1013431426891784399),(1271,1139534415280070816),(1272,1139534414675706009),(1273,139103322218696),(1274,9298240007366338158752),(1275,1139531664957218976),(1276,106115288629401),(1277,1139531116141191322),(1278,1139534415481012378),(1279,3481903),(1280,2596420795723314992150918394544142),(1281,3383607),(1282,3578961115064979210271),(1283,38688024520591390814707734),(1284,23878351184415257025306646),(1285,8301904130713463300225),(1286,3246942226541063651350),(1287,3383639),(1288,2066260533831104905230),(1290,576527825734328334),(1291,33248707035698430397202502),(1292,869290946961080477),(1293,1139516820342284448),(1294,139103053766856),(1295,2892119),(1296,3416445),(1297,3514655),(1298,38690127728671410220564512),(1299,932333094467485835),(1300,869293696008708264),(1301,932341891634380959),(1302,788217906391629963),(1303,986376289995923603),(1304,842261101920067731),(1305,106114953126063),(1306,1139516821147631770),(1307,2892079),(1308,13023896738389387689998),(1309,986391133402873998),(1310,1058448728581857446),(1311,70729687633364822512582806),(1312,842269348257251467),(1313,1062978718233223343),(1314,932341340804694166),(1315,1085473625686343855),(1316,2892111),(1317,3416411),(1318,2744607),(1319,33248411874256060661579793),(1320,1085473624679514269),(1322,38689684925745548155641885),(1325,720663361889624199),(1326,38690127728653815886774304),(1327,102265050898493),(1328,842269899086766219),(1329,932347939015483531),(1330,272361317486784133336708333582),(1331,38690127728635671998545934),(1332,17833574498879822037737478),(1333,3481969),(1334,1085463728604979342),(1335,1135039063399211180),(1336,1080987070167130256),(1337,94905289007684416478355482),(1338,96718788228417968880746513),(1339,716158662750707862),(1340,123708011454494),(1341,103366643761203),(1342,129756332163184),(1343,102816753819802),(1344,2066206490635576492054),(1345,15200693613227128848416),(1346,8633918497494601515146),(1347,2176945508470663233542),(1348,1918659564040838266886),(1349,8892375592454631850127),(1350,55616823422433217888854151),(1351,57128423450335020332531856),(1352,2596420795723314992150918662979598),(1353,10201784459),(1354,869282149794267278),(1355,986394431937814670),(1356,716157013348958347),(1357,13356040359),(1358,936862532081139847),(1359,1139543212648112304),(1360,842272097774551186),(1361,1008927827197239452),(1362,1085466478122492076),(1363,76170591763467142023053466),(1364,990912328639144095),(1365,132505379938511),(1367,15771852939),(1368,1058466322848465038),(1369,15771754635),(1370,139104396075178),(1371,1058448728581857422),(1372,11142603614679313285167),(1373,986376289995858059),(1375,1008911879848984609),(1376,37176867300126196687437846),(1377,990912328639144083),(1378,139104060407989),(1379,1139531663749259406),(1380,10551893412126692392977),(1381,96218677321870),(1382,101716906614955),(1383,896305464738883709021490470959),(1384,316941969902744238402564390944),(1385,16443400338),(1387,1085481323139809415),(1388,554660311611782603133963960472),(1389,16443138194),(1390,1288079523354763293),(1391,87421443301514),(1392,788222854663643278),(1393,139102986403949),(1394,139102985756733),(1395,132506252288176),(1396,1013416029702013078),(1397,1085491220020134095),(1398,932332543839166602),(1399,96217938935951),(1400,9298240007368082956458),(1401,1139544860908855483),(1402,139102986608828),(1403,1139531666299560123),(1404,111229919958444332773392464),(1405,7416487435123968778406),(1406,932336942758183047),(1407,8080624275417260540046),(1408,13577366650333239574576),(1410,121510599155912),(1411,936862535503962271),(1412,134704738697416),(1413,1013430876397363357),(1414,15101272268),(1415,995414828620832910),(1416,990912326558498963),(1417,123709890977992),(1418,1058442130840871051),(1419,128452869835063674763034666),(1420,9335151511563212128460),(1421,4807354490248677177798248702009358),(1422,932356186829086879),(1423,106115020226720),(1424,132506252378321),(1425,87421711687819),(1426,123709555318944),(1427,1013416029701955726),(1429,123709823721632),(1430,1139543212648243404),(1431,869298093920854161),(1432,7969754636150751002760),(1434,1425447),(1435,9039899997201130422428),(1436,954875282531164297),(1437,29319845722916825407553568),(1438,12987016787981636993041),(1439,986376289995956366),(1440,1139539913039519898),(1441,1013412731167121555),(1442,1058466322915647686),(1443,12987061823978179133465),(1444,1139544861244612796),(1445,14020088509750865256508),(1446,120410617782426),(1447,1288046537804562457),(1448,1288047087694594073),(1449,34155069322960886986653713),(1450,1013430876196315281),(1451,38690127728668661374402586),(1452,4722848418613416312911),(1453,4612181467718820184138),(1454,27506161805062804009533446),(1455,10588980570453130428442),(1456,8634058125577939419334),(1457,96718788444595699669393440),(1458,8634067138824709456076),(1459,11806479192865420607517),(1460,8855450584058294812829),(1461,1135037413930541228),(1462,986391685037965471),(1463,11806492703664571146265),(1464,4722803375469108658198),(1465,16443154556),(1466,3357681261970483920902),(1467,123709622419609),(1468,104576031414278396255133725),(1469,6369414464686187078001509626396716),(1470,134702725243050),(1471,9298244509318241714380),(1472,10551803340134145040406),(1473,1842040971433844776),(1474,131953878491194),(1475,12765709902292852490266),(1476,114363102093451),(1477,139103993290957),(1478,788217356233130129),(1481,13577312604388730871887),(1482,396355252263313434),(1483,869295894494912657),(1484,1139516820946149533),(1485,228707009511534),(1486,316950433490421310812246507549),(1487,1139534414675976345),(1488,436893149018202137),(1489,38690127728650516680753178),(1490,4612122915974116999197),(1491,87421510336545),(1492,4722915982501082447894),(1493,36876296218842153225822233),(1494,114363102478471),(1495,896304297448423559),(1496,7637861861061993545863),(1497,1085491219147604103),(1498,316945899096174974526648746013),(1499,114363102478536),(1500,111225344855148633803726895),(1501,106114483200145),(1502,130307229155533),(1503,1058469621718966472),(1504,129207717552333),(1505,12765561280205473407007),(1507,123709354016928),(1508,1013428677173059743),(1509,792338148881836467957459779616),(1510,279807093454708262015361998880),(1511,1062978719307120844),(1512,869297544366366874),(1513,869297544366383261),(1514,71032435529555147406688412),(1515,1504264404458922058),(1516,95207631224151948569313340),(1517,10551893412126692425745),(1518,11806492703663765848089),(1519,86745150432799751211188272),(1520,23878056036510077672480790),(1522,123708816728209),(1523,1053937981860438159),(1524,1013428677374386335),(1525,124524082079556089233539101),(1526,981886983818403975),(1527,1288079523287638041),(1528,34155069322960336895287313),(1529,1139540462862344379),(1530,38690127728635671998578710),(1532,15975456864322930016288),(1533,106115489857593),(1534,106115288694956),(1535,12953526444),(1536,100949364658410351719751694),(1537,132505111232621),(1538,936862535571275915),(1539,8634058125577939419336),(1540,316946806196426601916638249030),(1541,15772237933),(1542,1139531116543705242),(1543,1139544860908806301),(1544,1135039063265091786),(1545,9298240006267497734348),(1546,12987016787981905813536),(1547,792729753094414482),(1548,33853944816845430664527916),(1549,8670960626971927077021),(1550,87421443252359),(1551,1058466873409667279),(1552,1085473625619144864),(1553,9335133493865228107976),(1554,120960977551387),(1555,1139540462795325640),(1556,120960976576587),(1557,1139543212648267957),(1558,139103053611165),(1559,11806353092076122865689),(1560,5903674262249538666630),(1561,33853944816841031007174696),(1562,1085473625686147217),(1563,132506990485703),(1564,132506990485680),(1565,1085495067505336465),(1566,1012735901500022914025269682194),(1567,12619095212575314051142),(1568,1067466375008968842),(1569,116009685147786),(1571,6775141881294957427093696311558214),(1572,1139543212648112327),(1573,1058466873409495179),(1574,76473192009122789901680778),(1575,1139516821147566234),(1576,1053953924913266859),(1577,12685041810),(1578,842271548018737298),(1579,102815746965650),(1580,139102919286941),(1581,1139543212648243401),(1582,15200693613226860347424),(1583,846779546028187787),(1584,1058449279075721355),(1585,120960977633482),(1586,1085491220019675289),(1587,4612181450124486377504),(1588,1053958875198742702),(1589,9298240006266491060411),(1590,1058452027854921882),(1591,120960977158219),(1592,130304208887976),(1593,8634067138824843673804),(1594,9335137998014477091020),(1595,534854176828936409132123234440),(1596,526967339380736040),(1597,11806767489217102094368),(1598,1085473625417687185),(1599,32038452888361113923944458),(1600,55497500151547131636335862188595544134),(1601,1139543212648169673),(1602,1013428676904345745),(1603,37782916796570231252451357),(1604,87971601793039),(1605,1139544862318362829),(1606,132506923425997),(1607,1085484072388919469),(1608,14564294809),(1609,106114684551321),(1610,1837521980254421017),(1611,96718788498638895130804256),(1612,11806479192865622065184),(1613,1139539913106481325),(1614,139102986395829),(1615,103366643843242),(1616,1139539913106366621),(1617,264946674421302480245042307086),(1618,7084346957107501006992),(1619,9335137998015416770772),(1620,309514329630174497402702397472),(1621,986403230916870298),(1622,1139544862318100653),(1623,869297544769175725),(1624,932332544577454225),(1625,1135039063265075407),(1626,119310971953354),(1627,1058466323519676623),(1628,120960977592525),(1629,1062978718904475848),(1630,91281500088041693728071718),(1631,113809252556943),(1632,1103511116020621519),(1633,127557845844085),(1634,7969894269181756645524),(1635,279807698323468961896357691409),(1636,986399382491603098),(1637,114363102224523),(1638,8855301948225745174700),(1639,4612122915974116933661),(1640,1842034374364004401),(1641,4868293345967603203088656224075916),(1642,114363101986891),(1643,526967340991578164),(1644,37781330205425513064038426),(1645,114363102478351),(1646,1080992017566744744),(1648,9298244509316631068873),(1649,316945899464992750864917856285),(1651,1288079525166710815),(1652,9298244509318241714379),(1653,869298093987979421),(1654,9335137998014477091017),(1655,7707632599821125195929263467536444),(1656,34156139369260888915304480),(1657,990912328840241299),(1658,130306356682952),(1659,936862535436583047),(1661,1139531664957210792),(1662,106115489988780),(1663,139103322218713),(1664,139103322112160),(1665,1139544861915709645),(1666,2066260533831104929806),(1667,38690127728651067040546842),(1668,1445673074652561422),(1669,869298093920878737),(1670,14228807859),(1671,123709622460623),(1672,9335137992516986142927),(1673,9335151511563211866289),(1675,106115557187769),(1676,32038674276311596202786826),(1677,11142603596533210669070),(1678,344396994778318907513279720470551418241056),(1679,1058448728716075162),(1680,114852675792881974466011165),(1682,37782879903088682849394720),(1683,309514329703889412803088572422),(1684,1747432393037717551),(1685,34155733468823776722681870),(1686,8670902062582504743057),(1687,123709890822301),(1688,1013428677374443677),(1689,96718788228419618550841369),(1690,1819489987075645487),(1691,986403780672577695),(1692,851283146058317978),(1693,8892398110452433166478),(1694,1139531114798727325),(1695,2596309379305947784580073947013134),(1696,1139540462862295197),(1697,1058449279075868826),(1698,932356186829086859),(1699,96218677100678),(1700,139102986346675),(1701,120960977551507),(1702,1013412731167154318),(1703,120411087610010),(1704,936862535235526815),(1705,70730204160228680669446282),(1706,1058465773025312906),(1707,121510599188622),(1708,1013430876330533009),(1710,106115020071065),(1711,76472675500278829288685715),(1712,869295895300268189),(1713,932341891634348177),(1714,1139516820207960209),(1715,15637733510),(1716,869295894964723857),(1717,103366643761299),(1718,1139543210836074669),(1719,544755278406032920444406988938),(1720,10551947455322220896270),(1721,1139531116342476954),(1722,846779545021571226),(1723,2596450506284257890817661898850330),(1724,9298023808193931870364),(1725,98416425255046),(1726,103366643605651),(1727,70730204160225930347012234),(1728,8782600304279088683250041313550350),(1729,102816082509963),(1730,96718788228419618215272465),(1731,360331404120547342),(1732,72845455238512378637303944),(1733,869297543829471378),(1734,594269556464551942327150837904),(1735,986402131404865678),(1736,129207314800810),(1737,164380478373928),(1738,72543814313632103021019278),(1739,1013423729102020743),(1740,11806425149669288181785),(1741,2596420795723314992150918663028768),(1742,1085473625619234989),(1743,176475374764070),(1744,131947905556497),(1745,1085486821436653744),(1746,1013416029702013070),(1747,986404327542382734),(1748,1139531115805270173),(1749,120410080764043),(1750,120410080493661),(1751,14832787602),(1752,1049453076279795854),(1753,1824026575072108616),(1754,87421510402063),(1755,1414199006430928938),(1756,8302030243050049241230),(1757,38688024574639534078345233),(1758,139103322103968),(1759,123709823770784),(1760,316949526242514630302677254161),(1761,1612349146718060591),(1762,15637995654),(1763,720663362090942603),(1764,15772262570),(1765,66800641758581733673123996),(1766,132506990534857),(1767,106390195055573522660458525),(1768,132506923147434),(1769,36876406957838545352777760),(1770,97318523633680),(1771,788217906391621767),(1772,106115557187752),(1773,846779545692659851),(1774,846779546095444138),(1775,846779546095444141),(1776,8892344074954157195424),(1777,986399381686542483),(1778,1135039063264731306),(1779,102816753819818),(1780,101716571013289),(1781,1139513522142945450),(1782,101716906573977),(1783,139103992914090),(1784,139103992930477),(1785,842269349196808334),(1786,579412160262253579036209176718),(1787,1085495068646342832),(1788,188030313496598),(1789,1139543212648366256),(1790,12416508038),(1791,109414096011096783904923722),(1793,8634062630277010899082),(1794,986391685037899935),(1795,846779546699251858),(1796,510085402036187522577743298694),(1797,139100637470891),(1798,435806883542358030672054009992),(1799,3357681263619953197062),(1800,9335151511563211866284),(1801,76473413397078220452782240),(1802,6899802946928725049478),(1803,6604655041749909061766),(1804,833262699832221838),(1805,8670951612624504479882),(1806,71031291772860937777856650),(1807,129206173786287),(1808,8670811983991209574535),(1809,1139531664957333664),(1810,38689205310393584124633110),(1811,106114684625056),(1812,1058456975657263213),(1813,76471679376107095511482511),(1814,869293695941574816),(1815,106115490029728),(1816,123709286916241),(1817,96768768532615),(1818,1139540462124204220),(1819,1058466873409249419),(1820,111225898279992691584794671),(1821,1085497268139139241),(1822,1080994218401956011),(1823,1053944579802652841),(1824,1085466478122467473),(1825,65289410570967669760229521),(1826,1139516821147680944),(1827,139104060137653),(1828,1139516821147615401),(1829,1085491220020134100),(1830,1139544862318485692),(1831,9335151512112900833489),(1832,1085495067505270953),(1833,911162558709727166455712440337),(1834,132505379938449),(1835,990912328639144093),(1836,316949526464015206513593933856),(1837,6126025545815589565057008316809254),(1838,38689684921224353523425302),(1839,1058466322915647630),(1840,1013423729169260689),(1841,1080981022584717456),(1842,15033630809),(1843,1139516820946280621),(1844,96768768655499),(1846,1085491218744606873),(1847,106115288629416),(1848,128104850071694),(1849,8634058125027780444298),(1850,123708011675801),(1851,842269899086880907),(1852,6936818041062713122950),(1853,157232310509582),(1854,918845935957803149),(1855,65288783476248604570755208),(1856,567622228614437842636289078378078121730074),(1858,129207314538635),(1859,12766061180315008196639),(1860,128657693171867),(1861,11807051216539154251808),(1862,1139534415481356435),(1863,1058466322848104590),(1864,15637995687),(1865,1139516820946329776),(1866,7600761199081552486428),(1867,8744810635517526139046),(1868,130305752514731),(1869,1020101282166840624599320100896),(1870,932339140640465030),(1872,8302012228651271651488),(1873,1062978717159375020),(1874,673463562802440916150167601159),(1875,1085481323139948679),(1876,932341339932188806),(1877,936862533691826311),(1878,76473561115158093638336693),(1879,1139534415481405600),(1880,106113677910112),(1881,132506722083019),(1882,1058449279075877039),(1883,7342747322144660077729647742500879),(1884,62871780364736984255660168),(1885,8892393622246572556431),(1886,1013428676367556761),(1887,9335137998014611202235),(1888,14905532195049333653533),(1889,113259362263121),(1890,119857237434461),(1891,869298094256545964),(1892,106115489980585),(1893,73753330447078637176291496),(1894,65893947393870761792094364),(1895,129758144192687),(1896,1841989291971141638),(1897,10604445719),(1898,990912328102273181),(1899,106692426456437832179646511),(1900,1085463728873414798),(1901,10551893420373096783894),(1902,8670811983992216232071),(1903,386605299826214757733571640212996262854666),(1904,869298093987963025),(1905,100949364581849157786263583),(1906,1824008982013501512),(1907,1058448728514674827),(1908,8080516174183870578843),(1909,1058466322915647688),(1911,8560302681626110263457),(1912,1139513522210095258),(1913,788217906391629969),(1914,932341891634380939),(1915,37782510950181810334679046),(1916,12323339334091253866510),(1917,1058466322915647623),(1918,238048025919526),(1919,986402681496125579),(1920,1085487920612253835),(1921,8892389113150192607367),(1922,8744815151213861757070),(1923,1013428677307007121),(1924,10551893420373096783897),(1925,1013428677374107801),(1926,157791126175766),(1928,309519165850002337773950238764),(1929,213857092165642),(1930,5829878276556489662598),(1931,936862533222195342),(1932,9335137990317962666160),(1933,106390194929469433955590176),(1934,1099010814726447257),(1935,6936682917129630998619),(1936,138548934615101),(1937,132506252443808),(1938,123709823328401),(1939,265740418715836455),(1940,11142477495743644295206),(1941,1085491218946269344),(1942,123709018439840),(1943,1085491219751239825),(1944,1139545412074086607),(1945,1823983689688825871),(1946,1139543212648169648),(1947,1085491220019667089),(1948,1085495068646301872),(1949,1139534415280013472),(1950,272361317486802147735217815566),(1951,1058466322848497803),(1952,129206173704365),(1953,72845455256526777952116878),(1954,139104060121269),(1955,9335137998565373862088),(1956,1013430876397731993),(1957,86441553765684210439553055),(1958,1085495617529675945),(1959,10588926538254060666894),(1960,123709823746208),(1962,123709622460561),(1964,79172421034033),(1965,15705161839),(1966,65288783413194361027068039),(1967,986391133067272331),(1968,932341891634348167),(1969,66498705451566761984024716),(1970,16913350779),(1971,1747432393373220904),(1972,932341341542989959),(1973,16913219707),(1974,10551803340134145040398),(1975,864774697849135168),(1976,132505044066449),(1977,842269349196734606),(1978,272361317486802147735217815569),(1979,316936528740341710701602275345),(1980,10589007612393806233632),(1981,7969754632302258978961),(1982,15705260155),(1983,34156102417216046910119953),(1984,139100906021032),(1985,1053939631262097546),(1987,130305953980587),(1989,8855419025868774957083),(1990,65289410679062857111486612),(1991,12359895043470191624224),(1992,29319882544340230889340957),(1993,76472232728879262314872860),(1995,37782510950181813489213480),(1996,85770296369245),(1997,4381495706021261492624337325392006),(1998,542281513947646485496000037004),(1999,1139543212647948381),(2001,702640713217089569),(2002,9335119983611940306974),(2003,240187873746284357385298460678),(2005,129757137567868),(2006,98967926169768),(2007,15704998011),(2008,557135284479358203315394576518),(2010,9335151511563211907253),(2011,94909310753730187271462943),(2012,1080963428250927248),(2013,1085473625417654417),(2014,16912441403),(2015,16912957563),(2016,1058466322579603590),(2017,15200680128819680215100),(2018,869297544030847121),(2019,12483256411),(2020,864778000075071521),(2021,14631256187),(2022,138548264091771),(2023,869298093786652817),(2024,106114214764689),(2026,7121285486748886106257),(2028,1085473625686122641),(2029,9335137998012329345196),(2030,15772278923),(2031,10552519481752519049263),(2032,7315628093),(2033,113259362132049),(2036,8043618117555973234715),(2037,85765866643483),(2038,623992812456861765166590820506),(2039,990912329109110993),(2040,129206509461594),(2041,932333094467510411),(2042,932332544376094859),(2043,8302025745498407338144),(2044,1013424279059169433),(2046,1504264403250454542),(2047,1917039),(2048,990912328101871750),(2049,7342534367140935344314497446002715),(2050,7674777890848593273003),(2051,94905289075238411090255901),(2053,128105521250476),(2055,842260551761551505),(2056,1139544860908814445),(2057,846779545021571229),(2058,31074315051706080311163202030616707086),(2059,1058460275534078091),(2060,55616380669045303061651592),(2061,8670956116773820547210),(2062,58488323967005757609450488128906461213),(2063,1139531116342124698),(2064,1751928294137217030),(2065,1687623),(2066,1085463728873414795),(2067,837756952402550907),(2068,9335137998012530770094),(2069,4888595568657767060404891605606545),(2070,15237654669660730417181),(2071,113809856487558),(2072,8043721780623295242378),(2073,716158662683582609),(2074,1085496716705276043),(2075,72845418304483587899089030),(2076,1013430876934627529),(2077,1013430327245922507),(2080,1139534415280079048),(2081,11585037196439035699226),(2082,130306893635789),(2083,990912328505090187),(2084,120410416308363),(2085,134154914963513),(2086,986391685037818015),(2087,579421832517504857892661223576),(2089,515044717463179285298995609736),(2091,114852565058373786924490781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1556528,get4 s1556528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1556528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e67df8ed51ed5 0x113c126c7310ecd 0x1ada0fcc1cd03f2 0x318c7e543e98daa) (w 0x1ae03581cd03f2 0x3dac22782ed0829 0x73671b8fcb036a 0x25520fcc2d11745)) (q (w 0x112e2a085490cf6 0x62c2fb860f1299 0x256c35b82cb1376 0x1af426780530d4e) (w 0x44444086cc88d3 0x83c03282ff0d52 0x744ff8a23065e 0x11a4332877b134e))) (q (q (w 0x1f5a234c0530a02 0x83c35685f707fe 0x26644c18061065e 0x1c3444a888b0fda) (w 0x14b4297805308d2 0x106c80840618dd6 0x206c535846d1772 0x1e14339886910c6)) (q (w 0x11a600c854906a2 0x297459d806b0be9 0x1d9c20d84798b8a 0x16b41a886ed0f0a) (w 0x32dc61144c78b5e 0x122c24484c7129a 0x16b423489430df6 0x6600c85c50b5e)))) (q (q (q (w 0x64234c5d512a9 0x234c0a58dba8033 0x2d945548f71121a 0x3ebc7be8449051a) (w 0x1d8c18e888f0b4a 0x644ae87670836 0x122c3c385af0b5a 0x17544aa85d911d2)) (q (w 0x179c19186ae898f 0x12c42de8c3f0d16 0x34d44208825094e 0x141423583df1a52) (w 0x204443a887f109a 0x269c4c5898914ba 0x92c26389830ef6 0x25543c385d911d2))) (q (q (w 0x1bcc35e841b0baa 0x223c4ad87630ece 0x165c2e2801912ba 0x2d8a00cc5ad0b5e) (w 0x20dc0f443df886e 0x1d243e741e993fe 0x131e12c821c8963 0x23f228dc50f2061)) (q (w 0x15ac5e7452984a2 0x25743678f350ae2 0xd041a7835111a6 0x23f22afcf7d1ed6) (w 0x38d430d856f889e 0x16362a085770ce2 0xdfc1bc8e470519 0x37ba2c6c58d1e6a))))) (q (q (q (q (w 0x3dac7be8fcb05c6 0xfa627283e88b5b 0x172626084bb1689 0x17663c186ed0bd1) (w 0x246a2f3c6ed1ba5 0x2bcc17489370032 0x3f2c4c145f58b5e 0x123442e8cb70bea)) (q (w 0x15044b084c10ce6 0x1e0c0298cb50b8a 0x2c344ae89550dd2 0x1aec35986d50d9e) (w 0x19bc3c1895c8983 0x259a2fac5c5165a 0x170231fc6ed06a6 0x35ec80c8ed31cca))) (q (q (w 0x123c24f84bf0016 0x12fc1e9896e897f 0x24da25fc38f040e 0xcbc1a083511dc2) (w 0x104c25f853d012e 0x283c3ff86ed089e 0x18fc469856510ba 0xba448d88690fda)) (q (w 0x25c67b44bf8596 0x62c0d8820f0016 0x18fc4698565097e 0xb2c43487ed1332) (w 0x234a25fc2e91236 0x15042ab853d0186 0x25543c184bf0ce2 0x197e24f805305da)))) (q (q (q (w 0x2574342c6cf1b99 0x184c0d8800b0cbe 0x1a9e1768c2d0c8a 0x52447482630301) (w 0xa3459c82970f82 0x104c6be8397023a 0x1a144ae86ed00a6 0x1f3a356c91b089e)) (q (w 0x2ac05887890b8e 0x153c08588d30d5a 0x19bc338800b0aae 0x1e0c25f865f0bea) (w 0x184c353868512ba 0x255432386490596 0xb8c61684a50c8a 0x14c174891b05da))) (q (q (w 0x19261808796897f 0xba420c8b1118a5 0x183a32fc1b91a86 0x3da475446858386) (w 0x1ab66a9853e8d4f 0x1b1e0e281251c05 0x37cc420cacb0519 0x20c4296485985ce)) (q (w 0x15dc2b88c269063 0x6840c9891c90eb 0x22961dc87669103 0x22c618a831b0211) (w 0xb4e30082d316e9 0x13d246ecda70b25 0x266410748e18a22 0x293441348f19076)))))) (q (q (q (q (q (w 0x1834267818b0a56 0x3d3c56449058c12 0x24da48ec771014e 0xa323c3c9550f0e) (w 0x72a48fc765089a 0x55c53249459712 0x25166b5894492cf 0x332c27c900505e5)) (q (w 0x3d14146498f861a 0x2aac393873b057a 0x284e18687170e2a 0xbd400280cf1d39) (w 0x1474e4a5385e2 0x24da52bc2f317ce 0xa3252cc95d0f0a 0x1cea556c3ef07ce))) (q (q (w 0x379c64f4abd99ba 0x1cec3888e3495ab 0x207640e83389607 0x301a588c6991ca1) (w 0x1c7438f86d90d2e 0x2743c34b299e6a 0x25c6d8478794b2 0x2cce0918c5294b3)) (q (w 0x2e3e34c8b110e75 0x2b5a5c8ced30b85 0x3d8c306465b8cb6 0xcfc48d4bc58366) (w 0x30dc07a853c97c7 0x266443b4be78e3a 0x1ec6d54bf79242 0x18bc6394c0785e6)))) (q (q (q (w 0x97c718867e987f 0x32d61188f08988b 0x337e322826b0cf9 0x3cea672c5410785) (w 0x247267bc25f190a 0xee45a4491d8296 0x95433e4cf98e52 0x1b3c5b24d158c8a)) (q (w 0x1ec5504d238db2 0x18f43b14aa18012 0x33b44f94d538e4e 0x29345ed4ced8c5e) (w 0x23c42964d5b8a5a 0x35cc267818b11e3 0x38641464da78c12 0x36ee34b871e9b63))) (q (q (w 0x2472178cc0705e1 0x30a42984c07892e 0x1f3442488370b86 0x30a673d81570f96) (w 0x30a26f7c6cf1e8d 0xbc78a4c29892e 0x11c1648189030e 0xb2634c837f07de)) (q (w 0xa3439488a50e75 0x150429648a58e22 0x1cea700c8370cf6 0x1d9c1dc8e199c9e) (w 0x3172727c7290cf6 0x2941074e519306 0x3a0e50e87669cd7 0x24a43368b5f11e9))))) (q (q (q (q (w 0x29144868ed3111a 0x37140188cc517da 0x3f2c81483350a7a 0x16d4165828d1c8e) (w 0x35b427c848d156a 0x30142888c2d0836 0x1c4c5db87630eca 0x1a5c34c872f0e6e)) (q (w 0x397449747379652 0x40dc37b82251ca2 0x1bc19f83831236 0x1e1c27c8537000a) (w 0x25dc499488d8682 0x1dca602c78714ce 0x1dce1128fc913de 0x25c29d888d1251))) (q (q (w 0x24347698773180a 0x2a6c36d8f7d0682 0xf9c1e98b610512 0x1c6436c898f1bce) (w 0x1cdc39d8b29138a 0x2a6427c488d8e52 0xe0a54cc53b1d12 0x223454c80d7018e)) (q (w 0x1cec1dc83e70ece 0x271459482890e52 0x1cdc38c86d90db6 0x2a6650a891a911b) (w 0xd043c3809701ae 0x35b4827853a9adb 0x1bdc07688c69d3b 0xe6c7b884191236)))) (q (q (q (w 0x241468b891a8e 0x3df429d84f9000a 0x25c7ff8a66918f 0x3b4c3b988c71d3f) (w 0x3df43c38e9d121a 0x1b64594898f0db6 0x223439b89c50e32 0xa341b68a989d3b)) (q (w 0x1b6c7be8341012e 0x55c4634a999652 0x2c4415f8187044a 0x14004828d02ce) (w 0x243454c853b09f2 0x1b644c786db0f0e 0x297c52e48c79652 0x89412786f7126e))) (q (q (w 0xe6c20c821f1236 0x140048b891a8e 0x231c6b6853b09f2 0x1b644c7888d1d3a) (w 0x1cdc4e287191efa 0x1cde3c38b290682 0xa343fa875b171d 0x12343938b8e8feb)) (q (w 0x1fd40058ad7051a 0x1fd64c3853b09da 0x35b43ae8c9f1f5d 0xa3434c8b8f0e3e) (w 0x1cdc3fa80d714ae 0x287467947f58d9e 0x3dbc4c4488d891a 0x89437b89551ca2))))))) (q (q (q (q (q (q (w 0x35b46a3821f1236 0x1d9c17a8faf0c26 0xf4c1dc83e714fe 0x1a5c38f873b0682) (w 0x1e1c00581bd111a 0x1b3c39b89871a22 0x3bfa463c7f50e52 0x2bfc2dc4a99819a)) (q (w 0x3a0c29e83bf0062 0x2eb4069848d143a 0x1fd439488c71d4e 0x1fd639b8a99130e) (w 0x2e42463cdcd184d 0x39ea57fc48f198a 0x288c57f853d012e 0x1bdc45b89a71092))) (q (q (w 0x1c4c2c388471236 0x3ebc39d89070b72 0xee422d83bf05ea 0x34443c3828d193a) (w 0x2e3c3b3890d0d9e 0x287427686db0e4e 0x261c4638bb7091a 0x2bfe5c7828c920f)) (q (w 0x2fd2588c6db0eba 0x31dc76988db1fd6 0x327c37b827d1f5e 0x26dc52b891b178a) (w 0x3dc41b682bf0126 0x1d9c399800b051a 0x34443c390471622 0x1b6c48686cf130e)))) (q (q (q (w 0x2bfa46dc71f0682 0x236e36d88db0eb6 0x4b63018e890259 0x378c04b8faf1809) (w 0x1842096c12d0a76 0x2c2c98b8909da 0x3b4c0b08773025a 0xeec1dc83e70ece)) (q (w 0x1ca439d83d30762 0x196c38f834111b6 0x243448384890d2e 0x231c36d86cf0fea) (w 0x2552096c737130e 0x58640c89d10ce2 0x55c49788810cb1 0x1e1c4818931184e))) (q (q (w 0x58423543bb8e96 0x1b6c3b088a489db 0x211c37b89168cb7 0x2ad438d8fcb144a) (w 0x11341878315184e 0x15742b18541051a 0x159c2b589b70cb6 0x4b42b389550f0e)) (q (w 0x248c45188f68cb7 0x38d239bc7871262 0x1dce14685630db6 0x158c5558c2d15e9) (w 0x4b432d87728feb 0x1dce37b8a248cb7 0x38fc0b0891b0e6e 0xcf239bc3d30f0e))))) (q (q (q (q (w 0x1cdc64f8a571d3e 0x1e1c3fa8e831efa 0x159c4db85630a82 0xadc143890d0ad6) (w 0xfbc76982bd1bf6 0x2aac39386990e76 0x260c54189308e6f 0x24da440c787144a)) (q (w 0xf4c39b841b09da 0x1a6455587270e76 0x26dc2a087870cb6 0x13b6096856b0ace) (w 0x246c37b8a2512a5 0x584529846d108e 0x58638b85670a82 0x196e491882d128d))) (q (q (w 0x2fda39bc8771241 0x19c432c88690cda 0xbc5478ed30cb6 0x40a4267833d1ace) (w 0x3f2c0b086b31d76 0x1c5c3888c270776 0x116c224873b04fa 0x15043c3841b0772)) (q (w 0x159c4db855d0ac6 0xa2c48687290ad6 0x196e47a87368777 0x266432c818b14fe) (w 0x25542a0867110d2 0x3a0c58183e71da6 0x1ca448683bb0fea 0x26dc2b1878709da)))) (q (q (q (w 0xeee096856b0ace 0x25f42e68ded11d1 0x24dc235881913a2 0x2554276c3d30f0e) (w 0x26dc2a08779121a 0xee420d856b0ace 0x184c79887671c32 0x1cea1ddc12d0776)) (q (w 0x24ca388c6991c76 0x2bf20b0c78702c2 0x3aec19e8d6717da 0x3f2c51281612052) (w 0x1c5c20d85410f0e 0x5863b08563143a 0x8943f389ab1f35 0x25542b1856b02c2))) (q (q (w 0x116c1df84490e76 0x1c442b3828d0772 0x28920b0c7610ebe 0x28ac48d86f71192) (w 0xc544aa8ab51f5e 0x58422e844d061e 0x15042b585670f0e 0x254c7d18a2482c3)) (q (w 0x150404b8937142a 0x7445d843bf8f0e 0x2a4a388c4f90016 0x40bc7fa821f02ee) (w 0x1c3c54177800a 0x2b540bb84f90e22 0x30b45818f7d077e 0x158c48d8f31143a)))))) (q (q (q (q (q (w 0x2ad42b585670aba 0x1c5471a43bf82c2 0xefa388c5631456 0x584388891b0dee) (w 0x1c463678e34877f 0x5dc15b8a9b0d59 0x28745098b03067a 0x158c38880d71e62)) (q (w 0x3cc46568a568e2f 0x5841df87110e2e 0x3cc43b341618ac6 0x1e2c5d7853e877f) (w 0xa341f78abe8e2f 0xf4c37b8f7d1102 0x2cfc3f389308e6f 0x3eba3afc225119e))) (q (q (w 0x1d7c44087e790fa 0x314c576828d07de 0x159c2ae8737111a 0xf4c37b841b0a82) (w 0x295c1df8e190772 0x3cc43b186db0642 0x1cde0b0856b0ac6 0x386439b80cd02ed)) (q (w 0x386239bc1611e62 0x3360668f3102ee 0x1d8c36d87151b61 0x3cc470c83b90e66) (w 0x3cc4447417781ae 0xefc0bb891b0e6e 0x223427c416182c2 0x24da39bc00b0f16)))) (q (q (q (w 0x1e1c4c1881108d6 0x1d7e3af87e70dee 0x1c5c2dc81ef04fd 0x314c3af84f90b2a) (w 0x106c1f78737000e 0x233c23541ef87a6 0x3df44c18811126e 0xfbc0f78aed111a)) (q (w 0x1b6c55582f3051a 0x1d8c37b83d30772 0x246c798888f1c32 0xefc066841b02ee) (w 0x15ac3c381610c26 0xeec2ae85630ace 0x65c82140cd825a 0x5de1b38dde82c3))) (q (q (w 0x250a0f7cd230ec5 0x184c33840cd819a 0x5241188a06877f 0x1d84205860e8abb) (w 0x11bc825870a8b2b 0x16e63ba88111116 0x8ac0558f130419 0x1cde11888f28e2f)) (q (w 0x1dea3afc35f08d9 0xd7c38647e794d6 0x21de1188b508feb 0x2cba43ec26d08fd) (w 0x279c2ff48818886 0xf7c36648a58eb2 0x1e8c3d68883010e 0xc2c23783a7050a))))) (q (q (q (q (w 0xc2e2b5871c810f 0x17fa3d6cbf90fb1 0x13ac3084883899e 0x233e58b877a9193) (w 0x319246dcccd0311 0x19ba479ce6d1a5e 0xc143ac48f58c32 0x79c014818091ef)) (q (w 0x79e0208109020e 0x15c604785710211 0x240e40889691db5 0x241e144828b0709) (w 0xb6c22083631bb9 0x2b041c79014922f 0x87c0a1841b012e 0x1572490c21d1aea))) (q (q (w 0x1ffc1c5492386a2 0x96c4f8438b8fda 0x24c60e189fc925f 0x19c24a3c12b0735) (w 0x17744ed49538aae 0x25f679289f30bbb 0x261e4fc826f1f89 0x2b524dbc19317e9)) (q (w 0x44c3c849db861a 0x11ac1e583cf0746 0xd6c1ab881b0ffe 0x2f2a4f3ce510fb2) (w 0x152433949fd85d2 0x295e37389829427 0x3b1a541c61b0bfd 0x2afe16d8e11076e)))) (q (q (q (w 0x2bd614587291c21 0x2bfe2248b7d0ec9 0x23ca581c2e91569 0x20e44d348f384ce) (w 0x1d9c63d8e189623 0x6e46064b178e4e 0x18e460d4b8f889e 0x147438987f89723)) (q (w 0x1fe664e87291c8e 0x22a25d7c0c70a79 0x3d146f38a7f0d9e 0x1d0c26b88ce9153) (w 0x1e9c31248cf8de2 0x105c628860e8f4f 0x1cf437989829763 0x268637b89a0978b))) (q (q (w 0x27ca5fbc4cf0a59 0x15043384bf9986e 0x396c1ec8d92980b 0x20a2606c29708de) (w 0x356a60dc5c70b96 0x2c4444f4c51814e 0xbc6bd47438e86 0x11f263dc99f1a3e)) (q (w 0x2442656c47f159a 0x2d7c1074cf38df2 0x120423d82250836 0x1dfc3138a2496bf) (w 0x348e06b8d469a23 0x2a0a4e0c4211381 0x1e1c52e4a83832e 0x90623282410842)))))))) (q (q (q (q (q (q (q (w 0x269a6adc6950cfd 0x1bd424b846788ce 0x364e3758e589adb 0x3c18083ad1511) (w 0x11bc087816f055a 0x2c12156c21102e2 0x3e2c2ff4db18976 0x3776309862f1296)) (q (w 0x7a6efc7c91496 0x11aa00fc0390532 0x2e5448642ad855a 0x37b62ef8f06972b) (w 0xf8a71dc7ed0fb1 0x39ea71fc28d087e 0x315272cc90d00a6 0x2daa62ac22d05da))) (q (q (w 0x285274ec31d0ec2 0xd441964e9f812e 0x52414b8a809d4f 0x3b1e37489a69d53) (w 0x384c7dc4eed8efa 0x2cb40664eff963e 0x3f2c72f8fae9e1f 0x3efc3178fca9e2b)) (q (w 0x1e6e3cd8bb89e77 0xb2c4598bf70d6d 0x2d8c5fbcf771022 0x3d1e37687690836) (w 0x3cec4e88c1512a9 0x1bb45b18dd31032 0xb444804dd38c26 0x3d3e494895b1f5e)))) (q (q (q (w 0xf6420f8a69041d 0x29744cc815507aa 0x1e1c3ec8a671ca2 0x10743c74a6988ca) (w 0x82e1058f130806 0x2fd45d4819d1ecd 0x1f643cf8a870416 0x2cc105c4650f0e)) (q (w 0x29a420f83d9015a 0x260c408846d08de 0x25727a9c4650f0e 0x223a7abc77d013a) (w 0x158c5558a1d1982 0x26ec1fd8a909ec7 0x11b21fdc7750ede 0xfe41ff8d099a12))) (q (q (w 0xfe63b780b707f6 0x41c08480690129 0x155c5ef820e87f7 0x293403043ff814a) (w 0x14c05b8549041e 0x40c024827a949b 0x18ec50e8095020a 0xd441fc427b8c5e)) (q (w 0x3cfe2758f3e87f3 0x295e4ad8faf14ad 0x2572418c8310e19 0x3d9e7ff86e9156a) (w 0x3dbe4aa827311d1 0x240e288af1c05 0xddc1be828c9f0b 0x3e260a48e5c86ef))))) (q (q (q (q (w 0x11f415e83bd0519 0x14142cc4f9588fe 0x217407f8b470e96 0x1f4425389690b0e) (w 0x17340ea886b16a2 0x1dd4029876f0bd2 0x2d0411e8fae81ff 0x3c5211ec639091a)) (q (w 0x18a45b88943171e 0x7543a5823d0b2e 0x25342a080530ede 0xba476c45058a0a) (w 0x152476d895d1236 0x3efc27589431fc6 0x2d1c04b85051eca 0x283c4cc885d0422))) (q (q (w 0x18342c385bf109e 0x18e407f818b0c1e 0x1dbc2f4814b129a 0x3fe2e680530eea) (w 0x111c0148d890519 0x98c02081ff0302 0x243436980ff11d2 0x3f8c2a4817912ba)) (q (w 0x2e444a1806b0a82 0x12342c78fcd0b56 0x395c7b28cc909ce 0x3fe7b586391f7e) (w 0x3b7423589031235 0x50c62183d3126e 0x6040c4841b0886 0x1dbc131804103fe)))) (q (q (q (w 0xd3c32f891a8a0b 0x24dc41d881b08da 0x229c132852d0e9e 0x14144698d6f014e) (w 0x3d944af87750ede 0x19ca282cfbf1ed6 0x39940a585bf143e 0x1dbc282859991d2)) (q (w 0x16fa282c6670b0e 0x22cc507852d1012 0x93c732867310ba 0x141448681791ade) (w 0x1dd43b7866701fe 0x133c035865d00a6 0x16ac5c889430b0e 0x139c246858f1f9a))) (q (q (w 0x3efc72b8f651992 0x35ba07fcf6b0c72 0x1f320bcc25502f2 0x23a40a58ac91c02) (w 0x234c6b780a704ce 0x141603580530eea 0x2434282826b138d 0x16ac07f895502f2)) (q (w 0x133c2738943091a 0x18e46648e571722 0x3d947b58fbf0cba 0x223c2758b6881ff) (w 0x113c7e58faf1992 0x16420bcc5a90ece 0x20c211ec0ff047a 0xcdc469835f014e)))))) (q (q (q (q (q (w 0x24dc14683f91236 0x1ac422c845b1252 0x1d9c5c78ca10d7a 0x14c3ba876f0ec6) (w 0x250c447895d099e 0x250c2a483f989d6 0x16a444784eb12ba 0x14145c78fae8a0b)) (q (w 0x2554664858f0016 0x1416616806b02f2 0x3ebc22785ab0405 0x332428284f100de) (w 0x30b411e85a902fa 0x1764474406f81fe 0x9ac131895d12aa 0x65404986cf121a))) (q (q (w 0x80c0ff8ca10ed2 0x246c2458c0f0b6e 0x1232049c44f1a86 0x113c0e6809305de) (w 0x18344a68fcb1efa 0x652049cc2d00a6 0x113c69e876b0626 0x1dac36b819481ff)) (q (w 0x13c63cd8b628407 0x246c068829b067d 0x309c35e86b109e2 0x116c22e8937051a) (w 0x250c101841b08b2 0x3ebc44784eb12ba 0x14c3b7800b01fe 0x1ac0bc89550b56)))) (q (q (q (w 0x24346d4848b111a 0x8f42d4817d00de 0x409a07fcc2d0126 0x36a407f807b1a7a) (w 0x1bc2d4890d02fa 0x1be6168093047a 0x3df403d863b1da9 0x6d42278c61082a)) (q (w 0x3ebc31d8e368127 0x3eba049c0931f96 0x10c59840ff8d76 0x31c449b873711d2) (w 0x106c22c845b03c6 0x1ac3b787670ec6 0x164c2d580ff0316 0x2434005860915a6))) (q (q (w 0x18ec3078d4b1b52 0x292433940439f96 0x234c7f18e651802 0x25c4aa8251049e) (w 0x1dbc46e8d15043a 0x18ec03580530eea 0x12242c981251286 0x396207fd01f00de)) (q (w 0x14b441d81799332 0x98c721417d8eea 0x337c4aa8599036b 0x5f2101c0530ede) (w 0x1ac10188d3014e 0x4942c389430c76 0x1bc2448593023e 0x13ac07f890d203e))))) (q (q (q (q (w 0x3f2c02184cf1f5e 0x112c641895c81ff 0x1bc07f817d8a82 0x13ac4a1863b00d6) (w 0x1be7e58faf0086 0x241207fc63b02f9 0x3fc0298775092e 0x13ac4a1863b00d6)) (q (w 0x2b8207fcfcb1f5e 0x234c48d828d0536 0x314404b80b70e56 0x14c3ba8da707f2) (w 0x32842758943099e 0x3f2c273863b091a 0x39047f1417d9f5e 0x25744aa8c2b1e6a))) (q (q (w 0x5f42a0844b0cf6 0x243400580ff1942 0x62c0d781b30c0e 0x10c275894300de) (w 0x3f2c31d8faf00d6 0x3cd416089c48087 0x49408f818480df 0x13464883ef0b26)) (q (w 0x2caa07fc489090e 0x13ac4b1417d84ce 0x87c12888d28407 0x1fb419780970152) (w 0x246c1a88bb9112a 0x105416587751a86 0x8f635e81ad089e 0x94c5cc8a7f1959)))) (q (q (q (w 0xfe60d6844f082a 0x3df4367823d12b9 0x24dc2918c411b52 0x6b4227841507f2) (w 0x206c6cc423d8086 0x331c1278e6488b7 0x14c469895d1aea 0x1b3c4a18cb1118a)) (q (w 0x199c3ba8f7d1a86 0x113c1fc89370d7a 0x8f611e8043035a 0x65412785ab1139) (w 0x395c289812b1aea 0xc4c11e863b1daa 0x113c0d68413082a 0x18ec3b441958086))) (q (q (w 0x28dc5a3423d889e 0x373404b88c5065e 0x1c6be8e090446 0xb2c3ba8c2d15b6) (w 0x1da43098d431236 0xfe449b84151efa 0x93c4748251044a 0x6b42098195047a)) (q (w 0x35d43b28043089e 0x10c22781ad032a 0x19c42f6852c832b 0x11c211ec7750ede) (w 0x1dbc2f4445d95b6 0x3f8c11e44e78eea 0x3604434423d9286 0x1dd43b78351182a))))))) (q (q (q (q (q (q (w 0x163411e44f1816e 0x157c6c0883b10d2 0x2dc7e587750ede 0x3dac7be86cf1286) (w 0x14160278936847b 0x1a4211ecf6b047a 0x2664459820f0bee 0x257460a886910ba)) (q (w 0x8f64a180b7047a 0x3e542c6c27511a5 0x1adc16582e30c7e 0x11fa2c8c44508e2) (w 0x18fc1a088d304ea 0x11f22ccc775065e 0x394a2dbc27515aa 0xb2c2db88d31d86))) (q (q (w 0x11142c886bd0b32 0x3df47e587750ede 0x27fc5358943016e 0xa9468c45999ed6) (w 0xcbc198842f05f6 0x24dc2af846d08de 0x1dbc26784d90b32 0x1a847e583f30eea)) (q (w 0x27fc4a180b71efa 0x23f44b488110f9a 0x4ca2cccf6b0c8a 0x17ec0ed859b1b32) (w 0xb64000806500b2 0x1e3c14287dd0f6e 0x11bc21782fb054a 0x215c3e1881108da)))) (q (q (q (w 0x360419887c912d2 0xfcc3ba876f1ae2 0x157c7be86a11f96 0x76e47e822b0326) (w 0x234c4be855d11d1 0x3dac3b780a50656 0x26a40ed432b8abe 0x184c4ae832b1ae2)) (q (w 0x3dac32288fd0456 0x1d8453d83ca83b7 0x3dac7e586b5052e 0x176c33d432b9efa) (w 0x2684165832b0b37 0xf6c2af8489039e 0x36644088a0312f6 0x3df42448ca712ba))) (q (q (w 0x6fc18b45b79ed6 0x1324083821f0202 0x2434642825f1a9a 0x121c04b80b70bc6) (w 0xf6c0a48976862f 0x123420d82ee8bb3 0x1dbc2af801908da 0x2c22177cf7d1ed6)) (q (w 0x17b65f98af30daa 0x25746228ec303d1 0x23a465a806f121a 0x177c4b48a6b051a) (w 0xbbc4088817193a 0x19ec2f689370032 0x3f2c3b789f31936 0x14c4a18f6b1efa))))) (q (q (q (q (w 0xbbe06b8e5883d3 0x267c773809709ea 0x53c35d83cf051e 0x27f440889691406) (w 0x121c029876f07b6 0x13d67be8fcb05d2 0x1ad413389eb0cf5 0x27c449781cf0d76)) (q (w 0x23f40c989ba8bdb 0x197605289ba8c0f 0x1c3426884d9010d 0x3ddc76188ef01ca) (w 0x1fac3d8876f11a6 0xcbc4bd888b1022 0x3df2043c5e30eea 0x96c63b44d98d6a))) (q (q (w 0x2f6c144804d121a 0x350c75a818b071a 0x2ddc2448f7d1f96 0x61a32fc8d3090e) (w 0x96c4a7803715be 0x246c2f18fdf01ce 0x1ecc23783d30cbe 0x1c3444a881b1332)) (q (w 0x136435e86d70ec2 0x3f2c3ba876f126e 0x121c5bb80531efa 0x3b0c4a1864511a6) (w 0xde7b585dd12ba 0x3dac7e584451ce9 0x1dd40ed865c8cbf 0xba44a28d428da7)))) (q (q (q (w 0x246c17485ec8e57 0xd7c47e81930da6 0x24dc133890d0cf6 0x2e7c4f8892f039e) (w 0x14c4a68f7d1f96 0x234c2438b770912 0x17b64ae8f6b0bba 0x2d4c38684cf1c51)) (q (w 0x1dd43b7835f1d86 0x29ac0c98f7d1f96 0x29c4a68d710f9a 0x19fa3b5c8d31286) (w 0x41023cdc64504ce 0x1dac1f485ed16ee 0x197c49b879b11fa 0x2574174805312fa))) (q (q (w 0x3f2c7b58f7d1606 0x111406482768bdb 0x123c6fc872b0a7a 0x52c3e58a0d1092) (w 0x2534486819317de 0x19fc47e88e900a6 0x3dac7be867b0b8a 0x17cc296414b9f96)) (q (w 0x283c4cf85bf012e 0x281c408828f1166 0x3b0c1ed814f13fa 0x3df43ba876f1286) (w 0xd7c7e58053129a 0x2b2c1c645f391a6 0x24dc2f980d71456 0x25740a5825f04c2)))))) (q (q (q (q (q (w 0x326c47482e91606 0x19ec2e2867f1f96 0x13020a5cf6b1efa 0x640f4848d09ca) (w 0x7a67be8f6b0bb6 0x7a449b84450499 0x3f2c33d814b1236 0x33fc7b5414b9ed6)) (q (w 0x64c2cc88f0849b 0x3b0c130890d1fbe 0x1dd412689790d02 0xc5c47e8053129a) (w 0x25747e589f31286 0x9367be8f6b19da 0x1dd40c981db1375 0x25ec1f08c5c83b7))) (q (q (w 0x1dd43b7832f010e 0x1c3422d889487c3 0xf8416584d90d7a 0x243412f8ec307c3) (w 0x176c2af868103b6 0xc5c4ae824d126e 0x1dd43b7894319da 0x25347be86a11f96)) (q (w 0x3dac4f988fd00a6 0xc5e0298d98849b 0x280c1ed8d1b0655 0x1dd418b881112f6) (w 0x329479a432b8abe 0x16da22dcab500de 0x116c4ae832b14b2 0x3df4190805304be)))) (q (q (q (w 0x7a433d89f30d02 0x16da195cf6b126e 0x25f429e88e9097a 0x25c05b88d31286) (w 0x25340c981db0da6 0x23f44f9855f00a6 0x3dac0f4867b0c8a 0x23a4195824c83b7)) (q (w 0x27cc0ed890d1396 0x3dac0f4867b0c8a 0x1dbc1f041db926e 0x25347be86a10eea) (w 0x178c4a1855f00a6 0x25ec40888bc8657 0xdc165832f010e 0x250c2f1832b11d2))) (q (q (w 0x27cc71881cf11a6 0x1a843ba876f0c7a 0x14c7b5894d1efa 0x15044ae89370abe) (w 0x96c7ef408783b6 0x225433e817d1332 0x1b543868b77091a 0x398c2f18f470d7a)) (q (w 0x1dd43b7897d11a6 0x157c0298f6b1efa 0xf864a1854112ba 0xcae2a085750655) (w 0x178c2bf86d51e8d 0x3df47b5876f11a6 0x13664a1854112ba 0x2dc6c0883b00c1))))) (q (q (q (q (w 0x18602987750ede 0x18400c8cf71219 0x23a419584d91c62 0x3dac39f894307c2) (w 0x15044ae855f00a6 0x1c3435e8d528657 0xc5c40b8a6b07c3 0x1dd43b7825b11d2)) (q (w 0x644f785410abe 0xf8226ccf6b039e 0x24340528d81112a 0x73c2b488d309b2) (w 0x76c2a080870656 0x3dac3ba876f12ba 0x21e49b855f00a6 0x178c20d8bf708d9))) (q (q (w 0x15e4388894311a6 0x1dbc2a085730ace 0x3df4367855f0eea 0x2f9c22d41db9ed6) (w 0x19ec34089f319da 0x21c36781db03d2 0x14c7b58f7d126e 0x3b342c840878642)) (q (w 0x1f344dd89ff0596 0x24347ef80a50326 0x11144a68f7d0eea 0x3f2c5f9864511fa) (w 0x76e46983531ed6 0x3e520f4cb0d17d1 0x7a40ed82751aca 0x11142388bf30c82)))) (q (q (q (w 0x34020edcf6b1f96 0x7a67b5808704ea 0x26ec1658945189d 0x25343ba88fd0326) (w 0x3dac7e5844500a6 0x294136832b921a 0xd4c6808261121a 0x13c4ae81e911a6)) (q (w 0x52a1f0cf6b010e 0x197c46b88e9049a 0x17dc4cc820f121a 0x178c3868831112a) (w 0xd4c1f089431d86 0x1dbc35e81e911a6 0x2574029894d0eea 0x3f2c7b58087009e))) (q (q (w 0x13c4ae805303b6 0x3e520a5cf6b010e 0x19dc23f847d13b6 0x21c222847117e6) (w 0x76e0a58f6b1f96 0x19dc7188d8d08fd 0x1f1c7ef41e98c7a 0x234c1a9870d04da)) (q (w 0x2bcc7ca827504c2 0x76c35e86d703d2 0x13c4ae814b0a82 0x1dbc1908087088a) (w 0x3dac7be8fcb0eea 0x9b41308bd4810f 0xdc41b78a331dfe 0x3df20a5c4451d6a))))))))) (q (q (q (q (q (q (q (q (w 0xe320edcfcb17aa 0x85c56581e99be2 0x3da42bf424d85d2 0x13d433d86d50536) (w 0x350478f838d11d2 0x1914650826700d6 0x24dc4a6824d03b6 0x3ad46a18f6b0296)) (q (w 0x246c7be82e91ad6 0x2f520edcfcb010e 0x2ad40ed825f04d6 0x3f2c043891b05d2) (w 0x1cda0edcf6b1efa 0x97c474890d0326 0x24dc4a6876f12fa 0x3df4043891b0296))) (q (q (w 0x76c22788fd0836 0x40c2126cfcb1ed6 0x2adc6e486bb1566 0x40b440843e185d2) (w 0xd0415a846d133e 0x243413b85ed07c2 0x24dc029894d0ede 0x3df4043891b0296)) (q (w 0xa3422788fd0836 0x3dac0ed8449089a 0x3552126c24d1f96 0x93456580cb01ae) (w 0x76c224844d051a 0x3df4043891b05d2 0x347a0edcfcb1ed6 0x34400581bb1c2e)))) (q (q (q (w 0x524108424d8196 0x25c126890d07c3 0x9360298f7d1f96 0xf6c126896b13f9) (w 0x3df40f980530ede 0x3524208424d9f96 0x23a4126828d0892 0xba464d867d0bbe)) (q (w 0x21c48d814b126e 0x76c7e58f6b1efa 0x116e7b58cff049b 0x23a42ba8f59006d) (w 0x116c27a868113de 0x9344f98ab512ba 0xba40a5893703b6 0x3df47e580871236))) (q (q (w 0x1d7439d40379ed6 0x21746e486b50bea 0x35c46f482bb12d2 0x113447e828d0c36) (w 0x3dac75a8339089e 0xba401b8955129a 0x327a043cfcb1efa 0x155c32988fd089e)) (q (w 0xdb41b5895d11a6 0x25347b5876f051a 0x3df4174803712aa 0x3dac0438df11f96) (w 0xdc4aa82391efa 0x21e7e58f6b193a 0x52e7e58c9d1ed5 0x52c0edcdf10519))))) (q (q (q (q (w 0x3dac043809703e6 0x386a043cfcb1efa 0x3df40f980cb01ae 0x76c7b5424d9f96) (w 0x24341268c9d1efa 0x21e7b58fcb010e 0x10cc33787971835 0x366c4e88e9b085e)) (q (w 0x268414b87eb12f6 0x14c0ca88fd0c36 0x25347b587750ede 0x246c2af803712aa) (w 0xbb4165890d010e 0xb8c0a5828d0542 0x2b420edcf7d1f96 0x23f4126c61b048a))) (q (q (w 0x1da42a0841b089e 0x76c4ae86cf00de 0x3f2c3b782e3051a 0x25544a68f7d1ed6) (w 0x21c48d855f006e 0x150412641db8296 0x106c227806f11fa 0x1b3c64d8769051a)) (q (w 0x3df47b58fcb0ede 0x157c01b8955129a 0x327a126c0871236 0x21a440d846d0836) (w 0x21c48d855f0ede 0x116e0a581db1f96 0x19bc66982571cc9 0x23f464d861b012a)))) (q (q (q (w 0x405c1f480c7032a 0x15242ab894311a6 0x3df47b5876f0a82 0x119401b8955129a) (w 0x76c7e5890d010e 0x116c0a5824d12ba 0x113c0d684148297 0x116c0a5867088e3)) (q (w 0x11c447e861b048a 0x3f2c3b7890d03b6 0xdc4aa894d1ed6 0x76e386895c8297) (w 0x72c35b90350d7a 0x1dbc20a8d6b1d9a 0x72e7be8fcb0eea 0x76e35e86cf03b5))) (q (q (w 0x29ac236841b0395 0x21a443188d31036 0x157c3298671014a 0x186c11e81d5040e) (w 0x25343b780871236 0xdc4aa814b0472 0x1684086881e8397 0x77405580b10a12)) (q (w 0x1f0c6b8820d03be 0x204440984af12d2 0x8e43b7846d1676 0x1052086c1930c36) (w 0x1504086841b128a 0x75430d823d0396 0x246c2af894d1f96 0x52c11c8207010e)))))) (q (q (q (q (q (w 0x17ea0e5c03712aa 0x25a44ef820d0b76 0x61a22dcbad099e 0x9c732847184c6) (w 0x29429e88d30062 0xa9419844d9812e 0xbec3e687a913fe 0xe9c26c89bb041e)) (q (w 0x116c408846f07a6 0xfcc39f87750ede 0x8f447e855f1f96 0xdc4aa894d0472) (w 0x23a4013847088b7 0x50c273853d11a6 0x83404b80a507a6 0x206c4cc8d8108de))) (q (q (w 0x2c22d866f10d2 0x1dbc20a8d6b0316 0x3f2c227855f0eea 0x25544a68239047a) (w 0x3dac47e8093006e 0x21c48d806b0a82 0x9e0e588fd0296 0x3dac3ba876f03b5)) (q (w 0x29ac3b481db9efa 0x1dbc013867110c6 0x8e4043891b0abe 0x113c01b89550296) (w 0x3f2c7b581cb11fa 0x11c09b828c804f 0x23a413181870306 0x834339814302d6)))) (q (q (q (w 0x274403583d311a6 0x224c68e83ff1332 0x1b3c0ed895d112a 0x1dbc64d87690d7a) (w 0x246c2af8f7d0eea 0x25540a58239010e 0x72c47e844f006e 0x13321ffcfcb1ed6)) (q (w 0x2c34e8049093e 0x4dc09a848d051a 0x3e446d445b8272 0x7fc102800b03ce) (w 0x113c131845b1abe 0x2ac058878881f3 0x25a43dd820f021e 0xf6c18b8811102a))) (q (q (w 0x234c3e780f911d2 0x154c049806b1286 0x1b3c4ae8a4d0aae 0x1dbc64d87690daa) (w 0x157c2328f7d0e7e 0x52c11c80871236 0x3dac227803712aa 0x19a4035c5411f96)) (q (w 0x17c430b861507fe 0x23f401b8955129a 0x3e4732410f8396 0x1b3c4ae855711a6) (w 0x19c42a08c9b0ed2 0x2cec049881913a2 0x9c1f4846d08f2 0x23f4227810f047a))))) (q (q (q (q (w 0x3f2c3ba876f0396 0x11944a68f7d1ed6 0x8e4043891b0abe 0x9e01b89550296) (w 0x31dc14f80f515f5 0x2eb429d8539091a 0x1b5435880f90e4e 0x2ab402387690ece)) (q (w 0x248c6cd88e90836 0x3dac64e828d052e 0xb2c48d855f08ca 0x3f2c01382e305da) (w 0x1dbc0438f7d12ba 0x25540a582390eea 0x234c2a085c5006e 0x25742a489430aae))) (q (q (w 0x3c12049c03712aa 0x106c6c08769012e 0x1dbc3378b3b10d2 0x23f207cc2390eea) (w 0x17c430a861b00d6 0x15244a1809301f2 0x3df47b5895d0a9e 0x21c48d855f129a)) (q (w 0x9c01b89550296 0x30ac126406b8a82 0x1ac049cf7d1ed6 0x186c2b7876880d7) (w 0x21a444a867103b6 0x25347b58fcb0ede 0x8e4043891b0abe 0x1ac01b89550296)))) (q (q (q (w 0x14ec393899680d7 0x250c3b487670d62 0x25c05b841b11a6 0x1fb46c0846d0c7e) (w 0x24c4ae806b1036 0x52c11c80270596 0x1dbc043891b0abe 0x25547be8f6b0eea)) (q (w 0x51c64a4027806e 0x23a4469820f041a 0xfe41328269121a 0x17c430b861b11fa) (w 0x224c4e886710ce6 0x25544a6876f03b6 0x3e541128bf3006e 0x24dc64d844515e6))) (q (q (w 0x3f2c7b58f7d004e 0x24342f488e880d7 0x155c469825d04de 0x1dd43b7806b010f) (w 0x257401b8955129a 0x2bcc7ca82251d7e 0x9c49b8c9b088a 0x1ae7e58f6b1efa)) (q (w 0x1f3453580870e19 0x25343ba876f00d6 0x2fcc35e803712aa 0x3e541128ebf12ba) (w 0x24dc64d844515e6 0x3f2c7b58f7d004e 0x21e724828c80d7 0x1ac1a0847b077a))))))) (q (q (q (q (q (q (w 0x24dc2228af31936 0x3df47b58fcb004e 0x23f40c98ea8804f 0x9a4486891b11d2) (w 0x276475a83d313f2 0x3f2c222847b08fe 0x155c46985ad129a 0x3dac2a08f3512ba)) (q (w 0x1ae7be803712aa 0x24dc2af8d2d1235 0x1524469894300d6 0x150479a895d0aae) (w 0x25547be8f6b1f96 0x1ad2049c341006e 0xba475a80f98ec2 0x2fbc4ec890c821f))) (q (q (w 0x7941a988fd11a6 0x11ec4548a7f12ba 0x21c1a0844508fe 0x2b5417189f911d2) (w 0x157c49b844508f6 0x21a44cc810f1236 0x1dbc1a080930ce2 0x25347be8f6b1f96)) (q (w 0x9c309803712aa 0x218c53581da810f 0x3dac7248fca8127 0x1dbc0498670828f) (w 0x9c309803712aa 0x12fc3034093810e 0x14ec04b80c7121a 0x24c2a0855711a6)))) (q (q (q (w 0x1ac44ae8bcd1286 0x3f2c3ba86bd0d9e 0x25544a68f7d1ed6 0x21c0138613006e) (w 0x26ea0a5c2cb1236 0x64c71a851119b6 0x12fc47e8aa30c9a 0x3df47e58775047a)) (q (w 0x184c01b8955129a 0x16cc165891b010e 0x72e0138f6b0eca 0x3dac0ca8aa31975) (w 0x9c01b89551efa 0x65447086b2832b 0x3df417681cb121a 0x52c3b285b31f96))) (q (q (w 0x24dc0cac0271ed6 0x3dac013810f028e 0x391a0a3cf7d1f96 0x3dac013810f0296) (w 0x3f2c1718147051a 0x24c7a2414b9efa 0x52c49b847b00d6 0xb8c7b58147051a)) (q (w 0x3992035cf7d1f96 0x434486822315be 0x25c40c89d10ce2 0x24dc80a846d1676) (w 0x1114205840911fa 0xbb4035841b089e 0x25544a687750ede 0x246c0438613006e))))) (q (q (q (q (w 0x3dac7be8027021e 0x3e47b5406b9f96 0x3e603580271efa 0x1ac086cc9f1f95) (w 0x24c57f40f981f2 0x51e7e58f6b00d6 0x25ec4d082fb1819 0x1af43ad8c910b72)) (q (w 0x11b418b8aff11d2 0x1a841f987750ede 0x43c1cf891b010e 0x250c1f48fcb004e) (w 0x255407c81470a92 0x1ac7be8f6b006e 0x1a3c56a873a821f 0x391c2fa86bd0e16))) (q (q (w 0x206453589d10e52 0x250c1f4810f102e 0x1dd43b781470a92 0x184c01b89551efa) (w 0x3e42248087004e 0x43e7e58f6b00d6 0x3cd40a3ca9f0e21 0x1124087895d0297)) (q (w 0x3df47b58fcb01f2 0x3e446f893681f3 0x1ae7b58fcb00d6 0x97407a8dcb0a75) (w 0x155c2a488d31286 0x24c0f2895d0a82 0x2b5457f847d0d9e 0xdc4aa8f7d193e)))) (q (q (q (w 0x313c222806b004e 0x3e67e589371ed6 0x254c43487ed1341 0xa344ae837b11a6) (w 0x21c013861306ee 0x246c17182cb00d6 0x3f2c7be80f905d2 0x24dc01b89550ede)) (q (w 0x3f2c7238f6a821f 0x12fc48641cb821e 0x14ec04b80c70656 0x24c2a085491286) (w 0x1bec1c381cb0d62 0x9c01b89551ed6 0xb8c49b806b010e 0x3df407c82e91236))) (q (q (w 0x3e608782891f96 0x24dc07c804f12b9 0x43e0ca80f99ed6 0x206403789d11809) (w 0x106c224846d051a 0x25547e5810f0ede 0x21c0138613006e 0x2ad47b58f7d01f2)) (q (w 0x2442087cf6b1efa 0x3d044698f0f099e 0x1dbc08783790a2e 0x25547be8f6b0eea) (w 0x1ac0138613006e 0x43e48d80f908ca 0x43c0ca89070219 0x43607c806b08ca)))))) (q (q (q (q (q (w 0x2cdc59d85c50e75 0x3f2c086841b089e 0x184c01b89551ed6 0xb046668087004e) (w 0x119408785ad070a 0x19c2086c06b01f2 0xdb44ae410f93a2 0x72e78b899e832b)) (q (w 0x250c46980c906d6 0x4340358c1512a6 0x19c42a08fcb1efa 0x21c236881913a2) (w 0x1dbc01b895501f2 0x2572013c0270c26 0x3dac7e580271606 0xa32013c10d1efa))) (q (q (w 0x1b3c1b6836715fe 0x3f2c7be82e91ed6 0xdac65f81ca810f 0x155c2a488d31286) (w 0x257476780930a82 0x9c20d8d6b010e 0x3df47e5810d05d2 0x14c035803712aa)) (q (w 0x1b3c7dc839a804f 0xec4656403788ba 0x3bc0c1406b88fa 0x1d428d4087830a) (w 0x3be0d881fa8127 0x19cc25687a70025 0xcc429780e70ce2 0x25ec45987af13a2)))) (q (q (q (w 0x1dbc40888171032 0x376a009c54b0eea 0x1f9475340f985da 0x14c2086c7751b32) (w 0x29453241cb816e 0x5241ed83ce83b7 0x55c2e78e7a83cf 0x8164b0869483f7)) (q (w 0x34bc5f2826b1ea1 0x93628a8e7c847b 0x40e081831105e5 0x308a14fc787134d) (w 0x3b44d842ed8916 0x9d41b7848081db 0x17340a785c08623 0x2afc3288aa8862f))) (q (q (w 0xdc4538841311ba 0x31ec19f86ad0a1e 0x2bf40188eab1c66 0x97406b8163000a) (w 0x85412c826104a6 0x11d4531817a8657 0x484110417b8656 0x1c7a195c0d7139e)) (q (w 0x25c449b43859d22 0xef634c871e870f 0x313c6a481e51b95 0x38d21f4c4450732) (w 0xfe64b1853b101e 0x3a245f985131c79 0x28cc1db841307f2 0x245c1748e11067a))))) (q (q (q (q (w 0x98448a43b7888a 0xf821fcc4811ad2 0x23b446088d5014a 0xcc43f58a231eda) (w 0xffe7ab895e87c3 0x27ca22dc1910cb9 0x27bc757867f13c2 0x23ac48644718ace)) (q (w 0x14f2256c95b08f3 0x1bdc45a44bf8192 0x139640d895089b3 0x18bc5869039187d) (w 0x391449b44e7891a 0x1e641e781e707a6 0x299410883410f96 0x18dc65c41e78eea))) (q (q (w 0x5dc5528c3889eb 0x142650e872d0eb6 0x14246318eb318e5 0x1c9c39480cd0a46) (w 0x3df402787310e5e 0x165228bcfaf1eca 0xadc6f48e691882 0x7bc63985a51c32)) (q (w 0x1c7c64587630ece 0x3ba20f7c69906da 0x3346a7851b8816 0x1c7c0f785231556) (w 0x1de4146836d0d32 0x7be0278c9d0ece 0x157e36d8aa50e3d 0x18cc31b88c71556)))) (q (q (q (w 0x2022b7ca1d0d2e 0xc5a040c6970abe 0x2ab4474855f892e 0x206c5078bcb05b6) (w 0x1cec434885d07a6 0x2042a089610ce2 0x3ebc3b7856f1286 0x91450e86970c26)) (q (w 0x18bc4aa863b11fa 0x3d9402789371efa 0x125c5d088e88103 0x33439d856f87ce) (w 0x13c49b854112c2 0x1a5c394862f12aa 0x16467b28f7d143a 0x33439d854b0add))) (q (q (w 0x18bc4aa804f126e 0x3df450e86970e52 0xf6c4ba456f9eca 0x32441ce88e910d2) (w 0xdcc469856f0b8a 0x1dbc2c8871f0682 0x287434b86370c26 0x255431d88fd048a)) (q (w 0x13c49b8f7d0c5e 0x142404042459eca 0x3ebc7b28f7d048a 0x2040f78f7c8103) (w 0x20628b8faf1eca 0x1ec6268d490735 0x70c34288af18ae 0xa2c6f541ef9552)))))))) (q (q (q (q (w 0x14267a68df6848b 0x1504338817910d1 0x81c029876f02f3 0x1b6c1784517816e) (w 0x287478c8c391c0a 0x145c38f42f183de 0x81434b8955019a 0x13c3098a1d0c5e)) (q (w 0xd3c2ec88e88a2f 0x2d9446988cb01fe 0x1a6438f8f311caa 0x13c49b80530ede) (w 0x1b643b38727091a 0xbc448685170ed2 0x3ebc7be80811236 0x32743b4813d1eca))) (q (q (w 0x246c178890d0a2e 0x3ebc7b28f7d0102 0x12242b18c728adf 0x16564b48f088b23) (w 0x33478e881111d2 0x16442468019162e 0x1c7c38d85190eba 0x15bc226828d0d32)) (q (w 0xbc44868517193a 0x1dbc029804f126e 0x246c7b28faf1efa 0x176428242f18102) (w 0xbc41a080530ede 0xa5c2ae45179eca 0x2944698381126e 0xd0448d876f0a2e)))) (q (q (q (w 0x324228bc08105e2 0x3df44a180cd09ea 0x2f822aecf65009e 0x246c2ae829702ae) (w 0x204178834100a6 0x243228bc51711d2 0x3df47d7851703de 0x315a0f7c0811eca)) (q (w 0x15767c284f700f6 0x412474e8f831c09 0x31a4308855d118e 0x70c0f786370c66) (w 0x3df41788517121a 0x2060408faf1eca 0x11ea0f7c1c70015 0x24dc4698445130e))) (q (q (w 0xd041a8835311d2 0xa5c3ba8a6503ce 0x2040ab805312ba 0x14f20f3cf651f5e) (w 0x234c24f82f1932e 0x25c05b80a51286 0x1b820f3c48903ce 0x196228bce3d048a)) (w 0x148c2a485a70316 0x1c0028f7d0ede 0xabb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,218254266155014),(9,436942997974509520757781986631871029714958),(12,1139530017031069743),(15,127242025171212126428184583),(19,1785979),(27,5132031519879907430918933972140176),(33,1139512970843340923),(37,62871559003804801206173836),(39,16980517057),(41,33),(48,36556285207443444082429796417678991391),(51,128451098641342737766514699),(53,869298094189404320),(54,606657118029074885454175879307),(55,1139543212648169641),(62,123705326968860),(63,15717511525130361974661126),(64,16175153275),(67,65288783350142316842197135),(69,72845898136035275971076235),(73,119860794843279),(78,16175079553),(92,7121271973750913630353),(93,747749031365354599011531972622),(95,87420973490319),(102,1139543211372970062),(108,6420237140058287759494),(117,455616342465303220894911594641),(118,316949526353249152783937167374),(119,56826413324833400558870668),(120,209465556025454),(121,96768768565387),(124,1058449279075737739),(125,123708011520153),(127,116011966996633),(129,4746598883509989897574609851596936),(134,304567404216896082756392714265),(135,15827882929327587328032),(139,2140056527770289782790),(141,4178532943773685800322839890747418),(150,9335137987568445546688),(158,1139543212782157992),(159,36558171682014199202284711022618157201),(160,134700644655253),(163,9335137998013872963760),(165,1139543212648005808),(174,129206173646957),(176,94904624852840719457837085),(178,1657386792527863881),(185,114362766901326),(186,61661563237000152861581448),(187,1085470876840091821),(188,63172203822505751388356622),(189,4198961449949416309056571259936914),(190,1013430875927584921),(202,97318524493936),(206,1751932692720738310),(207,1824007878944710662),(209,1824007880823758854),(211,27202970957311885690724358),(218,65289410557456870878118033),(229,100949364577342809379823647),(230,1058466869248352379),(231,123709286916303),(233,981886983952621703),(237,272361317486784133336708333585),(243,8633981524246461276191),(244,626470204098413799939908108432),(245,557138306314228841378277933192),(246,129755929460842),(247,986391133134405766),(249,1058448728514699406),(252,316949526353321210379183185946),(253,369333654499090446),(257,1058466322848489614),(258,132505983983792),(261,166076073260862727225033387621840370876422),(262,1288047087694594070),(263,1288047087694594062),(264,1288047087694561294),(265,1288046537603203086),(269,716158662683549838),(278,1058448728715944075),(286,123708481183889),(287,14564294680),(288,36876296074708820523458577),(290,139100771688618),(294,111611974221965),(317,2821345113618317567953172514638161029096390794),(322,222104838832168),(335,235308374245486),(339,106115422724249),(340,108816532138537039744794694),(342,3568508561318233475046334014597286735756050442),(344,25390246441296929262764041),(353,109413823348873),(355,70427603630808318149271692),(356,596752387165532642202975674513),(361,470971068715957709050571929408098990768134),(362,17531121683048928624328710),(374,9335133493865228181704),(375,1288143304626659342),(376,954876933744763022),(389,1085497266461343889),(392,1013416031379906705),(395,188022998482969),(404,3288653839),(405,932341340871843987),(411,788223404620783751),(443,132504104632497),(450,1085481872761684135),(451,1139513521874526272),(452,1080969475564880016),(453,1072112596985298899029545238550),(460,1139516821147631786),(462,12987516701834195173408),(466,940873120095352185220413956147),(468,386576056749472643801173466243810168381466),(469,940931148534693687421135396896),(471,7707632599821125173400819768852552),(475,5132043903511762050329466895646862),(477,9335137987568378314910),(478,132505111232681),(479,12987503193784427610144),(481,183623811194894),(495,792320315381066004991593152541),(496,1761971232139130753043492384729737941454413838),(497,1013416031648391321),(500,626459019985033346628990541982),(508,477900472245896686752781566001),(509,515044718053547161499015979144),(511,16913277057),(549,990910672861274191),(557,2231211147835163439993893148663825),(558,9335115456924515459218),(563,4722915982503230095382),(564,14564368480),(568,1139543211977072800),(572,391221394537428018383133343761),(578,220457719136328),(589,1504246261308596231),(597,108816532138537039744532518),(598,579403694313005906689777729553),(600,307046308122842571799582539834),(607,936862535235526801),(608,1139539912905318602),(611,869282149592932502),(613,139102986313901),(620,38690127525986883980230673),(623,32039412254177976394006534),(626,130870942632533442089451537),(627,9335106467319594516684),(628,990912328303599755),(630,3894680736123664311612402217254943),(631,129206509232267),(632,2495016185017879640472066998927391),(633,1053963823470985419),(634,139102919450829),(642,16980516928),(644,8892344070006086434985),(651,9335133495515435073723),(653,8080525187430506422427),(655,36874451373270504814387225),(660,88521357533212),(661,12322920481182758551622),(662,12322920481182758551566),(663,12322920481182758518798),(664,12322920480632667160590),(674,4612095886679368613917),(686,38882657306572687655633975189721833494),(687,188022998556697),(696,72845344589573134576918664),(702,11585037196439035658266),(704,1080987069898670224),(705,1008923428546789520),(710,123708011454480),(714,15237366415095322894361),(717,123709823779017),(723,8634062628074497917066),(728,8301994203254759858316),(734,188022394601542),(735,188022394601494),(736,188022394503190),(737,188021991850006),(740,1058466323519627465),(748,38688024520588092212715534),(750,123708548259985),(752,542278793643060787966204182550),(753,113259361722383),(755,4501514496481178279968),(757,12765628834750780792858),(764,16174817404),(766,12765696388745191374874),(767,12765696388745191309338),(768,12765696388194831515674),(773,8117553796212875042955),(782,623994626214584623076549796009),(783,1837537373954220104),(786,1837521980522823709),(788,37480131907821365445066780),(796,121510733349021),(799,11142342353119804121105),(801,123709018079389),(804,1842005786189242408),(805,41875225666782005104206695762565955729),(809,38689205305889981880049678),(810,188022998581273),(811,279803768724178316658479456278),(813,86446239720617418101612566),(816,72846414644858892733243558),(817,702640711069343775),(818,38690127589032329954451478),(821,12987084341976316444752),(822,981870484633411611),(823,12987084341976316444704),(824,12987084341976316379168),(825,12987084341976047943712),(834,990912328102273183),(840,12322934001327489499150),(851,7637740269920173834383),(854,8634058125027579117706),(860,129758144053323),(864,279807396055062016701030105128),(867,70730241049204429214081162),(881,1135039612953428137),(904,9335137998013873062076),(907,963203791158416715666614861839),(918,16443482301),(923,4722659249832853717017),(924,188570002571286),(929,4722861937658635616335),(930,4722848401019082522671),(932,14352125403326904483898),(937,1058459725644046478),(943,96718788444595699669270545),(950,626471413208890032881357258924),(953,38690127670121865480101920),(955,8855364983774905630742),(957,233105056022638),(963,1572993),(964,213856219643910),(965,113813010628742),(966,216055242899462),(967,213308745809960),(968,2140056527771430879250),(969,222652312666118),(970,224851335921670),(971,224853617901608),(972,3449143),(973,1139534414742790297),(974,10588926520659726876686),(975,3547451),(976,7708226831593123118503808989888592),(977,218256548134952),(980,37478951172067865624117276),(982,38690127728653815886839840),(983,3481873),(984,3514641),(990,3514649),(991,3547417),(992,272361015070861788942319140878),(993,3416349),(994,3514653),(999,213310893555784),(1001,216059672625224),(1002,14905527725538191032378),(1003,15053101678127867445306),(1004,237503102533742),(1005,990912328437588107),(1006,3186987),(1009,3350827),(1011,202868486258798),(1012,4722915982500478402574),(1014,3547439),(1018,911162558709727166455712587793),(1020,76473450263543120840237209),(1021,231450956054550),(1023,3547447),(1024,3383611),(1025,32340979549718945017839630),(1026,70729023428980979902242951),(1029,134154915610729),(1031,130307833077937),(1037,3547457),(1038,96768768688296),(1040,138554237477069),(1041,3318091),(1042,222656742391880),(1043,157232310509594),(1044,224306009833544),(1045,10588980588047464284186),(1046,27808651491856696322809878),(1051,3481935),(1052,3514703),(1056,810744151738237070),(1057,9003096604688644841656),(1058,2810177),(1059,128104917229738),(1060,3449175),(1062,3514711),(1064,2842945),(1065,2842911),(1066,3514715),(1068,6899893027717902352523),(1069,38689205292378633242099729),(1072,190773858353262),(1074,34156139369260889183739936),(1075,4612181467718820233248),(1080,3383655),(1081,3449191),(1082,9335137998564300038289),(1083,1288065229636452377),(1086,1013416031648350365),(1087,3481963),(1088,869297544165040273),(1089,12766061196807749984282),(1092,4722915982503230095391),(1095,1139544862318485724),(1096,37782990583552574813896735),(1101,224308224491572),(1103,1504261105521393743),(1104,11585118278274758623261),(1105,96718788228419618752167965),(1106,2596457951153457568681282501050394),(1107,316945899096179477577526927377),(1110,38690238463189494574973020),(1111,1053958323832209555),(1112,7674696810111240904840),(1113,3383631),(1114,316949526353132057545364733969),(1115,230906032767086),(1116,563012083009585200),(1117,2596428236965737206653307278721056),(1119,106115020087453),(1121,711654513233231905),(1122,1080959577744744497),(1124,1058466323049865370),(1126,106115557032093),(1127,4722852930459380867114),(1132,12322906976431257542726),(1134,986404880787955854),(1135,1139516821147615402),(1137,132504104542368),(1141,264946673646399610962649014289),(1143,24181431311148993462222862),(1144,272370990074094800674102657038),(1145,132506251927705),(1146,106390195055573522862243872),(1147,940873120095352185220413923373),(1148,128653330341916),(1151,9298167934925336166493),(1152,38690127728644469165473830),(1156,128653464559646),(1159,12322934001327489499206),(1161,316941969902739716659048824849),(1163,106115422871725),(1164,14020088508102268911676),(1166,319412711566921236721759887377),(1167,9335151509361034428584),(1168,2085337483198972888604200134036792534960037920),(1170,128655343607866),(1173,3121505),(1174,6125797789633259066302055118618662),(1175,1139534414675697817),(1176,9335065931622265389215),(1177,128655746261056),(1180,869296444452176025),(1181,1085495067438227601),(1182,36876296218827307939725343),(1183,1909594969066029115),(1184,16107815023),(1187,14161445043),(1188,128657491091546),(1191,846779545021571211),(1193,106390195001530327400448017),(1195,9298172442926029996188),(1196,16108044399),(1201,113813011112078),(1202,16107552879),(1203,33247231138523453776453646),(1204,3383583),(1206,869290946692645017),(1207,170428060811295),(1208,1139516821147615407),(1209,932357836364963985),(1212,1013428676904624273),(1213,3383599),(1214,139103321661585),(1215,4501501003274817765401),(1216,170428060712991),(1217,227057742069870),(1218,38690127728651067040612378),(1220,38690127728671410220630048),(1221,38690127728671409952129056),(1222,1058466873409683663),(1223,70730204164734479723012267),(1224,977397681265098894),(1225,932356185352691847),(1226,563012083009781840),(1227,116562259992721),(1228,3547423),(1229,37480722275694266527842348),(1230,111526358554691710335696904),(1231,1058448728514674830),(1232,166029477404714),(1233,37783101309046414865981457),(1234,11806425149669892284448),(1235,235304079278190),(1237,932333094467477639),(1238,12987016787981636935697),(1239,1288061931101593625),(1241,86441775180659589822799886),(1242,11142315338119512449038),(1243,316949526353249137940463067158),(1244,1013406134097330321),(1245,272361317486802147735217848334),(1246,1288082821822488590),(1247,139104596893867),(1248,2596450506284220947786619171323921),(1249,1013416029701980302),(1250,1139543212648366288),(1251,1013430877135569050),(1252,316932297315451567319791353870),(1253,1013424278857834649),(1254,1085491219751624864),(1255,932341340871843994),(1256,3514721),(1257,13023977812529401692192),(1258,29319845686888028321480733),(1259,12953067617),(1260,869298093987979409),(1262,21270183535849124402519964961644871712),(1263,3383643),(1265,3416379),(1266,2580767),(1267,2596450520793212427627679212421152),(1268,76169447916704787734986908),(1270,1013431426891784399),(1271,1139534415280070816),(1272,1139534414675706009),(1273,139103322218696),(1274,9298240007366338158752),(1275,1139531664957218976),(1276,106115288629401),(1277,1139531116141191322),(1278,792352656434416219274722344992),(1279,3481903),(1280,2596420795723314992150918394544142),(1282,3578961115064979210271),(1283,38688024520591390814707734),(1284,23878351184415257025306646),(1285,8301904130713463300225),(1287,3383639),(1288,2066260533831104905230),(1289,106390195001530327132397600),(1290,576527825734328334),(1291,33248707035698430397202502),(1292,869290946961080477),(1293,1139516820342284448),(1294,139103053766856),(1296,3416445),(1297,3514655),(1298,38690127728671410220564512),(1299,932333094467485835),(1300,869293696008708264),(1301,932341891634380959),(1302,788217906391629963),(1303,986376289995923603),(1304,842261101920067731),(1305,106114953126063),(1306,1139516821147631770),(1308,13023896738389387689998),(1309,986391133402873998),(1310,1058448728581857446),(1311,70729687633364822512582806),(1312,842269348257251467),(1313,1062978718233223343),(1314,932341340804694166),(1315,1085473625686343855),(1317,3416411),(1319,33248411874256060661579793),(1320,1085473624679514269),(1321,1053956124741828779),(1322,38689684925745548155641885),(1323,1860115301447762033),(1325,720663361889624199),(1326,38690127728653815886774304),(1327,102265050898493),(1328,842269899086766219),(1330,272361317486784133336708333582),(1331,38690127728635671998545934),(1332,302090617444014657728374104078),(1333,3481969),(1334,1085463728604979342),(1335,1135039063399211180),(1337,94905289007684416478355482),(1338,96718788228417968880746513),(1339,716158662750707862),(1340,123708011454494),(1342,129756332163184),(1344,2066206490635576492054),(1345,104576584839118605343219741),(1346,8633918497494601515146),(1347,2176945508470663233542),(1348,1918659564040838266886),(1349,8892375592454631850127),(1350,55616823422433217888854151),(1351,57128423450335020332531856),(1352,2596420795723314992150918662979598),(1353,10201784459),(1354,869282149794267278),(1355,986394431937814670),(1356,986402681496264843),(1357,13356040359),(1358,936862532081139847),(1359,1139543212648112304),(1360,914333540774264971),(1363,76170591763467142023053466),(1364,990912328639144095),(1365,132505379938511),(1366,12416549017),(1367,15771852939),(1368,1058466322848465038),(1370,139104396075178),(1371,1058448728581857422),(1372,11142603614679313285167),(1373,986376289995858059),(1374,73753330406539092764852392),(1375,5132043911672011337238411058995371),(1376,37176867300126196687437846),(1377,990912328639144083),(1378,139104060407989),(1379,1139531663749259406),(1380,10551893412126692392977),(1381,96218677321870),(1382,101716906614955),(1383,896305464738883709021490470959),(1385,16443400338),(1386,103366643884202),(1387,1085481323139809415),(1388,554660311611782603133963960472),(1389,16443138194),(1390,1288079523354763293),(1391,87421443301514),(1393,139102986403949),(1394,139102985756733),(1395,132506252288176),(1396,1013416029702013078),(1397,1085491220020134095),(1398,932332543839166602),(1399,96217938935951),(1400,9298240007368082956458),(1401,1139544860908855483),(1402,1139542662825083061),(1403,1139531666299560123),(1404,111229919958444332773392464),(1406,932336942758183047),(1408,13577366650333239574576),(1410,121510599155912),(1411,936862535503962271),(1412,134704738697416),(1413,1013430876397363357),(1414,15101272268),(1415,995414828620832910),(1416,184176788586606),(1417,123709890977992),(1418,1058442130840871051),(1420,9335151511563212128460),(1421,4807354490248677177798248702009358),(1422,932356186829086879),(1423,106115020226720),(1424,132506252378321),(1425,87421711687819),(1426,123709555318944),(1427,1013416029701955726),(1428,9335137988667957174448),(1429,123709823721632),(1430,1139543212648243404),(1431,869298093920854161),(1433,12685041815),(1434,1425447),(1436,954875282531164297),(1437,29319845722916825407553568),(1438,12987016787981636993041),(1439,986376289995956366),(1441,1013412731167121555),(1442,1058466322915647686),(1443,12987061823978179133465),(1444,1139544861244612796),(1445,14020088509750865256508),(1446,120410617782426),(1447,1288046537804562457),(1448,1288047087694594073),(1449,34155069322960886986653713),(1450,1013430876196315281),(1451,38690127728668661374402586),(1452,4722848418613416312911),(1453,4612181467718820184138),(1454,27506161805062804009533446),(1455,3914960668636466746096121033211918),(1456,8634058125577939419334),(1459,11806479192865420607517),(1461,1135037413930541228),(1462,986391685037965471),(1463,11806492703664571146265),(1464,4722803375469108658198),(1465,16443154556),(1466,3357681261970483920902),(1467,123709622419609),(1468,104576031414278396255133725),(1469,6369414464686187078001509626396716),(1470,134702725243050),(1471,9298244509318241714380),(1472,10551803340134145040406),(1473,1842040971433844776),(1474,131953878491194),(1475,12765709902292852490266),(1476,114363102093451),(1477,139103993290957),(1478,788217356233130129),(1480,8670956116774760177821),(1481,13577312604388730871887),(1482,711617124334043162),(1483,869295894494912657),(1484,1139516820946149533),(1485,228707009511534),(1486,316950433490421310812246507549),(1487,1139534414675976345),(1489,38690127728650516680753178),(1490,4612122915974116999197),(1491,87421510336545),(1492,4722915982501082447894),(1493,36876296218842153225822233),(1494,114363102478471),(1495,936862535235395729),(1496,4746628607067401888468273053663386),(1497,1085491219147604103),(1498,316945899096174974526648746013),(1499,114363102478536),(1500,111225344855148633803726895),(1501,106114483200145),(1502,130307229155533),(1503,1058469621718966472),(1504,129207717552333),(1505,12765561280205473407007),(1506,1860057023237677103),(1507,123709354016928),(1508,1013428677173059743),(1511,1062978719307120844),(1512,869297544366366874),(1513,869297544366383261),(1515,1504264404458922058),(1516,95207631224151948569313340),(1517,10551893412126692425745),(1518,11806492703663765848089),(1519,86745150432799751211188272),(1521,93469629595694),(1522,123708816728209),(1524,1013428677374386335),(1525,124524082079556089233539101),(1526,981886983818403975),(1527,1288079523287638041),(1528,34155069322960336895287313),(1529,1139540462862344379),(1530,38690127728635671998578710),(1532,9335137998564702789831),(1533,106115489857593),(1534,106115288694956),(1535,12953526444),(1536,100949364658410351719751694),(1537,132505111232621),(1539,38990809517425549241425937),(1540,316946806196426601916638249030),(1541,15772237933),(1543,1139544860908806301),(1544,1135039063265091786),(1545,9298240006267497734348),(1546,12987016787981905813536),(1547,792729753094414482),(1548,33853944816845430664527916),(1549,224306882355276),(1550,87421443252359),(1551,1058466873409667279),(1552,1085473625619144864),(1553,9335133493865228107976),(1554,120960977551387),(1555,1139540462795325640),(1556,66499000248148281260236814),(1557,1139543212648267957),(1558,139103053611165),(1559,11806353092076122865689),(1560,5903674262249538666630),(1561,33853944816841031007174696),(1562,1085473625686147217),(1563,132506990485703),(1564,132506990485680),(1565,1085495067505336465),(1566,1012735901500022914025269682194),(1567,76473192180282118280691916),(1571,6775141881294957427093696311558214),(1572,1139543212648112327),(1573,1058466873409495179),(1574,76473192009122789901680778),(1575,1139516821147566234),(1577,12685041810),(1578,8670811975195317911691),(1579,102815746965650),(1580,139102919286941),(1581,1139543212648243401),(1583,846779546028187787),(1585,120960977633482),(1586,1085491220019675289),(1587,4612181450124486377504),(1589,9298240006266491060411),(1590,1058452027854921882),(1591,120960977158219),(1592,130304208887976),(1593,8634067138824843673804),(1594,9335137998014477091020),(1595,534854176828936409132123234440),(1596,526967339380736040),(1597,71031291772857638706069642),(1598,1085473625417687185),(1599,32038452888361113923944458),(1600,55497500151547131636335862188595544134),(1602,1013428676904345745),(1603,37782916796570231252451357),(1604,87971601793039),(1606,132506923425997),(1607,1085484072388919469),(1608,14564294809),(1609,106114684551321),(1610,1837521980254421017),(1611,96718788498638895130804256),(1612,11806479192865622065184),(1614,139102986395829),(1615,103366643843242),(1617,264946674421302480245042307086),(1620,309514329630174497402702397472),(1621,986403230916870298),(1622,869298094256513184),(1623,869297544769175725),(1624,932332544577454225),(1625,1135039063265075407),(1626,10551893430269708066841),(1627,1058466323519676623),(1628,120960977592525),(1630,91281500088041693728071718),(1632,1103511116020621519),(1633,127557845844085),(1634,7969894269181756645524),(1636,986399382491603098),(1637,114363102224523),(1639,4612122915974116933661),(1640,1842034374364004401),(1641,4868293345967603203088656224075916),(1642,114363101986891),(1643,526967340991578164),(1644,37781330205425513064038426),(1646,1080992017566744744),(1647,1139534415279661201),(1648,9298244509316631068873),(1649,316945899464992750864917856285),(1650,183632468238350),(1651,1288079525166710815),(1652,9298244509318241714379),(1653,869298093987979421),(1654,9335137998014946975950),(1655,7707632599821125195929263467536444),(1656,34156139369260888915304480),(1657,316941969902739739749866799121),(1658,130306356682952),(1659,1139534415279677585),(1660,1139534415481217205),(1661,1139531664957210792),(1662,106115489988780),(1664,139103322112160),(1665,1139544861915709645),(1666,2066260533831104929806),(1667,38690127728651067040546842),(1668,316932297315451567319791386638),(1669,869298093920878737),(1670,14228807859),(1671,123709622460623),(1672,37783433363960437533835293),(1673,9335151511563211866289),(1674,1139534415279677597),(1675,106115557187769),(1679,1058448728716075162),(1680,114852675792881974466011165),(1681,932341341542932614),(1682,37782879903088682849394720),(1683,309514329703889412803088572422),(1684,1747432393037717551),(1685,34155733468823776722681870),(1687,123709890822301),(1688,1013428677374443677),(1689,96718788228419618550841369),(1690,1819489987075645487),(1691,986403780672577695),(1692,851283146058317978),(1693,8892398110452433166478),(1694,1139531114798727325),(1695,2596309379305947784580073947013134),(1697,1058449279075868826),(1698,932356186829086859),(1699,96218677100678),(1701,120960977551507),(1702,1013412731167154318),(1704,936862535235526815),(1705,139104060448981),(1706,1058465773025312906),(1707,121510599188622),(1708,1013430876330533009),(1709,8892344072755133939872),(1710,106115020071065),(1712,869295895300268189),(1713,932341891634348177),(1714,1139516820207960209),(1715,15637733510),(1716,869295894964723857),(1717,103366643761299),(1718,576527828418945046),(1720,10551947455322220896270),(1721,1139531116342476954),(1722,846779545021571226),(1723,2596450506284257890817661898850330),(1724,9298023808193931870364),(1725,98416425255046),(1727,70730204160225930347012234),(1728,8782600304279088683250041313550350),(1729,102816082509963),(1730,96718788228419618215272465),(1731,360331404120547342),(1733,869297543829471378),(1735,986402131404865678),(1736,129207314800810),(1737,38690127742182208834232352),(1738,72543814313632103021019278),(1739,1013423729102020743),(1740,11806425149669288181785),(1742,1085473625619234989),(1743,176475374764070),(1744,131947905556497),(1745,1085486821436653744),(1746,1013416029702013070),(1749,120410080764043),(1750,120410080493661),(1751,14832787602),(1752,121510599155911),(1753,1824026575072108616),(1754,87421510402063),(1755,1414199006430928938),(1756,8302030243050049241230),(1757,132505111437488),(1758,139103322103968),(1759,123709823770784),(1760,316949526242514630302677254161),(1761,1612349146718060591),(1762,15637995654),(1763,720663362090942603),(1764,15772262570),(1766,132506990534857),(1767,106390195055573522660458525),(1768,132506923147434),(1769,4482873074791428872803505674772512),(1770,97318523633680),(1771,788217906391621767),(1772,106115557187752),(1774,57494242861606564464206278053574819871),(1775,47691186392692809901540700984007278623),(1776,8892344074954157195424),(1777,986399381686542483),(1778,1135039063264731306),(1779,102816753819818),(1782,1013423726350508177),(1783,1139543212648259784),(1784,139103992930477),(1785,842269349196808334),(1786,579412160262253579036209176718),(1788,188030313496598),(1789,1139543212648366256),(1790,12416508038),(1791,109414096011096783904923722),(1793,8634062630277010899082),(1794,986391685037899935),(1795,846779546699251858),(1796,510085402036187522577743298694),(1797,139100637470891),(1798,435806883542358030672054009992),(1799,3357681263619953197062),(1800,9335151511563211866284),(1801,76473413397078220452782240),(1802,6899802946928725049478),(1805,8670951612624504479882),(1806,71031291772860937777856650),(1807,129206173786287),(1808,8670811983991209574535),(1809,1139531664957333664),(1810,38689205310393584124633110),(1811,106114684625056),(1813,76471679376107095511482511),(1814,869293695941574816),(1815,106115490029728),(1816,123709286916241),(1817,96768768532615),(1818,1139540462124204220),(1819,1058466873409249419),(1820,111225898279992691584794671),(1821,166584602542190),(1822,1080994218401956011),(1823,8301904130713262031001),(1826,1139516821147680944),(1827,139104060137653),(1829,1085491220020134100),(1830,1139544862318485692),(1831,9335137992517053251765),(1832,38690127728653815618338848),(1834,132505379938449),(1836,19194429454),(1837,6126025545815589565057008316809254),(1838,38689684921224353523425302),(1839,1058466322915647630),(1840,1013423729169260689),(1841,1080981022584717456),(1842,15033630809),(1843,1139516820946280621),(1844,96768768655499),(1845,10551749296938616569873),(1846,1085491218744606873),(1847,106115288629416),(1848,128104850071694),(1849,8634058125027780444298),(1850,123708011675801),(1851,842269899086880907),(1852,6936818041062713122950),(1855,65288783476248604570755208),(1856,567622228614437842636289078378078121730074),(1857,1139544860841803964),(1858,129207314538635),(1859,12766061180315008196639),(1860,128657693171867),(1861,11807051216539154251808),(1862,1139534415481356435),(1863,1058466322848104590),(1864,15637995687),(1865,1139516820946329776),(1866,7600761199081552486428),(1867,8744810635517526139046),(1868,130305752514731),(1869,1020101282166840624599320100896),(1870,130307833176253),(1871,644085123645833263),(1872,8302012228651271651488),(1873,1062978717159375020),(1874,673463562802440916150167601159),(1877,936862533691826311),(1878,76473561115158093638336693),(1880,106113677910112),(1882,1058449279075877039),(1883,7342747322144660077729647742500879),(1884,62871780364736984255660168),(1885,8892393622246572556431),(1886,1013428676367556761),(1887,9335137998014611202235),(1888,14905532195049333653533),(1889,113259362263121),(1890,119857237434461),(1891,235304079278193),(1892,106115489980585),(1893,73753330447078637176291496),(1895,129758144192687),(1896,1841989291971141638),(1897,10604445719),(1898,990912328102273181),(1899,106692426456437832179646511),(1900,1085463728873414798),(1901,10551893420373096783894),(1902,8670811983992216232071),(1903,386605299826214757733571640212996262854666),(1904,869298093987963025),(1905,100949364581849157786263583),(1906,1824008982013501512),(1908,8080516174183870578843),(1909,1058466322915647688),(1910,235303877951601),(1911,8560302681626110263457),(1912,1139513522210095258),(1913,788217906391629969),(1914,932341891634380939),(1915,37782510950181810334679046),(1916,12323339334091253866510),(1917,1058466322915647623),(1918,238048025919526),(1920,1085487920612253835),(1921,8892389113150192607367),(1923,1013428677307007121),(1924,10551893420373096783897),(1925,1013428677374107801),(1926,157791126175766),(1927,9335137998013537452110),(1928,309519165850002337773950238764),(1929,213857092165642),(1932,9335137990317962666160),(1933,106390194929469433955590176),(1934,1099010814726447257),(1936,138548934615101),(1937,132506252443808),(1938,123709823328401),(1939,265740418715836455),(1940,11142477495743644295206),(1941,1085491218946269344),(1942,123709018439840),(1943,1085491219751239825),(1945,1823983689688825871),(1946,1139543212648169648),(1947,1085491220019667089),(1948,1085495068646301872),(1949,123709890707579),(1950,272361317486802147735217815566),(1951,129207314800779),(1952,129206173704365),(1953,72845455256526777952116878),(1956,1013430876397731993),(1957,86441553765684210439553055),(1959,70729023212772455338074150),(1961,302090617960550519438393475103),(1962,123709622460561),(1964,79172421034033),(1965,15705161839),(1966,65288783413194361027068039),(1967,986391133067272331),(1968,932341891634348167),(1969,9335137998014544224463),(1970,16913350779),(1971,16979935343),(1972,932341341542989959),(1974,10551803340134145040398),(1975,106113677393944),(1976,132505044066449),(1977,842269349196734606),(1978,272361317486802147735217815569),(1980,10589007612393806233632),(1981,7969754632302258978961),(1982,15705260155),(1983,34156102417216046910119953),(1984,139100906021032),(1985,1053939631262097546),(1986,8634062628076712738963),(1987,130305953980587),(1988,38689684921224353523425305),(1989,8855419025868774957083),(1990,65289410679062857111486612),(1991,12359895043470191624224),(1992,29319882544340230889340957),(1993,76472232728879262314872860),(1994,1103488024195727520),(1995,37782510950181813489213480),(1996,85770296369245),(1998,542281513947646485496000037004),(1999,1139543212647948381),(2002,9335119983611940306974),(2003,240187873746284357385298460678),(2005,129757137567868),(2006,98967926169768),(2007,15704998011),(2008,557135284479358203315394576518),(2010,9335151511563211907253),(2011,94909310753730187271462943),(2012,1080963428250927248),(2013,1085473625417654417),(2014,16912441403),(2015,16912957563),(2016,1058466322579603590),(2017,15200680128819680215100),(2018,869297544030847121),(2019,12483256411),(2022,138548264091771),(2023,869298093786652817),(2024,106114214764689),(2026,7121285486748886106257),(2028,1085473625686122641),(2029,9335137998012329345196),(2030,15772278923),(2031,10552519481752519049263),(2032,7315628093),(2033,113259362132049),(2036,8043618117555973234715),(2038,623992812456861765166590820506),(2039,990912329109110993),(2040,129206509461594),(2041,932333094467510411),(2043,8302025745498407338144),(2044,1013424279059169433),(2046,1504264403250454542),(2047,1917039),(2048,990912328101871750),(2049,7342534367140935344314497446002715),(2051,94905289075238411090255901),(2053,128105521250476),(2055,842260551761551505),(2057,846779545021571229),(2058,31074315051706080311163202030616707086),(2060,55616380669045303061651592),(2061,8670956116773820547210),(2062,58488323967005757609450488128906461213),(2063,1139531116342124698),(2064,1751928294137217030),(2065,1687623),(2066,1085463728873414795),(2069,4888595568657767060404891605606545),(2073,716158662683582609),(2074,1085496716705276043),(2077,1013430327245922507),(2082,130306893635789),(2086,986391685037818015),(2089,515044717463179285298995609736),(2091,114852565058373786924490781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1556528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111439684ed0e75 0x3a242098df30836 0x264429f85410986 0x250c06a849f0a7a) (w 0x14c4ae86130aba 0x1224273895502ae 0x145c723839b1efa 0x20424381e71236)) (q (w 0x13b60038f651f5e 0x354226840b1081 0x13b463987690c1a 0x246c28b8f7d1c8e) (w 0x3ebc040848703ce 0x122400385931eca 0xbcc145839a83cf 0x13b60038005189a))) (q (q (w 0x407c1db81cf15b1 0x169c56f8eab005e 0x344111821f11ba 0x24340e18c5709da) (w 0x3d947be848903ce 0x1c00280811f5e 0x28740408c2283cf 0x13b67b28f7d03ce)) (q (w 0x113420583370519 0x2d4c4698e470ed2 0x2aa4267818b121a 0x164c63189430b4e) (w 0x13b42458cb9208a 0x14c040895d1f5e 0x79c50e8007000a 0x1da219bcf651efa)))) (q (q (q (w 0x2dc4e4840b8836 0x24dc486835102ae 0x164c4a18bf31552 0x1dbc2458cb9208a) (w 0x14c040895d1f5e 0x3df40f38a1d000e 0xcdc48d8c231eca 0x3df40f38a1d0102)) (q (w 0x7140f741e79eca 0x1cbc34e891e838b 0x254c02488d283df 0x1fac47489d1030a) (w 0x35ac16589a1021a 0xd443b7873b0e5a 0x2692086c2970c26 0x8fc08643379b3e))) (q (q (w 0x7bc19b83d307b6 0x145c317829712aa 0x4744fd8ac31ae6 0x22bc1c783971af6) (w 0x2044ae8c4d1f0a 0x7147b2832100a6 0x79c0058f7d1f5e 0x28742748c22821b)) (q (w 0x1134170841683df 0x391c5508daa847f 0x121c0f381c50dc2 0x3ebc040810d03de) (w 0x8fa0f7cf7d1eca 0x240f7828b0736 0x79c0e28f65021a 0x32ba086cf7d1f5e))))) (q (q (q (q (w 0xc841798f831c16 0x3d940868937189e 0x3df47d781e7038a 0x38443ad845c83df) (w 0x2403d82e10c1e 0x1114627841303de 0x2047b2810d126e 0x3df47d781e7038a)) (q (w 0x79c0e28d82821b 0x3ebc086891b1efa 0x206c3af88d283df 0x14ac732883b1ef6) (w 0x112c33d8497142e 0x250c27b850f0e62 0x2044ae87750ede 0x47c092858700a6))) (q (q (w 0xa3420d860f099e 0x4ac7788413089a 0x3d940f7800b0c1a 0x3df47d781e7038a) (w 0x19544228b6e847f 0x243407f895511d2 0x27ec522848d09ce 0x163c2c3876f047e)) (q (w 0x3bc4146841b024a 0x18340958413089a 0x43448d81ef0016 0x3d947be81e7038a) (w 0x41143b1423f9f5e 0x2047b2823f1632 0x30f460d423f9efa 0x14ac2de85c309a6)))) (q (q (q (w 0x125c42e88b3141e 0xb863ba8549182a 0x234c1af89d312a5 0xb844a1878b0192) (w 0x4ac30184130836 0x25744ad876f0b0e 0x246c0e280530102 0x2c0858faf021a)) (q (w 0x255430981e703de 0x8fc7b28f7d0c5e 0x3242b2804a85c3 0x2541a0835f11a6) (w 0x106c226828d08da 0x12e3b784131de2 0x9ec723836b1f59 0x3247b985171a8e))) (q (q (w 0x39942a088d3201e 0x1dbc1ce867112a6 0x246c029808112ba 0x18dc309800b021a) (w 0x8fc7b2862f12aa 0x7bc49b82e11c06 0x3df47d781e7038a 0xa347c688e8812b)) (q (w 0x37cc6ab83d307b6 0x3964486809712de 0x35ec1cb811d147e 0x26643ff804b071e) (w 0x184404a88691036 0x2044ae82e11c06 0x7bc00581c500a6 0x18ec50e863703ce)))))) (q (q (q (q (q (w 0x24dc11f8f7d1eca 0x12e7d7810d1236 0x11146278abf0825 0x714086891b0096) (w 0x3ebc7b28f7d03ce 0x1c9c741404b8102 0x2dc6c040818912 0x88a04ac7750ede)) (q (w 0x1dd461440d381a6 0x19f42d78ff6821b 0xd7c5ef8bda83cf 0x2b5a0f7c7750ede) (w 0x30c178423f8186 0x251c306427b893e 0x18bc33e42e18826 0x231450042f184b6))) (q (q (w 0x246c3ba876f0cc6 0xcde4eb878685e7 0x3742066c04f0199 0x1d0480342e385c6) (w 0x112e3bf8dce873b 0x3b8a226c781192d 0x1914585445d8df2 0x139e3c1895289a7)) (q (w 0x2a0a274c77f11e9 0x1be40e544ed8e8e 0x143e3c18a128397 0x41122aec74b1f99) (w 0x1e141ef456f8a3a 0x163e3c18e9a87bf 0x37b22c8c0090d8d 0x8c42ec459984e2)))) (q (q (q (w 0x16865c588208463 0x1fa211bc2371225 0xb1430e45a78dee 0x8be1178c068b5b) (w 0x2a822d7ca0b0f0d 0x8ac69f45b780f2 0x16e60278f0e8457 0x2e7228bc5170dbd)) (q (w 0x122481545bb8efe 0xb2613182c88b7b 0x21622e7c6f31b85 0x98c09f45d9837e) (w 0x17a60048c54827f 0xfe22f6c6f10e85 0x15340f743f98682 0x9ee244827a83df))) (q (q (w 0x4a11cc23909e1 0x230c1f040138152 0x15a4063853a87c3 0x11943c3846c89e3) (w 0x17c610889691022 0x3d7a096c04f0259 0x1e0c6c941c7838e 0x17d6376892c8be7)) (q (w 0x17622bbc5770b79 0x8d40f745bd8196 0x8d61f387f883df 0x3422009c2430025) (w 0x83a121c0a5069e 0x6bc53b45d98e2e 0x16c00b81168bef 0x35741328cac802f))))) (q (q (q (q (w 0x258c67a853a8bf7 0x181e136867c8c07 0x18760e18261138d 0x3fa2109c79d0425) (w 0x2c447fe46338cda 0x2dc0c882128c6f 0x379419d42138df2 0x19361328a188c7b)) (q (w 0x45a32cc1491501 0x19761e883cf0742 0x197e3b48af908f5 0x83a076c74701d9) (w 0x20445b746639ef2 0x1a560a48a088cdb 0x1842353c6a7067d 0x2772363c60f1b5e))) (q (q (w 0xc2461946d38846 0x1c5e1d38ec08dbf 0x1cae3598c710d75 0x15a42788ea11e0d) (w 0x9547f9472d92ae 0x1d0e2b38cca8e7f 0x24d20fcc6f303f1 0x2c4c6ca47478dd2)) (q (w 0x1dc44e0475d931a 0x3b144af475f8eea 0xa3c14b8be28ed7 0x17040a788e88ef3) (w 0x117a3c0c5c51922 0x1e761dc828d07d6 0x255441b890f12b9 0x1e045968b0d1096)))) (q (q (q (w 0x125c26785a11f7e 0x9c02584eb1286 0x283c42e850e8f4f 0x14c586878112aa) (w 0x16842e2849712ba 0x1e9c35986cf004e 0x12a2d0c04b1f7e 0x13063d38fbf0982)) (q (w 0x130626085a11285 0x9c31d81cd0085 0x3a4a0e6cfbf0096 0x3efa2d0c36f07ca) (w 0x1e0602580271716 0x12f44328b451285 0x12c013868f0986 0xfdc61789368f4f))) (q (q (w 0x206c3ff83cd1252 0x23a40a78b4710d2 0x1cec1e983e507ce 0x184c35e895d0f4e) (w 0x1d9c74187651c9a 0x1304394804b004e 0x33721fbcfbf00a6 0x9c4a180cd09d6)) (q (w 0xa242608fbf0096 0x1ece34b8dee8f4f 0x334462385011175 0x21b4437882317ae) (w 0x22cc43886870d06 0x152424b87750ede 0x217480e846c8d0f 0x24dc47e86871022))))))) (q (q (q (q (q (q (w 0x129402586a10ede 0x1e9c3d9895d0d3e 0x114c1dc873b0d1e 0x9c02983f70836) (w 0xa240e6804b1f8e 0x13047df8729073e 0x33e47278eca8773 0x1ca41dc89551e76)) (q (w 0x13047df80270512 0x2d442758c248773 0x2664486857f11d2 0x2254130827504e6) (w 0x1af436b870908be 0x130c2468c270102 0x19f433d82250a82 0x9c3ba876f1e76))) (q (q (w 0x1e042608fbf0096 0x1a3c4ae83b9039a 0x3f746b1901a87ef 0x3202261c57b0b0a) (w 0x172c44584ff1166 0x33c45c988651812 0x307c4a184970a92 0xb0424082250986)) (q (w 0x1e74146845f0576 0x165c04086bd0dae 0x1dbc2468a1d184e 0x1a847e380270eea) (w 0x7343c08fbf0096 0x2554347895d0772 0x26fc35a43f787ee 0x1a7414686d70e5e)))) (q (q (q (w 0xee47df804b07ee 0x1dbc0a78e2487ef 0x19c404b8ba68987 0x1fb442e83330bea) (w 0x18145eb883b1166 0x1dd43b7872b099e 0x374a2bdc5490c26 0x1dbc029893714be)) (q (w 0xa5c2bd45f5839a 0x25744a1873308f6 0x246c4df8fad0596 0x1da4317895505be) (w 0xee414686d7061e 0x406c0138fbf0096 0xee414682e505be 0x19ea172c0270096))) (q (q (w 0x14ac4aa85411e76 0x125c267877517ae 0x9c02584eb1286 0x1b5c17286b48af7) (w 0xee47df804b051a 0x1e74399876685cb 0xb947df81cd050e 0x206c52f8c2e8d0f)) (q (w 0x18bc4aa8b4710d2 0x24dc02986870c26 0xf4c1f783eb11d2 0x3efc17281cd004e) (w 0x8940268c7687df 0x21742618c1511d2 0x250c4598549092e 0x255435984eb0af6))))) (q (q (q (q (w 0x9c309862f0eb6 0x130e0e68fbf0096 0x209c0c282151219 0x31dc0c58141044a) (w 0x73407f804d0c1a 0x318c2bd883b1332 0xb943c0848d0986 0x9c39d87270772)) (q (w 0x13044ae83f707de 0xa6c48d41419f7e 0x3f0449b80351b32 0x6f410a82171386) (w 0x12e44698ac9121a 0x15d43068225098a 0x25542c38b2b0cf6 0x23a40a783170b86))) (q (q (w 0x206c4cc88490282 0x250c41d8835092e 0x130c63184eb0af6 0xfbc39d8727091a) (w 0x9c4ae83f705ca 0x1e042608fbf0096 0xdb47ed40358772 0x30e435a8fad061a)) (q (w 0xee401a86cf184e 0x9c0258fbf0f02 0x50602d82ac806b 0x61a10ac36d0779) (w 0x55c5c0429b808a 0xee61278b3e85cb 0x152430f88f706c1 0x12bc1d443ef8a8e)))) (q (q (q (w 0x4cc18181e08753 0x121441487b50f2e 0x190c2ba823c8267 0x337c5958b0883c3) (w 0xb2c35c423d8c8a 0x24243748fa48607 0xd043748f9287ef 0x12163b8846f1146)) (q (w 0x239c6ee885317dd 0x1ba448588fb1296 0x177458784cf190a 0x18bc32280c91cc2) (w 0x27cc2b089650eea 0x266441344b99282 0x19147c58ddd10ae 0x27bc11287750c5e))) (q (q (w 0x13064a089f30976 0xba41ed84851709 0x8ec5f487471a8e 0x14dc24f84bb11a2) (w 0x12e447d890b0a66 0x2504377896513e6 0x4b211dc64512b2 0x12162b384710cea)) (q (w 0x12862798c490941 0x1282261c6f71235 0x18bc11d8485890a 0x239211dc8571036) (w 0x239c37789f31892 0x12163178484898b 0x348c0cb82e9124d 0x242c24f823b0bfe)))))) (q (q (q (q (q (w 0x27cc47d894b0982 0x12144ac894112ca 0x1dd431786450c26 0x24bc485423b899e) (w 0x2492242c9410982 0x206c2368421082a 0x24cc0c985ff10ae 0x263c4a488f91d12)) (q (w 0x27143b083f70682 0x27cc25e8c371e72 0x11c4112827304b6 0x131424284a10ace) (w 0x190432286130476 0x133c3ba87710c5e 0x1ba44ae423b8dd2 0x25a45f58924890b))) (q (q (w 0x2c4998d711ad6 0x2c1c067837107ee 0x1bdc4a488f91236 0x27143b08341131e) (w 0x27cc6e28c371e72 0x2ecc29d8225012e 0x1904322856708e2 0x121411d87710c5e)) (q (w 0x3d6c3678bf88477 0x3d6a11dc4850476 0xfde317864118ea 0x148c2b385b916c1) (w 0x8ec317864107ee 0x242c6ef8d7087ef 0x191437488fb1296 0x25946a887750c5e)))) (q (q (q (w 0x14f404b8539099e 0x250411d89f30ac2 0x27c446144a187ee 0x15846a884a1044a) (w 0x25044b289f30972 0x8ee322823b07ee 0x361a1fbc45307c5 0x24a2250c0a906a6)) (q (w 0x288c43b44b9993e 0x24dc14f88e90326 0x32141ba8599121a 0xdd44cc8fde853f) (w 0x17fc3c3885704c2 0x23f40cb802714aa 0x135c0f644c1929a 0xdd465e41ed899e))) (q (q (w 0xd0414b8a550f0e 0x246c1b18786898b 0x292c3f684c51736 0x148c0f685ff10ae) (w 0x7b60cb830d0632 0x1e1c49b8ce312b5 0x13161a083631be2 0x133c13086b70959)) (q (w 0xa7c260838911a6 0x36f402984c51236 0xc341a08943019a 0x18bc4a680270c26) (w 0x8ec32289f311fa 0x184c0f683190996 0x23f4317894d004e 0x12e4265823b0c8a))))) (q (q (q (q (w 0x7b618a830d0516 0x14b2145c8610bd5 0x7b423f429f89ae 0x2ce41fd430d88ae) (w 0x20ac106431986f6 0xfee1688d068713 0x1c32256c54d0fe9 0x1d3433844b986a2)) (q (w 0x206453589d10e1a 0x13062378e51102e 0x13160cb84211a0d 0x13ce129825d1d29) (w 0x1c7a299c4a91051 0x176c5df4537908e 0x2aac6dd454d8baa 0x12cc4cd457b891a))) (q (q (w 0x12d44ce870e8b33 0x75c07245b98966 0x155c3d889d109ce 0x170e3bf88ac83af) (w 0x23f42eac9af1219 0x1a7616889a08d0f 0x172665b85c90919 0x169c75d83351235)) (q (w 0x1ae604b82cb0d62 0x2c2a377cbd90809 0x1bc1c1472b9a5e 0x416c43839e6a) (w 0x63c787910fba 0x82429784a90cd5 0x269c512883713a2 0x341a104c5470ef6)))) (q (q (q (w 0x1aea335c9851e4e 0x12a399c6b31636 0x9244c54747956e 0x296c59f42498a96) (w 0x1f9c71c475b835e 0x2946c047818dda 0x1e7648688d30f23 0x6023c8c34f0f21)) (q (w 0x21dc47445a58b4a 0x3e0c08147a7921a 0x1ece3c887d88207 0x2a72156c0ab0559) (w 0x147410047b58052 0x1692048c091063e 0x114266431f8b56 0x89445d4045893e))) (q (q (w 0x1d8c4f7841b0d7a 0x16a465b835f0ece 0x15a40e7898d11a6 0x9c2a087751e76) (w 0x347c6bc8d42893f 0xd443768e50899b 0x1c341d386488a3b 0x2bc435a45a58eaa)) (q (w 0x1d6449586708b53 0x19263bf86ff0e02 0xd341428f330b4d 0x1c06168869d068e) (w 0x39e42de82e71a71 0x1d5612f8ef28b7b 0x18f23bfc097156d 0x18f61748ab706e2)))))))) (q (q (q (q (q (q (q (w 0x256a3dbc30f1039 0xe475247bb9602 0x1f1e1cf828c8073 0x120458f8c212015) (w 0x1f9676b86708fa3 0x3b3c4bd89a11235 0x11b435e82ff1022 0x1e3c66884331176)) (q (w 0x1dd43b783d507b2 0x302c38647e78096 0x218c4a18a6b09d6 0x173418b8673092e) (w 0x9c02587750ede 0x27c76847e980a6 0x234c4868e59104e 0x1fa4474826f04b2))) (q (q (w 0x1fa60298969141e 0x222c33886130cbd 0x11f41a087e910ba 0x1f9c49b84451c8a) (w 0x14c3ba876f07a6 0x17941f987490fae 0x23f402586a10e96 0x197e013803518b2)) (q (w 0x250c48d84a111a5 0x2c346598ecf12f2 0x2c4c31686fb0096 0x1dac14547e7804e) (w 0xa2e4a6802707fe 0x178c37c8e3b065d 0xf9456647e99286 0x1fd623e847f15aa)))) (q (q (q (w 0x273433f8e9f161d 0xd041ff80270ace 0x202622c887c8ff3 0x8f42d8808d0ed9) (w 0x191433f8be51c62 0x11fc22a8bfc847b 0x190a2d8cb1f0902 0x16c41a0870d0a82)) (q (w 0xffc3bd8a6b0d7e 0x257c39e895d0dce 0x15041af88b88b63 0x190e0f0864311a6) (w 0x9b41358f59126d 0x20561ed87ac8edb 0x8941ff873d0de2 0x95447e843711d2))) (q (q (w 0x10dc40a473d92be 0x2c1a40fc95f11fa 0x26ba410c4eb0ace 0x207a411c90d1446) (w 0x1e1c0ea80530dea 0x207e7df88e9126e 0xba42d48de51d69 0x20ae5ff8a468b53)) (q (w 0x97406e84eb0dc5 0x381469b821d1bb2 0x1a641464831989e 0x144c27c8c6d106b) (w 0xddc049871f0e3a 0x154460183ae8127 0x22ac68885d30a82 0x256c5e286f31a4a))))) (q (q (q (q (w 0x23f446980930d76 0x964129825d11d2 0x9c19b83771236 0x257c4aa894d0c32) (w 0xddc418821d189e 0x6ec5748009000e 0x6ec091822300a6 0x2622049c9470736)) (q (w 0x255419b88319cca 0x186c422c6f71083 0x894130825912aa 0x11f447e8027129a) (w 0x10fc1d88d611c0a 0x35d2049c91b0126 0x2324013484b84c2 0x3742d3884f8096))) (q (q (w 0x240918223012e 0xec47038947000e 0x255419b82cb1236 0x1ac12e840d1096) (w 0x2402429c0930812 0x33cc4a14859852e 0x257c26784eb0c4e 0x12c01380370d8e)) (q (w 0xddc1cb84c310b2 0x234c429847b0682 0x894129825d11fa 0x212c4aa833700d6) (w 0x24c165840d0812 0x139c4aa406b9236 0x2744307884b0c26 0x1c3f584cf18a6)))) (q (q (q (w 0x38241a9832f11de 0x1bb44698ec30bc6 0x17a448d806b12ba 0x9c029804b0386) (w 0x2ccc10e40939286 0x102601381c31aea 0x24c00382cb1b15 0x9c0e185e91c12)) (q (w 0x24e204825d0096 0x213c747812b15d9 0x9c0e185e90126 0x3ee423d40938096) (w 0x102412e847c8813 0x1ac629839b0762 0x6ec12e821c8813 0x17a61a98a14881b))) (q (q (w 0xcdc206884b91a6 0x2ba41118955012e 0x24c20481bb0246 0x1ae48d806b12ba) (w 0x23a416581491ee9 0x25544af8b9f189e 0x213c50a87830efa 0x24e1a986ed014a)) (q (w 0xa5403f87af01c9 0x29941ee83d70f9a 0x23a40a48d051db6 0x294136827311fa) (w 0x2b0c0134409844a 0x103632b86650c26 0x184430984cf114d 0x23f4329894d0c1a)))))) (q (q (q (q (q (w 0x10340a488e904ca 0xcdc3768225014a 0x250c761840912aa 0x246c37683530126) (w 0x49c085890d071e 0x89403588d30256 0x19c422188fe8813 0xf4c42e847b1c8a)) (q (w 0x29476d8a1112d2 0x199c4a1837711a6 0x24340ab8fe3066e 0x3bbc306440d844a) (w 0x269c14680270d32 0x288c6ce847b013a 0x5246828edb07a6 0x10344aa827311d2))) (q (q (w 0x49c1c789430df2 0x243446980a50256 0x10361cb8377044a 0x34141e98d9d1069) (w 0x8941398f3911d2 0x1bdc533465386ee 0x4ac42781570caf 0x194c4aa8337024e)) (q (w 0x894204895d081a 0x234c0528397071e 0x102648d806b121a 0xf4c4fc8d0511d1) (w 0x25741bb8c210902 0x24e02980a50126 0x1f2c3cc829707a1 0x194e0a48edb081b)))) (q (q (q (w 0x132402882bf0901 0x23a41f6817f0306 0x24c4a180530ca6 0xe3c48d88d30812) (w 0x49c003806b121a 0x47409583970246 0xfb47ea80ea80a3 0x3f5405c409384de)) (q (w 0x250c0298eda8173 0x2ff2075c149109e 0x210205cc0b91f8a 0x18344ad86130de6) (w 0x250c5f7894d1192 0x255419b891b0cca 0x269a0bfc8e90292 0x246c0bf8a230dee))) (q (q (w 0x3aa0bfc955066e 0x9a447e817f081a 0x52405c822504ea 0x474028809311d2) (w 0x49c09183970256 0x1ac486838f1236 0x24e206891a80a3 0xe2a05cce8f1285)) (q (w 0x257437687d9052e 0x84405288d30702 0xd0411281490126 0x1ac486847d08f6) (w 0xec4629891b071e 0x2e2075c0510736 0xb2c79e8097016e 0x1dd4025802718ae))))) (q (q (q (q (w 0x2942c689548247 0x24c0758211066e 0x89423d83410246 0xe3c48d814908fa) (w 0xec4629806b121a 0x195a075c0510736 0x2940ab8053066e 0x1faa093c90d11a6)) (q (w 0xd4c31f89bb03ae 0x55c091417f814a 0x9bc093847b0682 0x255423e8053121a) (w 0x246c07588e907c6 0xe6c1d88c5300d6 0x55c5fa40eb80a2 0x49e029818b0247))) (q (q (w 0x1bb44ae838108f5 0x55c0494127824e 0xcdc09388d31cd6 0x1ac486838f1236) (w 0x1441cd83b118a6 0x49e02980eb0316 0x23a40a480930419 0x14c093895507c6)) (q (w 0x314c035890d071e 0x3ac0c580510736 0x5242068b4e8127 0x150477d8fe2824f) (w 0x25a4313885d0ce2 0x234c01b8e6b12be 0x23a41f1826f12aa 0xe3c48d847d024e)))) (q (q (q (w 0xec4629806b121a 0x1dbc0c580510736 0x6e447e81c50096 0x14c0758093004e) (w 0x314c1cd83b108f6 0x2e5c6ec403780a2 0x9bc7e289f908fa 0x2fc60e8e1480a3)) (q (w 0x2b7c263406b9462 0x12c013822d0386 0x37644fc8a8c8127 0x87a075c2590882) (w 0x25740df877d1d3e 0x3ac4af88e30016 0x24c1a084451bb2 0x964649847d1462))) (q (q (w 0xfb415380371236 0x3ae14b89668127 0xd046ec88e312ca 0x8a41f68c9308fa) (w 0x243405282a711fa 0x246c02888d30126 0xd4c51c84e6845b 0x1a640bc871e857f)) (q (w 0x1bdc14b82bf12ba 0x376423a895f0c4e 0x24340528229088a 0x1bdc0754179866e) (w 0xd0448680a50452 0x9cc4aa817908f6 0x1444698093045a 0xfb448d82a711fa))))))) (q (q (q (q (q (q (w 0xd341d0800080a3 0x1f041e883cf068e 0x1f2c3cc86ed14ca 0x12c35082970422) (w 0x23a41f9814914ce 0xdec6b440018dda 0x189c14b82bf11a6 0x28d46ec895f07d6)) (q (w 0x2f4c0e18b6d11fa 0x20c2049c6ed004e 0x2ebc4a140eb8cce 0x262c2f9848f0a82) (w 0x199c4748e65062e 0x17a446988b71092 0x448686ed0126 0x19f45aa8b0c8127))) (q (q (w 0x1a04672894282f3 0x37e2114c2611e0e 0x2c3431686410e5a 0x212441c82290b8a) (w 0x5e40f088b7134e 0x176c4bc422984c2 0x5e411480271626 0x1b943f3422984c2)) (q (w 0x9c0e1893118da 0x19f45e4895d0096 0x285413086810a82 0x212c48d422d9236) (w 0x2f0401342a792ba 0x8b458682a70096 0x255411488d306a6 0x243437680370126)))) (q (q (q (w 0x246c028895d0002 0x602888e9029e 0x3dd2049ce2f1959 0x2434469814906a6) (w 0xb2c049826104ea 0x25544af8399088a 0xdc00083370efa 0x2574376805111d2)) (q (w 0x2db2000c0531236 0x189c4a6895f088a 0x9742f142298c36 0x9c0e1821f1d1e) (w 0x2a52116c0970096 0x3ac11488fd035a 0x1bb419b8053045a 0x388c3b540eb812e))) (q (q (w 0x11143fa42a78c26 0x10e41d242bf84c2 0x1c943ab4347872a 0x2ea41eb83dd0e2e) (w 0x1e4c44b87f7068e 0x16242c5805f0f12 0x215451085fd0bfe 0x257c1ff89a71736)) (q (w 0x253400682a7057e 0x6fc005814311fa 0x984116818b0386 0x369459389c31a9a) (w 0xdc1f980eb12aa 0x2574376805111d2 0x17e00080971236 0x110c5fa818b0825))))) (q (q (q (q (w 0x1f644cc8bef11fa 0x5244ae86ed006e 0x246c02f890d00a6 0x2534013805111d2) (w 0x25546de895e81d7 0x2872116c3370efa 0x3e540e28af304f6 0x9ee2228a351aca)) (q (w 0x2fd402587531825 0x36b43ac42bf8316 0x2e6c35f85b71442 0x10fc025895b150a) (w 0xafc2098e8f0836 0x8b4075827b12be 0x25c4ae86ed006e 0x250c05288d30292))) (q (q (w 0x17c48680b700a6 0x144474891b0002 0x256c078891881d7 0x104c747841b0096) (w 0x25744af82bf0c4e 0x20424640f1866e 0x2fd402587530406 0x3c42228a350316)) (q (w 0x26dc4a640f1866e 0x23f419b80f1004e 0x3ac13a826912aa 0x2dc469894300a6) (w 0x17c48680a50292 0x25743768001012e 0x14447480371236 0x23f42218ee08003)))) (q (q (q (w 0x1f644cc894d17de 0xb0c083405f804e 0x2ebc12e80c71ad2 0x3c62218fd881d7) (w 0x17a13dc27512a9 0x15ac075890d0dee 0x195a02fc8e90702 0x23a415fc0a50292)) (q (w 0x402f88d3004e 0xb0e112891b00a2 0x9844aa82291089 0x14401382c3121a) (w 0x23f4112891b006e 0x1dcc2a083bc8453 0xafc48642c392aa 0x23a4112822904a6))) (q (q (w 0x402f88d3004e 0xdda02fc91b00a2 0x8a623f847d07ca 0x246c02880271089) (w 0x110c7ca8c0e857f 0x184c30c82a712be 0x30844a68955057e 0x812153c00100be)) (q (w 0x19fc34084710ff2 0x17c48d82bf8ace 0x14c153405f8002 0x2dc533405f80be) (w 0x3762153c6f90292 0x8a6130822911c6 0x18644ad8ebf12bd 0x3f8c338829f0c26)))))) (q (q (q (q (q (w 0xd1e4a186f90bc6 0xe044ec8d171ad1 0x24341148955068e 0x20e44e88053054e) (w 0x17c4a186f9134e 0x23a448d8027129a 0x157a02fc00100a2 0x8a6337885d141e)) (q (w 0x399411486270bf1 0x14c00088e912aa 0x18b418c422980a2 0x30d433f8bc71bb2) (w 0x8a42bc82751842 0x17c00080f111fa 0xc661be850881e3 0xb2c0a482970f81))) (q (q (w 0x37645b68411121a 0x23a401b891b0632 0x18ac316800100a2 0x243408682a6868f) (w 0x17c47483470c3a 0x178c02880530df2 0x3c648d894301e2 0x3fb21a3c1b917a1)) (q (w 0x250c161804b191a 0x255411480530c4e 0x257c1a388fd1236 0x104c6ec837d146a) (w 0xb0e000805f006e 0x159c542869b1dd5 0xb0c07887431e72 0x10642098dd906fa)))) (q (q (q (w 0xb0e02f8001006e 0x12c4ad86f30fb1 0x478180f0869b 0x8344cc834d038a) (w 0x70c48682270292 0xd1c47e805111d2 0xb0c0c5803700be 0x399433940f19236)) (q (w 0x3bec1c5c54106fb 0x3c44aa82291286 0x25a44cc885d069a 0x24340a48227041a) (w 0xb0c0c581c3038a 0x246c02f834711fa 0xde02888e9006e 0x14619b809d12a9))) (q (q (w 0x1d9a000c001006e 0x17e32280379f2a 0x11ec48683d30cb1 0x23a418681ed04c2) (w 0x23f40cb8ea31cea 0x1da43208645161a 0x414b80531252 0x5240ed40f19236)) (q (w 0x9841a088d3121a 0x2ffc23e847b04ea 0x39d447480f10dae 0x3c648d829700a6) (w 0x24341a980a507c1 0x19f413a826111a6 0xa5c36a8761161a 0x52410941db88b2))))) (q (q (q (q (w 0x984469890d06a6 0x76c75141ed84ea 0x246c000892902d2 0x3ec47441db88ae) (w 0x114c22b828d03b6 0x3af414640f181e2 0x39d42ef83f708ae 0x200c1bd85e281f7)) (q (w 0x9841fc822d1c4e 0x201c5118bef121a 0xa340cb83eb080a 0x1164229845711fa) (w 0x256c16880270836 0x24a44a6877101e2 0x257407d88e91236 0x25541ff800100a2))) (q (q (w 0x11e446941db866e 0x11ec13a82610682 0xd4c475421388fa 0x9d413088d3121a) (w 0x3b0c1a08ca2844f 0x11fc6b289430bc6 0xf941468227045a 0x256c0ed821307d6)) (q (w 0x14c028895d01e2 0x1dc419b895507fe 0x253400089291236 0xd343f6869c80a3) (w 0x28419940f18d42 0xfec0d28a87052a 0xd1423f841b0e8a 0x1bcc07883410696)))) (q (q (q (w 0x1a841a687ed05a2 0x15e42d68f3683b7 0x11645dd85b1051a 0x65c0d088fd121a) (w 0x2c7c240841b07f6 0x234c37986a108fe 0x369448641db83b6 0x1a72109c18b0342)) (q (w 0x24a44a681db0682 0x9c350834d0fda 0x9841368fde83b7 0xd344cc81db04ea) (w 0x1bdc7c441db8d42 0x9cc13088e9121a 0x250a113c94d044a 0x1bb437c895d057e))) (q (q (w 0x1bdc02980ec8453 0x234c4a6890d014a 0x842ef81ea857f 0x6a40d58d5d0016) (w 0x53c57489c311d2 0x106c5fd40218286 0xcc4793866b1752 0x7ae3ec87ed065e)) (q (w 0x106c1e9866b079d 0xd04161c47f0902 0x7ae3ec87ff03d6 0x9c15f82270042) (w 0x156c58686068043 0x2c6cb87b51a5e 0x178c59389c31b8e 0xafc1138021012e))))))))) (q (q (q (q (q (q (q (q (w 0xf5c14240219252 0xa541488ba90346 0xcbc19882cd07fa 0x3ce20d1c7d90fda) (w 0x12044ae88cd058a 0x68c1a0835308fe 0x25c39f8adf11d2 0x84c0c58ae90286)) (q (w 0x23cc7fe895c8347 0x3744a188d31526 0x2ba404b80290346 0x20e4010818b0426) (w 0x234c4a68027134e 0x24a402882bf044e 0x89c114891b0002 0x246c000892900a2))) (q (q (w 0x68e23887f88043 0xf3c198801509bd 0x19ac1c980650a02 0x295469083d31a0e) (w 0x1dac4f4842d1142 0x23f40cb81db12be 0x1ffc3f6894d1252 0x2e6c51087d90f3e)) (q (w 0x68c7dc8dbd004e 0x8448d82270682 0x14426180011252 0x2f1c64741a38a46) (w 0x2574238856708c2 0x270c04b833106a6 0xf4c33583cf0286 0x11fc58f84810836)))) (q (q (q (w 0x253449488fd032e 0x9c3ec87ff0fda 0xafc11388d30346 0x246c000892900a2) (w 0x3ec20d1c4c30042 0x7ac0a18ae917da 0x65c26181a30bc6 0x89c15f802111fa)) (q (w 0x1444a680271252 0x2a22010c91b0002 0xb3414a8291073e 0xcbc198828d059e) (w 0x68e1a0837b06ea 0xa84474814d150d 0x1e220a6c28d13f2 0x134404287ab02b2))) (q (q (w 0x115c3b58a5503be 0x261416782cd029a 0x2c7c240841b1a0e 0x25c08581a308fe) (w 0x2ba44e1807103a2 0x1f1413a80df0286 0x1be43ec87ed134e 0x24a447e8197004e)) (q (w 0xb0a042c053129a 0x1c2a0a6c7d90ffe 0x2a1c1e782b302ba 0x341c4c2866b059a) (w 0x1dec53587d90ffe 0x58a0acc14d0682 0xa340ac841b07c6 0xe041bd837512ba))))) (q (q (q (q (w 0x74403b8079029a 0x369459389c317da 0x7ac04b80b5015e 0x76c4ad8027010a) (w 0x23f40cb86f904ea 0x3d2a03bc94d1252 0x1dc486808580a6 0x269c511894d1252)) (q (w 0x9d40f080270df2 0x25741c0820480ef 0x31c48680ed0dda 0x35640298b0f012e) (w 0x1dc4a185691e0e 0x24a448d802104ea 0x86028894d0002 0x68402986f70245))) (q (q (w 0x243402880271236 0x1de4a680011252 0x2be47e83ed1731 0x155c59e8bb51cca) (w 0x114c71740b592aa 0x62c0a6837b051a 0x3594110821f0286 0x2d4469825d018e)) (q (w 0x269c4e8804f12ba 0x4494891b0986 0x84028894d004e 0x2d64a1807700a6) (w 0x1cec66b82c10f8d 0x2d2c3ac87230a0e 0xfb423e841b062a 0x39942e382591926)))) (q (q (q (w 0x289451085c50b96 0x255430c8b9b10ce 0x5661bb848081db 0x2d44af86f701d9) (w 0x1444a680271236 0x1de03b80530042 0x253400080851251 0x1dc37c89a71446)) (q (w 0x21601380511236 0x7ac29681a51f4d 0x383c37c89a71072 0x126430d852709e6) (w 0x19544c4898b16e2 0x23a4732814f062e 0x1be44d3884d0a46 0x27e47dd40b592aa))) (q (q (w 0x15247f1895d1aca 0x2ed4057415d8a46 0x257c05a825902ba 0x214486805301da) (w 0x844aa80770df2 0x246c013894d00a2 0x46a010c0011252 0x257446985e303ae)) (q (w 0xd04146837706f6 0x120447e841b08a6 0x27dc4fc8b9908fa 0x182a028c053066e) (w 0x37403a80691f3a 0xee40d7875b017e 0x1444af862711fa 0x4494891b145e)))))) (q (q (q (q (q (w 0x262c73286130042 0x14c3338523144a 0xcdc48d86f9134e 0xc6c163872080a3) (w 0xb1461d4069863a 0x2a03bc3811ad2 0x1a40208085945e 0x2c7c03b828d1162)) (q (w 0x257455d8381186a 0x1442a085491fc6 0x922028c5230042 0x96446988e91cca) (w 0x246c37c805104ba 0x401a83370cce 0x8cc01a8a6680a3 0x2dc19b86f90292))) (q (q (w 0x13fc25487ce80d3 0x1a4460a845d0b3a 0x1de05b85490be6 0x29446ae89f902b1) (w 0x23f4132807712ba 0x5541078f6d033a 0x299c511883913a2 0x23a40298035134e)) (q (w 0x14448680b700d2 0x1be40008929066e 0x2c4c63240519236 0x398c7f740699cda) (w 0x1a433f8f250cfa 0xc0c296407784e6 0xd4c41b895b0fd2 0x3b0c49f89a313ea)))) (q (q (q (w 0xffc34088d30bc6 0x18bc5bb85dd12be 0x148c03b862d1626 0x9cc034895d0df2) (w 0x2c3203bc929006a 0x79c33e87630ade 0x3cac58940af8c5e 0x17a205acf230c5a)) (q (w 0x2c3464288d30bc6 0x25741ff862d1626 0x268c4ad40dd816a 0x5e458688d31782) (w 0x2d44ae80dd0cfa 0x257c1ff82a7121a 0x148c4948035015e 0x255403b88e900a6))) (q (q (w 0x246c000802100a2 0x18fc7938126815f 0x27fc0c888d303da 0x9844868f6d0f9a) (w 0x178c13688fd00a6 0x116a05ac52304ea 0x3db43e689ff0176 0x1a0c14b84aa8177)) (q (w 0xd143cb886f10f6 0x49c1c880bb0696 0x21cc0c886f90d42 0x2ee0298f6d0f96) (w 0x257405d809d0699 0x23f47b68999016a 0x9b446985e3121a 0x23a4057827504c2))))) (q (q (q (q (w 0x1444aa805300ee 0x4494891b0a46 0xa5c19940518042 0x2944ad86f305a2) (w 0x2be79f901a80ef 0x8443e689ff00ee 0x24a448d8149014a 0x1444a180530002)) (q (w 0x405740778042 0x2d601080511286 0xcdc05dc2971e9d 0x3764ad86f312aa) (w 0x8b407840ed86a6 0x24a4076835304c2 0x76420040ed92b6 0x2a5c54388fd080e))) (q (q (w 0x169c04b80a10136 0x278c06e834b068a 0x255442083371736 0xb44379804b02d2) (w 0x3c206ec92912b6 0x19fc10283ff0682 0x159c1308be908e2 0x24a4076895d01ba)) (q (w 0x243405a895b00a6 0x84000891b00ee 0xa3203bc0511286 0xdec4af8f951f6a) (w 0x534539841b06ea 0x62c47e89e30afa 0x87c54b8b9b0286 0x974063822d0442)))) (q (q (q (w 0x256c16886f30096 0x2eec01b40dd92ba 0xde31d845904d2 0x3b619b827b0459) (w 0xdc4af8db70e01 0x278c0c8819911fa 0x1dec5cd8bf513fe 0x374486814901da)) (q (w 0x1bcc025805312ba 0x1aba01bc95b05a2 0x21fc75b40f199aa 0x356208dc77b14ce) (w 0xcdc4aa83ff0c5e 0x31f4228900a824f 0x2eec01b8c351276 0x25c47e8e8f04d2))) (q (q (w 0x83410889af0316 0xe04075403780a6 0x246c05a80dd0ad6 0x250c01080011252) (w 0x1dc469816900a2 0x2664057834c816b 0x2d44868149006e 0x246c03b88d3024e)) (q (w 0x250c01080011252 0x884486403780a2 0x2eec0a1895f1f6e 0xf4c4fc83cf1aca) (w 0x268404b83410902 0x1ffc3cf82970b4e 0x256c1a682d10fda 0x9bc09380af0096))))))) (q (q (q (q (q (q (w 0x250c00089291236 0xdc474802100a2 0x8840a183d080ef 0x26c4868a8704b2) (w 0x169c04b80a50142 0x1e641a5834505a2 0x2bc45b8f4f12b6 0x24a448d86f7052e)) (q (w 0x8402889430002 0x1dc469803711d2 0x2c0e08a268043 0x8203bc9ab145e) (w 0xffa000c001006a 0x419b8955173e 0x1444a1803711d2 0x13ac77d90008003))) (q (q (w 0x6e41288d748043 0x52415689bc806f 0x2e9447e8037121a 0x92c3c3891b12be) (w 0x24dc617841b006a 0x21d479a40378002 0x11bc1a080370d9e 0x449b824b0f0e)) (q (w 0x449b83db0096 0xdc6cc895c806f 0x21a440d89990f7e 0x92c3c3891b0cde) (w 0x199c7328001126e 0x1bdc5d5403791d2 0x24dc474891b0b9a 0xc2a01bc0370002)))) (q (q (q (w 0x1fea028cf71027a 0x22dc1ed8297029e 0x24dc3c3891b0dee 0x15ac010409b8002) (w 0x26c47440a19286 0x19540a787388137 0x1a544868aa90b0e 0x184c125891b052e)) (q (w 0x2be000893707b6 0x12c3098c4b0142 0x23a401b809b006a 0x23f40c58b4e8143) (w 0x1a1476a860f121a 0x17442e984b0816b 0x2ee428784c10a16 0x1dd412587870a92))) (q (q (w 0x24dc1a8804b0d42 0x2d206ec91b0002 0x274406e894309d6 0x205c40c896914d6) (w 0x2844ae8d991022 0x12c01a83f307b6 0x179401b86130136 0x24dc474824b1236)) (q (w 0xc8c46740378002 0xe8c02883cb1286 0xd0c1a487a9073e 0x1ffc4bf87ad0682) (w 0x1b3c4ad834d0de6 0xfcc22787690d7a 0x257c30d88fd0c26 0xf6c28e895d0c32))))) (q (q (q (q (w 0x1e1c49b824b1236 0x151c4c540518002 0x34d43cb8825192a 0x1eb41a18349083a) (w 0xf6c12586f912fe 0x21fc06380f08137 0xb447c4877b121a 0x3cd435e895b0de6)) (q (w 0x14744ae856b0616 0x1e1c49b891b07b6 0x30ac4ad40a18002 0xde44bf828d0de6) (w 0x250c050834106fe 0x257c02889290136 0x184c30c86150c2e 0x246c1ed851d12ba))) (q (q (w 0x43c389370496 0xa5c1d183ca80a3 0xd0c1a488290f2e 0x17442e987990a86) (w 0x22dc512897f0f5a 0x246c1ed86f91312 0x1e1c49b88e90496 0x10c444d409b8002)) (q (w 0x257c35e8b830b86 0xd041a480cd0616 0x25fc3d685c50ba2 0xf6c28e895d1312) (w 0x1e1c49b824b1236 0x14404d89430002 0xdc01388e9129a 0x20a201bc91b0dee)))) (q (q (q (w 0x26244c586150a8e 0x269c4e88f1b192a 0x26e1ed893680a3 0x24dc469834f12fd) (w 0xd2050c91b0002 0x9c3388613016a 0x20644e8881112d2 0x92c3c383db14ea)) (q (w 0x2d648d8001126e 0x15045a2848f062d 0x29d44088a0f016a 0x12c01384eb07b6) (w 0x1e1c4a184c30142 0xdc46988e90496 0x28648d8001126e 0x20644e880af0ce1))) (q (q (w 0x9c12583db14ea 0x1e1c49b854b006a 0x2be469891b0002 0x269c0b687b101cd) (w 0xd3c1258249116a 0x2bc054854b0df2 0x449b87871236 0x23a401b80a111a6)) (q (w 0x397c14b8f28806f 0x1bdc26c80a1804e 0x29d4408897b069e 0x246c00089370f0e) (w 0x23a4469824711a6 0x25542b38001126e 0x24dc47483db006e 0x302c25c40a98002)))))) (q (q (q (q (q (w 0x205c0138a6b09d6 0x1bb404d8a750a3a 0x246c3c380a912ba 0x24dc47488d3048e) (w 0x1b3c7de409b8002 0x12e43f1895d05b2 0x1adc27086bd105e 0x133c032850305fa)) (q (w 0xcbc29680e50596 0x22cc53587af0bca 0x204440b802712f6 0x1a843c38a751ca2) (w 0x1be40008937069e 0x250c2f183db1236 0x234c123891b0136 0x196000893711d2))) (q (q (w 0x449b83db11d1 0x1bb4050851c8137 0x15041a780a912ba 0x29d4408897b00ca) (w 0x23a412387870136 0x234c48d8001126e 0x1be459a833080cb 0x25ec03289430bc6)) (q (w 0x91c04d8a751022 0x1e1c48d88d3069e 0x1964748001126e 0x3cdc79d81c31241) (w 0x25a4784890d04be 0x394423780271022 0x23a400089370f0e 0x1be4032803712aa)))) (q (q (q (w 0x36c44e640a19236 0x97c2788baf1e6e 0x25c11840a98af2 0x15e44e6867f161e) (w 0x2a44868787126e 0x23a45f7894c815f 0x3ce205ac90d12d2 0x2d1458980f5097a)) (q (w 0x2a42bc80b51cbe 0xdc4aa826b11fa 0x64c3d340b580ca 0x23f405a8021129a) (w 0x2a448680af04d6 0x250c4088969206a 0x14c3c380a108de 0x15e4000893711d2))) (q (q (w 0x28601b895500ca 0x204405a8b0d15d5 0x14c13588fd16ce 0x3cd44af8001126e) (w 0x2841a0871d0da2 0x19401b89550af2 0x2a46ad89cc8153 0xdc4aa80650af2)) (q (w 0x19fa054c0a10682 0x2be01b89551bc2 0x23f45b385951021 0x2bc12f826b121a) (w 0x3cd44af80a91286 0x246c2bc80a10682 0x23a401b895500a6 0x2860328001126e))))) (q (q (q (q (w 0x269440889691969 0x14c48d80a112ba 0x2a6000893711d2 0x49449085f50c19) (w 0xd4437681bd043a 0x14c48d851d004e 0x2d60008787126e 0x3efc718801919ed)) (q (w 0x87c01181c320a6 0x2fc0058b3f0442 0x97c55d8bc1016a 0x9c03280a9121a) (w 0x246c050895d0a3a 0x43c3893700a6 0x2432054c03712aa 0x397c27880970462))) (q (q (w 0x2a44a1856909d6 0x25741a8851d004e 0x14c3c3891b0142 0x24dc474803712aa) (w 0x23a41ed80650002 0x2ba032c001126e 0x25741a0825f0af2 0x29d428e8e5111a6)) (q (w 0x206c49b80530136 0x246c4ad86f3069a 0x43c380650096 0x32d2050c03712aa) (w 0xd34050890d1332 0x449b88e90f0e 0x46a054c91b00ca 0x5243798a67064a)))) (q (q (q (w 0x25741a0830b0d7a 0x15a404d851d1ca2 0x1e4446980a91286 0xd3437980a1121a) (w 0x14c032804b12b6 0x246c474803712aa 0xde00089370f0e 0x25f44af843700f9)) (q (w 0x29d43d688d300cb 0x204401b89371236 0x14c00087871306 0x4032893680fb) (w 0xa6c4f94065806e 0x253c4af800b15be 0x23f452f84371686 0x106c01b8001126e))) (q (q (w 0x19148098e8a8137 0x449b867d0136 0x1943ce825b0836 0x1f6449b891b14ba) (w 0x43c389831022 0x177c029807d07a6 0x9c47974065806e 0xd441a7895d11a6)) (q (w 0x449b891b00ca 0x257a032c0370bbe 0x2b4c121888f086e 0x32ac6a586090316) (w 0x15042b9852d099e 0x12c575867b1286 0x29447988fd0bbe 0x96c48687911076)))))))) (q (q (q (w 0x234c0008787126e 0x14c01b806904e2 0x246c2618065004e 0xbf401f80e280fb) (w 0x1f7c3d282d90502 0x1ebc01fc0030f1a 0x205c00d8111031e 0x17c454882431402)) (q (w 0x12944af843708da 0x8ac03e8b130c5e 0x243446980a5069e 0x23cc12d827111fa) (w 0x24dc3c3891b00d2 0x1a8401b81690002 0x19401380530096 0x63c01f40698986))) (q (q (w 0x90c179801b0222 0xd44052863f0be2 0x178c6299014807f 0x1dc5a181c3209a) (w 0x1ebc01f890d04b6 0x10dc408881712f6 0x177447e88d307be 0x1e1c5898631094a)) (q (w 0x12c350803702d2 0x25741a8802700a6 0x246c000893700d2 0x1947de8fbf12be) (w 0x7d8986 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581230),(1,218254266155014),(9,6510958045341216337051719026540561),(11,2140056527771095228431),(12,1139530017031069743),(15,127242025171212126428184583),(16,8670960626971994349706),(19,1785979),(26,1523835),(27,1425560),(28,673463562802440916150704545799),(31,68306750044968520075241122492264812662459625836605683036068169734860665192465),(33,1139512970843340923),(34,70125667467950870095929479),(37,1917051),(39,16980517057),(40,8275540067816234809162455566254105),(41,33),(47,76472859994756558317944989),(48,36556285207443444082429796417678991391),(50,123706736066670),(51,128451098641342737766514699),(52,16175079598),(53,842261101920067729),(54,606657118029074885454175879307),(55,1139543212648169641),(59,986402128586334361),(62,138553566404782),(63,15717511525130361974661126),(64,139102919499964),(66,8080394567646606082182),(67,65288783350142316842197135),(69,72845898136035275971076235),(72,507612242114560930430376452250),(73,106115489947808),(74,1072093251404970791923085475871),(78,16175079553),(92,1058466319291236430),(93,8633913966402887614511),(102,139104395919438),(105,932332544376094855),(108,6420237140058287759494),(118,932351235469615217),(119,56826413324833400558870668),(121,96768768565387),(124,1058449279075737739),(125,139103321989273),(127,116011966996633),(129,579418808948415062281202778248),(134,66499000306695076416053262),(135,15827882929327587328032),(139,2140056527770289782790),(141,283149325649062256186183524473715044900886),(145,4722915982499471679514),(150,1139543211373101263),(153,25942680011250163618657256833719151915840882016274),(159,4462667441652123926058495919726737),(160,29233222134318968627579568247580972940413278273551),(163,9335137998013872963760),(165,1139543212648005808),(176,94904624852840719457837085),(178,1657386792527863881),(185,114362766901326),(186,61661563237000152861581448),(187,1085470876840091821),(189,4198961449949416309056571259936914),(190,1013430875927584921),(191,2292184661339466850332982003343377),(202,97318524493936),(206,1751932692720738310),(207,1824007878944710662),(211,27202970957311885690724358),(218,65289410557456870878118033),(226,120409073868934),(227,120409073770635),(229,12322780866295170981919),(230,12483534971),(231,123709286916303),(233,981886983952621703),(240,123705796829329),(244,626470204098413799939908108432),(247,304567405803460200927403917329),(249,1058448728514699406),(252,38690127715139717798682650),(253,369333654499090446),(257,1058466322848489614),(258,132505983983792),(260,2596450519886038569179526834937883),(261,166076073260862727225033387621840370876422),(262,1288047087694594070),(263,1288047087694594062),(264,1288047087694561294),(266,132505111224489),(269,716158662683549838),(277,316932297278558078622482178062),(278,113810191949937),(279,4759620302420043833361),(280,4722659243235783942158),(282,9335137971623714758809),(283,38689205310393031751581713),(284,304567405397690385799812866079),(285,139103322218607),(286,626470204061668936626499461265),(287,1085481323139833991),(288,36876296074708820523458577),(289,316932297315447063720164016145),(290,139100771688618),(292,316949526353276190327774060561),(294,111611974221965),(322,222104838832168),(325,623989789920668019599790956570),(335,100949364703452945466384398),(340,108816532138537039744794694),(344,25390246441296929262764041),(356,72845750386416459283898513),(361,470971068715957709050571929408098990768134),(362,17531121683048928624328710),(368,8117553784117240692890),(369,132506923262125),(370,1288061931168718877),(374,9335133493865228181704),(375,1288143304626659342),(376,9335065931624211538073),(389,1085497266461343889),(392,1013416031379906705),(396,8892344070006086574249),(399,7859263322892843270280),(404,3288653839),(405,932341340871843987),(411,1056865),(422,237510216122415),(446,106393736952049907867975712),(449,626470506329940769437509845136),(450,1085481872761684135),(451,1139513521874526272),(452,302085178237160657725253959702),(453,106393737208768282848141344),(462,11585118260681968443421),(468,47189460052425859396275059923991371802),(469,940931148534693687421135396896),(471,7707632599821125173400819768852552),(475,5132043903511762050329466895646862),(476,986375740105891982),(477,9335137987568378314910),(479,12987503193784427610144),(481,183623811194894),(495,96718677764131256539545629),(500,626459019985033346628990541982),(503,305336560085650420465564650632407396617801544757477392),(507,1139534413736353945),(511,16913277057),(517,139104060407869),(549,12987070831177165439005),(550,11806479192865622130720),(563,4722915982503230095382),(564,14564368480),(578,1966191),(589,1504246261308596231),(591,42041602290091014313418300387847184449),(592,508950743659962385),(598,911162558709727166455645478929),(600,307046308122842571799582539834),(604,911162558709727166455712587823),(607,936862535235526801),(609,1425519),(610,316949526353249156084284080157),(613,139102986313901),(614,623992811276126011666770133146),(617,1139534414742806685),(626,130870942632533442089451537),(627,12987016787981905428497),(628,12987070831177367224352),(630,12765583798203610259485),(631,129206509232267),(634,139102919450829),(642,16980516928),(651,1080994218401956027),(653,8080525187430506422427),(654,38690127742164614500442144),(655,36874451373270504814387225),(660,88521357533212),(661,12322920481182758551622),(662,12322920481182758551566),(663,12322920481182758518798),(664,12322920480632667160590),(665,1837517581872365639),(667,1085481871218172074),(674,4612095886679368613917),(678,129207717535951),(686,80273342439547),(696,72845344589573134576918664),(699,72845750544066088493457553),(701,1085484072322039984),(704,1080987069898670224),(705,1008923428546789520),(711,124523528879916753845878816),(712,8634062628076712550547),(716,307042076882541479540556464172),(717,123709823779017),(720,1139516820744954001),(722,37363873246775840956135855083898335151892434722856),(724,1135039063264813231),(727,1013412732240928897),(732,21269940117217576799296745937578369038),(733,37783433363960438070706205),(734,56523739143566725542404230),(735,188022394601494),(736,188022394503190),(737,37783433390989184003219548),(740,1058466323519627468),(743,1612347497450618927),(746,1288116358806216729),(748,963203791158416716216504918042),(750,123708548259985),(752,542278793643060787966204182550),(753,113259361722383),(755,4501514496481178279968),(757,12765628834750780792858),(758,576519582283071567),(760,19647258394216945615552526),(761,4501514514075243634720),(763,986375740105891990),(765,869298093652418713),(767,12765696388745191309338),(768,12765696388194831515674),(769,1067469673812541582),(771,1013430876934512797),(782,8302025745496796520607),(783,1837537373954220104),(786,1837521980522823709),(788,37480131907821365445066780),(793,8043618171432042995739),(795,38690127742189355055325198),(796,121510733349021),(798,9298217465177468952718),(801,68007981018560346691821633),(804,2535603291982294453977864919719968),(805,41875225666782005104206695762565955729),(806,869290946961055897),(812,2066206490635576492057),(813,86446239720617418101612566),(814,93693891013597942071246854),(815,9334606506180116873273),(816,72846414644858892733243558),(817,316941969755170267668999782414),(818,38690127589032329954451478),(822,15200693613227128643609),(823,12987084341976316444704),(824,12987084341976316379168),(825,12987084341976047943712),(835,1288116365316022297),(840,12322934001327489499150),(851,932341341542989970),(854,8634058125027579117706),(860,596758130965322023223344234618),(864,279807396055062016701030105128),(867,120410080493714),(873,2596457951153457568666987843158048),(879,33853944816841031611220008),(881,1135039612953428137),(887,2596457951153752716569418416865306),(904,9335137998013873062076),(917,1013424278790725789),(921,4766866423323809530527397945139214),(923,4722659249832853717017),(926,623989787817752729085528367169),(931,842269899086741627),(932,14352125403326904483898),(937,1058459725644046478),(938,1013406134097363089),(941,986376289995956359),(942,4868360202891302219244635186921614),(943,274842335942855155323225980945),(949,138553096110173),(950,1013398437381414961),(955,8855364983774905630742),(956,11409670183),(957,233105056022638),(959,1058448728581857295),(960,38690127742186056587804719),(963,1572993),(964,213856219643910),(965,113813010628742),(967,213308745809960),(968,1072094763705943442228783603729),(969,222652312666118),(970,224851335921670),(971,224853617901608),(972,3449143),(973,1139534414742790297),(974,8782674590959639841777244225003552),(975,3547451),(976,7708226831593123118503808989888592),(977,218256548134952),(979,1288116365047635994),(980,37478951172067865624117276),(982,38690127728653815886839840),(983,3481873),(985,316949526353132052596555767825),(986,114363102060679),(987,851277098341736616),(989,13577857549290095378480),(990,3514649),(991,3547417),(993,3416349),(994,3514653),(995,11544100917),(999,213310893555784),(1000,8892380088356604084384),(1001,216059672625224),(1002,14905527725538191032378),(1003,15053101678127867445306),(1004,237503102533742),(1005,990912328437588107),(1006,3186987),(1009,3350827),(1010,2596428235151942702913182966865952),(1014,3547439),(1023,3547447),(1024,3383611),(1026,70729023428980979902242951),(1028,1139534413736312989),(1029,134154915610729),(1031,130307833077937),(1034,38690127728653815886643225),(1037,3547457),(1038,96768768688296),(1039,9298023806542851727389),(1040,72846451614926377839878303),(1041,1932131105520197657),(1042,222656742391880),(1043,157232310509594),(1044,224306009833544),(1045,1085473625686270124),(1046,27808651491856696322809878),(1051,3481935),(1052,3514703),(1056,8264825959242831462432),(1057,9003096604688644841656),(1059,128104917229738),(1060,3449175),(1062,3514711),(1063,115462613713019),(1064,2842945),(1066,3514715),(1069,38689205292378633242099729),(1075,4612181467718820233248),(1081,3449191),(1087,3481963),(1088,869297544165040273),(1089,12766061196807749984282),(1092,4722915982503230095391),(1095,1139544862318485724),(1096,37782990583552574813896735),(1103,1504261105521393743),(1106,2596457951153457568681282501050394),(1113,3383631),(1114,316949526353132057545364733969),(1115,230906032767086),(1116,563012083009585200),(1117,2596428236965737206653307278721056),(1119,106115020087453),(1124,1058466323049865370),(1127,4722852930459380867114),(1132,12322906976431257542726),(1135,1139516821147615402),(1144,272370990074094800674102657038),(1145,132506251927705),(1163,106115422871725),(1164,14020088508102268911676),(1166,319412711566921236721759887377),(1180,869296444452176025),(1182,36876296218827307939725343),(1187,14161445043),(1201,113813011112078),(1204,3383583),(1206,869290946692645017),(1208,1139516821147615407),(1209,932357836364963985),(1212,1013428676904624273),(1213,3383599),(1214,139103321661585),(1215,4501501003274817765401),(1216,170428060712991),(1217,227057742069870),(1220,38690127728671410220630048),(1221,38690127728671409952129056),(1222,1058466873409683663),(1225,932356185352691847),(1226,563012083009781840),(1227,116562259992721),(1228,3547423),(1229,37480722275694266527842348),(1231,1058448728514674830),(1235,235304079278190),(1237,932333094467477639),(1238,12987016787981636935697),(1239,1288061931101593625),(1241,86441775180659589822799886),(1242,11142315338119512449038),(1244,1013406134097330321),(1250,1139543212648366288),(1253,1013424278857834649),(1255,932341340871843994),(1256,3514721),(1258,29319845686888028321480733),(1263,3383643),(1265,3416379),(1266,2580767),(1267,2596450520793212427627679212421152),(1270,1013431426891784399),(1273,139103322218696),(1276,106115288629401),(1277,1139531116141191322),(1278,792352656434416219274722344992),(1279,3481903),(1280,2596420795723314992150918394544142),(1282,3578961115064979210271),(1283,38688024520591390814707734),(1293,1139516820342284448),(1294,139103053766856),(1296,3416445),(1297,3514655),(1298,38690127728671410220564512),(1300,869293696008708264),(1301,932341891634380959),(1302,788217906391629963),(1303,986376289995923603),(1304,842261101920067731),(1305,106114953126063),(1306,1139516821147631770),(1309,986391133402873998),(1310,1058448728581857446),(1312,842269348257251467),(1313,1062978718233223343),(1314,932341340804694166),(1315,1085473625686343855),(1317,3416411),(1319,33248411874256060661579793),(1321,1053956124741828779),(1323,1860115301447762033),(1326,38690127728653815886774304),(1327,102265050898493),(1328,842269899086766219),(1331,38690127728635671998545934),(1332,302090617444014657728374104078),(1333,3481969),(1334,1085463728604979342),(1335,1135039063399211180),(1338,96718788228417968880746513),(1340,123708011454494),(1342,129756332163184),(1346,8633918497494601515146),(1347,2176945508470663233542),(1348,1918659564040838266886),(1349,8892375592454631850127),(1351,57128423450335020332531856),(1352,2596420795723314992150918662979598),(1356,986402681496264843),(1357,13356040359),(1359,1139543212648112304),(1363,76170591763467142023053466),(1366,12416549017),(1367,15771852939),(1368,1058466322848465038),(1370,139104396075178),(1371,1058448728581857422),(1372,11142603614679313285167),(1373,986376289995858059),(1374,73753330406539092764852392),(1376,37176867300126196687437846),(1377,990912328639144083),(1378,139104060407989),(1379,1139531663749259406),(1380,10551893412126692392977),(1381,96218677321870),(1383,896305464738883709021490470959),(1389,16443138194),(1390,1288079523354763293),(1391,87421443301514),(1393,139102986403949),(1394,139102985756733),(1395,132506252288176),(1399,96217938935951),(1402,1139542662825083061),(1403,1139531666299560123),(1406,932336942758183047),(1408,13577366650333239574576),(1410,121510599155912),(1414,15101272268),(1417,123709890977992),(1418,1058442130840871051),(1420,9335151511563212128460),(1422,932356186829086879),(1423,106115020226720),(1424,132506252378321),(1425,87421711687819),(1426,123709555318944),(1428,9335137988667957174448),(1429,123709823721632),(1431,869298093920854161),(1437,29319845722916825407553568),(1438,12987016787981636993041),(1439,986376289995956366),(1441,1013412731167121555),(1442,1058466322915647686),(1444,1139544861244612796),(1446,120410617782426),(1447,1288046537804562457),(1448,1288047087694594073),(1451,38690127728668661374402586),(1452,4722848418613416312911),(1453,4612181467718820184138),(1454,27506161805062804009533446),(1455,3914960668636466746096121033211918),(1456,8634058125577939419334),(1459,11806479192865420607517),(1461,1135037413930541228),(1463,11806492703664571146265),(1464,4722803375469108658198),(1465,16443154556),(1466,3357681261970483920902),(1467,123709622419609),(1468,104576031414278396255133725),(1469,6369414464686187078001509626396716),(1470,134702725243050),(1471,9298244509318241714380),(1473,1842040971433844776),(1475,12765709902292852490266),(1476,114363102093451),(1477,139103993290957),(1478,788217356233130129),(1480,8670956116774760177821),(1482,711617124334043162),(1485,228707009511534),(1487,1139534414675976345),(1489,38690127728650516680753178),(1492,4722915982501082447894),(1494,114363102478471),(1496,4746628607067401888468273053663386),(1498,316945899096174974526648746013),(1499,114363102478536),(1502,130307229155533),(1504,129207717552333),(1505,12765561280205473407007),(1511,1062978719307120844),(1512,869297544366366874),(1515,1504264404458922058),(1517,10551893412126692425745),(1518,11806492703663765848089),(1524,1013428677374386335),(1527,1288079523287638041),(1528,34155069322960336895287313),(1529,1139540462862344379),(1530,38690127728635671998578710),(1535,12953526444),(1536,100949364658410351719751694),(1537,132505111232621),(1541,15772237933),(1544,1135039063265091786),(1546,12987016787981905813536),(1547,792729753094414482),(1548,33853944816845430664527916),(1549,224306882355276),(1550,87421443252359),(1551,1058466873409667279),(1553,9335133493865228107976),(1557,1139543212648267957),(1558,139103053611165),(1560,5903674262249538666630),(1561,33853944816841031007174696),(1563,132506990485703),(1564,132506990485680),(1567,76473192180282118280691916),(1573,1058466873409495179),(1575,1139516821147566234),(1581,1139543212648243401),(1583,846779546028187787),(1585,120960977633482),(1587,4612181450124486377504),(1589,9298240006266491060411),(1591,120960977158219),(1592,130304208887976),(1593,8634067138824843673804),(1596,526967339380736040),(1597,71031291772857638706069642),(1598,1085473625417687185),(1599,32038452888361113923944458),(1603,37782916796570231252451357),(1604,87971601793039),(1606,132506923425997),(1608,14564294809),(1609,106114684551321),(1612,11806479192865622065184),(1614,139102986395829),(1615,103366643843242),(1620,309514329630174497402702397472),(1621,986403230916870298),(1622,869298094256513184),(1624,932332544577454225),(1628,120960977592525),(1632,1103511116020621519),(1633,127557845844085),(1634,7969894269181756645524),(1636,986399382491603098),(1637,114363102224523),(1639,4612122915974116933661),(1640,1842034374364004401),(1641,4868293345967603203088656224075916),(1642,114363101986891),(1643,526967340991578164),(1644,37781330205425513064038426),(1648,9298244509316631068873),(1651,1288079525166710815),(1652,9298244509318241714379),(1653,869298093987979421),(1654,9335137998014946975950),(1655,7707632599821125195929263467536444),(1661,1139531664957210792),(1662,106115489988780),(1664,139103322112160),(1665,1139544861915709645),(1667,38690127728651067040546842),(1669,869298093920878737),(1670,14228807859),(1671,123709622460623),(1672,37783433363960437533835293),(1673,9335151511563211866289),(1674,1139534415279677597),(1679,1058448728716075162),(1683,309514329703889412803088572422),(1684,1747432393037717551),(1685,34155733468823776722681870),(1687,123709890822301),(1688,1013428677374443677),(1689,96718788228419618550841369),(1690,1819489987075645487),(1692,851283146058317978),(1693,8892398110452433166478),(1694,1139531114798727325),(1697,1058449279075868826),(1698,932356186829086859),(1699,96218677100678),(1701,120960977551507),(1702,1013412731167154318),(1704,936862535235526815),(1705,139104060448981),(1706,1058465773025312906),(1713,932341891634348177),(1715,15637733510),(1716,869295894964723857),(1717,103366643761299),(1718,576527828418945046),(1720,10551947455322220896270),(1723,2596450506284257890817661898850330),(1725,98416425255046),(1727,70730204160225930347012234),(1728,8782600304279088683250041313550350),(1729,102816082509963),(1730,96718788228419618215272465),(1735,986402131404865678),(1736,129207314800810),(1744,131947905556497),(1745,1085486821436653744),(1746,1013416029702013070),(1753,1824026575072108616),(1754,87421510402063),(1756,8302030243050049241230),(1759,123709823770784),(1760,316949526242514630302677254161),(1762,15637995654),(1763,720663362090942603),(1764,15772262570),(1766,132506990534857),(1770,97318523633680),(1771,788217906391621767),(1772,106115557187752),(1777,986399381686542483),(1779,102816753819818),(1784,139103992930477),(1785,842269349196808334),(1786,579412160262253579036209176718),(1788,188030313496598),(1789,1139543212648366256),(1790,12416508038),(1791,109414096011096783904923722),(1794,986391685037899935),(1798,435806883542358030672054009992),(1799,3357681263619953197062),(1800,9335151511563211866284),(1801,76473413397078220452782240),(1805,8670951612624504479882),(1806,71031291772860937777856650),(1807,129206173786287),(1808,8670811983991209574535),(1811,106114684625056),(1813,76471679376107095511482511),(1814,869293695941574816),(1816,123709286916241),(1817,96768768532615),(1818,1139540462124204220),(1819,1058466873409249419),(1820,111225898279992691584794671),(1822,1080994218401956011),(1823,8301904130713262031001),(1829,1085491220020134100),(1830,1139544862318485692),(1832,38690127728653815618338848),(1834,132505379938449),(1836,19194429454),(1837,6126025545815589565057008316809254),(1838,38689684921224353523425302),(1839,1058466322915647630),(1842,15033630809),(1843,1139516820946280621),(1844,96768768655499),(1847,106115288629416),(1848,128104850071694),(1849,8634058125027780444298),(1850,123708011675801),(1851,842269899086880907),(1852,6936818041062713122950),(1855,65288783476248604570755208),(1856,567622228614437842636289078378078121730074),(1858,129207314538635),(1859,12766061180315008196639),(1862,1139534415481356435),(1863,1058466322848104590),(1864,15637995687),(1867,8744810635517526139046),(1868,130305752514731),(1870,130307833176253),(1877,936862533691826311),(1878,76473561115158093638336693),(1880,106113677910112),(1882,1058449279075877039),(1884,62871780364736984255660168),(1889,113259362263121),(1891,235304079278193),(1892,106115489980585),(1895,129758144192687),(1896,1841989291971141638),(1897,10604445719),(1898,990912328102273181),(1900,1085463728873414798),(1902,8670811983992216232071),(1903,386605299826214757733571640212996262854666),(1906,1824008982013501512),(1908,8080516174183870578843),(1910,235303877951601),(1913,788217906391629969),(1914,932341891634380939),(1915,37782510950181810334679046),(1916,12323339334091253866510),(1917,1058466322915647623),(1918,238048025919526),(1920,1085487920612253835),(1925,1013428677374107801),(1926,157791126175766),(1928,309519165850002337773950238764),(1929,213857092165642),(1932,9335137990317962666160),(1933,106390194929469433955590176),(1934,1099010814726447257),(1936,138548934615101),(1938,123709823328401),(1942,123709018439840),(1945,1823983689688825871),(1946,1139543212648169648),(1948,1085495068646301872),(1949,123709890707579),(1952,129206173704365),(1953,72845455256526777952116878),(1956,1013430876397731993),(1959,70729023212772455338074150),(1961,302090617960550519438393475103),(1962,123709622460561),(1965,15705161839),(1966,65288783413194361027068039),(1968,932341891634348167),(1969,9335137998014544224463),(1971,16979935343),(1972,932341341542989959),(1974,10551803340134145040398),(1975,106113677393944),(1983,34156102417216046910119953),(1984,139100906021032),(1987,130305953980587),(1988,38689684921224353523425305),(1991,12359895043470191624224),(1992,29319882544340230889340957),(1994,1103488024195727520),(1995,37782510950181813489213480),(1996,85770296369245),(1999,1139543212647948381),(2005,129757137567868),(2006,98967926169768),(2010,9335151511563211907253),(2014,16912441403),(2015,16912957563),(2017,15200680128819680215100),(2018,869297544030847121),(2023,869298093786652817),(2024,106114214764689),(2032,7315628093),(2033,113259362132049),(2040,129206509461594),(2044,1013424279059169433),(2047,1917039),(2048,990912328101871750),(2049,7342534367140935344314497446002715),(2057,846779545021571229),(2058,31074315051706080311163202030616707086),(2060,55616380669045303061651592),(2064,1751928294137217030),(2065,1687623),(2066,1085463728873414795),(2073,716158662683582609),(2077,1013430327245922507),(2091,114852565058373786924490781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1556528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebc01f84b701cd 0x38e4408881712f6 0x29444a83df086e 0x1504486879d11fa) (w 0x19ec469825b04ce 0x3ef403e8f250cfa 0x1a840b4878712be 0x1942ef80530096)) (q (w 0x25741a880370986 0x246c000893700d2 0x73c6608762807f 0x18425c89430d7a) (w 0x24343ce8541112a 0x25f431782f10cf6 0x25741a8803f0e96 0x24dc3c3891b00d2))) (q (q (w 0x9c029804b0002 0xdc26180650bbe 0x184c3138060807f 0xfc4aa85490472) (w 0x246c000893706a2 0xc7c0188ab080c3 0x2c4cb80410186 0x312c4c68d4b0042)) (q (w 0x12c01384eb006e 0x257c40d83de80cb 0x15943388a1d10d2 0x25543c3891b0a82) (w 0x449b803f00a6 0x161c0fd40698c26 0x71403ec48f109e 0x397c77d8b45012e)))) (q (q (q (w 0x12c029806500d2 0x26e0308943004e 0x331414b83d31409 0x1234034898d0b56) (w 0x1d4c558853b0b92 0xdc01f89550406 0x246c000893706a2 0x250c025802709d6)) (q (w 0x1f45a2406980c2 0x25c06180f7038a 0x250c01a809b00d2 0x9c025805300c2) (w 0x121c31d8c6a80c3 0x12c2758b9100ca 0xdc13181cd004e 0x184c637869080cb))) (q (q (w 0x2dc04a82391076 0x7340dc80651286 0x2554013806111fa 0xd4437d803f00a6) (w 0x18648d8001126e 0x4d409b839b1761 0x6e410081ff011a 0x7d40c4406584c6)) (q (w 0x265c02485c50202 0x184c31a86391312 0x6e41318e8f00ca 0x17640c6878880cb) (w 0x265a034c3d90f1e 0x10cc034407d8102 0x255401b806511fa 0x106c1e989a71446))))) (q (q (q (q (w 0x25c28e85e7074e 0x2dc4a180b10156 0xd4403087d91b02 0x24dc3c3803f00a6) (w 0x1a648d86ed0002 0x14c2f3841b00f9 0x1f600089371236 0x6745fa902103f1)) (q (w 0x256c7a782a50f1e 0x108c4af807d1cbe 0xe9c0348929083e 0x2ac04b851d0bce) (w 0x360405b89430162 0x14c1a880610fb2 0x1bb400089370f0e 0xf247a740699236))) (q (q (w 0x14c4948e5d1236 0x12e203ec0010f0e 0x22143e786cd0aa6 0x185408a8f330f12) (w 0x14ec2678bc30c02 0x39740d0807d0d42 0x269c42a8929083e 0x260c2c7877b14d6)) (q (w 0x25c28e85e712aa 0x2dc4a180b10156 0x14c1a887d91b02 0x449b8787007e) (w 0x396a03ec91b0dda 0x2563f08285054a 0x26e5fa81150c01 0x133c04a819f0f26)))) (q (q (q (w 0x269c42a86a10a76 0x2fd204ac77b13fe 0x14c3c3819b02a2 0x17fa050c94d0002) (w 0x64c196870b0d52 0x10f415282b30c36 0x255404a895b050a 0x27fc53589a710aa)) (q (w 0x14742f383a70ef6 0x250c05880ab012e 0xd443ec8d81016e 0x24dc3c3803f00a6) (w 0x203448d86ed0002 0x2a03ec07d07e6 0x17140c48045026a 0x185424689890092))) (q (q (w 0x20a404780890b2e 0x98c2a9868f19a6 0xc2447e84b90e16 0x1bec01b82f70866) (w 0x163c3bd8a6b0bce 0x25541a886ed1306 0x14c48d851d07a6 0x43c38937007e)) (q (w 0x1f460d84e8808b 0x163c4d389d1008a 0x1e544a689551306 0x28479980b10156) (w 0x25c05b894300d2 0xd4403087d91b02 0x24dc3c3803f00a6 0x11648d86ed0002)))))) (q (q (q (q (q (w 0x262c2cb84b30f9d 0x1142a089970f02 0x250c03480a10f12 0x360405b80ab0162) (w 0x1844c187d90b1e 0x1e1c48d86ed06a2 0x24dc01f805312aa 0x66c04d40458002)) (q (w 0x297a030c9a710aa 0x331409c813b193e 0x10411f8103091a 0x3c0472f84e30016) (w 0x14f40858061129a 0x25742b5853b099e 0x39441e98037008a 0x1e1c0298a5d0836))) (q (q (w 0x1a62e28001126e 0x397c4948acf12b5 0x142c47e894d00ca 0x246c3e786250c2e) (w 0x1dec43f8955006e 0x297420d8e5107a6 0x24dc3c3803f00a6 0x1e243ca85cb0002)) (q (w 0x19c44c5859d00d2 0x133c4d389d112aa 0x1144ae856b0a76 0x1f646c080b10156) (w 0x24dc3c3803f00a6 0x257a032c91b0002 0x141c39283bb0b86 0x12bc33485590906)))) (q (q (q (w 0x257401f89550b8a 0x222203ec5230002 0x20f403e80010f0e 0x81c79987891132) (w 0x15ac29e848f01be 0x29741d3804512ba 0x360405880ab1ca2 0x24dc3c380530fb2)) (q (w 0x196032891b0002 0x19403481530b81 0x43c389a7109a 0x25742b5853d091e) (w 0x123c4444065808a 0x43c380698a7a 0x41404484f880fb 0x3cd438e82630db2))) (q (q (w 0x186430d895f11fa 0x15ac29d89550bca 0x1f204ac037007e 0x1f6022895d0ad6) (w 0xeec674868f0b9d 0x448d8e5f12b6 0x15ac29e848f0a76 0x1ac420b409b8b8a)) (q (w 0x13e422383970e3a 0x23c044800b051a 0x41c0828041008e 0x64c47e82631e86) (w 0x2f0c2ff89290316 0x1f404d894d012a 0x14ec26780650682 0x269c42a8207006e))))) (q (q (q (q (w 0x43c388b710e6 0x196022895d0ad6 0x3bc03ec41b0f59 0x60404380e907a6) (w 0x24a447e8263026a 0x255401b89b31ae2 0x30c00589a71446 0x25c5338143017a)) (q (w 0x24dc01f805300ca 0x7f2047c0010f0e 0x6040da80e90c72 0x34a204ac263026a) (w 0x24dc48d842f1e26 0x2324542409b8002 0xf4c043811d023e 0x3db4494809b127a))) (q (q (w 0x253404a88fd031e 0x2c01b8955011e 0x246c6c080bd0186 0x62c53381430fb2) (w 0x14c0328097041e 0x269c5118937007e 0x368a043c0010f0e 0x25344af89fb0032)) (q (w 0x19bc48d861b0896 0x14c3c389550b8a 0x660008937007e 0x3a449e83d32031) (w 0x4d40ff81fd0836 0x184c00c88fd04c6 0x62c04385c50cde 0x83c00583410286)))) (q (q (q (w 0x30c05e8d8114ce 0xdc48d8065012e 0x24dc01f805312aa 0x288c3ec804512ba) (w 0x43c389a713a2 0xd0409f8c908033 0x83c0c587d91b02 0xdc511891b016e)) (q (w 0x644a1898b0a82 0x27444aa866f0c26 0xfc0298787134e 0x1f2032c001126e) (w 0x1f60c181ff07a6 0xb404685770519 0x15c40838109091a 0x1482016c2630082))) (q (q (w 0x11c246828d0dba 0x41408480750092 0x4dc016800b0112 0x19403e81350272) (w 0x262c33785410c26 0x2744022895d12aa 0x36041a086650286 0x2dc107818b0fb2)) (q (w 0x14c48d80191286 0x269c5118937007e 0xdc13180010f0e 0x2440fb808a8083) (w 0x124023848d051a 0x414084807300ea 0x3954016800b0112 0x98c09a8139026e))))))) (q (q (q (q (q (q (w 0x192c2cb8828805b 0x257c20d85431706 0x30b43d68a250412 0x1f41e986130c72) (w 0x171401681b50306 0x255401b82630082 0x19940a1804512ba 0x1f646c083490682)) (q (w 0x250c05b820f0316 0xfc029891b0032 0x1e1c4d38a23126e 0x10bc76f402d8002) (w 0x189469a87ab0262 0x3b443c987891052 0x14b4253801d0a86 0x4441a180b70396))) (q (q (w 0x167c099401d831e 0x1061d584370eae 0xa5c19986ab0d19 0x257c50e8a9f12b6) (w 0x8242a185250082 0x183c3098989144a 0x64c4a6801d099e 0x62c088802d11fa)) (q (w 0x360410783410692 0x644a180b70cca 0x21cc4ff8a211022 0x1f643e28a231072) (w 0x22dc3bd8b9b1306 0x5a43c3891b134e 0x449b805312aa 0x257406f8037007e)))) (q (q (q (w 0x3e3c2964019808a 0x184430684cf0c26 0x21741df8608803b 0x83c4788969099e) (w 0x12c2016c01d0316 0x12c35086270c42 0xa32020c0270bca 0x3cd40378379046a)) (q (w 0x2d9c1d4846c808f 0x2174020866f086e 0x1f244b487c31022 0x62c0dc820f11fa) (w 0xfc02989550f0e 0xfcc0138001126e 0xd42a0804712be 0x257426180190096))) (q (q (w 0x34d2032c037008a 0x28044128f1d0f8e 0x194421b85970b66 0x14c3c3891b11fa) (w 0x257c0008937007e 0x5d2039c0371922 0x98c31c82c90092 0x324414b82e300e6)) (q (w 0x11c032860d169a 0xb42a085430a8e 0x25543c3891b016e 0x9c103800100a6) (w 0x130c00c804b006a 0x1144ae8037007e 0x3bec0e2884e805b 0x257401689430ad6))))) (q (q (q (q (w 0xd4013804b008a 0x7ea016c4c30032 0x397c5a28097091e 0x12c01380530ad6) (w 0x1144ae84c30032 0x7ea00cc02d0b0e 0xb42c38053092e 0x246c00c8943016e)) (q (w 0x12a42ce8ee48033 0x14bc33986710faa 0x20ec43487d91802 0x3d8c4a186f90f22) (w 0x14c4aa87870e96 0x2940008937007e 0x179448d801911a6 0x69a016c6a10a82))) (q (q (w 0x17c41218a910036 0x19c4313874f1402 0xd3c3ba879110d2 0x10dc1214045814a) (w 0x2e4465588fd0316 0x1be44a184eb0ac6 0xb44af80450f66 0x25543c3891b07e6)) (q (w 0xfc000893700a6 0x15042f2801911a6 0x108c0c58242805b 0x13ac2b1895f1956) (w 0x1ecc37c89431ec6 0x24a411588fd039a 0xd3c0298787005a 0x234c0528001126e)))) (q (q (q (w 0x1eca016c91b0032 0x246c025895b0de6 0x449b80530f0e 0x1cca023c01911a6) (w 0x25742c086ed09d6 0xfc3c38541005a 0x2940008937069e 0x11c48d801911a6)) (q (w 0x18a417f817e805b 0x16743a6850b1336 0x2cf427384b90b72 0x126052834f0aae) (w 0x3cd41c183150ed1 0x3ef402240658d9e 0x19c4309806512be 0x2254024895d005a))) (q (q (w 0x17943d9879110d2 0x6446980470d42 0x24dc01f895500a6 0x11648d80010f0e) (w 0x13ac77d80d90d75 0x25540228fe31cbe 0x11c00c8207007e 0xb648d86f7005a)) (q (w 0xb401386f70f65 0x24dc029801911a6 0x66000891b0f0e 0x246c016c6f714b9) (w 0x449b80530f0e 0x289437c8942808b 0x1da438886130ac6 0x25543c3891b0d9e)))))) (q (q (q (q (q (w 0x1504000803f00a6 0x184c57184b8808f 0x1bb43bd8a2514d6 0x1e1c48d804712ba) (w 0x24dc01f805312aa 0x1b02023c5410002 0x1e0425c84b30566 0x126379877b14d6)) (q (w 0x1ce00083d9126d 0x1e1c3d483f30175 0x246c4ad86f30002 0x24a2039c073074e) (w 0x93c039841f2026 0x22d4512861b11fa 0x106c023895b0de6 0x1e1c48d834f008a))) (q (q (w 0x449b805312aa 0x644868037007e 0x1794013895f0a82 0x1ce56f8c30808f) (w 0xdc60e82571646 0x250a03ec019121a 0x179c37c895d0ad6 0x1f447e8a5f176a)) (q (w 0x234c12b806b1252 0x246c2f28027008e 0x24dc02989550f0e 0x243401b803f0002) (w 0x212023c5410032 0xdc12b8c1d1576 0x72042c019121a 0x3612043ca2f0b26)))) (q (q (q (w 0x23f4044c2410026 0x21c0e181af1252 0x250c2f185830df2 0x25540b4878700ee) (w 0x243401b803f00a6 0x234c1a785410032 0x24dc023894d010a 0x222043c91b0002)) (q (w 0x343400e4089869e 0x22449481c3202a 0x1e1c4a185e30b06 0xfc029895502d2) (w 0x214469834f0a82 0x449b8047129a 0x21c12788fd1236 0x22601b8019121a))) (q (q (w 0x1f6c29a8adf0445 0x297c30981c30c1e 0x25543c38045144a 0xd3c2a0803f00a6) (w 0x11c4a6808511a6 0x93c48d8001126e 0xdc00c890d010e 0x34c005408b8112)) (q (w 0x3e46f181c315be 0x449b841b14be 0x13ac00c890d006e 0x23460588ba811b) (w 0x12c7b184eb12ba 0x14c3c380890116 0x234c1a7895f0a82 0x24dc023894d010a))))) (q (q (q (q (w 0x21c127891b0002 0x22601b8019121a 0x1144ad808d1285 0x2243ba86f30df2) (w 0x234c1a78087049e 0x246c023894d010a 0x243401b8001126e 0x93c80940458032)) (q (w 0x108c21b892911fa 0xdc00089370836 0x1da023c019121a 0x189c4a688fd049e) (w 0x20644e886710c32 0x234c1a7804708da 0x1be44ae89430ad6 0xdc3c3891b0dda))) (q (q (w 0x24dc01f805312aa 0x150400c890d0002 0x1d6c2ae4087808a 0x297449480271462) (w 0x1f4469834f18ce 0x14c3c3891b049e 0x243401b8001126e 0x22604380450032)) (q (w 0x21443484e511a5 0x344431380270ce2 0x1e1c48d808911fa 0x24dc01f805312aa) (w 0x21c02285410002 0x1f62022c045008e 0x11b440d80270dee 0x1e1c49b8053008e)))) (q (q (q (w 0x1b1a043c91b0002 0x6bc5178adf00ea 0xd3c04385f70772 0x246c127807d11a6) (w 0x243401b8001126e 0x323455340758032 0x1dc2758e5f042e 0x19c42738fe312ba)) (q (w 0x206440d89d1069a 0x214469834f08da 0x24dc02987871236 0x6448680370002) (w 0x189c023874b008a 0xfc4aa807511fa 0x1eb43e283a88113 0x189c4d385bb1a22))) (q (q (w 0x15140638cd48117 0x22c37c83271286 0x95c0358929032e 0x2534043834f11a6) (w 0x1d447e8089004e 0x25543c3891b008e 0xfc000893700a6 0x11400c890d006e)) (q (w 0x23f40b08928808f 0x95c03e879f00d6 0x3cd4469895b069a 0xdc3c38341069e) (w 0x257c0228019121a 0x179c4ae894d008e 0x24dc48d8053004e 0x246c013802d0002)))))))) (q (q (q (q (q (q (q (w 0x449b80530f0e 0x271434b8a1c805b 0x307c4a1406580ca 0x167425986290026) (w 0x38e459e850b0c26 0x155c2f388bb09ce 0xd34032895d0dda 0x206440d8a6b13a2)) (q (w 0x234c1a7846d102e 0x246c01685e5010a 0x255401b81690f0e 0x449b803f00a6) (w 0x4e023895f008a 0x38e42ce83090b31 0x22542738b3d0972 0x155c376834f10d2))) (q (q (w 0x13ac2508942805b 0x155c20d808118c6 0x1144af806512ba 0xfc4aa80470026) (w 0x214469891b0002 0x73452f40758c26 0x1e5c3eb83f3010f 0x29ac25c80898612)) (q (w 0x1d4512867110c6 0x155c37685e50566 0xb440d8a75074e 0x1144af806512ba) (w 0x1e1c4aa80470d42 0x449b803f00a6 0x4c04288d31236 0x11c571895e805b)))) (q (q (q (w 0x1d630980130836 0xd439481c305c1 0x1e043f286130ece 0x1944ae8557005a) (w 0xfc02989550f0e 0x106c0228019121a 0xd3c023895f0026 0x449b808511a6)) (q (w 0x1674024402d9236 0x155c2c784e7167a 0x260c42e88b5069e 0x20463940498de6) (w 0x17143b486d9025a 0x114512898b0c26 0xe9c024895d0836 0x256c00986f3116a))) (q (q (w 0x214469802d0096 0x24dc01f895500a6 0x257c48d80010f0e 0x2ae420a4049808e) (w 0x2b7c52f8a3b0386 0x3f8c03b8a99049e 0xd3437987ed0092 0x234c1a7802d12b6)) (q (w 0x25543c3891b010a 0xdc01f8001126e 0x106c0228019121a 0x2b7c6da402d8026) (w 0x10541658ccb065e 0x11400c890d006e 0x256c37980130836 0x43c3834d0fda))))) (q (q (q (q (w 0x186c44140499236 0x6b400588fd175a 0x1240c58b890376 0x64486803f12aa) (w 0x269c42a894d008a 0x9c48d895b0de6 0x1260008787005a 0x26ac10d8dc70015)) (q (w 0x297c4da824f012e 0xdc49b80491252 0x256c0098019121a 0x43c3834d0fda) (w 0x1ac52f40499236 0x449b825700fa 0x4c00c890d006e 0x3f8c2f1829e8033))) (q (q (w 0x253401f89551286 0x1bcc4d388390032 0x1e1c01680271236 0xd3c02440378002) (w 0x449b801911a6 0xde4ad80371236 0x1264e2872f1c99 0x289444580750971)) (q (w 0x257437685571306 0x6446980370092 0x4c20d802d004e 0x14c022804712be) (w 0x1e1c49b803f12aa 0x1c32000c91b0002 0x260c309888b15c6 0xd7c2ab8337144a)))) (q (q (q (w 0x222c7f0870c8027 0x184c5724019866e 0x206c32f846e805b 0x14c016870d112a) (w 0x4c1af8557066e 0x22201bc41b00a6 0x1c3438783a70566 0x218c40d8a6b08de)) (q (w 0x179401b867110d2 0x106c3508013004e 0x155c19b80530e96 0xfe374803786be) (w 0x25b423e8a1b1271 0x3c2a022c00104b2 0x24dc01f89550bbe 0x2a01fc41b008a))) (q (q (w 0x345452f8b4301f2 0x106c02289370bbe 0xdc1748f66808f 0x96c127895514be) (w 0x106c02289370002 0x2a01bc95d11a6 0x11c2c0832b09de 0x234c01f80371bae)) (q (w 0x297a01bc95d0002 0x95c56f806b1646 0x11449b8037171a 0x297a01bc41b0002) (w 0xfe20d8b2301f2 0x10c022c6e91ca1 0xd0476e83db14be 0xfc0058e33005e)))))) (q (q (q (q (q (w 0x1e1c49b82210242 0x468580c51de6 0xfe029895d0836 0xd7c3c283db0089) (w 0x297c02188d312ba 0x6ec70e404580a6 0x39ba023c0011a86 0x11f423f8a1b057a)) (q (w 0x40238045126e 0xdc474803f0836 0xfc5578a2c807f 0x146a3403f8002) (w 0x4022c0cb05d6 0x297c12881e88093 0x2b2c19d8465007e 0xf6c72840658002))) (q (q (w 0x350c0e180271ece 0x419d834100ca 0xdc47480530836 0x4a032c95d0f0a) (w 0x9444aa88d30dd2 0x106c52f82550086 0x85c032404380a6 0x402182e91a86)) (q (w 0x12401f895d0836 0x186c7b38a248087 0x350c0e18027129a 0x1c32024c3370002) (w 0x260c420888b005a 0xd4016c955066e 0xdc19d8341090a 0x25742ab80490002)))) (q (q (q (w 0x9844aa825d11a6 0x10c49b825311fa 0x19620d8053007e 0x39942f084cf1a55) (w 0x1bac5da894d029e 0x25c06b82171286 0x4024892900ca 0xdc47480530836)) (q (w 0x155c19b825311fa 0x234c4ae826112aa 0xfc021893704ba 0x419a8cfc8093) (w 0xd742e98f9080cb 0xd401682491082 0x24a4214842511d2 0x14c4aa83370aae))) (q (q (w 0x80c5c58584805b 0x253401689431cbe 0x155c19b8053176a 0xb7c174892900ca) (w 0x23f413089550092 0xfc12e88d304a6 0x257401b8043126e 0x257437480010836)) (q (w 0x3c1fa8116805b 0x5c41e6805b075a 0x1ffc72c882702de 0x55c02989990f7e) (w 0xf6477e400f921a 0x1c2c76e8895051e 0x1e3c0f7869311a6 0x13ac21784331286))))) (q (q (q (q (w 0x71447e838f0d7a 0x387c3a483410316 0x350c69e84111d9e 0x21c1f982e91d6a) (w 0x43a5841b0d42 0xde01385e50ede 0x387c64f83e91c25 0x24dc01a803f85d2)) (q (w 0x24344ae841b006e 0xde0008485005a 0x258c3ae81290391 0x3a3413c40439b1e) (w 0x2d7c005847f13f2 0x10c04b80d5066a 0x64400082eb0596 0x10e494890d11fa))) (q (q (w 0x358c23d89931bf9 0xfc6f8804306de 0x33f2021c0010d76 0x293a024c00106de) (w 0x250c02488d31d86 0x257447e80430322 0x46f8890d00a6 0x9b419b89548087)) (q (w 0x5247ca818b17ea 0x18ec47487670c1e 0x243402980430bf6 0x10e00086bb1be2) (w 0x1ca41f28abd0eed 0x24c0ab828d04ea 0xcdc4aa8ec9161a 0x48c48680530002)))) (q (q (q (w 0x14c021894d0342 0x1b5435d8df1121a 0x318a021c0010d66 0x339c4a6863b0102) (w 0x1e1c3ec899900a6 0x470f892914be 0x24dc016890d0836 0x1da2024c037090a)) (q (w 0x18ec27587791f0e 0x339c1fa894d07a2 0x25c6a1892914be 0x55c4138e590316) (w 0x1f644cc87ff0092 0x14c0008787126e 0x243401b84850836 0x3fc43bb4037805a))) (q (q (w 0x10c2d0815719ce 0x37c4016828d121a 0xd4000841b1d92 0x14c4ae86e907e6) (w 0x2fd41fa83cc8093 0x1963ec87ff0292 0x25544698e651359 0x19448682611f9e)) (q (w 0x399c1e983ed11d2 0x3b2457a828d1436 0x260c42e80010836 0xfcc01a895d0dd2) (w 0x12637d804900a6 0x9446fa8af507e1 0x39441af88d3018a 0x12449b803714be))))))) (q (q (q (q (q (q (w 0x14c1f9841b0002 0x1ae3ec89990df6 0x3b241f28a2919d5 0x108c216893711fa) (w 0x2e3203ac41b0002 0x39441af88d32066 0x124035893714be 0xfcc000807512be)) (q (w 0x1ae3ec899900a6 0x39940188d7f1bf1 0x6a40a18adf0016 0x3bcc0f08221167e) (w 0x40628b2304a2 0x1cc0d58a2c80eb 0x1ce000824f1bae 0x410c8c7b1ffd))) (q (q (w 0x35ec68f4077835a 0x87c4e780d11eb6 0x1de00081ad00ee 0x2c6bd81bb1a3d) (w 0x344710407d8002 0x262203ec00100fa 0x25346bf861b1eb6 0x40d681c311fa)) (q (w 0x234a042c04b066e 0x17cc124895d14da 0xcdc00089431eb6 0x1dc13f40878096) (w 0x15040bd80fd1316 0x21c3da8b1d1ec2 0xbc7328085043e 0x400380d10062)))) (q (q (q (w 0x23a419b866700a6 0x1de03e804b15be 0x3542042c07d1ffd 0x262c2338541091e) (w 0x50c0298001010a 0x399403e804b066e 0x3bca042c66715be 0x2534469861b0a52)) (q (w 0x3d6c2c889890492 0x6ec73280851286 0x23a402580770016 0x14c0008adf00fa) (w 0x16f203bc3370cce 0x1dc00081bf000a 0x1f62de800080ef 0x59a042cd830001))) (q (q (w 0x21e03b80050012 0x3764044c46d126d 0xbc6bd840f0836 0xcec19f8341056a) (w 0x299c408818b012e 0x50c000898317ea 0x22e02583371ffe 0x2dd4131809f11a5)) (q (w 0x144428a81fd1cca 0x133c27c86c316b6 0x256c333853b0236 0x1504533805b012e) (w 0x23f44338891095e 0x12c5fa894d0326 0x2d62046c053066e 0x250c0598f1b16ea))))) (q (q (q (q (w 0x219c30c84af011a 0x21744ad894d1122 0x2fd4533805b1306 0x23602983370096) (w 0x1e5441f809f0ab1 0x1b0c2cf88290fa6 0x1abc3ab8919095e 0x133c20d8989144a)) (q (w 0x148c6c78e790c26 0x404685911586 0x42c04582cb12b6 0x2c08c81250242) (w 0x21fc4c188ab010e 0x299c02d80970ef6 0x50c0258fff17ea 0x14c19b8077121a))) (q (q (w 0x289438286ae811b 0x3c6430984cf12ba 0x64c4a68ac30c22 0x113c52e88fd0682) (w 0x28d449b8e790836 0x2fd443f808d12be 0x4840928fff0ef6 0x50c000800b1af6)) (q (w 0xb2c4ad804b066e 0x1dc48680870116 0xdcc4ae408d80a6 0x250c7f18c15011f) (w 0x451285411d56 0xcdc4c1885d00a6 0x24dc205846c8123 0x133c35786bd17e6)))) (q (q (q (w 0x62c04886130c1e 0x1dec5fa881110fe 0x12c19b81431306 0x21c04582cb12b6) (w 0xd040298077121a 0x256000808d1c66 0x1f3c2a3849311b1 0x185c30a89430f12)) (q (w 0x256c4a686ad0336 0x12c19b89a71072 0x29741b889368137 0x1abc35f875112ba) (w 0x254307895f099e 0x62c02d86130136 0x2fd4533809110fe 0x38cc1a08fff0ef6))) (q (q (w 0x23400680310052 0x12c19b81430002 0x21c04582cb12b6 0x1de0298077121a) (w 0x22e0178029133d 0x2c6bd81211a3d 0x21c03b808b8116 0x22c00040778002)) (q (w 0x21c5578085010f 0x37046a28942810b 0xdc446987871536 0x12c0a18053204a) (w 0x243403c808512b6 0x1c419f82b5037e 0x1e600080f305ce 0x1e1c48b8e3f02bd)))))) (q (q (q (q (q (w 0x1e44ae86e717ea 0x1dc4aa814300a6 0x24042895b0096 0xad40df890d0316) (w 0x3cc1738071067e 0x2b2448640098002 0x3bd473b88d31286 0x1c600082e714c2)) (q (w 0xa3c0a1838f07a1 0x376452e893680f3 0xad403c840f0836 0x24345338097067e) (w 0x1ffc038834100fa 0x50c4d387d91446 0x3ffa038c00105ce 0x313c1ff4079810a))) (q (q (w 0x2403c80710f0e 0x2554029800105ce 0x26042804b00ee 0x1062038c815126d) (w 0x2400581211af6 0x21e5f788e880fb 0xa7c2a08ec314f9 0x269c46788390d7a)) (q (w 0x3d6c4a1895b0096 0x1e1c71583fe8117 0x25543aa82190116 0x2534165812100ee) (w 0x2400580850b22 0x1f40008335012e 0x1e1c51a83fe8117 0x299c045890c811b)))) (q (q (q (w 0x2340a18053012e 0x246bd800b0242 0x12c7ad807712aa 0x1c4474408b810a) (w 0x1c60908adf1b4a 0x1b1452e82a106c1 0x257c49b828d0d7e 0x23f42278bd1088e)) (q (w 0x2cc0cf81930fe6 0xc845338dc1041a 0x269c511841b0002 0x243404580708123) (w 0x16444a688cf0122 0x50c02989431eb6 0xb2c042895b0096 0x39e420d807d05b6))) (q (q (w 0x2c090808d0002 0x1dc4aa80091af6 0x406b80708117 0x1afc801891880e3) (w 0x39c41a08f3912ba 0x257c49b828d14ba 0x23f42278bd1088e 0x22ac000841b0326)) (q (w 0x2343bd887f1306 0x12f45bf895c8123 0x2c4c4af853d1232 0x2d34309862f13da) (w 0x25c048894d0c1a 0x1c44868a67041a 0x269c4c18a231156 0x256c025814300a6))))) (q (q (q (q (w 0xb6c1658125010a 0x23473c841b00fa 0x246bd800b0242 0x4045807712aa) (w 0x84400b820c8013 0x2147ff8008802f 0x3e541b88d128013 0x9842228a1b08fe)) (q (w 0x43c383ff00e3 0x1c6038800080fb 0xf6c72883411c65 0x35fc4a1408b8002) (w 0x1c40c581c30516 0x1f404589371b4a 0x456f8d4d11d2 0xc4002895b0096))) (q (q (w 0x3f1470640318052 0x234c6ea82751102 0x257a038c4650002 0xedc1a0895d1602) (w 0x3da471985410ace 0x288c56489430f6a 0x44c189a71116 0xbc4ad804b0286)) (q (w 0x21403c8031121a 0x8c014807100a6 0x1dc4aa8009000a 0x28cc1b88af4800b) (w 0xffc22280011c66 0x25540428009000a 0x8d4474400580ee 0xe6c56d83db1c22)))) (q (q (q (w 0x2974728841b0826 0x47198df30682 0x62c49b8029000e 0x50c002878717ea) (w 0x2403c8031121a 0x214025807712aa 0x99c73f400780a6 0xf4c1ed88e90bbe)) (q (w 0x1c613386428063 0xf6c1b688e912ba 0x10dc47e8031051a 0xd0416d8a5d1ca2) (w 0x14c0008e33067e 0x256c025807712aa 0xa4011802f010a 0x24dc3c380790012))) (q (q (w 0x16003895f000a 0x1e19b83ff12a9 0x104a004cc67126d 0x3db2011c18b071e) (w 0x19c2014c39d13ca 0x288c413402f8c4e 0xcec1658405100e 0x10b47df81910002)) (q (w 0x23f4112892912be 0x2f6c6ea4031921a 0x1bd43ec8c671332 0x3dba03bc3410002) (w 0x11d474089af0c4e 0x266449b8a3308ee 0x43ec8b9b18ce 0x1e611281910682))))))))) (q (q (q (q (q (q (q (w 0x277c4a6876b1d0d 0x159c4088e5f0a76 0xdcc49b827d08da 0x3ffc374895d06e2) (w 0x10b400080771286 0x1e411281910682 0x257c00388fd121a 0xc64948fbf0062)) (q (w 0x13ac06a80cf2001 0x184c3b5895b1286 0xa3474086e70dd6 0xd8c23b847512ba) (w 0x11b449b837106d2 0x1c11280010682 0x1de4af88fd085a 0x255409485611955))) (q (q (w 0x189c4c6802109d6 0x23f44af86130ed6 0x39c01d88e880f3 0x1bf437f827318fe) (w 0x1d644aa82fd00b2 0x256c03c84e703be 0x89400083210dce 0xee47e800712be)) (q (w 0xb5c36587e3110d 0xbf402c80830d4a 0x3ffa02cc1df0eb2 0xec041c05900f2) (w 0x32406788d30016 0x1ebc51087c30642 0xce4015885d0f9a 0xb2c4b4881100ee)))) (q (q (q (w 0x6443e489e3080a 0x3db451189a7085a 0xa41c88001000e 0x8944af88fd012e) (w 0x21637a89428077 0x3db451189a70076 0x23f44868225012e 0x15406d403b800e)) (q (w 0x1bc41b082d701be 0x419089430dd6 0xd7c041405585f2 0x32406788d30016) (w 0x1e8c3ef87f100aa 0x11ac17c83a10556 0xac01d893708da 0x101416580770672))) (q (q (w 0x278c5108811134e 0x1f244b48a230f86 0xc404b8f6d0052 0x4190890d0322) (w 0x10b47df8007044a 0xa64af892911fa 0x189c4aa88211ffd 0x447e895f0ed6)) (q (w 0x1f0c51080588063 0xcec1a0846d1026 0x31e201dc3210596 0x22ac0ee83ab0b46) (w 0xd541ac87c51022 0x1d7c37788071002 0x4216803b080a 0x14ec74c830a8077))))) (q (q (q (q (w 0x35c76c83730ad6 0x3a3c7ff40558002 0xec0c58197129a 0x894018805511a6) (w 0x24a447e8fbf000e 0x401480d712be 0x62c57e403b92ba 0x1e7c38d84051ace)) (q (w 0x19c464388690d7a 0xe1429e4055885a 0xb2c01880550a82 0x98419d833d12aa) (w 0x24a401d893706e2 0x3efc003895f044a 0xa400080d711fa 0x34444aa403192ba))) (q (q (w 0x1c8201dc5410ace 0xcf474c80331ace 0x15629d853d0676 0x22202cc00101ae) (w 0x16403bc34106e2 0xc43ec881b0076 0x1c112800112ba 0x24a447e842d1f7e)) (q (w 0x139a018c02912be 0x375413089550c4e 0x260c633885d126e 0xee1a082250002) (w 0x11b43388eb1126d 0x65c747894c80b3 0x217c02c40838316 0xea02cc2251026)))) (q (q (q (w 0x257c47e80070dd2 0x1b9c041895a8077 0x234c1af824119b2 0x894130825f126e) (w 0x162044c00101ae 0x20044f188ab19de 0x89468384050c92 0x256c52b8fc280b3)) (q (w 0x255431380590106 0xec19d82cb0112 0x1c00080d70062 0x24a447e842d1f7e) (w 0x234a018c02912be 0x98412f8937095a 0x1afc48c862712aa 0x24da01dc00712be))) (q (q (w 0x16612d82610e7a 0x3f8c35e83730e39 0x189c68887590a82 0xec4ae805912aa) (w 0x3d6c4c1888b1156 0x257c112800112b6 0x335a01dc943000e 0x150c2cf8c190506)) (q (w 0x112c3ab87590a8e 0x189c42e88ab0ce2 0x16437a898280b3 0x23f44aa8943044a) (w 0x1bac2a48d1080b3 0x10b4112895500b2 0x207a02cc94311fa 0xc44a1825b04c2)))))) (q (q (q (q (q (w 0x1a8402c88fd0052 0x10b401480310076 0x1c4af892911fa 0x13ac359403b9f7e) (w 0x6dc005405983a6 0xf9c1e240898366 0x2361748b7c8117 0xa346ec8e670075)) (q (w 0x16a2048c4730002 0x25600082e911be 0x3ba40138f67134d 0x288c408846d0682) (w 0x85c486820f12d2 0x118c17481f3012e 0x4144828708be 0x78c20d818b044a))) (q (q (w 0x83a04dc9370f0e 0x29744cc83410efe 0x1dac45240a18fb2 0x1bd44a184eb129a) (w 0x257c49b87870142 0x387c2678ecf0d7a 0x3d2413b40a18002 0x18141b9871504fa)) (q (w 0x372405080271dd2 0x8942d48ecf1c3e 0xba40f1841b0316 0x243404d8f810002) (w 0x3b3c69d8e1a8143 0xcec00580330b52 0x6ec0e181bf067e 0xba47c080a1042e)))) (q (q (q (w 0x341a04dc09b0002 0x20ac49b40a1806a 0x278c202841b0846 0x2963a080010f92) (w 0x1d2c00380851a0d 0x9b401d40a98e82 0x35c107890c8157 0x1212057c001012e)) (q (w 0x36fc0578db90ace 0x341c1f980ab0163 0x201c511874b000e 0x2d60548741080a) (w 0x11f41b183691cdd 0x2ac05a841b08fe 0x2d63a583f30002 0x5404c81451511))) (q (q (w 0x83c1068d3306aa 0x9ac48688e911a6 0xfcc01d825504ce 0x2c40424015800e) (w 0x204423582ab002a 0x341c40388011446 0x24dc66c8423080a 0x1d2c0038741016a)) (q (w 0x108c37a8d06802b 0x2c63a580070e82 0x243447485cd10b5 0x1c23f8ceb04ca) (w 0x2cbc46989430e96 0x1d4438640b58002 0x2de4c18a251116 0xd041b8895d0dd6))))) (q (q (q (q (w 0x23f45978fe3016a 0x24dc054841b085a 0x1d0400089430162 0x544aa874b000e) (w 0x1d0405b8d068153 0x6bc53780588163 0x352c30780210016 0x18644a684eb1c6e)) (q (w 0x2c202cc74b0c26 0x37544ae85570dd2 0x1c000834106e2 0x119400a89550e96) (w 0x155c59788d28163 0xa1c3db40b58002 0xec23f8b1f08c2 0x3ffc5fa40b78002))) (q (q (w 0x23a416f890d0292 0x1154326881d19d6 0x23a205dc001050e 0x17ec1e9890d0cb2) (w 0x2f60008a4719d6 0x9944868b5111d1 0xa3415b848104a6 0xcec14780bd08a2)) (q (w 0x2ec05280af067a 0x1c3a083f3016e 0x2c400080a90e96 0x5947888708814b) (w 0x23f405a8a250ea2 0x10ac213842d1116 0x1ba468389830836 0x1c3a080a512ba)))) (q (q (q (w 0x29600a89550e96 0x256c47e82df00b1 0x257432486e70c4e 0xb7c7ff40598002) (w 0xcc04440b18002 0x2d67ff8e8f1562 0x13f418286a31865 0x18641d586710eb2)) (q (w 0x2ee23582ab170e 0x397c47e8541005d 0x2ec4a68fff016a 0xcf419d80590df6) (w 0x274440888ab015e 0x201c4008a2310aa 0x108c1a084051a0e 0x2a4052893719b2))) (q (q (w 0x1d04003801512aa 0xbe1f980010e96 0x19c202ccf351ffd 0xaec2a0828d1f3e) (w 0x2c47ff8dfb1e6a 0x214057833d0676 0x2964e88a230002 0x15203bc0770001)) (q (w 0x255404280af0ace 0x288c4088077014a 0xfcc20288071002 0x156000802f12be) (w 0x106c02c81471ffd 0x2966158ffe80b3 0x2140528dcd1859 0x41b68367051a))))))) (q (q (q (q (q (q (w 0x2943678ffe814b 0x1641b8893714be 0x257c1f9800100aa 0x4dc0454055805e) (w 0x1661ed88e90e52 0x24dc1468a5f1ca2 0xd041b8836706da 0xe3c20d800107e6)) (q (w 0x30e471a871c8117 0x1d9c079806c8153 0x180c19d864705ea 0x1b6c3678001015e) (w 0x18ec044860e80db 0x1b44a188cf129a 0x3a5c402895b0d7a 0x288c00086cf0db6))) (q (q (w 0x256c35784cf134e 0x297c05486bd0d9e 0x341c20d808b07e6 0x21fc017895f1746) (w 0x257c28280550ef6 0x13c3c3406d805e 0xd4017895f00da 0xfcc01a406d87e6)) (q (w 0x22401b8d768113 0x226036802f12be 0x162045c9370f0e 0x297c5d18e51071e) (w 0x256c6bb86e70836 0xfcc146808b0096 0x1b44ae802f12be 0x16649b87870682)))) (q (q (q (w 0x132a045c013126d 0x297c04589550c8a 0x12c4ad8d770dce 0x2574017895f07e6) (w 0x24dc3c3834100da 0x41b288d3062a 0x257c00080591be2 0xd040444059805e)) (q (w 0x1e9a044c9370f0e 0x1da440784d30f36 0x22c51189550c8a 0x1b9c20d8a5f134e) (w 0x224025895b1aee 0x24dc02c836b11a6 0x257c1f980010f0e 0xd04036895d005e))) (q (q (w 0x114c136805e80b3 0x41b48363051a 0xa340178b7280bf 0x164000836906c6) (w 0xda41b1828d1f6a 0xbc4af80590002 0xd8c67d408980da 0x164017895f06d2)) (q (w 0xd4763408b8002 0x22c30984e713a2 0x25741f98955066e 0x1642328dd500da) (w 0x19d45f4408b8002 0x1d9c756847d0eee 0x1b439483e5029e 0xfdc474845306de))))) (q (q (q (q (w 0x41b48363051a 0xbc4af80590116 0x2534309882c8153 0x10c5a48767099e) (w 0x984394814f121a 0x23a4229876f045a 0x10e4ae86e907ee 0x341c4d3802d1045)) (q (w 0x1ba40548043006a 0xfdc02f88e911fa 0xda414680890116 0xfcc000805906c6) (w 0x1b44ae802f12be 0x52401a8bf4805b 0xfcc23f8261121a 0x106c0504043805a))) (q (q (w 0x257437483f30086 0x13bc010404380da 0x12c013849f1e76 0x146429d40598002) (w 0x1da456386e11d32 0x288c32280af0676 0x269c20d8a5f006e 0xfcc49b80591a0e)) (q (w 0x1b44ae86e9005a 0x166017895f0002 0x1645cf804311d1 0x11ea021c02f12be) (w 0xb4683841b07da 0x11ec3b0900080b3 0x13ac4fc86b31326 0x12c0138df109de)))) (q (q (q (w 0x2574374802d00b2 0xbc4af800100da 0x194035890c80b3 0x341c20d847b07a6) (w 0xfcc02c88e9006a 0x1b44ae86e9005a 0x234c03a87a680b3 0x212449b8955167a)) (q (w 0x288c4c1885d116e 0xdc73286e9134e 0x5a44ae893714be 0x209c486405f92be) (w 0x288c02f88e900e6 0xfcc68389a714be 0x1b44ae86e9005e 0xd402c89370086))) (q (q (w 0x3a344a6404387e6 0x2c03384cf09ba 0x3d84543807f012e 0xa64149895b067a) (w 0xf3c16f82dd051e 0x3b241e98bff103a 0x10a4212839308f6 0x1e6420284070836)) (q (w 0x1f243e587cd13c6 0x24344748149135e 0x98413988d311fa 0x8b4076895504da) (w 0x10c3b78787066e 0x2574017895f0002 0x2a1a021c02d00da 0xf3c4ad84db0526)))))) (q (q (q (q (w 0x5246f8849b17e2 0x234c761890d0852 0x98447e88e9051a 0x39d41e983e504ea) (w 0x11ec23f8ec91012 0x1e1c19b841b12aa 0x1e6441b89a7080a 0x1f2c3e68a2313c6)) (q (w 0x257437480010f92 0x1661f980351286 0x9b4130868711d1 0x11ec23f895507da) (w 0x12402fc787066e 0xb4017895f0836 0x2552024c06d12ba 0x2cfc4a6805103c2))) (q (q (w 0x33444698251018a 0x194728890d06be 0x297c01a800107b6 0x2b4105405187e6) (w 0x2fd4107835b02aa 0x23a4039890d1ea6 0x24dc20f8a5f00a2 0x1ba4016805f0092)) (q (w 0x10c4a1806d12ba 0xe8c20d83f3006a 0x1b4016804300b2 0x389a024c02f12be) (w 0x26bc146890d04c2 0x23f4229845711d2 0x2554404805f01f6 0x341c3c3833700a3)))) (q (q (q (w 0x1ba401680590092 0x257c021806d12ba 0x1261f98035005e 0x1e1c19b8a2300a1) (w 0x1242038ba3100e 0xbc4af83f3006a 0x1b44ae86e9005a 0x1bec3b6823c805f)) (q (w 0x14616d82448093 0x279c0a480170799 0x10bc00289b9121a 0x23a447e8a5f0842) (w 0x288c469897d0092 0x22dc4d3835f0f32 0x12c4ad86e71ca2 0x119437d8001006e))) (w 0x84200bc41b0f0a 0x25c19c838f1e1a 0x12c3a382e91a3e 0x93))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,174),(1,218254266155014),(2,1532055),(3,2064513),(4,7084112734734988476448),(7,15975591984956201959449),(9,5131915132055050878098154520313873),(10,8301597815561131393050),(11,76472859634400960713261088),(12,1020096748584278056303680004144),(14,36391876071953060656376129366188621838),(15,127242025171212126428184583),(16,8670960626971994349706),(17,103366642786331),(19,1785979),(20,1135009371484569756),(22,797169572456431642),(23,32438411853850),(24,1135020918034407580),(26,1523835),(27,1139542662892224573),(28,673463562802440916150704545799),(29,138550948667548),(31,626470204098418309587654795422),(32,37178048040376698394853405),(33,932277561277546522),(34,129204361617547),(35,8670816494188510830730),(36,463042773885849314259030499350),(37,1917051),(39,16980517057),(40,139100771705005),(41,33),(42,596725789063286446617149046810),(48,316949526353249161030274375699),(52,515045623493335096181234794527),(54,1085399948608143386),(55,1139543212648169641),(56,68007870320081505925029953),(57,10671595673),(59,11807001671999678808096),(60,76170997537767176134541405),(62,1053966020413481089),(64,139102919499964),(65,8670902037835640184859),(66,1687663),(67,1288113062418833437),(70,1103511113872875695),(71,97318524297328),(72,7121294491748782055580),(73,106115489947808),(74,1080993116138725552),(77,8670834509688343896219),(78,16175079553),(82,9335137998561481039983),(85,1135030814109024417),(91,1135013221453136028),(92,1058466319291236430),(102,139104395919438),(121,96768768565387),(125,139103321989273),(127,116011966996633),(134,66499000306695076416053262),(135,15827882929327587328032),(139,2140056527770289782790),(141,283149325649062256186183524473715044900886),(160,29233222134318968627579568247580972940413278273551),(165,1139543212648005808),(185,114362766901326),(187,1085470876840091821),(190,1013430875927584921),(202,97318524493936),(206,1751932692720738310),(226,120409073868934),(227,120409073770635),(231,123709286916303),(249,1058448728514699406),(258,132505983983792),(262,1288047087694594070),(263,1288047087694594062),(264,1288047087694561294),(266,132505111224489),(279,4759620302420043833361),(280,4722659243235783942158),(283,38689205310393031751581713),(285,139103322218607),(290,139100771688618),(294,111611974221965),(322,222104838832168),(335,100949364703452945466384398),(340,108816532138537039744794694),(344,25390246441296929262764041),(361,470971068715957709050571929408098990768134),(362,17531121683048928624328710),(369,132506923262125),(370,1288061931168718877),(374,9335133493865228181704),(375,1288143304626659342),(392,1013416031379906705),(396,8892344070006086574249),(404,3288653839),(411,1056865),(446,106393736952049907867975712),(451,1139513521874526272),(452,302085178237160657725253959702),(453,106393737208768282848141344),(469,940931148534693687421135396896),(471,7707632599821125173400819768852552),(481,183623811194894),(503,305336560085650420465564650632407396617801544757477392),(511,16913277057),(550,11806479192865622130720),(563,4722915982503230095382),(564,14564368480),(578,1966191),(607,936862535235526801),(610,316949526353249156084284080157),(613,139102986313901),(614,623992811276126011666770133146),(617,1139534414742806685),(628,12987070831177367224352),(630,12765583798203610259485),(634,139102919450829),(651,1080994218401956027),(653,8080525187430506422427),(655,36874451373270504814387225),(661,12322920481182758551622),(662,12322920481182758551566),(664,12322920480632667160590),(665,1837517581872365639),(667,1085481871218172074),(678,129207717535951),(701,1085484072322039984),(711,124523528879916753845878816),(717,123709823779017),(722,37363873246775840956135855083898335151892434722856),(724,1135039063264813231),(727,1013412732240928897),(735,188022394601494),(746,1288116358806216729),(750,123708548259985),(757,12765628834750780792858),(758,576519582283071567),(760,19647258394216945615552526),(767,12765696388745191309338),(771,1013430876934512797),(782,8302025745496796520607),(783,1837537373954220104),(793,8043618171432042995739),(795,38690127742189355055325198),(798,9298217465177468952718),(801,68007981018560346691821633),(813,86446239720617418101612566),(814,93693891013597942071246854),(816,72846414644858892733243558),(817,316941969755170267668999782414),(822,15200693613227128643609),(823,12987084341976316444704),(824,12987084341976316379168),(825,12987084341976047943712),(840,12322934001327489499150),(851,932341341542989970),(854,8634058125027579117706),(860,596758130965322023223344234618),(873,2596457951153457568666987843158048),(879,33853944816841031611220008),(881,1135039612953428137),(917,1013424278790725789),(923,4722659249832853717017),(949,138553096110173),(950,1013398437381414961),(955,8855364983774905630742),(957,233105056022638),(963,1572993),(964,213856219643910),(965,113813010628742),(967,213308745809960),(970,224851335921670),(971,224853617901608),(972,3449143),(976,7708226831593123118503808989888592),(980,37478951172067865624117276),(982,38690127728653815886839840),(983,3481873),(989,13577857549290095378480),(990,3514649),(993,3416349),(999,213310893555784),(1000,8892380088356604084384),(1004,237503102533742),(1006,3186987),(1023,3547447),(1024,3383611),(1028,1139534413736312989),(1029,134154915610729),(1031,130307833077937),(1037,3547457),(1038,96768768688296),(1043,157232310509594),(1044,224306009833544),(1051,3481935),(1052,3514703),(1056,8264825959242831462432),(1057,9003096604688644841656),(1059,128104917229738),(1060,3449175),(1062,3514711),(1064,2842945),(1075,4612181467718820233248),(1081,3449191),(1087,3481963),(1095,1139544862318485724),(1103,1504261105521393743),(1113,3383631),(1115,230906032767086),(1116,563012083009585200),(1117,2596428236965737206653307278721056),(1119,106115020087453),(1124,1058466323049865370),(1127,4722852930459380867114),(1132,12322906976431257542726),(1145,132506251927705),(1164,14020088508102268911676),(1166,319412711566921236721759887377),(1187,14161445043),(1201,113813011112078),(1204,3383583),(1208,1139516821147615407),(1209,932357836364963985),(1212,1013428676904624273),(1215,4501501003274817765401),(1216,170428060712991),(1217,227057742069870),(1220,38690127728671410220630048),(1221,38690127728671409952129056),(1226,563012083009781840),(1227,116562259992721),(1228,3547423),(1229,37480722275694266527842348),(1231,1058448728514674830),(1235,235304079278190),(1239,1288061931101593625),(1244,1013406134097330321),(1250,1139543212648366288),(1253,1013424278857834649),(1255,932341340871843994),(1256,3514721),(1258,29319845686888028321480733),(1263,3383643),(1265,3416379),(1273,139103322218696),(1278,792352656434416219274722344992),(1283,38688024520591390814707734),(1293,1139516820342284448),(1296,3416445),(1297,3514655),(1298,38690127728671410220564512),(1301,932341891634380959),(1305,106114953126063),(1310,1058448728581857446),(1312,842269348257251467),(1313,1062978718233223343),(1314,932341340804694166),(1315,1085473625686343855),(1317,3416411),(1321,1053956124741828779),(1326,38690127728653815886774304),(1327,102265050898493),(1331,38690127728635671998545934),(1332,302090617444014657728374104078),(1340,123708011454494),(1348,1918659564040838266886),(1349,8892375592454631850127),(1351,57128423450335020332531856),(1357,13356040359),(1366,12416549017),(1368,1058466322848465038),(1370,139104396075178),(1371,1058448728581857422),(1376,37176867300126196687437846),(1378,139104060407989),(1379,1139531663749259406),(1390,1288079523354763293),(1391,87421443301514),(1395,132506252288176),(1399,96217938935951),(1402,1139542662825083061),(1403,1139531666299560123),(1408,13577366650333239574576),(1410,121510599155912),(1414,15101272268),(1417,123709890977992),(1418,1058442130840871051),(1420,9335151511563212128460),(1423,106115020226720),(1424,132506252378321),(1426,123709555318944),(1428,9335137988667957174448),(1429,123709823721632),(1437,29319845722916825407553568),(1438,12987016787981636993041),(1447,1288046537804562457),(1451,38690127728668661374402586),(1454,27506161805062804009533446),(1456,8634058125577939419334),(1459,11806479192865420607517),(1461,1135037413930541228),(1463,11806492703664571146265),(1464,4722803375469108658198),(1466,3357681261970483920902),(1467,123709622419609),(1468,104576031414278396255133725),(1469,6369414464686187078001509626396716),(1473,1842040971433844776),(1475,12765709902292852490266),(1478,788217356233130129),(1482,711617124334043162),(1485,228707009511534),(1492,4722915982501082447894),(1494,114363102478471),(1499,114363102478536),(1502,130307229155533),(1504,129207717552333),(1511,1062978719307120844),(1515,1504264404458922058),(1517,10551893412126692425745),(1518,11806492703663765848089),(1527,1288079523287638041),(1530,38690127728635671998578710),(1535,12953526444),(1537,132505111232621),(1544,1135039063265091786),(1547,792729753094414482),(1549,224306882355276),(1553,9335133493865228107976),(1557,1139543212648267957),(1558,139103053611165),(1563,132506990485703),(1567,76473192180282118280691916),(1581,1139543212648243401),(1583,846779546028187787),(1585,120960977633482),(1591,120960977158219),(1592,130304208887976),(1596,526967339380736040),(1598,1085473625417687185),(1604,87971601793039),(1606,132506923425997),(1609,106114684551321),(1612,11806479192865622065184),(1614,139102986395829),(1620,309514329630174497402702397472),(1622,869298094256513184),(1624,932332544577454225),(1628,120960977592525),(1633,127557845844085),(1636,986399382491603098),(1639,4612122915974116933661),(1648,9298244509316631068873),(1651,1288079525166710815),(1654,9335137998014946975950),(1661,1139531664957210792),(1664,139103322112160),(1665,1139544861915709645),(1667,38690127728651067040546842),(1669,869298093920878737),(1671,123709622460623),(1672,37783433363960437533835293),(1679,1058448728716075162),(1683,309514329703889412803088572422),(1687,123709890822301),(1688,1013428677374443677),(1692,851283146058317978),(1693,8892398110452433166478),(1697,1058449279075868826),(1699,96218677100678),(1704,936862535235526815),(1705,139104060448981),(1706,1058465773025312906),(1715,15637733510),(1716,869295894964723857),(1717,103366643761299),(1718,576527828418945046),(1720,10551947455322220896270),(1723,2596450506284257890817661898850330),(1735,986402131404865678),(1736,129207314800810),(1744,131947905556497),(1753,1824026575072108616),(1760,316949526242514630302677254161),(1762,15637995654),(1764,15772262570),(1770,97318523633680),(1772,106115557187752),(1777,986399381686542483),(1779,102816753819818),(1784,139103992930477),(1788,188030313496598),(1789,1139543212648366256),(1791,109414096011096783904923722),(1794,986391685037899935),(1799,3357681263619953197062),(1807,129206173786287),(1811,106114684625056),(1814,869293695941574816),(1816,123709286916241),(1818,1139540462124204220),(1822,1080994218401956011),(1829,1085491220020134100),(1830,1139544862318485692),(1832,38690127728653815618338848),(1836,19194429454),(1839,1058466322915647630),(1842,15033630809),(1844,96768768655499),(1848,128104850071694),(1849,8634058125027780444298),(1851,842269899086880907),(1858,129207314538635),(1859,12766061180315008196639),(1863,1058466322848104590),(1864,15637995687),(1870,130307833176253),(1877,936862533691826311),(1882,1058449279075877039),(1884,62871780364736984255660168),(1889,113259362263121),(1892,106115489980585),(1895,129758144192687),(1897,10604445719),(1898,990912328102273181),(1902,8670811983992216232071),(1908,8080516174183870578843),(1910,235303877951601),(1915,37782510950181810334679046),(1916,12323339334091253866510),(1929,213857092165642),(1936,138548934615101),(1938,123709823328401),(1942,123709018439840),(1946,1139543212648169648),(1948,1085495068646301872),(1949,123709890707579),(1952,129206173704365),(1961,302090617960550519438393475103),(1962,123709622460561),(1965,15705161839),(1966,65288783413194361027068039),(1971,16979935343),(1983,34156102417216046910119953),(1984,139100906021032),(1988,38689684921224353523425305),(1995,37782510950181813489213480),(1996,85770296369245),(2005,129757137567868),(2006,98967926169768),(2015,16912957563),(2024,106114214764689),(2033,113259362132049),(2044,1013424279059169433),(2047,1917039),(2065,1687623),(2077,1013430327245922507),(2091,114852565058373786924490781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1556528 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c19e828f0cb9 0x4533809700b6 0x19c202cc8b70f32 0x204442e846d0032) (w 0xdc46d04019866e 0x17e00089371baa 0x41b2836b0519 0x19e211895e80cb)) (q (w 0x250a035c0731cc9 0x1843ca4075919e 0x135c14f80ad0166 0x2364299877b106e) (w 0x1ab2030c77b106e 0x39ca03fc53f00f6 0xcc251878b00f6 0x250c2f2833d00fe))) (q (q (w 0x1ac486895b00c2 0x185c333861b11fa 0xcdc4c58a250b3a 0x32419d800100a6) (w 0x44ad80611286 0x1ac48686170b3a 0x262c512861b11fa 0x1863338053066e)) (q (w 0x24a403fc1a10085 0x32419d8ab70596 0x32b2044c00100a6 0x106c01b8269163e) (w 0xba449481a11a0e 0x1a42045c0010596 0xcec04b820f0bde 0x18404489430116)))) (q (q (q (w 0x199c000806b121a 0x269c511877b106e 0x18644af86fb1316 0x14c512861b11fa) (w 0x1ac4864061866e 0x2263338e6480d7 0x14c4d38a2319cd 0x4c1c3408b866e)) (q (w 0x40458929089e 0x186c47e861912be 0x234c19b8053144a 0x186c47e806b00c2) (w 0xcdc4c58a250cce 0xa1c40e401380a6 0x3962030c6e11c7a 0xcec515806b812e))) (q (q (w 0x3fc306408b8002 0xc3c529828d0a36 0x1ca403087690116 0x399465c8b191846) (w 0x269c51186670002 0x14c51286131316 0x4c4a686fb066e 0x318c24482ec8117)) (q (w 0x22c4a18bd7099e 0x2894309877b106e 0x253437d833700a6 0x330c2d2408b8026) (w 0x55c19483cf07a6 0x3994039890d1cb2 0x222c45b87990cce 0x269c51189831156))))) (q (q (q (q (w 0x23f419b898b0b8a 0x1afc050c0531a22 0x262c259861f0d1e 0x2c044ca82af144a) (w 0x22c4af89831116 0x22e029833712b6 0x2dec1c886930f2d 0x1d4436485a91252)) (q (w 0x222c00083210e1a 0x1bec5cd89e31306 0x282054c95f0d42 0x1a3c05482af0e06) (w 0x36cc3f0861f0116 0x257c19b8053144a 0x24a41c88b7a8143 0x1a8400083210b52))) (q (q (w 0x1a22056cb9b13c6 0xc1405687970546 0x284384870f0ea2 0x187c43687e10d06) (w 0x222c45b88731b66 0xcdc0298a251306 0x257c04586a10df6 0xcdc029898b0b96)) (q (w 0x250c4cb80208143 0x13fc39d8bd70e4e 0x1e5c3848c1b0d1e 0xf4c1ea899b11a6) (w 0x1eb41ab835b06be 0x20dc4c1888b14ba 0x1a8430985c50ef6 0x172c0008e850e96)))) (q (q (q (w 0xcdc4c58a250b3a 0xb9448640ad80a6 0x24a4132825911fa 0x25602980951926) (w 0x25449b80370159 0x253404580a10112 0x269c51186fb0026 0x4e02983371316)) (q (w 0x2266fd872f111d 0x123c24b8ab11285 0x1a0c72c82a9012e 0x2534436887900e6) (w 0x344430c8db311fa 0x39942e5808912be 0x288c45b88730cce 0x2894309898b134e))) (q (q (w 0x4c4ae833700a6 0x113449440898d42 0x22e029800113fa 0x318c34587271015) (w 0x2b1c2678aad051e 0x25c4a6852b067a 0x39941e185ed092e 0x22dc4398667019a)) (q (w 0x262c2e2877b106e 0xcdc0298a250c26 0x256c000801312ba 0x67408b40958112) (w 0x26041e8800d0742 0x16c19e828f053a 0x39640ab8827012e 0x172c03987cf121a)))))) (q (q (q (q (q (w 0x199c02980011cca 0x288c45b87990dc6 0x25744c5859d134e 0x23f431180890026) (w 0x289404a895f1a22 0x1eea006c33700a6 0x2b143ee895f0152 0x12cc35e87cf1052)) (q (w 0xa34387870d0b1e 0xdc41b1836912ba 0x184c4c1888b0002 0xcdc4c58a250b3a) (w 0x4e006834100a6 0x1ca438681950519 0x1da426587670d7a 0x172c1ec8f9712be))) (q (q (w 0xd0430983370002 0x24dc52e8e510836 0x289400683410026 0x260c44580531316) (w 0x16a44ad400d866e 0x25742c783af0d7e 0x326449488ab0002 0xcdc4c1881112be)) (q (w 0x3433484af00a6 0x98c2a888d28027 0x4dc5c181831836 0x21040bb828d07b2) (w 0x199c0008013042a 0x39441e9841b0a82 0x1452e843711fa 0x20444af8c991252)))) (q (q (q (w 0x171402983371306 0x256a009c00d0cd2 0x133c6a184151bfe 0x184c3a88ed50372) (w 0x4c4338989129a 0x10dc64c88fd1252 0x260c408800112be 0x297420d877b10fe)) (q (w 0x234a009c053066e 0x155c289894312e6 0x257401b86e10a92 0x32743b4828d042a) (w 0x22620d85410002 0x7541ec87a905ee 0x29741d38465001a 0x1d2c02983371ca2))) (q (q (w 0x91204ac01307e6 0x119404487690626 0x184c0098a5d0836 0x3419b80531312) (w 0x25c03489428113 0x1cc4868a691ea6 0x342a0897f11d2 0x29740448a5f1252)) (q (w 0x306a034c053066e 0x3d4c066895d0b1e 0x23a43cb8073121a 0x297c20f897f07b2) (w 0x29741d389831252 0x4c02983371ca2 0x1d2044c0690b8a 0x62c6a1895b1ce6))))) (q (q (q (q (w 0x253472c8827012e 0x30b448682fb0612 0x317c03987a90c76 0x288c00081d5012a) (w 0x29741d3841b134e 0x4c04483f30e96 0x14c19b8e5107b2 0x257203ac97f11d2)) (q (w 0x306c2a1854f019a 0x1d447e84330f2e 0x29741d3800d07b2 0x171402983371ca2) (w 0x5ca009c01300d2 0x133c2a0848f0a4a 0x250c25f88d280d3 0x150400085490aae))) (q (q (w 0x2ca40628fe280eb 0xcf47c080811cb2 0x1a2c14783290cc2 0x123416586af00d2) (w 0x1af436c895b103a 0x1c7479a871f0d2e 0x22dc4398001042a 0x269c511877b10fe)) (q (w 0xd040068541066e 0xcf4147868a80d3 0x250c469848f0192 0x15242ab808180ea) (w 0x21cc000806912ba 0xd040068337116e 0x1c1c38f895c80d3 0x342a080690d1e)))) (q (q (q (w 0x2622034c0130682 0x15441428db3075e 0xe7c46983550aaa 0xce419e8c710192) (w 0x22ac029828f0546 0x1a44af83371306 0x438e86bd042a 0x342a080130682)) (q (w 0x3544035853c8113 0x21cc044868b091e 0xcdc4d38a23116e 0x1504000871f0d1e) (w 0x1ae0098341001a 0x1fbc1f74089a046 0x2a243c487950602 0x83c53380630036))) (q (q (w 0xe7c005890d0216 0x14c463880c1018a 0xca419c8e69067a 0x224345828f0546) (w 0x1ac4a18fe30a96 0x85438e871f0d1e 0x22dc43980530642 0x1dec41b89831156)) (q (w 0x150419b89a71446 0x257c0098341001a 0x20200dc00100d2 0x25742a485570e0e) (w 0x400983410036 0x3419b88b710e6 0x35a46ec80288027 0x2ffc58f8a4718fa))))))) (q (q (q (q (q (q (w 0x1c74423831318e2 0x6e000871f042a 0xae47e8824d1d71 0x14ec19e8a9b050e) (w 0x1d44a180298192 0x234c00d895d0a92 0x3402f85410002 0x6e3a58013126e)) (q (w 0x291c6ec84510075 0xc4c6388bff163e 0x1c7c10a871d108e 0x1d2c00d855712ba) (w 0x3402f85410002 0x234a00dc013126e 0x155c03a89430052 0x257c027895d0a92))) (q (q (w 0x17c2a080010036 0x360098937001a 0x4e19e8e910a79 0x6e000809705dd) (w 0x9c02589471191 0x13e01a800c8053 0x31448681570091 0x250c095801d1fc6)) (q (w 0xac1d980290016 0x3ba404b83390832 0x3ad455b82e9038e 0x9c19b8053009e) (w 0x76000800d0096 0x47f18549011d 0x1d3408740298a46 0x11b445d895f1032)))) (q (q (q (w 0x1946ea895d0892 0x14c00080df06e6 0x741a0800d066e 0x10fc1c640498836) (w 0x290a027c3150512 0x6435e88b31df2 0x7cc49b80971176 0x1bec027828d06d2)) (q (w 0x12c19b80530002 0xc5420d8341001a 0x6600e80290092 0x111c4af8f990ce1) (w 0x20641468f8113a2 0x644ae807706da 0xcdc02980010052 0x6600e83150836))) (q (q (w 0x644a184eb1c3d 0x4006804b004e 0x2dc427f80408033 0x250c7f1852d046e) (w 0x3b74353809711a6 0x20dc1e8828f133e 0x209c3e587cd0f32 0xfcc19b805302ae)) (q (w 0xe3c0e2818b1ad6 0xba4702890d0822 0x646a181b911fa 0x3401380010096) (w 0x11b2006c00d006a 0x2174338805f14be 0x186c42b89df1036 0x133c275894d09da))))) (q (q (q (q (w 0xd0419b80530d76 0x257a00cc1d507e6 0x275430986271856 0xdb41b38937051a) (w 0xa4375895d06e2 0x3400080191286 0x660068fff0682 0x2e1a00ecfff0019)) (q (w 0x257a020cc9910a2 0x3402980411ece 0x24dc45f8a328083 0x133c275894d0082) (w 0x741a080010d76 0xb4165801911fa 0x1b3c052404180a6 0x27441be4049801a))) (q (q (w 0x1244af8c991032 0x1bac4ae8371126e 0x7402089430052 0xb2c00c88fd00e6) (w 0x199c0298001005a 0x1061a0800d066e 0x13e22381ad1a85 0x333c4cf85c51eb9)) (q (w 0x257c0058aef04fe 0x39346b58047076a 0x1452086670822 0xba46f3808d126e) (w 0x11e000804f11fa 0x6ec04d8aef0441 0x13c0238f81099a 0xdb41b38373051a)))) (q (q (q (w 0x141a0800106e2 0x347ff800d090a 0x274459e895c808f 0x11bc4af88190092) (w 0x234c49b83db1952 0x253447e8cb104a6 0x35c46489cf0106 0xd0419b80530002)) (q (w 0x11c49480410316 0x2f7449b404f803a 0x257443483711036 0x250c01486eb0ce6) (w 0x56c4748e65009e 0x199c0298001024a 0x13e1a0800d066e 0x19c402b803d1ded))) (q (q (w 0x274401c80e501ce 0x326440b88190f5e 0x12449b88e912be 0x257447e837100e6) (w 0xa4375801911a6 0x250c04b833501ea 0x13c5228223043a 0xcdc02980010216)) (q (w 0x1040c58341001a 0xe600e80471252 0x23f201ec6f50019 0x2b7c03982eb0032) (w 0xe45778223003a 0x11c49480410316 0xe2c75540198002 0x206458a89d10016)))))) (q (q (q (q (q (w 0xf6c503846f051e 0x20c47e8253126e 0x64474803d1286 0x2bbc111821f0286) (w 0x1040c5801d0072 0x41a080471252 0x6619b866700a6 0x27440b880e10ce5)) (q (w 0xf3c73287fd0f7a 0x14c0a18a0707b6 0xa3c47483370cce 0x400c80d7067a) (w 0x14c0c580428073 0x28ac17489290596 0xe449b403d8002 0x273c658825311a6))) (q (q (w 0x64000803d148a 0x23f404180428073 0x14c17489290072 0x406b8a2b0596) (w 0x4c38f40398032 0x3401c8ffe8027 0x21201cc00d010a 0x40068005148a)) (q (w 0xcc3568f5a807b 0x2bbc00582e9067a 0xf40e181bb182e 0x6400680011cee) (w 0x25741658054807b 0x256c7ad86e71456 0x1dd419b80530002 0xf44948019001a)))) (q (q (q (w 0x24dc1af8d768083 0xc412c895d006e 0x35c165822100da 0x1dd419b80531456) (w 0x234c01e892900e6 0x340798adf171a 0x10401c80010032 0xc600680850316)) (q (w 0x2b7a023c0850019 0x11c5158a4505d6 0xc401c80190002 0x253403d8d8e808f) (w 0x35c522819715be 0x11c7ad80411456 0x23f401e89290062 0x400c803900e6))) (q (q (w 0x1fc4a64019801a 0x419d8e8f0596 0x7400c890d00a6 0xc600686f51286) (w 0x387c0158d671515 0x14da015ca3d156e 0x15ea01cc6b90a6a 0x23f44a68cc90912)) (q (w 0xb2c02181910342 0x24a401880390d76 0xcdc02980010056 0x323400c890d0eea) (w 0x1ba44ae86f51286 0x1aea00ec01d001a 0x154165833b0072 0x14c000802b1252))))) (q (q (q (q (w 0x740c58775066e 0x250c374895d1ffe 0xac200ec00d0dea 0x16742868307096a) (w 0x198c07280e70ce2 0x25a442e87cd0f5e 0xf647cb4031841e 0xa343098c2b12be)) (q (w 0x24dc237836706da 0xcdc03b834106e2 0xdcc469855500a6 0x11ba01cc01d0002) (w 0x41b8893707b2 0xcdc00e834100a6 0x1dd419b83ae807b 0x23452f4041801a))) (q (q (w 0x10e02486cf0eca 0xf436f804112be 0x15542a880390cde 0x1dc237841b0062) (w 0x25a4510881110ba 0xcdc029820f0f92 0x1a841a08019121a 0x234c1b889370df6)) (q (w 0xdb4146839f06e6 0xc600e800106ce 0xa341b88043126d 0x74000836706da) (w 0xcc69d40398836 0x6c44cf800b0d6a 0x23f41748d4318be 0x257c64c84371252)))) (q (q (q (w 0x14c03b841b0072 0xdc449b8341066e 0xf64a1801d0002 0x243421a8f130f1d) (w 0x2a020c39f0032 0x317c6b58185004a 0x10e0008447026e 0x11e0ee812f0305)) (q (w 0x14c47e827d0c4e 0xdcc1b880190cce 0x267a027c01d0002 0x10e00082e90086) (w 0x10c49483c70805 0x343ba8041009e 0xdb41468371126e 0xf4c2e2809906ce))) (q (q (w 0x50c40987c31002 0x25a4106816b11d2 0x234c053803d1022 0x25c00e800106e6) (w 0x6448680530062 0x9f430980468083 0x124615803911fa 0x5ac474804112be)) (q (w 0x25a43e1820d0286 0x14c01e88111026 0xdb414683710cce 0xc4053809706ce) (w 0xdcc4698019121a 0xf4c2e2801d0002 0x41b8893707b2 0x3d9c0334041803a)))))))) (q (q (q (q (q (q (q (w 0x1f7c00181130806 0xc8401682cb05ae 0x7400687750002 0x14c4b4820d1002) (w 0x1042001c019121a 0x9f40c18a8f076a 0x4174899f0086 0x612021c0190cce)) (q (w 0x257c012804f026e 0x107c19f8f671a8e 0x24a401680030596 0xa34350800d0086) (w 0x27c04b836706da 0xdcc46980310132 0x50c40987c30b8a 0x11bc4088969041a))) (q (q (w 0x41b889370082 0x14c19b801d0682 0x199c7328019121a 0x640a4890c8007) (w 0x941f388e8804b 0x20444b4820d0006 0xcdc029804108de 0xa341b889370682)) (q (w 0x74000836706da 0x2532001c019121a 0x19cc27485411cbe 0xf2012c33700a6) (w 0x250c01288691036 0xe43098b3a804b 0xc012895f1856 0x234c0188097014e)))) (q (q (q (w 0xd9c1b98937051a 0x14c000837106da 0x741a08019121a 0x3d02001c00d090a) (w 0x24a40d0894d09d6 0x243400083151a86 0xc0c5801d0032 0xb6374800c804b)) (q (w 0x253474783351b21 0x64486818b0342 0xc600e80010006 0x24a41748d391a85) (w 0xdb414680310073 0x74000802d12ba 0x9601280030316 0x19c425a80111a4d))) (q (q (w 0x1ebc4e880e70ce6 0x108c40b88190be2 0x23f4024895f1932 0xd0419b80530322) (w 0xdc449b80290006 0x25741b988d3014e 0x74000800d0dd6 0x944a18019121a)) (q (w 0xdb41b3828d0072 0x944a186eb12ba 0x3400080030316 0xe0068fff003a) (w 0x1dac29685410e55 0x69400a85ff00ba 0x16242c58b5d16ea 0x16fc48684990922))))) (q (q (q (q (w 0x14c0a78f8908ce 0x257c4a6800312aa 0x1dec41b88b71092 0x1c0138b9b1496) (w 0x2ac3b68008801b 0x33b461540098076 0xc4aa82550076 0x114c01d8b1e8023)) (q (w 0x2434008821e802b 0x1b4041818b0322 0x14c00082cb066a 0x5404840119252) (w 0x120423d8dd904da 0x200ac00312aa 0x6600189550b5e 0x25544f98d2f1e41))) (q (q (w 0x10dc7d5401d8006 0x7433e826711fa 0x106c1ed88e90bbe 0x11943c38a5d1ca2) (w 0x96001895500a6 0x22e44af84531c69 0xda41b1895d051a 0x203c012893706e2)) (q (w 0x256c02580010682 0x64402c40298a82 0xb6025805317ea 0xc6486822f11d1) (w 0x159c2ad80611aa5 0xffc0188943039e 0x23a44698149005a 0x9cc13a88fd121a)))) (q (q (q (w 0x2554000826d04c2 0xc601485410006 0x458f8a1b1c59 0x250c0a78d6c8073) (w 0x324c68788e9007b 0xc4aa804b0b8a 0x1f4405b4041800e 0x3a7448c895d0e36)) (q (w 0x10433e86131a5e 0x257c00389831156 0xc423f841b0072 0x256c025800312aa) (w 0xf6463c40318052 0x1d643d685970d8a 0x7424683ab0eae 0x14c33e8b250c26))) (q (q (w 0x24dc4ad800312aa 0x1e1c4c188ab1022 0x3d5446940418096 0xc4aa88b906be) (w 0x53c6fc40438a82 0x159c59085d711d2 0x1714021895d008f 0x256c00189550082)) (q (w 0x1e1c4d3884d126e 0x11a020c04b0062 0xc4aa867d0b8a 0x11e00184688087) (w 0x126469835f0049 0x11c2468e310a32 0x27cc33e804312ba 0xc4aa804112be)))))) (q (q (q (q (q (w 0x1e1c4d3884d126e 0x122020c04b0062 0x25542468e31177a 0x18401240438006) (w 0xa400088d306be 0x19e44ae80430916 0x24dc00189550082 0x8a012c04b0062)) (q (w 0x2dbc5d489290836 0x5245a783db135e 0x9c448688fd11d2 0xc4aa825f04d6) (w 0x1f644cc89831022 0x13dc6f1894c8047 0x39a414f8a5f15de 0xa3c1948255067a))) (q (q (w 0x46e083cf121a 0x1ffc4ad800312aa 0x250c4d388390fb2 0x12c3d6841b1ca2) (w 0x23a41ed814f00a6 0x62c637894c8087 0x29c5ed8d710a5a 0x23cc12d88fd121a)) (q (w 0x159c2b689430086 0x19dc01188d3004a 0x269c4cc88390082 0xc43c389370fb2) (w 0x255402985410052 0x3702011c04b0006 0x256c025805302ae 0x19ea012c8d30f0e)))) (q (q (q (w 0xd0400e871f0e6a 0x23a41ed8e510f5a 0x8c025805304b6 0x11943c3800312aa) (w 0x962328025121a 0x19fc102801d00ed 0xc4aa80530d02 0x300a014c4650f0e)) (q (w 0x744af875900ee 0x2554029861313e6 0xc623287870006 0x6e3ec89990035) (w 0x39441ed85df11d1 0x1e1c001895500a6 0x2edc4a1404188ca 0x133c0148f25004a))) (q (q (w 0x1c7c42382cb0d5e 0x1af43bd887f12b6 0x19ec02083410e3a 0x260c40888ab0062) (w 0x402584650f0e 0x96011800312aa 0x944748bb70079 0x1af416586af099e)) (q (w 0xd0438f871d108e 0xc433d85c50082 0x1dec40888ab10fe 0x12c23287871306) (w 0x2554000802312b6 0x27401640258006 0x243447488d30292 0x984139827511fa))))) (q (q (q (q (w 0x2554102867f04da 0x9449b83710006 0x2daa014c0230002 0xc4c014867b13e6) (w 0xdc438f871d108e 0x25540008025126e 0x2432012c0230006 0x24dc1308273010e)) (q (w 0x260c51188ab20ae 0x257c003894d1dda 0x184c4f98b1311fa 0x2554340867b1a62) (w 0x8c4ad804b0006 0x14ea014c02512ba 0x342c3d08ec30036 0x246482b841b126e))) (q (q (w 0x23f44c1888b1156 0x34bc582895f000e 0x430989f30cea 0x256c025800312aa) (w 0xa4012895d0046 0x253481d853a8037 0x299c4a18193012e 0x14c0038dc117ea)) (q (w 0x256c025800312aa 0x327449440318046 0xda41b18191051a 0x14c000802d17ea) (w 0x1274169402d8096 0xbc2678a4b092a 0x18cc5db87c9172a 0x13d4494894d0cb6)))) (q (q (q (w 0x2c3400c877709f6 0x23f40a48031005a 0x9b448688e911a6 0x14c130827304ea) (w 0x1714012895b0096 0x8c00d867f0052 0x50200cc00312aa 0x5245a7821107b6)) (q (w 0x97c138890d11d2 0xd7c3b688d311fa 0x10440887b91332 0x1e1c49b89830fb2) (w 0x171400d867f0032 0xc4aa80530052 0x944ae80230096 0x23f413586428033))) (q (q (w 0x1eb400b895f16ce 0x14c2ee88e907b6 0x644ad800312aa 0x5e02589831022) (w 0x255421b807111f9 0x19140be401b8006 0x2b7412d890c8047 0x18bc026894d030e)) (q (w 0x145c57a8769051a 0x23f452f800500a2 0x23a400d895f0046 0x10420d83d307b6) (w 0x234c1af8a5d1ca2 0x14c00086fb002e 0x121c4ad800312aa 0x12c3ec89990032))))))) (q (q (q (q (q (q (w 0x18bc56e894c802f 0x2ddc4e58e4b121a 0x1224590848700a6 0x2b9a00dc00312aa) (w 0x23a41ed8e510682 0x266402988fd0036 0x5c4ae804b0fb2 0x6e00189550032)) (q (w 0xf6c5b785c5001d 0x1914474890d0cf6 0x1f6400d88f309a6 0x2c8402589831022) (w 0x64244801712ba 0x2c84670800312aa 0xc4aa801712ba 0x3e00c8489090e))) (q (q (w 0x3fe200bc37115cd 0xb5408d401b84e6 0x16c0c6809f1286 0x2d3c21d8a671b82) (w 0x23f41f989190292 0x2ac30988d3121a 0x19ec4bc826104da 0x22ac02983210d02)) (q (w 0x12c3ec89991306 0x400b895d0d7e 0x6c474895f12b6 0x64243800f126e) (w 0x121c586800312aa 0x8e00189550032 0x318c13086130f41 0x29c4a684cf121a)))) (q (q (q (w 0x125c1e185ed0a56 0x15842ba894311a6 0x5c4ae80230a82 0xc4aa800112be) (w 0x222c00c848912b6 0x269c41c89831156 0x5e00789370096 0x30fc011c89f1299)) (q (w 0x20e4244848712b6 0x150400b804b134e 0x255400c85611286 0xb447e40258006) (w 0x9b4769890d11a6 0x5c33f826104ea 0x3c49b80250036 0xc4aa8019090e))) (q (q (w 0x2fbc53c8d008053 0x191431788fd129a 0x9400d88e90052 0x26640078937002e) (w 0x12c00189550fb2 0x2dd2007c019090e 0x258c2478097003e 0x133c26e84d50a72)) (q (w 0x292c5bc85ff1286 0x64c3e487cb0712 0x2434469814917de 0x2554029826104ea) (w 0xffa00bc4a50006 0x7e00189551a02 0x171425d8b611bf1 0x184c3e5867b1092))))) (q (q (q (q (w 0x12c2f2801717de 0x52413688fd12b6 0x6c4748261121a 0x5e0018955090e) (w 0x5c4a6862f0b35 0x25541ff8787003e 0x8bc48640178006 0x15844a1854104c2)) (q (w 0x3ec474857511a6 0xffc3c38019002e 0x6e0018955001e 0x1f42f581971251) (w 0x3dfc419890d1496 0x18bc47e894d0046 0x6c59586130c8a 0x15d44ae894311a6))) (q (q (w 0x5c2a085730ac2 0x256c00c800f07fe 0x24a007c00312aa 0x18bc6aa8bcf0ec2) (w 0x243413080451656 0x3ec24b88e9123a 0x4029878707fe 0x15844a18541090e)) (q (w 0xc4aa857511a6 0x383c0c58b56802f 0x25c051852b043e 0x269c24b86371072) (w 0x662528027129a 0x3cec3028c890c6d 0x6431785a91822 0x15cc4ae85410002)))) (q (q (q (w 0x15d446985611286 0x25545958613002e 0x3cec31b40198006 0xc4aa862f0b52) (w 0x18da00dc95d0002 0x2434053801b004e 0x15cc4ae8b2b0032 0x15d446985611286)) (q (w 0x6600b800312aa 0x257c2d480091251 0xc4aa80530002 0xd452e400992ba) (w 0x24dc01b801b86be 0x1dda00fc95d00a6 0x9cc48688e90292 0x2554029801f04c2))) (q (q (w 0x3c46980090006 0x984222803e803f 0xdc1af88ba8047 0x3b3c35e8023126e) (w 0x5c00c8009003e 0x15842ba895d11a6 0x14c00085410ae6 0x5e007800312aa)) (q (w 0x3b0c742862f0041 0xd7c52e88bb004e 0x2554029800111a6 0xe3c68f40198006) (w 0x1cdc3d68ac10316 0x23a448683db0292 0xdc00c85dd1372 0x8c35e8787126e)))))) (q (q (q (q (q (w 0x14c00080051d9e 0x3c004895d002e 0x1cda00cc00312aa 0x23a448688fd0322) (w 0x25542ee825f04d6 0x6c469401f8006 0x1e1c49b8037003e 0x3c004895d00a6)) (q (w 0x253200dc0191252 0x184c31786bb1d0e 0x2c34017867b0596 0x26bc0c887c91496) (w 0x9b448688e911fa 0x24a400d826104e6 0x255402980090032 0x5c243800f0006))) (q (q (w 0x392c29e8cec8033 0x271462d8335097a 0x6e2448f35156a 0x108c474866d1219) (w 0x24dc47982551306 0x24a4055803b1f7e 0x1c4af800312aa 0xdc418c881c800f)) (q (w 0x133200fc489090e 0x1224243864f0c0a 0x7c40f28d428043 0xb8c00f859b0042) (w 0x6c00382e91c3e 0x3c00189550032 0x5c79680170002 0x5e0018955090e)))) (q (q (q (w 0xfcc0a48059169d 0x243447488fd11a6 0x9cc1368275000e 0xc4aa805304c2) (w 0x1f644cc800106e2 0x24340538e58800f 0x23a4138825b11a6 0x206c4cc89fd07b6)) (q (w 0x125c2a0852b1076 0x2c344a1867b0cfa 0x387c6e48d91099e 0x9c01a8b1305d2) (w 0x5c000800f00a6 0x24dc3c3800312aa 0x62c05c894c8033 0x209c56e8097014e))) (q (q (w 0x23f4469890d1cb2 0x14c133827104b6 0x60a00dc00312aa 0x123400d867d0b6a) (w 0x3c00282e91b92 0x25542ef80170002 0xb2c42340058006 0x16cc26283410e76)) (q (w 0x12344a688fd14ba 0x2c945898d2f003a 0x255402980010cfa 0x14494801b0006) (w 0xf4c1ed88e90bbe 0x5c007800312aa 0x643ec8999126e 0x52c01b40058f0e))))) (q (q (q (q (w 0x22c20d834112be 0x204400287ad1ca2 0x1e1c49b80191306 0x1752002c00f00a6) (w 0xe449488fd04c2 0x23a400089711012 0x66001895501f6 0x6400dc36919f5)) (q (w 0x25540008df113e6 0x344a140198006 0x153427d8bc111d2 0x1cec2e28b0d0bbe) (w 0x24a41f2847d0782 0x16a4004869f051a 0x41b8836906c6 0xc4aa8017001e))) (q (q (w 0xb7c5ff400d800a 0x560008015103a 0x5471380070011 0x1f644cc8019001a) (w 0x1e0028017001e 0xb2c486841b0a3d 0x24a447e82611d92 0x202401c80150672)) (q (w 0x3ec474800112e2 0xa3c00d800312aa 0x1f2c0a78799079e 0x27cc07d801911d2) (w 0x400383ff1be2 0xc4aa8017001e 0x25c31e4009800a 0x243457b8943021a)))) (q (q (q (w 0xba430e848d1b22 0x9c01a8b131782 0x5c000800f00a6 0x36002800312aa) (w 0x15fc34f85351ce1 0x2c34393867b0e76 0x27cc6e486bb091a 0x9840c8890c802b)) (q (w 0x2554303867d11fa 0x1cc468140198006 0x24a40178019161a 0xc4400a82cb05d2) (w 0xffc04e83d313e6 0x1400680070012 0x14c000800f002e 0x14e2002c00312aa))) (q (q (w 0x35442386b11b8a 0xdc40098f390e3a 0x250c2b38fff0002 0x257400189550dea) (w 0x3ce2003c0050dd2 0x14ec5d683351b8a 0x159c00086b10a72 0x1ba44ae86f51286)) (q (w 0x267ff800312aa 0x23f461b87351a61 0x3eb419a80110a7a 0x2438e871906da) (w 0x250c2b38fff0002 0x257400189550dea 0x1ad47ff40098dd2 0x1c4c423400d800a))))))))) (q (q (q (w 0x1e447988e8801f 0x354486800b0462 0x3ffc04b80d7019e 0x3c38f83410da6) (w 0x1bd44a185670002 0x1ba44ae800312aa 0x2400686bd0ee2 0x1dd4003893712be)) (q (w 0x1e0298929000a 0xcfc29e80331a8d 0x159c0008009000e 0xc4aa86f51286) (w 0x1e00286e912ba 0xa340468de71085 0xb8c007802b06da 0x400382e91d9e))) (q (q (w 0x257437a89431ffe 0xc4aa80050dd2 0x30ac037828c800f 0x159c003823b1be2) (w 0x1ba437a895d1286 0x255400080051ffe 0x6 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h57 h123 h124
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have u17 := (R (R Z4011 u57 57) u121 121)
  have u81 := (R (R Z4012 u57 57) u121 121)
  have u27 := (R (R (R Z4047 u57 57) u91 91) u121 121)
  have u33 := (R (R Z4097 u57 57) u121 121)
  have u97 := (R (R Z4098 u57 57) u121 121)
  have u43 := (R (R (R Z4121 u57 57) u107 107) u121 121)
  have u50 := (R (R Z4147 u57 57) u121 121)
  have u114 := (R (R Z4148 u57 57) u121 121)
  have u51 := (R (R (R Z4155 u57 57) u115 115) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s1556528 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,Z721,(R Z1469 u31 31),Z2302⟩,⟨⟨Z261,Z3810,Z261,Z261⟩,(R u18 Z890 18),(R (R Z1657 u95 95) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z401,Z3965,Z401,Z401⟩,(R u18 Z1087 18),(R u34 Z1911 34),Z2869⟩,⟨Z613,Z1228,Z2061,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z775 u95 95) u111 111),Z1503,Z2342⟩,⟨⟨Z306,Z3865,Z306,Z306⟩,Z970,(R (R (R Z1793 u97 97) u107 107) u115 115),Z2700⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1129,Z1955,(R Z2911 u128 128)⟩,⟨Z634,(R u18 Z1290 18),(R u34 Z2132 34),Z3341⟩⟩,⟨⟨⟨Z172,Z3697,Z172,Z172⟩,Z791,Z1528,Z2369⟩,⟨⟨Z332,Z3896,Z332,Z332⟩,(R u82 Z1009 82),(R u98 Z1836 98),Z2757⟩,⟨⟨(R Z510 u66 66),Z4110,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1182,Z2011,(R u63 Z3128 63)⟩,⟨Z659,(R u82 Z1332 82),(R (R u43 Z2195 43) u59 59),Z3445⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3760,(R u1 Z211 1),(R u1 Z211 1)⟩,Z813,Z1551,(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨Z372,Z3930,Z372,Z372⟩,Z1057,(R Z1877 u33 33),(R Z2802 u114 114)⟩,⟨(R (R Z561 u91 91) u107 107),Z1205,Z2042,Z3223⟩,⟨Z697,Z1411,(R u124 Z2269 124),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,Z726,Z1478,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨Z275,Z3823,Z275,Z275⟩,(R u82 Z907 82),(R u98 Z1736 98),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z405,Z3976,Z405,Z405⟩,(R u18 Z1094 18),(R u34 Z1918 34),Z2880⟩,⟨Z617,Z1232,(R u43 Z2065 43),Z3317⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R u65 Z125 65),(R u65 Z125 65)⟩,Z779,Z1508,Z2354⟩,⟨⟨Z310,Z3872,Z310,Z310⟩,(R u18 Z974 18),(R u34 Z1801 34),Z2710⟩,⟨⟨(R u65 Z450 65),(R (R Z4062 u57 57) u121 121),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1135,Z1970,(R u124 Z3004 124)⟩,⟨Z645,(R u18 Z1302 18),(R u98 Z2151 98),Z3366⟩⟩,⟨⟨⟨Z185,Z3719,Z185,Z185⟩,Z795,Z1533,Z2375⟩,⟨⟨Z336,Z3903,Z336,Z336⟩,Z1021,(R u98 Z1840 98),Z2768⟩,⟨⟨(R u27 Z518 27),Z4128,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1187,Z2019,(R Z3149 u57 57)⟩,⟨Z665,(R u27 Z1349 27),(R u43 Z2227 43),Z3462⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,Z817,(R Z1628 u31 31),Z2446⟩,⟨⟨Z380,(R (R Z3937 u57 57) u121 121),Z380,Z380⟩,Z1064,Z1887,(R u63 (R u51 Z2811 51) 63)⟩,⟨Z565,Z1213,Z2046,(R (R Z3227 u125 125) u128 128)⟩,⟨Z703,Z1437,Z2282,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3614,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z749 u31 31),(R (R Z1495 u95 95) u125 125),(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,(R u27 Z922 27),(R u43 Z1751 43),(R u51 Z2653 51)⟩,⟨⟨(R u1 Z417 1),Z4022,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1108 82),(R u98 Z1936 98),Z2897⟩,⟨Z621,(R u27 Z1236 27),(R (R (R Z2111 u97 97) u107 107) u121 121),Z3324⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R u65 Z129 65),(R u65 Z129 65)⟩,Z783,Z1513,Z2359⟩,⟨⟨Z317,Z3880,Z317,Z317⟩,(R u18 Z984 18),(R u34 Z1811 34),Z2736⟩,⟨⟨Z478,Z4070,Z478,Z478⟩,(R Z1154 u31 31),Z1984,(R u124 (R u123 Z3100 123) 124)⟩,⟨Z650,(R u82 Z1316 82),(R u98 Z2158 98),Z3397⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3733,(R Z190 u66 66),(R Z190 u66 66)⟩,Z805,Z1538,Z2381⟩,⟨⟨Z343,Z3914,Z343,Z343⟩,Z1038,Z1854,Z2782⟩,⟨⟨(R u27 Z524 27),Z4136,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1191,Z2026,Z3197⟩,⟨Z669,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2236,Z3467⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3784,(R u65 Z231 65),(R u65 Z231 65)⟩,Z821,Z1643,Z2459⟩,⟨⟨Z385,Z3946,Z385,Z385⟩,(R Z1071 u81 81),Z1898,(R u63 Z2820 63)⟩,⟨Z590,Z1217,Z2053,(R u63 Z3234 63)⟩,⟨Z713,(R Z1441 u91 91),Z2286,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3618,(R u1 Z101 1),(R u1 Z101 1)⟩,Z755,(R (R Z1499 u95 95) u125 125),Z2332⟩,⟨⟨Z302,Z3848,Z302,Z302⟩,(R u51 (R u27 Z937 27) 51),(R u43 Z1764 43),(R u124 Z2691 124)⟩,⟨⟨(R u65 Z434 65),Z4030,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1115 82),(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128)⟩,⟨Z630,(R (R (R Z1283 u81 81) u91 91) u121 121),(R u34 Z2122 34),Z3333⟩⟩,⟨⟨⟨Z146,Z3686,Z146,Z146⟩,Z787,Z1519,Z2364⟩,⟨⟨Z328,Z3884,Z328,Z328⟩,(R u82 Z999 82),(R u98 Z1826 98),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z498,Z4078,Z498,Z498⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2005 u111 111) u119 119),(R u124 Z3111 124)⟩,⟨Z654,(R u82 Z1325 82),Z2166,Z3432⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3745,(R u1 Z200 1),(R u1 Z200 1)⟩,Z809,Z1542,(R u63 Z2392 63)⟩,⟨⟨Z347,Z3922,Z347,Z347⟩,(R Z1048 u17 17),Z1867,Z2793⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4158,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,Z1199,Z2034,Z3201⟩,⟨Z681,(R u27 Z1399 27),(R u124 Z2265 124),Z3495⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3799,(R u65 Z238 65),(R u65 Z238 65)⟩,Z825,(R Z1653 u95 95),Z2479⟩,⟨⟨Z391,Z3956,Z391,Z391⟩,(R u18 Z1077 18),(R Z1903 u97 97),(R u63 Z2826 63)⟩,⟨Z599,Z1224,Z2057,(R u63 Z3244 63)⟩,⟨Z717,Z1456,Z2297,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3591,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z722,(R Z1470 u31 31),Z2307⟩,⟨⟨Z262,Z3813,Z262,Z262⟩,(R u18 Z894 18),(R u34 Z1723 34),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u57 57)⟩,⟨⟨Z402,Z3966,Z402,Z402⟩,(R u18 Z1088 18),(R u34 Z1912 34),Z2872⟩,⟨Z614,Z1229,Z2062,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z776 u95 95) u111 111),Z1504,Z2343⟩,⟨⟨Z307,Z3866,Z307,Z307⟩,(R u18 Z971 18),(R (R (R Z1796 u97 97) u107 107) u115 115),Z2703⟩,⟨⟨(R u65 Z446 65),Z4056,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1130,Z1958,Z2965⟩,⟨Z637,(R u18 Z1293 18),(R u34 Z2137 34),Z3343⟩⟩,⟨⟨⟨Z175,Z3703,Z175,Z175⟩,Z792,Z1529,Z2370⟩,⟨⟨Z333,Z3897,Z333,Z333⟩,(R u82 Z1010 82),(R u98 Z1837 98),Z2761⟩,⟨⟨Z512,(R (R Z4111 u57 57) u121 121),Z512,Z512⟩,Z1184,Z2013,(R u63 Z3138 63)⟩,⟨Z660,(R u82 Z1334 82),(R (R u43 Z2196 43) u59 59),Z3452⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3761,(R u1 Z212 1),(R u1 Z212 1)⟩,Z814,Z1552,(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨Z374,Z3931,Z374,Z374⟩,Z1058,Z1880,(R Z2804 u114 114)⟩,⟨(R (R Z562 u91 91) u107 107),Z1210,Z2043,(R (R Z3224 u125 125) u128 128)⟩,⟨Z700,Z1432,(R Z2271 u107 107),Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3602,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z735,Z1481,(R Z2324 u111 111)⟩,⟨⟨Z283,Z3826,Z283,Z283⟩,(R u82 Z910 82),(R u98 Z1739 98),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z406,Z3977,Z406,Z406⟩,(R u18 Z1095 18),(R u34 Z1922 34),Z2881⟩,⟨Z618,Z1233,(R u43 Z2077 43),Z3318⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,Z780,Z1509,Z2356⟩,⟨⟨Z314,Z3873,Z314,Z314⟩,(R u18 Z981 18),(R u34 Z1802 34),Z2719⟩,⟨⟨(R u65 Z452 65),Z4064,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1141,Z1979,Z3010⟩,⟨Z646,(R u18 Z1303 18),(R u98 Z2152 98),Z3372⟩⟩,⟨⟨⟨Z186,Z3721,Z186,Z186⟩,Z796,Z1534,Z2376⟩,⟨⟨Z340,Z3906,Z340,Z340⟩,Z1023,(R u98 Z1841 98),(R Z2776 u50 50)⟩,⟨⟨(R u43 Z519 43),Z4129,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1188,Z2020,Z3177⟩,⟨Z666,(R (R (R u27 Z1363 27) u31 31) u59 59),(R u43 Z2228 43),Z3463⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3765,(R u65 Z225 65),(R u65 Z225 65)⟩,Z818,(R Z1629 u31 31),Z2456⟩,⟨⟨Z382,Z3939,Z382,Z382⟩,Z1065,Z1892,(R u63 Z2814 63)⟩,⟨Z575,Z1214,Z2047,(R Z3228 u125 125)⟩,⟨Z704,(R u124 Z1438 124),Z2283,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z750 u31 31),(R (R Z1496 u95 95) u125 125),Z2329⟩,⟨⟨(R Z296 u66 66),Z3831,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u51 (R u27 Z926 27) 51),(R u51 Z1752 51),(R u51 Z2654 51)⟩,⟨⟨(R u1 Z420 1),Z4024,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1109 82),(R u98 Z1937 98),Z2898⟩,⟨Z622,(R u27 Z1247 27),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3325⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,(R u65 Z130 65),(R u65 Z130 65)⟩,Z784,Z1514,Z2361⟩,⟨⟨Z318,Z3881,Z318,Z318⟩,(R u18 Z985 18),(R u34 Z1813 34),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨(R Z483 u2 2),Z4074,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1155 u31 31),Z1985,(R u124 (R u123 Z3101 123) 124)⟩,⟨Z651,(R u82 Z1319 82),(R u98 Z2160 98),Z3399⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3735,(R Z191 u66 66),(R Z191 u66 66)⟩,Z806,Z1539,(R u63 Z2385 63)⟩,⟨⟨Z344,(R (R Z3915 u57 57) u121 121),Z344,Z344⟩,Z1043,Z1855,Z2783⟩,⟨⟨(R u43 Z525 43),Z4137,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1192,Z2028,Z3198⟩,⟨Z670,Z1394,Z2241,Z3488⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3787,(R u65 Z232 65),(R u65 Z232 65)⟩,Z822,Z1644,Z2460⟩,⟨⟨Z386,Z3949,Z386,Z386⟩,(R Z1072 u81 81),(R Z1899 u97 97),(R u63 Z2821 63)⟩,⟨Z593,Z1218,Z2054,(R u63 Z3235 63)⟩,⟨Z714,Z1447,Z2293,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3619,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z771 u95 95),Z1500,Z2333⟩,⟨⟨Z303,Z3849,Z303,Z303⟩,Z949,(R u51 Z1765 51),Z2692⟩,⟨⟨(R u65 Z437 65),(R (R Z4031 u57 57) u121 121),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1119 82),(R u98 Z1944 98),(R (R Z2907 u119 119) u128 128)⟩,⟨Z631,(R (R (R Z1285 u81 81) u91 91) u121 121),(R u34 Z2126 34),Z3335⟩⟩,⟨⟨⟨Z158,Z3688,Z158,Z158⟩,Z788,Z1520,Z2365⟩,⟨⟨Z329,Z3885,Z329,Z329⟩,(R u82 Z1000 82),(R u98 Z1827 98),(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨Z501,Z4104,Z501,Z501⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2008 u111 111) u119 119),(R (R u124 Z3123 124) u128 128)⟩,⟨Z656,(R u82 Z1328 82),(R u43 Z2174 43),Z3434⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3756,(R u1 Z205 1),(R u1 Z205 1)⟩,Z810,Z1545,(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨Z348,Z3924,Z348,Z348⟩,Z1051,Z1868,Z2794⟩,⟨⟨Z539,(R (R Z4159 u57 57) u121 121),Z539,Z539⟩,Z1200,Z2039,Z3220⟩,⟨Z693,(R u27 Z1400 27),(R u124 Z2266 124),Z3496⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3800,(R u65 Z239 65),(R u65 Z239 65)⟩,Z826,(R (R Z1654 u95 95) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z398,Z3957,Z398,Z398⟩,(R u18 Z1081 18),Z1905,Z2859⟩,⟨Z600,Z1225,Z2058,(R u63 (R (R Z3247 u31 31) u59 59) 63)⟩,⟨Z718,Z1457,Z2298,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R u65 Z24 65),(R u65 Z24 65)⟩,Z723,(R Z1471 u31 31),Z2311⟩,⟨⟨(R Z270 u2 2),Z3816,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u51 Z2604 51)⟩,⟨⟨Z403,Z3969,Z403,Z403⟩,(R u18 Z1089 18),(R u34 Z1916 34),Z2875⟩,⟨Z615,Z1230,Z2063,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,Z777,Z1506,Z2344⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,(R u18 Z972 18),Z1799,Z2704⟩,⟨⟨(R u65 Z447 65),Z4060,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1132,Z1959,(R (R (R Z2989 u50 50) u57 57) u60 60)⟩,⟨Z638,(R u18 Z1297 18),(R u98 Z2145 98),Z3352⟩⟩,⟨⟨⟨Z176,Z3716,Z176,Z176⟩,Z793,Z1530,Z2371⟩,⟨⟨Z334,Z3900,Z334,Z334⟩,(R u82 Z1011 82),(R u98 Z1838 98),Z2762⟩,⟨⟨Z513,Z4113,Z513,Z513⟩,Z1185,Z2015,(R u63 Z3139 63)⟩,⟨Z663,Z1337,Z2223,Z3456⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3762,(R u1 Z213 1),(R u1 Z213 1)⟩,Z815,Z1606,(R u63 Z2402 63)⟩,⟨⟨Z377,Z3935,Z377,Z377⟩,Z1059,Z1881,(R Z2805 u114 114)⟩,⟨(R (R Z563 u91 91) u107 107),Z1211,Z2044,(R (R Z3225 u125 125) u128 128)⟩,⟨Z701,(R u124 Z1433 124),Z2276,Z3536⟩⟩⟩,⟨⟨⟨⟨Z88,Z3603,Z88,Z88⟩,(R Z747 u31 31),Z1490,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨Z287,Z3827,Z287,Z287⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u1 Z408 1),(R (R Z3978 u57 57) u121 121),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1103 82),(R u34 Z1923 34),Z2883⟩,⟨Z619,Z1234,(R (R Z2089 u33 33) u57 57),Z3319⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,Z781,Z1510,Z2357⟩,⟨⟨Z315,Z3874,Z315,Z315⟩,(R u18 Z982 18),(R u34 Z1803 34),Z2720⟩,⟨⟨Z455,Z4067,Z455,Z455⟩,(R Z1151 u31 31),Z1982,(R (R Z3016 u114 114) u121 121)⟩,⟨Z647,(R u18 Z1305 18),(R u98 Z2154 98),Z3378⟩⟩,⟨⟨⟨Z187,Z3722,Z187,Z187⟩,Z797,Z1535,Z2377⟩,⟨⟨Z341,Z3908,Z341,Z341⟩,Z1025,Z1850,(R Z2778 u50 50)⟩,⟨⟨(R u27 Z520 27),(R (R Z4130 u57 57) u121 121),(R u27 Z520 27),(R u27 Z520 27)⟩,Z1189,Z2021,Z3185⟩,⟨Z667,(R (R (R u27 Z1364 27) u31 31) u59 59),(R u43 Z2230 43),Z3464⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,Z819,(R Z1630 u31 31),Z2457⟩,⟨⟨Z383,Z3940,Z383,Z383⟩,Z1069,Z1893,(R u63 Z2815 63)⟩,⟨Z585,Z1215,Z2051,(R Z3229 u128 128)⟩,⟨Z705,(R u124 Z1439 124),Z2284,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3616,(R u1 Z99 1),(R u1 Z99 1)⟩,Z751,(R (R Z1497 u95 95) u125 125),Z2330⟩,⟨⟨(R Z298 u66 66),Z3832,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u27 Z934 27),(R u51 (R u43 Z1754 43) 51),(R (R Z2673 u50 50) u60 60)⟩,⟨⟨(R u1 Z421 1),Z4025,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1113 82),(R u98 Z1938 98),Z2901⟩,⟨Z627,(R (R Z1260 u17 17) u57 57),(R (R (R Z2116 u97 97) u107 107) u121 121),Z3327⟩⟩,⟨⟨⟨Z139,Z3683,Z139,Z139⟩,Z785,Z1515,Z2362⟩,⟨⟨Z319,Z3882,Z319,Z319⟩,(R u82 Z997 82),(R u34 Z1814 34),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨Z486,Z4075,Z486,Z486⟩,Z1158,Z1988,(R u124 (R u123 Z3105 123) 124)⟩,⟨Z652,(R u82 Z1322 82),(R u98 Z2161 98),Z3417⟩⟩,⟨⟨⟨Z194,Z3739,Z194,Z194⟩,Z807,Z1540,(R u63 (R u43 Z2388 43) 63)⟩,⟨⟨Z345,Z3918,Z345,Z345⟩,(R Z1044 u17 17),Z1860,Z2787⟩,⟨⟨(R u27 Z529 27),(R (R Z4138 u57 57) u121 121),(R u27 Z529 27),(R u27 Z529 27)⟩,Z1196,Z2029,Z3199⟩,⟨Z671,(R u27 Z1395 27),(R u124 Z2261 124),Z3491⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3789,(R u65 Z233 65),(R u65 Z233 65)⟩,Z823,Z1646,Z2474⟩,⟨⟨Z387,Z3951,Z387,Z387⟩,(R Z1074 u81 81),(R Z1900 u97 97),(R u63 (R u51 Z2823 51) 63)⟩,⟨Z594,Z1222,Z2055,(R u63 Z3238 63)⟩,⟨Z715,Z1453,Z2295,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3620,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z773 u95 95) u111 111),Z1501,Z2339⟩,⟨⟨Z304,Z3854,Z304,Z304⟩,(R (R (R Z967 u81 81) u91 91) u115 115),(R u51 (R u43 Z1766 43) 51),(R u124 Z2693 124)⟩,⟨⟨(R u65 Z440 65),Z4050,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1120 82),(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128)⟩,⟨Z632,(R (R (R Z1287 u81 81) u91 91) u121 121),(R u34 Z2128 34),Z3337⟩⟩,⟨⟨⟨Z159,Z3689,Z159,Z159⟩,Z789,Z1525,Z2367⟩,⟨⟨Z330,Z3886,Z330,Z330⟩,(R u82 Z1007 82),(R u98 Z1828 98),Z2753⟩,⟨⟨(R Z507 u66 66),Z4105,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),(R u63 Z3126 63)⟩,⟨Z657,(R u82 Z1329 82),(R (R u43 Z2191 43) u59 59),Z3437⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3758,(R u1 Z206 1),(R u1 Z206 1)⟩,Z811,Z1546,(R u63 Z2396 63)⟩,⟨⟨Z349,Z3925,Z349,Z349⟩,Z1052,Z1872,Z2795⟩,⟨⟨Z543,(R (R Z4162 u57 57) u121 121),Z543,Z543⟩,Z1201,Z2040,Z3221⟩,⟨Z694,(R u27 Z1402 27),Z2267,Z3517⟩⟩,⟨⟨⟨Z244,Z3803,Z244,Z244⟩,Z827,(R (R Z1655 u95 95) u128 128),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z399,(R (R Z3958 u57 57) u121 121),Z399,Z399⟩,(R u18 Z1082 18),(R u34 Z1906 34),Z2862⟩,⟨Z606,Z1226,Z2059,(R u63 Z3266 63)⟩,⟨Z719,Z1464,Z2299,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,Z724,(R Z1473 u31 31),Z2320⟩,⟨⟨(R Z272 u2 2),Z3817,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z906 82),(R u98 Z1735 98),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z404,Z3972,Z404,Z404⟩,(R u18 Z1093 18),(R u34 Z1917 34),Z2878⟩,⟨Z616,Z1231,Z2064,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,Z778,Z1507,Z2345⟩,⟨⟨Z309,Z3871,Z309,Z309⟩,(R u18 Z973 18),(R u34 Z1800 34),Z2708⟩,⟨⟨(R u65 Z449 65),Z4061,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1133,Z1965,(R u124 Z3003 124)⟩,⟨Z643,(R u18 Z1299 18),(R u98 Z2148 98),Z3359⟩⟩,⟨⟨⟨Z184,Z3718,Z184,Z184⟩,Z794,Z1532,Z2374⟩,⟨⟨Z335,Z3902,Z335,Z335⟩,(R u82 Z1012 82),(R u98 Z1839 98),Z2767⟩,⟨⟨Z517,Z4124,Z517,Z517⟩,Z1186,Z2016,(R u63 Z3140 63)⟩,⟨Z664,(R u27 Z1344 27),(R u43 Z2224 43),Z3460⟩⟩,⟨⟨⟨Z218,Z3763,Z218,Z218⟩,Z816,(R Z1627 u31 31),Z2435⟩,⟨⟨Z378,Z3936,Z378,Z378⟩,Z1063,Z1886,(R u63 Z2808 63)⟩,⟨(R (R Z564 u91 91) u107 107),Z1212,Z2045,(R (R Z3226 u125 125) u128 128)⟩,⟨Z702,(R u124 Z1436 124),Z2281,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z748 u31 31),(R Z1494 u95 95),(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z288,Z3829,Z288,Z288⟩,Z917,Z1746,Z2647⟩,⟨⟨(R u1 Z411 1),Z4019,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1107 82),(R u98 Z1932 98),Z2884⟩,⟨Z620,Z1235,Z2097,Z3321⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,Z782,Z1512,Z2358⟩,⟨⟨Z316,Z3875,Z316,Z316⟩,(R u18 Z983 18),(R u34 Z1810 34),Z2724⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,(R Z1153 u31 31),Z1983,(R u124 (R u123 Z3099 123) 124)⟩,⟨Z648,(R u18 Z1306 18),(R u98 Z2157 98),Z3395⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3724,(R Z189 u66 66),(R Z189 u66 66)⟩,Z804,Z1536,Z2380⟩,⟨⟨Z342,Z3909,Z342,Z342⟩,Z1037,Z1852,Z2781⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4132,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,Z1190,Z2025,Z3187⟩,⟨Z668,(R (R (R u27 Z1366 27) u31 31) u59 59),(R u43 Z2232 43),Z3465⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3774,(R u65 Z227 65),(R u65 Z227 65)⟩,Z820,(R Z1631 u31 31),Z2458⟩,⟨⟨Z384,Z3945,Z384,Z384⟩,(R Z1070 u81 81),Z1894,(R u63 (R u51 Z2817 51) 63)⟩,⟨Z588,Z1216,Z2052,(R u63 Z3232 63)⟩,⟨Z709,(R u124 Z1440 124),Z2285,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3617,(R u1 Z100 1),(R u1 Z100 1)⟩,Z752,(R Z1498 u125 125),Z2331⟩,⟨⟨Z300,Z3842,Z300,Z300⟩,(R u51 (R u27 Z935 27) 51),(R u51 (R u43 Z1763 43) 51),(R u124 Z2690 124)⟩,⟨⟨(R u1 Z423 1),Z4029,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1114 82),(R u98 Z1942 98),Z2904⟩,⟨Z628,Z1267,Z2117,Z3328⟩⟩,⟨⟨⟨Z141,Z3684,Z141,Z141⟩,Z786,Z1516,Z2363⟩,⟨⟨Z320,Z3883,Z320,Z320⟩,(R u82 Z998 82),(R u34 Z1815 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z497,(R (R Z4076 u57 57) u121 121),Z497,Z497⟩,(R Z1176 u95 95),Z1997,(R u124 (R u123 Z3106 123) 124)⟩,⟨Z653,(R u82 Z1323 82),(R u98 Z2163 98),Z3418⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3741,(R u1 Z199 1),(R u1 Z199 1)⟩,Z808,Z1541,(R u63 Z2390 63)⟩,⟨⟨Z346,Z3919,Z346,Z346⟩,(R Z1046 u17 17),Z1866,Z2788⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4140,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,Z1197,Z2031,Z3200⟩,⟨Z680,(R u27 Z1397 27),Z2262,Z3493⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3794,(R u65 Z237 65),(R u65 Z237 65)⟩,Z824,Z1649,Z2476⟩,⟨⟨Z388,Z3952,Z388,Z388⟩,Z1076,(R Z1901 u97 97),(R u63 (R u51 Z2824 51) 63)⟩,⟨Z597,Z1223,Z2056,(R u63 Z3239 63)⟩,⟨Z716,Z1454,Z2296,Z3560⟩⟩⟩,⟨⟨⟨⟨Z113,Z3632,Z113,Z113⟩,(R (R Z774 u95 95) u111 111),Z1502,Z2341⟩,⟨⟨Z305,Z3861,Z305,Z305⟩,(R (R (R Z969 u81 81) u91 91) u115 115),Z1779,(R (R Z2696 u114 114) u115 115)⟩,⟨⟨(R u65 Z441 65),Z4053,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1126,(R u98 Z1949 98),(R (R Z2910 u119 119) u128 128)⟩,⟨Z633,Z1288,(R u34 Z2131 34),Z3339⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3690,(R Z165 u2 2),(R Z165 u2 2)⟩,Z790,Z1527,Z2368⟩,⟨⟨Z331,Z3895,Z331,Z331⟩,(R u82 Z1008 82),(R u98 Z1829 98),Z2755⟩,⟨⟨(R Z509 u66 66),Z4109,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2010 u111 111) u119 119),(R u63 Z3127 63)⟩,⟨Z658,(R u82 Z1331 82),(R (R u43 Z2193 43) u59 59),Z3439⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3759,(R u1 Z207 1),(R u1 Z207 1)⟩,Z812,Z1547,(R u63 Z2398 63)⟩,⟨⟨Z353,Z3928,Z353,Z353⟩,Z1053,(R Z1875 u33 33),(R Z2800 u114 114)⟩,⟨⟨(R Z559 u91 91),(R (R Z4166 u57 57) u121 121),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1202,Z2041,Z3222⟩,⟨Z695,Z1406,(R u124 Z2268 124),Z3521⟩⟩,⟨⟨⟨Z249,Z3806,Z249,Z249⟩,Z829,(R (R Z1656 u95 95) u128 128),(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z400,Z3960,Z400,Z400⟩,(R u18 Z1083 18),(R u34 Z1910 34),Z2863⟩,⟨Z612,Z1227,Z2060,(R u63 Z3267 63)⟩,⟨Z720,Z1467,Z2300,Z3579⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
