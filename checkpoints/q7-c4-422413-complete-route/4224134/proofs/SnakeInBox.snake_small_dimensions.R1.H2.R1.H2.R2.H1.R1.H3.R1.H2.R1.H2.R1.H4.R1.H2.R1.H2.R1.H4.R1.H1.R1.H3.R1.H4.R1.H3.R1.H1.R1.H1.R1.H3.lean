import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s1871527 : Store4 := (node (node (node (node (node (lf 90119) (lf 138001394393267) (lf 136355885498548) (lf 126456320278586)) (node (lf 50029725442067) (lf 1504246261309063238) (lf 17249050817) (lf 138554572243056)) (node (lf 1417385) (lf 68725987057693) (lf 3342691) (lf 1417385)) (node (lf 8855234388183685070992) (lf 16040960235) (lf 126454038577176) (lf 8855234388183685070992))) (node (node (lf 1171471) (lf 106115557187741) (lf 1693419988130136120) (lf 1835104)) (node (lf 121508719730843) (lf 123159329751184) (lf 3547567) (lf 121508719730843)) (node (lf 15637749927) (lf 1585320401323032608) (lf 3506545) (lf 15637749927)) (node (lf 16443154611) (lf 16175194347) (lf 126454307012636) (lf 16443154611))) (node (node (lf 1812127763) (lf 532511) (lf 16846315739) (lf 119861129461846)) (node (lf 999887088878043286) (lf 1108007568621101206) (lf 3211577) (lf 999887088878043286)) (node (lf 1941677) (lf 1612345848116297766) (lf 3441021) (lf 1941677)) (node (lf 1107986675685277862) (lf 132507192074417) (lf 138549069316126) (lf 1107986675685277862))) (node (node (lf 100615985504407) (lf 141300197695649) (lf 9445872513899808129212) (lf 128657893703776)) (node (lf 88521357631633) (lf 1558296054712647754) (lf 3473751) (lf 88521357631633)) (node (lf 1071953480082833550) (lf 62129453998121) (lf 128652524994576) (lf 1071953480082833550)) (node (lf 106115288719513) (lf 137455464251635) (lf 105565330604086) (lf 106115288719513)))) (node (node (node (lf 22541666230281) (lf 12550824091) (lf 16712130791) (lf 136351925076026)) (node (lf 102815008792731) (lf 122609573945487) (lf 17248952513) (lf 102815008792731)) (node (lf 1368103) (lf 138553499295900) (lf 3457383) (lf 1368103)) (node (lf 102816619602099) (lf 68726792478797) (lf 136349643374616) (lf 102816619602099))) (node (node (lf 43433863553039) (lf 139100906021021) (lf 136905641238713) (lf 1982578)) (node (lf 1302559) (lf 63227623530515) (lf 3522841) (lf 1302559)) (node (lf 15637881001) (lf 123710025212065) (lf 3342709) (lf 15637881001)) (node (lf 16443220149) (lf 16040943847) (lf 138548935098396) (lf 16443220149))) (node (node (lf 46731190542357) (lf 450607) (lf 16846119099) (lf 131955757547606)) (node (lf 1318945) (lf 66526963769431) (lf 3547567) (lf 1318945)) (node (lf 15906349229) (lf 135255904026855) (lf 85771570872336) (lf 15906349229)) (node (lf 1515577) (lf 9445818464107210014928) (lf 1425454) (lf 1515577))) (node (node (lf 117658348617879) (lf 1153027620096901280) (lf 2105583) (lf 138553498501216)) (node (lf 106113677910169) (lf 122610379350171) (lf 3440987) (lf 106113677910169)) (node (lf 62126769446929) (lf 132506789404841) (lf 138548129792016) (lf 62126769446929)) (node (lf 106115288703129) (lf 137455464243378) (lf 119858981978166) (lf 106115288703129)))) (node (node (node (lf 11275534473) (lf 1126003273486450842) (lf 16577880279) (lf 123158187999296)) (node (lf 119857371906203) (lf 130856783569038) (lf 3195139) (lf 119857371906203)) (node (lf 127005875364007) (lf 14967070879) (lf 3457387) (lf 127005875364007)) (node (lf 133053122248883) (lf 68726792233005) (lf 100066027552796) (lf 133053122248883))) (node (node (lf 113260302041231) (lf 139101174472877) (lf 9445854497302812360888) (lf 119860592590926)) (node (lf 122606352326811) (lf 1761367) (lf 3473695) (lf 122606352326811)) (node (lf 15772115119) (lf 9445746397716005191840) (lf 3424633) (lf 15772115119)) (node (lf 101717107957911) (lf 16040911023) (lf 105563719991326) (lf 101717107957911))) (node (node (lf 30238247673875) (lf 1581121) (lf 1711436585662906428) (lf 123159932829786)) (node (lf 18143888220177) (lf 53332287234073) (lf 3359055) (lf 18143888220177)) (node (lf 11879702671) (lf 1108016365787996326) (lf 102264245534736) (lf 11879702671)) (node (lf 66524279136281) (lf 9445818463007429755056) (lf 123156980039726) (lf 66524279136281))) (node (node (lf 84628054144109948558278664) (lf 56630687948871) (lf 2056415) (lf 136354877866086)) (node (lf 106113677893785) (lf 1126021967399051418) (lf 3375457) (lf 106113677893785)) (node (lf 97318524493969) (lf 131957033582760) (lf 100065759117336) (lf 97318524493969)) (node (lf 136902151184537) (lf 68727597867093) (lf 136351656640566) (lf 136902151184537)))) (node (node (node (lf 24740957921293) (lf 68723570810909) (lf 9150697582724241866934) (lf 138551351017536)) (node (lf 85837127663781805736280084) (lf 62127843434513) (lf 3326211) (lf 85837127663781805736280084)) (node (lf 7046832169) (lf 1843297) (lf 3408241) (lf 7046832169)) (node (lf 7852171315) (lf 139104396091565) (lf 113260167282716) (lf 7852171315))) (node (node (lf 82209907429036952849072136) (lf 9298023808193998979228) (lf 16980599019) (lf 131955220676686)) (node (lf 87421577519247) (lf 1540278906820018198) (lf 3326245) (lf 87421577519247)) (node (lf 7315267629) (lf 194620672491619) (lf 3219847) (lf 7315267629)) (node (lf 100617327796375) (lf 1657386792527921232) (lf 123155906297886) (lf 100617327796375))) (node (node (lf 30238247673863) (lf 106115557105825) (lf 139104664395965) (lf 133055537627226)) (node (lf 53328528744465) (lf 123159866687640) (lf 3490127) (lf 53328528744465)) (node (lf 131403519221903) (lf 62129454243913) (lf 117657408552976) (lf 131403519221903)) (node (lf 106115288719541) (lf 1666395641519816754) (lf 133052584837166) (lf 106115288719541))) (node (node (lf 6789122479188201341064) (lf 58829979639883) (lf 1153058960071049438) (lf 136355146301546)) (node (lf 123708011454617) (lf 53332555816989) (lf 3490145) (lf 123708011454617)) (node (lf 132504104607917) (lf 1630362445917470794) (lf 113259898847256) (lf 132504104607917)) (node (lf 9150449853405299277976) (lf 139104933028083) (lf 113262180548666) (lf 9150449853405299277976))))) (node (node (node (node (lf 141838208024582) (lf 12685107355) (lf 138554908754100) (lf 128655343566906)) (node (lf 50029725442059) (lf 1504246261309063182) (lf 17249018097) (lf 136355683172466)) (node (lf 1482921) (lf 139103322218715) (lf 3359079) (lf 1482921)) (node (lf 1466419) (lf 137454927315179) (lf 128653061865496) (lf 1466419))) (node (node (lf 43431850270731) (lf 139101174472891) (lf 1693419987324829752) (lf 1884262)) (node (lf 6936696433977169445004) (lf 131955422773392) (lf 3457297) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 1585320401054597152) (lf 3359091) (lf 12416589993)) (node (lf 12685090997) (lf 16175194343) (lf 128653330300956) (lf 12685090997))) (node (node (lf 5570256915) (lf 483383) (lf 16846315707) (lf 123159664394326)) (node (lf 999887088878043278) (lf 1108007568621101206) (lf 3162431) (lf 999887088878043278)) (node (lf 12685025453) (lf 1612345848116068390) (lf 3473789) (lf 12685025453)) (node (lf 1107986675685277846) (lf 132507191877809) (lf 100067235512366) (lf 1107986675685277846))) (node (node (lf 118208171548823) (lf 141300197630113) (lf 9445872510601273245884) (lf 131956428636256)) (node (lf 106113677910173) (lf 1558296054712647706) (lf 3490135) (lf 106113677910173)) (node (lf 1450033) (lf 13282196222757367775272) (lf 131951059927056) (lf 1450033)) (node (lf 136902151184567) (lf 1126035163149394098) (lf 1490998) (lf 136902151184567)))) (node (node (node (lf 40133852274697) (lf 16845856947) (lf 16712130775) (lf 138550948364346)) (node (lf 120407194837147) (lf 131405666967695) (lf 17248821441) (lf 120407194837147)) (node (lf 100617059377319) (lf 15101321423) (lf 3506535) (lf 100617059377319)) (node (lf 133602945179827) (lf 68726792478765) (lf 138548666662936) (lf 133602945179827))) (node (node (lf 96217938927759) (lf 106115557138589) (lf 136905641107641) (lf 2031736)) (node (lf 10551681742394114621454) (lf 63228026216531) (lf 3244315) (lf 10551681742394114621454)) (node (lf 8560118009301034123400) (lf 123709890961617) (lf 3252619) (lf 8560118009301034123400)) (node (lf 1499191) (lf 16040943823) (lf 95668115193886) (lf 1499191))) (node (node (lf 12080840853) (lf 450591) (lf 2072701) (lf 133055269191766)) (node (lf 53328528793629) (lf 53332287348761) (lf 3178821) (lf 53328528793629)) (node (lf 1433647) (lf 1108016365787996326) (lf 86871082516496) (lf 1433647)) (node (lf 31339772813337) (lf 9445818464107210014896) (lf 113261375242286) (lf 31339772813337))) (node (node (lf 117659959230615) (lf 1153027620096835744) (lf 2105567) (lf 128658296356966)) (node (lf 123705863954585) (lf 138003542139035) (lf 3473755) (lf 123705863954585)) (node (lf 106114751783085) (lf 136904835915945) (lf 85772107743256) (lf 106114751783085)) (node (lf 136902151184565) (lf 2007157) (lf 123157516910646) (lf 136902151184565)))) (node (node (node (lf 1812062219) (lf 1548349) (lf 16577880247) (lf 126456722931776)) (node (lf 119859250954395) (lf 1712209) (lf 3227907) (lf 119859250954395)) (node (lf 126455515512999) (lf 14967038111) (lf 3506539) (lf 126455515512999)) (node (lf 133053390684339) (lf 139104396091627) (lf 102265050841116) (lf 133053390684339))) (node (node (lf 113261375783055) (lf 139101174472861) (lf 9445854497302812229816) (lf 123159127523406)) (node (lf 88521357582479) (lf 1540279456911474758) (lf 3178789) (lf 88521357582479)) (node (lf 15704899756) (lf 9445746397716005126304) (lf 3449251) (lf 15704899756)) (node (lf 135802102669491) (lf 16040714415) (lf 1294366) (lf 135802102669491))) (node (node (lf 47830433718291) (lf 4362575929) (lf 1711436585126035516) (lf 126458467762266)) (node (lf 53328528777241) (lf 66526963769369) (lf 3408207) (lf 53328528777241)) (node (lf 16040468655) (lf 135255904018598) (lf 105562780467216) (lf 16040468655)) (node (lf 66524816023577) (lf 1990771) (lf 126455514972206) (lf 66524816023577))) (node (node (lf 84628054252200188107210772) (lf 7047028807) (lf 2023663) (lf 138553901154406)) (node (lf 106113677893777) (lf 137453853434010) (lf 3408225) (lf 106113677893777)) (node (lf 106114751783057) (lf 136355080093864) (lf 102264782405656) (lf 106114751783057)) (node (lf 9150449853405433594008) (lf 68727597867061) (lf 138550679928886) (lf 9150449853405433594008)))) (node (node (node (lf 42333143965709) (lf 68723570745373) (lf 2039929) (lf 1687630)) (node (lf 85837127663781805736230924) (lf 62128917192721) (lf 3350935) (lf 85837127663781805736230924)) (node (lf 7046897705) (lf 1585320401323098192) (lf 3441009) (lf 7046897705)) (node (lf 7852204085) (lf 131957302050988) (lf 117658213859356) (lf 7852204085))) (node (node (lf 97316511015053) (lf 532539) (lf 16980599003) (lf 133054732320846)) (node (lf 122606218076303) (lf 135804250415255) (lf 3522863) (lf 122606218076303)) (node (lf 7315234829) (lf 194621209395299) (lf 3375485) (lf 7315234829)) (node (lf 135801968418967) (lf 1657386792527921200) (lf 128653464518686) (lf 135801968418967))) (node (node (lf 47830433718279) (lf 141300197728417) (lf 9445872513900345131228) (lf 136354072559706)) (node (lf 53330676293657) (lf 136354006220952) (lf 3359063) (lf 53330676293657)) (node (lf 11745419407) (lf 62129454243881) (lf 119856431841296) (lf 11745419407)) (node (lf 101717107974297) (lf 1666395641519685682) (lf 136351119769646) (lf 101717107974297))) (node (node (lf 7969822190145161576584) (lf 50033081278475) (lf 17249050873) (lf 138554169589866)) (node (lf 123708011454609) (lf 68725718605853) (lf 3514795) (lf 123708011454609)) (node (lf 106114751733905) (lf 199018853261410) (lf 117657945423896) (lf 106114751733905)) (node (lf 1531963) (lf 136905641320629) (lf 117660227125306) (lf 1531963))))) (node (node (node (node (lf 4764852231) (lf 16845873339) (lf 138555110105268) (lf 131953878499386)) (node (lf 50031738724379) (lf 1504246261309030414) (lf 17249018081) (lf 138555109113976)) (node (lf 1482925) (lf 123160135155868) (lf 3408231) (lf 1482925)) (node (lf 63225878470707) (lf 1941613) (lf 131951596797976) (lf 63225878470707))) (node (node (lf 43431850270727) (lf 139100906021045) (lf 136905775554745) (lf 1917034)) (node (lf 8117288054694580748428) (lf 131956429430928) (lf 3522833) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 12986944727638820388896) (lf 3391859) (lf 11879653513)) (node (lf 16443187381) (lf 16175194319) (lf 131951865233436) (lf 16443187381))) (node (node (lf 15944596496403) (lf 483375) (lf 16846250203) (lf 126458199326806)) (node (lf 999887088878010510) (lf 135254830145686) (lf 3277119) (lf 999887088878010510)) (node (lf 11879686285) (lf 1612345298024710182) (lf 3383707) (lf 11879686285)) (node (lf 1107986675685179542) (lf 132507057856689) (lf 102266258800686) (lf 1107986675685179542))) (node (node (lf 118209782161559) (lf 869298094524989600) (lf 2105595) (lf 133055940280416)) (node (lf 123705863954589) (lf 1558296054712582170) (lf 3359067) (lf 123705863954589)) (node (lf 62125695688721) (lf 13282196226605859799080) (lf 133050571571216) (lf 62125695688721)) (node (lf 101717107875993) (lf 1126035163149394098) (lf 113261912113206) (lf 101717107875993)))) (node (node (node (lf 10201727113) (lf 138001260109979) (lf 16712130743) (lf 1572928)) (node (lf 120409073885339) (lf 130856783577295) (lf 3162371) (lf 120409073885339)) (node (lf 127005338443943) (lf 15101321375) (lf 3211625) (lf 127005338443943)) (node (lf 133603213615283) (lf 68727060930637) (lf 86871887822876) (lf 133603213615283))) (node (node (lf 113811198713999) (lf 139101174472885) (lf 136904835801273) (lf 2064508)) (node (lf 88521357615255) (lf 63228026183699) (lf 3522845) (lf 88521357615255)) (node (lf 12550791341) (lf 123709890961569) (lf 3375481) (lf 12550791341)) (node (lf 3825655859) (lf 16040943791) (lf 100066161770526) (lf 3825655859))) (node (node (lf 12080873621) (lf 385055) (lf 1711436585663037532) (lf 136353804124246)) (node (lf 53328528793617) (lf 66526426882073) (lf 3342661) (lf 53328528793617)) (node (lf 1360113478899384334) (lf 130857454854310) (lf 95667175669776) (lf 1360113478899384334)) (node (lf 66524816023607) (lf 9445818464107209818288) (lf 117659421818926) (lf 66524816023607))) (node (node (lf 1253401) (lf 1153027619828400288) (lf 2056439) (lf 131956831289446)) (node (lf 106113677910161) (lf 137453853442267) (lf 3490139) (lf 106113677910161)) (node (lf 132503030849709) (lf 136905372803241) (lf 86871619387416) (lf 132503030849709)) (node (lf 106115288604825) (lf 68727597867123) (lf 128655075131446) (lf 106115288604825)))) (node (node (node (lf 5033385995) (lf 68723570860061) (lf 16577781943) (lf 128655746220096)) (node (lf 1286173) (lf 62128917192783) (lf 3260675) (lf 1286173)) (node (lf 1384489) (lf 14966972575) (lf 3285391) (lf 1384489)) (node (lf 1482805) (lf 132507057873069) (lf 105563585773596) (lf 1482805))) (node (node (lf 1187857) (lf 9298023808194401697964) (lf 9445854497302006923448) (lf 126457662455886)) (node (lf 122606352326807) (lf 1540279456911474710) (lf 3195173) (lf 122606352326807)) (node (lf 15704998060) (lf 9445746397715736690848) (lf 3473785) (lf 15704998060)) (node (lf 101717107859607) (lf 1974385) (lf 117658348077086) (lf 101717107859607))) (node (node (lf 30238650343447) (lf 106115557171377) (lf 139105067245789) (lf 128657491050586)) (node (lf 53328528777233) (lf 136904298930391) (lf 3440975) (lf 53328528777233)) (node (lf 97318524477583) (lf 1908841) (lf 1179664) (lf 97318524477583)) (node (lf 66524279021593) (lf 64329148555347) (lf 128654538260526) (lf 66524279021593))) (node (node (lf 84628054252200188107210760) (lf 7047028745) (lf 2023647) (lf 131957099724906)) (node (lf 123708011454621) (lf 1810525) (lf 3440993) (lf 123708011454621)) (node (lf 132504104607919) (lf 136355549880488) (lf 105563317338136) (lf 132504104607919)) (node (lf 9150418326558640242840) (lf 68727329169461) (lf 105565599039546) (lf 9150418326558640242840)))) (node (node (node (lf 11543904397) (lf 106115557187765) (lf 66528306077753) (lf 1753174)) (node (lf 121506840682651) (lf 132506252353743) (lf 3449251) (lf 121506840682651)) (node (lf 11879653543) (lf 12986944727638820388896) (lf 3457393) (lf 11879653543)) (node (lf 12416622771) (lf 138554371817644) (lf 119857237147676) (lf 12416622771))) (node (node (lf 114909770817679) (lf 532535) (lf 16980598971) (lf 136353267253326)) (node (lf 122606218043535) (lf 135254830153943) (lf 3162419) (lf 122606218043535)) (node (lf 1450157) (lf 57731273482311) (lf 3391869) (lf 1450157)) (node (lf 135801968320663) (lf 1657386792527724592) (lf 131951999451166) (lf 135801968320663))) (node (node (lf 47832447000599) (lf 106115288670369) (lf 9445872513900345131196) (lf 138553095848026)) (node (lf 53330676293649) (lf 136354476007576) (lf 3408215) (lf 53330676293649)) (node (lf 16040452263) (lf 66528037642313) (lf 123154966773776) (lf 16040452263)) (node (lf 136901614297269) (lf 1666395090623021106) (lf 138550143057966) (lf 136901614297269))) (node (node (lf 1269787) (lf 100344827939109294114947084) (lf 17249050865) (lf 133057014022256)) (node (lf 8264866511433774596240) (lf 68725987057749) (lf 3539297) (lf 8264866511433774596240)) (node (lf 132504104607913) (lf 199018853261386) (lf 119856968712216) (lf 132504104607913)) (node (lf 12685107379) (lf 139104664576181) (lf 119859250413626) (lf 12685107379))))) (node (node (node (node (lf 13745036271623) (lf 138001394393243) (lf 16712130803) (lf 133053390143546)) (node (lf 85231410240267290920763402) (lf 1504245711217672206) (lf 17249018049) (lf 85231410240267290920763402)) (node (lf 12081004712) (lf 138553297944732) (lf 3424615) (lf 12081004712)) (node (lf 11289668611578937106450) (lf 68727060930667) (lf 133051108442136) (lf 11289668611578937106450))) (node (node (lf 43432789811215) (lf 139100906021037) (lf 136905775456441) (lf 1966192)) (node (lf 8117414157133615939724) (lf 50033483997203) (lf 3473689) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 123710025212113) (lf 3506547) (lf 15637815465)) (node (lf 12685058197) (lf 16175194287) (lf 136349911810076) (lf 12685058197))) (node (node (lf 29139004497941) (lf 483359) (lf 16846250171) (lf 128657222615126)) (node (lf 999886538786652302) (lf 1777753) (lf 3350935) (lf 999886538786652302)) (node (lf 15906250925) (lf 131407277777063) (lf 83572547584016) (lf 15906250925)) (node (lf 1107986125593821334) (lf 132506789224625) (lf 105564793733166) (lf 1107986125593821334))) (node (node (lf 118209782210711) (lf 1153027620096901296) (lf 2105591) (lf 136354475212896)) (node (lf 88521357598865) (lf 1558295504352788506) (lf 3391835) (lf 88521357598865)) (node (lf 62125695639569) (lf 136905372803303) (lf 136349106503696) (lf 62125695639569)) (node (lf 136901614297257) (lf 137455330025650) (lf 117659958689846) (lf 136901614297257)))) (node (node (node (lf 11275468937) (lf 16845856923) (lf 16577880295) (lf 117660629778496)) (node (lf 120409073901723) (lf 1071978771065200782) (lf 3187075) (lf 120409073901723)) (node (lf 127005875314855) (lf 14967070935) (lf 3359083) (lf 127005875314855)) (node (lf 133603213631667) (lf 68727060930605) (lf 95667980976156) (lf 133603213631667))) (node (node (lf 113811198828687) (lf 106115557073053) (lf 9445854497302812360920) (lf 117661569302606)) (node (lf 88521357615247) (lf 7852433491) (lf 3359007) (lf 88521357615247)) (node (lf 15772115117) (lf 123709890896033) (lf 3408249) (lf 15772115117)) (node (lf 101717107957927) (lf 16040911055) (lf 102265185058846) (lf 101717107957927))) (node (node (lf 1237015) (lf 11732417493144888000542) (lf 1711436585663037500) (lf 138552827412566)) (node (lf 53330676293663) (lf 53332287332377) (lf 3457357) (lf 53330676293663)) (node (lf 11879702695) (lf 135255501365414) (lf 100065222246416) (lf 11879702695)) (node (lf 31339772715033) (lf 9445818464106941382832) (lf 119858445107246) (lf 31339772715033))) (node (node (lf 84626873552489231146975240) (lf 178126521466952) (lf 2056431) (lf 133056342933606)) (node (lf 123708011454623) (lf 122060556427418) (lf 3318163) (lf 123708011454623)) (node (lf 106114751783081) (lf 136355549880550) (lf 95667712540696) (lf 106114751783081)) (node (lf 136902151184553) (lf 68727329415253) (lf 131953610063926) (lf 136902151184553)))) (node (node (node (lf 15944059559947) (lf 68723839311901) (lf 16577650871) (lf 133053792796736)) (node (lf 33537051025429) (lf 53331750412305) (lf 3293443) (lf 33537051025429)) (node (lf 3825606697) (lf 8265145767599913156766) (lf 3375473) (lf 3825606697)) (node (lf 3825639475) (lf 139104127639725) (lf 1277980) (lf 3825639475))) (node (node (lf 82209907429036952849072140) (lf 9298010295745849426076) (lf 16980599027) (lf 128656685744206)) (node (lf 122606352326799) (lf 1540279456911376406) (lf 3309861) (lf 122606352326799)) (node (lf 15704998062) (lf 63229100089443) (lf 3187075) (lf 15704998062)) (node (lf 135802102669479) (lf 62129722695729) (lf 119857371365406) (lf 135802102669479))) (node (node (lf 47830836387863) (lf 106115557171361) (lf 139105067245757) (lf 131956025983066)) (node (lf 53330676293661) (lf 136904298930329) (lf 3457359) (lf 53330676293661)) (node (lf 131403519221927) (lf 66528037642343) (lf 113259361976336) (lf 131403519221927)) (node (lf 94298575369917379513745432) (lf 1666395641519816786) (lf 131953073193006) (lf 94298575369917379513745432))) (node (node (lf 84628054252200188107194376) (lf 50033081294923) (lf 1958111) (lf 133056611369066)) (node (lf 106113677861009) (lf 68725987057755) (lf 3473761) (lf 106113677861009)) (node (lf 106114751766673) (lf 1925227) (lf 1245208) (lf 106114751766673)) (node (lf 9150449853405433495704) (lf 13724918087124272185396) (lf 1523770) (lf 9150449853405433495704)))) (node (node (node (lf 11544002701) (lf 106115557187757) (lf 1693419988130267224) (lf 1785946)) (node (lf 103914386186389) (lf 132505178595473) (lf 3482023) (lf 103914386186389)) (node (lf 12416524455) (lf 1585320401323098144) (lf 3482023) (lf 12416524455)) (node (lf 12685058227) (lf 138554573168812) (lf 123155772080156) (lf 12685058227))) (node (node (lf 7674638247921714299016) (lf 532527) (lf 16846315755) (lf 138552290541646)) (node (lf 720663361889681550) (lf 122060287959190) (lf 3309875) (lf 720663361889681550)) (node (lf 1548461) (lf 1612345848116297798) (lf 3416479) (lf 1548461)) (node (lf 828762948696850582) (lf 1657386792259289136) (lf 136350046027806) (lf 828762948696850582))) (node (node (lf 47832447049751) (lf 141300197695665) (lf 9445872513900345000124) (lf 126458870415456)) (node (lf 88521357631641) (lf 1794139) (lf 3424599) (lf 88521357631641)) (node (lf 16040452239) (lf 66528037642281) (lf 126453501706256) (lf 16040452239)) (node (lf 106115288719529) (lf 135806129692851) (lf 102266795671606) (lf 106115288719529))) (node (node (lf 50029859676187) (lf 1695823) (lf 17249050849) (lf 136355548954736)) (node (lf 160532187676712) (lf 68725987057741) (lf 3162467) (lf 160532187676712)) (node (lf 132504104607889) (lf 199018786078794) (lf 123155503644696) (lf 132504104607889)) (node (lf 103916399648923) (lf 139104933028021) (lf 123157785346106) (lf 103916399648923))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ba281c5450a05 0xd5c33344af8a8a 0x14cc29846878cbe 0x14c4299851a8d13) (w 0x13d2346c3bf0d17 0x1a46298868f8a66 0x1a5621086938646 0x13c234bc357083d)) (q (w 0x14c421044af895e 0xa6c2af449d893a 0x127c28445318cda 0x145a34cc3450a13) (w 0x1a3434b469b8a8a 0x195c17c85a48d1b 0x171e12285c68d3b 0x1a7e2f0824b0b61))) (q (q (w 0x1a8611d823d0bbd 0x1a8e11f823b0b89 0x31a25ec5370979 0x69420246a580ce) (w 0x11ac13080c48d4f 0xc3407780c48d53 0x1864110860a8d57 0x1ab60f481068c33)) (q (w 0x186411982290be9 0x14f429f84f28c33 0x1ac627d84f88d5f 0x9b226bc51f09ad) (w 0x13ec26c46b382fa 0x1ad6116810689b3 0x12be05584af0641 0x139235bc2430b5d)))) (q (q (q (w 0x1ae627884e58a8a 0x133235dc4e50a75 0x1af625c826f0936 0x1742356c1ed0d59) (w 0x137a35fc633005e 0x151426d46c18a66 0x784030807889b7 0x128625084ba80f3)) (q (w 0x17c225dc6c109a9 0x1b0e2f585e70592 0x14f2362c4db09e1 0x484083453d8a7e) (w 0x18440e686668d8f 0x5bc08341cd8bd6 0x41a365c21d0d93 0x132c13746cd82d6))) (q (q (w 0x3fc24d84b88d9f 0x12e620984788937 0x1b32368c23d0b59 0x4f413346d382de) (w 0x1b1a36bc21f0dab 0x1b1e219843507f6 0x187a36cc2230421 0x8f42f146db811e)) (q (w 0x17aa36fc60d0dbb 0x31a370c611047a 0x99a371c02f062a 0x1abc19246e582ea) (w 0x120421d84788dcf 0x1bae18584788dd3 0x13c4376c54509a1 0x139a378c2850ddf))))) (q (q (q (q (w 0x1bce26e84e78a7e 0x135c25846f585c6 0x142628484e08963 0x70237bc40b0869) (w 0x1be63698157033e 0x17162d582470b89 0x171412682450b5d 0x69c04f804c8b8b)) (q (w 0xc3403080790182 0x78424580f904d2 0x19bc1558652809b 0x27e1ab834280f3) (w 0xf3a1a1c4170589 0xdcc1e546fb8242 0x42c0b781608dfb 0x127e24f851c8dff))) (q (q (w 0x167c33482fb0ca1 0x7d4091826a8a3b 0x694212846703e6 0x1c0e2a2850e8e03) (w 0x7ca382c68b0845 0x7d20f9c1f70206 0xe720fbc101020a 0x143a383c3cb025a)) (q (w 0xe741e5450f8d36 0x1c2e09e826a8e13 0x1c22291c5450a45 0xe7437e45458252) (w 0xbcc04583088e1b 0x22e23a846d05da 0xdf2184c52d0845 0x1c3e1de850f8a1e)))) (q (q (q (w 0x1c460ce81a30421 0x14f4297471388da 0x1c5e29b848c8e2b 0x1c6607f80030966) (w 0x14b238dc53f0a49 0x14fc282471d8a46 0x14161ee83450a4a 0x18aa292c02f0b65)) (q (w 0xfb4316453f8816 0x1c8620886288e3f 0x1236247848d0005 0x1462247c49d0a81) (w 0x4f409a449d8a7a 0x99a391c47302c2 0x404081817d046e 0x11d423682f28e4b))) (q (q (w 0x1ca618084508e4f 0x15fa395c04f018d 0x6ac0e681d101d2 0xa841e641cd8cce) (w 0x1cbe23984670e5b 0xc94398c6910845 0x1cd61ab84228e67 0xefa268c69b09a1)) (q (w 0x1034333469b8e0a 0x102c2f347058bd6 0x105c30e4737881a 0x1cee28f85108e73) (w 0x118422d81a90801 0x1cf60ef826688b7 0x1cce14d83570e65 0x18fa39fc02f0b91)))))) (q (q (q (q (q (w 0x88c22f474187da 0x1d161c384528e87 0xef2220c44105e5 0x14cc2834747870e) (w 0xbc1d9828e8a0f 0xf340938372851f 0x69420145338792 0xdc23a4c42f086a)) (q (w 0x1d2e21784330252 0xdf23a6c1270869 0x5041cf474f8e76 0xbc14847518706) (w 0xa7414647538766 0xe0a3abc3a50eab 0x68c1354759888e 0x1c5c265475b84da))) (q (q (w 0x1c265c26f0006 0x1d402480450016 0xc1a005c0d100e6 0x71a183c2230442) (w 0x44c0e04717831e 0x1af635e80fe8ebb 0xc8a3afc30305d9 0x13ec29047618536)) (q (w 0x1d96181845e8ec7 0x110c3b3c18f07d1 0x1dae08883528ed3 0x75600481d500e9) (w 0xa5414186ef0635 0x1d5e18587568edb 0x1dbe15b86c50645 0x10c23b8c0f104d1)))) (q (q (q (w 0x147c27547738812 0x14461bf82e10a22 0x1a4e16986930845 0x110c23c477586ae) (w 0xb8c35c831e8eef 0x39e07380c48ef3 0xf8a27cc76309f1 0x1bbc1404763831e)) (q (w 0x1a3c18f477b8646 0xa541dc44df89be 0x1df6169831e8d1f 0x9a23bfc17b04d9) (w 0x133413747818466 0x133612585c284df 0x11e23c1c48908f1 0x13ec2714785890e))) (q (q (w 0x1e1e14983b889c7 0xad23c4c6b90641 0x7023c5c4f50d82 0x1274226478d83be) (w 0x4841b8478f8772 0xadc362831a8f23 0xb1403282dc8f27 0x6842024065857a)) (q (w 0x107a3cac3e107d2 0x1bbc19047978d22 0x1e6e01387998506 0x13b2378c6f10645) (w 0x13342d544ed89f6 0x13ee1098266899b 0x16ae04482210421 0x10ca3cec47f08c1))))) (q (q (q (q (w 0xc54147479f83c6 0x1d4e18a8752851f 0x1c5a3b4c4130ed1 0x10ec3b247178826) (w 0x1dde20987768ecb 0x1be2363c4070d8d 0x125c00146f988e6 0x126624c8002892f)) (q (w 0xa248c4910005 0x125400144938926 0x125625980fe8007 0x3fa259c4b501fd) (w 0x131412740ff896e 0x93e261824e896b 0x128a13ec4cf04f9 0x147c13e44a38a3e))) (q (q (w 0x129626484a484fb 0x12b2254c4c90951 0x14dc27f44ad8992 0x93e29b824e896f) (w 0x12ca248c5390921 0x14ac24944b38a72 0xe28a80028927 0x126224bc4ef092d)) (q (w 0x11fc3b24499898e 0x130e12a86f888ff 0xf3a262c4e709a5 0xe740a3810106e6) (w 0x24410843738a66 0x12fe24b84be873b 0xb9a25dc4bb050d 0xe8c23c44c78de6)))) (q (q (q (w 0xf9620283e48993 0x29405381a70095 0xef424e844e814b 0x69e1118460814f) (w 0xb82202c11d0381 0x1aec17144cf898a 0xb8c37982b489cf 0xb84276850a89df)) (q (w 0x13fe13c8271067e 0x142e1d1841508f1 0xde428ac73b09c1 0x9e413883370566) (w 0xe3435e43798556 0x50c0c0451f871e 0x9aa295c26d04d2 0xee2299c179043e))) (q (q (w 0x4940c04537870e 0x784134826d0286 0xe1c226404d809a 0x14e619c83d8824b) (w 0xc7a35dc3fd07c5 0x1be622886bd8d5e 0x11e2092c3ed0249 0x68420047658902)) (q (w 0x1e2e3c5831e8f43 0x13223d1c2710565 0x9c415b44c9881e 0x1e9e09e81328f4b) (w 0x1ea63ac812f073d 0x1eae209818f0381 0x99a258c4b10505 0x114a3d6c1e3090e))))))) (q (q (q (q (q (q (w 0x6740c946af8d5e 0x10ca3d7c1c7038a 0xea423c47b1858e 0x11e23dac4090f67) (w 0x1ee624187b78742 0x11ec1ff81dd0861 0x1eee0d4840283bb 0x1ef61b881030805)) (q (w 0x1e8a3dfc44708f1 0x63c10847a38556 0x1f0e1cc845c8f83 0x1d723e2c21f04cd) (w 0x12dc24a47c7831e 0x49c1b8433b8676 0x1f2e1d783488f93 0xc821cbc39708b9))) (q (q (w 0x8423e6c29b01aa 0x13e41de47cf8352 0x1f4e1f684508fa3 0x9a2348c691063d) (w 0xd9c1a447d583c6 0x1f6616483228faf 0x149a3cbc7970645 0x1c03847db89c6)) (q (w 0x1f7e27c83be8fbb 0xad23f0c29b0ec2 0xaac15942b58556 0xb8437982b88fc7) (w 0x1d4622287508fcb 0xc7a26cc4d90a25 0x602289c3010d5e 0x100c21846af827a)))) (q (q (q (w 0x1d823f4c40d0fcf 0x7023e8c29b0fa2 0xd6428f47eb8326 0x1fbe18086f88fdb) (w 0x1fc618080d50df1 0x61a346c3570d19 0xf5c1ec82a9035a 0x125428084bd0672)) (q (w 0x11420d6c51f0936 0x6b2154c3ed091e 0x86410a835f06ba 0x108420f86970436) (w 0xfb42288125089a 0x13cc29e84f10a46 0x14e20d6c4f50d12 0x1b3c28f84b7032e))) (q (q (w 0xbf417f835d070e 0x108420f8697089e 0x13c429183ed08a2 0x13d434484f30a7a) (w 0x11b42398382832f 0xbfe206843485fb 0x114a19cc6ed0509 0x1ac06343838602)) (q (w 0x10d622184c887b3 0x1de2247c08f05e5 0xaac37a44b785f2 0x1a2420f44bd8fc6) (w 0x22407280c28993 0x136c1844501861a 0xc7c35c82e08613 0x9c425d87a28a73))))) (q (q (q (q (w 0xaac26387a28977 0x1ae63778282898f 0x9a2367c1ed04d9 0x8ac13446f583d2) (w 0xb2c39b85f08fe7 0x1b9c3a2473785a6 0x1ef43a546e78536 0x5b437e47498e92)) (q (w 0x1c741eb416d8202 0x4440e2471d8d2e 0xf3e24483ce8e97 0x70a3dec3710861) (w 0x44c081811f0326 0x3b430647f58f5e 0x1fe621b84788fef 0x1fee23e843908f1))) (q (q (w 0xc963a384f90649 0x15523fec30508bd 0xbd417747ff81da 0x200e21d82f29003) (w 0x1eea402c1790f89 0x2cc162445988b2 0x201e1fc83e08f77 0x1e0a227c715089d)) (q (w 0x49c2954715874a 0xdee19b837a8f07 0x5e00b80190e31 0x6604080450131) (w 0x155a04cc407100d 0x9242d64809852a 0xc0418f480b849a 0xbe43c482e4901b)))) (q (q (q (w 0x10f424081a68f13 0x203e09f8134834f 0x178c408c2430bed 0x17f412185e89027) (w 0x1ade35b85ac902b 0x131617284c50505 0x1de240bc2c90ef1 0x4b408348198556)) (q (w 0x7a60f681e91037 0x178c40ec2490b91 0x7a60f081e9103f 0x208612582470bbd) (w 0x7a440881e10bc5 0x208e12185e283d3 0x178a266c80b0999 0x208435b480b8492))) (q (q (w 0x208612585e28d6f 0x90436848258b66 0x1344141469f8d3e 0x134614c82790e8e) (w 0x18321f1c6a707c5 0x1e22368c5b30482 0x1082413c279052e 0xbc08946918d22)) (q (w 0x3544134829818a 0xa5c13c87989057 0x171e2e385f48f33 0x13aa40bc2ab102d) (w 0x7a430646998d32 0x20b617c879883d3 0xe640b6c3a702d9 0x76c40d482f88fa)))))) (q (q (q (q (q (w 0x7a411d85f703ca 0x79611f85c883b7 0x7a20edc1db03d2 0x18e20edc1db0dba) (w 0x16a20f4c2970536 0x1b6a2d4c2f705f2 0x186c2cb85f7104e 0x1b7603e85550c4a)) (q (w 0xb12418c12d0b91 0x202419148338626 0x5943e848098ec2 0x15cc0698592906b) (w 0x196c169857c906f 0x171e35185c69073 0x1bc2351c2990ee9 0xa6c3ba46f1852e))) (q (q (w 0x19c1a1483b81b2 0x178241fc313107b 0x178635085f50486 0x164a2fac83f1025) (w 0xa0a350c5ff05f2 0xe4c1e548418dda 0x211602c800a9087 0xa0a140c2790501)) (q (w 0x10443fc484784f2 0x1fe616e82bc8823 0x9ac233848b090e 0x18340b988498406) (w 0x30c2f18555047a 0x212e2fa831303b6 0x212a426c02b0aa9 0xc4c42680c500ce)))) (q (q (q (w 0x155411e87f69097 0x212c03387f78bc6 0xd0c3fb884a909f 0xbca3fbc313109e) (w 0x213e047884b8892 0x102c0f948518626 0x8f42f641f3882e 0xe9c1e646158c2a)) (q (w 0x69c31683870c4e 0x13c4381837d070a 0xc1414b82f90642 0x3bc13086210542) (w 0x165c064803504ba 0x187c3a9861b04f2 0x8f441e85e290a7 0xc4c31288530c1a))) (q (q (w 0x17d442881310fee 0xc4c1a186de90a7 0xc4c35286de8687 0x22407181f30f76) (w 0x17d418981db10a6 0xbe4052859683e7 0x29606c879905ea 0x81419882bb08f1)) (q (w 0x1884245826b060e 0x2124060801d014a 0x18942bb861f0c36 0x84017815f02a2) (w 0x4c409680350626 0x7641f86df10a2 0xa8c31082bb0669 0x186c068882708f2))))) (q (q (q (q (w 0x97c0ba81530ea6 0x83c42486250b2e 0x15dc30f807d0112 0x1b7c00e80c50186) (w 0x4c442881f3107e 0xd42fa831303b6 0x79430640358fee 0x57e03382c4814b)) (q (w 0x8420f2c3871069 0x133c14341918322 0x646388819083e7 0x83e2e882490bd5) (w 0xaee01a883f103d 0x16a42ce83010cb9 0x133e3a0863a860f 0x15922d4c3ed0ced))) (q (q (w 0x175a2fac56907da 0x11723a0c5ef0492 0x4f408347bb87f2 0x1c44424c1230fef) (w 0x137c15a485384d6 0x215618882f289bf 0x9242a748578892 0x87413448598a9a)) (q (w 0x1174098839a90b7 0x1b2a42fc1a510bb 0x9a413686cb843e 0x874083486188d6) (w 0x3543d486dc90c7 0x120424586210ea6 0x1554365826908d2 0x30c0fd817502e6)))) (q (q (q (w 0x80c13246cb90c2 0x218406186cb10cb 0x165c365c81f0c1a 0x544136486783b6) (w 0x1ea4312486988d6 0xb2406a83010dce 0x189c315862d0c42 0x121c240848b0426)) (q (w 0x9b413284690912 0x304031861d02a2 0x2192031c869109a 0x1b7c2cb806302a2) (w 0x18e433881f03b6 0x219613584650421 0x20b23ccc0d50f31 0x18c2bb482d81aa))) (q (q (w 0x18e41285e3047a 0x9ac09687110d91 0x30c235847104d2 0x9c437846c9903e) (w 0x544110826490cf 0x76c031881f0dbe 0x92c2d948698aee 0x21b60a8826490d7)) (q (w 0x2184437c23d0c19 0x209404480c30bc6 0x18c2bb81db10d2 0x5441354063903e) (w 0xaec03580c108d6 0x1b7c11086c910da 0x18c036881f0112 0x21a609886248d93)))))))) (q (q (q (q (q (q (q (w 0x188430f82f90f32 0x1e6630d830d0622 0x1e64060801d00d5 0x84017884d0b2e) (w 0x1b24031806d103e 0x2fc189806a803b 0x18c036801d0186 0x1e66434881e803b)) (q (w 0x1c3e13c82990e1d 0x31436582bb00d5 0x1b440f847702b2 0x165c36f825100c6) (w 0xd436541598d92 0x1b440f80b900d6 0x165c36f825100c6 0x186a436c01d0d92))) (q (q (w 0x1aac3108753104e 0x117c380826890e3 0xbd421e82230eca 0x1884262862d0916) (w 0x1b7413c829909a2 0x8401780bb0c36 0x189c068815910e2 0x58c0b981750aaa)) (q (w 0x18c036881f03f6 0x1e641bb86df00fa 0x23c30f86c90b2e 0x9aa05dc86d003a) (w 0x188424581598406 0x213430d80d1104e 0x23c30f807d005e 0x1b2c354815881a3)))) (q (q (q (w 0x165c43680bb01a2 0x7436f82510f32 0x76031881f0d92 0x18e2a7823d0aa5) (w 0x17aa05dc3070a39 0x16f2068c5b90496 0x11720acc5ef0496 0x4c438443778736)) (q (w 0x217c13444c5874e 0x147610e843d0902 0x154e16980d90fa1 0x10c22dec01d1049) (w 0x1b2620186a98f22 0xeea365c2950641 0x88c13343bb86ae 0x1e660f382fe8e03))) (q (q (w 0x11e2172c27905c9 0x78c3e24827875e 0x21b615587e490bf 0x21c630482cd0ae5) (w 0x105c2ed82cd0b99 0x15be2e1856f081a 0x170e2bb82cd0c55 0x7ec2e187391025)) (q (w 0x1ce420685e28e73 0x20fc30e47398486 0x78c261826c90e7 0xb34175862b08f2) (w 0x30c05085770126 0x170a050c2c70662 0x5d413682eb83c6 0x284017802b0546))))) (q (q (q (q (w 0x9a2050c2c7066a 0x7ec43980a105d6 0x91c2d988230e72 0xbae0f182fe8143) (w 0x91c050830d0b65 0x6a40a181068143 0x78c219826904da 0xb24166857e90eb)) (q (w 0x1624165866690ef 0x20fc326487990ee 0xb4c2bd487b8b7e 0xb4c2b6487d8c86) (w 0x21ec43e883f0b72 0xb1c050887510f2 0x2864118739048e 0x5bc43ac1df04d9))) (q (q (w 0x8ec30688230142 0x21ee11d860c8143 0x21fe43c887d0c99 0x9e433d488183c6) (w 0x221612385b29107 0x221e33082cb0b05 0xb02440c0351101 0x8da160c0670626)) (q (w 0x1b4c1334889827e 0x6840c983f91112 0x5ac09f82669117 0x4fc083488d8d8e) (w 0x224636486e5111f 0x22440d486e50f21 0x44444682eb0216 0x7ec071888b0382)))) (q (q (q (w 0x2204160887f0f3e 0x21ec41180a101de 0x99a449c2c70e72 0xffc23c84570d9a) (w 0x1b341d387908d9b 0x70408581111126 0x1e7c07181fb1116 0x2204160887f05d6)) (q (w 0x21ec05080ef0e72 0x99a175c2c71046 0x64a366c16b0462 0x2242445c1a107f2) (w 0x4440d0888b111a 0x2d437f81c50386 0x1e7c1758477016e 0x3bc44082c110fe))) (q (q (w 0x208c39c81fb058e 0x41a050c87b0142 0x2212160c3cd0292 0xb4c2dc40a18142) (w 0x15b4243848b0b7e 0x57c43f42eb8b62 0xb0a0afc46b090e 0x1844165860f00ce)) (q (w 0x11ac163815f0aea 0x57c245860c82bf 0x91c11d80a105d6 0x9142e488230e72) (w 0x314015800e8143 0x18320afc1db00f6 0x714085815f01d2 0x11ac23385e300c2)))))) (q (q (q (q (q (w 0x17240ed823b058e 0x57e12282430142 0x178c030800f00f5 0x3a4136816f02e6) (w 0xb1c2e4815f0c1a 0x76c12182450476 0x3e12385b30142 0x11b43f582010381)) (q (w 0xad43ed83dc80f7 0x4840b040a18556 0xdb4384415f824e 0x92c07785ba8587) (w 0x1eea175c1ab0c2a 0x11c43884575886e 0x53c13345b1818e 0x1846063846b0b77))) (q (q (w 0x1b7239cc8610189 0x32407687bb8262 0x1d4c30880890e72 0x1aac0fd821d0c42) (w 0x1eee0fd87ba90c3 0xb2c3b7c2710edd 0x31c189861d00ba 0x3b407485770f76)) (q (w 0x7431180c901c6 0x42c08682950bc6 0x18843a981070c36 0x41c37d86ab0c4e) (w 0x11ac23b8259043e 0x1eec15080c70c22 0x218406480e301da 0x1ce43a986ab0c42)))) (q (q (q (w 0x16c62d88106803b 0x184608f80b1025a 0x31c31087530f75 0x32407180ed0c22) (w 0x18a2308c01d0d56 0x9c41f482f9097a 0x188c30e85970c36 0x1b6c3108471062a)) (q (w 0x6bc440807d0112 0x2fc0628111036e 0x76c01a86110b7a 0x41a00ec6ab003a) (w 0x42c0e180358312 0x74306823d0bc6 0xb9a05fc12d08ea 0x12f613c83370d32))) (q (q (w 0x188c155827110d2 0x178c3b481110c52 0x187411e87530c36 0x1f436d860d0686) (w 0x47c2d843438212 0xd0c06380bf025a 0x1d4c30d401d803a 0x77620681dc817f)) (q (w 0x1a922d8c0670c39 0x21dc43e46118626 0x1a9624087008d33 0x1d922bac47b0ae9) (w 0x122429946fb887a 0x142e244850a8a67 0x262380c3a10ff5 0x10343cf4099886e))))) (q (q (q (q (w 0x1b9624486e48e73 0x210a366c4810d99 0x104c3e347658742 0x1846308861c8f3f) (w 0x14723ddc3a70b91 0xc54414451d820a 0xb0e08082c28f8f 0x1d42032c41700c9)) (q (w 0x121c39c47518756 0x1d9623e87648e73 0xa12161c4830585 0x120e13882970052) (w 0x6640c38015097d 0xb8c170804100b6 0xaac15a83dd07ae 0xf7c3d04015866e))) (q (q (w 0x61e17d87d28083 0x1caa0ccc2ab096d 0x6a408343df8042 0x3c0428818897f) (w 0x1e860fb82668e57 0x1d6c0ef87bb0581 0x208c122826d04d6 0x172a160c4890526)) (q (w 0xe942a685d1052e 0x9142e4454d874e 0x76411682668ff7 0xe641c981349053) (w 0x18fc14b85689087 0x152414b859890c3 0x21de10a851290d3 0x21f6007886110d2)))) (q (q (q (w 0x1882440c1410269 0x1fec421828f10fa 0x38c2a683cd070a 0x9140fd80ed01de) (w 0xb0406484890526 0x153600788768583 0x41c43bc1d904cd 0x91c16085b290fb)) (q (w 0x222e0ec81068583 0x42c083488d83be 0x8ec160860c9127 0x99c0cf81c28583) (w 0x99a44ac88d020e 0x50409f86fd03c6 0x58408886ff0912 0x2d41364897874e))) (q (q (w 0x226623a8895036a 0x3bc311876f0c41 0x30c308804f0192 0x44444b8899018e) (w 0x3c1d381610dfe 0x21ec24482c11046 0xe14396489b8ff6 0x18fc31985990a9a)) (q (w 0x32407680ef01c6 0x41c1368267045a 0xe9c37f8897111a 0x208c122889b0b96) (w 0x24a2a6c87b0912 0x41c116808b03f6 0x122441181b704ce 0x1224056889510f6))))))) (q (q (q (q (q (q (w 0x312045c82310f6 0x22a049c26d036a 0x226404980e301de 0xe9c0b086ff112e) (w 0x153443d84891046 0x67c0c9408b8ff6 0x22c3a987fa8127 0x67c0ad81be8117)) (q (w 0x7643ad82670166 0x21ec244808b1046 0x1daa2a6c88f036f 0x5b6244816d082a) (w 0x1cb631f82710ce5 0x78c0b683951101 0x6dc083854d04ce 0x21ec244882303f6))) (q (q (w 0x714421872e82db 0x3bc07180b3046e 0x77c085826d04ce 0xac0b681030202) (w 0x22c41181fb005e 0x5b63fd887b0912 0x22c13680ed0065 0xe9c43d8489074a)) (q (w 0xf843fa41b782da 0x108415b83eb009e 0xa1426a86890d82 0x78c2e685db04e2) (w 0x172c0db81c90576 0xe8c1d383a50ba6 0x840b6846f08e6 0x3c12281fb0116)))) (q (q (q (w 0x221443d82c11046 0x70408887908117 0x38c444416d8862 0x6de24381e304da) (w 0x6a40db813f0469 0x221441181fb07f2 0x103408886a8836f 0x58405981c4846b)) (q (w 0x1724160c40d046a 0x21ec24381e304da 0x208c0458245036e 0x1eb430641b7910a) (w 0x6de411823b036e 0xe560e181a10325 0x1bfc09f84bf0581 0x121c0f1826d0f5a))) (q (q (w 0x22c12288850b92 0x100a25fc87b1046 0xb043c281a908ae 0x9b43d6840d016e) (w 0x1fec2d9848703c6 0x91c0db887b097e 0x1caa0dbc8230116 0x17642e685cf05f2)) (q (w 0xb06122858f0ba2 0x224422bc231020d 0xbc416083b10216 0xe5422c8067015a) (w 0x11bc23b81fb0fd6 0x208c206846903c6 0x6a407180ef0192 0x20240f485628583))))) (q (q (q (q (w 0xfe444442f18646 0x38c0fd81a90582 0xe5603382d88583 0x11a42068235038a) (w 0x3bc16087390b92 0x208c0f1824501d2 0x116640787ac8583 0x9b416085c5075a)) (q (w 0x22c0db846903c6 0x183441187ad03f6 0x8d40e241b78476 0xdd41a54235881a) (w 0x12fe1d883528583 0x223a2a6c823082a 0xdbc00682650256 0x16cc01580610166))) (q (q (w 0x5840e281c10316 0x9c419c852c801b 0x186c30e84230532 0x1d4c15d884d06ae) (w 0x18ac2d986270c46 0x6dc045800f048e 0x91c00681c90042 0x15340b081b70116)) (q (w 0x64a006c82310f6 0x21ec41181d903f6 0xce6138861a8257 0xdbe02785b1056e) (w 0x14b426d812b038e 0x208c00783570846 0x6dc31586230392 0x22c442802f0c4e)))) (q (q (q (w 0x4ae00681610a9a 0x67c2d980b304c9 0x4ac0e281c10fd6 0x208c12381fb001a) (w 0xcfa006c16110f6 0x1a5c095c2b307aa 0x135434486c10a0e 0x190c14c8271050a)) (q (w 0x157435f86670cca 0x8400782450d0e 0x19b443386628567 0xcfe2b186390c92) (w 0x5840598093037d 0x99c13688230826 0x7ec006846710f6 0x159a049c2470b66))) (q (q (w 0x1cd431e864d10ce 0xacc17884f50d12 0x22c00780c901de 0xace010887b036e) (w 0x9ac178c13f1119 0xcfc159862287ab 0xbc1ea80c901de 0x24c0e488850056)) (q (w 0x342338413082e 0x208c00781610042 0x362a6887b0116 0xada049c08b0c4d) (w 0xace13883570612 0x16c430d862b0c46 0xc26411800f009e 0x41c11886a707c1)))))) (q (q (q (q (q (w 0x7240ef83090f5e 0x7ec136826b0eb6 0x153443d81b71046 0xecc234847308de) (w 0x1552184c093001a 0x15dc31586210d46 0x15340db86230c36 0x3bc06480930766)) (q (w 0xc240e480ed01d2 0x99a184c00d10f6 0x21ec0fd8309101e 0x16cc00683ad08d2) (w 0x3ec2a5400d848e 0xc2614a82990b72 0x75e25984c103ad 0x1a5c0cb819b0675))) (q (q (w 0xd0431584f50d12 0x3408481b7001e 0x188c27885030426 0x208c0068111070e) (w 0xee409c81170c5a 0x9b42408265077e 0x45e27b849f10f6 0x4e633983570d09)) (q (w 0xd5c20e87290b41 0x6dc08b81390c56 0x84c240800d0222 0x208c43d826d04ca) (w 0xe0a08bc4f30a7a 0xfc41f985a10a3e 0xd7c1ae813906ae 0x45c31584230842)))) (q (q (q (w 0x13cc27a853d0d12 0x3408881b7001e 0x9b413282130902 0x2ea08bc82310f6) (w 0xc6c0cbc2f505da 0x122c232800f022e 0x21ec136846b0902 0x66e1178106822f)) (q (w 0x45c310422b8456 0x994245822b0c4e 0x42c43d808b04da 0x15da08bc823001a) (w 0x189c311862b1076 0x9aa117c0c5109a 0x8be117846b111e 0xcd2176c30d0c41))) (q (q (w 0x122c15182db85b6 0xbb4062802b0c42 0x6d415d87c7045e 0x8be0e481db03b2) (w 0x21ec0db808b022e 0x208c00681110216 0xa5405f4117910a 0x122c310862705db)) (q (w 0x221408b822f04da 0x42c43d81b70116 0x45e411800d0222 0x157414c87530c65) (w 0x45c43d80ed01de 0xa6c3a98556845f 0x21ec076822f052a 0xa3c0f4422f822e))))) (q (q (q (q (w 0xa4c11786630ac6 0x21ec07680ef0116 0xfb43f8408b822e 0xcee0078215045f) (w 0x27a19fc8731045 0x188c27885030672 0x444084800f0646 0x18ac310809f9046)) (q (w 0x3406481b7067e 0x3bc3a980930116 0x91c2d9811710f6 0x302006c2450b92) (w 0x9401c408b80c2 0x120407187808127 0x6de12a845c822f 0x1fca122c11d00f5))) (q (q (w 0xa6405f433f81c6 0x183205fc7fb0aaa 0x3411d80bf02e6 0xa6431940bf8ff6) (w 0x2fc2d943418aba 0x6840e140bf848e 0x1d2a123c40d0862 0xec43b5435f882a)) (q (w 0x7121dcc4150707 0xfec0b643d5829e 0x53c0e0416d8316 0x1076264851a87e3) (w 0x199433483bf07da 0x90c00786870e0a 0x105405f800d02c6 0x12ce411840d0826)))) (q (q (q (w 0x157c337833b0b41 0x208c209841506ae 0xa961da82a48677 0x85428f83ef0fdd) (w 0x1a0c2d3835b06b2 0x117409c833b0ce2 0x127c1df83bd070a 0x58c007832309ee)) (q (w 0x119c23680bf001a 0x208c2068413082a 0x18cc138812a8983 0x140c344841f051e) (w 0xefc28b851b09b6 0x1c1432f86650c86 0x96415284c10d0e 0x58c121800f0192))) (q (q (w 0x104c20a8885017e 0x5cc4118417081a 0x1c8a095c7fb001a 0x6f623a80c5037a) (w 0x65e2368475032d 0x1a0c1f7835b0fd9 0x4e419d84510ce2 0x127c29e83bf077a)) (q (w 0x65c18d84f709e6 0x9a4109822d0966 0x2fc0b1800f0256 0x208c2068413082a) (w 0x1fec0068173032a 0x4ae4428467067e 0x65e33783570d05 0xbf433583570cf1))))))))) (q (q (q (q (q (q (q (q (w 0xef409c83850e8e 0x2fc0068163077e 0x90e411840d082a 0xbc0aa836f037d) (w 0x1fec0068823001e 0x6f41cf82fc851f 0xa3c31141bd81de 0x90c28b84db037a)) (q (w 0x3bc134822d033e 0xed43fd81fb0256 0x208c20a8467110a 0x1b4c11d860d020a) (w 0x32095c00d0ff6 0x18320dec7fb0da6 0x1a32095c23b0256 0x2fc0068163001e))) (q (q (w 0x3c20e83be8487 0xa3e05f800d02c6 0x4ac1f582430c45 0x10343158823082a) (w 0xd5c34d412b9046 0x58c00786230c56 0x103420a80bf001a 0x4ae411812b0392)) (q (w 0x340b1800f0d35 0x78c3154243817e 0xa96411823b0c1a 0xcca17ec3870fa1) (w 0xbbc3108235015a 0x29c17a830107d6 0xa8c29e82150e8a 0x18941c387470a32)))) (q (q (q (w 0x1d4c3c284450c5a 0x2fc1da81630dd2 0xcfc2cb831102e6 0xa943158487020e) (w 0x5ac095888502de 0x208c00687fb10f6 0x9a405681c4814f 0x11bc261815705e6)) (q (w 0xc443158487014e 0xa9409588851046 0x29e00687fb10f6 0x85630e85b11065) (w 0x91e1af8371048d 0x188418680ef0665 0x13c27782f505f2 0x21410a82ab048e))) (q (q (w 0x5b419f86290b2e 0x1d4c083861f0546 0x208c007862b090e 0xa940958885076a) (w 0x21ec0b7816b02e6 0x216053800d0ff6 0x199432882b50c85 0x188406a809e814f)) (q (w 0x85435585550b2e 0xcfc0e281550ea6 0x2fc41181bd03b2 0x5cc042812b110a) (w 0x31204fc7fb001a 0x97c13181c502aa 0x34411809f08d6 0x27e09588850ff6))))) (q (q (q (q (w 0x1fec00683d51045 0x444309416d8256 0x90c0ce8357038e 0x7240ed812303f2) (w 0x208c11d809f02da 0x106c09587fb001a 0x53c006409f810a 0xfb4327416d8ff6)) (q (w 0x1c7c31441bd8c96 0x856042828f03f3 0x2d419186e9014d 0x120413480c901de) (w 0x3c0c5819f042a 0x221404f8067009e 0x1ac428b84db10f6 0x340b183bf0a42))) (q (q (w 0x90c0e481c1017e 0x4ac0b68823010a 0x21ec0b7816b020e 0x190a10ac00d0ff6) (w 0xc8c319865f0f4a 0x9a211dc0c901de 0xec41d9823b0986 0x136c358821508d2)) (q (w 0x90c28b85210392 0x340b1800f077e 0x13c04280bf0ff6 0x2214411809f00ce) (w 0xec4311400f90f6 0x21400783570ff6 0x3c1ab8622813f 0x5b404f82c1010a)))) (q (q (q (w 0x21420d887b02de 0x1fec00683b50256 0x21613c837e801f 0x189a04fc4370d75) (w 0x343fd887b02ea 0x4b4446400d801e 0x2fe0fe81be801f 0x12c2095c2d30d21)) (q (w 0x2082055c0ab04f2 0x5d4136826b05e2 0x4b42fb416d8912 0x1b9210ac00d111a) (w 0x17da11dc215027e 0x12bc3104243801a 0xa4c07c807f05f6 0x1c9c1b980690c3e))) (q (q (w 0xdb41b481c1082e 0x4c40fe862d0b2e 0x42c01084c50406 0x87411081070dfe) (w 0x1b9411d82430d4a 0x13c0648489042a 0x16cc0b68175074e 0x5b62d9824b0bc6)) (q (w 0x3f210ac2970d25 0xfa11dc29f053a 0x87c431403f805a 0x91c08581be848f) (w 0x4b444686e503fa 0x5b6121882502da 0x97e244817910bd 0x16cc131c24d0b91)))))) (q (q (q (q (q (w 0x16ca0b6c16d051f 0x414099429d849a 0xa9603f8816853f 0x1cf2177c303034d) (w 0x63c1f142f182fa 0x170412685dc8637 0xcee20087c28667 0xdbe0c7841307c5)) (q (w 0xdce16983010d21 0x1f9a1bfc29f07c9 0x40c08e81270f56 0x1e7c08e87aa873f) (w 0xdbe221836e877b 0x7e431543d583c6 0xf8e418888c83f3 0xfbe20a81110581))) (q (q (w 0x19f220ec16b0f89 0x16ea222c68107da 0xbac2f644af843a 0x1634125859085d7) (w 0x16dc12585e88963 0x13060b782668967 0x92c2a744c383de 0x1adc2de83090532)) (q (w 0xc2634f816d02b2 0x342262c3b30dd5 0x16f414a830901f6 0x1a7c0b681590d6e) (w 0x132609780348613 0x12763a2849d0e8d 0x13be0bb817b0069 0x1d1a281c1ad063d)))) (q (q (q (w 0x121c261450789f2 0x146621e845c8987 0xab4246451b8802 0x2461818090855b) (w 0x1462181c2cd0569 0x1536200854b8736 0x4c42a5458d834a 0xb5416b80688b1f)) (q (w 0x63c0c4840285ab 0xbec27387d285af 0x51c28d45918556 0xaac27f45b78a9a) (w 0xc0e26d830289ff 0x70c0e2810f0069 0x43c1a945b9882a 0x17061b687e68b77))) (q (q (w 0x7bc1b584030ee5 0x7b407c826c8807 0x11b43eb41ed8916 0x89410845cb88de) (w 0x1f3c3b14225887a 0x10fc25c45cd8886 0x68c08f81068ba3 0x184e23a81c70386)) (q (w 0x99a325c1e307c9 0x41a343c47d02fa 0x11f4133468d8732 0xf140ee881e8d27) (w 0x9e435c831c878b 0x186c14b869b8052 0xb1c196828d0c42 0x10cc312861f078e))))) (q (q (q (q (w 0x10e421d82f50862 0x1174231847108da 0x41c2e48555078a 0x11f413480c908fa) (w 0x5e40bf86870dca 0xffc083417f8d26 0x5e4343817f078b 0xf14218417f8d26)) (q (w 0x5e40bf84730782 0x5fe23e86870d26 0x10c21e0c22d08ad 0x1a6a1e2c40707f2) (w 0x17f42a885f905f2 0xf1e30185930bfe 0x1a1e00682490bbd 0x5fc349c2230485))) (q (q (w 0x7bc0f5868c82ff 0x6dc1e5469b82fe 0x11cc21384250d36 0x6de0bf847d08da) (w 0x5fc0f781eb08ad 0x187427f861a884b 0x1d5c311861f066e 0xbd43128629057a)) (q (w 0x11fc23184710872 0x10a41b3842d08ba 0x109e2ba847d06aa 0x118c237832b0791) (w 0xcae23e842f08ba 0x11541e5825d0661 0xcc623e847108de 0xc9e1e4832708f1)))) (q (q (q (w 0x11dc12e83c30669 0x9ac19783d08787 0xcc43ce83270786 0x1094213832b0856) (w 0x1a340db817f08fa 0xc9e0bf81ef03d6 0x7be0f581ef020d 0x88c28c432b82fe)) (q (w 0xb2c02e80a0865f 0xaf40c283370c3a 0x187c31486210bc6 0x61631186250aee) (w 0xb2c15a86c50639 0x6142fb431d80ba 0xcbc23884390876 0x10a41b3842d0f86))) (q (q (w 0x7c40f1847d0796 0x5e419381b702fe 0x1a6c19582310aea 0x6de0718304830b) (w 0xa820c2c7bb0309 0x14cc193830501e6 0x10a41e883cb074a 0x11f40bf82310a32)) (q (w 0x7c634d832b02f2 0x7c40b6808f0321 0x15d40bf81e3087a 0x7c634d832b0462) (w 0x15ea150c0290c75 0x4da02ac05f00aa 0x11f422e84290eca 0xcac118817902fe))))))) (q (q (q (q (q (q (w 0x7c40c2814b0d36 0x17c21c813680bf 0x17e0c2814b03e2 0x118c23784290795) (w 0x5e4118805f08c2 0x11f40bf869b0656 0x188417c861e80bf 0x3542aa41378b2e)) (q (w 0x34c2a3417f8b2e 0x15c2fd418581aa 0x179a0f8c5730b5e 0x15602a857100ae) (w 0xbe62f688470bc9 0x17fa193c6870b91 0x8b4134432b801a 0x17e414b83c6865f))) (q (q (w 0x164c2a880d50632 0xcc6209878c81ab 0x192a1b3c0ed04d5 0x78c0e043c383b2) (w 0xf2612085b2878f 0x19aa212c3eb0f61 0xa14141827104f2 0x10a60bb826a884f)) (q (w 0x30a215c2710509 0x702216c30d01de 0x34c289442f806a 0x115603e80c68877) (w 0x1b9222bc17504d5 0x1b3a231c19f033a 0x10dc40344ff81d2 0x15ee02a85b48aeb)))) (q (q (q (w 0x1b222d7c0290c5d 0x179e35485b58342 0x1172144c28902c1 0xf72325c1a50346) (w 0x1f241e24687866e 0x7761b881dc8d1b 0x1a6e0cf81a30381 0x1faa25cc4370971)) (q (w 0xb24315469f8216 0x1a9e01a83f08d47 0x18f2355c18f0c51 0xc7c19082c9052e) (w 0x84409f82388d6f 0x1ae609885c88473 0x18a235dc1310585 0xa6c34043e987d2))) (q (q (w 0x1b3e17b84508d7f 0xf6a30ac1310c29 0x53c1a94425884a 0xc7c16485668dd3) (w 0x21a43ec46b78d6e 0x21843ec46eb8b4e 0x1adc37583010d0a 0x155c14a85628d6f)) (q (w 0x1b5c01a41e983d2 0x1c1623586d68dd7 0x19fa38fc4af020d 0xc8418f829b0592) (w 0xc040d687cc8e47 0x704085871e8e4f 0x1ca623a83528e3f 0xc8c17b82970c61))))) (q (q (q (q (w 0x1742b6472b863e 0x5822b6c2b100aa 0x11820b8c1710216 0x4bc0834461860a) (w 0x1cd60a0851a8e5f 0x11ac1088107031e 0x1d16113873d88e2 0x1d123a5c23f0c19)) (q (w 0x13e434747458202 0x1f7c36544f98d96 0xbdc32b468f852a 0xbdc2ad47578d02) (w 0x43c3f547638ad2 0x11d423887668ecb 0x1e060a081068ee7 0x1d623c2c2ab0c51))) (q (q (w 0xbdc31647598726 0x7e0a0801e8f1b 0x146a3cfc0350eb9 0xd4c37e47a58f02) (w 0x1eee0d081068f5f 0x21a3e1c195020d 0x10c043c4930956 0x12ae23b87288927)) (q (w 0x70a338c4830ce1 0xfac1cb472983fa 0xf2c0a487088f8b 0x19ec17b86548293) (w 0x1f1e08981c48797 0x141613883370a09 0x41a1fdc3fb0861 0x88c2a687c982fa)))) (q (q (q (w 0x1f5e0a381328f9f 0x1bd21ccc39908c1 0x602230c46b043a 0x71237ac103020a) (w 0x9b429587d9823a 0x11d423580e900c2 0x14cc3e447df83c2 0x11ac074846104da)) (q (w 0x1c1401a446183c2 0x9b427781c28fdb 0x11ac07480610fbe 0xc9a3efc1e108ea) (w 0x1fc626680e90b7a 0x67c3f9c11d020d 0x9b40e181c50286 0x1714074806104d2))) (q (q (w 0x67e0ed847508d6 0x11860cf846102d9 0x11842e487df0539 0x67e05287f1033e) (w 0x9b413481430d69 0x1ad60bb810688c3 0x11723efc7f10149 0x11c423583930f76)) (q (w 0x11763fb826a8727 0x41a214c21f0851 0xb4c31e47bb83be 0xb4c2a347f18af2) (w 0xc843f882970ace 0x4f41b347f1863e 0x1dcc2db826a86cf 0x1cf639e812f0162)))))) (q (q (q (q (q (w 0x8c4238846b0731 0x1c2e071870a8733 0x1a423b9c46b0462 0x182435080d50f8a) (w 0x11c423583190bfa 0x1dcc1cc873d001a 0x67c0e481e310fe 0xc4c18883190296)) (q (w 0x11ac1188367062a 0x41c23582310daa 0x17c43f80d48733 0x70c37a81890726) (w 0x45c13480b501da 0x4140ec822d10ee 0x11d4235800d0732 0xc4418c814b033e))) (q (q (w 0x1f6206ac3150626 0x11ac1348267016a 0x1dfa1c9c1df08ea 0x18021ccc46b01da) (w 0xb2c37882710b76 0x17e42fd85730052 0xe4c1cc82230aa2 0x11d400680d503be)) (q (w 0xc4c0a5819f08ee 0x3642aa40d5862a 0x1ad40a5819f0aee 0x324119826b03b2) (w 0x1522119c46b01aa 0x6160c2856b01b2 0x15dc2ddc0d30b2d 0x52c0cf82330d6b)))) (q (q (q (w 0x324235846101aa 0xe640c2423381aa 0x35411981df022e 0xa74306814b033e) (w 0x162c169868481ab 0x118618085a68467 0xc8c18f82f710c1 0x1fc417b82328dab)) (q (w 0x162c165864e8467 0x118623086848e7b 0xc6a119c2330da9 0x77c1cf431b83c6) (w 0x1b560fe81c0873f 0x78c134833f0335 0x1aca0cdc0e308d6 0x1b9c33c433f83be))) (q (q (w 0x19e2359c5670cfe 0x1ce2192c67f064a 0x84c22883eb05b2 0x18c4014855a8dcf) (w 0x2d438285b88ab7 0x78c12382688ee7 0x7643fb477f88d6 0x1f6611086b48f8b)) (q (w 0x154408480290299 0x2d40768163038a 0x78c23582690f5a 0x1b9c18a85f908ea) (w 0x13f427984a10a7a 0x15cc2fd82cb063e 0x340a5819f0c16 0xc640cd80bb0626))))) (q (q (q (q (w 0x1f1a0a6c29d0622 0x78c3bf80b50ee6 0x34c0a644a188ea 0x66c25085730b26) (w 0xa74006814b033e 0x2d43f681c2829b 0x66e23a846b04d2 0x1eba250c46b0e15)) (q (w 0x2c41088141035e 0x11c4235853302f2 0x18ea0bcc47708ea 0x18bc2cc86310332) (w 0x195c0d686588b33 0x167632d859d0cba 0x155c31c883b0c69 0x19322abc5790c7a))) (q (q (w 0x109a31cc5670ce2 0x1a442fa81bd0052 0xb042ce85570c72 0x84409781af031e) (w 0x7a43e2826b0162 0xc7c27886ed02f2 0x41c1b384a10176 0x11ac0cd81c903b2)) (q (w 0xc4423b847508e2 0x67c0a6887f062a 0xa7418983190296 0x53612182470486) (w 0x222c1b384a10309 0x17dc3ec846b0336 0x340a5819f029a 0xd44300414d853a)))) (q (q (q (w 0x1bc408e812704e2 0x38c06c802904da 0x17ec11b85510596 0xa7400685730bf2) (w 0x1ca2014c1010206 0xc4c18a8029016a 0xe4c235847508ee 0xa740a681df0732)) (q (w 0x1b520bcc14b033e 0xa40bc826d023a 0x5340ef83930732 0x11ac14e8313062a) (w 0x52c0cf847708ea 0xbfa014c0d50c1a 0x12c05140d585b2 0x28e0bb82648097))) (q (q (w 0x1f520a6c3a50521 0x79432b4177890e 0x112c17b87630796 0x66e221879482f3) (w 0x1efa0cfc4890f6d 0x1d720d7c4150752 0x105441341e589de 0x67e21f819e8523)) (q (w 0x1d8c32e88390e55 0x1afa119c7f10466 0xc8c18f876302f2 0xd46232879482f3) (w 0x104c1e143998826 0x104c18d81c2874b 0x182218dc18f0886 0x10543b243c3801a)))))))) (q (q (q (q (q (q (q (w 0x97c3cf43cb8206 0x1224402443f83c6 0xa7c1a387e68943 0x121c0d781e308f2) (w 0x155e36b810689df 0x1f9a32cc4690f51 0x78c3ae818906e2 0x158c2fa86968ce3)) (q (w 0x142a298c5670a62 0x99c081810f00f6 0x158e0ef848902fa 0x12240ef81030b81) (w 0x8440be80348b83 0xa5c42046bf84ce 0x8c41cb46e789e2 0xfe435443978902))) (q (q (w 0x181441d85508de3 0x99a385c6090c02 0x1ca60e0875d023a 0xe5a395c4390f65) (w 0x17f21cbc4390802 0x5ec0f244398d42 0x71408e803483cb 0x1c22350c6a50386)) (q (w 0x4040be876586d2 0x170421f47738912 0x51e0a38180887f 0x1eb22e0c6a30c39) (w 0x1faa351c6f50352 0x1d723bfc40d0d92 0xe1c2d441938326 0x1e7e08781068b53)))) (q (q (q (w 0xdfa3d7c1650fc1 0x6bc20a8443031e 0x43c093834a86ff 0xc04092434b882a) (w 0x189c31485970c4a 0x87c05141258c5a 0x66e209819a8147 0x21a23d9c13f0f59)) (q (w 0x16923dbc8610602 0x191a3e2c5490536 0x1a8c21847c7910e 0x1ebc34047d58fce) (w 0x1ebe34081390ad2 0x1682385c70b0ae5 0x15ac2d285a70eea 0x164c1f683728b4f))) (q (q (w 0x15cc30586070c12 0xdce0068837001a 0xf1c363c2d90d8d 0x19c03081e304be) (w 0x67c14f831b07ca 0x12242098443031e 0x10fc2e5850a80cf 0x137c30f419f881a)) (q (w 0x97e02786290b62 0x1562150c2a10ac9 0x156c15084df0b5e 0xc6e43f825e8543) (w 0x38c05d80e9033e 0x19c064850b0892 0xc6412880290486 0x12842dc829d0296))))) (q (q (q (q (w 0x7e4095443f8486 0x724095c5770c56 0x67c064843f03f3 0x2ec0a5806701d2) (w 0x944014850b0892 0xa7407183190486 0x142e41f829c887f 0x10fe14e883f087d)) (q (w 0xa7412180ad1095 0x1efa2adc2510052 0x5431845af8742 0x9c431b863b0af2) (w 0x1e63c582b700f2 0x191c320882d0c5d 0xa8403c85590b36 0x13c429184e509b6))) (q (q (w 0xc2c30d4079863e 0xf1e20683c68543 0x15da1e2c47b0789 0x6ac2b6457980c2) (w 0x12d600684b48adb 0x217a127c00d049d 0x4141cb45cb890e 0x100e0818402872f)) (q (w 0x1a322e6c1890b99 0x4143a2462f88f6 0xf8e14e83e28c63 0x85219dc1050675) (w 0x4fc30940d981b2 0x101e20386f0842b 0xe7a309c1e30fcd 0x3436e439f890e)))) (q (q (q (w 0x5600680148c6f 0x1732201c4870805 0x11f419d45cd8826 0x101e23d84068677) (w 0x184a257c1d9095d 0x10341cf4613890e 0x14cc2b1888a873f 0x18ee18c814b00ce)) (q (w 0x18ec320c86304d1 0xa7403385630912 0x944014814b0632 0x10fe121843f0a66) (w 0x156c38a80bb00f1 0x12240fd81ab0b5e 0x3b407180c9087e 0x90c033819f10fe))) (q (q (w 0xc640a582510052 0x1e6027829d01d2 0x1554315822f0c59 0x84c0fdc6290b2e) (w 0x1e40dd8211045f 0x67c43f80ed01c6 0x52c128802900ce 0xa7405680e90632)) (q (w 0x2ec12f40798486 0x38c06480790892 0x90c033819f10fe 0xc640a582510052) (w 0x4aa03cc29d01d2 0x122435f412b8176 0x18e431e41bb8942 0xc8c3db831e8943)))))) (q (q (q (q (q (w 0x26e023809a8ab7 0x38c076822f0375 0x90c033819f10fe 0xc640a582510052) (w 0x6fa0ddc29d01d2 0x99c0be82090226 0x6ec0a58079087e 0x38c11782430912)) (q (w 0x19c0cf887f01da 0xc640a582510052 0x6ee121829d01d2 0x133c21384830ca5) (w 0xd541e8829305e6 0x108421181bd0bea 0x13d437686890942 0x4cc2ad814109e2))) (q (q (w 0x840d985af0e2a 0x10fc24480c70422 0x21fc07680e30192 0xa41218067033e) (w 0x3a418c814b04a2 0x9740e48079053a 0x4aa0d9c1bb04ae 0x7240d9822f811e)) (q (w 0x67c07180c90376 0x944014824300ce 0xa7407483190296 0x99c0be81128367) (w 0x12240e281c30402 0x112405d81f908da 0x67c21f80790366 0x944014824300ce)))) (q (q (q (w 0x38c064814b0632 0x19e285829d01d2 0x9a4136821d0f91 0x14cc44685330912) (w 0x1eaa033c24300ce 0x110c108821f0d8e 0x96c10e83e5031e 0x3a40e180ad0422)) (q (w 0xe940c784430826 0x10ba03cc443031e 0x44e206840309de 0x15e430882cb04bd) (w 0x48436a87ac833f 0x1b5c0898671073e 0x3b420684870faa 0xa74121806700f2))) (q (q (w 0x52c18c82510052 0x18b4393862a8227 0x18a431385970aaa 0x3a443f80ed01c6) (w 0x90c03380790226 0x1112089c319053a 0x1acc22884530b52 0x159c14d83248367)) (q (w 0x7e614d85308377 0x1d1c1df83570cd5 0x19d20ddc1bb03f2 0x1614324866d002a) (w 0x58c0dd82018cfa 0x1a240d9821304ce 0x1394291849f0a7a 0x13cc27a859d09b6))))) (q (q (q (q (w 0xc7c3d784f109ee 0x6ce18c80bb10fe 0xe7c090807b0f59 0x6cc3ea86710206) (w 0x3b407180c90356 0xa74033807901d2 0x11b4232814b0632 0x90c0898449088e)) (q (w 0x8743cf807a8367 0xd2c357425b843e 0x1194076825b04ce 0x6cc18c807908de) (w 0xa7408980670486 0xc6409541138296 0x72407180c905e6 0x90c03c81e301d2))) (q (q (w 0x9440148319053a 0x6b42b341b38226 0x6ec0b285a70aca 0x1a2427b849f03f2) (w 0x21fc10087af09ea 0x148c27284db0632 0x1c9c33b416589e2 0x19d433c85a30cf6)) (q (w 0xa442cc82e50ac2 0x13c42ce84e502ca 0x1f404780bb02f2 0x6cc18c887f0356) (w 0x3a407680e30192 0xa74121806700f2 0x72418c82510052 0x59608981e304c2)))) (q (q (q (w 0x59411784c90421 0x77c0e480e30192 0x44c0f180e904ae 0xc6414e824300f2) (w 0x594224812a82cb 0x1e408981c903c6 0xc6406480e301d2 0xc6a03cc243053a)) (q (w 0x2ec089c0c100c2 0x18aa0b2c3190257 0x5e4279853d024a 0xb2430e417980ce) (w 0x5e62e08178835b 0x6ce11087a704c9 0x6cc247817f02f1 0xa7412880290296))) (q (q (w 0x9120bcc0790486 0x9a4136852b043a 0x1e0c13641bb88ca 0x7e620684870faa) (w 0x90c0a581bb02f2 0x44a0bcc07900ce 0x205c31441138632 0x1f436d862b0c3a)) (q (w 0x15e2089c1130377 0x139a100c0c10b76 0x187431481250556 0x80403e86db0c56) (w 0x6cc24780bb0226 0x80409541b38632 0x112413482070442 0x4ae18c81b308ca))))))) (q (q (q (q (q (q (w 0x6ce10e839f020d 0x4ac243817704da 0xa40a581790146 0x19c121829d04a2) (w 0x6ec0b2412b80f2 0xa40b2c3190176 0x1e4121829d04a2 0x88432c826882f3)) (q (w 0x5fc0fc81788377 0x123c03381bb0296 0x90c03c812b088e 0x5e61288029053a) (w 0x16e434486970c45 0x34c171857909d2 0x165c16483ed0556 0x189c30e862d0c52))) (q (q (w 0x80403e86db0c56 0x5fe18c80bb0226 0x1ed4136839f0ce1 0x28c0bf840d090e) (w 0x111c0dd848f02f2 0x944014814b0256 0x1e40338243053a 0x592095c2430ed2)) (q (w 0x5140c04165830a 0x30402581b110ca 0x7640ef80890442 0x52c0b2814583c2) (w 0x4ac0f081e300ce 0xa741218079109e 0x44a033c2510052 0x213c18c80bb0d6a)))) (q (q (q (w 0x6c401d88648227 0x88406180c10096 0xa403381130112 0x1e4121829d04a2) (w 0x4ac0f081e303b2 0x16ac0d880c08053 0xf54014403b8112 0xa628582430256)) (q (w 0x155431585530c4d 0x5f4025c3850aee 0x4f40c480350a36 0x10f424082230422) (w 0x3a40b180ed0052 0x1f5c28d4067853a 0x1e61118481053e 0x58c37a804b0a35))) (q (q (w 0x4bc35084730eb2 0x52c03380ad00f2 0x3a407684810446 0x12e01486a5053a) (w 0x1b5c083812701a9 0x1bd424086a501d2 0x52c352804b00be 0xa7407680290632)) (q (w 0x187440c86288097 0x1f418c86db026e 0x7640f187a480cf 0x1204111804b03be) (w 0x764397404b8052 0x9ac0bb807903be 0x52c111804b04d2 0x1542025c0290902))))) (q (q (q (q (w 0x1f8203cc6050fa2 0x148c00a40d586ae 0x1df427884db09ca 0x18242b985fd0872) (w 0x180c2fd86010c0e 0x5618c887f001a 0x90a095c3370c45 0x1bd443b404b8096)) (q (w 0x1faa09ec481045a 0x1d9a0b2c2310fe6 0xd3a0bcc413086e 0x5e4121417d824e) (w 0x21d2025c0290096 0x764197417982f6 0x20fc025417f8902 0xe1c330404b853a))) (q (q (w 0x6ee02586208303 0x3bc31041f981de 0x107c19e83d68403 0x136c29186890fc6) (w 0x81e155853b0a82 0x5043e781df0d49 0x1204111851b0f02 0x69a117c29f045b)) (q (w 0x84409981410122 0x24621b8223031e 0xdea0a0c1f90539 0xe1c1dd85170e06) (w 0x9160ec885a83f3 0x14f42d181870ca9 0xfb434b852f03f2 0xbec10387d2830f)))) (q (q (q (w 0xfb40c385a50cae 0xa641468634830f 0x194c17d849d0526 0x157c2d0866d0cd6) (w 0x7e42c14187830e 0x61c16685810b0a 0x11cc3d484730c56 0x58c31482130daa)) (q (w 0x88408e862d109e 0x52c134826d0a56 0x61e0a081bb0916 0x187c16682fb0551) (w 0x84c2bb85970c56 0x7e4357826a83f3 0x7240dd848b109e 0x5040c3814503be))) (q (q (w 0x187431686290296 0x136245804c828b 0x9b4295810f02f9 0xa8a0bec48b082a) (w 0x77c1ba82db0f96 0x1340a2841502fa 0x5040dd848b0296 0x15cc18185fc809b)) (q (w 0x5163e9800d0a76 0x1902026c04d0485 0xd9a0bec48b0146 0x222c0be4187843e) (w 0x1340c3814102f2 0x13612181bb0916 0x14cc245888b0c81 0x134121848b067e)))))) (q (q (w 0x13614e81410376 0x6ca0bec48b0375 0x49c30941438286 0x90a093c40d0206) (w 0x50413681770286 0x136026848703c6 0x120413482230bed 0xad41388652830f)) (w 0x340c341b3856e 0xc3c141009a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(5,5679292589441038684265956960772106),(6,59),(7,869297544836341935),(10,2765621836833561108707232301728878207447777312),(11,15717511525130361974661126),(12,703177750965524787600633831443),(14,6899870505322054598798),(15,15906078861),(20,1135013221251162159),(26,842273747646120104),(29,5071152104627931026784840200741021),(31,62871780364736984255660168),(32,136356019740851),(37,106115153797167),(38,76171255859770091403403311),(42,963870386016215063),(47,139104932995265),(49,105565331259408),(50,1117015867790123191),(51,40213568967682161182469587845172101152),(60,4868238862096329502953720594694176),(61,75869024256231153060970662),(66,1630361895557619791),(67,17530531315172179787726854),(69,8191178615430451511449),(72,42041764571655599420692695206493143196),(73,673463562802440916150167601159),(76,16980582643),(77,703177749821795129833250037772),(79,1139545961963888818),(80,34760233285634986286137366),(81,7121285486748886106257),(82,1573038),(83,846824135148410040490903928854),(85,2170443156859309796560849382588430),(93,1135030266030686301),(95,6973711534159880831126),(104,123157517418592),(106,299615645461932316529529192465),(108,36573843403002462444134417),(115,8191070525190499868814),(127,222104838832168),(137,2810231495336494184109832844577281637547704417),(139,1139516820946149533),(146,940910601112829854800663224417),(147,76171514204247570341306537),(149,126451555590243),(155,123159933321309),(156,9298276032309361516649),(158,76473413397076021429518480),(160,106115154321455),(161,76171513983568989845381297),(162,36225235789696792086576187690654859286),(163,8855504605810728960144),(164,633901471333153051284107403440),(166,132506051010702),(172,131953610440816),(175,1071984816164249742),(178,42041825438681779450134678774291529905),(182,16174817438),(184,8781474434036165386382),(187,1121502422705299616),(188,9445602261084029583505),(190,141300197679151),(191,1139516820879220896),(192,8634085101539662078048),(194,702645114417979425),(195,73148203404930227589537839),(200,75566792796825545541599386),(201,4990071994997422693743621322424488),(203,9150675058121249792105),(204,284755528844466903997535723546),(205,1135043461848195255),(207,40213568890921416081548742515145539616),(211,1139540462862344379),(214,117655865139289),(215,9445791438660215201975),(217,846820508149126327687409426454),(219,8265136760399248760991),(221,123158255820847),(222,9298249001915302977622),(230,74961665682618988334882871),(234,693282995252667918627511648273),(235,19344916285881439817629720),(237,1515673),(238,76473745650164369345388712),(242,4990042273253952906669851095187601),(244,1080977169931051089),(246,1013416030842986649),(247,136902151184556),(248,7896044219949998620695),(249,27808651527896491276943374),(251,1116994424628682904),(253,623996742129574537946630651964),(256,106113677910112),(263,123157517549664),(266,1004406633034825878),(274,1139513522210095258),(277,106115557032093),(278,626472622208496606211439255732),(279,626472622208496606211439255726),(281,7140032177226632345236223594078240),(282,633900564749477784462659281046),(284,623997344747949569275357003930),(285,72845492303137862524829848),(289,186),(290,9445602263283992535200),(291,106115557187752),(295,1751935443043467294),(303,4908882921255055660476691431227424),(305,1425439),(311,224306009833544),(318,128452353245149422426865676),(320,12322906976431257542726),(324,71939314456293443741540518),(327,1425566),(334,1294383),(335,15704957102),(336,15101321294),(338,2454456317570733495200561242562589),(342,14352084853336527945734),(345,299615645461891783585207615510),(346,12618090910408166268950),(349,14429921439),(352,74962477695186041887326374),(353,76171514199768713148104873),(362,1121520016837296279),(363,1135041808822624435),(370,12765628834750780792858),(373,1053966020077953130),(374,788217353548341329),(375,9335115474518849102011),(376,9445818439364976763049),(380,827014676003959742973000204302),(382,309519165923789311318398599185),(383,9445854489604351525047),(387,1135026963334570077),(388,100066161991759),(398,2332717292596215012942302222221337),(403,12483739822),(405,15033909344),(408,8965986915168185295014),(409,138550143336572),(412,113256610586695),(413,76473782579687914745594029),(416,8265069165717538734161),(417,58035339212007522440536214),(424,1157563659344330995),(431,1040432681274695830),(439,9298276039460415545527),(441,623996742129709652536212594744),(443,633901773896676373164606324908),(444,284758853980834210783664201807),(447,5192920855276994434369449425821870),(449,135255433863343),(457,8228117154968917844127),(458,8265118726757004017815),(459,9335169527061300125869),(460,1157563659344306359),(462,75565907353110007013163164),(476,15503646895),(477,13577348635934797389872),(478,73450729886136926427553966),(480,139101174472872),(481,16644522104),(482,1139547611231748280),(483,1121502422369714342),(484,1294401),(485,8929264565456276480169),(487,8892402627796627103920),(490,9298253493974487998647),(492,67103279014818020576133262),(495,999886538785611791),(497,869297544836341918),(498,76171551124786456609325234),(500,137455463710834),(503,74962256325246106606100648),(504,9076626847213796335791),(509,77380440041904089104580789),(513,9298280542513239957673),(514,9076626847213796335785),(515,76473745663680668939780263),(520,9445872510051651666135),(526,9445602263284059594925),(530,7505125453915941069381721880412210),(531,827014676888993628745944915982),(532,9445602263283321274513),(533,12322888959833724805134),(534,1013416029702013070),(538,9445827472955396571323),(540,8265123232005697019962),(541,37782916796574629366046745),(544,133605562736794),(546,9298249016208954138736),(551,1697925786780926012),(554,999886538518151195),(555,9445818439364976697504),(556,9187532497135517229232),(557,77380587633873826741059804),(558,9445602263833546916000),(560,9298275991627162722397),(561,1085473625216540847),(575,1139544861244612796),(582,213856219643910),(583,1126021967331680415),(584,216055242899462),(585,25087350714439489479065606),(586,213308745809960),(587,222652312666118),(588,224851335921670),(589,224853617901608),(591,3481969),(593,3481873),(594,3547409),(596,3547417),(597,15503974566),(598,3547421),(599,77378373740822466848481447),(600,100066162606108),(601,119858982535258),(602,1801475038944542750),(603,29319808829438021958082586),(604,9445872510051651666103),(605,284757342233196325944452268046),(606,2332742054721546701969483549163546),(607,135255433797798),(608,9445602263833815408809),(609,1121502422705234089),(610,9445859000901164458159),(611,284757342233196325944452268058),(613,3099395317538511470598),(614,12215238814),(615,9298248997517256466510),(616,309519165923762284772831928334),(619,3481935),(620,2974031),(621,3383639),(623,284755528881373903497283764246),(625,3514711),(626,3383643),(630,3514715),(636,34156139369260889183739936),(637,1153027619828400189),(639,9445602257235738878105),(640,1013412731167154318),(641,2535600816706752580000926425939997),(642,284758551601733291994249576486),(643,13023964328121953026096),(644,2941271),(647,202867143958602),(648,3948044635120968810570),(649,37782916796574629366071325),(650,2974039),(652,9445872510601272983739),(653,633901773822880387468403105972),(654,76473413397078220452782240),(655,37783101318056363772248104),(658,113811198697502),(665,1085473625619144864),(667,13577366650333239771216),(668,29319845736440270149992480),(670,3416445),(671,16577650808),(674,5192920853161189796093568453279913),(677,633901773675297426579960324268),(678,42540427928838440158665487058615042220),(683,9445602263284059635880),(694,711652309847171095),(695,9113475282316537806894),(698,139104933036275),(700,100615985487896),(701,7896026205551489368087),(710,348491185593051930024707860168156007309484),(711,633901773675297401291125678252),(712,309521584070549423609386082330),(718,58657297095320941465881648524662882392),(728,100615985487958),(730,348491019459837343300722167108724548067495),(731,42540427928838440158665487058615042225),(732,8523238036351483216022),(734,12550848672),(737,136349643120727),(738,12483674270),(739,12886425774),(741,9187347846252058771629),(742,1094477526070632602),(744,9445827471306397565111),(752,12886425782),(755,42540407648905925585199459272481988775),(762,9298248963432396005392),(778,864793945007579242),(780,851266649557827642),(791,76473745663680668939780273),(792,76473708680091388760924314),(795,579418203932035384258610339872),(805,9445872513899807842485),(835,13651108587333000773682),(836,3449209),(837,3088753),(839,34155991763780352463994912),(840,36574286124867380446691360),(841,16980123837),(842,36574286124865180886564896),(843,13872496542763753201752),(844,1008923974476701785),(845,1107989424464371878),(846,8855419025868775497821),(847,609139646203511338684223185065),(849,616568195125877223662843969680),(850,1139516821147680944),(851,609123023399700154339734945960),(852,633900564823282805945486737575),(853,102816619585650),(854,106115288629401),(856,3514721),(859,7140032177226189398194071995605024),(860,15772114990),(861,623997044324505272270751916201),(862,1715924790516842528),(864,3449175),(865,9150593984536427307062),(866,2892119),(868,42540407648905925585199459272481996967),(869,12987016787981905813536),(870,1139516820946280621),(871,14020088509750865256508),(872,1573022),(873,106114953126063),(874,9076649367411359146150),(875,1153027620029792429),(876,9335178507319298637978),(877,102815008776282),(879,1573046),(880,123158188703840),(881,932341340804694166),(882,1085473625686343855),(883,13023838208638473871374),(884,1108016365720445103),(885,77378373740823016738545832),(886,3383631),(887,2892111),(889,2842967),(890,1080963428250927248),(891,9445854489604351779000),(892,37783211944482009621430304),(893,9335160517662149714107),(894,633900262407333437754310000808),(895,8781519474430888452238),(896,1139545961830113502),(897,3383659),(898,1004408832326566061),(899,5192920853161189796119407714762927),(900,633901471333153051284107296940),(901,5030631862444568748933782104916024),(902,42540407646428534201753206248237793448),(903,34156139382768388658298897),(904,1126002723596443802),(905,1112491924714332314),(907,1094477526070509718),(908,1918659564040838266886),(909,3416435),(910,299616552599090951114170499154),(911,5192905983371726743078120447140012),(912,16577650802),(913,871584749912597875665628561425),(914,633901471332950362909375275164),(916,5192905994554511953457273428656302),(917,9445872511700717854942),(918,9298194954321929101383),(920,1589837195895308344),(921,2454451367624149555046293497446417),(922,633901773822880361080056873133),(923,9113511280876987007001),(924,1121530462130938039),(925,3481963),(926,9298122867041077305433),(927,113810124955694),(928,131953610571888),(929,77380587633871626241056955),(931,13577366650333239574576),(932,633901471628336989659062911192),(933,1572911),(934,77380440041889242476322985),(935,233653469536330),(936,1135039063265075407),(937,13892968607),(938,1085498367181308111),(939,9298239996914467348573),(940,1139543212849717435),(941,1153027619627073696),(942,74357424237336549335089320),(943,1139548159779520731),(944,12987016787981636993041),(945,9298140877039728304144),(946,5192920853161189796118857220718761),(947,1126035163081826487),(948,16308986039),(949,1108016365720494255),(950,34155733486843123370377230),(951,255044967790932805512935505942),(952,9445602263833815261337),(953,76171219038350535688724649),(954,299615645461932312132019552281),(955,9445827471305524863159),(956,29319845736440270149648410),(957,29319698112943136233275424),(959,42540407648904716585547808162939592884),(960,15906275496),(962,133047014580307),(963,1657439569421631592),(964,29319808793404826892607514),(965,29319845722928921511723030),(966,138544975421531),(967,37783212016548400826384464),(968,131957033582759),(969,29319845722928921377816598),(970,1135044561695850739),(971,36574286156395326617550880),(972,9445854489604351516841),(973,240188175867049786649616834577),(974,9335178530961349116092),(976,633900260636220797006386667672),(977,103367400792108542938767439),(978,633901773822880361080056873128),(979,15704924334),(980,1135039063466533051),(981,1094477526137757862),(982,1121502422705299632),(984,9445854497302811967577),(985,1121502422369697965),(988,9224493568418096439518),(989,869296445190471852),(990,633900564823282805945486737576),(991,9445840982105279676603),(992,9224466514930870706330),(993,11544100917),(994,8855139796093801996316),(995,8634085150470546735193),(998,12987016787981905403921),(1000,34156139337730741036646417),(1001,14020088512500852293692),(1005,3039575),(1006,693273019548548698589418889223),(1007,12215238809),(1008,34155991763778151360233489),(1010,27808651550416138681237526),(1012,633901471628318969759236808884),(1013,74357866968202067710476454),(1015,37783211944479808718897181),(1018,74357867166361550826356886),(1019,12081045672),(1020,9150693069228472983704),(1022,633901773896676364367439560860),(1023,106113677910032),(1024,122060488786013),(1025,139103120875674),(1029,1490991),(1030,12987070831177165439005),(1032,1523767),(1033,1523894),(1034,119859251167322),(1037,102816418226344),(1038,1425463),(1039,1491118),(1040,1490975),(1042,1491102),(1044,9445872482560169648304),(1045,32342344752912628822786065),(1046,32342344752912628822712334),(1047,9335169526511208620205),(1050,34156139337730740969537553),(1052,9150566928848098377817),(1054,122060220588191),(1055,14429905055),(1058,46524764892700989860755427303318700039),(1059,12322906976431257542670),(1060,12416614577),(1061,122060489056410),(1062,96217938911248),(1063,122060489056415),(1064,120410953179295),(1065,633900865099130607070356963482),(1066,137453651615898),(1067,120409073901722),(1068,100067236249616),(1070,5192923331761572848939166179123372),(1073,869298644482097320),(1077,1294391),(1078,34760011924705551143452694),(1079,1572919),(1080,9150422813659485626426),(1081,12282224726),(1083,9445602263833748349104),(1084,1117015863091470423),(1086,77378373745326066140283048),(1087,1117015867252736089),(1089,9298212923638247186507),(1093,869296445190406312),(1097,824257699600760999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1871527,get4 s1871527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1871527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c0fcc4810f49 0x5040c3817f03be 0x61c0ef83c1009a 0x88c0b24187809a) (w 0x10340f1817704da 0x134240817f030e 0xf54121404d8282 0x596026814104d2)) (q (w 0x5960b283990099 0x9542fb837f0779 0x340a5804d02ca 0x9b41ea85f682cb) (w 0x34026814102ca 0x136026841306a2 0x5040ef869304d1 0x11720b2c04d0902))) (q (q (w 0x5fe0bf84810446 0x50402681650bee 0x1da4121404d801a 0x5960b785c88283) (w 0x172408586d50fd5 0x1340b282670206 0x1a2c34b418783be 0x2cc03442078776)) (q (w 0x18ac16481fa84ab 0x3de07b86210c3a 0x7f411081bf04aa 0x172408586ff026a) (w 0x99c10984730202 0x77c026818702ca 0x9562278696826b 0x174c2b783ed070e)))) (q (q (q (w 0x175c2ed85d50bba 0x1a40df425b8bb2 0x98608581fd00d3 0x3d4077823704b6) (w 0x99c109813503da 0x6ac0c3841502ca 0x77c0808103009a 0x5960268164826b)) (q (w 0x7c42fe82f70289 0x17ec30c86070bfe 0xf0c1288213001a 0x3cc07180310ea2) (w 0x584098823701e2 0x40c2e4810b075a 0x5160ef82670202 0x51407a86b9046d))) (q (q (w 0x4d40808103009a 0x4d60ef816504ce 0x324056819f0c41 0x6fc10480c6828b) (w 0x9740a78151028a 0x5600a85fe828b 0x3240d5800d028a 0x38c05d80e901c6)) (q (w 0x4b40068014828b 0x514133888b002b 0x172409a80c90356 0x51607480e3009a) (w 0x5960e0846d0739 0x5920c3c16b0069 0x141a0b2c187029e 0x19e42b387230536))))) (q (q (q (q (w 0x199c32686850cfe 0x17ec1528606830f 0x5942ff85930bfa 0x2ec0c3800d0b66) (w 0x974064816302e6 0xd40a7806882cb 0xe1c1f6820680d3 0x198c330865f033f)) (q (w 0x18120f6c6690cca 0x1e4301860b070e 0x7b4034800d00f3 0x159a103c87f02c6) (w 0x1a1433f867905fa 0x3c443f82070cce 0x5ac12e817302ca 0x520b2c0c902c6))) (q (q (w 0x78444580c90356 0x19cc1f6866e802b 0x1a442fa84450e66 0x4e41f681968357) (w 0x13d434a86890846 0x1d8c3ab87610536 0xcdc38e41398356 0x197c32883ed0556)) (q (w 0x190c33286630cc2 0x1e2a09cc1390cd2 0x196c155805705ee 0x193434285bf0b12) (w 0x3cc09c86830cce 0x7240f0887f002a 0x3240a2816504ce 0x5602685c9026a)))) (q (q (q (w 0x3f4006884f00f1 0x15e0b181ed0192 0x112404680350421 0x7b402b800d00f2) (w 0x5ac0b180c910fe 0x14f4092405782e6 0x15a203cc77109e6 0x1f1418086810ec2)) (q (w 0x5cc03c831f0646 0x1e3a03cc77104ce 0xe1c1ab83010536 0x191c322859b0ab2) (w 0xb240de864f0c92 0x1dc4133817300f2 0x32402b85c90c42 0x17241338015026a))) (q (q (w 0x3c443c4015809a 0x61c1c384610fa2 0x1a1433f86790ace 0x5cc00a86670c9a) (w 0x1724064826702c6 0x206c3854015809a 0x222a02bc1c9001a 0x7840e48373025a)) (q (w 0x7840ec805701e6 0x172409a80150c42 0xec41604015809a 0x5402bc4150222) (w 0x5602685c9026a 0x18042a880d50bfd 0x17fa03cc00d0c0a 0x3403c85fb0592)))))) (q (q (q (q (q (w 0xf0c13381630192 0x1e613381730262 0x49600681310e15 0x3cc083812f06e5) (w 0x7640e48621024a 0x5409a807903c2 0xeb41f7804d0b92 0x4d402685c9002a)) (q (w 0x99c20e8068802b 0x4d402685c907c6 0x1a600a80f901de 0x181430082cd033d) (w 0x15cc2fd860b0c0e 0xa3203cc00d0c06 0x14d41d9849f0f0e 0xd5c15986970bf2))) (q (q (w 0x7c4438838707da 0x182c30386050c02 0x72400686030bf6 0xf0c03c816304ce) (w 0x3e402680690b92 0x17e2034c01501de 0xadc2fe82710ea2 0x1a5c29684db056a)) (q (w 0x18040f882cd07da 0x17ec30586070c0a 0x1e600686090ae6 0x13403481258d72) (w 0x5600a80ef01f2 0x13400a80570b91 0xe1c2894015826a 0x18142ff85930592)))) (q (q (q (w 0x3430185fb0c16 0x84c123822b0192 0xfb43f740698c56 0x181c2ff85930592) (w 0x3412385fb0c16 0x1e2097c0c90426 0x18ac09780f101c6 0x1ea034c0690262)) (q (w 0x4441d884790d36 0x1342e48069082a 0x1a600a8257026a 0xe1c43883ed04a9) (w 0x182c30386050c02 0x91c00686030bf6 0x1e6092862b0426 0x1ee20a83830b91))) (q (q (w 0x1a407c80ef00f2 0x560268135002a 0xe9c0ec87810df9 0x172417886e502ea) (w 0x1722034c04d002a 0x1a420a83a30ed6 0x2fa034c015009a 0x91c08586ff0166)) (q (w 0x91a03cc257074e 0x1342e4807904c2 0x1e60348257002a 0x1e4110821301ed) (w 0x5b2034c24300d2 0x54034807981de 0x5bc4458268802b 0x1a60b7824702d6))))) (q (q (q (q (w 0x9ac136821f0f75 0x542e480690eb6 0x172200ac243009a 0x12bc3d54069809a) (w 0x110c2e4836f07ca 0x174205fc413031e 0x2fc12140f7875a 0xa7200ac015009a)) (q (w 0x2fe2e48015107a 0xfc2092c1891125 0x10740b78035082e 0x7f444981c0825f) (w 0x105c0978267043a 0x5605f841d002a 0x52055c07f0155 0x1efa00ac0bf001e))) (q (q (w 0x107409240bf875a 0x5600a8242824b 0x1e5a097c83d0b89 0x40c34f41358536) (w 0x5160ef83ca8273 0x5962e4804b0655 0x146a0c3c1df0271 0x9740f2813d0702)) (q (w 0x105c37d822f0446 0x1eea034c01500d2 0xe5c03486a510ee 0x1a600a8223045e) (w 0x91413481df03f1 0x1da400a822300d2 0xa7c1d0875880d3 0xbc421e833b020e)))) (q (q (q (w 0x104c3b3413d8446 0x5421e8069027a 0x4f643b822c80d3 0x2b40df41978446) (w 0x16dc01a8225095e 0x65c12e816b02de 0xb2406a41978446 0x189c311862b0aaa)) (q (w 0x58c064861d0c42 0xe7206ac06902e6 0xd406a80f50ebe 0x88c21e816b02de) (w 0x4f400a8069032e 0x4f201ac0150446 0x88c20b86fb02a6 0x9142db40d58262))) (q (q (w 0x88c06a803504d6 0xd600a80690262 0xbc40ba882f10f9 0x4b4198810681ab) (w 0x1ddc0c7809f02ba 0x1a406a80350826 0xd612180150446 0x132034c4050eb9)) (q (w 0x1722026c5c9025e 0x77c0bf409f8376 0x8ba06ac22304d2 0xd420a872b0122) (w 0x27c07a80ef002a 0x24604f80ef0b8a 0x5404880d50099 0x1bec0c38056809b))))))) (q (q (q (q (q (q (w 0x105402683b10972 0x13200ac015006a 0x105400a83a30ed6 0x5f42e44015806a) (w 0xc042814035802a 0x189a02bc0cb009b 0x18a42cb82c9009a 0x1224064861d0c56)) (q (w 0xfb41ab8134809b 0x18a431386230aaa 0x3cc078887f0c56 0x122424580c9009a) (w 0x97a026c4810c5a 0x5c44314091909e 0x5cc01580a304ca 0x61404840a388d2))) (q (q (w 0xd4051806110fe 0x1204245884f0176 0x7fc1324091802a 0x7140e180c502aa) (w 0x54406140a38182 0x244110808904ca 0xd400a84670146 0x2440f081128123)) (q (w 0xec00a8481009a 0x5402684650122 0x18b416480568077 0x165c31586290c4e) (w 0x122430e803b0b66 0x1a9a01dc0150902 0x884132816b02de 0xd402684670076)))) (q (q (q (w 0xee01a800f002a 0x119424084670f29 0x134032803a809b 0x122c31080150916) (w 0x11a4233876b002a 0xd61218035002a 0x74c2bb403b814a 0x1f4c2c3404d8c1a)) (q (w 0x15e0e982530b16 0x2132033c08900cd 0x15da048c60d01ba 0xf92051c60d01b6) (w 0x24406240cb8b9a 0x16ca048c0c900c2 0x39a062c60d019e 0x1af436740e78056))) (q (q (w 0xd430640f185ee 0x188c176877481e7 0x1f82026c577009a 0x188c2aa835702d2) (w 0x16cc026806101ce 0x20fc0d6404d8482 0x24604880a281cf 0x9042d980e7009a)) (q (w 0x189c01a803b01e6 0x28e04585b2809b 0x1872079c0890b2d 0x4be164811380ca) (w 0x33c06d80a30aed 0x28e01a80c90c1a 0x10aa048c0910189 0x13431540cf8dde))))) (q (q (q (q (w 0x22e06f808a809b 0x1654164807f0331 0x1fe12086170c1e 0x7ea06fc2ab0d0d) (w 0x18b43068597042e 0x16cc12f80c70056 0xc6401a807f0176 0x17d414b842680ff)) (q (w 0x15c34881bd099e 0x1bb429e80210056 0x13c427980c70dc6 0x9042d9831f04be) (w 0x16cc03f808b0f1a 0x39c01a860d0482 0xd430682410b66 0x18743d1861a80af))) (q (q (w 0x1b8c26d86230c52 0x4dc18f825f09e2 0xe1428c407f8632 0x844020862306f2) (w 0x1d4c31286290c36 0x16cc03f82290c3a 0x11e401a860d0482 0xe9c02b843d08fa)) (q (w 0xf22020c04d0076 0xd4020860d01ce 0xec098831900ca 0x1ddc23e80ca8077) (w 0x63c2218413074e 0x4cc380819a8083 0x63c108813f0082 0x13401d84130886)))) (q (q (q (w 0x94c348403b8c3e 0xee01d82428083 0xea026c3ed0df1 0x10402640579096) (w 0x181c305880107da 0xec02b860d001a 0x200c18c812f006a 0xee01d84410076)) (q (w 0xf22020c08f0da1 0xd4032860d00ce 0x44a02bc03b0632 0x10402b82c90632) (w 0x1da4121803b006a 0x106051803b8486 0x171c30680d701e5 0x314020803b006a))) (q (q (w 0x242020c03b006a 0xee020803b006a 0x1060b081231035 0x211202bc56d0af5) (w 0x11c03940018002 0x19e03580c080cb 0x19ec31f82e50cb9 0x1fe1d3847880e7)) (q (w 0x198a048c6e70641 0x63440d40a38302 0x32e14b879a818b 0x35e1d181010ec9) (w 0xb9400980250925 0x1bb4272828305c2 0x9e414b832109e2 0x31606282108027)))))) (q (q (q (q (q (w 0xa1413c82950ce9 0x33406540e7850e 0x336111839c8197 0x16b2089c1230c5d) (w 0x1a9202ac05500ae 0x11e202bc12d03de 0x38406041238892 0x12043a1412f8112)) (q (w 0x14b426d82b68267 0x4f620784be826b 0xb9a048c2970121 0x68c22f41538556) (w 0x5763ed82b882ab 0x11520b8c40d0f7d 0x5f625d84c70042 0x9b20bfc2ab0571))) (q (q (w 0x1ef20c0c46b01f6 0x5ec0c041858342 0x11ac0ef84c082f7 0x60435382668303) (w 0x636235841d08ea 0x1bfa0cbc30d051d 0xc2c23b817b0062 0xc34412824307c6)) (q (w 0x8740c64031832e 0x1074018810702f7 0x90c41283e3032e 0x1f02018c30d08d6) (w 0xbdc18f41978886 0x32e13c80ca8333 0x41a0cdc1eb07f5 0xddc0d0854d0986)))) (q (q (q (w 0x192c28d419f825a 0x4341a641a3887a 0x20320d5c3a706d2 0x16f42ef41ad8e62) (w 0x212413441bd801a 0x1b1415a41df84d6 0x13da0f0c2cb0646 0xde01b83230946)) (q (w 0x79610c821b0929 0xd20bec27902f9 0x9b20f5c46b090e 0x50e0f181770286) (w 0x45a0bdc1d902f5 0x8a424080e310a6 0x6740ef41178112 0x1c44083419d84d2))) (q (q (w 0x6c40f586ea83db 0xa3c0fe84c283e3 0xdc43f441f183e2 0xad20fcc189031e) (w 0xbcc30f82ab084a 0x18820fdc46f08d2 0x187c24282b50596 0x1fa103c2f308f2)) (q (w 0x10f431642298416 0x145c0fd82070e8e 0x1354376871b0d82 0x12fc31141fb89a6) (w 0x5a414c81fb0856 0x186c31282290c4e 0x29439f884d017e 0x13c0c1840d047e))))) (q (q (q (q (w 0x63c31481b90362 0x15e405c80bd0042 0x2820b4c60d0b62 0x10f430f82d70f62) (w 0x60c20684790246 0x63c31481b1009e 0x187c16580a083f7 0x119424282f30c42)) (q (w 0xd4c311833703f6 0x6e40278183081a 0xce20fdc18f0c52 0x138c19a82b90516) (w 0xb1c16585270c42 0x11a419b80a107ba 0x10a40b442078556 0xebc1b58033020e))) (q (q (w 0x81c311834f0762 0x11bc23482f30c3e 0x6240c1840d03f6 0x63c31481b9009e) (w 0x15e405c80bd0166 0x5e40b442078b62 0xf6c1f5843106e2 0x9c415c84dd0e36)) (q (w 0xeac311861b0066 0x13c0c184690752 0x187c15580b30362 0x63c31480b905e6) (w 0x103405e87b90b62 0x81c31284470262 0x5c423d87a88067 0x189422387b90066)))) (q (q (q (w 0xce05e840d040e 0xcc059c1f10da1 0xec409586248067 0x82c23c40b9817e) (w 0x4ae02580a4817b 0x10b407781ff04d1 0x4ac3108485014a 0x2cc2e480330362)) (q (w 0xaac0ae83dc8257 0x188c138848f0c3e 0x2f423783b10172 0x186c2d8804f0306) (w 0x2e60c786290ea6 0x2e4234820903f5 0x2cc2d88579081a 0x2e609581310c4a))) (q (q (w 0x58416c874d0fed 0x2e42358477061a 0x2cc41f80610256 0x6c40c4840d0066) (w 0x9c40bf40338372 0x7a41a086628167 0x79c1b687e88173 0x7142dc85e6817b)) (q (w 0x103408381e7017a 0x2f60198189031e 0x1724014c0290c41 0x576096828e8257) (w 0x352095c12d0255 0x35623586310162 0x57406a81e30e09 0xe4c14740d58256)))))))) (q (q (q (q (q (q (q (w 0x62411181070302 0x1722014c02901aa 0x1eec0fe8029031a 0x224a014c0d50312) (w 0x11ac36b809f02f6 0xa601484750382 0x3e014800f013d 0x3a413640298486)) (q (w 0x4ae0b587b281ab 0x44e08e81130fd5 0x99a0aec11f03d9 0x5a6123812d03de) (w 0x186c0b8c7530b65 0xaec3d3826682f3 0x20720bdc2230902 0x88c0a1417982f2))) (q (q (w 0x8040a1c1eb02ee 0x5fe01a800d0bee 0x5fc18683150c65 0x17242f1874b0096) (w 0x186c0b885b302f2 0x11e20b8c2630097 0x5c20bcc4c50052 0x1b4410f821d1126)) (q (w 0x17220b8c04b0152 0x6d40b88267029e 0x2a436881eb049a 0xa84014414f8096) (w 0x7ac1e38015802a 0x5c602580a90da2 0x1b440f580330029 0x5c200ac04b0152)))) (q (q (q (w 0xd200ac015029e 0x90a0a7c475081a 0x12c0548825002a 0x5c6410804a802b) (w 0x10f437d84c50051 0x5e20bfc3b303d6 0x70a0bcc3b303d6 0x8d41af81c50b6a)) (q (w 0x11c4221803503c6 0x53c0f5817f02f2 0x71409281c282f3 0x5e430d412583d6) (w 0x1b440b8801502da 0x9342e4804b0152 0x5600685f70096 0x1faa025c0ef05a9))) (q (q (w 0x1e441e341718aea 0x10340f5818b0336 0x6bc0a7806882f3 0x6240ec800f053e) (w 0x7e2034c1eb1052 0x1eb439483bd024e 0x1c7a093c1e303d6 0x78c20e81250066)) (q (w 0x712092c1eb081a 0x10341e380338066 0x4fc0ae414f83c6 0x70c0e381970886) (w 0x7020bfc18f0826 0x1b42019c40d0066 0x5660ac816d82da 0x20a20c0c3090029))))) (q (q (q (q (w 0x10f4099418b8902 0x6361d187728267 0x45a0c7c48900fd 0xc442474117887a) (w 0x66e4158014832f 0x520d7c82d0029 0x36400a41b183e6 0x31622180c481b3)) (q (w 0x520dcc0910029 0x134400a41d98e1e 0x7b61a186d083d3 0x520f7c76f0029) (w 0x122439241f18566 0x33621e80cc83e7 0x1cd20fcc4bd0029 0x4c40cf41fb844e))) (q (q (w 0x7fe2248196833f 0x7ea01dc41b0075 0x121c0b44105820a 0x67e21e819e82d3) (w 0xd2009c0cb0025 0xc401a40cb8052 0x103408940358196 0x32e081803503c6)) (q (w 0x78c1b583c50289 0x32e0658113806a 0x62c20681e302e1 0x12fc0ee4145806a) (w 0x40e01a840d0206 0x5c601a81430485 0x1ea20fdc04b0385 0x1552100c2430752)))) (q (q (q (w 0x155a103c17101f6 0x10340f584310d46 0x78c0198111021e 0x218c3d6420b806a) (w 0x173a113c0350b96 0x1754013812303d2 0x16cc01883330bae 0xd1c1138163053a)) (q (w 0x44410382010416 0x103400a81eb021e 0xcc0b880fb01de 0xc601a81e30486) (w 0xd42068125024d 0x1e62018c0310486 0x89c05e812103f6 0xcc0188259043e))) (q (q (w 0x10340f181710486 0x1e62018c1eb006a 0x8c408381210096 0x9b40a2818b0f5a) (w 0x78c01886a503d6 0x101c08587f5006a 0x1a941188145020e 0x10340f187ad0316)) (q (w 0x64a025c0350062 0x32c0ee81070d9a 0xd40f1862f081a 0x4741ff87f6817b) (w 0x12c05e80330d52 0xc40f5840d03c6 0xd1c17f404b806a 0x1e74194832d0df6)))))) (q (q (q (q (q (w 0x47408880fb028e 0xcc0a18223087a 0xd40f1840d03d6 0x3ee121804b0062) (w 0x1b340888103020d 0x8c408981068207 0x3ec3d6818b0d4a 0xd40f180310096)) (q (w 0x78c35281650063 0x15d409c404b806a 0x1a9411881070096 0x78c20687ad0316) (w 0x78c081404b806a 0x12c05e80cb006a 0x1fda05ec031013e 0x47423c815700d2))) (q (q (w 0x2f4019843d001e 0xd420681e30096 0x27a007c03103d6 0x10341c1404b8062) (w 0x61c0c24069806a 0x78c20681eb0efe 0xf1c0258069001e 0x116205ec035029e)) (q (w 0x3dc3698035029e 0xd40f580bd02f2 0x12c018802900d2 0x5e40958106817b) (w 0x1a405e810b006a 0xb1c3a440cb8096 0x18942aa83870fa2 0x5cc310862d0c4e)))) (q (q (q (w 0x5dc13380c902c6 0x3c06586c90352 0x78c0f5840d0d52 0x2f401a803100d2) (w 0x2fc121400f8096 0xc4014840d001e 0x3e025803503d6 0xa604f81250069)) (q (w 0x1ce2018c16d001d 0x118c0d481c3072a 0x1b94206813f020e 0xc407181f301d2) (w 0x6ec2e4817504da 0x78c02f802903d6 0x5c2014c00f006a 0x3e007802900f2))) (q (q (w 0xb2c39e82f70af9 0xa615883230642 0xc6368800f1049 0x209201ac8830cb9) (w 0x1232025c3130282 0x1364143405f800a 0x841434069810a 0x27e18686d080f3)) (q (w 0x208205ec129020d 0xc342d9809f001e 0x2fe00785e2813f 0x52065c39b08b5) (w 0x6940aa40f784fe 0xdf207dc47108d6 0x1b92081c4f10e06 0xfac367410b8576))))) (q (q (q (q (w 0x1ee3a5807a821f 0x446306823d0bc6 0x14c02d827b010d 0xaac26f85390ef2) (w 0x374067832080a7 0x16e00a82f7052e 0x151c029c2cb00a5 0x54006805b0aca)) (q (w 0x187417b80310152 0x1834045883f012a 0x3240638021025e 0x90c044817f0182) (w 0x30407286210062 0x16e01882430112 0x188426b80790a01 0x21b415c82f709c2))) (q (q (w 0x189431482790556 0x16c4098876904e2 0x90c00a805b009e 0x14c314405b8062) (w 0x18843b482f701b6 0x5400685790b62 0x1442029c0310152 0x543128279066e)) (q (w 0x18a431082f70556 0x14c0bf81310c3a 0x183441f805b061a 0xc41218089012a) (w 0xbdc009861480a7 0x39407086e100c6 0x5400685bd0192 0x16e0188243012a)))) (q (q (q (w 0x14c031c1110c45 0xf7c3f2405380b6 0xc413c87850362 0x9c417d844308e2) (w 0x111c312801500c6 0xcdc17d851080b7 0xc203cc01504f2 0x16c2cb408790e6)) (q (w 0x71a02dc08700a6 0x9c4436408b83da 0x189431482790b62 0x3cc17d808b009e) (w 0x111c031805b041a 0xc400a846d0886 0x18a4155807880b7 0x16c409887690c4a))) (q (q (w 0x165c01881110c46 0x13b4170406380a6 0x37c15582790a4e 0x188c30e86290c4a) (w 0x56c06340798306 0x8443888215037e 0x5fc09880790472 0x256018883f002a)) (q (w 0x1644045840d0c55 0x1c5c098862900f2 0x25403e81ed0c3a 0x20fc0298111002a) (w 0x18c02d844b0062 0x165c306821705f6 0x183411e85e300a6 0xfd407f40538486))))))) (q (q (q (q (q (q (w 0x16e1ac835b04de 0x202a029c0530149 0x9f2031c053001e 0x75400580170712) (w 0x5e0e8842107e6 0x1e2a031c0630b91 0x1e606982cb00ba 0x204a04ac13100c5)) (q (w 0x25604a8053001e 0x198405181d90ab9 0x3bc07683b5012a 0xc400782430b7a) (w 0x12426540a380a6 0x1d403b802300a2 0x400483610072 0x1d1c04a86248003))) (q (q (w 0x28c19084f7093e 0x32416f80e30176 0x3b41da80b902c6 0x16f4077801504fe) (w 0x112c018800f0486 0x121c37b402380a6 0x1f1c16982bb0cf2 0x40a01cc2c70cc2)) (q (w 0x1261c3801504f2 0x541c382790e9d 0x164003806e819f 0x20c04b81e5091a) (w 0xb9417084530086 0x33c25384eb0a86 0x167c2f580a302ce 0xe1c02486cb0aba)))) (q (q (q (w 0x541aa803904f2 0x3a407680c9012a 0x16f407780e30176 0x112c018800f0486) (w 0x14da037c2df00a6 0x2e413c83870a1e 0x5413f80ed076a 0x3c12185bd01de)) (q (w 0x10ca069c0530062 0x121c2058219021e 0x13cc33c851f0a7a 0xb4427c81670576) (w 0x1f3434782d3059e 0x168c33085610f8e 0x32404a801501a6 0x38c05d80e901da))) (q (q (w 0x3c12185bd01de 0xb7c029844b0062 0x121c27d40db858e 0x150c2f581cd08a6) (w 0xe1c02480cf0d96 0xd5403780390392 0x32404a801501b6 0x3bc07180bb01d2)) (q (w 0xc400782430b7a 0x8c16f80530896 0x160c02483208047 0x3a406480950afe) (w 0x2e416f80e30176 0x5413f80ed076a 0x3c12185bd01de 0xe6029844b0062))))) (q (q (q (q (w 0x16624680590fb9 0x10c041809703ca 0xb9417084530232 0x15742cf85eb0146) (w 0x1b2c25384eb0a86 0x9e41c38049019e 0x2ec07680c9002a 0x90c2de80ef01c6)) (q (w 0x14c2258031001e 0x12601c802305be 0x14e4021808300bd 0x543c4877b0eda) (w 0xfdc01282ac8087 0x9bc139835d01ce 0x17e29483b5055e 0x12dc040809700b1))) (q (q (w 0x10c13b827b00be 0x86408c84950936 0x144c3e8844d0436 0x9fc1da80b90192) (w 0x17b401c8023002a 0x13c437684fd0952 0x168c3e684f30a7a 0x12433080ed0ac2)) (q (w 0x3bc07180bb012a 0xc400782430b7a 0x10e16f80530896 0xd8a003c0070125) (w 0x1dc02d83f304ea 0x7940e5804701e2 0x125c24c850d092a 0x147a023c491091a)))) (q (q (q (w 0x86403882a704ea 0x64022805105c6 0xe401180c90102 0x13f425684a90bda) (w 0x168c3e684f109ca 0x12433080ed0ac2 0x3bc07180bb012a 0xc400782430b7a)) (q (w 0x10c16f80530896 0x9ec0418788808b 0x1140234051802a 0xe3c25485ed0046) (w 0x10c1db8007071a 0x2ec3e684fd094a 0x14401c856105be 0x38c02485a30cc2))) (q (q (w 0x3b41da80b9012a 0xc4077801504fe 0x90c2de80c90896 0x2003c053001e) (w 0xe341db8007039e 0x13f425284a90086 0x168c33085610f9a 0x32404a80490bda)) (q (w 0x2e416f80e30176 0x5413f80ed076a 0x3c12185bd01de 0x8c029844b0062) (w 0x34c31240018072 0x91a000c0950002 0x74437286790586 0x1e1d381750392)))))) (q (q (q (q (q (w 0xb0c30e82470215 0x364005867900ba 0x19d40ba83a7000e 0x3c2de80ed0ac2) (w 0x57c3e1400b8062 0xdf4384838b0e32 0x12240ba83a7025a 0x25403180530896)) (q (w 0x8e00a82790486 0x17406383130c39 0x72c0324039809e 0x10ec1c584950072) (w 0x1f4040848d03ca 0x211c1728021000a 0x54028800b0502 0x38c05d809500c6))) (q (q (w 0xb7c225803101de 0x1bb427e84a90002 0x3240cc84f109ca 0x14c00782430b7a) (w 0x90c3ff85bc8017 0x10e0298031001e 0x8400280190045 0x17b417c81e50502)) (q (w 0x1c0c005824f0bde 0x13f427884ad0dda 0x944054827f0332 0x2ec04a80630296) (w 0x112c01880ef01c6 0xa5c028800105be 0x16f406480150086 0x2e029800f0486)))) (q (q (q (w 0x1874189853f0579 0x6616382d30596 0x123424a81e50135 0x9f404080050722) (w 0x6c3c4877b0372 0x13dc028800b04ee 0x32419084fd095a 0x5402182970032)) (q (w 0x16f407780e30176 0x14c12182df001e 0x168a005c44b0062 0x1d2009c5490026) (w 0xc25a8039039e 0x84002807d0102 0x54140884705ca 0x5a433c40038152))) (q (q (w 0x19d4003817501b2 0x52c12880030bda 0x4c0288009022a 0x13f4254800d01da) (w 0xc8427884e50dda 0x38c05d8015052e 0x32416f803101de 0x2c00c800f0b7a)) (q (w 0x5400680130086 0x3b4064809500c6 0x16f407780e30176 0x112c018800f0486) (w 0x188400082df00a6 0x3c12185bd01de 0x6b2002c0530062 0x16240e482bb0d32))))) (q (q (q (q (w 0x57c12381690dca 0xe9c010812d0e12 0x15ac0d7848902ea 0x15fc2c185470b0a) (w 0x32404a8063000a 0x3a407680e301de 0xc400782430b7a 0x1600080530896)) (q (w 0x112c24483a70e0d 0xd940048002800f 0x124401c850d002e 0x9403e808104e6) (w 0x66c14080190042 0x17bc2c28279035e 0x18c0a582510cea 0x144002800101d2))) (q (q (w 0x1bb427e84a909ee 0x13c427a868909ca 0x4c02182970642 0x38c05d800d01da) (w 0xb7c225803101de 0x3c12185bd0192 0x600a809500a6 0x18c0008175000d)) (q (w 0xd540298243012a 0x16f40778621000a 0xc4029800f0486 0x1d6c29980bc8003) (w 0x7c2001c48904da 0x1b62002c1d3059a 0x5d406a4007887a 0x162c000857c8013)))) (q (q (q (w 0x5243d087088017 0x4e00783a702ea 0x5e007883f0da1 0x4140fa81ab0a99) (w 0x6e2c6854a8033 0x1042008c011007d 0xff41f340238096 0x57408f8209020e)) (q (w 0x9c2f24025887a 0xa5c3c940278a9e 0x186c310813704e2 0x3bc08b884d03fe) (w 0x188c12585b30a4a 0x1740128161027a 0x99c35685770b86 0x178c240822304d6))) (q (q (w 0x9604c800f0c3a 0xfac13881350d2d 0xf84311861b0c4e 0xec41d983a700ba) (w 0x942bb85c308e6 0x264315812d0d5a 0x3c30e82670bc6 0x962408223087a)) (q (w 0x5ac08383fd10b9 0x1204012817502de 0x163a012c223087a 0xe60ba84810446) (w 0xdc3e8813b03ad 0x153c01386910236 0x21ac068868f0be2 0x9442d9801502b2))))))))) (q (q (q (q (q (q (q (w 0x21ac3614037801e 0x3c07e806d006e 0x23c18240378192 0x32c17a809d006e) (w 0x5cc0b180250172 0xffc1f5851d032a 0x10f411181a10422 0x41c01c813102ea)) (q (w 0x2aa01bc48102de 0x60425884b3004e 0x5443582eb0b66 0x3e41cd805505de) (w 0x3c01b80f501de 0x5d428e80c902e6 0x3dc0b781070262 0x47c14483ce804f))) (q (q (w 0x4201bc3a70252 0x27400f80fd0476 0xdc083871101f6 0x1ab4135843d062a) (w 0x46240822304ce 0x534057802d01f9 0x1c440d28133013a 0x4423c84190032)) (q (w 0xe9c35681a304d6 0x15c21e81310036 0x940138267001e 0x1d52008c4810446) (w 0x6c1d38011013e 0x9c13380570262 0x462408223004a 0x9ac077847f0199)))) (q (q (q (w 0x5b200fc4810446 0x7c21e87fd011e 0x1c440d28133013a 0x1ab4135801908c6) (w 0x15c21e81310036 0x940138267001e 0xc5a00cc4810446 0x1c4407d80b105d2)) (q (w 0x64200fc09f087a 0xf418b80fd011a 0x47c1e78161016e 0x27c00f81070252) (w 0x4400c8419031e 0x1ab4098801b074e 0x9c133826b00ae 0x1204111843d001e))) (q (q (w 0x15c2008c12d004a 0x216412488350e6e 0x662e4820f0e82 0x17bc32b869d0639) (w 0x7e1c081a68037 0x29a012c00f0b79 0x2072013c57f00ba 0x18a2008c0bf0022)) (q (w 0xc7432e402d8886 0xc0a440378cd2 0xee4311400384d6 0xf620986288073) (w 0x100201fc3e70c51 0xfe4314404387a6 0x11e2078628808b 0x18a2024c3d30831))))) (q (q (q (q (w 0x10d4314404b8ed2 0x14e1e9819080a3 0x146a02ac7ab0c51 0xf4c2db405787a6) (w 0x16e1e9840280b3 0x18a202fc3d30b39 0xf4c0cf4063818a 0x8e011862880cb)) (q (w 0x19a2013c3d3004d 0x17a036c6510002 0x139403980011072 0x2ec036823309e2) (w 0xe9c0ba800280df 0xb7415f40038912 0xd4048856880e3 0x13cc29e801508a6))) (q (q (w 0xd414140738466 0xf3400a87d30526 0x13cc1c286ed0a7a 0x1b4119807309e2) (w 0x214403f80bb0e42 0x18ac1028021005e 0x91c0a482c302be 0xe9c0ba83130426)) (q (w 0x3bc07180c90912 0x4c400180e901da 0xbe08085448007 0x1ff2001c0030215) (w 0x14c35240358086 0xc011843d0446 0x3c0ba83a70912 0x1c8402287f88007)))) (q (q (q (w 0x1941bb80ef01d2 0x88c003812d033a 0x4c4189843d0902 0x42f940038006) (w 0x431640078bd2 0x2144021c61f0047 0x433d40038006 0x130c01a40458caa)) (q (w 0x4b40ef810701de 0xd61118481087a 0x3bc07480ad00e1 0x115c28e40658626) (w 0xb12038c2230902 0x1c405680650816 0xc4c000862d006a 0xc04780890db6))) (q (q (w 0xb410483e8806b 0xe00180350e42 0xd6001883f0dbd 0x2092032c15b06a5) (w 0xc0084071806a 0x178c00888108007 0x1d61aa853680e7 0x1b6a03bc5bd0485)) (q (w 0xaac03c40238046 0x17fc21c85df0ae6 0x4400688150b26 0x3c30e830d0622) (w 0x1e607480e30626 0x2d405b801d0955 0x1a041c2430103 0x20c044c5c90492)))))) (q (q (q (q (q (w 0x1dc007831100f2 0x1e603d8077801e 0x17242f080810379 0x1dc437874b00f2) (w 0x1ac418f802680ef 0x9e430d402789c6 0x1f436d81530c4a 0x1ee1dc86de80f3)) (q (w 0x1ba008c5c90022 0x1ba2037c07d011e 0x1bc1ec40818762 0x3a409880810812) (w 0x9406480ef01c6 0x443a9817302ea 0x30a012c00f00ee 0x7403580e90046))) (q (q (w 0xec403b800f02c2 0x192011c011004a 0x4c406b81070e26 0x1224372826b015e) (w 0x632012c1750762 0x9601282470262 0x2ec02680370015 0x21fc42a861d00da)) (q (w 0x19c06480ef0172 0x80c23385e309fe 0x43431584bf040a 0xac007807700b6) (w 0x1d4c08382210426 0x16f2012c21d004a 0x8c007802504b2 0xec403240118022)))) (q (q (q (w 0x9ac0578052804b 0x11b4233815104ce 0x3c0118011004a 0x1b7a011c07b0023) (w 0x8c2e440118022 0xae017870c804b 0x2624481db0011 0xc0ba83a70d75)) (q (w 0x1fa026c16d0486 0x4c0af8205016e 0x3c01280490262 0xd41d3814b0912) (w 0xfa024c1010006 0x18ac344841f07d6 0x1adc1aa84f503fa 0xb409886210026))) (q (q (w 0x1b94026887f0092 0x24244801504fe 0x3bc07680c90006 0xd430e85bd01c6) (w 0x4e007816d0486 0x12240098131005d 0x90c0018175074e 0x2c4028401382da)) (q (w 0x7dc015801100c6 0x4c401a83a70296 0x4c12386e502d2 0x2412185bd0006) (w 0x5b4244800f02ea 0xc9a004c00f103e 0x207405f4011909e 0x3c00884cc8027))))) (q (q (q (q (w 0xd40184011861e 0x342fb80110057 0x1c40bd84cc801b 0x1332008c243001e) (w 0x441d6801f036e 0x90c2de800d0df6 0x222008c40b001e 0x90a00fc031006a)) (q (w 0x42017c00f00e2 0xbc266831301de 0x34121801f0b7a 0x6423c4011801e) (w 0x15c02c83850702 0x3b407786a50dea 0x13343ef83130576 0x10f42de80c90012))) (q (q (w 0x7c24080110446 0xac007800d0486 0x3c039800d8486 0xc40ff82428023) (w 0x11403a83488033 0x14841d884090262 0x9c01b81ef0ca6 0x78400d802900be)) (q (w 0x1b4183805d0596 0x6404480070016 0x3a407780e30172 0x90c2de80c901da) (w 0x34018861d0022 0x24007801504fe 0x91c31b8062801b 0x9fc1a483530242)))) (q (q (q (w 0x38c07680c9002a 0x4c431080470762 0x3c2de80ef001a 0x17416587928023) (w 0x1e003800b060e 0x1cb400081ff0ca5 0xc00a827f04e2 0x600880350c3a)) (q (w 0xb40008197000d 0xc07180e9001a 0x5413f80ef0172 0x18742de80ed0012) (w 0x3bc310800f006a 0x4c018800f0b7a 0xe05280018486 0x1cec04240078772))) (q (q (w 0x442786d08013 0x5f430f400b8486 0x4c42e186250016 0x187401e801501d6) (w 0xec3108623002e 0x1c23a840d0c56 0xc00086d10486 0x7b410481be8017)) (q (w 0x4368800b0182 0x2e23a82430006 0x215c28282ab0c3d 0x60c355862503da) (w 0x187431181310212 0x5400581c50386 0x90c0018017000e 0x2ca005c0010da2))))))) (q (q (q (q (w 0xcdc30f83450a12 0x1894025885704e2 0x13c00a85b10c46 0x4c408480010da2) (w 0x1c00582430006 0xaac0fc8624801b 0x188c098804b04e2 0x3403e86db0b62)) (q (w 0xc00380150212 0x4368800b0486 0x7041048242801b 0x28430f400f801a) (w 0x170c3128857066e 0xc2d886230262 0x1b440058061009e 0x90c02a80330002))) (q (q (w 0x340e08183000e 0x1454042400d801e 0x189430f81b3066e 0x16c431185c305e6) (w 0xc00380150262 0x1b44030804f0486 0xf423684750002 0x3e005800d081a)) (q (w 0x4c426382790c49 0x1b6c2d886230b86 0xf4206800f00fa 0xc0058061001a) (w 0x43688015000e 0x1bcc03c40078486 0x1b6c098804b0166 0x90c00a827f009e)))) (q (q (q (w 0x13aa005c0010da2 0x189403c83370012 0x1b44121827f0db6 0x90c09880150002) (w 0x1aac01e808a8013 0x90c000800b0012 0xa004c001014a 0xaec30e80090072)) (q (w 0x2600380010da2 0x1a2005c04b0485 0x9c442b861f04f2 0x543128623066e) (w 0x2412180010da2 0x1d2c0108023010e 0x436880070576 0x2c1218131025a))) (q (q (w 0x8942248042801b 0x1c12181890e22 0x14315400f8012 0x13c2bc862303ce) (w 0x11dc1d380c70c4e 0x940078041020e 0x1d2c096800b001a 0x1c15d82430c1a)) (q (w 0x21c00480010da2 0x56c00e40058006 0x140da80010da2 0xe0018243000e) (w 0x180010dbd 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h67 h69 h73 h85 h95
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u21 := (R u85 Z1023 85)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have good : Claims4 f s1871527 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1480,(R (R Z3015 u106 106) u114 114),Z4059⟩,⟨Z625,(R (R Z1979 u47 47) u55 55),(R u127 Z3294 127),Z4164⟩,⟨(R u82 Z906 82),Z2345,Z3774,(R u82 Z906 82)⟩,⟨Z1231,(R u85 Z2730 85),Z3934,Z1231⟩⟩,⟨⟨Z300,Z1529,(R (R Z3094 u59 59) u64 64),(R u97 Z4086 97)⟩,⟨Z707,(R (R Z2059 u100 100) u102 102),Z3339,Z707⟩,⟨(R u82 Z1000 82),(R (R Z2459 u47 47) u64 64),Z3831,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),(R u127 Z2834 127),Z3955,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z417 1),(R u63 (R u31 Z1563 31) 63),(R u127 Z3162 127),Z4114⟩,⟨(R Z773 u95 95),(R Z2219 u105 105),Z3582,(R Z773 u95 95)⟩,⟨(R u85 (R u82 Z1109 82) 85),(R (R Z2616 u55 55) u59 59),Z3876,(R u85 (R u82 Z1109 82) 85)⟩,⟨(R Z1389 u95 95),Z2892,Z3980,(R Z1389 u95 95)⟩⟩,⟨⟨Z544,Z1651,Z3227,Z4136⟩,⟨Z805,(R (R Z2297 u47 47) u61 61),Z3721,Z805⟩,⟨(R Z1180 u95 95),Z2666,Z3913,(R Z1180 u95 95)⟩,⟨Z1426,(R (R Z2959 u105 105) u113 113),Z4035,Z1426⟩⟩⟩,⟨⟨⟨Z158,(R u85 Z1490 85),(R u127 Z3049 127),Z4063⟩,⟨Z647,Z1993,(R u127 Z3299 127),Z647⟩,⟨Z917,(R (R Z2381 u102 102) u106 106),Z3789,Z917⟩,⟨Z1262,Z2761,Z3938,Z1262⟩⟩,⟨⟨Z310,Z1536,Z3112,(R u97 Z4098 97)⟩,⟨Z724,Z2074,Z3439,Z724⟩,⟨(R u82 Z1011 82),Z2465,Z3849,(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R u127 Z2843 127),Z3960,(R u82 Z1332 82)⟩⟩,⟨⟨Z472,(R u63 (R u31 Z1571 31) 63),(R u127 Z3166 127),Z4120⟩,⟨Z777,Z2229,Z3620,Z777⟩,⟨(R u82 Z1120 82),(R (R Z2641 u99 99) u113 113),Z3896,(R u82 Z1120 82)⟩,⟨Z1394,Z2906,(R u97 Z4021 97),Z1394⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z1655 u95 95),(R u127 Z3250 127),Z4140⟩,⟨Z809,Z2306,Z3737,Z809⟩,⟨Z1202,Z2680,Z3917,Z1202⟩,⟨Z1432,(R (R Z2964 u105 105) u113 113),Z4040,Z1432⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z1496 u95 95),(R u127 Z3056 127),Z4070⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z2010 u99 99) u101 101),Z3319,(R (R Z666 u69 69) u73 73)⟩,⟨Z961,(R u127 Z2424 127),Z3806,Z961⟩,⟨(R (R Z1285 u73 73) u81 81),Z2773,Z3944,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1541,Z3119,Z4104⟩,⟨Z754,Z2170,Z3464,Z754⟩,⟨(R u85 Z1064 85),Z2484,Z3860,(R u85 Z1064 85)⟩,⟨Z1370,(R u127 Z2850 127),Z3966,Z1370⟩⟩,⟨⟨Z515,Z1606,(R (R Z3200 u61 61) u64 64),Z4124⟩,⟨Z788,Z2241,Z3680,Z788⟩,⟨(R u85 Z1158 85),(R Z2645 u99 99),Z3902,(R u85 Z1158 85)⟩,⟨Z1404,Z2911,Z4025,Z1404⟩⟩,⟨⟨Z587,Z1763,(R u127 Z3255 127),Z4156⟩,⟨Z815,(R Z2325 u105 105),Z3758,Z815⟩,⟨Z1214,(R (R Z2696 u100 100) u114 114),Z3923,Z1214⟩,⟨Z1439,Z2977,Z4048,Z1439⟩⟩⟩,⟨⟨⟨Z261,Z1519,Z3068,Z4078⟩,⟨Z694,Z2021,Z3327,Z694⟩,⟨(R u18 Z983 18),Z2435,Z3827,(R u18 Z983 18)⟩,⟨(R u18 Z1297 18),Z2794,Z3949,(R u18 Z1297 18)⟩⟩,⟨⟨Z378,Z1552,(R u127 Z3152 127),Z4110⟩,⟨Z761,(R (R Z2196 u47 47) u59 59),Z3496,Z761⟩,⟨(R u18 Z1089 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3868,(R u18 Z1089 18)⟩,⟨Z1381,(R (R Z2880 u55 55) u64 64),Z3972,Z1381⟩⟩,⟨⟨Z520,Z1646,Z3222,Z4130⟩,⟨Z795,(R (R Z2271 u100 100) u106 106),Z3686,Z795⟩,⟨Z1165,Z2653,Z3907,Z1165⟩,⟨Z1421,(R (R Z2934 u59 59) u61 61),Z4031,Z1421⟩⟩,⟨⟨Z612,Z1866,(R u127 (R Z3263 u95 95) 127),Z4160⟩,⟨Z822,Z2333,Z3762,Z822⟩,⟨Z1223,(R (R Z2721 u55 55) u61 61),Z3928,Z1223⟩,⟨Z1446,Z2992,Z4053,Z1446⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u85 Z1481 85),(R (R Z3016 u106 106) u114 114),Z4060⟩,⟨Z627,(R (R Z1982 u47 47) u55 55),(R u127 Z3295 127),Z4165⟩,⟨(R u82 Z907 82),Z2358,Z3784,(R u82 Z907 82)⟩,⟨Z1235,(R (R Z2747 u101 101) u113 113),Z3935,Z1235⟩⟩,⟨⟨Z304,Z1530,(R (R Z3096 u59 59) u64 64),(R u97 Z4092 97)⟩,⟨Z718,(R (R Z2060 u100 100) u102 102),Z3395,Z718⟩,⟨(R u82 Z1007 82),(R (R Z2460 u47 47) u64 64),Z3833,(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),(R u127 Z2837 127),Z3956,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u63 (R u31 Z1566 31) 63),(R u127 Z3163 127),Z4115⟩,⟨(R Z774 u95 95),(R Z2221 u99 99),Z3606,(R Z774 u95 95)⟩,⟨(R u82 Z1113 82),(R (R Z2619 u55 55) u59 59),Z3877,(R u82 Z1113 82)⟩,⟨(R Z1390 u95 95),Z2895,Z4017,(R Z1390 u95 95)⟩⟩,⟨⟨Z545,Z1652,Z3229,Z4137⟩,⟨Z806,(R (R Z2299 u47 47) u61 61),Z3722,Z806⟩,⟨Z1182,(R Z2671 u50 50),Z3914,Z1182⟩,⟨Z1427,(R Z2960 u113 113),(R u97 Z4037 97),Z1427⟩⟩⟩,⟨⟨⟨Z159,(R u85 Z1491 85),(R u127 Z3050 127),Z4064⟩,⟨Z648,Z1994,(R u127 Z3300 127),Z648⟩,⟨Z948,(R u127 Z2416 127),Z3791,Z948⟩,⟨Z1265,Z2762,Z3939,Z1265⟩⟩,⟨⟨Z334,Z1538,Z3113,(R u97 Z4100 97)⟩,⟨(R Z746 u47 47),Z2076,Z3445,(R Z746 u47 47)⟩,⟨Z1021,Z2472,Z3854,Z1021⟩,⟨Z1341,(R u127 Z2846 127),Z3963,Z1341⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R u63 (R u31 Z1572 31) 63),Z3177,Z4121⟩,⟨Z781,Z2230,Z3632,Z781⟩,⟨Z1129,(R Z2642 u113 113),Z3897,Z1129⟩,⟨Z1397,Z2907,Z4022,Z1397⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z1656 u95 95),(R u127 Z3251 127),Z4153⟩,⟨Z810,Z2312,Z3738,Z810⟩,⟨Z1210,Z2682,Z3918,Z1210⟩,⟨Z1433,Z2965,Z4041,Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1500,(R u127 Z3057 127),Z4073⟩,⟨(R (R Z669 u69 69) u73 73),Z2011,Z3321,(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z966 u67 67) u81 81),(R u127 Z2427 127),Z3808,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2781,Z3945,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1542,Z3120,Z4105⟩,⟨Z755,(R (R Z2191 u47 47) u59 59),Z3488,Z755⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),Z2485,Z3861,(R u85 (R (R Z1072 u69 69) u81 81) 85)⟩,⟨Z1371,(R u127 Z2852 127),(R u97 Z3968 97),Z1371⟩⟩,⟨⟨Z516,(R u31 Z1607 31),(R (R Z3201 u61 61) u64 64),Z4127⟩,⟨Z790,Z2242,Z3682,Z790⟩,⟨(R u85 Z1159 85),(R (R Z2646 u99 99) u113 113),Z3903,(R u85 Z1159 85)⟩,⟨Z1413,Z2912,Z4028,Z1413⟩⟩,⟨⟨Z588,(R u34 Z1802 34),(R u127 Z3257 127),Z4157⟩,⟨Z817,(R (R Z2328 u101 101) u105 105),Z3759,Z817⟩,⟨Z1216,(R (R Z2697 u100 100) u114 114),Z3924,Z1216⟩,⟨Z1443,Z2978,Z4049,Z1443⟩⟩⟩,⟨⟨⟨Z262,Z1520,Z3071,(R u97 Z4080 97)⟩,⟨Z697,Z2031,Z3328,Z697⟩,⟨(R u18 Z985 18),(R (R Z2456 u47 47) u64 64),Z3828,(R u18 Z985 18)⟩,⟨(R u18 Z1303 18),(R (R Z2802 u102 102) u114 114),Z3950,(R u18 Z1303 18)⟩⟩,⟨⟨Z382,(R u63 (R u31 Z1557 31) 63),(R u127 Z3153 127),Z4111⟩,⟨Z765,Z2206,Z3543,Z765⟩,⟨(R u18 Z1095 18),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3873,(R u18 Z1095 18)⟩,⟨Z1383,(R (R Z2881 u55 55) u64 64),Z3976,Z1383⟩⟩,⟨⟨Z521,Z1648,Z3224,Z4131⟩,⟨Z796,(R (R Z2273 u100 100) u106 106),Z3716,Z796⟩,⟨(R u85 Z1167 85),Z2654,Z3908,(R u85 Z1167 85)⟩,⟨Z1423,(R (R Z2935 u59 59) u61 61),Z4032,Z1423⟩⟩,⟨⟨Z616,Z1867,(R u127 Z3291 127),Z4161⟩,⟨Z823,Z2339,Z3763,Z823⟩,⟨Z1225,(R (R (R Z2722 u21 21) u55 55) u61 61),Z3929,Z1225⟩,⟨Z1447,Z2995,Z4054,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u85 Z1482 85),(R (R Z3017 u106 106) u114 114),Z4061⟩,⟨Z628,(R (R Z1983 u47 47) u55 55),(R u127 Z3296 127),Z4167⟩,⟨(R u82 Z910 82),(R (R Z2377 u102 102) u106 106),Z3786,(R u82 Z910 82)⟩,⟨Z1248,Z2753,Z3936,Z1248⟩⟩,⟨⟨Z307,Z1533,Z3101,(R u97 Z4094 97)⟩,⟨Z719,(R (R Z2063 u100 100) u102 102),Z3399,Z719⟩,⟨(R u82 Z1008 82),(R Z2461 u64 64),Z3835,(R u82 Z1008 82)⟩,⟨(R u82 Z1329 82),(R u127 Z2840 127),Z3957,(R u82 Z1329 82)⟩⟩,⟨⟨Z460,(R u63 (R u31 Z1568 31) 63),(R u127 Z3164 127),Z4118⟩,⟨(R Z775 u95 95),(R (R Z2222 u99 99) u105 105),Z3610,(R Z775 u95 95)⟩,⟨(R u82 Z1114 82),(R (R Z2620 u55 55) u59 59),Z3881,(R u82 Z1114 82)⟩,⟨(R Z1392 u95 95),Z2898,Z4018,(R Z1392 u95 95)⟩⟩,⟨⟨Z548,(R Z1653 u95 95),(R u127 Z3248 127),Z4138⟩,⟨Z807,(R (R Z2300 u47 47) u61 61),Z3733,Z807⟩,⟨Z1192,(R Z2673 u50 50),Z3915,Z1192⟩,⟨Z1428,(R Z2961 u105 105),Z4038,Z1428⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1492,(R u127 Z3051 127),(R u97 Z4066 97)⟩,⟨Z654,(R (R Z2005 u99 99) u101 101),Z3317,Z654⟩,⟨Z950,(R u127 Z2418 127),Z3794,Z950⟩,⟨Z1268,Z2767,Z3940,Z1268⟩⟩,⟨⟨Z336,Z1539,Z3117,(R u97 Z4102 97)⟩,⟨Z751,Z2083,Z3458,Z751⟩,⟨(R u85 Z1051 85),Z2474,Z3858,(R u85 Z1051 85)⟩,⟨(R u31 Z1342 31),(R u127 Z2847 127),Z3964,(R u31 Z1342 31)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u63 (R u31 Z1573 31) 63),(R (R Z3198 u61 61) u64 64),Z4122⟩,⟨Z786,Z2233,Z3641,Z786⟩,⟨(R (R Z1152 u21 21) u55 55),(R (R Z2643 u99 99) u113 113),Z3900,(R (R Z1152 u21 21) u55 55)⟩,⟨Z1401,Z2909,Z4023,Z1401⟩⟩,⟨⟨Z565,(R Z1657 u95 95),(R u127 Z3253 127),Z4154⟩,⟨Z811,(R (R Z2323 u101 101) u105 105),Z3739,Z811⟩,⟨Z1212,Z2691,Z3919,Z1212⟩,⟨Z1437,Z2966,Z4045,Z1437⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1510,(R u127 Z3062 127),Z4074⟩,⟨Z671,Z2019,Z3323,Z671⟩,⟨Z970,(R u127 Z2428 127),Z3823,Z970⟩,⟨Z1288,Z2783,Z3946,Z1288⟩⟩,⟨⟨Z353,Z1548,Z3122,Z4108⟩,⟨Z757,(R (R Z2193 u47 47) u59 59),Z3489,Z757⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),Z2486,Z3862,(R u85 (R (R Z1074 u69 69) u81 81) 85)⟩,⟨Z1375,Z2859,Z3970,Z1375⟩⟩,⟨⟨Z518,Z1643,Z3209,Z4128⟩,⟨Z792,Z2255,Z3683,Z792⟩,⟨Z1161,Z2647,(R u97 Z3905 97),Z1161⟩,⟨Z1414,Z2920,Z4029,Z1414⟩⟩,⟨⟨Z590,(R u34 Z1815 34),(R u127 Z3258 127),Z4158⟩,⟨Z819,Z2329,Z3760,Z819⟩,⟨Z1217,(R (R Z2699 u100 100) u114 114),Z3925,Z1217⟩,⟨Z1444,Z2984,Z4050,Z1444⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1527,Z3086,(R u97 Z4082 97)⟩,⟨Z701,Z2045,Z3333,Z701⟩,⟨(R u82 Z997 82),(R Z2457 u47 47),Z3829,(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),(R (R Z2804 u102 102) u114 114),Z3951,(R u82 Z1316 82)⟩⟩,⟨⟨Z388,(R u63 (R u31 Z1560 31) 63),(R u127 Z3154 127),Z4112⟩,⟨Z768,(R (R Z2217 u99 99) u105 105),Z3553,Z768⟩,⟨(R u85 (R u82 Z1103 82) 85),Z2597,Z3874,(R u85 (R u82 Z1103 82) 85)⟩,⟨Z1387,(R (R Z2883 u55 55) u64 64),Z3977,Z1387⟩⟩,⟨⟨Z522,Z1649,Z3225,Z4132⟩,⟨Z797,(R (R Z2275 u100 100) u106 106),Z3718,Z797⟩,⟨(R u85 Z1168 85),Z2664,Z3909,(R u85 Z1168 85)⟩,⟨Z1424,(R (R Z2938 u59 59) u61 61),Z4033,Z1424⟩⟩,⟨⟨Z618,Z1929,(R u127 Z3292 127),Z4162⟩,⟨Z825,Z2341,Z3764,Z825⟩,⟨Z1226,(R (R (R Z2724 u21 21) u55 55) u61 61),Z3930,Z1226⟩,⟨(R u85 Z1478 85),Z2998,Z4055,(R u85 Z1478 85)⟩⟩⟩⟩,⟨⟨⟨⟨Z146,Z1483,(R u127 Z3045 127),Z4062⟩,⟨Z639,(R (R Z1984 u47 47) u55 55),(R u127 Z3297 127),Z639⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2380 u102 102) u106 106),Z3787,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1256 u17 17),Z2755,Z3937,(R Z1256 u17 17)⟩⟩,⟨⟨Z309,Z1535,Z3106,(R u97 Z4096 97)⟩,⟨Z721,Z2071,Z3436,Z721⟩,⟨(R u82 Z1009 82),Z2463,Z3840,(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),(R u127 Z2841 127),Z3959,(R u82 Z1331 82)⟩⟩,⟨⟨Z471,(R u63 (R u31 Z1569 31) 63),(R u127 Z3165 127),Z4119⟩,⟨(R Z776 u95 95),Z2223,Z3613,(R Z776 u95 95)⟩,⟨(R u82 Z1115 82),Z2627,Z3895,(R u82 Z1115 82)⟩,⟨(R Z1393 u95 95),Z2904,Z4019,(R Z1393 u95 95)⟩⟩,⟨⟨Z557,(R Z1654 u95 95),(R u127 Z3249 127),Z4139⟩,⟨Z808,(R (R Z2302 u47 47) u61 61),Z3735,Z808⟩,⟨Z1201,Z2678,Z3916,Z1201⟩,⟨Z1429,(R (R Z2963 u105 105) u113 113),Z4039,Z1429⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u85 Z1493 85),(R u127 Z3055 127),Z4068⟩,⟨Z660,(R Z2008 u101 101),Z3318,Z660⟩,⟨Z952,(R u127 Z2420 127),Z3801,Z952⟩,⟨Z1274,Z2768,Z3943,Z1274⟩⟩,⟨⟨Z346,Z1540,Z3118,Z4103⟩,⟨Z752,(R u34 Z2125 34),Z3460,Z752⟩,⟨(R u85 Z1058 85),Z2476,Z3859,(R u85 Z1058 85)⟩,⟨Z1369,(R u127 Z2849 127),Z3965,Z1369⟩⟩,⟨⟨Z512,(R u31 Z1574 31),(R (R Z3199 u61 61) u64 64),Z4123⟩,⟨Z787,Z2236,Z3675,Z787⟩,⟨(R u85 Z1156 85),(R (R Z2644 u99 99) u113 113),Z3901,(R u85 Z1156 85)⟩,⟨Z1402,Z2910,Z4024,Z1402⟩⟩,⟨⟨Z586,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z3254 127),Z4155⟩,⟨Z813,(R (R Z2324 u101 101) u105 105),Z3756,Z813⟩,⟨Z1213,(R (R Z2694 u100 100) u114 114),Z3922,Z1213⟩,⟨Z1438,Z2971,Z4046,Z1438⟩⟩⟩,⟨⟨⟨Z249,Z1516,(R u127 Z3063 127),Z4076⟩,⟨Z677,Z2020,Z3325,Z677⟩,⟨(R u18 Z981 18),Z2430,Z3826,(R u18 Z981 18)⟩,⟨(R u18 Z1290 18),Z2788,(R u97 Z3948 97),(R u18 Z1290 18)⟩⟩,⟨⟨Z377,Z1551,(R u127 Z3151 127),Z4109⟩,⟨Z759,(R (R Z2195 u47 47) u59 59),Z3495,Z759⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2499,Z3866,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1376,Z2872,Z3971,Z1376⟩⟩,⟨⟨Z519,Z1644,Z3210,Z4129⟩,⟨Z793,Z2268,Z3684,Z793⟩,⟨Z1162,Z2652,Z3906,Z1162⟩,⟨Z1415,(R (R Z2933 u59 59) u61 61),Z4030,Z1415⟩⟩,⟨⟨Z591,Z1854,(R u127 Z3260 127),Z4159⟩,⟨Z820,Z2332,Z3761,Z820⟩,⟨Z1222,Z2700,(R u97 Z3927 97),Z1222⟩,⟨Z1445,(R Z2989 u50 50),(R u97 Z4052 97),Z1445⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1528,(R (R Z3092 u59 59) u64 64),(R u97 Z4084 97)⟩,⟨Z703,Z2047,Z3335,Z703⟩,⟨(R u82 Z998 82),(R (R Z2458 u47 47) u64 64),Z3830,(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),(R (R Z2805 u102 102) u114 114),Z3952,(R u82 Z1319 82)⟩⟩,⟨⟨Z402,(R u63 (R u31 Z1562 31) 63),(R u127 Z3161 127),Z4113⟩,⟨(R Z771 u95 95),(R (R Z2218 u99 99) u105 105),Z3560,(R Z771 u95 95)⟩,⟨(R u85 (R u82 Z1107 82) 85),(R (R Z2615 u55 55) u59 59),Z3875,(R u85 (R u82 Z1107 82) 85)⟩,⟨(R Z1388 u95 95),(R (R Z2884 u55 55) u64 64),Z3979,(R Z1388 u95 95)⟩⟩,⟨⟨Z531,Z1650,Z3226,Z4135⟩,⟨Z804,Z2276,Z3719,Z804⟩,⟨(R u85 Z1171 85),Z2665,Z3912,(R u85 Z1171 85)⟩,⟨Z1425,Z2942,Z4034,Z1425⟩⟩,⟨⟨Z622,Z1958,(R u127 Z3293 127),Z4163⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2343,Z3765,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1228,(R (R (R Z2726 u21 21) u55 55) u61 61),Z3931,Z1228⟩,⟨Z1479,Z3004,Z4056,Z1479⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
