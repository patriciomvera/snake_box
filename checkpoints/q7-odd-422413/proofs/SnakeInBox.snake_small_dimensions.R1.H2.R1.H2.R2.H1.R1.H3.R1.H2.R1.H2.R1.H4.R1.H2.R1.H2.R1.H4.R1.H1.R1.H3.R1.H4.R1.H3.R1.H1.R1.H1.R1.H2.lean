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
private def s1951275 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35738221912093) (lf 16712016089) (lf 128658296356966)) (node (lf 50031738740763) (lf 132506252353681) (lf 3440943) (lf 50031738740763)) (node (lf 1417385) (lf 53332555817045) (lf 3424627) (lf 1417385)) (node (lf 1466419) (lf 139104396091627) (lf 117658348077086) (lf 1466419))) (node (node (lf 43433863536651) (lf 1441187618913386528) (lf 14020088513050138345532) (lf 43433863536651)) (node (lf 1302559) (lf 52232775721031) (lf 3277117) (lf 1302559)) (node (lf 7046897705) (lf 6510338139) (lf 3383707) (lf 7046897705)) (node (lf 4094107701) (lf 13577312605488510795824) (lf 1523770) (lf 4094107701))) (node (node (lf 5570224147) (lf 58829979607051) (lf 2040049) (lf 5570224147)) (node (lf 35736342749213) (lf 53332287348761) (lf 3490127) (lf 35736342749213)) (node (lf 7315365933) (lf 12986944728738332016672) (lf 128652524994576) (lf 7315365933)) (node (lf 101167352135830) (lf 16376553650) (lf 1835104) (lf 101167352135830))) (node (node (lf 118209782161559) (lf 1712209) (lf 3514795) (lf 118209782161559)) (node (lf 88521357631641) (lf 51133398212635) (lf 3514795) (lf 88521357631641)) (node (lf 1450033) (lf 66528037642343) (lf 138548666662936) (lf 1450033)) (node (lf 136901614280857) (lf 8121147479) (lf 126458199326806) (lf 136901614280857)))) (node (node (node (lf 11275534473) (lf 106115557187757) (lf 8389615675) (lf 138553901154406)) (node (lf 120409073885339) (lf 50033618231379) (lf 3162419) (lf 120409073885339)) (node (lf 1368103) (lf 68725718605909) (lf 3408249) (lf 1368103)) (node (lf 63225878470707) (lf 7584211023) (lf 136350046027806) (lf 63225878470707))) (node (node (lf 43433863667727) (lf 630857) (lf 1139544861982818492) (lf 43433863667727)) (node (lf 10551960966121102983190) (lf 103367511432038389123694614) (lf 3522881) (lf 10551960966121102983190)) (node (lf 15637749927) (lf 6376087639) (lf 3506559) (lf 15637749927)) (node (lf 12685058227) (lf 16175177937) (lf 131953878499386) (lf 12685058227))) (node (node (lf 1237015) (lf 5436448781) (lf 1974465) (lf 1237015)) (node (lf 35736342749201) (lf 53332287332377) (lf 3359063) (lf 35736342749201)) (node (lf 1941677) (lf 63229100089443) (lf 138548129792016) (lf 1941677)) (node (lf 35737953558553) (lf 68727597867123) (lf 1982578) (lf 35737953558553))) (node (node (lf 117659959279767) (lf 53331750412305) (lf 3490077) (lf 117659959279767)) (node (lf 88521357598865) (lf 67626072694811) (lf 3408231) (lf 88521357598865)) (node (lf 62126769446957) (lf 136904835915945) (lf 113260167282716) (lf 62126769446957)) (node (lf 1414197357230645274) (lf 7986896951) (lf 136353804124246) (lf 1414197357230645274)))) (node (node (node (lf 11543904397) (lf 139100906021021) (lf 8255266907) (lf 138554169589866)) (node (lf 119859250954395) (lf 12470512453668838203410) (lf 3408183) (lf 119859250954395)) (node (lf 100617059377319) (lf 68725987057741) (lf 3187075) (lf 100617059377319)) (node (lf 102816619602099) (lf 7449960495) (lf 128654538260526) (lf 102816619602099))) (node (node (lf 113811198828687) (lf 56630687948871) (lf 974959) (lf 113811198828687)) (node (lf 88521357615255) (lf 14497276054) (lf 3227973) (lf 88521357615255)) (node (lf 15772115117) (lf 6376054815) (lf 86871082516496) (lf 15772115117)) (node (lf 9002857885867424759956) (lf 67627683438675) (lf 1572928) (lf 9002857885867424759956))) (node (node (lf 47830836371475) (lf 100949364644900102929465414) (lf 3187075) (lf 47830836371475)) (node (lf 53328528777241) (lf 136904298930391) (lf 3391835) (lf 53328528777241)) (node (lf 1360147563827027982) (lf 61029808365639) (lf 1245208) (lf 1360147563827027982)) (node (lf 66524816023593) (lf 13724936101522781667380) (lf 123159127523406) (lf 66524816023593))) (node (node (lf 1269787) (lf 62128917192777) (lf 3473695) (lf 1269787)) (node (lf 123705863954577) (lf 104576584825608357357895706) (lf 3309933) (lf 123705863954577)) (node (lf 97318524526737) (lf 109412288176133265261609034) (lf 128653330300956) (lf 97318524526737)) (node (lf 12550824091) (lf 2039929) (lf 131956025983066) (lf 12550824091)))) (node (node (node (lf 43432789811215) (lf 1581121) (lf 68727329366077) (lf 136355683172466)) (node (lf 85837127663781805736280076) (lf 7852499029) (lf 3359035) (lf 85837127663781805736280076)) (node (lf 100067236446375) (lf 139103053766813) (lf 3416479) (lf 100067236446375)) (node (lf 133053390684339) (lf 1974385) (lf 123157516910646) (lf 133053390684339))) (node (node (lf 7674638256168252850312) (lf 5973352521) (lf 2072825) (lf 7674638256168252850312)) (node (lf 87971601760398) (lf 53332287348821) (lf 3342663) (lf 87971601760398)) (node (lf 15704998060) (lf 53332287299617) (lf 113259361976336) (lf 15704998060)) (node (lf 11437512780695877238806) (lf 111830139851395719213236274) (lf 138551351017536) (lf 11437512780695877238806))) (node (node (lf 47832447049751) (lf 1704143) (lf 3326211) (lf 47832447049751)) (node (lf 35736342700049) (lf 136354476007576) (lf 3408225) (lf 35736342700049)) (node (lf 11879702671) (lf 1900775) (lf 126454038577176) (lf 11879702671)) (node (lf 101717107974297) (lf 138555110105330) (lf 133054732320846) (lf 101717107974297))) (node (node (lf 50031738724379) (lf 101553901350691461164236816) (lf 3260709) (lf 50031738724379)) (node (lf 106113677893777) (lf 14765744282) (lf 3482023) (lf 106113677893777)) (node (lf 132503030849681) (lf 1933547) (lf 138548935098396) (lf 132503030849681)) (node (lf 68723839311931) (lf 13872496543863466164280) (lf 128657893703776) (lf 68723839311931))))) (node (node (node (node (lf 1543626759) (lf 68723839311901) (lf 8389615731) (lf 131956831289446)) (node (lf 50031738707987) (lf 131956429430990) (lf 3457327) (lf 50031738707987)) (node (lf 1482921) (lf 53332555817037) (lf 3309941) (lf 1482921)) (node (lf 32439284441139) (lf 138554573168812) (lf 119857371365406) (lf 32439284441139))) (node (node (lf 25840603750407) (lf 1441187618644951072) (lf 16980549869) (lf 25840603750407)) (node (lf 18144022454287) (lf 103367511432038939215151174) (lf 3350935) (lf 18144022454287)) (node (lf 11879653543) (lf 6510338135) (lf 3408255) (lf 11879653543)) (node (lf 3825639445) (lf 13577312605488242360368) (lf 113262180548666) (lf 3825639445))) (node (node (lf 3422773267) (lf 12175328513094859710474) (lf 2040033) (lf 3422773267)) (node (lf 53328528793629) (lf 66526426882121) (lf 3539279) (lf 53328528793629)) (node (lf 1450157) (lf 12986944727638820388896) (lf 131951059927056) (lf 1450157)) (node (lf 101167352037526) (lf 16376553650) (lf 1884262) (lf 101167352037526))) (node (node (lf 118209782210711) (lf 53331750412365) (lf 3547567) (lf 118209782210711)) (node (lf 88521357631633) (lf 67626206978075) (lf 3539297) (lf 88521357631633)) (node (lf 35737416622097) (lf 66528037642313) (lf 86871887822876) (lf 35737416622097)) (node (lf 1531963) (lf 8121147447) (lf 128657222615126) (lf 1531963)))) (node (node (node (lf 1006739467) (lf 106115557187741) (lf 8255332459) (lf 131957099724906)) (node (lf 120409073901723) (lf 63228026216531) (lf 3277107) (lf 120409073901723)) (node (lf 56628540153895) (lf 68725718605901) (lf 3424633) (lf 56628540153895)) (node (lf 63225878437907) (lf 7584210991) (lf 138549069316126) (lf 63225878437907))) (node (node (lf 96217938927759) (lf 178126521466952) (lf 1007735) (lf 96217938927759)) (node (lf 10551960966121102983182) (lf 1769687) (lf 3547567) (lf 10551960966121102983182)) (node (lf 15637815465) (lf 6376087631) (lf 3539327) (lf 15637815465)) (node (lf 12148170901) (lf 1085497268139327664) (lf 133053390143546) (lf 12148170901))) (node (node (lf 47830836387863) (lf 1695823) (lf 1843393) (lf 47830836387863)) (node (lf 53328528793617) (lf 66526963769417) (lf 3424599) (lf 53328528793617)) (node (lf 12684992653) (lf 194620672491619) (lf 85772107743256) (lf 12684992653)) (node (lf 66524816023607) (lf 66528306159701) (lf 2031736) (lf 66524816023607))) (node (node (lf 119307280507029) (lf 62127843434513) (lf 3359007) (lf 119307280507029)) (node (lf 106113677910169) (lf 67626072629275) (lf 3457383) (lf 106113677910169)) (node (lf 62126769446953) (lf 136355549880488) (lf 117658213859356) (lf 62126769446953)) (node (lf 1414197357163462682) (lf 7986798679) (lf 138552827412566) (lf 1414197357163462682)))) (node (node (node (lf 11544002701) (lf 106115557138589) (lf 8255266875) (lf 133057014022256)) (node (lf 119859250970779) (lf 5973385299) (lf 3424567) (lf 119859250970779)) (node (lf 127005338443943) (lf 68725987057693) (lf 3219847) (lf 127005338443943)) (node (lf 133603213615283) (lf 7449927759) (lf 131953073193006) (lf 133603213615283))) (node (node (lf 95668115996815) (lf 47834057990151) (lf 974943) (lf 95668115996815)) (node (lf 87421577519247) (lf 14497276054) (lf 3293509) (lf 87421577519247)) (node (lf 15772115119) (lf 6375989279) (lf 102264245534736) (lf 15772115119)) (node (lf 1499191) (lf 63228563054643) (lf 117660629778496) (lf 1499191))) (node (node (lf 47832446984211) (lf 100949364644900102929465358) (lf 3195139) (lf 47832446984211)) (node (lf 35736342732817) (lf 123709622509721) (lf 3490139) (lf 35736342732817)) (node (lf 11142328842871013425166) (lf 108203214782563847118798918) (lf 113259898847256) (lf 11142328842871013425166)) (node (lf 66524816023577) (lf 13724936103172250435636) (lf 126457662455886) (lf 66524816023577))) (node (node (lf 17044376608779) (lf 53331750363153) (lf 3490079) (lf 17044376608779)) (node (lf 123708011454623) (lf 104576584825607806998102042) (lf 3285391) (lf 123708011454623)) (node (lf 106114751783081) (lf 13355992209000642732130) (lf 131951865233436) (lf 106114751783081)) (node (lf 103366643826842) (lf 66528306077785) (lf 133055537627226) (lf 103366643826842)))) (node (node (node (lf 43433863553039) (lf 35738222010401) (lf 14020088513050675347548) (lf 138554706460786)) (node (lf 6936696433977169445004) (lf 7852433429) (lf 3391803) (lf 6936696433977169445004)) (node (lf 126455515512999) (lf 139103322218653) (lf 3441021) (lf 126455515512999)) (node (lf 1482805) (lf 62129722695761) (lf 126456051843126) (lf 1482805))) (node (node (lf 1543675923) (lf 50033081294923) (lf 2072817) (lf 1543675923)) (node (lf 87421510402190) (lf 66526426882133) (lf 3342667) (lf 87421510402190)) (node (lf 15704998062) (lf 12986944728738600517712) (lf 117657408552976) (lf 15704998062)) (node (lf 101717107957911) (lf 111830139851395168316571698) (lf 1687630) (lf 101717107957911))) (node (node (lf 84023517546404981246148614) (lf 13960339598) (lf 3350935) (lf 84023517546404981246148614)) (node (lf 53328528744465) (lf 1794139) (lf 3440993) (lf 53328528744465)) (node (lf 97318524477583) (lf 15571148966) (lf 131951596797976) (lf 97318524477583)) (node (lf 106115288719529) (lf 138555110105268) (lf 136353267253326) (lf 106115288719529))) (node (node (lf 32437673615379) (lf 132506252353743) (lf 3309861) (lf 32437673615379)) (node (lf 106113677861009) (lf 14765744282) (lf 3506545) (lf 106113677861009)) (node (lf 106114751766673) (lf 1941613) (lf 102265185058846) (lf 106114751766673)) (node (lf 68723570860085) (lf 13872496543863466033208) (lf 131956428636256) (lf 68723570860085))))) (node (node (node (node (lf 4764917767) (lf 95509714816837451367415836) (lf 8389615723) (lf 133056342933606)) (node (lf 102815008792731) (lf 123159329751184) (lf 3506479) (lf 102815008792731)) (node (lf 1482925) (lf 68725987057755) (lf 3252619) (lf 1482925)) (node (lf 63225878454323) (lf 7584211051) (lf 131951999451166) (lf 63225878454323))) (node (node (lf 43432789794823) (lf 12953559201) (lf 16980549853) (lf 43432789794823)) (node (lf 18144022421519) (lf 103367511432038939215151126) (lf 3375425) (lf 18144022421519)) (node (lf 12416524455) (lf 6510338127) (lf 3441023) (lf 12416524455)) (node (lf 7852204085) (lf 16175177961) (lf 119859250413626) (lf 7852204085))) (node (node (lf 99516339658901) (lf 5436448843) (lf 2040001) (lf 99516339658901)) (node (lf 35736342749209) (lf 66526426882073) (lf 3244369) (lf 35736342749209)) (node (lf 1548461) (lf 15101305049) (lf 133050571571216) (lf 1548461)) (node (lf 100617260679318) (lf 1990834) (lf 1917034) (lf 100617260679318))) (node (node (lf 100066162573463) (lf 53331750412361) (lf 3383707) (lf 100066162573463)) (node (lf 106113677910173) (lf 67626072694859) (lf 3309923) (lf 106113677910173)) (node (lf 62126769446959) (lf 66528037642281) (lf 105563585773596) (lf 62126769446959)) (node (lf 1414197357230645298) (lf 7986896999) (lf 131955757547606) (lf 1414197357230645298)))) (node (node (node (lf 1812062219) (lf 103916399665309) (lf 8255332443) (lf 133056611369066)) (node (lf 102265185861787) (lf 50033618214931) (lf 3326259) (lf 102265185861787)) (node (lf 56628540203047) (lf 68725718605853) (lf 3449251) (lf 56628540203047)) (node (lf 11289668611578937106450) (lf 7449960551) (lf 1425454) (lf 11289668611578937106450))) (node (node (lf 113810124972175) (lf 47834058006599) (lf 1007727) (lf 113810124972175)) (node (lf 10551960966121102950414) (lf 14497276054) (lf 3178821) (lf 10551960966121102950414)) (node (lf 12550791341) (lf 6376087583) (lf 83572547584016) (lf 12550791341)) (node (lf 16443154611) (lf 1990771) (lf 136351925076026) (lf 16443154611))) (node (node (lf 47832447000599) (lf 44535523139599) (lf 1135043461647171776) (lf 47832447000599)) (node (lf 53330676293663) (lf 53332287234073) (lf 3490135) (lf 53330676293663)) (node (lf 1433647) (lf 194621209395299) (lf 102264782405656) (lf 1433647)) (node (lf 66524279136281) (lf 66528306159669) (lf 2064508) (lf 66524279136281))) (node (node (lf 7969822190145161576596) (lf 62128917192781) (lf 3408159) (lf 7969822190145161576596)) (node (lf 123705863954585) (lf 104576584825608357357961290) (lf 3539303) (lf 123705863954585)) (node (lf 62126769446929) (lf 1925227) (lf 119857237147676) (lf 62126769446929)) (node (lf 12685107379) (lf 7986798647) (lf 123159932829786) (lf 12685107379)))) (node (node (node (lf 1171471) (lf 106115557073053) (lf 8255135803) (lf 136355548954736)) (node (lf 1286173) (lf 6241820755) (lf 3522871) (lf 1286173)) (node (lf 127005875314855) (lf 139103322218715) (lf 3375485) (lf 127005875314855)) (node (lf 133603213631667) (lf 7449927727) (lf 1490998) (lf 133603213631667))) (node (node (lf 6493974569610265067656) (lf 12027736546106405347334) (lf 909407) (lf 6493974569610265067656)) (node (lf 87971601793174) (lf 1761430) (lf 3342661) (lf 87971601793174)) (node (lf 12483674284) (lf 1843297) (lf 105562780467216) (lf 12483674284)) (node (lf 11437512781245968695318) (lf 111830139851395719213367378) (lf 123158187999296) (lf 11437512781245968695318))) (node (node (lf 30238650327047) (lf 100949364644900102929432590) (lf 3260675) (lf 30238650327047)) (node (lf 53328528777233) (lf 136904298930329) (lf 3318163) (lf 53328528777233)) (node (lf 1360147563759845390) (lf 108203214782563847118569510) (lf 117657945423896) (lf 1360147563759845390)) (node (lf 94298575369917379513745432) (lf 139104933028083) (lf 128656685744206) (lf 94298575369917379513745432))) (node (node (lf 32437673631771) (lf 62128917192721) (lf 3522847) (lf 32437673631771)) (node (lf 88521223381137) (lf 1802459) (lf 3375473) (lf 88521223381137)) (node (lf 97318524493969) (lf 13355992209000642732106) (lf 133051376877596) (lf 97318524493969)) (node (lf 1548349) (lf 66527500640313) (lf 138553095848026) (lf 1548349)))) (node (node (node (lf 25840603750411) (lf 1441187618913452080) (lf 14020088513050675347516) (lf 138555109113976)) (node (lf 8117414157133615939732) (lf 1761367) (lf 3506491) (lf 8117414157133615939732)) (node (lf 126456052383911) (lf 138553499295962) (lf 3473789) (lf 126456052383911)) (node (lf 3825639475) (lf 13577312605488510992464) (lf 133053121708086) (lf 3825639475))) (node (node (lf 1812127763) (lf 58829979639883) (lf 2072801) (lf 1812127763)) (node (lf 1318945) (lf 53332287348809) (lf 3440975) (lf 1318945)) (node (lf 3288702989) (lf 12986944728738600517664) (lf 123154966773776) (lf 3288702989)) (node (lf 828762948696850582) (lf 1999091) (lf 1753174) (lf 828762948696850582))) (node (node (lf 100615985504407) (lf 13960339598) (lf 3449251) (lf 100615985504407)) (node (lf 53330676293657) (lf 67626206978131) (lf 3473761) (lf 53330676293657)) (node (lf 11745419407) (lf 1892518) (lf 133051108442136) (lf 11745419407)) (node (lf 106115288719513) (lf 8121147507) (lf 138552290541646) (lf 106115288719513))) (node (node (lf 50029859659795) (lf 123709085573265) (lf 3326245) (lf 50029859659795)) (node (lf 434221) (lf 1794202) (lf 3359091) (lf 434221)) (node (lf 106114751733905) (lf 68727060930667) (lf 1294366) (lf 106114751733905)) (node (lf 68723570860061) (lf 13872496543862660726840) (lf 136354475212896) (lf 68723570860061))))) (node (node (node (node (lf 92919001391241) (lf 106115557187765) (lf 8389615707) (lf 136354877866086)) (node (lf 120407194837147) (lf 131956429430928) (lf 3522863) (lf 120407194837147)) (node (lf 12081004712) (lf 53332555816989) (lf 3375481) (lf 12081004712)) (node (lf 32439284424723) (lf 7584211047) (lf 133051511095326) (lf 32439284424723))) (node (node (lf 43433863536647) (lf 869298094524989600) (lf 139104664527069) (lf 43433863536647)) (node (lf 17044242358287) (lf 103367511432038939215052822) (lf 3440961) (lf 17044242358287)) (node (lf 11342766217) (lf 6510338079) (lf 3473791) (lf 11342766217)) (node (lf 7852236853) (lf 132507057856721) (lf 128655343566906) (lf 7852236853))) (node (node (lf 12080840853) (lf 7315529805) (lf 1974497) (lf 12080840853)) (node (lf 53328528793625) (lf 66526963769429) (lf 3293523) (lf 53328528793625)) (node (lf 1417357) (lf 15101305041) (lf 136349106503696) (lf 1417357)) (node (lf 1515577) (lf 2007157) (lf 1966192) (lf 1515577))) (node (node (lf 117659959230615) (lf 62128917192783) (lf 3211543) (lf 117659959230615)) (node (lf 123705863954589) (lf 50033349713947) (lf 3359079) (lf 123705863954589)) (node (lf 62125695688721) (lf 136905372803303) (lf 1277980) (lf 62125695688721)) (node (lf 11585104750433446281242) (lf 7986896983) (lf 133055269191766) (lf 11585104750433446281242)))) (node (node (node (lf 5033385995) (lf 139100906021037) (lf 8255332411) (lf 136355146301546)) (node (lf 119857371906203) (lf 63228026183699) (lf 3359031) (lf 119857371906203)) (node (lf 56628540137479) (lf 68725987057749) (lf 3539321) (lf 56628540137479)) (node (lf 11289920813158069854226) (lf 7449960527) (lf 126455514972206) (lf 11289920813158069854226))) (node (node (lf 113811198713999) (lf 56630687899719) (lf 1007711) (lf 113811198713999)) (node (lf 10551960965571011592206) (lf 14497276054) (lf 3195205) (lf 10551960965571011592206)) (node (lf 15772016813) (lf 6376054863) (lf 85771570872336) (lf 15772016813)) (node (lf 16443187381) (lf 65428794531891) (lf 138550948364346) (lf 16443187381))) (node (node (lf 30238650327059) (lf 43435743043599) (lf 3162371) (lf 30238650327059)) (node (lf 35736342732825) (lf 66526963769369) (lf 3359067) (lf 35736342732825)) (node (lf 1360147563827028006) (lf 1892455) (lf 105563317338136) (lf 1360147563827028006)) (node (lf 66524816023605) (lf 68727597867061) (lf 119860592590926) (lf 66524816023605))) (node (node (lf 7969822190145161576584) (lf 53331750395921) (lf 3440927) (lf 7969822190145161576584)) (node (lf 106113677910161) (lf 104576584825608357357961242) (lf 3457387) (lf 106113677910161)) (node (lf 106114751783085) (lf 59930565173323) (lf 123155772080156) (lf 106114751783085)) (node (lf 103916399648923) (lf 7986667575) (lf 128657491050586) (lf 103916399648923)))) (node (node (node (lf 25840603766799) (lf 9298010295745849426076) (lf 2072701) (lf 138554572243056)) (node (lf 85837127663781805736280084) (lf 5973385237) (lf 3309881) (lf 85837127663781805736280084)) (node (lf 127005875364007) (lf 123709890977949) (lf 3391869) (lf 127005875364007)) (node (lf 102266796671155) (lf 7449731119) (lf 117659958689846) (lf 102266796671155))) (node (node (lf 7674638256168252850316) (lf 5436416071) (lf 1720442135784570974) (lf 7674638256168252850316)) (node (lf 87971601793166) (lf 1777753) (lf 3211591) (lf 87971601793166)) (node (lf 15704899756) (lf 53332555800657) (lf 1179664) (lf 15704899756)) (node (lf 11437512781245968597014) (lf 111830139851395719213367346) (lf 136352327729216) (lf 11437512781245968597014))) (node (node (lf 47830836371463) (lf 100949364644899552838074382) (lf 3293443) (lf 47830836371463)) (node (lf 53330676293661) (lf 136354476007638) (lf 3375457) (lf 53330676293661)) (node (lf 11879702695) (lf 108203214782563297027211302) (lf 123155503644696) (lf 11879702695)) (node (lf 106115288719541) (lf 136905641320629) (lf 131955220676686) (lf 106115288719541))) (node (node (lf 50029859676187) (lf 101553901283135817486237712) (lf 3178789) (lf 50029859676187)) (node (lf 106113677893785) (lf 14765744282) (lf 3457393) (lf 106113677893785)) (node (lf 106114751783057) (lf 13355992209000575549514) (lf 136349911810076) (lf 106114751783057)) (node (lf 35738222026781) (lf 13872496543863466164312) (lf 126458870415456) (lf 35738222026781)))) (node (node (node (lf 43432789794827) (lf 1441187618913452064) (lf 14020088513050675216444) (lf 43432789794827)) (node (lf 8117414157133615939724) (lf 52232775721043) (lf 3522875) (lf 8117414157133615939724)) (node (lf 3825606697) (lf 138553499295900) (lf 3359103) (lf 3825606697)) (node (lf 4094074931) (lf 13577312605488510992432) (lf 136351656640566) (lf 4094074931))) (node (node (lf 3422740499) (lf 50033081278475) (lf 2072769) (lf 3422740499)) (node (lf 18144022470673) (lf 66526963769431) (lf 3457359) (lf 18144022470673)) (node (lf 7315267629) (lf 12986944728738600452128) (lf 126453501706256) (lf 7315267629)) (node (lf 101167352135846) (lf 16376553650) (lf 1785946) (lf 101167352135846))) (node (node (lf 118208171548823) (lf 1695886) (lf 3482023) (lf 118208171548823)) (node (lf 53330676293649) (lf 51133398278171) (lf 3490145) (lf 53330676293649)) (node (lf 96768768655502) (lf 1908841) (lf 136349643374616) (lf 96768768655502)) (node (lf 136902151184567) (lf 8121147495) (lf 123159664394326) (lf 136902151184567))) (node (node (lf 50029859659787) (lf 132505178595473) (lf 3359023) (lf 50029859659787)) (node (lf 160532187676712) (lf 1810525) (lf 3391859) (lf 160532187676712)) (node (lf 8855234388183685070992) (lf 13429734148749316948012) (lf 113260301500446) (lf 8855234388183685070992)) (node (lf 68723839311925) (lf 16712114393) (lf 138553498501216) (lf 68723839311925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c1c4832504a1 0xe1c1c485d28c3f 0x180c1c5858e8ba7 0xe1c1ca85928b1f) (w 0x1484273458f8b1e 0x11ae290846a89cf 0x1292310c50d0901 0xb3c2ad46238a42)) (q (w 0x12a2312c6150bf6 0x143428544a988c6 0x11fa253c4a70c4f 0x143426d46298a42) (w 0xfda285c50b09b7 0x135a315c36107be 0x18be056862d88d6 0x1196232851f086d))) (q (q (w 0x135a318c5210a0d 0x148428f46338a42 0x18de21b84d70c6b 0x148424c46398682) (w 0x14fa31dc4d70933 0x13aa31ec60304ea 0x18fe1ab84eb88be 0x11fa31ac6350a0d)) (q (w 0x18c4247447f8c46 0x108e2118378891f 0x13d2318c12906d5 0x1712320c51f0a42) (w 0x118c23a44238846 0x1916086814e8c87 0x88a323c62909e9 0x14a421b464982ca)))) (q (q (q (w 0x10dc231852a8c97 0x1240e0447588ea 0xf7c1f085e08c9b 0xe141c686028c9f) (w 0x181c1f585e88ca3 0x204055464f8c9e 0x166a32ac0cd0ca7 0x181a32bc3df07c6)) (q (w 0x195e32b859f07da 0x88c1a083f50745 0xfd625284d709ea 0x63c23b85110911) (w 0x6bc1ed448981fe 0xf3c0fd841c835f 0xf3e24c84a483f7 0x136232cc38106f1))) (q (q (w 0x2e232dc5170a32 0xc405b465d80be 0x198627084de8cbf 0x130225fc4f9097d) (w 0x117424944c189c2 0x133e29084ce88bb 0x101c2d7466389ae 0x2242df46658b4a)) (q (w 0x126e28c849a8ccf 0x199c2d0446d88da 0x8ac22d84b48ccf 0x149421b466988fa) (w 0x120e22f84828a4b 0x19ae2e083230b79 0x132a336c32f0b79 0x19c6237866f8a1a))))) (q (q (q (q (w 0x121a264c5210991 0x19ce0a9848788c6 0x11ca33ac5190a2d 0x4a4083447388c2) (w 0x118426f833e8cef 0x19e6201841e88c3 0x162233dc4ad0455 0x11f22c0c58107c2)) (q (w 0x12d422dc0ff08b6 0x16fa0d1c22b0346 0x135a23ec5c10642 0x16fa2c4c1530c52) (w 0x1464268467d8116 0x124e310849289a3 0x18862e183870b8d 0x19fe2be83310b79))) (q (q (w 0x1a060fc81f70af1 0x10dc11086230a3d 0x1a0e1a485f88c47 0x1a161c683870c15) (w 0x2b2294c4e10a51 0x117c27b447588ea 0x182c1c8859288bf 0xe2c1c2859089ef)) (q (w 0xc342f644f789ee 0xe7a2c8c56f0bfe 0x143428045938c8e 0x13f629084fc8a03) (w 0x2d2286c3270af9 0x1702290c05f01c2 0x141c1fe450d8a1a 0x1a1e19285ba8c8f)))) (q (q (q (w 0x14221a1c63b0685 0xf3c0f345098cea 0x124e2498154879f 0x11dc288c511089d) (w 0x14ca31dc0ff0002 0x14ce2d1857b005a 0x13a2344c51909fd 0x1072274c4ff0a32)) (q (w 0x11fc11044ff83ea 0x6040de447f82a2 0x113c00041bd8212 0x50c09c444f88a2) (w 0x6240f5445182be 0x118c24f468b885e 0x4d40a4837888c7 0x1a3602480ba893f))) (q (q (w 0xff21abc10d06ad 0xd841fe468f8a16 0x16c40e585ca8d23 0x170234ac5950d27) (w 0x164c0a846878d0e 0x13be27c84ee8b27 0x6da27cc4330d21 0xdf421046918212)) (q (w 0x143e339850e8d2f 0xbf21bac4ef06e9 0x2cc12f46738166 0x5241c140b385fa) (w 0x120c0a8469986f2 0x9f4016825a8d37 0x1a76018825e84fb 0x13e234fc27b04b1)))))) (q (q (q (q (q (w 0x13e621a810d0a1e 0xd741ac81290231 0x73427c85c30233 0xb442ca85510b96) (w 0xaac031805f056e 0x97c00a858d056a 0x163434f85c702ce 0x16f413e85370d3a)) (q (w 0x16f20e6c5bf0652 0x46a27cc5bf0652 0x714287c1c1024a 0x428884ac8d43) (w 0x61c31d44ad8456 0xcac2dd41838306 0xb4415541878b7e 0x7160ca81c48a23))) (q (q (w 0x6fa31dc66d0b75 0x19a407f411b8236 0x19b618a82f48cd3 0xd02059c0b30399) (w 0x138427d41cd84ea 0xf3e1e7822089f7 0x10ac05486710549 0x18b419e46a3885e)) (q (w 0xf12353c0a90d4b 0x45c1ae46a9832a 0x10dc31a83fa822f 0xcf231ac3dd0792) (w 0x134429146378c6e 0x1ab621b82ed0d57 0x8ee11d823f0959 0xdc211fc46d03d1)))) (q (q (q (w 0xdc6202838506fa 0x12b2236c0810151 0xbc2144c28d0512 0x1abe208823d00ee) (w 0xcf2316c62d0681 0x12ea331c2ef0cc6 0x412184590946 0x12ee07480b88487)) (q (w 0xcf226fc4fb09bd 0x2a2265c4cb09b6 0x99c1ce44db8c5a 0x10dc29484cc89f7) (w 0x1ac629184368a53 0x18da359c3130c6d 0x146429146b5860a 0x146621b85178a2e))) (q (q (w 0x12d411545238836 0x1ad620386b4896b 0x147e28f86330675 0x14aa266c4e10999) (w 0x10dc0f5863388c6 0x125625584948d6f 0x6d621b81b50a56 0x107621b85170839)) (q (w 0xe82255c2b70555 0x164054451784ce 0x190632084368d73 0xd72258c4b10455) (w 0xb62318c3590c62 0x1aee15582b500c2 0xf6a259c4b30455 0x1af61de83c5035a))))) (q (q (q (q (w 0x10da35fc50b07ed 0x1384269451f8a3e 0x79c319843689a7 0x10dc35582ee8c67) (w 0x1b0611882508d57 0x7ea30fc2310c3d 0xcb423641fb8812 0x1956193865488db)) (q (w 0x136a35ac3210d69 0xc8433144db864e 0x115e22b80008cc7 0x222cc4590001) (w 0x1154000445388a6 0x115623b80fe8003 0x3fa23bc47901fd 0x12bc11540ff88f6))) (q (q (w 0x11e629584368457 0x11a221bc527086d 0x144c229446989c2 0x8ae289822a88a7) (w 0x223dc5050961 0x13cc23b400189e6 0x12be26a84c688ef 0x12ca22bc4d508ad)) (q (w 0x128c24644b189aa 0x11662518458891b 0x12c2251c3310d71 0x95a259c2c30576) (w 0x12fc17982a9014e 0x149421b84d10cde 0x13941a644c78d62 0xe3411e86c0869b)))) (q (q (q (w 0x1386284862a89ab 0xe82279c08f03e5 0x14422c45058c82 0xf02284c0ad00ae) (w 0x129c1fe43c187b6 0xdf428242238446 0xabe03082ae87b7 0x2a217bc07105ed)) (q (w 0x87a253c64b08e6 0xdbc20d45058952 0xdbe33a82ed076a 0x13c2289c1810c99) (w 0xdfe0a0837f0962 0x107212ec01504b9 0x3b432e441d86fa 0x149e02480b889e3))) (q (q (w 0xe72295c6410739 0x8f4356464d86fa 0x99c28f465d871e 0x1034325451f8712) (w 0xdf420d46ad87ba 0xff40d283d08d73 0x196c19e43d187ee 0x1ae232dc41f07fb)) (q (w 0x83c09b46c18792 0x1b0e1af8358841f 0xa8a362c1f90c45 0x50c09b46c78462) (w 0xde409883828d93 0x1186230864a8d97 0x1b1a366c1f9043d 0xe4c29483e50516))))))) (q (q (q (q (q (q (w 0x1932294c3e7081a 0x8a411a464d84ce 0xf422c82430972 0xbb41778005001e) (w 0x1422007c2a50546 0x8d201ec0ab00e6 0x1615282a3000a 0x3e206828b001d)) (q (w 0xcf2039c3c90cf1 0x8ac25b42298a16 0x5a40b5845a8457 0x5ae02c80ac82d3) (w 0x2a20cec19d0911 0x11b211ac2a505d2 0x133c007424380b2 0xf9c19e84d70992))) (q (q (w 0xbbe1b38358801f 0x140a1b3c1810775 0x137c1a044898962 0x12e615f8340896f) (w 0xe8a267c6bf0681 0x142613a81cd09be 0xa8a285c28b0549 0x123425a46798516)) (q (w 0x118c0f4418d831a 0x5fe0a1817e891b 0x196a35fc199037d 0x68a363c31301aa) (w 0x47c09e8249052e 0xaca09ec099012e 0x101434b41a385a6 0x87c0d2841e852f)))) (q (q (q (w 0x22c17e41a583fe 0x1a5e07380b68567 0x12241e846cf810a 0x122620486c487a3) (w 0x88e0b283610445 0x142a094c1290239 0xcb4055450b87ce 0x3542b146c580ee)) (q (w 0x13a627483b48ac7 0x17fa1b9c4ef06e5 0x40409c437186e2 0x65a09cc451023a) (w 0x65e1e283bd035a 0x19cc23e41ad8b92 0xad433544518a1a 0x1a2a228c4510ce7))) (q (q (w 0x159c2e480d10686 0xadc13085a1032e 0x1c4045808705fe 0xbf417a82ab04b6) (w 0x17c03185510b2a 0x1434339866b0d0e 0x65e22885c108fa 0x53a12dc1990381)) (q (w 0xf541de4343890e 0x83e10781f287ab 0x164a228c3290b7d 0xa423a447d82ca) (w 0x15fc03a85688a1b 0x99c129457f8b46 0xd4c1d884648b27 0xfac26484e70546))))) (q (q (q (q (w 0xa2c33143b18462 0x19ce09681068cd7 0xfea0d7c1af077d 0x9d42eb42298452) (w 0xc1c2bc43bf84d2 0x3b405c43fb860a 0x1a2e03182b48d0f 0xac29b46d18b2a)) (q (w 0x198e18286628da7 0x19f436ac2fd0b7d 0x15b418985f48daf 0xf242a243fb87f6) (w 0x50c083456d8a92 0x132e265850a8287 0x41a36cc0070071 0x1b2c2e24207840e))) (q (q (w 0x1b7609985c48db7 0x11921fdc3fb0b21 0xe2c1d1459187be 0x1b7e133833e8747) (w 0x594370c361073d 0x102c23246e3872a 0x1b9e11e82f08dcb 0xd4a17cc08905f1)) (q (w 0x14aa1a9c3e509d2 0xda41ad44e986fa 0x14ae204843686d3 0x102c1a4863f086d) (w 0xafc16285568c7f 0x157c16085fc8aaf 0xb3c2aa45578aae 0x15562ab85e90bbe)))) (q (q (q (w 0x18c2abc2b50b79 0x1ba60c881068bfb 0x141a375c69d0b75 0x164631583870b22) (w 0x16f2059c0b3032d 0xb42be46ed80c6 0x13ee1c484fa805b 0x1aba285c3290a15)) (q (w 0xcac26a46af8656 0x194e196865289ab 0x5aa33cc3e70cf1 0xe242c9416b8662) (w 0x1b0620586c08b27 0x1972294c32b0a51 0xe14274465d8822 0x18fe1c6863e89d3))) (q (q (w 0x131a1d8c3970761 0xc8400744c78666 0xca61948678801f 0x1b7a2c9c3250b25) (w 0xe3c3264679864a 0x11f61c5847c8c9b 0x147a31ac4030c69 0xcac32e4325864a)) (q (w 0x13a620284e88a3f 0xec231fc3e50c7d 0x7dc31143b1865e 0xf9c372465d8826) (w 0x17fc06185788dbf 0x19a60a086688dcb 0x1bbe2ee82690a91 0x15a629782690ad1)))))) (q (q (q (q (q (w 0x76e0ed81d7020d 0x7021aac23106a9 0xc7c17a46f18352 0x1bd61b5835a8de7) (w 0x84e1098215020d 0x2d237bc3c90d8d 0x9ac2e846f980ba 0x55c0df46fb8a7a)) (q (w 0x6fe2fe85bc82af 0x1bf62f383c90bd5 0x76a37fc23d06ed 0x41409b41db825a) (w 0x1c0e03081c08e03 0x6ba382c2ff05e9 0x12820d7c1df032a 0x5f4374447788ee))) (q (q (w 0x146403944a182f6 0x95a039c3dd0806 0xf0228cc6ad0982 0x127c09d43c183be) (w 0x174411e85ec8e0f 0x103c20585a68e13 0x170418385be8b4f 0x35429b470b8ace)) (q (w 0x344296470d8ace 0x120c0aa470f81aa 0x1a6c238471188e2 0xd0e1a1847888e3) (w 0x18be33c80290c5d 0x8820ebc1d70781 0xe4c12a43c182ca 0xbfc04f469b8462)))) (q (q (q (w 0x20400b80aa8e27 0x3ce07980b68e2b 0x12d238bc30f0961 0x1c5a187c311061e) (w 0x10641cf43118622 0xac05b439f87f2 0x10141c283da87f3 0xc3e22c830e87b7)) (q (w 0xda220cc3950c89 0xdcc29543698226 0x14ae204838506fa 0x3ca246c48d08f1) (w 0xc4c23040918122 0x177e0cb85df04ea 0x12b202ac055089d 0xa6c01d80030472))) (q (q (w 0xcfc20f82490016 0x25c05580a9067a 0x11cc33085150132 0x79c24e849908d2) (w 0x10240fe80750626 0xe342f0400b864e 0x13e02780548133 0x3fc1a583cd076d)) (q (w 0x10c0ce405589ca 0x14aa0cec1e903ca 0xd241dd42498692 0xc9e28984a68537) (w 0x1a1a1a5c3dd0bcd 0x1240e143bb80ba 0xf360aa80ad0212 0x126618286a50e29))))) (q (q (q (q (w 0x13962ba83c90af1 0x144e0b1801b02a1 0x14ae32886850c01 0x18622bcc4030be5) (w 0x172a322c3e107ce 0x5ac2be4651857e 0xa2c1dc416b8b2a 0x1c5618285be8d0b)) (q (w 0x176a0abc6e902ad 0xcf419f82bf04d2 0x1c4638880ac8e2f 0x1c661c884050c6d) (w 0x172236fc3910dbd 0xe442c6471b878a 0x81623b82048723 0x185a16ec2dd0d45))) (q (q (w 0x101c20f447784ea 0x101c2bc46a3860a 0x1014201860c8af3 0xd5e11883568e3b) (w 0x151a286c3970a19 0x1c5e38b833d057e 0xe161c783850bad 0x15a62bb85690971)) (q (w 0xc4c30e86ef0971 0x150a25cc7170ad2 0xefe1df853904ce 0x15e42fa840d0c35) (w 0x1de03b86a68a73 0x15a61f783eb0b35 0x17322bcc3050995 0x3a2cdc5c5080a)))) (q (q (q (w 0xc1435a8719072a 0x2b2007c5cf0bb2 0x1bbe02586a78052 0x4460ba811102bd) (w 0x183238bc1650c45 0xe8a38cc40d0822 0x10342e446418c82 0x73c10080fe8e3f)) (q (w 0x594324822103a2 0x8061c585c681ff 0xa9203bc30700ed 0x18dc25384cd05be) (w 0x10442e242df8c96 0xf7420684788e43 0x175420585d88e47 0x102c2e4472584ce))) (q (q (w 0xe2c2eb47278b8a 0x59428b4729872e 0x1cae20585c48a2f 0x137e33c84df09f5) (w 0x129a23fc1f508fd 0x552396c081082a 0x10b4342472f890e 0x4241a144318862)) (q (w 0x1cc620485f48d0b 0x12b235fc1150d7d 0x91c1bf473380fa 0x2aa1bfc41b083e) (w 0xf5c083447188e2 0xb7617182dc87af 0x135c32184c90469 0xb7419e423589c6)))))))) (q (q (q (q (q (q (q (w 0x9141784235846a 0xc0c358846109a2 0xb8e38f85be85bb 0x1c642f7840b0be5) (w 0x17be0a4801285e3 0x1b238cc4150e61 0x131413b42d785ae 0xa5411b830308f6)) (q (w 0x135c15282a7067a 0x136c237846b0cde 0x8de04082bf08da 0x9de2d084150b7d) (w 0x9e214ac4930371 0x173213cc47b098a 0x37c29742a5880e 0xd2c2f4447b81ae))) (q (q (w 0x4341aa434b8c8a 0x185c202860a86ab 0x124e39085be880b 0x5521abc3ef06ad) (w 0xfb42cb44c5802a 0x17322b4c5690bc2 0x424262459783f2 0x19160228198898b)) (q (w 0x12d2390c2b700d9 0x294053845905ba 0x1aba398c01d0046 0x90417946af860e) (w 0x1712120c41100fe 0x183239ac5a10826 0x169e2d385ab0826 0x15f239bc40b0c21)))) (q (q (q (w 0x1a1437a47398052 0x1cee1f185ca8d0b 0x14ba39cc7390b75 0x162a39ec0c30196) (w 0x158c298458b8dca 0xa42bd45318e7a 0x1c6433245638b46 0x103c204861a8ccb)) (q (w 0x1c6620185aa8dcb 0x18da2d7c6e50b5e 0x32c24c473d857e 0x103420a85aa8933) (w 0x169420785f28e7f 0xb0411a45a58e7e 0x8d6160804b05be 0xb7e37782670c59))) (q (q (w 0x154e2a982cf0bb5 0x14ba2edc4110dcd 0x152e387854b01b6 0x17ce2a880d10acd) (w 0x15da316c2cf0aa1 0xc4c2b946e78626 0x1b9c30e470f8c2e 0x154c13386248dcf)) (q (w 0x154e19a833d067e 0x17ac2f486fd083d 0x11e023809a883f 0x26e18286a508d9) (w 0x74011807b061d 0x175c23a84a704e2 0x15f200ec4090e52 0x138c32185bb0dde))))) (q (q (q (q (w 0x1ee0bd82268047 0xbdc253417b81f2 0x97423a42f78096 0xc3e130825884bb) (w 0x1602236c6e50e31 0x11242c24581888a 0x31c2be45858716 0x1c14011833c8bd3)) (q (w 0x189603882fc8047 0x2b4352c01504bd 0xcf427186430096 0x1602011c0230e0a) (w 0x161431b4581853a 0x8c2bd84090b02 0xe6c1fb40238e0a 0xe6e29286270a46))) (q (q (w 0x185a011c5e90045 0x31c2ee82df0892 0x18e4130825c85bf 0x8e01185cc84bb) (w 0x26e2d1809b0b9d 0x172a2bdc0230e29 0x16161f08581888a 0xb7c332850d0135)) (q (w 0x12c16080c70046 0x15fc253409b8b0a 0x15ec2fa457f8a1a 0xbda11ac2350c6e) (w 0x8da17bc63705fe 0x31c11a42378932 0xb0401186650b0a 0x17c411b85a8846b)))) (q (q (q (w 0xe2c22486170c2a 0x8c04d824b046a 0x161402582c1018e 0x31c17b4023888a) (w 0xa641e8409b8582 0x8e21f8022846b 0x8a11bc40f0b41 0x3c16f40238d52)) (q (w 0x31c29c850d0582 0x1cdc30d400f8096 0x13dc04d82df8e3a 0x16140a684490d32) (w 0x15e4309409b8046 0x97217bc6170be2 0x3c22482f70716 0x31c011809b0a72))) (q (q (w 0x10fc2c2804b0582 0x8e22286bc801f 0x18ba025c1df0d79 0x8540bd409b860a) (w 0x16ec04d85c682f7 0x172204dc5cd0b7e 0xf7c302421587ba 0xf7428642f787ba)) (q (w 0x12661f2861887a3 0x15da124c3e50491 0x14362d6861d0016 0x184c2eb846d07a1) (w 0xf7400e43d18c2e 0x99c2ec85a30bba 0xf74232401d87a2 0xf462b185d90dca)))))) (q (q (q (q (q (w 0x7619e801d0681 0x190c056802907a1 0x7600e84e309ae 0x181c30782490c29) (w 0x2b62d6861d0c32 0xb3c17b825d0039 0x163c34c85a7015a 0x31c0a680490c62)) (q (w 0xad422284490046 0x11e200ec00f0b7a 0x40c35f40ad8e5e 0xf4608081348493) (w 0xbde17b84990c0d 0x11b622484450c61 0x26e02482fd0135 0x136c25387250809))) (q (q (w 0x124365809b00e2 0x101636582de8137 0x31c22282f70135 0x11b42c78023003a) (w 0x3c2ab814d0892 0x150c2b6862a8137 0x97224cc5470c7a 0xad402486cb05be)) (q (w 0x26c2de844505ee 0x534224846d0b1e 0x74011800f018e 0x82c07c8226801f) (w 0x26e0248556803b 0x3e00782cf0b01 0x158e1b084650c8d 0xcea007c43f001d)))) (q (q (q (w 0xcee32586610736 0x141c13682710469 0x119431c86370b22 0x135a11ac36107be) (w 0xe6e13383410762 0x1544007c00f0af9 0x15e606585368763 0x5c0e681670b11)) (q (w 0x60400541cd8716 0x11d41f085bc8af7 0x15ca2c2c04900c2 0x73430b85a90016) (w 0x7040e181810212 0x15fa005c0170b0a 0x85c11341cd84ba 0x15fe266850a84bb))) (q (q (w 0x15d22c4c3dd0675 0xf7438185ab0af6 0xebc363457b8696 0x6141be8054875f) (w 0x125c0ea80fd03f6 0xfdc1b183650622 0xcec28385150d12 0xf2431a84650d62)) (q (w 0x15742af838b07ba 0x16bc2a685610ab6 0x3f603082b480ab 0x16220c2c4490d31) (w 0x15142a4856d0626 0x16bc005852f0a86 0x18dc0fe83ae8017 0x151c37385770a1a))))) (q (q (q (q (w 0x2c30e85ad0c32 0x186a005c5af0a62 0x159a0eac3dd0af6 0xd2c0e641fb8186) (w 0x6a437887030092 0x60428641a9888a 0x7361a581d50e06 0x5841a180fd0695)) (q (w 0x53427b85af044e 0x9240c286f50212 0x1124222805501ee 0x864007834f0046) (w 0x8c12482130366 0x53427b834281fb 0x542c2825a83ab 0x6a410b814b006e))) (q (q (w 0x9840ea8161044e 0x73431b86390dce 0x92437a81090b5e 0x13dc07e800b01f6) (w 0x111402a814d030a 0x3c1a780230892 0x89a0a5c1b30432 0x11940b0851509fe)) (q (w 0x13941ee837d0d0a 0x15cc2bb85710aea 0x3ec0a580c30b16 0x61427b80fd0016) (w 0x924224844500aa 0x5340d980230b5e 0xd3c0078219066a 0x32c00b83cc80ab)))) (q (q (q (w 0x84c0bf822681fb 0x1c0c322806c8297 0x19442de406d80c2 0x3dc011844500da) (w 0x1d4193406d856e 0x18542bb850d0716 0xafc2bb80c30b5a 0x1114157834b0b7a)) (q (w 0xec403680230b5e 0x1562248055056e 0xd8413a81670745 0x1b4224855a80db) (w 0xe541ef846509ea 0x157c29685590812 0x1b6007854d0ac2 0x2c07b83d10295))) (q (q (w 0x163c222802300da 0x2e0a680550892 0x16f415f80fd0a8d 0x121c00582b7055e) (w 0xbdc325847908e6 0x11242c780230b5e 0x154222806d029a 0xf7c1b086408017)) (q (w 0x4040be825c80db 0x66408d40758206 0x52e0bd813481fb 0x1d407e81050269) (w 0xec407d80230296 0x2e0058055029a 0x15042a1837d0dc1 0x5c2c240558a92))))))) (q (q (q (q (q (q (w 0x48c02a81c30196 0xf7c23284f502c2 0x2e005857c802f 0x3c00581dd0aa1) (w 0xc6417a400b887e 0x1d615b82ae801f 0x148a07ec1670a11 0x4ac1ad412386fa)) (q (w 0x50c113412b822a 0x4ac0a687010416 0x82c07b82270d96 0x1af410a412b83ba) (w 0x1124365413587e2 0x1b020a5c00b0287 0x17242b385c50626 0x14540b3c5cd0b8e))) (q (q (w 0x4d40a582df08ca 0x11241f886bd0256 0x80400585810762 0x9d438741358892) (w 0x141c31b86390932 0x17aa0a5c2f708ca 0x14ec2f2856b0bbe 0xbdc19a814b057e)) (q (w 0xfc435e417b87e2 0x82c07b8226830b 0x5ec03a814a8353 0x7740bf81a880eb) (w 0x11242c78075029a 0xec409a818507e2 0x52e0a6800b0b02 0x7740d480170b85)))) (q (q (q (w 0x4d40a184490b1e 0x52c0a6800b0b02 0x163c1f880750762 0xec409a81850892) (w 0x89a00bc14d0b02 0x64408384a10412 0x3ec0ee80758236 0x6a436581668237)) (q (w 0x145400b811b02fa 0x11242c781dd08ca 0x2c1d8818505ee 0x16041f88135029a) (w 0x1ee104807a802f 0x11240c28405002d 0x4aa00bc5810016 0x1b2c02a411b8892))) (q (q (w 0x119427a811b0a7e 0x11240b085430716 0x15140d483dd0806 0x32c0ee85310a92) (w 0xfc41d880170d7a 0x159a02ac00b0b02 0xec400b80c30236 0x2f403a40cb8016)) (q (w 0x107203ac14d0016 0x162c272857303ea 0x6a411382df0ae2 0x163c03a817d0d96) (w 0x15406582f70892 0x5c05e80c30d7a 0x16041f883b103ba 0x10fc0058335029a))))) (q (q (q (q (w 0x9d42b9400b8afa 0x18dc31c83130a5e 0x18e423b8548802f 0x1b0c2e14017802e) (w 0x172c1e4859107ee 0xb042928627088a 0x172434585bd07ce 0x164202ac4490b8e)) (q (w 0xe2c02a40758792 0x11242e385cd0aa2 0x15601185af0016 0x1a2c0cc81ab05ad) (w 0x3ac222805d0382 0x2c19a80550046 0xe2c22485c68047 0x26004803480ab))) (q (q (w 0x1732025c04b0045 0x8042e485cb0c6a 0xcd434585550892 0x77c0ee81c70016) (w 0x170a011c04b0046 0x132c2df404b872a 0x32e02485c90dda 0x154208dc68b0015)) (q (w 0xcbc34d412b80be 0x52e1968240826b 0x88a0b3c39306ad 0xe5c28b417d87be) (w 0x61619786ee82ff 0x1da0c8c39306a9 0xcac28c40778642 0xf6198803c8333)))) (q (q (q (w 0x1b820d4c3230971 0xcac2ed41ab870e 0x6461f58190839b 0x1bda03bc0c300ed) (w 0x14dc2e585cd0806 0x7ca061c5c90ace 0x6540e080b1044a 0x5a058c19503ae)) (q (w 0x2f436584f705be 0x3ac2aa80ef01ca 0x112405884450696 0x53419a800b0046) (w 0x2c615f85bc802f 0x3be10586c9044d 0x17241be83c90a45 0x172c2e285c70b9a))) (q (q (w 0x7561fd834b05be 0x13dc19a80ef0566 0x8c005814d088a 0x8c0a180170892) (w 0x16f41c5873c81df 0x50e1a585cb0b8e 0x3be01186a901dd 0x82c05a81bb03e5)) (q (w 0xcd40ea41bb810a 0x17cc0a141d58566 0x77c224833507f6 0xacc29c80ef03ba) (w 0x2c0dd800b0046 0x6bc07780170046 0x2e08d802301de 0x1c2c2de866b0b91)))))) (q (q (q (q (q (w 0x5e03883350cfa 0x18da005c43f0015 0xd8407e40238e0a 0x3f61be85f881df) (w 0xdba005c00b0b81 0x46e20184d10d12 0x1b120a1c57f0d59 0xc5c17c40bf817e)) (q (w 0x75e22585c0835f 0x30a005c44b0015 0x1ba2061c5cb057e 0xe4c2eb41dd82de) (w 0x18120efc5d30c06 0x1822100c60d071a 0x178a104c611071a 0xe1c2b140998132))) (q (q (w 0x17fc15f85ea8427 0x85e1a48372842b 0x86606882cf0d65 0x1722111c275099d) (w 0x16ea112c5a1081e 0x2c2c642418d3e 0x2f40bd85ca8017 0x1124099852b05be)) (q (w 0x8642b3417b887e 0x5ec07d85510b96 0x4cc16f852b0c9e 0x88a07dc43f0892) (w 0x170c29b83c906c2 0x15542e585c90b8e 0x193c07d80f901ee 0x1734224844b017a)))) (q (q (q (w 0xacc06540f7887e 0x89c08882068197 0x1ee0bb802b00f6 0x1742aa854b0195) (w 0xacc1fd800b00f6 0x89a03dc43f0896 0x70405c815b03de 0x2da065c0b50386)) (q (w 0x82c042822702b2 0x1ee00580cb00f6 0x2c099852b03a9 0x1ec0dd8449087e) (w 0x13ca03dc00b01ee 0x89c0b986f303ba 0x32c0fa80c28197 0x3dc03d85bd0896))) (q (q (w 0x1ca03dc43f0016 0x172c2e485cd0626 0x5dc11381f50ace 0x3dc099852b00f6) (w 0x1ce21f84490016 0x89c0b7817302ad 0x2c07b80730416 0x1af2039c00b03b6)) (q (w 0x1aec039407b887e 0x112c2e0844b00f6 0x1d2039c00b022e 0x17242e185c7057e) (w 0x16bc22485cb0b9a 0x1aec2de8073087e 0x75c21f86bd0896 0x5f2005c00b022e))))) (q (q (q (q (w 0x16c42e3855103a6 0x74c2a840738b86 0x1cc2c640758b62 0x1ee042801680e7) (w 0x30e2d880df0da5 0x16c4065c0dd0aa1 0x65428781c481ef 0x1ce005807281f3)) (q (w 0x3ee19a800b0899 0x2f402e80c30171 0x55e15785b28187 0x5662de80610aad) (w 0x55e15f82b702ad 0x56e2d880cd0af9 0x1a8a015c02b0975 0x170a0b7c30507fa))) (q (q (w 0x5ce0b2833900da 0x3da0bdc00b0b61 0xdec21440c38186 0x18b403940f78dc6) (w 0x7ca039c17b0196 0x3bc29b40cb88fe 0x163c37c80e90b86 0x50437140ef8b1a)) (q (w 0x188c27a8307040a 0x160c20684650c6e 0x73c0e881650b0e 0x50c2e4417d82fa) (w 0x159c10881f3032a 0x15f436a807780ee 0x50e02480610b7a 0xa64138873102a1)))) (q (q (q (w 0x18dc31c848700a2 0x103439180770b22 0x5f42ab85c90b7e 0x16340b281e3082e) (w 0xbf42e1814301f2 0x3bc0a180f905ee 0x1cc0bd80fb0b1e 0xf1c17f80f680ef)) (q (w 0x11942c8863709ea 0x3de354871e81df 0x193c2be85bf094e 0x1c4024806100ba) (w 0x172420680168287 0x5e33e8085056a 0x3bc047871f0ccd 0x3e417b81e30b1a))) (q (q (w 0x844047417d8286 0x3e400b85c302fa 0xa6425840178286 0x135c31580ff067a) (w 0x9b41388627094a 0x2a426d846f08d6 0xdec00a847c811f 0x3ba07fc37904be)) (q (w 0x1714205862303ea 0x17241cd85bb01fe 0x23c02480f90aae 0x15f42b383df06c2) (w 0x5c04580890b86 0x3ec2c7807700e2 0x1cc2c6817b02ca 0x18603085bc802f))))))))) (q (q (q (q (q (q (q (q (w 0x5c15f815900e5 0x1de37c857c802f 0x5c06680bd00e6 0x1742be407382f6) (w 0x22e042856680bb 0x35c06680730afa 0x5e2e3817b002e 0x19a2039c4b70745)) (q (w 0x1b8c13681d1039e 0x129427a83f50c92 0xf7c0b284650e2e 0x8d41e58590811f) (w 0x1b4138808f058e 0xbf413b408f82ca 0x3be20b858d011e 0xafc07fc6bb0b79))) (q (q (w 0x3ec07785c28287 0x3be0bd80170b1e 0x1de06e80770aa1 0x3bc05e817d819a) (w 0x23c2e140ef82f6 0x3ec2d8858f082e 0x1712047c58d0016 0x168432e817b893e)) (q (w 0x65621580870ace 0x5940ca800f0119 0x163c04782770b1a 0x3ec00b80ef0b62) (w 0x5cc2c6400f8016 0x17602e8550811f 0x14cc0a981bd03cd 0x86c133848708c6)))) (q (q (q (w 0x84c0368479038e 0x33406f816507be 0x1c405c85c3002a 0x33406e805d017a) (w 0x16342c7808f0afa 0x3bc2d8800f019a 0x159a036c00b002e 0x1b42be8277010e)) (q (w 0x16c400780d7019a 0x171c00b800b01de 0x188c0a081aa801f 0xa6425a816908b6) (w 0x84c2c881d1039e 0x9b4138846509ea 0x50c1ef86390c6e 0x170c19a800b0b62))) (q (q (w 0x3dc2df40178c42 0x172420586dc80db 0x108c1de408f8d52 0x1684209840f0b92) (w 0x3c07d8017011e 0x2f40be85b0802f 0x30c0ad408f8016 0x3c00580170187)) (q (w 0x1be2007c5cb0b8e 0x8bc256401781c2 0x142c194805700a2 0xa3c123818c80af) (w 0x7fc08d8523076e 0x1ac420f82150dfa 0x119428a85250a02 0x55c2a740ef8bce))))) (q (q (q (q (w 0x3de2dc86b5059e 0x118207dc6b50b99 0x3be182834901de 0x8542f085e70bc6) (w 0x3ec15f82c70596 0xcd400581b301ee 0xa2c14d40f785ee 0x17142e481810b86)) (q (w 0x78c07b820f0b7a 0x149428083350d76 0xdfc23040f785ee 0xb2c10a86fd060a) (w 0xcd407d82bf058e 0xdb432c84650a2a 0xbdc007839901ee 0x163402583350d76))) (q (q (w 0xed41a886008097 0x132427e811b0652 0xa2c19e84d709b2 0x82410083050792) (w 0x3ba07bc0fb0132 0x17842f385e30132 0xb1c16582150b66 0xbdc19a80f7057e)) (q (w 0x170c1c685c48133 0x4cc21d809881df 0x12c0d9800b03c6 0x12e19a86bb001e) (w 0x12c04cc43b0d79 0x16ea025c5bf001e 0x7e40b740fb84b2 0xafc07b41538792)))) (q (q (q (w 0x3c17b843b0b7a 0x17240a985cc81ef 0x16f415f85b10b42 0x3dc32c800b0096) (w 0x12e19a86bb001e 0x12c04cc099001d 0x10ec152404b8b7e 0x12e2df804b001e)) (q (w 0x12a07bc3c90cb5 0xa2c331404b85fa 0x16fc2e485cd0b7a 0x1aec05880710a72) (w 0x3da058c04b066a 0x80c1898403057e 0x17242e685b10b7a 0x2c404485670d76))) (q (q (w 0x3de02583350016 0x7e41e487050cb5 0x16842e485cd0b62 0x3dc05881430b5e) (w 0x15a058c3350016 0x133426983010296 0x18dc145857d05ba 0x3bc2de807b0c96)) (q (w 0x16fc35d85c90b86 0x12c03883350b8a 0x3c32c82f105ee 0xcd407f404b8162) (w 0x12e0258057857e 0x3fc20582bf0045 0x19642e485c501de 0x2c417b83350096)))))) (q (q (q (q (q (w 0xc3c2dd404b801e 0x3fc294863900f7 0x16fc2e485c301de 0x12c2d282f7066a) (w 0x3c058865900ae 0x15c17b802280af 0x50c077804b0b4e 0x3c0588659066a)) (q (w 0x8e047800f8132 0x2f405080770b61 0x16c406b808a8097 0x95c11e817a80af) (w 0x5401685bb0462 0x17421b80b9097e 0x37c06e83950a6e 0x16c42e185bf0c9e))) (q (q (w 0x163413b86bb01fe 0xcd400580a100ae 0x56c007402d817a 0x3c011802d0016) (w 0xb606b85668047 0x56c02585b1010e 0x8e005800f0046 0x11ec2b280d50a69)) (q (w 0x3c00580c28097 0x10bc1e7400f8046 0x15e22581968047 0x10d414f82a106a5) (w 0x1a04011405d885e 0x173435c85c48047 0x19fa03bc42f0b8e 0x34c2b3408f8166)))) (q (q (q (w 0x21c18a85370046 0xbf417a827d00e2 0x16342d085c702ca 0x3e43508181032e) (w 0x19fc34e80570b62 0x232011c63b011e 0xbf402bc2f5062e 0x1aa40cb8063011f)) (q (w 0xccc2dd4099856a 0x26401140b18afa 0x15f419685be8047 0x8c27c80630133) (w 0x8e01184f9056a 0x264031c66d032d 0x189c25583f68187 0x3561b084330a36))) (q (q (w 0xf2406a870500ed 0x172a03bc5c70b9a 0x17242e180770886 0x30c33f8023032e) (w 0xc541c140778132 0x65c1bc814905ea 0x138203bc09900ee 0x106c1b0834900ba)) (q (w 0x170c2e483c906fa 0x171c2de85cb0b8a 0x18c34c842f0b9a 0x1a2c17a82ff0046) (w 0x8e0cb844300ee 0x114403b85fd09f2 0x1a7c0cb40238046 0x17631d80238046))))) (q (q (q (q (w 0xa740df80230161 0x110c318402380ba 0x18e12c863a80bb 0xa740df82590161) (w 0x9ec058406380c6 0x18c203bc063032e 0x8c03b81970a22 0x1de31d868b0cfe)) (q (w 0x18c0cb827b00b9 0xad2011c02300ee 0x65c169802300ca 0xb442e540238556) (w 0x8e011867e80bb 0x65a031c2f5030d 0x18ec1558063068a 0x8c05982b480c7))) (q (q (w 0x18e12c80628047 0x61a03bc203052d 0x8e22885bd0046 0x18e0318347032d) (w 0x8e03182f50045 0x18e1c283890c15 0x8c08683ed0159 0xe1403185d48133)) (q (w 0x48c1f984e880c7 0x2b60118267064a 0x147422f86c30c99 0x3f42fd40b1852e) (w 0x6e00d85368167 0xc72061c17902bd 0x19ca06ac6bd0a22 0x17fa06ec1f30326)))) (q (q (q (w 0x17c25d40b38166 0x3de01186aa80bf 0x35606a84250779 0x3e61f183e90c31) (w 0x3e42ce83dd0b3d 0x3f6011822881f3 0xa8a054c0230151 0x8c1a040ff8046)) (q (w 0x50e011833c8247 0x2ba055c0230155 0x8c17640af8046 0x55e011833e82a7) (w 0xaa20b4c023054d 0x8c179416f8046 0x5ee011825282e7 0x9420bec02304a9))) (q (q (w 0x8c12b41878046 0x6560118474831b 0x6d20cbc0230c6d 0x8c23241b58046) (w 0x6f601184788377 0x1ac20e0c0230a49 0x8c32541c38046 0x73e0118436838b)) (q (w 0x129a0e8c0230d6d 0x8c00241d38046 0x7560118488800b 0x18fa0ebc0230c71) (w 0x8c23041db8046 0x79e011852283bb 0xf6a0f7c0230c65 0x8c31141ff8046))))))) (q (q (q (q (q (q (w 0x81e01186de8403 0x1232104c0230685 0x8c2a9420b8046 0x84e0118470841f) (w 0x1aca10ac0230e21 0x8c08d42198046 0x2e011800a8237 0x3a039c02300e5)) (q (w 0x8c396400f8046 0x8e01186a68437 0xa52111c4cd02d1 0xf5c1de4227821a) (w 0x8be338816e8453 0x12d2046c08d05f9 0x55a11ac2c9059a 0x2d2124c2630606))) (q (q (w 0x6f2128c08501c6 0x19d40e142538c86 0x95e00785b684ab 0x3de206828b01ed) (w 0x5ca117c22f015d 0x134c0e6425b8516 0x9b6062818484bb 0x16f20e6c2ff0399)) (q (w 0xde42e242718556 0x1be034806e84eb 0xe8213dc28b02dd 0x13340b7416d82da) (w 0x5cc0a5873284fb 0x8b4268830b0612 0x131c0e1851f0466 0x52e203828b047a)))) (q (q (q (w 0x5cc057824f02dd 0x8ce28281bc845b 0x50a147c375039d 0x13bc0e74143860a) (w 0x48e1338122852b 0xa3a14bc4c10389 0xa3e1c78411047a 0x108214cc38104e9)) (q (w 0xaf425a425584aa 0xa5c26a429b8572 0xc4c0ee42978822 0x8c411181c4853b) (w 0x102412a42238726 0xf240f3425583f2 0xa541bb429f8806 0x2e222800a852b))) (q (q (w 0xa861f4818903a1 0xa420a7c165029d 0xa460b4816f0526 0x84a149c40d0b7d) (w 0x59421680cb00e2 0x3bc1c682988197 0xb8a109c5c30c42 0x99c0ff429985fa)) (q (w 0xa8e15982e283ff 0x17da152c25f0b75 0x8c413d42a78d06 0xaa618381dc84f7) (w 0xabe1df86fb0bf5 0x194a163c6bd0b91 0xbbc2e3425384a6 0xb2e02681688593))))) (q (q (q (q (w 0x16f2166c4110dfd 0xe5404c405f80be 0x3de1f380f68133 0xa7a113c3ed044d) (w 0xfac111429f87ba 0xa5e1c782968447 0x3a0a5c38f0295 0xe3c166400f87e2)) (q (w 0x53e1c5814e859b 0xa5a113c395044d 0xf9c0a5429787d6 0x2b61c480ac8297) (w 0x19f2058c3050161 0x3f2168c5c50822 0xf1439340fd857e 0x5cc1d982cc85af))) (q (q (w 0x54c038871285bb 0xe242e342df82e6 0xbc6347814285db 0x17442fc80b3051d) (w 0x105412940b38bda 0xbce23980aa84a7 0x83e10786610389 0x83a0e5c1cb0d99)) (q (w 0x24c04e420f8cae 0x3fe11880fe85ef 0x110422382570b69 0xbe61ea822484af) (w 0x15bc2da80d30a79 0x10242d0404b8096 0xbe617c83078b9a 0x10840d2813f08a9)))) (q (q (q (w 0x696110821f023e 0x5ea09ec2390279 0x7dc0f4417b847a 0x159a0f4c1bd08c6) (w 0x1652184c5b10182 0xe742e3430b8016 0x2ba187c37b04c2 0x19bc0e7816f05d2)) (q (w 0x130c25e84bf0c86 0x5b6135816c85d3 0x7a2188c2fd01a9 0x13040c641e980f2) (w 0xf240c48430862b 0xd642008630862f 0x9a406d81d68643 0xc8e00585b081b7))) (q (q (w 0x17ec2fc82a706e1 0x1ce0b28072854f 0x171a192c6a90531 0x173432c80150196) (w 0x159c201825f0182 0x7c42e485b10afa 0x1634192867d0cce 0x1c9c17182db0266)) (q (w 0x32e00581e30d52 0x109c13a4225844a 0x1af41de82f50826 0xbe411282770b42) (w 0x3c41fc40cb8196 0x9d616782f0844b 0x75c18082650969 0x19841248235032e)))))) (q (q (q (q (q (w 0x1040b94235838a 0x714269807d03a6 0x8cc234813c8083 0xc4c0e28219053a) (w 0x5ce16282ca827b 0x14614680510459 0x6f206bc0d70551 0x8662e4872707ba)) (q (w 0x8b618083030cf5 0x170a0b4c33902d1 0xf542e4423386b2 0x2a611f80a8853b) (w 0xe5c01482f30389 0x37e06f85b0847f 0x15f2016c02d0b61 0x1f402842a98af2))) (q (q (w 0x6e00d85ba80a3 0x172203ec1930b91 0xf0c2e44193877a 0xb2e1d683d8858b) (w 0x3e2171c6a90b91 0x3542e440f9875a 0x37606e85c881ab 0xa8a114c2290b91)) (q (w 0xc442e442a3875a 0xa661d6829885e3 0x70210cc3ad0431 0xd2416642f388ba) (w 0xb7611e82dc859b 0xa9a181c43f058d 0x13bc10785f90e12 0x3e4295872b039e)))) (q (q (q (w 0x2c34e82b307f6 0x2f421f84490266 0x18c418180eb01ca 0xb3c06d40f98892) (w 0x17042dd812b0e76 0x16542cd85cb0a6e 0x197c05a83f900c6 0x1124099800b01f2)) (q (w 0x5ec36b40db887e 0x171c0e2826b0982 0xf8c29b85c50b76 0x172c2ca859b00c6) (w 0x3cc11280150062 0x1124099800b01b6 0x712018c445087e 0x36e1c7830d04ba))) (q (q (w 0xfa406d843f0b99 0x2c2ca808b00e2 0x4cc2e282d10cfa 0x3e6018869d0b76) (w 0x3e40bdc1f10e35 0x7240da40318062 0x134c27782dc81f3 0x7240e281cf036a)) (q (w 0x1c6c024812b07d2 0x16c403881f1056a 0x19f42dd838f05a2 0x165434e81330b8a) (w 0xd72107c0310d16 0x4ac2e181c90d22 0xa5415a83490092 0x70422e85b1047a))))) (q (q (q (q (w 0xc434e85bb071e 0x3e409541c98dae 0x1c6c0c082b50092 0xc42d8838f0392) (w 0xc636e869d0b76 0x171417e80b10b7d 0x17042e3813303ea 0x110c22085cd01ba)) (q (w 0x170c2dd843906d2 0xfb41f4873b0d3a 0xc6368820f0062 0xc409982fd0925) (w 0x85c0e74031841e 0x3760ae835c8163 0x27a058c3e50161 0x101c0ee40938126))) (q (q (w 0x3342e040f9860a 0x1542066c57d0b62 0x33e2d88567019e 0x17020e4c4d702ad) (w 0x17020fdc57d03f6 0x9042e342178af2 0x9ae21e81fa84bb 0x812002c28b0009)) (q (w 0x1cc0a081210342 0x99c0bf86490782 0x137422f84e30952 0x69c1e940738246) (w 0x62c04183b903de 0x16641f780b28243 0x173406d85c48167 0x4cc045867d0dd6)))) (q (q (q (w 0x774059408b80e2 0x12e1fd82af0096 0x1702059c36b0465 0x1206dc53701be) (w 0x9cc13783010456 0x75c0cb84cd04d2 0x161f38293038a 0x10e41ae81130165)) (q (w 0x2ce2c6834f0876 0x96c2e2823d0b75 0x37e39580710cfa 0x16ec268838f0385) (w 0x1cac1f380df0b8a 0x2da091c0bb0227 0xf9c03380eb0116 0x1a7400585bd0246))) (q (q (w 0x37405981330e56 0x12e070804a8117 0x3ae0de84a90439 0x16541c782f3036d) (w 0x12408485c50dd6 0x16f41f381230d2a 0x1a741ae81330e56 0x12a0d0c08b01ba)) (q (w 0xf9c03380ed01d2 0x2dc220872b0b7a 0x16f4089812305fa 0xbbc031404b8d3a) (w 0x1a740d081330096 0x45c06e808b0166 0xdf4058404b8b1a 0x19e13e81c480c7)))))))) (q (q (q (q (q (q (q (w 0x170c2e2810d03b5 0x1c142408b8b2a 0x111c221836a8163 0x7c03f80aa8167) (w 0x1b6044806c80ff 0x15f2009c1470025 0x3162a885b1018a 0x8ba054c0810151)) (q (w 0xba40c682e505d6 0xa6215842d0052 0x3a60a98337030d 0x99403f804f0459) (w 0x7140eb819708e6 0x87c08f819c809f 0x1fe25484630442 0x3fa089c0e307f1))) (q (q (w 0xe240b640ff87d6 0x48e1f08172823f 0x18a07ec3e101f9 0xf9413d4063870e) (w 0x5b623581c882a7 0x8820b9c1fd0415 0x6762d8853702c6 0x68614983e50375)) (q (w 0x15634e80550b19 0x69e224846d03bd 0x69a0e4c2ed0b75 0xcd406d82a900aa) (w 0x36e099811880ab 0x12402c80bb0af9 0x6e40248557034f 0xa840e0807108ba)))) (q (q (q (w 0x16840c483e9046e 0x75e1ae815d0212 0x5740eb838f0549 0x4ee09d85c506ba) (w 0x172c2e683170da9 0x1c42e282c90cb2 0x7ac1c783890392 0x125424d8689037a)) (q (w 0x16ec0c483e90922 0x196433081a883b7 0x3842e085c50592 0xe240e4849d017a) (w 0x2e4343802b071e 0x15f42a882a103d6 0x69c02c804d00e2 0x4240ed81b90092))) (q (q (w 0x97c2dd818907d2 0x16540d6823706ba 0xae0d980dd0b42 0xadc0dc848f07ed) (w 0xf2415a82ab0092 0xbbc32c85cb0b9a 0x4240ae825f0392 0xd740eb813b06be)) (q (w 0x1c1c01585bd06b2 0xae2d083e90312 0x12403080c50151 0x2c0df85570afa) (w 0x5e00b8046809b 0x1654023c1170e0d 0x11c0d6402b8056 0xb04002402b8056))))) (q (q (q (q (w 0x38c2a885c10a6e 0x2f42df80e101ce 0x1734101819c800b 0x2c2d8843d01e2) (w 0x147c03d4047817a 0x1ee2e0870b01ae 0xd3c0028567008e 0xf9c1c8800b0b62)) (q (w 0x129415985bf0516 0x45c2c681bf040e 0x159c03d85be800b 0x1dc28f825c808f) (w 0x11c21e85cd061a 0xe4400585b10ace 0x5a023c5bf022e 0x14540028047010a))) (q (q (w 0x16fc1f3828b040e 0x45c2c682b3037e 0x13141ae4005820a 0x5e08b858d04be) (w 0xb7c2a880f50a6d 0x1de11e826d0a26 0x120c03b80170b75 0x7140e7847309a6)) (q (w 0x2c2d883e70516 0x1de08b83910b1a 0x12403080c50429 0x97c15a8109002a) (w 0x45c2c6800b06ba 0x17040a1807280f7 0x172c02e82b70592 0x12433082190562)))) (q (q (q (w 0x55410a8485090e 0x31403081a280bb 0xd74084805d019a 0x16f403d85bb0e72) (w 0x2c2d881e300ee 0x17141c8872b0b1a 0x17604a857d022e 0x16fc030c66705f9)) (q (w 0x8fa02ec1e300ba 0x5c17e85bb00e2 0x73c24181170b1a 0x16fc1458046802f) (w 0xf9c1038515002e 0xc2408b83910b1a 0xad2023c57d0016 0x42439c82150092))) (q (q (w 0x11c2de835d00f6 0x142be805d0612 0x5142e2872b0722 0xb8c0058131028e) (w 0x1608b858d0056 0x16f415583a50641 0x45c09b835906f2 0xe941ac4047800a)) (q (w 0xe2c0b2820880bb 0xf9c206805d0b8e 0x1b2c21c863080bb 0x16ec1cb801680e7) (w 0xe9c2e682590806 0x15f418480730cb2 0xf9c02e85bf0566 0x2c2d882e3008e)))))) (q (q (q (q (q (w 0x4241ac83790b1a 0x45c09b835d0056 0x7640d84017800a 0x9042e04047808a) (w 0x154403a823f04ea 0x17341ee8047018a 0xbbc32c85cb0596 0xd7c08b858d0016)) (q (w 0x1b4039857d06b2 0x7cc03880850cce 0x1ba40838017041a 0x1409b835d022a) (w 0xac0f182e3022e 0x10e421d8630800b 0xd740968676802f 0x2ca023c11906b2))) (q (q (w 0xc7c02383590206 0x1417e82f50112 0x1c6a02ec02b002e 0x1240dc406d80fa) (w 0x16f422e83b3056a 0x52c28f81c1052a 0xe3c11e806d07d2 0x4240ae825f0b76)) (q (w 0x11c08c835d0b8a 0x142ca802b01b6 0x16fc2e08305080e 0x1ce00b85cd00ba) (w 0x192023c06d008d 0x19615a82ab05a6 0x16ec0a5806d8b7a 0xd742e2815d04be)))) (q (q (q (w 0x5c2e680db0232 0x14023805d0b7e 0x5e03980a10056 0x4640a680310095) (w 0xac02380170afa 0x93c1524005800a 0xd2404c8295002a 0xe542e2872b0116)) (q (w 0x142e1859507ca 0x11042e540178b1a 0x1704182829f0057 0x1ce415985bf088e) (w 0x100c04c801504be 0x16341ca86590b9a 0x16c2023c37906f6 0x8240b2804b887e))) (q (q (w 0x16341ca87390546 0x5fc025405d87ca 0x18a433684f50b82 0x17404c81550526) (w 0x163408683950b76 0x1b2c2e3837906f6 0x9ac055405d808e 0x1c433384730afa)) (q (w 0x103414c84850566 0xe5404c81550526 0x174352810d03c6 0x165400b80470d96) (w 0x1c1c2c680050b86 0x14dc13f80fa802f 0x5440b281630b8e 0x73c241825f002a))))) (q (q (q (q (w 0x16c42c6824b0196 0x111c36d40478016 0xa2c263823d087a 0xf941ca85bf0526) (w 0x100c11f405d8462 0xbf42e6830900e2 0x562039c66d035e 0x61404d405d80ba)) (q (w 0x11cc2a880c50046 0x1cc14981c500ba 0x2c1f283950afa 0x9140b282788047) (w 0x6640be851302a2 0x130424182bb0586 0x73c2e582310a52 0x110c2df85bd038a))) (q (q (w 0x8c15986d10546 0x6cc1f28395066a 0x1b6a011c00b0b62 0x59421c85cd03fe) (w 0x3c2e584410b8e 0x2c2d880230b82 0x1c1c00b80470b76 0x170c2c6839507ca)) (q (w 0x1c2c07b4023800a 0x94405c807101e2 0xa2c03380490176 0x16fc14985bd0462) (w 0x1ce400d82b30da2 0x11c2dd8023002a 0xe5438380170366 0x142e183e50b1a)))) (q (q (q (w 0x8e0f882fc802f 0x264023c2d70926 0x5c38382e30b2a 0x1762c680050b86) (w 0xd7c13083ab0b8d 0x8f40c882970c3e 0x64c1ff82d880e7 0x1cc2de805f0556)) (q (w 0x1ce15985bf0b82 0x241b0819100bd 0x111c07885cb0b8e 0x130427580730886) (w 0xacc24981c5039e 0x17400a87390036 0x1b2408081470292 0x16341ca85c5026e))) (q (q (w 0x1c1c171859507da 0x92c00285c3002e 0x14c146816e8013 0x9c15984570b7e) (w 0x8612587390042 0x172c17284b301fd 0x9e15984430b7e 0x89c05780430521)) (q (w 0x9c2be80590052 0x8409a818d048a 0x11cc1f68395095e 0x8611884cd0982) (w 0x9e18783610b8d 0x110c01b85cb0502 0x6c36780f10bde 0x5540b080150e72))))))) (q (q (q (q (q (q (w 0x139c24384f50832 0xa6086839509da 0x3c4021c17b016d 0x92c00a87390036) (w 0x6e2c680170e0e 0x101c029c43d0b99 0xd3202fc2b30b7e 0x1942de81670042)) (q (w 0xdb400d809900be 0x92c00483790052 0x5c38382e30b2a 0x6e00285c30b1a) (w 0x7140aa805f0e71 0xfb41ca801b090a 0x170c1718595021a 0x1c1c125858d000a))) (q (q (w 0x1640b4401b802e 0xfb4118813502d6 0x1240c082268043 0x842de82b50e36) (w 0x121433784730982 0x15f439c81550902 0x16342ca810d072a 0x13ea010c5c10496)) (q (w 0x172c2e3802986c2 0x13d402fc29d0cb2 0x55420386290b9a 0x1ce08683950132) (w 0x73c203805f0b99 0x17e314848309ea 0x19642e3814f0095 0x7c434681b880eb)))) (q (q (q (w 0xf1c22e82c50302 0xc1420381e70382 0x5402f80750b9a 0x8415985bf00e6) (w 0xde41bd801b0b82 0x4341f683950012 0x5c38382e30b2a 0x262c680050b86)) (q (w 0xa7432c80270b95 0x16fc15980328037 0x1734365840704fe 0x18a41bc84f50036) (w 0x5404c815500ba 0x4341ca80fb04be 0x5c38382e30b2a 0x16ec2c680050b86))) (q (q (w 0x112c2d840098012 0x94c00bc2170192 0xffc2e5401b8a6e 0xfac1ef819304e2) (w 0x85c18381dc8043 0x15c17f83190b82 0x16fc17e82f5011a 0x142e180210036)) (q (w 0xbc00a869d0afa 0x9e2d0800904be 0x26a019c0170a6d 0x714239819502d6) (w 0xcc02380578afa 0x9c17181330042 0x97c1308015005e 0x15f400285c301f6))))) (q (q (q (q (w 0x9e00485bb0d3a 0x18841bc83a901f5 0x9e002802701de 0x11e182816d0ca5) (w 0x1c417f816d0155 0x11c2df82fd05ea 0xbc02a80fb04c2 0x16842e0825f002a)) (q (w 0x18842e681330d3e 0x15f4002821301de 0x11e00485bb0d3a 0x11cc2be86250155) (w 0x15f400b8055838a 0x142e183e50d3a 0x16ec0178537008e 0x9c2e684030012))) (q (q (w 0x46c1e4802a802f 0xa542e382e705c2 0x1714055834900c6 0x6c2d081330066) (w 0x70c23980170b7e 0x15f42e68403038a 0x170c01383e50d3a 0x16ec0178047000a)) (q (w 0xb9c1b340178012 0x1c4108829503e6 0x171405585670692 0x14040998033017e) (w 0x7140e085a108e6 0x15f42df82930036 0x170c01383e50d3a 0xbc29b8047000a)))) (q (q (q (w 0x6e00b80090b76 0x85c32c872b00a9 0x6c33680fb050e 0x1a742be802f002e) (w 0x9c1f280090b76 0x97c02380050b86 0x5e2dd86a50b76 0x131c15e82b90475)) (q (w 0x8c4294828b00a2 0x71426984cd08e6 0x16a00dc39307ca 0xf941c9801b046a) (w 0x7e402985c08037 0x2c23385b10036 0x62c2ca845308b2 0x86c15081d10416))) (q (q (w 0x171409985a10102 0xa4c0e784ef059a 0x5c1c9800907ca 0x6e2df80050b86) (w 0x2840d9805900d9 0x8e41448066804f 0xa5c1188223048e 0x1942e285bd051e)) (q (w 0x2042d082e30266 0x170c1c98009014e 0x7c01280a1000a 0x60438d402b802e) (w 0xb8c2d0802f83a2 0xac0e980270b2a 0x142e180170726 0x16f428885ca804f)))))) (q (q (q (q (w 0xae2e183eb07be 0xce13b81330925 0x16fc002802b004d 0x7c00d80090066) (w 0x272013c017004a 0xad40f881ed00d6 0x11e06a871b0556 0x16f402c829b0445)) (q (w 0x8d42a880f5008e 0x1abc020856708b2 0x4cc2ca85c5047a 0x198412484d305c6) (w 0xe4c0048033038a 0x16fc00b80050b86 0x11e15b82ac8083 0x63c121804f0b7a))) (q (q (w 0xfc0cf80010916 0x86c0e8820b0092 0x11cc02085a10102 0x170c00b8393038a) (w 0x2401985bf000a 0x17340fc80a88003 0xc8c14e80490b42 0x16542e582b505c6)) (q (w 0xfac1f683df0b7a 0x6c01385c10002 0x64012801f0a6e 0x16fc00b80050b86) (w 0x6b2000c0090066 0x6cc0d6401b8d16 0x95409f807e804f 0x173418281f903aa)))) (q (q (q (w 0x3c2d885cb053a 0x168401385950016 0x6c2de83eb037a 0x170c00b83930b7e) (w 0x15f40048033000a 0x4a41d5400f8002 0x171c29b81790186 0x187c1bd826104d2)) (q (w 0x8f414782970982 0x15a42e285bd038a 0x3c17181330062 0x142e180170726) (w 0x15f401985bf002a 0x10a007c0090002 0x8c4091855101da 0xc42ca85cb0b7a))) (w 0x71426682e30886 0xe4c00480330056 0x6e00285c3002e 0x27835a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,119848915165199),(2,231),(4,174),(5,1581239),(7,981847397439373327),(9,1278093),(11,78),(13,8302016720703073665138),(14,7121285486749087408273),(16,7986888807),(17,14698373299),(19,8302016717954294595698),(20,111225640025577860218232911),(21,15436882039),(22,105563586043937),(23,4501537041420705554458),(24,118210050777247),(25,14631166075),(30,123623216985036756825120782),(35,14429634649),(37,2072640),(38,6752057820165786009659),(41,1843324),(43,55011954513096952774918158),(48,120407060070458),(50,123709488021662),(51,36876591425291378552782870),(55,534854781291855223646099546248),(70,120409006784668),(71,123709756489886),(72,68010121003036021777203342),(73,544759510679549847462653173900),(85,1288047087694594062),(86,2535603294400404419689998061371471),(88,8265082710605039870089),(97,1085463728604979342),(98,105563720712225),(102,123158188507169),(103,105563586494497),(111,856725236946831424957145047127),(116,471006293562129201444959599954001113202758),(117,36876591425279282448367664),(121,1013416029702013070),(124,37783285790007848596013088),(126,36574286124867380379582496),(136,824254950418817166),(137,788217356501598353),(143,13577312604387052888081),(144,33984038874605548167419395361577416606807650426899),(149,118208171532312),(154,12322888959833724805134),(156,8634112156677162000526),(158,170161456581001661057138453087064393228314),(169,103367400792108542871592982),(171,1585320401323032608),(173,105563720261665),(185,37783433399996379969069082),(193,17833685210871661313736710),(195,12322920481182758551622),(201,1998962),(202,36876591425261138560073742),(203,36876591425296876782157856),(208,1860106500589863015),(210,7870515857365382818178954634428448),(213,13577348635934797389872),(214,12483739762),(215,123709756498077),(218,36876591425274334310449174),(221,227057339383918),(222,237502699847790),(223,12282224726),(224,230905630081134),(226,235303676592238),(229,96718677800160054364004384),(230,12766142253354638237722),(231,233104653336686),(232,4501537039218259673114),(233,36876591425261138560106518),(244,36876591425293576435097629),(253,123155906789409),(256,36876591425279282448302112),(258,37478951172067865624117276),(261,4501537039218326855706),(263,968376735967207579),(273,4501469473131100495894),(274,1013406134097363089),(276,136900741759090),(282,8275525211326837564984527602057241),(283,12483256435),(285,27506161805062804009533446),(292,12986944727088460570656),(298,37783285790013895976951867),(299,1085493966919884864),(330,4501537039221481291850),(333,1837521980254511180),(334,16980582514),(336,4501523528419377602586),(345,14698373279),(354,16376021106),(355,16913465458),(358,13355960682153648021583),(363,15704932475),(369,12550856818),(376,121510464536690),(379,544759510679549847462653173908),(380,16711630971),(387,16912957563),(388,105563585519647),(389,1581110),(394,15827801854637481967630),(401,1499200),(463,511845826872498372792515987967441006690352),(477,1013410532143865998),(551,213856219643910),(556,224851335921670),(558,3449143),(561,3547451),(564,3514653),(569,3514655),(593,10551929453568162258970),(600,222656742391880),(608,3514703),(614,3514711),(617,3514715),(623,34156139369260889183739936),(631,3481963),(632,1013428124329910414),(640,3449203),(648,16711950551),(656,968361341596418201),(659,87971601694743),(660,4243215057748501389391),(713,12322934001327489499150),(715,138542827675707),(717,16913350779),(786,1794075),(809,10551947470165694996494),(810,86441775180659589822799886),(812,16980517099),(816,3514721),(822,16980386011),(828,12987016787981905813536),(837,14429905055),(838,87421510336535),(841,136352327213111),(843,1013397337870123150),(844,16913400043),(872,14429708342),(873,96217938911248),(876,62870636635070971071570062),(889,138553499279516),(898,1794141),(902,85771571437601),(912,6789122479188201341017),(922,15704998011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1951275,get4 s1951275 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1951275 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1c410581f900a5 0x16c40f485670d2e 0x6c2d080270016 0xe4c00785c10056) (w 0x5400285c3002e 0x42be80330b7e 0x39c05c400f8012 0x140c07c81208037)) (q (w 0x3a4258824d0476 0x92415f82bd0572 0x124001801b0b82 0x14a414581530ace) (w 0x16c42de81e90462 0x130400a800b0d16 0x14040e284d3099a 0xe1c983e50382))) (q (q (w 0x148422c82350aa1 0x54c0dc85bd021e 0x159c34b85c10d1a 0x1c4006808300f2) (w 0xc2ca82a10312 0xb342e281330b42 0x135c26684ef08ba 0x6840e281cf0382)) (q (w 0x42be800f07ca 0x142e180170726 0x2401985bf002a 0x2f400a80b68003) (w 0x168415081ac8007 0x16540018071010a 0x142e180170726 0xe00480010066)))) (q (q (q (w 0x1a5c0c383390b81 0x1684017807105ce 0x19c260828b05c6 0xfac1188223038a) (w 0xe4c001868b0b7a 0x5400285c3002e 0x2400080330b7e 0x33c1dd85c08007)) (q (w 0x37a006c00b005a 0x9c2de82250266 0x170427885370b42 0xb406780d303d2) (w 0x159c2df824b0b62 0x16541f681c509a6 0xe4c0048033001a 0x3e00285c3002e))) (q (q (w 0x2440a9820f0b79 0x13342df802701e6 0xcc2ca83ed038a 0x170c00b83930012) (w 0x2c401a401b800a 0x57c009811d006e 0x1c3406881770aa2 0x34007801b0b82)) (q (w 0x92c00280030ace 0x405e8015002e 0x2f400a85270012 0xa0c36c40038002) (w 0x15440af8449023a 0x334063800b02ee 0x362be80bd0b82 0x1a4c28882d500dd))))) (q (q (q (q (w 0x4740db8007024a 0x1c8411140078212 0x2f403285bd00d2 0x5c40ba8107008a) (w 0xe7c0c18204801f 0x42c0d583610282 0x6d407581b70b96 0x66c00781c703c2)) (q (w 0x5c40ba85c7020e 0x1c0af80c302c2 0x16c406283090182 0x15f405e85950896) (w 0x11740dd850709ea 0x92c006802b0382 0x24a003c5c30726 0x51c0a285c5039a))) (q (q (w 0x5c004812f025a 0xc6c17b400f8b7e 0x82c0fc81f50b9a 0xb342e240138b42) (w 0x11400982e30266 0x314184800f020e 0x1c00581110b62 0x7140e784d309de)) (q (w 0xe4c125800d0056 0x16fc00285c3002e 0x15f405e80090066 0x7c05280a30a6e) (w 0xc2be8019004a 0x600a80170002 0xc1c10581f90b61 0x19b401585cd0896)))) (q (q (q (w 0xc22001c5a1001a 0x340d780078896 0x15f400a80a30006 0x74c01d844e8007) (w 0x1c417f8097034a 0x80c23484a50a2a 0x7140dd82fd05ea 0xac2e6859b0ace)) (q (w 0x802006c66d035e 0x171a007c203027a 0xbd417f86790876 0x714330800f0b9a) (w 0xf94010400f8726 0x4cc01182d68027 0x3c2b3401b8012 0x4cc00685c10026))) (q (q (w 0x2400c85370006 0x42be8025003e 0x5c12585c30726 0xb6c00d8061000a) (w 0x3600085b103c6 0x32007c69301f9 0x1bca006c0010c4a 0x474092843f003a)) (q (w 0x2c0bb844b02be 0x6429b8015001a 0x2400b80010afa 0x2c12b400d800a) (w 0x17342ca85c703f2 0xc64251820b0cf2 0xbd4046807105fe 0x6429b800305fa)))))) (q (q (q (q (q (w 0x2412580010afa 0x1984239800d0b42 0x170c00b8393038a 0x124023401b800a) (w 0x1c417f81d3032e 0x6c2de82fd05ea 0x15f400c85370006 0x92c2e183930002)) (q (w 0x6e0028009002e 0x170200ec0130b85 0x3400e801b011e 0x137a00dc0050002) (w 0xdec2e383610e0a 0xde432c85cb0b82 0x1cd418382f9011e 0x14dc001800d0036))) (q (q (w 0x92c004857d0032 0x142e180170726 0x109c0c940038002 0x3611b873506f2) (w 0xa841bc84270589 0x16c400585950272 0x82c0e881f70302 0x21c2b3831f001a)) (q (w 0xe4c17e82f500e2 0x168400a85c3002e 0x400182b3003a 0x5619a80050012) (w 0x19b42e6830702e5 0x1c404385c10ace 0x168400e82fd002a 0xe4c00080030566)))) (q (q (q (w 0x600285c3002e 0x21c10581fd0acd 0x173418382fd00e2 0x170c00b83930cda) (w 0x14159801d0b42 0x82c0fb804a8007 0x21c2b3831f001a 0xc17e82f500e2)) (q (w 0xe4c15985a1003a 0xe00285c3002e 0xc17a83190119 0x172c05685c4801b) (w 0x112422285c70d32 0x1c417f80ab02b6 0x342e682fd05ea 0x5c1c981c508e6))) (q (q (w 0x742be80010b86 0xc04785c1000a 0x540068306802b 0xbf404486f2801b) (w 0xf414d4015866a 0x98c15b82b10b7a 0x6540ab81970092 0xbfc18c856703f6)) (q (w 0x419a801505ea 0x198423980030afa 0xe4c0068013038a 0x5600285c3002e) (w 0xbf403880070155 0x11cc00a85c1035e 0x400b8393038a 0x3400980030afa))))) (q (q (q (q (w 0x3a003c0050b86 0x16f421f83c703f6 0xbc40c982ff0632 0x16542e585c105f6) (w 0xb8c14e866d03e2 0x1c205859b05ae 0xc00681330b8a 0xc540e240038012)) (q (w 0x1e1c983eb0462 0x171c02b844902b5 0x13041a4859305c6 0xc41c981c5052a) (w 0xcc11e80070b7a 0x400b80050b86 0x16fc00481330b8a 0x142e180130006))) (q (q (w 0xc8c14e8596801b 0xf7c2ca85cb009a 0x170c1f583e507da 0x44411482c6801f) (w 0x14dc369812f0cb2 0x99c13485c50b8e 0x6fc0038135047a 0x2c2d886550afa)) (q (w 0x71426084730002 0x16fc00685a1001e 0xe4c00480030066 0x6b400285c3002e) (w 0xa841854013801a 0x15f4329808102b6 0x27c0898010802b 0xdec0144011863a)))) (q (q (q (w 0x4432c83790b8e 0x7d407284450b96 0x1c403c81e50ace 0x2c2ca82a10312) (w 0x118c0dd84f5066a 0xb342e2812f037a 0x4c00a81cf09de 0x168400781c508e6)) (q (w 0x16fc0048033001a 0x5c1c980010006 0x472005c0050b86 0x57c3458039024e) (w 0x1b4c0b085bd01c6 0x47c1d081350a6e 0x171c141837b04ce 0xe4c125865906f2))) (q (q (w 0xde2008c3350b86 0x1734182825506f6 0x16c40f485670022 0xb342e280150016) (w 0x130427a84ef0026 0x7140dd81cf08e6 0xe4c00685a1001e 0x400285c3002e)) (q (w 0x2400180330b7e 0x172c06c81ca8017 0x3628886d10256 0x8c400382e700cd) (w 0x14dc024800d0b7a 0x15f40738225016a 0x7e410580710102 0xe4c01581bb094a))))))) (q (q (w 0xc4032400d8b86 0xb3400382e30b7a 0x409985c5047a 0xac0e784ef0b7e) (w 0xc019800b0b82 0x170c00b83930012 0x340294007800a 0xac2d881e90ace)) (q (w 0x112c2d085c30726 0xcc00585c1000e 0x5c00080030b7e 0x50012) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h67 h69 h73 h85 h95 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u21 := (R u85 Z1023 85)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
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
  have good : Claims4 f s1951275 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1514,(R u128 Z3114 128),Z4153⟩,⟨Z634,Z2057,Z3539,Z634⟩,⟨(R u82 Z906 82),Z2330,Z3837,(R u82 Z906 82)⟩,⟨Z1235,Z2781,Z3970,Z1235⟩⟩,⟨⟨Z316,(R (R Z1630 u31 31) u64 64),(R Z3201 u64 64),Z316⟩,⟨Z724,Z2175,Z3602,Z724⟩,⟨(R u18 Z985 18),(R u63 Z2385 63),Z3881,(R u18 Z985 18)⟩,⟨(R u18 Z1299 18),(R Z2883 u64 64),(R u97 Z4052 97),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z421 1),Z1872,(R u128 (R u127 Z3295 127) 128),(R u1 Z421 1)⟩,⟨Z780,Z2230,Z3686,Z780⟩,⟨(R u18 Z1094 18),(R Z2460 u64 64),Z3913,(R u18 Z1094 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R (R Z2961 u105 105) u123 123) u125 125),(R u97 Z4086 97),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z548,Z2011,Z3337,Z548⟩,⟨Z804,Z2285,Z3763,Z804⟩,⟨Z1182,Z2652,Z3939,Z1182⟩,⟨Z1436,(R u63 Z3024 63),Z4118,Z1436⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1528,(R u63 Z3128 63),Z4157⟩,⟨Z654,Z2065,Z3553,Z654⟩,⟨Z917,Z2335,Z3859,Z917⟩,⟨Z1248,(R u63 Z2814 63),Z3979,Z1248⟩⟩,⟨⟨Z320,(R u34 Z1719 34),(R Z3228 u125 125),Z320⟩,⟨(R Z747 u31 31),Z2196,Z3619,(R Z747 u31 31)⟩,⟨(R u82 Z1000 82),(R u63 Z2394 63),Z3885,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),(R u128 Z2899 128),Z4061,(R u82 Z1319 82)⟩⟩,⟨⟨Z512,(R u34 Z1918 34),(R u128 (R u127 Z3299 127) 128),Z512⟩,⟨Z785,Z2236,Z3716,Z785⟩,⟨(R u85 (R u82 Z1109 82) 85),Z2499,Z3917,(R u85 (R u82 Z1109 82) 85)⟩,⟨Z1400,Z2966,(R u97 Z4098 97),Z1400⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z2020,Z3456,(R (R Z564 u67 67) u73 73)⟩,⟨Z808,Z2295,Z3786,Z808⟩,⟨Z1197,Z2682,Z3949,Z1197⟩,⟨(R (R Z1471 u21 21) u31 31),(R u63 Z3031 63),Z4122,(R (R Z1471 u21 21) u31 31)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1536,(R u63 Z3138 63),Z4161⟩,⟨(R (R Z669 u69 69) u73 73),(R Z2089 u33 33),Z3574,(R (R Z669 u69 69) u73 73)⟩,⟨Z948,Z2343,Z3866,Z948⟩,⟨Z1262,(R u63 Z2821 63),Z4029,Z1262⟩⟩,⟨⟨Z346,Z1763,(R u63 Z3241 63),Z346⟩,⟨Z751,(R (R (R Z2220 u99 99) u105 105) u123 123),Z3635,Z751⟩,⟨(R u85 Z1058 85),(R u63 Z2401 63),Z3897,(R u85 Z1058 85)⟩,⟨Z1337,Z2929,(R u97 Z4066 97),Z1337⟩⟩,⟨⟨Z525,Z1979,Z3318,Z525⟩,⟨Z790,Z2255,Z3735,Z790⟩,⟨(R (R Z1153 u21 21) u31 31),Z2606,(R u97 Z3927 97),(R (R Z1153 u21 21) u31 31)⟩,⟨Z1412,(R Z2990 u50 50),Z4105,Z1412⟩⟩,⟨⟨Z618,Z2028,Z3464,Z618⟩,⟨Z812,Z2300,Z3816,Z812⟩,⟨Z1211,Z2721,Z3956,Z1211⟩,⟨(R u85 Z1490 85),Z3071,Z4129,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨Z309,Z1606,Z3195,Z4165⟩,⟨Z695,(R u34 Z2134 34),Z3589,Z695⟩,⟨(R (R Z964 u67 67) u81 81),Z2365,Z3875,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2859,Z4041,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z404,(R u34 Z1810 34),(R u128 (R u127 Z3291 127) 128),Z404⟩,⟨(R (R Z775 u95 95) u111 111),Z2224,Z3651,(R (R Z775 u95 95) u111 111)⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),Z2453,Z3906,(R u85 (R (R Z1074 u69 69) u81 81) 85)⟩,⟨(R Z1367 u31 31),Z2935,Z4078,(R Z1367 u31 31)⟩⟩,⟨⟨Z531,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3327,Z531⟩,⟨Z794,(R (R Z2275 u100 100) u106 106),Z3759,Z794⟩,⟨(R u85 Z1158 85),(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z3934,(R u85 Z1158 85)⟩,⟨Z1423,(R (R Z3012 u106 106) u114 114),Z4111,Z1423⟩⟩,⟨⟨Z628,Z2037,Z3493,Z628⟩,⟨Z817,(R (R (R Z2326 u101 101) u111 111) u125 125),Z3830,Z817⟩,⟨Z1218,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),Z3960,Z1218⟩,⟨Z1504,(R Z3093 u64 64),Z4136,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1516,(R u63 Z3125 63),Z4154⟩,⟨Z637,(R (R Z2058 u100 100) u102 102),Z3540,Z637⟩,⟨(R u82 Z907 82),Z2331,Z3848,(R u82 Z907 82)⟩,⟨Z1236,(R (R Z2805 u102 102) u114 114),Z3971,Z1236⟩⟩,⟨⟨Z317,(R (R Z1631 u31 31) u64 64),(R u128 Z3214 128),Z317⟩,⟨Z726,Z2191,Z3613,Z726⟩,⟨(R u82 Z997 82),(R u63 Z2388 63),Z3882,(R u82 Z997 82)⟩,⟨(R u18 Z1302 18),(R Z2884 u64 64),Z4053,(R u18 Z1302 18)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1875 u33 33),(R u128 (R u127 Z3296 127) 128),(R u1 Z423 1)⟩,⟨Z781,Z2231,Z3688,Z781⟩,⟨(R u85 (R u82 Z1103 82) 85),(R Z2461 u64 64),Z3914,(R u85 (R u82 Z1103 82) 85)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R (R Z2963 u105 105) u113 113) u125 125),(R u97 Z4092 97),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z557,Z2013,Z3339,Z557⟩,⟨Z805,Z2286,Z3764,Z805⟩,⟨Z1190,Z2664,Z3940,Z1190⟩,⟨Z1447,(R u63 Z3025 63),Z4119,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1529,(R u63 Z3135 63),Z4158⟩,⟨Z660,Z2076,Z3559,Z660⟩,⟨Z926,Z2337,Z3860,Z926⟩,⟨Z1254,(R u63 Z2815 63),Z3980,Z1254⟩⟩,⟨⟨Z334,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3237 63),Z334⟩,⟨(R Z748 u31 31),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z3620,(R Z748 u31 31)⟩,⟨(R u82 Z1009 82),(R u63 Z2396 63),Z3886,(R u82 Z1009 82)⟩,⟨(R u82 Z1322 82),(R Z2908 u119 119),Z4062,(R u82 Z1322 82)⟩⟩,⟨⟨Z519,Z1958,(R u128 (R u127 Z3300 127) 128),Z519⟩,⟨Z786,Z2240,Z3719,Z786⟩,⟨(R u82 Z1119 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3918,(R u82 Z1119 82)⟩,⟨Z1401,Z2968,(R u97 Z4100 97),Z1401⟩⟩,⟨⟨Z595,Z2021,Z3460,Z595⟩,⟨Z809,Z2296,Z3789,Z809⟩,⟨Z1200,(R (R Z2699 u100 100) u114 114),Z3950,Z1200⟩,⟨(R (R Z1473 u21 21) u31 31),(R u63 Z3035 63),Z4123,(R (R Z1473 u21 21) u31 31)⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1538,(R u63 Z3139 63),Z4162⟩,⟨(R (R Z670 u69 69) u73 73),(R u34 Z2119 34),Z3575,(R (R Z670 u69 69) u73 73)⟩,⟨Z950,Z2345,Z3868,Z950⟩,⟨Z1268,(R u63 Z2823 63),Z4030,Z1268⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1764,(R u63 Z3242 63),(R (R Z347 u67 67) u69 69)⟩,⟨Z761,(R (R (R Z2221 u99 99) u111 111) u123 123),Z3639,Z761⟩,⟨(R u85 Z1064 85),(R u63 Z2402 63),Z3902,(R u85 Z1064 85)⟩,⟨Z1341,Z2932,Z4068,Z1341⟩⟩,⟨⟨Z528,Z1982,Z3319,Z528⟩,⟨Z791,Z2256,Z3739,Z791⟩,⟨(R Z1154 u31 31),Z2615,Z3928,(R Z1154 u31 31)⟩,⟨Z1413,(R Z2991 u50 50),Z4108,Z1413⟩⟩,⟨⟨Z620,Z2029,Z3465,Z620⟩,⟨Z813,Z2302,Z3823,Z813⟩,⟨Z1213,(R Z2722 u21 21),Z3957,Z1213⟩,⟨(R (R Z1496 u95 95) u125 125),Z3085,Z4130,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z310,Z1618,(R Z3198 u64 64),Z4166⟩,⟨Z718,(R u34 Z2137 34),Z3591,Z718⟩,⟨(R (R Z966 u67 67) u81 81),Z2371,Z3876,(R (R Z966 u67 67) u81 81)⟩,⟨Z1288,Z2871,Z4044,Z1288⟩⟩,⟨⟨(R u1 Z408 1),Z1854,(R u128 (R u127 Z3292 127) 128),(R u1 Z408 1)⟩,⟨(R (R Z776 u95 95) u111 111),Z2226,Z3670,(R (R Z776 u95 95) u111 111)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2456 u64 64),Z3907,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1370,Z2938,(R u97 Z4080 97),Z1370⟩⟩,⟨⟨Z536,(R (R (R Z2006 u99 99) u101 101) u111 111),Z3328,Z536⟩,⟨Z795,Z2276,Z3760,Z795⟩,⟨Z1161,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3936,Z1161⟩,⟨Z1425,(R (R Z3017 u106 106) u114 114),Z4112,Z1425⟩⟩,⟨⟨Z630,Z2045,Z3495,Z630⟩,⟨Z820,(R (R (R Z2327 u101 101) u105 105) u125 125),Z3831,Z820⟩,⟨Z1222,Z2753,Z3965,Z1222⟩,⟨Z1507,(R Z3094 u64 64),Z4137,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z1525,(R u63 Z3126 63),Z4155⟩,⟨Z647,(R (R Z2059 u100 100) u102 102),Z3542,Z647⟩,⟨(R u82 Z910 82),Z2332,Z3854,(R u82 Z910 82)⟩,⟨Z1242,(R u63 Z2808 63),Z3977,Z1242⟩⟩,⟨⟨Z318,(R u128 Z1648 128),(R u128 Z3215 128),Z318⟩,⟨Z729,Z2193,Z3614,Z729⟩,⟨(R u82 Z998 82),(R u63 Z2390 63),Z3883,(R u82 Z998 82)⟩,⟨(R u18 Z1303 18),(R u128 Z2896 128),Z4055,(R u18 Z1303 18)⟩⟩,⟨⟨Z497,(R u34 Z1906 34),(R u128 (R u127 Z3297 127) 128),Z497⟩,⟨Z783,Z2233,Z3691,Z783⟩,⟨(R u85 (R u82 Z1107 82) 85),(R u128 Z2473 128),Z3915,(R u85 (R u82 Z1107 82) 85)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),(R u97 Z4094 97),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z2016,Z3341,(R (R Z559 u67 67) u73 73)⟩,⟨Z806,Z2293,Z3773,Z806⟩,⟨Z1191,Z2665,Z3946,Z1191⟩,⟨(R (R Z1469 u21 21) u31 31),(R u63 Z3029 63),Z4120,(R (R Z1469 u21 21) u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1532,(R u63 Z3136 63),Z4159⟩,⟨(R (R Z665 u69 69) u73 73),Z2077,Z3561,(R (R Z665 u69 69) u73 73)⟩,⟨Z935,Z2339,Z3861,Z935⟩,⟨(R Z1256 u17 17),(R u63 Z2817 63),(R u97 Z4021 97),(R Z1256 u17 17)⟩⟩,⟨⟨Z335,Z1751,(R u63 Z3238 63),Z335⟩,⟨(R Z749 u31 31),(R (R (R Z2218 u99 99) u105 105) u111 111),Z3632,(R Z749 u31 31)⟩,⟨(R u85 Z1051 85),(R u63 Z2398 63),Z3895,(R u85 Z1051 85)⟩,⟨(R u82 Z1323 82),Z2912,Z4063,(R u82 Z1323 82)⟩⟩,⟨⟨Z522,Z1962,(R u128 Z3316 128),Z522⟩,⟨Z787,Z2241,Z3722,Z787⟩,⟨Z1129,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3924,Z1129⟩,⟨Z1404,Z2969,(R u97 Z4102 97),Z1404⟩⟩,⟨⟨Z614,Z2025,Z3462,Z614⟩,⟨Z810,Z2297,Z3792,Z810⟩,⟨Z1202,Z2700,Z3951,Z1202⟩,⟨(R u85 Z1478 85),(R u63 Z3036 63),Z4124,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨Z300,Z1540,(R u63 Z3140 63),Z4163⟩,⟨Z671,(R u34 Z2122 34),Z3579,Z671⟩,⟨Z952,Z2358,Z3873,Z952⟩,⟨Z1274,(R u63 Z2824 63),(R u97 Z4037 97),Z1274⟩⟩,⟨⟨Z400,(R Z1769 u33 33),(R u63 Z3244 63),Z400⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z3641,(R (R Z773 u95 95) u111 111)⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),Z2435,Z3903,(R u85 (R (R Z1070 u69 69) u81 81) 85)⟩,⟨(R Z1364 u31 31),Z2933,Z4070,(R Z1364 u31 31)⟩⟩,⟨⟨Z529,Z1983,Z3323,Z529⟩,⟨Z792,Z2268,Z3756,Z792⟩,⟨(R (R Z1155 u21 21) u31 31),Z2619,Z3929,(R (R Z1155 u21 21) u31 31)⟩,⟨Z1415,Z2992,Z4109,Z1415⟩⟩,⟨⟨Z621,Z2031,Z3467,Z621⟩,⟨Z814,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3826,Z814⟩,⟨Z1214,(R Z2724 u21 21),Z3958,Z1214⟩,⟨Z1500,Z3091,Z4132,Z1500⟩⟩⟩,⟨⟨⟨Z314,(R (R Z1628 u31 31) u64 64),(R Z3199 u64 64),Z4167⟩,⟨Z720,Z2170,Z3595,Z720⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2376 u102 102) u106 106),Z3877,(R (R Z967 u67 67) u81 81)⟩,⟨(R u18 Z1290 18),(R Z2880 u64 64),Z4047,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1866,(R u128 (R u127 Z3293 127) 128),(R u1 Z417 1)⟩,⟨Z777,Z2228,Z3683,Z777⟩,⟨(R u18 Z1088 18),(R Z2458 u64 64),Z3909,(R u18 Z1088 18)⟩,⟨(R Z1388 u95 95),(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),(R u97 Z4082 97),(R Z1388 u95 95)⟩⟩,⟨⟨Z544,(R (R (R Z2009 u99 99) u111 111) u119 119),Z3333,Z544⟩,⟨Z796,Z2282,Z3761,Z796⟩,⟨(R u85 Z1167 85),(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z3937,(R u85 Z1167 85)⟩,⟨Z1426,(R u63 Z3019 63),Z4113,Z1426⟩⟩,⟨⟨Z631,Z2046,Z3496,Z631⟩,⟨(R u18 Z894 18),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3833,(R u18 Z894 18)⟩,⟨Z1225,Z2755,(R u97 Z3968 97),Z1225⟩,⟨Z1510,(R Z3096 u64 64),Z4139,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z1527,(R u63 Z3127 63),Z4156⟩,⟨Z648,(R (R Z2063 u100 100) u102 102),Z3543,Z648⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2333,Z3858,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1247,(R u63 Z2811 63),Z3978,Z1247⟩⟩,⟨⟨Z319,(R Z1653 u95 95),Z3220,Z319⟩,⟨Z735,Z2195,Z3616,Z735⟩,⟨(R u82 Z999 82),(R u63 Z2392 63),Z3884,(R u82 Z999 82)⟩,⟨(R u18 Z1306 18),Z2897,Z4060,(R u18 Z1306 18)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R u34 Z1917 34),(R u128 (R u127 Z3298 127) 128),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,⟨Z784,Z2235,Z3704,Z784⟩,⟨(R u85 (R u82 Z1108 82) 85),(R u128 Z2475 128),Z3916,(R u85 (R u82 Z1108 82) 85)⟩,⟨Z1394,Z2965,(R u97 Z4096 97),Z1394⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z2019,Z3424,(R (R Z562 u67 67) u73 73)⟩,⟨Z807,Z2294,Z3784,Z807⟩,⟨Z1192,Z2678,(R u97 Z3948 97),Z1192⟩,⟨(R Z1470 u31 31),(R u63 Z3030 63),Z4121,(R Z1470 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1535,(R u63 Z3137 63),Z4160⟩,⟨(R (R Z666 u69 69) u73 73),Z2083,Z3572,(R (R Z666 u69 69) u73 73)⟩,⟨Z937,Z2341,Z3864,Z937⟩,⟨(R Z1259 u17 17),(R u63 Z2820 63),Z4028,(R Z1259 u17 17)⟩⟩,⟨⟨Z336,Z1754,(R u63 Z3239 63),Z336⟩,⟨(R Z750 u31 31),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3633,(R Z750 u31 31)⟩,⟨(R u85 Z1053 85),(R u63 Z2399 63),Z3896,(R u85 Z1053 85)⟩,⟨(R u82 Z1329 82),Z2916,Z4064,(R u82 Z1329 82)⟩⟩,⟨⟨Z524,Z1971,Z3317,Z524⟩,⟨Z789,Z2242,Z3733,Z789⟩,⟨(R (R Z1151 u21 21) u31 31),Z2594,Z3925,(R (R Z1151 u21 21) u31 31)⟩,⟨Z1407,Z2978,Z4104,Z1407⟩⟩,⟨⟨Z616,Z2026,Z3463,Z616⟩,⟨Z811,Z2299,Z3806,Z811⟩,⟨Z1210,Z2706,Z3952,Z1210⟩,⟨Z1479,(R u63 Z3037 63),Z4128,Z1479⟩⟩⟩,⟨⟨⟨Z308,Z1551,Z3177,Z4164⟩,⟨Z694,(R u34 Z2132 34),Z3586,Z694⟩,⟨Z961,Z2359,Z3874,Z961⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 Z2826 63),Z4039,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z403,(R u34 Z1800 34),(R (R u63 (R Z3247 u31 31) 63) u64 64),Z403⟩,⟨(R (R Z774 u95 95) u111 111),Z2223,Z3644,(R (R Z774 u95 95) u111 111)⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),Z2446,(R u97 Z3905 97),(R u85 (R (R Z1072 u69 69) u81 81) 85)⟩,⟨(R Z1366 u31 31),Z2934,Z4077,(R Z1366 u31 31)⟩⟩,⟨⟨Z530,Z1984,Z3325,Z530⟩,⟨Z793,(R (R Z2270 u100 100) u106 106),Z3758,Z793⟩,⟨(R u85 Z1156 85),Z2620,Z3931,(R u85 Z1156 85)⟩,⟨Z1421,Z2995,Z4110,Z1421⟩⟩,⟨⟨Z622,Z2034,Z3488,Z622⟩,⟨Z815,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3829,Z815⟩,⟨Z1216,(R Z2726 u21 21),Z3959,Z1216⟩,⟨Z1503,(R Z3092 u64 64),Z4135,Z1503⟩⟩⟩,⟨⟨⟨Z315,(R (R Z1629 u31 31) u64 64),(R Z3200 u64 64),Z315⟩,⟨Z721,Z2171,Z3596,Z721⟩,⟨(R u18 Z981 18),(R (R Z2381 u102 102) u106 106),Z3880,(R u18 Z981 18)⟩,⟨(R u18 Z1293 18),(R Z2881 u64 64),Z4048,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z420 1),Z1867,(R u128 (R u127 Z3294 127) 128),(R u1 Z420 1)⟩,⟨Z779,Z2229,Z3684,Z779⟩,⟨(R u18 Z1089 18),(R Z2459 u64 64),Z3912,(R u18 Z1089 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R (R Z2960 u113 113) u123 123) u125 125),(R u97 Z4084 97),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z545,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3335,Z545⟩,⟨Z797,Z2283,Z3762,Z797⟩,⟨(R (R Z1180 u95 95) u119 119),Z2647,Z3938,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1427,(R u63 Z3023 63),Z4115,Z1427⟩⟩,⟨⟨Z633,Z2047,Z3536,Z633⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2329,Z3835,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1231,(R Z2776 u50 50),Z3969,Z1231⟩,⟨Z1513,(R u128 Z3109 128),Z4140,Z1513⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
