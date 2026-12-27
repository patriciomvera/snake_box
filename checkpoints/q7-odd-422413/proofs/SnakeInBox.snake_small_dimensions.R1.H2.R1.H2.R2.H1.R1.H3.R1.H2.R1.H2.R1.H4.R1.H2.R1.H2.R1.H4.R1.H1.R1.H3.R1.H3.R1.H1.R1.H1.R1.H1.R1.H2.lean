import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2404417 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416639129) (lf 53332555800609) (lf 102264245534736)) (node (lf 14161191059) (lf 113812943986823) (lf 129758144315562) (lf 12214362166)) (node (lf 990895282450497676) (lf 1712209) (lf 9298276040562678857908) (lf 128657893703776)) (node (lf 12685025453) (lf 14430036119) (lf 3195205) (lf 12685025453))) (node (node (lf 11208417415) (lf 103916399583387) (lf 827491) (lf 113259898847256)) (node (lf 10268893331) (lf 14564335817) (lf 9298240007367613317292) (lf 119859250413626)) (node (lf 10773348927599370633250) (lf 132506252353741) (lf 1693419987324829752) (lf 138553901154406)) (node (lf 97318524526737) (lf 136904298930389) (lf 3440987) (lf 97318524526737))) (node (node (lf 11611021453) (lf 1548469) (lf 15638257863) (lf 1335363)) (node (lf 119307280507017) (lf 120410416439435) (lf 132507057856721) (lf 16643981379)) (node (lf 96218610196615) (lf 133605361361107) (lf 139104127525053) (lf 96218610196615)) (node (lf 1466419) (lf 121510733439131) (lf 3228009) (lf 1466419))) (node (node (lf 13892706439) (lf 811075) (lf 136905372803241) (lf 100067235512366)) (node (lf 14698111115) (lf 14027432077) (lf 16443662547) (lf 126458199326806)) (node (lf 32438747504683) (lf 14832836821) (lf 3326245) (lf 32438747504683)) (node (lf 12685058197) (lf 139103322218715) (lf 3424633) (lf 12685058197)))) (node (node (node (lf 1204363) (lf 12416524441) (lf 1585320401054597152) (lf 15369109520)) (node (lf 12013756563) (lf 963883583378350214) (lf 68726792478797) (lf 123157516910646)) (node (lf 1261718) (lf 53331750412305) (lf 2039991) (lf 138553498501216)) (node (lf 15906349229) (lf 53332287348761) (lf 3211591) (lf 15906349229))) (node (node (lf 84122371432583) (lf 102816283967642) (lf 1908965) (lf 15369175064)) (node (lf 14429659287) (lf 14564270217) (lf 925743) (lf 128655343566906)) (node (lf 1417385) (lf 123709085524113) (lf 16712016089) (lf 138554169589866)) (node (lf 132503030849705) (lf 123709622395033) (lf 3375457) (lf 132503030849705))) (node (node (lf 96216999387275) (lf 2072765) (lf 15504007335) (lf 14362632278)) (node (lf 972878684850667668) (lf 1053955576194228362) (lf 132506990739664) (lf 123159127523406)) (node (lf 6715398561535624495238) (lf 120410953375891) (lf 139104060407996) (lf 6715398561535624495238)) (node (lf 133603213598867) (lf 120960977551514) (lf 3309933) (lf 133603213598867))) (node (node (lf 97316511015049) (lf 1745097) (lf 9150666052578913616040) (lf 117659421818926)) (node (lf 12550627467) (lf 1695823) (lf 1099011914909499570) (lf 136353804124246)) (node (lf 102816082649227) (lf 14832803989) (lf 3408183) (lf 102816082649227)) (node (lf 1396146674501828646) (lf 139103053766861) (lf 3187075) (lf 1396146674501828646)))) (node (node (node (lf 2617319431) (lf 1531963) (lf 15101296848) (lf 133050571571216)) (node (lf 12147925139) (lf 7047028807) (lf 132507057873069) (lf 128655075131446)) (node (lf 53328528744465) (lf 123709085573325) (lf 1892567) (lf 16108003440)) (node (lf 97318524510351) (lf 66526963769369) (lf 3440975) (lf 97318524510351))) (node (node (lf 9597722763) (lf 12685107381) (lf 7047274595) (lf 133051108442136)) (node (lf 12282159239) (lf 58829979639883) (lf 843855) (lf 138550948364346)) (node (lf 1876141) (lf 8855378520966094717072) (lf 136905641107641) (lf 136355683172466)) (node (lf 11879686289) (lf 9150562459341049888920) (lf 3514795) (lf 11879686289))) (node (node (lf 113809185431687) (lf 12617973936) (lf 1908841) (lf 15436374118)) (node (lf 50031738707979) (lf 7315497035) (lf 1085497268139327664) (lf 131955220676686)) (node (lf 11879653543) (lf 1089990970819895442) (lf 3350935) (lf 11879653543)) (node (lf 1482805) (lf 53332555817037) (lf 3359091) (lf 1482805))) (node (node (lf 114910844559497) (lf 1876181) (lf 7181459499) (lf 15369355310)) (node (lf 12684845205) (lf 12322785372643846045710) (lf 139104664576213) (lf 126458467762266)) (node (lf 8633913991695816810658) (lf 1540279456911474710) (lf 3359035) (lf 8633913991695816810658)) (node (lf 828762948696850582) (lf 15101305045) (lf 3416479) (lf 828762948696850582)))) (node (node (node (lf 11208302727) (lf 1414163272303001626) (lf 133606435250403) (lf 95667712540696)) (node (lf 954862087250813074) (lf 14027399367) (lf 139104396091565) (lf 138550679928886)) (node (lf 1368227) (lf 132505178595529) (lf 2039929) (lf 128658296356966)) (node (lf 96768768655502) (lf 123709622509769) (lf 3490135) (lf 96768768655502))) (node (node (lf 13624270987) (lf 12685107381) (lf 6913024071) (lf 11678277678)) (node (lf 1253401) (lf 129206509478091) (lf 1974385) (lf 15033172035)) (node (lf 30239724216359) (lf 1728595) (lf 1711436585663037500) (lf 30239724216359)) (node (lf 16174686377) (lf 1558296054712647706) (lf 3309923) (lf 16174686377))) (node (node (lf 11745222795) (lf 1507504) (lf 136905372803303) (lf 16241680498)) (node (lf 1794203) (lf 15906480331) (lf 1666395641519816754) (lf 119861129461846)) (node (lf 11879653513) (lf 14564368595) (lf 3383707) (lf 11879653513)) (node (lf 16443154611) (lf 68725987057749) (lf 3539315) (lf 16443154611))) (node (node (lf 1812127763) (lf 56630687948871) (lf 129207851638955) (lf 133052584837166)) (node (lf 103364428988556) (lf 936862535504150670) (lf 9298276040563618513108) (lf 136354072559706)) (node (lf 11879686315) (lf 119311441748119) (lf 3522875) (lf 11879686315)) (node (lf 66524279136281) (lf 16980353237) (lf 3383707) (lf 66524279136281))))) (node (node (node (node (lf 1138823) (lf 16711622839) (lf 1585320401323098192) (lf 113259361976336)) (node (lf 10403111059) (lf 127008023109831) (lf 1062978719843958954) (lf 113261912113206)) (node (lf 120958896734348) (lf 53331750412365) (lf 2040051) (lf 131956428636256)) (node (lf 11879686285) (lf 972895731106496662) (lf 3227973) (lf 11879686285))) (node (node (lf 13355901063) (lf 103366643826858) (lf 860261) (lf 117657945423896)) (node (lf 118207768879251) (lf 15638077641) (lf 925803) (lf 123157785346106)) (node (lf 1384611) (lf 123709085556881) (lf 16712114409) (lf 131957099724906)) (node (lf 132503030849709) (lf 123709622493337) (lf 3490139) (lf 132503030849709))) (node (node (lf 918828891648401546) (lf 16980091061) (lf 15638257831) (lf 13825064995)) (node (lf 119309428007061) (lf 129206509461643) (lf 132507057856689) (lf 16912449603)) (node (lf 127005338443943) (lf 120410819158163) (lf 139104597410012) (lf 127005338443943)) (node (lf 63225878470707) (lf 120410684874907) (lf 3309929) (lf 63225878470707))) (node (node (lf 113811198697607) (lf 630857) (lf 132506789159081) (lf 102266258800686)) (node (lf 14698373275) (lf 15906611405) (lf 16443662515) (lf 128657222615126)) (node (lf 58827831894059) (lf 16443449557) (lf 3162407) (lf 58827831894059)) (node (lf 16443220149) (lf 15101305051) (lf 3449251) (lf 16443220149)))) (node (node (node (lf 1335435) (lf 16711622825) (lf 123709890961617) (lf 126453501706256)) (node (lf 14161240211) (lf 1035941177416278150) (lf 110016382146554406048989228) (lf 12214640694)) (node (lf 1261710) (lf 62127843434513) (lf 1990887) (lf 15436914790)) (node (lf 1433647) (lf 66526426882073) (lf 3342663) (lf 1433647))) (node (node (lf 900812294115631238) (lf 1548349) (lf 1941733) (lf 126454038577176)) (node (lf 118207768879239) (lf 15638012041) (lf 876647) (lf 131953878499386)) (node (lf 1482921) (lf 132505178546321) (lf 16712016057) (lf 133057014022256)) (node (lf 11879702673) (lf 136903761928345) (lf 3408225) (lf 11879702673))) (node (node (lf 113809185431691) (lf 16980091061) (lf 127008828350631) (lf 14631067738)) (node (lf 972878684850667656) (lf 1053962173263995018) (lf 132506990739632) (lf 15369617486)) (node (lf 8486322021408760414342) (lf 133605361344659) (lf 3162371) (lf 8486322021408760414342)) (node (lf 6863008549520194945170) (lf 120410617757850) (lf 3342701) (lf 6863008549520194945170))) (node (node (lf 114908697059465) (lf 1876169) (lf 1925227) (lf 119858445107246)) (node (lf 14698111115) (lf 5436465227) (lf 2007157) (lf 138552827412566)) (node (lf 129205167055019) (lf 16443416725) (lf 3424567) (lf 129205167055019)) (node (lf 1396146674501828630) (lf 14832853197) (lf 3219847) (lf 1396146674501828630)))) (node (node (node (lf 4764917767) (lf 33539064487963) (lf 15101264080) (lf 136349106503696)) (node (lf 14295408787) (lf 7047094345) (lf 139104127639757) (lf 131953610063926)) (node (lf 1335331) (lf 132505178595533) (lf 1892535) (lf 16242221170)) (node (lf 97318524477583) (lf 123709622509781) (lf 3359063) (lf 97318524477583))) (node (node (lf 10403029131) (lf 12685107373) (lf 7047274567) (lf 136349643374616)) (node (lf 14429642887) (lf 58829979607051) (lf 843823) (lf 13825065027)) (node (lf 1876149) (lf 8855446076609906966672) (lf 1121530463204868280) (lf 138554706460786)) (node (lf 16174686381) (lf 9150593986187843141784) (lf 3539297) (lf 16174686381))) (node (node (lf 11745239183) (lf 12617973936) (lf 66528037642343) (lf 15704809578)) (node (lf 1269907) (lf 6241787981) (lf 1990771) (lf 133054732320846)) (node (lf 12416524455) (lf 1089990970954113170) (lf 3449251) (lf 12416524455)) (node (lf 4094107701) (lf 68725987057755) (lf 3391859) (lf 4094107701))) (node (node (lf 792713258540826760) (lf 125358554317000) (lf 130307900334283) (lf 126455514972206)) (node (lf 12684845197) (lf 114912858300615) (lf 139104664576181) (lf 128657491050586)) (node (lf 8633859947400709554314) (lf 1540279456911376406) (lf 3391803) (lf 8633859947400709554314)) (node (lf 1515577) (lf 139103322218701) (lf 3441021) (lf 1515577)))) (node (node (node (lf 10134610055) (lf 1414163272302936090) (lf 1053968771944571042) (lf 100065759117336)) (node (lf 1237015) (lf 14564270279) (lf 132507057627309) (lf 12482797626)) (node (lf 1400995) (lf 114912858284177) (lf 1693419988130267224) (lf 131956831289446)) (node (lf 96218677297294) (lf 136904298930391) (lf 3539287) (lf 96218677297294))) (node (node (lf 11476885643) (lf 139100906021045) (lf 15638257891) (lf 12214255651)) (node (lf 31338296188951) (lf 129207314784459) (lf 7584194665) (lf 15435874371)) (node (lf 30239724199943) (lf 63227757764691) (lf 1711436585662906428) (lf 30239724199943)) (node (lf 132503030800529) (lf 1558296054712582170) (lf 3342691) (lf 132503030800529))) (node (node (lf 13892706443) (lf 581699) (lf 132506789404873) (lf 16644333688)) (node (lf 12550627475) (lf 13758980237) (lf 1666395641519685682) (lf 123159664394326)) (node (lf 15637815465) (lf 14832804051) (lf 3375385) (lf 15637815465)) (node (lf 12685090997) (lf 68725987057741) (lf 3252619) (lf 12685090997))) (node (node (lf 10134659219) (lf 98531217785703672605851654) (lf 129758144512202) (lf 136351119769646)) (node (lf 120956615032972) (lf 114363102478478) (lf 9298276040563618513076) (lf 138553095848026)) (node (lf 12684992683) (lf 14564384967) (lf 3350935) (lf 12684992683)) (node (lf 66524279021593) (lf 16980353229) (lf 10939924496) (lf 66524279021593))))) (node (node (node (node (lf 1204359) (lf 12416622745) (lf 1585320401323098144) (lf 119856431841296)) (node (lf 12013723795) (lf 118211393151111) (lf 129207784521898) (lf 117659958689846)) (node (lf 10403111055) (lf 53331750412361) (lf 2040039) (lf 133055940280416)) (node (lf 15906250925) (lf 1777753) (lf 3293509) (lf 15906250925))) (node (node (lf 13356032135) (lf 103366643826842) (lf 893029) (lf 119856968712216)) (node (lf 10268893319) (lf 14027399305) (lf 925799) (lf 15369453626)) (node (lf 1417379) (lf 132505178579089) (lf 16712114393) (lf 133056611369066)) (node (lf 11879702697) (lf 136903762026649) (lf 3539291) (lf 11879702697))) (node (node (lf 1171471) (lf 1548461) (lf 128108608413863) (lf 13825761358)) (node (lf 828746454143238280) (lf 129207314768011) (lf 132507057660081) (lf 117661569302606)) (node (lf 127005875364007) (lf 133604958691475) (lf 139104597409980) (lf 127005875364007)) (node (lf 133603213615283) (lf 120960977617098) (lf 3342697) (lf 133603213615283))) (node (node (lf 13892968591) (lf 11953940565911115726914) (lf 9150666052579048063144) (lf 11677491246)) (node (lf 12550627475) (lf 14832738445) (lf 134706483716307) (lf 131955757547606)) (node (lf 102816082665643) (lf 14564368533) (lf 3440943) (lf 102816082665643)) (node (lf 1499191) (lf 139103053766869) (lf 3506553) (lf 1499191)))) (node (node (node (lf 1335443) (lf 16711622809) (lf 123709823844560) (lf 128652524994576)) (node (lf 14161436819) (lf 1035945575462789254) (lf 139104396091627) (lf 15369420854)) (node (lf 1228942) (lf 53331750363153) (lf 1990871) (lf 15704342629)) (node (lf 3154468903) (lf 66526963769429) (lf 3162443) (lf 3154468903))) (node (node (lf 900812294652502150) (lf 68723570860085) (lf 2007269) (lf 128653061865496)) (node (lf 12282159251) (lf 1663051) (lf 876623) (lf 133053390143546)) (node (lf 1876137) (lf 132506252353681) (lf 16711884985) (lf 136355548954736)) (node (lf 16174686383) (lf 9150593986187843240136) (lf 3440993) (lf 16174686383))) (node (node (lf 9731956871) (lf 16980091053) (lf 15503777959) (lf 15033720928)) (node (lf 972878684850651272) (lf 1679437) (lf 132506990543024) (lf 126457662455886)) (node (lf 7046897705) (lf 981902380739747986) (lf 3187075) (lf 7046897705)) (node (lf 8929043885775664726162) (lf 1810525) (lf 3211631) (lf 8929043885775664726162))) (node (node (lf 114910844559503) (lf 1745101) (lf 7315742819) (lf 123156980039726)) (node (lf 14698373275) (lf 5436465223) (lf 68727597867123) (lf 123159932829786)) (node (lf 129204361715851) (lf 1761367) (lf 3506487) (lf 129204361715851)) (node (lf 1396146674501730326) (lf 16980353243) (lf 3375485) (lf 1396146674501730326)))) (node (node (node (lf 9597689991) (lf 33539064422427) (lf 1859683) (lf 138548129792016)) (node (lf 12147957909) (lf 5436416009) (lf 139104127639725) (lf 133053121708086)) (node (lf 319523) (lf 114912858316945) (lf 1761463) (lf 16644874360)) (node (lf 96768768688294) (lf 136903762043093) (lf 3408215) (lf 96768768688294))) (node (node (lf 10403045515) (lf 1548475) (lf 7047274535) (lf 138548666662936)) (node (lf 14429905047) (lf 99740291179273090748661770) (lf 647215) (lf 14362001475)) (node (lf 1026919682631073954) (lf 8855446076609906933904) (lf 2072701) (lf 138555109113976)) (node (lf 132503030833297) (lf 1794139) (lf 3162467) (lf 132503030833297))) (node (node (lf 13892722831) (lf 1540280) (lf 66528037642281) (lf 16107044899)) (node (lf 1269899) (lf 14027432139) (lf 64329148424243) (lf 136353267253326)) (node (lf 15637749927) (lf 1744981) (lf 3514795) (lf 15637749927)) (node (lf 12416622771) (lf 68725718605909) (lf 3424627) (lf 12416622771))) (node (node (lf 936828446616682632) (lf 1630279) (lf 130307900334251) (lf 128654538260526)) (node (lf 14832328845) (lf 113813078204559) (lf 134706483601589) (lf 131956025983066)) (node (lf 8633913990596238000266) (lf 1540278906820018198) (lf 3440955) (lf 8633913990596238000266)) (node (lf 66524279136309) (lf 15101305037) (lf 3506557) (lf 66524279136309)))) (node (node (node (lf 11208351879) (lf 1414162721943142426) (lf 1089997568963535010) (lf 102264782405656)) (node (lf 47832447000599) (lf 15638012103) (lf 8855504637150434525356) (lf 113262180548666)) (node (lf 1466531) (lf 132506252353743) (lf 1693419988130267192) (lf 133056342933606)) (node (lf 1450033) (lf 136903762043081) (lf 3359067) (lf 1450033))) (node (node (lf 13624369291) (lf 139100906021037) (lf 128108608643271) (lf 12215148598)) (node (lf 84628054252200188107210760) (lf 120410282221707) (lf 7584194641) (lf 15704342595)) (node (lf 88859811084653856798556166) (lf 63228026216531) (lf 1711436585126035516) (lf 88859811084653856798556166)) (node (lf 16174686353) (lf 1558295504352788506) (lf 3178857) (lf 16174686353))) (node (node (lf 113811198697611) (lf 614467) (lf 132506789404841) (lf 16912449571)) (node (lf 14698111123) (lf 14832771277) (lf 1666395090623021106) (lf 14362124374)) (node (lf 15637881001) (lf 16443416787) (lf 3522841) (lf 15637881001)) (node (lf 12416622741) (lf 123709890978005) (lf 3375481) (lf 12416622741))) (node (node (lf 10403094675) (lf 118211393167559) (lf 129758144512170) (lf 138550143057966)) (node (lf 120958896783508) (lf 114363102445710) (lf 9150688575524852891828) (lf 15369764960)) (node (lf 11611234445) (lf 118211661586583) (lf 3547567) (lf 11611234445)) (node (lf 12416639157) (lf 9298167940976811344076) (lf 95667175669776) (lf 12416639157))))) (node (node (node (node (lf 1335431) (lf 16711622837) (lf 1585320401323032608) (lf 123154966773776)) (node (lf 14161207443) (lf 127007486173319) (lf 1941613) (lf 119858981978166)) (node (lf 10335993998) (lf 62128917192783) (lf 2040023) (lf 136354475212896)) (node (lf 12684992653) (lf 66526963769431) (lf 3162439) (lf 12684992653))) (node (node (lf 22541666230281) (lf 103366643761306) (lf 1876195) (lf 123155503644696)) (node (lf 12282175639) (lf 15638143177) (lf 925775) (lf 126456320278586)) (node (lf 1482915) (lf 132506252353737) (lf 16712114361) (lf 136355146301546)) (node (lf 97318524493969) (lf 136904298930377) (lf 3318163) (lf 97318524493969))) (node (node (lf 9731956875) (lf 16980091053) (lf 15504007367) (lf 14362001443)) (node (lf 972861642219094152) (lf 981897982156300426) (lf 132506789224625) (lf 119860592590926)) (node (lf 127005338427527) (lf 133605361377491) (lf 139104597278908) (lf 127005338427527)) (node (lf 133602810945683) (lf 120960977617050) (lf 3244397) (lf 133602810945683))) (node (node (lf 7600842263877932630150) (lf 1679561) (lf 9150634525732254580904) (lf 113261375242286)) (node (lf 14698111123) (lf 15906480269) (lf 16309313747) (lf 133055269191766)) (node (lf 129204361732267) (lf 16443482325) (lf 3359031) (lf 129204361732267)) (node (lf 31339772796951) (lf 14832853205) (lf 3539321) (lf 31339772796951)))) (node (node (node (lf 89070240874630) (lf 9150418326558640242840) (lf 15101296856) (lf 131951059927056)) (node (lf 10268876947) (lf 1646665) (lf 132507057873101) (lf 126456051843126)) (node (lf 10335993998) (lf 62128917192721) (lf 1990839) (lf 15705350250)) (node (lf 11142049619144025096206) (lf 66526963769417) (lf 3342667) (lf 11142049619144025096206))) (node (node (lf 5033385995) (lf 68723570860077) (lf 1892455) (lf 131951596797976)) (node (lf 14429642899) (lf 58829979623499) (lf 876591) (lf 136351925076026)) (node (lf 1482925) (lf 8265082710607389065360) (lf 136905641238745) (lf 138554572243056)) (node (lf 132503030849681) (lf 9150593986187843240088) (lf 3490145) (lf 132503030849681))) (node (node (lf 96216999387271) (lf 12685090993) (lf 1044962122311188646) (lf 15435874339)) (node (lf 1269787) (lf 5436448843) (lf 132506722107568) (lf 128656685744206)) (node (lf 7046766601) (lf 1089988771796639890) (lf 3326211) (lf 7046766601)) (node (lf 8929061900174174208146) (lf 53332555817045) (lf 3342703) (lf 8929061900174174208146))) (node (node (lf 114910844559501) (lf 1876173) (lf 7181459531) (lf 11677769774)) (node (lf 120409073868947) (lf 5302214727) (lf 66528306159701) (lf 15369715802)) (node (lf 6862972516324592599178) (lf 1540279456911474758) (lf 3522871) (lf 6862972516324592599178)) (node (lf 1396146124410372118) (lf 139103322218709) (lf 3391869) (lf 1396146124410372118)))) (node (node (node (lf 10134560903) (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 10939990040)) (node (lf 14295441557) (lf 7047159881) (lf 139104396091597) (lf 136351656640566)) (node (lf 811043) (lf 123709085573321) (lf 1117025763931635894) (lf 16913309820)) (node (lf 96768768688270) (lf 119311441764505) (lf 3424599) (lf 96768768688270))) (node (node (lf 11476787339) (lf 16980091067) (lf 57731273252903) (lf 11677319203)) (node (lf 7896026202252887867526) (lf 120410416455883) (lf 13503521123394619293742) (lf 14630469699)) (node (lf 1368103) (lf 8855446076609772716176) (lf 1711436585663037532) (lf 1368103)) (node (lf 11879653521) (lf 1558296054712647754) (lf 3195235) (lf 11879653521))) (node (node (lf 113811198713999) (lf 1540272) (lf 108807456308923179341512744) (lf 16107462768)) (node (lf 1532059) (lf 14832738507) (lf 1666395641519816786) (lf 138552290541646)) (node (lf 12416589993) (lf 7852499029) (lf 3547567) (lf 12416589993)) (node (lf 12685058227) (lf 68725718605901) (lf 3506547) (lf 12685058227))) (node (node (lf 936845489248256140) (lf 47834058006599) (lf 130307900137643) (lf 131953073193006)) (node (lf 14832607381) (lf 114363102478534) (lf 139104664330421) (lf 133055537627226)) (node (lf 7315365933) (lf 14564384979) (lf 3506491) (lf 7315365933)) (node (lf 66524279136297) (lf 16980386013) (lf 3539325) (lf 66524279136297)))) (node (node (node (lf 13355835527) (lf 103916399648939) (lf 1089999767986790562) (lf 10201096216)) (node (lf 47832446984211) (lf 13490512009) (lf 9298226494919463764140) (lf 117660227125306)) (node (lf 1859747) (lf 132505178595473) (lf 1693419988130136120) (lf 136354877866086)) (node (lf 11879702701) (lf 119311441666201) (lf 3391835) (lf 11879702701))) (node (node (lf 13624500363) (lf 16980091067) (lf 128108608643239) (lf 12483584058)) (node (lf 119307280507029) (lf 129207314800843) (lf 7584161873) (lf 16107044931)) (node (lf 100617059377319) (lf 120410953392339) (lf 139104664395965) (lf 100617059377319)) (node (lf 8855234388183685070992) (lf 121510733439179) (lf 3211625) (lf 8855234388183685070992))) (node (node (lf 11745222791) (lf 680003) (lf 136905372803273) (lf 16912769148)) (node (lf 12550627467) (lf 15906513101) (lf 16443662563) (lf 15369683030)) (node (lf 1400875) (lf 14295916693) (lf 3178789) (lf 1400875)) (node (lf 16443187381) (lf 123709890977997) (lf 3408249) (lf 16443187381))) (node (node (lf 12013707411) (lf 127007486189767) (lf 1062978719843958954) (lf 102266795671606)) (node (lf 120958896783500) (lf 113813011087502) (lf 9298262528114529304756) (lf 126458870415456)) (node (lf 15906218155) (lf 14430134423) (lf 3178821) (lf 15906218155)) (node (lf 12416639145) (lf 1843297) (lf 100065222246416) (lf 12416639145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cde25284a70d99 0xbea39cc2a104e5 0x19ca39dc2ff0532 0x19da39ec71b0952) (w 0x1cf639e84a50966 0xbea2b2c5e30ac9 0x178c2f04315862a 0xe7e1cf82728e7f)) (q (w 0x17843a0c5e30b59 0x1d1628f84090e87 0x1772229c4530a35 0x17e42b847478bf2) (w 0x1d1e3a385668ae3 0x1ce23a4c2bf0789 0x1d3617e874b85aa 0x89a3a7c16b0335))) (q (q (w 0x9d417f4751819e 0x434041810a8ea7 0x1d5e052810c8eab 0x1d6618781110811) (w 0x1d6e25184ab0e35 0xbfa3aec0e7078d 0x1114233474d8e9a 0xc4c139475f853a)) (q (w 0x1202145c2990516 0x7540e547618072 0x5ec0bf85448ec7 0x1d9e24684c88ecb) (w 0x1d2a3b4c31d0991 0xf1c207841106b2 0xea4209476b8792 0x17bc2f885aa8edb)))) (q (q (q (w 0x1dc618e84128edf 0x4323b9c0a90211 0x1dcc33447758152 0x1de6032810a8eef) (w 0x1a0a3bdc649001d 0x3a3bec66100ca 0x1dfe330863d00b2 0x16ba2acc5590bd9)) (q (w 0x6e412c47818b62 0x1e1619384128f07 0x3a2a9c5530ad5 0x16723c3c0dd01c2) (w 0x15542bb47898bf2 0x15ce2f885728f17 0x3a3c5c78b0b45 0x197c007464b8c96))) (q (q (w 0x1936326800e8f1b 0x35431fc63f001d 0xc5c139478f81a6 0x104c1f983ef0f23) (w 0xa0c17b4793881e 0x1e461ef87908f2b 0xfcc3cbc3110821 0x1e4c1d483a304e6)) (q (w 0xfcc1f782728f33 0x1e6e0c2825687df 0xe7a3cec2470a92 0x1943634397872e) (w 0xc44139439f8cd6 0x159e2fc85668f3f 0x150a2aac5550ad9 0x165a3d0c42b085a))))) (q (q (q (q (w 0x17e42c947a38bc6 0x3a3d3c5dd0f4b 0x67c12b463d8c7a 0x9ca3d5c2470f53) (w 0xe1c34b43e987d2 0x16a23d6c6890d0a 0x17c42f747af8f4a 0x1ece032810e8f63)) (q (w 0x65a3dac05b0215 0x192409a47b780ca 0x15fc13246498dbe 0x10ac21685448aff) (w 0x1c5c32f81348f73 0x12a425984568cbf 0x4842a885608e2f 0x158604383c68aa3))) (q (q (w 0x4223ddc0590215 0x1efe07287bd8142 0x94a3e0c059021d 0x19431047c3835a) (w 0x39c08447c58c32 0x167e2f8859e8f8f 0x9f417e47c98b2a 0x1b9422c86e08f97)) (q (w 0x15962b2856a8f9b 0xc4417d82d70821 0x6cc12b456b80ca 0xbdc16b82728f9f) (w 0xb041e247d18822 0x1f5631c800e8fa7 0x1f5e36284b10dc1 0x65a322c645001d)))) (q (q (q (w 0xa2c26747d982d2 0x132c15184668517 0x129439147db899a 0xa9c26747dd8956) (w 0x12bc33b47df8542 0x128c33a47e18e46 0x19ea3f0c7e10952 0x1c023f1c669070e)) (q (w 0x12023f2c66d095e 0x12823f3c17b0312 0xcda3f4c42b05be 0x95a3f5c26904da) (w 0x77c293820f02ae 0x1fbe14382fc8fdb 0x1fc6094812f041d 0x17523f9c0d90215))) (q (q (w 0xb5416545d58bc6 0x1fde2fc85d08feb 0x133c26582df093d 0xb223fcc12d02ba) (w 0x1fee1e383cb05ae 0x4222acc5590ba1 0x1ff605785d181a6 0x1ffe05980af001d)) (q (w 0x1c72400c42b093d 0x1b9a401c5110a1a 0x200e40186e10a16 0x20160ea81db0449) (w 0x1f1a403c7b10bbd 0x15940f44809815e 0x202e1c8851e8acb 0x174a406c0850211)))))) (q (q (q (q (q (w 0x26c08445d38be2 0x20460568108901f 0xaa409c0690189 0x6c08442a98552) (w 0x1c7c28886e8902b 0x141428386e0902f 0x152c0004817902e 0xa64146454b8a9a)) (q (w 0xbfc17d85130a9b 0xc00482c1016e 0x206e0d684ce9033 0xbf240cc819021d) (w 0x3ac40c481d8046 0x7b43a385209033 0xbfc2a682fa903f 0x6640bc81748a9b))) (q (q (w 0x46c0cd48218336 0x208641088238232 0x9ca412c22b04a9 0x155c2bc48278632) (w 0x15e6059810c8aaf 0x43a405c1f91015 0x109c20e48298136 0x184086482b823e)) (q (w 0xec01e8484905b 0x20c615f82fe905f 0x132c26682a3065d 0xdc01c84849067) (w 0x20de3a18520906b 0x151a41cc48d08f9 0x150a41dc4eb0456 0x141c342483d891a)))) (q (q (q (w 0x70c26e483f8a12 0xec01b810a9083 0x1414281841c9087 0x143c289841c908b) (w 0xbec13e8336908f 0xf941f4484985fe 0x212e3c383ca87d3 0xe0a426c36309f9)) (q (w 0x151a427c3970146 0x6040cb485189d6 0x5440cb485382f6 0x544010814a90ab) (w 0x66a42bc1970336 0x86242cc8210076 0x364087485b8386 0x13a40eb81ca90bb))) (q (q (w 0x43242fc50f0a8e 0xd741a748618042 0x21960db807290c7 0xbf2433c0d9078d) (w 0x131424e48698632 0x21b622d84c890d7 0x1322437c0ed0451 0xd9c2a44871890e)) (q (w 0x16362f4858c90e7 0x1e4243ac4ed0dad 0xc74206479187ba 0x18403287d490ef) (w 0x199c02f864490f3 0xd41cf80e710f2 0x1d5a1cfc10d0212 0x8dc2a3487b80c2))))) (q (q (q (q (w 0x21fe14182fe90fb 0x9ca440c3df04e5 0x19417d488386c2 0x13340ad8466910b) (w 0xd8c13948878992 0xe4c1cc82729113 0x22361d382729117 0x2202447c35b04e5)) (q (w 0xe2c28f43dd87ba 0x22460b6819a9103 0x1e6a3cfc3170f3d 0xbfa3cdc7e90312) (w 0xc7417b489380ca 0x185e30b800e912b 0x225e12c81db04ad 0x1d8c0e581d704a9))) (q (q (w 0x14fc0f185008ec7 0x14fe06a810a8a03 0x3a44cc35b081d 0x55c10741238246) (w 0x9ca44dc25704aa 0x11c085489d864e 0x104c16e840e913f 0x99c13683b11143)) (q (w 0x22961f8879e9147 0x432453c413081e 0xf8c3b548a98106 0x1044150840e9157) (w 0x22be1b18542915b 0xbda20dc4270835 0x151c33e48b1857e 0x22d6225882a9167)))) (q (q (q (w 0x2f245bc3230821 0x1072013c02703f6 0xb220fdc50d0a22 0x10761e383c5007a) (w 0x132a24fc2e3093d 0x1ebc20448b98372 0x9ca45ec3731177 0x223245fc3a90746)) (q (w 0xc8444e488d8742 0x13240c2849e913b 0xb7c23f449f899e 0x11fe150874b04e6) (w 0x1d2e03080d3001d 0x66a1ddc3d30775 0xd417d485590aa 0x16c42eb48c1807a))) (q (q (w 0x163a461c5a309ae 0x415a854f0af6 0x2316249847a8b1f 0x1662463c0550219) (w 0x23260f585558aaa 0x232e015815904b1 0x23361d2809d0c31 0x1d062cb87410809)) (q (w 0x952038c0710189 0x8fc33e48cf8492 0xf4c45988d187a6 0x10d40f648b3879a) (w 0x100c3b7853691a7 0x13ac278867d07a6 0x1d2c04980f891ab 0x16c42fa853d0456))))))) (q (q (q (q (q (q (w 0x10c1e984030b5e 0xcdc24684910cfa 0x1f8c02d8055001e 0x9b4243863907fe) (w 0xa3417b830105fe 0x225439e40938a06 0x143414680930cda 0x16c42cc40938cd6)) (q (w 0xd8c1b3840e8b33 0x235e2588666912b 0x1e1a049c6730126 0x212c04947878c72) (w 0x56409a40938c72 0x186424884cf019a 0x202c33b81f308a2 0x177c229851f0a36))) (q (q (w 0xc0429b85ef0be2 0x19c431c88d507a6 0xd8c27a84eb090e 0x17be278867d06d6) (w 0x103439e831d11ad 0x198433985ef0cda 0x19ac281867b0a1e 0x19b22f7c36706c6)) (q (w 0x17bc3f185f1881e 0x140c286836306ce 0x3c044880c8bdf 0xe4085480d8c72) (w 0x11cc406882f1097 0x24c23985ef09d2 0x15be2be856e8127 0x103a406c3610821)))) (q (q (q (w 0x1e1c1e348d587de 0xbda049c09307ce 0xf1246cc2fb003e 0x219c2f748db87ce) (w 0x8ac12b45ef86ce 0x16c42fa853d11bb 0xc0426284030b5e 0xf4c258866711b2)) (q (w 0x121c39e848d0cfa 0x1f8c33580930ce6 0x237e28685030cda 0xbf4470c0230219) (w 0x22cc42f867c91c7 0x217e31c83cd07a6 0x14f41dd822b0ea1 0x16c42fc85f50b3a))) (q (q (w 0x9622cec5af0b52 0x6e426785f582ba 0x239643d86188ea3 0x167420183010ea1) (w 0x19c431c81c5026a 0x143428187e30cd6 0x1234248867d0ec6 0x11dc274885f0e7a)) (q (w 0x19b446f82ad08e6 0x143c00284870c72 0x167633580930bde 0x236242fc06105fd) (w 0x19cc39e88d7063a 0x89a46fc59d0126 0x12840c488e781ae 0x21f2474c6710a6a))))) (q (q (q (q (w 0x19c4474867d07de 0x12841f7854691d3 0x23a40e5812f03ae 0x72e00286710c72) (w 0x72c18e887911c5 0x143c002800304da 0x11cc23b82c709d2 0xc136859d11be)) (q (w 0x236c049c0930bde 0x72c15f88d68397 0x24e28586730126 0x72e17b88d90519) (w 0x24c139848f0e79 0x3f2049c50b0ce2 0xee42cec22b019e 0x178c2f685a10a7a))) (q (q (w 0xdbc2c985970bf2 0x198a2f7c66704f2 0xb7c20848db81da 0x22661ac889891bf) (w 0x992471c4c504b1 0x78c11245838b06 0x23ae285873c91d3 0xb0c242803705fd)) (q (w 0x72a476c28d001e 0x100c1db8301055a 0x17e42f185a90b42 0x23922cbc5930b2e) (w 0x23b42cb8371013a 0xf4c33486610c72 0x121c3f183d30bde 0x19ac2f886690ce6)))) (q (q (q (w 0xd041af835906b6 0x123c33e8273068a 0x140c27388eb091a 0xce4285850f0a1a) (w 0x89a049c6710126 0x18e43ff4345846a 0x17c604d810c8bdf 0x42a3ffc2b90395)) (q (w 0xf7c1e248e581ae 0x1ebc20148ed8576 0x161413248ef86e6 0x23c612485488b0b) (w 0x95a2d1c5b10b45 0xc7444348f3848a 0x23de258867291eb 0xb1a47cc3e50a85))) (q (q (w 0x23ee23e847b007e 0x17cc1dd859d0a75 0x4d22cec3d30b42 0x23f645c84cb0366) (w 0x95a47fc8d70ce5 0xd842094901846a 0x23d439e49038822 0x140c049867111fe)) (q (w 0x23fe11a822491eb 0x16c3a5490581ae 0x18e404d8109021a 0x6e412081348e97) (w 0x7cc12c82550366 0x1d2c1b984330a42 0x16a42fc85930c72 0x100c2d785b10bca)))))) (q (q (q (q (q (w 0x19a418088d707a6 0x1cf433888870ce6 0x23d4336850d0fc6 0x164e04985030cf6) (w 0x22e42d7c1b90be9 0x91c12181350b63 0x1cf42c9867d0a8a 0x164e04986710c72)) (q (w 0x23dc33383e70e91 0x10421f3c5930cd6 0x235a2c9c2d705aa 0x9cc39e88870626) (w 0x19cc049867107ce 0x164c13943e78a06 0x137c23d8671112a 0x19f22c9c09307ce))) (q (q (w 0x13c41b583670b3a 0xae415f82730cd6 0x17842f184a70cce 0xab4275867108a6) (w 0x17e643382c688a7 0x178428d845111f9 0xafc335859d0bc6 0xdac1b3867d0bf2)) (q (w 0xb5413984f509e2 0x1f8c2298677110e 0xfc15685930cda 0x13ac26f847d08f6) (w 0x24c338863907ce 0x1434281867b0ce6 0xf9e228851a86d7 0xdaa03fc07f0201)))) (q (q (q (w 0xd4086436b8a16 0x47c20d44538212 0x73e08e81ce8837 0x13e20a4c1190291) (w 0x10b427e44f5885a 0x13f621684fe89f3 0x73220fc11f083d 0x46c0b741cd823a)) (q (w 0x5c608d817082df 0x5ca0bac11b02e9 0x4640a541738236 0x13fe214875e8297) (w 0x127227dc42d09f5 0x10a4232449d8856 0x11a6214846888cb 0x119a250c42b0941))) (q (q (w 0x16c43c44678852 0x1676216884c8b27 0x211a2f0c11f1089 0xd9c28045e3823e) (w 0x7ee08f81fa8a03 0xad222bc42308ad 0x109424542b584ba 0x45608a813c884b)) (q (w 0x105a09ec25b04f5 0x108c38b4117822e 0x105e215886a84f7 0x215a211c0591121) (w 0x16c40c448b9046 0x18e608e87628bf3 0x22c7c25d0b1d 0x157c09040018a9e))))) (q (q (q (q (w 0x9962c082648243 0x12da2a7c5cd096d 0x15f42ae44b78b9e 0x157e2f485b48abb) (w 0x158a2bec5e90b0d 0x17ac2db45638bd2 0x9962f582648b03 0x160a2c3c5db0b81)) (q (w 0x169c2c245838bb6 0x62bd80008b0b 0x3a08cc119001d 0x47c0074127824e) (w 0x44e089800e823f 0x3a08dc11b001d 0x494007411d823a 0x15ee320800e824b))) (q (q (w 0x3a2d3c651001d 0x195c00745b58cb2 0x170632d800e8b6f 0x3a2e6c653001d) (w 0x1c09a400f8bf6 0x2e0058134800f 0x45a006c00d0269 0x107a08bc42104c2)) (q (w 0x55427f4135884e 0x10862168500883f 0xbda20bc2df082d 0x142c47a442d84ea) (w 0x1406255867489ff 0x6140948467099d 0xb8c26645cf9002 0x147c3d383708bb7)))) (q (q (q (w 0x17ae1f882728bd3 0x12ac33945fb8ce2 0x13fe27f86750c83 0x221a328c2490a8d) (w 0x33c0854653892e 0xbdc01c82ca8caf 0x614400465985fa 0x3ea32dc4c9099e)) (q (w 0x1c5e06a810b0062 0x3fc03d81e10131 0x22da3a5c10901f6 0x8ac29e475f87ea) (w 0x1c3ea476384aa 0x6cc40cc00b001a 0x95412b8209040a 0x116424f48238ce2))) (q (q (w 0x13fe28584fe908b 0xdc2423c4870a6d 0x121c47d484d8f92 0x17b426b8537082a) (w 0xee42d087890baa 0x17a604e85e890af 0x2062435c1f304a9 0x21e633882070416)) (q (w 0xe4001828d05f9 0x103a44ac2cb1123 0x5fc25048b78bf6 0x23d623d848511af) (w 0x46247ec09d06e1 0x7e42f44907803a 0x2426328867c8bd3 0x1cf4485c5130cc1)))))))) (q (q (q (q (q (q (q (w 0x92433e490d8bd2 0x151c19e890d09da 0x17ec48684ed0cfa 0x18641b183850cf6) (w 0xe4c334833d0746 0x19e43388273116e 0x238c47d490f89fe 0x12ac28f867503e6)) (q (w 0x9e41b787a50bba 0x198428985e30ce6 0x199c1da86710bd2 0x13b448448e3863a) (w 0xe142fd890311c6 0xcf41d1861906c6 0x19c413983930cd2 0x19ec45b84ff0cf2))) (q (q (w 0x123447d48e3921e 0x10e621c84d69213 0x134086490f86de 0x103c1ac88669223) (w 0x19ac2fd867104e6 0x23643ea48e391c6 0x236a460c3c31182 0x179c2b781eb0386)) (q (w 0x19840fc809d0a3e 0x13b425886730a26 0x199c20e883d0cfa 0x2ac3ea48db878e) (w 0x56c2fa484f909e 0x7cc41285388beb 0x17b428d851f0976 0x8cc12b49138bba)))) (q (q (q (w 0xe8445b49158366 0x22de338827311c6 0x23d248bc33d0cd1 0x228445b48f5857e) (w 0x246e0f185489233 0xeda48ec1e309f1 0x80412a48c39186 0x3fc03e8098923f)) (q (w 0x114426449218206 0x248e2d0873f0a36 0xedc2dc83d50b09 0x135c1778277022e) (w 0x17743d287f706de 0x221c228842f0a36 0x11ac24789230992 0xb3619e84ed059a))) (q (q (w 0xeda492c4a70ced 0xf3417182b11246 0xc8416684110cea 0x19bc338833d124a) (w 0x19e427688b70cca 0x23da158c67b09fe 0x248e33482cd8a22 0xac633383850562)) (q (w 0x24762a1891d0a91 0x247445b83f311bd 0x22dc1f984ff04da 0x246433582b10cfa) (w 0x237e1e686508563 0x206248cc2d708f5 0x23442a448198ce2 0x6ec19748d1879a))))) (q (q (q (q (w 0x249e22e84cb0992 0xdbc494c2ed0805 0x16842cf87a30b56 0x100c3d7836e9257) (w 0x24ac1db82eb05de 0x93449388189257 0x115a493c4f704da 0x6f4266492d829a)) (q (w 0x24aa498c48d125f 0xfec139492b867a 0xd84457493387f2 0x6d60da8818915f) (w 0x22bc48e49358376 0x24e61248256926f 0x24ee29d822b1045 0x14dc29d81770849))) (q (q (w 0x24f62888886884b 0x146c29b845110e1 0x19cc28887e2927f 0x6f412b49418962) (w 0x4442fe82491287 0x25044958922928b 0x115c13184249247 0x74c2a885c50b96)) (q (w 0x146c28f8177029a 0x1ec439f85370a76 0x172e20185ab0b5a 0x150c2a48269124d) (w 0x19cc33a848d123a 0xf4c33e84b1095a 0x129c33b8923079a 0x248e1ff82e909a6)))) (q (q (q (w 0x249e14e82990991 0x251e26682a30995 0x19d24a4c1bd099d 0x142c47b494b895a) (w 0x248c4a6c67911ef 0xc2449785fc9247 0x13ac328492f8602 0x20960f988248ca3)) (q (w 0x13242658935065d 0x114448e826904da 0x150c27581e30a36 0x21720f1c67b0a92) (w 0xf2242ec09b008a 0xdaa49ac0e1058a 0xd0633882730682 0x150c48e835d10cd))) (q (q (w 0x19ac1e6867d091a 0x146c496851e929f 0x254619c8866925b 0x24b42ee87f709ae) (w 0x16142df85b9022e 0x16e6332866f04ca 0x13b41ed84b9079a 0x25441b74953895a)) (q (w 0x147a4a8c7e30cd2 0x1ec42ee8539104a 0x9dc4a885950f4a 0x19a41e6848712a6) (w 0x19ec33c84ed0fc6 0x19d4335850b129e 0x248c2588673095a 0xdcc42e82f0904b)))))) (q (q (q (q (q (w 0x12b425c85b885e3 0x90440c45b989da 0x22e40d9825510bb 0x147c22881f30996) (w 0x10242d6873f0a36 0x254633d84ed0fc6 0x1864197809700e1 0x7cc05d84c90996)) (q (w 0x1cfc28d851f08a2 0xaec17882730b22 0x26c4a883c5055a 0x9dc1b783730672) (w 0x19c449785b9051e 0x19a41e683ff05d2 0x19e427683db0fc6 0x19ac285894f0cf6))) (q (q (w 0x12c433984ad0cea 0x24b2038c8251246 0x5ba05dc2650b7e 0x105423e8179120a) (w 0xb1426d84d70382 0x3641e383c90672 0x177428d84510996 0x1c42ca87a50ba6)) (q (w 0x19e44a784ed104a 0x1f8c1e6867b0a16 0x12b433a84b10ce6 0x2472038c9230cd6) (w 0xf6433e848d0a16 0x12b433a807106aa 0x1c61e684b10ce6 0x9de12181b71031)))) (q (q (q (w 0xa3e26d81e71215 0x2492178c1f3119d 0xaec23d407180e2 0xb340384591891e) (w 0xd2407087d480e3 0x962070c3c50792 0xd1c43345b9837a 0x21744114347879a)) (q (w 0x7cc12c81b90366 0x1092412c51d0b7f 0x2ec2e385df0f62 0x171a2c1c4ed0b06) (w 0x1774212892d0b0e 0xdbc2ca87a50f62 0xc1418185830676 0x13b425684b105da))) (q (q (w 0x12b425884ed0b96 0x17f422e81b48607 0xc041848767099a 0x13dc2f287810806) (w 0x123441e81e3123a 0x19cc33a83030cfa 0x199433784b1095a 0xffc33d82e90c6e)) (q (w 0x129c33484d30cee 0xa3c1b841b580e2 0xc0c1f6867c83c7 0x19ec31b86650cde) (w 0x129c33489230cd6 0xb344a681b500e2 0x14ec3b7840480e3 0x16142e48424836b))))) (q (q (q (q (w 0x1c64a08070851f 0x1524110817b02dd 0x213c1c142cd878e 0x19c416683e9124e) (w 0xcfc1df891c859b 0x11f415d82c5059a 0x1234288882b08f6 0xc0e04d8370859b)) (q (w 0xc1615082a70ecd 0x1f5219dc0df044d 0xd3a051c0ab0146 0x23b4055c3c90116) (w 0x109613683df0576 0xe141d488db0c31 0x9a4338889d081a 0x19ec33482e9124a))) (q (q (w 0x1036038866d11c6 0x13de03883e30cd9 0x1c433686710ed5 0x13dc206834f0116) (w 0x1094471826909ea 0x103633c80710cda 0x1c433682e90561 0x13de44e8410884b)) (q (w 0x1c433688ad0849 0x4243d28302884b 0x121c29b85ed0607 0xe1415380cf0992) (w 0x19c444e841310ae 0x19dc335833d09da 0xfd42fd83f1094e 0xba42068425079a)))) (q (q (q (w 0x19e433480710cda 0x23dc4a5867b0cfa 0x95407b80cc881b 0x13dc1c9840e81ef) (w 0x160e1cc8784884b 0x116c32d42b18562 0x1cfc49f458784ce 0x19c421245c78f62)) (q (w 0x1726038866d081a 0x22dc2e483df0561 0x1c4336840d05d2 0x1c4336840d0b06) (w 0x103608b84d68563 0x2472158c2b11249 0x104445b82df04da 0x19b415883f7115a))) (q (q (w 0xb241e4458380e2 0xac41fb88ac8593 0x1c4336858309fe 0x12c4282867280e3) (w 0xb8c46b407180e2 0x17f2158c47b090a 0x17bc30c80470222 0x19a408487770216)) (q (w 0x172611f816e8b07 0x9ca2e5c48f08f5 0xe5413945fb88be 0x70c3314395873a) (w 0xeac1d28272873b 0xeae1068258874b 0x1ce61b082dd0e71 0xf123b5c1571031))))))) (q (q (q (q (q (q (w 0x1f9c2a440ab8156 0xaec4624777892a 0x125412685488fcf 0x9a413688b6909f) (w 0x2176415847a90af 0x2062433c43d08f5 0x151c462c24b049a 0x236e1e6884e91af)) (q (w 0x100a471c48d11e1 0x1e241db48ed8b56 0x1254126854491e3 0x161a47bc819049b) (w 0xb7413949238542 0x14dc1808870924b 0xf4c2d485ed0806 0x133c248876a90e3))) (q (q (w 0x12642a2476b8992 0x24be3c383ca925b 0x42a216c2ad0859 0x2506067893f80aa) (w 0x1e241b7842d076d 0x9b4055442d8f4a 0x432158c8f50562 0x17f406a80550bde)) (q (w 0x24fa2c1c1110b06 0x17be08885fd01b2 0x10b424385ed0ec5 0xdc23b1c3850992) (w 0xc4c2cb8273119a 0xcf439e87630542 0xe1403886670ce2 0xa6c0e545978cd2)))) (q (q (q (w 0xd643a4476385ee 0xa8439c8273119b 0x19d42c882bf0ec6 0x165c33584ab0e7a) (w 0x14a429686730cc2 0x141428485070bc2 0x1c433386710cfa 0x160a296c6790cda)) (q (w 0xadc055458386da 0x1d9c39c883c8b2f 0x19c4255873d0cea 0x141429285290ce6) (w 0x98c09e45258a5a 0x1e4000858f0b16 0xedc1dc8013005e 0x24ba000c37106de))) (q (q (w 0x236413a836f0672 0x5fc0b7402f85ee 0x14402587d480f3 0x15fc2c682b48097) (w 0xd9c1ae874884c7 0xd761c488fc856b 0xac21b3c26d0b2d 0x76447442b1857e)) (q (w 0x6e4299881901ca 0xa2c0b787d510f2 0x9a422f8491006e 0x121417b82fb11b2) (w 0x199c33881cb08f6 0x56c40c41d980e2 0x5ec0b782310992 0x14f4243847d099a))))) (q (q (q (q (w 0xd7430c88230456 0x16843c487a30bda 0x76415682c3076e 0x19c42f080710cce) (w 0x1cf419e85090cc2 0x19f428285070cd2 0x5bc11d881883b3 0x118416187650a8a)) (q (w 0x1d9c23d847d0a46 0x199c39e81d9091a 0x19c42f0850500e2 0x8ac29e867c83b3) (w 0x11ec4118487091a 0xd741db8619055a 0x16ac3d287890f62 0x332145c4070b52))) (q (q (w 0x25c43d820d1196 0x178414581110c32 0x19a428486610ce2 0xc6413985fd0a0e) (w 0xc0439e831f0626 0x1414038866703b2 0x141c334833d0ce2 0x25e28286730a02)) (q (w 0x8e43b584fd0a65 0x234112854111ea 0x2ac0b780ef0796 0x9a414e80370faa) (w 0xbdc17d88d904ce 0x121423d817f0396 0x141439e408d857e 0xad443c853283b3)))) (q (q (q (w 0x76418c84c104e6 0x12140bf808d05be 0x1c433382bf08f6 0x19c42f085070a0a) (w 0x19e429280970cd6 0x2842c9408d8cda 0x19cc0468500812f 0x4c09e408d8a0a)) (q (w 0x14da0ecc37106de 0x836276851b0976 0x8e613984931239 0x21c2000c33d0001) (w 0x171c2d6428b87ce 0x124e202845f8b56 0x123418288af0759 0xa2e2ee828a8977))) (q (q (w 0xa2c3d287f7121d 0x1032260c33d09da 0xa2c2a787f70b02 0xcf425c84ed0982) (w 0xab4217885c881b 0x148e1b088cc89fb 0xeb439c827f05ed 0x149615f85230156)) (q (w 0x16b43d8873f0419 0x1d4a106c4030b56 0x22c3f5836f0096 0x1d241e482390672) (w 0x14b615f867107d2 0x164a299c2b90b95 0x23022a7c7490692 0xafc3a483c90116)))))) (q (q (q (q (q (w 0xdbc2c987528b03 0x1d241e483390116 0x13b429d458b857e 0x163e3a184048b1b) (w 0x9da132c2650b11 0x9de12c82550362 0x7e42c4c5bf0c31 0x1454330867b0a42)) (q (w 0x19f4276845e8b2f 0x1cfc2cb84510ece 0x147a2cbc67b0b5a 0x14ec2f9873f0b7e) (w 0x8ac462867d09da 0x160c30c88230ea2 0x19ec3368597080a 0x1d9416185c88b07))) (q (q (w 0x123423e847b0a8a 0x165e27584ed0cfa 0x147a2e3c8470cf9 0x1cfc2cb880b0b12) (w 0x160c18084030b5a 0x144439e85150cc2 0x19b433c808d0cf6 0x1c4333867103f6)) (q (w 0x82410288f68b07 0x1cf22cbc2770b13 0x17b449d45cb8a22 0x9f417988868e87) (w 0x28c1db83390706 0x11ec15f82c30cd6 0x14dc147848705a2 0x11ac332866f0ce2)))) (q (q (q (w 0xa3e33d84ed0972 0x424064807d0b25 0x8d441142d1821a 0x10c426c81c30cc6) (w 0x145433085bf0a3a 0x1d0c3fb85110ce6 0xa3c2f9873f09da 0x19f427687430f12)) (q (w 0x7ec33d80710cce 0x24f2147c5110ce2 0x209213ec27d05e6 0x144433988c30862) (w 0x19ac1db85a10e7e 0x15143b285c885e7 0xe0c19c82f309d6 0xab416180a304fa))) (q (q (w 0x1234166847d08f6 0xe341c78385051e 0x160c2e583910c32 0x19b433c808d0cf6) (w 0x1c4333867103f6 0x28e28886730a02 0x12fc29b88070a35 0x836276820d097a)) (q (w 0x19ac3c085ef0809 0x2434405833d0bca 0x3da13ec0710cce 0xbc2c5852d054a) (w 0x149415f81f3051f 0x1cfc000851f0cd6 0x16a42d687a50f12 0x199c31b86650ce2))))) (q (q (q (q (w 0x19f4252846b00e2 0x198413e8619041a 0x1f8c33b873d0a26 0x23433d80a30cd2) (w 0xfa213ec66d0cf2 0xafc2c082f704fe 0x1e943c480010cd6 0xc0425f851b0bba)) (q (w 0x1994338827d0806 0x11ac03886670c6e 0x83433e84a50e7a 0x28c3f186770cd2) (w 0x19b433c808d0cf6 0xb3626a81ea84fb 0x15bc04e81f906ba 0xbce2d487a50b66))) (q (q (w 0x199c2c482bf051d 0x1494179861900e2 0x1e943c480010cd6 0x18dc33286710b52) (w 0x19e433d80710cce 0x23405187e30cd2 0x19dc252846b0cda 0x13ac39e85130cc2)) (q (w 0xe0e19e842c851f 0x17bc290866b0bba 0x165c30c438d83f2 0xc3c25f85fd071a) (w 0xa3c20284030602 0x83433e827d09d6 0x19dc39e85130cc2 0x19e433d80710cce)))) (q (q (q (w 0x23405187e30cd2 0x171c264427d8cda 0x146c18084510ece 0x16a42ee85ed0806) (w 0x20ac21784b6851f 0x74c15f847b0aa2 0x14ec335848702ee 0x18dc337840d0a6e)) (q (w 0x1ec425c846b0cce 0x147c28d814d0b56 0x53633c85ad0e7e 0x5de1f482b51079) (w 0xcf4000843109ad 0xc6413981770cd6 0x53433e87670626 0x16b439f851b08a2))) (q (q (w 0x199c31b86650ce2 0x1fdc3c487a508d6 0xe7a0a6c679051e 0xbdc13a83730136) (w 0xe0c333866b057e 0x1e940a684030602 0x19e40388667051e 0x427e83b6829b)) (q (w 0x1e243d2846b067a 0xfa418c802e82ef 0x1e940bb866b057e 0x18dc33286710b52) (w 0xbe24686790cce 0x1d9c266815b1189 0x151401784030602 0x13b433e848d107a))))))))) (q (q (q (q (q (q (q (q (w 0x1c413e814d09d6 0x1f8c33486790cf6 0xbe336808d0146 0x23ba0a6c1f304ed) (w 0x2ec33081e70522 0x12241aa851309b2 0x147c139867308da 0xc6425585370a36)) (q (w 0x1ec439f83010626 0x16ac2d6845f0fee 0x199433786710b52 0x13b425c80710cce) (w 0x196c24f836682ef 0x17cc39f851b08a2 0x19c42f786191276 0x74e33c867d09da))) (q (q (w 0x19ac19e842d0515 0x1014201830103a6 0x199c33e84ed02ee 0x19a43f0867500e2) (w 0x231441141778cf2 0x1e1a0e9c4cf0372 0xc641f483c710f6 0x19ac13bc67103a6)) (q (w 0x18640f18339067a 0x146c28f880b08a2 0x1fdc3d280710cce 0x144c33085ad0e7e) (w 0x19d42d484ab0ce6 0x15fc148852083c7 0xacc26e854b03ce 0x4c04f846f055e)))) (q (q (q (w 0xcf41b78371076e 0x11741f488d68027 0xb4204fc67108b6 0x9cc1b883590136) (w 0x9dc18983190672 0x19c40f9809f03a6 0x79e23884dc813f 0x70c13b82170672)) (q (w 0x151c11582370cc6 0x11440e9831907d2 0x199c338809f0a42 0x19cc289866100e2) (w 0x231204fc6750956 0x27c33541d38ea2 0x13bc17986190026 0x144c33081e309d6))) (q (q (w 0x1fdc39f84ab0ce6 0x16b42ab87a50f12 0x199433785b30b52 0x4e3f086750c6e) (w 0xc0430c81d31045 0x4c2028403128a 0x19e401787e102ee 0x28c3f186690cf6)) (q (w 0x13e2009c66d011a 0x80c12a402f83be 0x27e02a82fc811b 0xbea051c2d71105) (w 0x12c3ea81778586 0x12c18d82fd0502 0x9cc15c831483a7 0x12e33881d30096))))) (q (q (q (q (w 0x18620e9c2d90991 0x80e08885930142 0x1ffa13bc313104d 0x22bc139427d84ce) (w 0xeb2147c48d060a 0x42a157c26704da 0xb4617f82b3807a 0x95a179c2d90b9d)) (q (w 0x74c32d43158312 0xbce179888683a7 0x19aa18dc45d1171 0x11ec1a082ad076e) (w 0x24c19c84e70a66 0xc04476434186d6 0x24c1a088870b3e 0x14343f1850b0ce2))) (q (q (w 0x1c433385010a06 0xd06285873d0ce6 0x186441181e10199 0x206429081f303f2) (w 0x6cc22882a70556 0xaae4a384c90372 0x1542c9804300fd 0x11cc29e84e90456)) (q (w 0x199c01c84870922 0x33c27582ab00e2 0xedc1dd845f0672 0xab415f866b07fa) (w 0x99c33082fd05ee 0x199c1a0831904d2 0x19ec33e873d00e2 0x16a43c4850f0a16)))) (q (q (q (w 0x16b439f85ab0f62 0x140c28687e3080a 0x1daa01cc66d0026 0x186406580c703ba) (w 0xa6c1b9809b013a 0xe413a829d053e 0x198420285a90f4a 0x1c433383410632)) (q (w 0x19a428187e30e7a 0x4c287850b0a1a 0x80c08440398cda 0x1fe4a381bd0bfa) (w 0x1fe03f80d30b25 0x44430c82411045 0x124440c80550bfa 0x32e18c875100fe))) (q (q (w 0xa0416187550fa9 0xe406582fd05f6 0x1c433383410632 0x19b4009850b0e7a) (w 0x4c28586730a02 0x11ec16b888e8073 0x24c27084e70a86 0xaaa049c67106d6)) (q (w 0x1fc20285ad0e7e 0x24c493831905fa 0x1f8c2878661091a 0x1404281867b0a1a) (w 0x19cc038866711d6 0x924411407f8a16 0xe2049c9450c32 0x4e336801300fe)))))) (q (q (q (q (q (w 0xe63d287890001 0xaa03fc4050b52 0x153c17f406980d2 0xf3415f80e1050a) (w 0x19b400983d30cd6 0x19f43f080710cce 0x38614382fe8197 0x10242d487a50b15)) (q (w 0xf342c083010cda 0x80e03886670026 0x102428d82930175 0x1f2a05dc5a90bba) (w 0xd2413985930632 0xf1c33880cb067e 0xf3406c83c9056e 0xf4c33580710cce))) (q (q (w 0x32e33680130cfa 0x19ec27683030175 0x1994337842f0a0a 0x32c33487e10972) (w 0xf2415f83c70672 0x199c33583cd01b2 0xf641ed867900e2 0x19b433e801307a6)) (q (w 0xf2415f8500853f 0xf4c33583cd01b2 0x1c4333866d0026 0xc0e28287e28557) (w 0x32c1558673053e 0xd1c065c66d0cfa 0x4c33e83d30cd6 0x142c065429f8cda)))) (q (q (q (w 0xd0610185008557 0xa7c33482ab0ce6 0x19b433e83d30cd6 0x140c3f142ab8026) (w 0x32c14f82ab068f 0x144433440cb8cda 0x11f4161816e853f 0x123446d88d108f6)) (q (w 0x20ac39e85010557 0x19b4335829f0ce6 0x1c433380130196 0xd9e155873c853f) (w 0x237c009438d9056 0x77c40c43d98196 0x186412482550412 0x236c1ec84eb121a))) (q (q (w 0x4c06585050cf6 0x19ac33c829f067a 0x15fc2be81d887b3 0x10362cc85d687b7) (w 0x4c1e688e307b1 0x1c4333838d0196 0x19ac33680130196 0x9b424b891c871b)) (q (w 0x1e9432880ba87b3 0xf6432c827506de 0x12e41e686650cde 0x10bc3f085050cf6) (w 0xe3400983d1079e 0xa7c33c866b067a 0x1c4333866d0196 0xa441788520885b))))) (q (q (q (q (w 0x1e9439f836f07b6 0xc0420485a90b5a 0x19ec21786650cde 0x32c038842d0a0a) (w 0x19b400983cf07a2 0x19ac33c829f067a 0xbc61c686750c82 0x32c03883670ccd)) (q (w 0x20ac28080130cda 0xbc43f185050ce6 0x19b4335829f06da 0x19b41818202853f) (w 0x80e2888669053e 0x78a178c0e70b25 0x8643f0822b10a2 0xc0420485b30aae))) (q (q (w 0xa1c33182fd0386 0x1984178878701da 0x19b428285130cf6 0x19e410185110cd2) (w 0xf3419c83c7019e 0xa7c03886670026 0x5440a442198196 0x116c22784cf02a3)) (q (w 0x164c030834304e6 0xbf433882f1078e 0x85a178c2f7056e 0x8dc33181c303ce) (w 0x1f820f3c6610456 0x4c1e6851305e2 0x4d40388667053e 0x144c0f342f18406)))) (q (q (q (w 0xd5405d84eb0a8e 0x141433d83d904e6 0x10243f084a305a6 0x1e942ab85d30b5a) (w 0xdbc2cd85950f46 0x19c4178827504fe 0xf3433686650cde 0x199c21780cb0026)) (q (w 0x19d4288866900e2 0x2ee10c86790406 0x144c0f181e710a1 0x1fdc3f085050cf6) (w 0x10242d985a90aae 0xf3433680bb0602 0x144433480cb0026 0x86433c82030cea))) (q (q (w 0x2ee33685110606 0x218c025854f1091 0x5bc1108547056a 0x11ec417808b091a) (w 0x1f9c3bb83c9090a 0x199c1e68749057e 0x20ac065829f00e2 0x19cc28080130176)) (q (w 0xc643b3404b8176 0x1394462836b08c6 0xaac246883d0a92 0x1c433388eb079a) (w 0x4c33580cb0096 0x142c32040bb8cda 0x2ee02580bb0cea 0x12a065c50d0095))))))) (q (q (q (q (q (q (w 0xd0433441e38a16 0x78c33980bb0196 0x19b402580cb068e 0x1fcc04b81088097) (w 0x25e2f7861901b2 0x19ac02580710cce 0x19b4009867d07a6 0x32e19e83708177)) (q (w 0xef20f1c6690be2 0xbf41568283122e 0x16542cf894105f6 0xa0c334833d06de) (w 0x199c02a82fd04ea 0x19ac025840100e2 0x79e33c866d0026 0x95412b8209037d))) (q (q (w 0x44430c879d0492 0x12c1e681e70bfa 0x79e33680130176 0x78a036c06d1271) (w 0x22cc1ce41e38a22 0x147c2f884eb03d6 0x19842b785dd029a 0x144c2cd87a50cf6)) (q (w 0x4c20081e30a0a 0x1b4336804b0176 0x19ac0f386790176 0x954282802e80db) (w 0x1b43f582490a8e 0x2ec00983cd03ce 0xbe19e836e8027 0x24c47580130e79)))) (q (q (q (w 0x25c05d866d0096 0x12c33680710cce 0x22dc14d809e8027 0x215c3cf84130ebe) (w 0x4c33880710cce 0x215c3cf84108097 0x19c403886670026 0x13b419e85e880db)) (q (w 0x206412080f88127 0x34c084807b0ea2 0x23ac26484910086 0x204433080930cf2) (w 0x19ac025859301a6 0x19ec15383850cfa 0x222c33488bf0c32 0xf8c32c82c3111a))) (q (q (w 0x104c14d82f705fa 0x1e7c03683f5116e 0x1c4333801310ae 0xf7c055404b8ce2) (w 0x25e1f784108127 0x199c42b879f074e 0x4c025867100e2 0x2ee1f78238813f)) (q (w 0xdc439e809d1215 0xf341db85a10f46 0xbdc19e82ad00da 0xea414d86690c32) (w 0x215c3cf80bb0732 0x12c33880710cce 0x19e404f83850026 0x1e7c04b804a80db))))) (q (q (q (q (w 0x1c4333867110ae 0xa6c32c40978026 0x1b404b8267013f 0x199c00988570f3e) (w 0x1b6335867100e2 0x99c14d83050cb1 0x1e7c03680970177 0x1c4333801310ae)) (q (w 0x1e7c209804b0ce2 0x19c4038866710ae 0x25e475806d8026 0x104c133828f013d) (w 0x1e7c03684ff012e 0x19c4038866710ae 0x1042036c0130096 0x12c036809787c2))) (q (q (w 0x199c00988570f3e 0x1512009c67100e2 0xb8c264404b89e6 0xfbc3cb406d84e6) (w 0x2232038c3a7111a 0x77c12a414d8622 0x6cc18a84ca83c7 0x1a44256868283cf)) (q (w 0x1202101c2c50582 0x34c31e421982da 0x129c254877c8443 0xa7e07880c48473) (w 0x662155c16b0451 0xbf434142b58356 0x88606a822085e3 0x18f2181c3f50bd5)))) (q (q (q (w 0xc16346800d0016 0xbc218ac1ad032d 0x992178c4a70472 0x40ec83d707aa) (w 0x619e87890f4a 0x1f7a0ecc4ed09ad 0x1a4c25a8661035a 0x64c2274265894e)) (q (w 0x1a3c285874d026a 0x1f7c25784ab0cc2 0x9a434687670d22 0x1a0c150829b054e) (w 0x64c0a8434184ca 0x8e43494151803a 0x1a3c259877c8327 0x13240a88473089e))) (q (q (w 0x64c34182f7099e 0x1a3c1a089228327 0x1a4425184ab0d26 0x994341874d0326) (w 0x9a4153829b0542 0x6b40ca41938d1a 0x12bc3be82fc84cb 0xd0634884ad0d06)) (q (w 0xd0e27683d30925 0x20f21a3c0070609 0x1164297882b1232 0xd9e3b3848d051e) (w 0x17fa1c6c5290991 0x16a4202811100aa 0x24ac34182fd0706 0x1a2430d868507a6)))))) (q (q (q (q (q (w 0x123c44683a5072a 0x1a341b38699071a 0xd9e34a8341070a 0xf4c260892b0001) (w 0x17fa000c4ed0516 0xe5c30d81111292 0x114414980010d0a 0x100c2f9873f0a36)) (q (w 0xf4c1a1845f0a6e 0x1a2c31d86810d1a 0x1a22000c4ed070a 0xd8400082938822) (w 0x123c24682730d32 0x11ac0c9868d090e 0xa4a000c6950682 0xab41db83cd07a6))) (q (q (w 0xcf426b841508f6 0xd0c49e86848687 0x146c2ee87890fee 0x1a541a0838509da) (w 0x1a5c00084c908a2 0xd0e0c9868d06ce 0xf641f7893d0975 0x41a18699051e)) (q (w 0x64c34683670d2e 0x6b426640018682 0x6521a1c4b50cc2 0xd641e284770886) (w 0x130c29b8273079a 0x1ec41a18487091e 0x1a34276851b0bbe 0x12c43478193070a)))) (q (q (q (w 0xd0e22884b50cc2 0xd9e14783e907b1 0x12d433083431035 0x14641b386990d2a) (w 0x64c1a080010d0e 0x1a3c28286970d1a 0x1a1c45886830962 0x652000c3410002)) (q (w 0xc140d484cf02aa 0x11cc23b84e9038e 0xd6428188870922 0x18c139863d06c6) (w 0xbdc17e82b90586 0xd0400081930d1a 0x12cc33084b10d06 0x6000850b0d1e))) (q (q (w 0x11dc1258855068d 0x1a644578547109e 0xd8c1b0868d07a6 0x1a4a0e3c5230d0e) (w 0x662000c00105e2 0xddc055404f809e 0x12c4347850b078a 0x24ac28886848497)) (q (w 0xbc6285869507a6 0x1ce4136824b0d0e 0xc8434482d50d1a 0xe1400084a70d26) (w 0xf62125c4b10d1e 0x142c12586990a0a 0x12c4347868d0e72 0x92e00084a70d26))))) (q (q (q (q (w 0xbc2182c0530331 0x1a64258868f070a 0xd8c2538693107a 0x1ce40c9824b04e6) (w 0x113a178c68d0002 0x50c45c819508ea 0x964120820f08ba 0xe8445f81ad04ae)) (q (w 0xf1434382f10d12 0x12c434780010e72 0x12d433084a70d26 0x64c125827306b2) (w 0x131c22742f18d1a 0x17c0cd819908f2 0xf1c073863d028e 0x1a3c00087390406))) (q (q (w 0x198425386930962 0x92c1398359096a 0x80e178868d0326 0x80c163803d1095) (w 0x80e174824b05e2 0x14a4221815508cd 0x6640cb84770996 0x64c0328893035a)) (q (w 0xa2a125c2030d06 0xf4c34284ed0072 0x141434c85110d2e 0x11ac31d8681107a) (w 0xe6347850b0d2a 0xe1412586610966 0xd8c18e86890e72 0xc4c13985230d0e)))) (q (q (q (w 0x1a0c34681930002 0xcf4478424b8406 0x144420186850b52 0x1a1c1568385038e) (w 0xc0428586950a46 0xbfc252868f0002 0x8e43a684a90cc2 0x1a0c346824b0d26)) (q (w 0x21341de41c78406 0x43419e80cf0136 0x1a2444586850216 0x142c3438695038e) (w 0xbfc1368523055a 0x129411c868f0e9a 0xe14346824b0d26 0x19820e3c2030d06))) (q (q (w 0x68c0cb42038952 0x224c15982ca8473 0x12bc33083b50efa 0x1a0c25186930626) (w 0x40e38691095a 0x39c050810e8497 0xbc43ab863c85e3 0xbc428283b285e3)) (q (w 0x1df444982c10a22 0x12ac34784af0cc2 0x42518693063a 0x1a0c12586870326) (w 0x60e38691095a 0x1f4a0e3c05d05fd 0x64c189827306b2 0x1a3402e82fb0e72)))))))) (q (q (q (q (q (q (q (w 0xd3c20c847e8497 0xa0c0b685230e92 0x1294251868f0d22 0xbec39c824b0d26) (w 0x17400480010d1a 0xbc61ac834c8497 0x1214000844b0335 0x128c347869102da)) (q (w 0xd0602e8693094a 0x13141a1c44d0331 0x20a44774367915e 0xe141b3869907a6) (w 0xec180800104ea 0x41418685062a 0xc74344868700ba 0x1a340c9831304e6))) (q (q (w 0x21540a5819a86cf 0x1a441c1c16d06ef 0xd041b3868f0956 0x92c02e800305f6) (w 0x1a4c01f83148497 0x92c16186910946 0x5dc348424b80ba 0x92c33084af00b6)) (q (w 0xd8c1c28038862b 0x1a2413985230d0e 0xc5439c831d0626 0x12cc25486910d26) (w 0x1a341258661095e 0x100a125c2e90326 0x13b4489431587a6 0xc740a686930d2e)))) (q (q (q (w 0x1a3418083150d12 0x17fa1a0c5a9070a 0xb3c131830d127e 0xee41db80cf01a2) (w 0x203434483d3062a 0x1a2c34083550682 0x1e942d4833d05d2 0xe1401785950b3e)) (q (w 0x2212068c00104ea 0x12cc34986610626 0x98e15c868f094a 0xc4c247843d0991) (w 0xae444242cf8a66 0xb3c34984a90cc2 0xaba167c00104c6 0xa0c167879f0a0a))) (q (q (w 0x4346826d04c6 0xb3e1bd800084c7 0x5ac34c80d10cfd 0x1a4c330819b051e) (w 0x1294259801f004a 0x11ac000868f051a 0x98c13985230d0e 0x1a1434a868d0326)) (q (w 0x195c10d430d859e 0x34434c85470456 0x66c0af816b0cfe 0xd842358065089a) (w 0xbc2cd855706c6 0x148c34382cf0d0a 0x1a340c9826304e6 0x413a8695070a))))) (q (q (q (q (w 0xd0414940d1861a 0xd8c1b082e90072 0xb3c342802f0f4a 0x64c13985230d0e) (w 0x413a8695070a 0xa3c34c830d085e 0x34433084a90d26 0xa3201cc68d04c6)) (q (w 0x12cc167877d11c2 0x64c01c850b0d1e 0x9ca01cc2e90002 0x203413940938126) (w 0x1a4c18e81930d1a 0x34601c86910946 0xf7c049834b0789 0x1a34068826d056e))) (q (q (w 0xa1c31e82830326 0xe434884ab0d1e 0x18f2049c24b0002 0x12ac34782870eba) (w 0x412580390d22 0x64c15b827306b2 0x22c1e240d18d1a 0xa1c31e80d10792)) (q (w 0xe434884ab0d1e 0xeb2068c24b0002 0xd8439c83e9108a 0x64c346809301a2) (w 0x1a3c14184a30d26 0x401c86910956 0x9cc16b88848127 0x64c34683610e72)))) (q (q (q (w 0xe434884af0cc2 0x9b427b82ae81a3 0xa0c25186930d1a 0xe434884ab0d1e) (w 0x2212068c0d10002 0x198412580d10596 0x24c01c8691095e 0xbc285869481a3)) (q (w 0xc0418a85a90f4a 0x128c349831d0d12 0x1a1c1c282830d0a 0x1a3c00082750126) (w 0x1a6401c86910956 0x24c0d689388127 0x128c34984af0cc2 0x206a049c0390d22))) (q (q (w 0x1a3c04980d108b2 0x128c25586610d26 0xe601c8691095e 0x1a4a049c1ad0995) (w 0x12d433084a71036 0xd0a068c0390d06 0x34419781af00a6 0x12c434780010326)) (q (w 0x12d433084a70d26 0x11041ff80390d06 0x1a0c258868f0002 0x123c26640d18072) (w 0x12b434884a70d26 0x1a4c25a8661035a 0x219c265424b894e 0x412582d5035a)))))) (q (q (q (q (q (w 0x12d433080d1091e 0x12c434784a70d26 0xe434184ad0d22 0x1984220809281a3) (w 0x1a3c2538693096a 0x401c86830962 0x940d681988127 0x123c4458289003e)) (q (w 0x198406886890126 0x129c25a86910d26 0x401c8683095a 0xbf2000c68d0326) (w 0x13a428b403980ca 0xb6416340938836 0xeca068c48508fa 0xd1a0c9c3af04d2))) (q (q (w 0x82412c424b8d1a 0x952149c1b704c7 0xb3e12082c7840a 0xc3628285110f59) (w 0x1a5a1a0c24104a9 0xd0e1c88389107e 0xd1e12282410495 0xd560118381016d)) (q (w 0x6521b1c1550295 0x22411143678286 0x61c0214089844e 0x92a0c3c0fb01fa) (w 0xf1a1bdc2050412 0x70c26c438187d2 0x21400d811c871b 0x4a40d187da872b)))) (q (q (q (w 0xe7616a832e872f 0x4721d2c0b30c99 0xd6c4924085810a 0x42a08ec3cb0792) (w 0x4a40ba43a781d6 0xec41083770296 0x1fd417e43ad86ee 0x4640cd43af9126)) (q (w 0x16c16843b38236 0x1bd418f860485a3 0x121403c847a87ab 0x188c057861680f3) (w 0xbec14c811c87af 0x70c26d411d85fe 0xcde16e833687b7 0x1dea1f1c1c303d1))) (q (q (w 0x2da056c0b1015a 0xd3a200c0030012 0xa04434441986b6 0x10c603087ee885b) (w 0xa32038c0710f25 0x75c0e7429d853a 0x75e02d853e839f 0x117e23e82d90909)) (q (w 0x16d2231c49108f9 0x11b6389800b000e 0x11be0d2819f000d 0x294238c05f0219) (w 0x122607387bc88ff 0x1c08d81190329 0xd448344938016 0x174225bc197032a))))) (q (q (q (q (w 0x22425b44bb8142 0x124e00684928113 0x2002044c089044d 0x12f626584cf05be) (w 0x65225fc58f0a3d 0xd32260c15702a6 0x21cc27c44c386b6 0xc3c36844d589f6)) (q (w 0x123426544d78612 0x17c0a9814a89df 0x40a27dc197032a 0x13f61fa841105c2) (w 0x3a27fc0d301f1 0x140602f805300b2 0x1a087c05f021d 0x1b4a28ac2070416))) (q (q (w 0x13b4308451b90ea 0xdc11345238c2a 0x2012292c0e90216 0xe54112452981ae) (w 0x1d0406543958216 0xe5629283948a5b 0x31224ec2e30939 0xb94021452582b2)) (q (w 0x1d3a172c0f901fa 0x142c049452f8042 0x14de10582588127 0x77c2a2849d0a8d) (w 0x14341e084c2893b 0x51c0cc43c189d2 0xc8c19482728987 0x6c01081988647)))) (q (q (q (w 0x118e0b384628653 0xcce19982670669 0x101a19ac26d065d 0xdc0ba4543860e) (w 0x4a4260854b8332 0x161a2a7c15702a6 0x20f22c0c269113a 0x15222c1c48d1236)) (q (w 0x116426545879266 0x162e24685448b13 0x17a2195c32b04e5 0xa8c234458f8716) (w 0x11a606988108547 0x165e1c3838b0c4d 0x165c31983890e0d 0x1b6c1c886228b2f))) (q (q (w 0x39c07581188b7f 0x165c2df86e88b8f 0x18841c486c48b7f 0x1c041c4862c8b93) (w 0x18c41c487048b97 0x66401b81948b9f 0x99c45f87848ba3 0x56c0aa81988bbf)) (q (w 0x17ae23084bc8bd3 0x92a2f7c0590fb1 0x1e7a2f8c1b1036e 0x104a1c9c4110726) (w 0xc8c0df45f39116 0x29431e4323913a 0x109c2f045fd8142 0x178e21385e28bc3))))))) (q (q (q (q (w 0x105a0fdc42703f5 0x2d40564417830a 0x2d6100837a815b 0x17f2186c5130619) (w 0x13c447c437b814e 0x17f6052891089e3 0x24f205dc2a10175 0x4a42f542a18a0e)) (q (w 0xe5e09883968bd7 0xd0230cc065075d 0x34c1724637840e 0x24600482410122) (w 0xd8a172c7f104a5 0x5d2320c025088a 0x19460ca85d102fe 0x132a331c2671001))) (q (q (w 0x1f6a333c4290856 0x73a09fc145027e 0x1400d81f10a1e 0x73e3318466828b) (w 0x12da0f8c03f0a99 0x16429f46638076 0x19b612286488cd7 0x422337c0530219)) (q (w 0xfc0b740a7814e 0x1da338c47d08f6 0x93c2a2467381e6 0x10b6030842c8ceb) (w 0x1b2233bc2bf1041 0x2072185c6070616 0x117c250460780c6 0x341d944a188fa)))) (q (q (q (w 0x694237800b0cf7 0x342d3467d833e 0x6940cf846f0016 0x1a2e38581fd0cff) (w 0x1c005800d0b81 0xb0c2a647418e2a 0x1641d3454d8006 0x1bb406586da874f)) (q (w 0x1b9c27686ea8e87 0x1324173865a8e9b 0x1d4e0b381948cb7 0x107e0cc841f05f9) (w 0x1d5e11982310925 0x1d7e24c84d51259 0x1c005800d023d 0x3408c4765884e))) (q (q (w 0x1cbc276872a8ed7 0x1a5427686968eef 0x38603180e08efb 0xbe63f4844b05f1) (w 0x32a225c12f0939 0xd4429449d8716 0x11f2114c2230452 0x12f23c3c4a1030a)) (w 0x15642c641cf839e 0x1e5e0d283668ab3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14564114486),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425454),(19,693282995252667918627511648273),(23,12618090910408166268998),(28,114363102445743),(37,1139544312226742453),(39,792729752825897095),(52,7379494858986439647366),(54,72846340947973834312122568),(56,1139547610225057999),(60,8670987639222433071242),(63,1282437145588709876344517400990511179273355296),(66,98416425255046),(68,846779546095444138),(70,16711647415),(72,99517346242704),(73,614092012926716688527107997874),(75,139103322202320),(79,70730204205267426326708425),(81,1026942225639629000),(83,12282183833),(85,8929215044004330766538),(86,100615448510550),(90,101716369547318),(93,9335137988668561154249),(101,12618090910408166268950),(104,8670987648019868237962),(112,1040445326933483655),(123,995414277253963912),(135,96217603424391),(137,80273610948643),(138,10847144907794660253702),(139,194620672491619),(140,91819019944070),(141,94018043199622),(142,8412701699742960402574),(143,124804368777350),(144,14315123789751604543522),(145,92918531571846),(146,95117554827398),(147,99515601338502),(154,16242262243),(158,12027736546106405347334),(159,614091105974070521880817033383),(162,57128607994349596349423751),(164,819750800968704134),(165,1035927981128999046),(166,9187505493132019638479),(168,100067437764751),(183,837765199746654346),(184,1053944579064430763),(185,1053937981860438154),(186,1053944578930204810),(187,1058460275534053515),(195,8117486211428514922634),(201,1117015867454570648),(218,37783211944482009621430304),(227,932356186829086859),(229,8486466158589753508040),(230,1089971177462849682),(231,5111781311226231937892171847663784),(233,9298244509318241714379),(235,1695883),(236,13651153631026661310546),(241,16443211957),(243,16175136941),(248,69521130766643865874161798),(253,1859799),(257,100067235995702),(262,37783396492999085485949016),(268,1062978718233125003),(272,100065961099318),(276,6899884020519922909323),(284,1085463729074946190),(293,819754099772031030),(294,139104597401773),(305,11812544665),(306,132502896591014),(315,1085492868750647503),(317,1621353595046060072),(318,8671005660219488985293),(325,1020135434764016145685138858072),(327,9335137998015148269772),(329,11342651537),(334,1049465171377447046),(335,6973698007416066719880),(336,8892393618398818992328),(337,1117024664621293736),(340,977373487780929670),(341,1058448728716075162),(343,1117015867454570701),(344,623994928667413969166757707983),(345,13624262795),(346,96218408689806),(355,12617949337),(356,70730278001249820706291850),(358,93696068076206599713513494),(359,1482905),(360,13893157003),(370,9150431837357253959832),(376,981904030141407378),(377,5111781311226121239412233716981960),(380,41875550232383128860478830525384286350),(385,125359426871496),(386,96768768655505),(389,8265069165717538734161),(390,127008626122806),(394,12987070831177367224400),(397,132506990731433),(401,564568667813847565138505597096),(404,96768768532615),(405,8892357580805304320145),(409,1080987069898670224),(410,8265100726655300206736),(411,8855446083207178027152),(413,103366643761291),(416,1507509),(417,819708464468508697),(418,12550750362),(419,103916064014390),(426,896316391606640786),(430,12618009843415447429145),(433,1049465169229701254),(435,1040428282691272873),(437,8966176081197418266670),(443,8486322025257252274310),(445,84122774093878),(448,9335079442422691332250),(449,71032878224384719387189382),(454,13651113095330338922551),(457,8412728728488557338831),(458,103366643630231),(459,9150670557827942441133),(462,8265082710607321956496),(463,82469412519982),(466,8265109701964690702432),(467,14698274955),(469,16711549081),(470,579425458483194356600140841094),(471,70730204160225930346872970),(473,788210208669253766),(477,12765709902292852490266),(480,73753441132047226266411154),(490,8043721782266455343120),(491,5608490317826732245016),(492,9335169527061703000269),(493,13651113095329265180727),(494,1026944424931451080),(497,11437499272096421175334),(499,1693481561117065304),(500,1139536064883155144),(503,1139536065151606984),(512,963870386017198219),(518,3039575),(523,130307833077937),(524,1089992620221554834),(525,15705358563),(526,8634067138824709456076),(527,74961997935707891241967758),(528,136355885326525),(529,129204361674891),(530,1085492869623152855),(534,132505044328583),(536,127007553347719),(540,13651113095330674655303),(549,9335133493863080468661),(553,1228939),(555,13282160193960348811304),(559,129207784546474),(561,1085496717980590253),(562,1117024664621465768),(563,1117020816129196200),(564,1499283),(566,8929034874177625145458),(567,1026919682966675591),(568,11745280135),(575,11745304711),(580,14698094739),(581,8486322025257252348046),(585,8412526042313250930856),(590,103367622207080622914215958),(591,76171219020335037466517712),(592,9298240006267967209642),(603,792729753094414482),(605,1253523),(606,9298244509318241452204),(607,36574286124867380446691360),(608,101716571013289),(609,1040428282691043463),(618,9150688575525389566132),(619,1080977166776803345),(631,1139543212648366256),(632,1139544312226996437),(634,1135043461982863572),(635,1085492869623152852),(636,1117027414004367540),(637,8486335539904828006570),(638,123708816982164),(639,103364026327180),(640,96217066496016),(650,1121521663957368967),(653,9298248997517256466510),(657,9298248963432396005392),(658,6789199049178161004692),(660,12550873269),(662,284755528881373903497283764246),(663,8670811983991209574535),(665,1085496717980852429),(667,16711549097),(671,1163403),(673,12987016787981905813536),(677,70729023428980979902275750),(678,8671005660219421343883),(679,1053944579802652841),(680,15089887040847405711394),(681,3449143),(682,2810167),(683,3547451),(684,13688047119174080364604),(686,3547417),(687,3187043),(688,990912324880752787),(689,3186983),(690,1364621477110235174),(691,3383607),(693,123708951339183),(695,3547447),(696,3383611),(697,3416379),(700,14429569159),(701,80273610948675),(702,3187015),(703,14315123807345938333762),(704,76171219020334487710736585),(705,1139543212648267957),(706,14942313105852063088706),(707,1139540463399272636),(708,1121528814205984944),(709,1139544862318485692),(710,14020088512500852293692),(711,4464634531228745654297),(712,1085496717980950733),(713,113809252540462),(715,1117015863091470423),(716,3514711),(718,1117027414004408500),(719,3416411),(721,3514715),(723,1035908187906162790),(727,16175145129),(728,16175169705),(730,1089951383434608754),(731,1080944184179867760),(732,16174743697),(735,1117015867252736089),(736,1116972981198831736),(739,120407731691654),(740,7896134288640320413774),(741,8634085116382599127127),(742,1053922586415644778),(743,8929233021562488823895),(744,96768768655499),(745,3416435),(746,3449203),(749,1085489020191482032),(751,1085492869622997145),(752,2040035),(753,1859767),(756,128104850071694),(757,9298280541963685331113),(759,102816149790859),(760,819754100107386934),(761,1026944424528707788),(762,1908905),(764,986405980031090827),(765,9187564044325960188108),(766,10268844167),(771,936862533691826311),(779,684627416971264024),(780,8634058125027579388042),(795,2039989),(796,102266796662930),(798,819735405792378934),(799,837749804301860922),(800,128106460790951),(802,927821796849270862),(804,963869287847886934),(805,981864992377716826),(806,1008886590141939808),(808,8744810635517526139046),(809,626472622171585122908373622984),(811,1163291),(812,8634058125577939419334),(813,9298244509318241714317),(815,1135006073687965820),(817,792729752087707787),(819,16175112368),(821,1433739),(822,963874236187082838),(823,11745280145),(824,8707921672960638042284),(825,7674696811760172802190),(826,1139544861982531761),(827,542280306608377477140784988298),(829,564555066033151200969620537478),(830,1026919682966675598),(831,8486529193589360418918),(837,8486335540454650929254),(907,14765162635),(923,15436726385),(924,125359158403281),(925,113813011112078),(926,16108011694),(927,3449209),(928,1116991675178483832),(929,846818694760842776950768074774),(930,36574286124865180886564896),(931,3088695),(932,1058466873409683663),(933,990908476590063756),(934,9298249001915302977622),(935,1058448728514674830),(936,16174940329),(937,1058442681200779430),(938,1204366),(939,8412566580757278351528),(940,12987016787981636935697),(941,16108011627),(942,120960977617043),(943,76473708765689468830515373),(944,1062978716085379211),(945,8486479672687237652682),(946,124806650757288),(947,1139543212648366288),(948,1085497268139466959),(949,68915413320611904489603206),(950,123709018415257),(951,3121505),(952,132506252411087),(953,14429667481),(954,14429659278),(955,9298249016208954138736),(956,13892968602),(957,963850593868234838),(958,9150675031733708955702),(959,6715272446999947296814),(960,3514721),(961,16174743721),(962,132506252411081),(963,9298240006267967250602),(964,3383643),(965,2842939),(966,1134987379708313724),(967,102264984354874),(968,8412728729038447321295),(969,1139536065151566031),(970,1040449725382910154),(971,127005338452137),(972,1139536065151492249),(973,138554573168849),(974,16980345005),(975,1026944424327389391),(976,16980418780),(977,3449175),(978,3383639),(979,3088727),(980,12617900205),(981,16979976365),(983,2892119),(984,3416445),(985,113811198787734),(986,13892796555),(987,113811266068650),(988,16980418748),(989,11745312907),(990,10336018579),(991,12550611091),(992,96217603424395),(993,132503769120943),(994,684625763676569624),(995,14698070163),(996,2842967),(998,9187528005075795230806),(999,16174776493),(1000,68917073707744516361486534),(1003,126458200178774),(1005,74962293209726508034556072),(1006,16108044391),(1007,132505715417264),(1008,16108044462),(1010,128657894260832),(1011,1139539913509396685),(1013,1080987070167130256),(1014,1103485275215413400),(1015,1040445877024571527),(1016,1116994424628682904),(1017,1794190),(1019,3383667),(1020,76171219020309195453202601),(1021,8634062630277010899082),(1022,1761427),(1025,7651246166),(1026,102816753819802),(1027,3121529),(1028,14698602643),(1029,13872496542762679066649),(1031,1261591),(1032,12282183827),(1033,55617118538808251510825103),(1034,10335936647),(1035,8053899350),(1036,810743601982406702),(1038,936862532081139847),(1039,36573843362457421347078166),(1040,8633913992245169733770),(1045,16242229475),(1046,13892763783),(1047,129207784136843),(1048,1058466322848465038),(1049,72846488503903778604712080),(1050,129207784038539),(1051,1589837195895308344),(1052,1139543212648317098),(1053,139102985822269),(1054,1139544862318485724),(1056,13651108582383788974135),(1057,1400971),(1065,103915594293390),(1066,96218677321870),(1068,8633913992245169840270),(1069,11585073225236054728730),(1071,113813011087495),(1072,11208343687),(1074,761188061149233288),(1077,1540153),(1078,1085497268072218825),(1079,120409074057386),(1083,1085491220020134095),(1084,1121498023719174190),(1085,13892788359),(1086,139104597278907),(1087,1040449725315760270),(1088,13872496542762007986201),(1091,74962293209726508034818248),(1092,1103507267595632840),(1093,1026944424662982860),(1094,1121521666642092236),(1096,69521130771167260804972683),(1097,113813011087535),(1098,4746653365566915466453483746058440),(1099,1482928),(1100,15101239507),(1101,1116996073896181912),(1102,1085492869623087313),(1103,10335953035),(1104,15101264077),(1105,1117016417008984216),(1106,1026944424931369167),(1107,125359426830543),(1108,10403078286),(1109,125359426855066),(1110,15101296841),(1114,133056142303399),(1116,132506990739625),(1117,1544788004408262688),(1118,29319698144468883111936022),(1119,1026944424662892697),(1123,13892763793),(1124,1544765462205054998),(1127,2072760),(1129,11437454260289403281430),(1130,1139536065151566024),(1134,1441853),(1138,1532046),(1139,12617998506),(1143,29319845722928921377816598),(1145,1441965),(1146,76171182131347190535807180),(1149,8707921672962785788108),(1151,12550815898),(1152,1532080),(1153,15101239504),(1154,1532082),(1156,76473450479738995181469900),(1160,10067517575),(1162,16174768301),(1164,1062978719844114637),(1167,12617965721),(1168,8117522258919379107980),(1172,12986944727638820380743),(1176,1139543212648169617),(1177,139103523545288),(1178,129207382007947),(1179,9335169527061367455961),(1183,13892796561),(1185,16174776465),(1187,132506990485680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404417,get4 s2404417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x964207815901ed 0x1e5e0b587968f5b 0x7e41c5809d103d 0x7ae0e181ea8f97) (w 0xf5e1b680b307ad 0x1f1625484a70f89 0x185a20fc065083d 0x1c314800b001a)) (q (w 0x1c2e647d38c52 0x1f56387800d0016 0x1f6600680070235 0x3400580070c89) (w 0x12bc38c47e38d96 0x6e429b47e98966 0x99425788788feb 0x1c3ea81190236))) (q (q (w 0x123424c800b001a 0x233c10582070856 0x126433a84ca8933 0x1266467852b0a4e) (w 0x1f3a293c6670925 0x1c3264675848e 0x10a3e7c00b001a 0xce08180fd0066)) (q (w 0x100a07ec00b001d 0x1bf43e744038722 0x1ffe00385a68f9f 0x2006385800b001a) (w 0x133a236c00d08d9 0xcf41ed480d863e 0x13d413b876687b7 0xa94035802a89eb)))) (q (q (q (w 0x12d425786ce8057 0x206e0d5825680d7 0xbf240fc1b104ad 0xa063cf80610502) (w 0x4220a0c1410331 0x6240444395872a 0x209616284849047 0x7d60fb81f50aa1)) (q (w 0x1dea0b4c1690451 0x1d2436c40db81b6 0xe32114c3cd07a6 0x1fba1c6c6e70e9a) (w 0x14c085405180a2 0x4562b181148e93 0x2222b1c16d032d 0x1e5e0b587970eae))) (q (q (w 0xe52413c0d5113d 0x20a611a839581ae 0x20fe2c4817f0979 0x211624782b90901) (w 0x211e05080d3020d 0x96412282090c91 0x1922424c2cf04ae 0x904336484b82a6)) (q (w 0x213628586e08cdb 0x66c1518479089d 0xd54010843101c2 0xb3c3aa810d016e) (w 0x1b8425186e30a0a 0x129c3628065094a 0x67c32481ad0dca 0x12ac3e640e1834a))))) (q (q (q (q (w 0x1f0c37184cb041e 0x19240bd816702fe 0x162427d47cd8dca 0x19243e6820f0312) (w 0xa6414447cd8dca 0x133c23a844f109f 0x54c260815d0636 0x129c37186e50f9a)) (q (w 0x17c36287d7095a 0x214c42547cd80ca 0x225c42487cd0332 0x386070825704b2) (w 0x13ba3e6c311117d 0x251c1f447d788ba 0xd8e00e83629093 0x212e0af81370329))) (q (q (w 0xe8627b83a1081d 0xbea428c3650205 0x153a19bc73b066e 0x95239dc15d09de) (w 0x12cc40b4857840e 0x217628c8669102f 0x1e407588350239 0xb8c1394079857e)) (q (w 0x9ea08ec4cd0fbe 0x15940c7438f871e 0x147c1c7851c831f 0x45c1c687f70bba) (w 0x1b742a885bb0b8a 0x8bc25984af0c8e 0xe3e3a686eb045a 0x7a22b2c1bd1019)))) (q (q (q (w 0xf9a0fbc1f70272 0x121c43b84c9070a 0x17b42c68539079a 0x85c2ba85710e7e) (w 0x12cc42643e7863a 0x7aa3efc0e10cd2 0x7e440587478e8e 0x1dec0508623109b)) (q (w 0x42c04d801b00b6 0x7d41c746238212 0x16ec114858d045e 0xe3426d81170672) (w 0x154c2ea85ed03ee 0x191c36e85750ae2 0x1b9c0e1874d0dd6 0x1b1425786e30966))) (q (q (w 0x16fc14541f5896a 0xf8c36c82050ace 0x6cc0f980d90c92 0x63412b82550372) (w 0x7d442d821d0456 0x1b943628623019e 0x70c36d84a9096a 0x1bac374874d0dce)) (q (w 0x38433486850fbe 0x1e241dd41f58d3e 0xa2e28c88168453 0x7d21c7c4a90dc9) (w 0x7d607086690516 0x84c0858045031d 0x1e12022c0cf042a 0xfd4446418f911a)))))) (q (q (q (q (q (w 0x145a109c4110826 0x157c08b4215885e 0x7440fb838d0242 0x17b4324856f0fee) (w 0x16340dc81b30bee 0x10440b083cd023a 0xc743b883e71206 0x12a425a86e50d8a)) (q (w 0x70c32386df0dba 0x12bc3a686eb0dce 0x4863748685042a 0xfc422a889d0dc9) (w 0x16ec20784130aa2 0x14740b18117070a 0x177410e838d0a3e 0x15a42b385730ba6))) (q (q (w 0x1b7c36e83e3008a 0x8b411781c30c8e 0x21ac12b819d0966 0x1bac373874d0456) (w 0x147414b827a808b 0x5863fb85dd0a3e 0x5841c684af022d 0x15442dd85c50e9a)) (q (w 0x21ac25980450272 0x484115822f045a 0x1bac32386dd0dd2 0x7d43ef885d0d0a) (w 0x11607086690d3e 0xfe4499845b09e9 0x1b1424685490a8a 0x12bc25a86e50dc6)))) (q (q (q (w 0x142c12486df0952 0x1b8402280e10cd2 0x45e07086690966 0x19a408b8499071d) (w 0x1332022c04501c2 0xd8408e40e1891a 0x13a404583c0822f 0x47640781ec8117)) (q (w 0x17ea090c31d099d 0x4e626684cf0936 0x15120b0c3250655 0x6a439d416383b6) (w 0x4fe09f8194833b 0x1d20b1c1df02c5 0x207c32440758182 0x1140fe81ff0cda))) (q (q (w 0x9640db866c8183 0x1c62060c0c104aa 0x1b4a0e8c75b0fba 0x1be20fac725095a) (w 0x12f20fbc73507a6 0xcf426d421582ca 0x8be22e880c845b 0xa2e12d825f06e9)) (q (w 0x215214bc0630985 0x18c0cd432580ba 0xe3625a86c88657 0xe3e25684a30da1) (w 0x135c30183070c1d 0x12d425986cc8783 0x11560d0819687cf 0x11b226bc00b0fb1))))) (q (q (q (q (w 0x12a4368446d8e26 0x6ec3eb44db896a 0x12cc26d87e30d9a 0x181227ac4b500d6) (w 0x36a28ec61507a6 0x3407e40db81be 0xf4c39740df800e 0x6ee0dd822e81fb)) (q (w 0x892117c0a50c89 0x342db41c5838a 0x13722a8c00b000e 0x17322a9c1c3067a) (w 0x62425e455f81aa 0xf4c37945698996 0x5e426b45bb8e52 0x1c9a0adc15b0b8b))) (q (q (w 0x17de39487230932 0x17ee12382430ec9 0x6cc47946158372 0xb1e12182c68c47) (w 0x191e095812f037d 0x16da334c42b0ce1 0x8cc40f46858952 0x1b66246831a8d8b)) (q (w 0x1ffa2a8c7110aa1 0x182406f46db8016 0x1b76123881e81bf 0x1ba631a83890dd5) (w 0x1e0a39dc1b70a6d 0xe24315474d83fe 0x18941e986348eb7 0x26228ec51d0222)))) (q (q (q (w 0x3fe07c80ff06d2 0x19c20d8c1b104a1 0x9140d847d9891a 0x1f760dc85ea8363) (w 0x1f7e36983090c21 0x1daa222c445099d 0x9323b5c00b000e 0x936123849509aa)) (q (w 0x4a40dc845d0979 0x6160c281be892b 0x1c26ac4b30b4d 0x6e4338842b0016) (w 0xd0412a8259048a 0x144c415818b08d2 0x143e28987e90a1e 0x19c631783890dc9))) (q (q (w 0x5ba2e5c5cb0dc5 0x144c39e416f9086 0xb2287c50f0316 0xb60398077054a) (w 0x188c259870b0db5 0x144c0ff81fd08d2 0x62c289873d0a1e 0xae00a802a80ef)) (q (w 0x1602152c0a907ad 0x1c2c33f43d784d6 0x112e0ed844a88d3 0x512126c12f0499) (w 0x4bc0484145803a 0x143e10487ac8123 0x1d7a2c0c6670fb5 0x4c409c467f825e))))))) (q (q (q (q (q (q (w 0xa0613482808273 0x45a2efc26b0bbd 0x9a419a41178cce 0xd6c13682c8866b) (w 0x2202164c7fb069e 0x18bc39686e50eee 0x1de4148076869f 0x187236dc17f09ad)) (q (w 0x1f82300c6010222 0x209c326475f8316 0x104c48183b08f5b 0x1f6e0c5873c8763) (w 0x103a3fdc1450219 0x13da3ffc3f110a2 0x151a406c40f0746 0xec22cec40f0b3a))) (q (q (w 0x27e4518413013e 0x1a8a407c28b0d69 0x1b4234fc69f070e 0x1cde39b871b0962) (w 0x205e39284ab0e39 0x1b220e7c1cf0b01 0x1b5a421c6ff0962 0x12942a848518962)) (q (w 0x67c0d281fd0d16 0x1544252846883fb 0x6940fe82550482 0x124a0fec513033e) (w 0x154428984a50e16 0x95c12c824503fe 0x1dc00981fd112e 0x6b444b852683fb)))) (q (q (q (w 0x4fa234c74d0026 0x95c009818902f6 0x7f423481310366 0xe1c375407780ee) (w 0x14c3f9413f8e12 0x7f612287a88313 0x1b32234c3d30de1 0x21443904527895a)) (q (w 0x1aac25286a68d17 0x8ac0af82168dd7 0x152e2a581948e9b 0x19243a083870f9d) (w 0x1b941c387028f53 0x1a7c35748518e5a 0x21560d282588d3f 0x16761fb82490b39))) (q (q (w 0x158a2e3c5c70215 0x5f401640498092 0x17c0cc402d832e 0x158e0b6882482fb) (w 0x312412c3ed078d 0x1732064c0c90552 0x9ca154c5a70956 0x5ec33f46538ca6)) (q (w 0x194a33fc7d91072 0xe5a329c26d0626 0x5ec3ec43978922 0x13b40da485d9072) (w 0x15062a08848836b 0x1a9e35384b10d39 0xbda293c5270e31 0x12c4367484984ee))))) (q (q (q (q (w 0x2082293c5270956 0x4c4334482180c6 0x3ac3da4669884e 0x219e03283b290c7) (w 0xbce179842903a5 0x21a6214842b0991 0x135a0bbc05b02ed 0x2cc488486b8366)) (q (w 0x21ce1c5862090e3 0x96243ac3030821 0xc0c207487782a6 0x1941d6810a90f3) (w 0x1d5405b810c875b 0x221638882729107 0x20b241ac8350215 0x129c391488d8166))) (q (q (w 0x1e14181488f871e 0x99c13483fc915f 0x176e16e85da9163 0x22ce36384b10de1) (w 0x22de1a389430bfd 0xe3e1c7888f0d9d 0x5ba447c0470b99 0x69429b48c182f6)) (q (w 0x1b1c18386f49187 0x21561048854860f 0x231616781fd0eca 0x232e36484ad0e01) (w 0x1342466c48d128d 0x129c37a44d18366 0x235e12487b891a3 0x1dca027c147009d)))) (q (q (q (w 0x128c37948d981ae 0x6e443548db8dea 0x146e28d86d490d7 0x237e20887130605) (w 0x188c470c63708d9 0x6b400947f58fea 0x1342474c66711c7 0x6cc09c44d18936)) (q (w 0x7600e814a8273 0x82e10582070925 0xd8e0ca8363032d 0x43405980af0b69) (w 0x1fcc37b48eb8a7e 0x45c20948ed87a6 0x206040810091e3 0x16d2080c7810811))) (q (q (w 0x151a023c04d008e 0x12d4369404d83be 0x16c47cc67911ef 0x16d247ec53f00b2) (w 0x226a050c0a50142 0x1b741248515009a 0xf344768733119e 0x18c408886110e26)) (q (w 0x40c037805091db 0x226c25281dd0e3a 0x233c36e851504ae 0x1be4a1872b0e26) (w 0x100c15682290b51 0x1c74028830105fe 0x14625386d3094a 0x1cc439d881f11c1)))))) (q (q (q (q (q (w 0x1b4c037873300a2 0x18c44a1872b094e 0x42c3f980cf0dee 0x3cc432846c80a3) (w 0x19e2037c2450482 0x1cc0d582298952 0x250c028872b01ea 0x5c01188ed00de)) (q (w 0x11c2da810b0162 0x28431881110c22 0x12d433c405191fa 0x24fc36980530163) (w 0x184402880830216 0x23f405086310222 0x824102846c80a3 0x100e028810881eb))) (q (q (w 0x16d402f806111f1 0x100c086803501a6 0x11c086405180a2 0x23e2023c10901a6) (w 0x1caa201c05300aa 0x1bc4a1881b0452 0x42c3aa85b5002e 0x5e41380470806)) (q (w 0x129c00980390da5 0x1044181829b0952 0xe602887050e26 0xcc19482410cf9) (w 0x1d540868365016e 0xc443cf807711d6 0x1b4c0fe814d00ca 0x1c1425484a70026)))) (q (q (q (w 0xe439c801700a2 0x5f400940398e26 0x6e412c8153096a 0x904069846d0b6a) (w 0x1c5c01986d3030e 0x10444518365063a 0x188c389842509ee 0x1c1401c872b0fea)) (q (w 0x45a023c01700a2 0xb442da406f8372 0x6b433c88f7085a 0x1bc2368091112e) (w 0x11c20583030536 0x1c4c01c872b0c46 0x5e00b80510e0a 0x1cac01cc4a70da5))) (q (q (w 0xc0c4578317008f 0x1c4c00b840f0826 0x237a00bc0510e0a 0x5c02887050bbe) (w 0x22741d1887880df 0x1c1438985df00de 0x8a2037c01700a2 0x1cac1228257033e)) (q (w 0xfd438b417d80de 0x6fc28788bf017e 0x1c4c06a889f0f76 0x1c140be80f504b2) (w 0x5c050806f00a2 0x143c01580f680df 0x1a205fc40f0826 0x11b40f080c5002a))))) (q (q (q (q (w 0x1a40ac829e80d3 0x43408480bf0752 0x3d412c825500de 0x5c028870502fa) (w 0x1460048662802f 0x2202034c23f0729 0x1be24e84ed0f4e 0xef205fc4ed1101)) (q (w 0x76c2a340c5867a 0x56632d810281ef 0x5f600580070cf5 0x6fe0be81670471) (w 0x5d4001805d03e1 0x2041e3417182e2 0x33c3d9408181ba 0x13a42f1809281bb))) (q (q (w 0x7861f983d88127 0x161a0f8c78511a9 0xb5447d4229891a 0x59c22a429f88f6) (w 0xe5618f84cc8623 0x9521d1c2bf0795 0x100e06082310a52 0x100c32481b71201)) (q (w 0x2392060c0c10d8a 0x1da201c0d7102a 0x2362018045011a 0x23433681ff0289) (w 0x100c02280ad021a 0x142403b408d8006 0x81c2e288e680ef 0x55c03b80450dbe)))) (q (q (q (w 0x1dea0a2c25704aa 0x11404687bf0676 0x1dc36f889b0b8a 0x51412b825502ae) (w 0x42404880b6828b 0x9540a2820501b6 0x1dc022808d0182 0x1dc046c045046a)) (q (w 0x177c181880c8183 0x29e053804481b7 0x2943bd80370689 0x29c3df81090216) (w 0x247c10087fa806f 0x34c022877b015a 0xde01b80d701aa 0x133a022c3d30809))) (q (q (w 0x67c04440a788ba 0xa22044c1650466 0x81c129401f803e 0x65c00e8194815b) (w 0x5160a3832a803b 0x6642278299003d 0x59622e8143014e 0x7fe26588230979)) (q (w 0x6b400e84c104b1 0x8ce07188fe8403 0x10420ffc21503fd 0xb5c44a4215822e) (w 0xb5c17b433b8396 0x221c23981ca8807 0x7ec2f084270836 0x1a3c28286968817)))))))) (q (q (q (q (q (q (q (w 0x9540ab85c48837 0x4d4227442d84ae 0x1ebc06541358a16 0xa8a22ac3890812) (w 0x141422784c70bd2 0x19407686768547 0x1a4c252868e898f 0x11e40d682a30a13)) (q (w 0xcac17f84c70c32 0x8401183290c0e 0x4343bc800300ca 0x11340cd432b80ca) (w 0x882226c06506ee 0xcae032810b0656 0x14dc0f9806f0d2d 0x24412581a504b2))) (q (q (w 0x1d241fb869903fa 0x2341bd861b0136 0x1eec31e8109015e 0x22ac343810b00be) (w 0xb8407d406f8d1a 0x1a3a07dc1870822 0x1a54263c50b0962 0x18f403d80fb00de)) (q (w 0x1eec3a4810900be 0x1be19586830216 0xdd424e82790835 0x42074279867a) (w 0x16542cf83b9079a 0x131c34a833d04f2 0x186c04d80b3011a 0x17c23f8687021a)))) (q (q (q (w 0x1bc067822101b2 0x1a62037c32b0d06 0x96412481f3017e 0x1a4c34b81ad04ae) (w 0x12c434784a70a0a 0x186c13c87a50bba 0x1f0a05fc32b0d06 0x1d1413cc22b03e6)) (q (w 0x1a5c269877d0b1a 0x106c41286988837 0x16ac3d883c7079a 0x21c3bf441b8812) (w 0x1fcc084841b00be 0x1a3c349850501b2 0xc240c584b1094e 0xcac34181890bfe))) (q (q (w 0x1fca184c06f0d12 0x186c244847f0efe 0x1a240c581110837 0xd0c20d449d80de) (w 0x6242ff849d0612 0x1be03786890316 0x8843dd837b0211 0x17c110418988fe)) (q (w 0x2fc04d810d0212 0x1be03786870312 0x42c08480af0efd 0x1bc046818b0442) (w 0x62602f8578817f 0x1be037808d017e 0x1a0a05fc4ab0d21 0x142c347832b0962))))) (q (q (q (q (w 0x28a037c06f0d2a 0xa6e17d82fd0536 0x13841128421078d 0x94a112c50309c6) (w 0x7aa17dc4cb0a56 0xe2c04e83730aaa 0x89415580928613 0x1152049c0ef0696)) (q (w 0x1a8c30e86ad013a 0x5b424240ef8d42 0x6e423642258586 0x2014216432b8366) (w 0x35c11f8227119e 0x9540ea842c847f 0x45e39c81168687 0x1c0a20dc6710e05))) (q (q (w 0x11f2185c3c10616 0x6ac12c43c182d6 0x113c23a81348843 0xc6c0a1845d06ce) (w 0xd9e04e8372826b 0x22a43bc449d8712 0x111c20544c780ca 0x14cc15c83131092)) (q (w 0xbf2205c26704da 0xfba270c2ff05aa 0x1e4c04b84110176 0x21a205dc31d10d2) (w 0xe1c20244e3863a 0x9a419f83808a1f 0xe061c38726867f 0x94228ac42b0db5)))) (q (q (q (w 0x45a0dbc1b70412 0x9c419f41178cce 0x127e434849e867f 0x72a294c869110d) (w 0x1ee42c3458d9122 0x24e28680928b0f 0x102a184c1f90611 0x6a40b2440b84de)) (q (w 0xb6094802c82cb 0x59c24887610471 0xa0613582808473 0xb2049c1c90125) (w 0x814003402d8342 0x18c0a041a18412 0x7261c384be8283 0x8ee11e823b0ec9))) (q (q (w 0x10b209ec4370279 0x5fc2c0423d859e 0xd64147841c886f 0x25c3d084f70642) (w 0x67c4298256812f 0x3fe01880fe8643 0xe2437483d30c49 0xd661b68409080e)) (q (w 0x132220ec8370089 0x123c14f84cd02b6 0x59c00e415b88be 0x178e0ad89088b57) (w 0x1cb214cc299065d 0xf4c36b45e9894e 0x12c438f461d8d8e 0x10641e546498daa)))))) (q (q (q (q (q (w 0x15f42de44198792 0x11ec28a84848afb 0xef43c5821c8a2b 0xdd22dec33d0386) (w 0x1a521bac1ef0aaa 0x1ce4036455580ee 0x125c2a4406d86c2 0x125e19e858e86c3)) (q (w 0xeba32dc4a50e15 0x128c35446638006 0x13e42a2466d8d56 0x6e405344f98a1a) (w 0x216c41d83da814f 0x226a2a2c5d30ae6 0x3da2b9c0770492 0x17a436a40f783be))) (q (q (w 0x159c16683708bd3 0x16440ad42cd8f4a 0xddc012866282b7 0x2422012c0650336) (w 0x7122c8c48d1232 0xb0c0e341c58462 0x198e27683da8463 0x1fca261c05f0985)) (q (w 0x1dc233bc0d9102a 0x11962328467054e 0x86233dc01b1039 0x20c1d142198586) (w 0x1f241dc4083810e 0x10443e6840e8d2f 0xa94088800e8d8b 0x40a152c0af0166)))) (q (q (q (w 0x91400646db83ba 0x1d6c37f46df8482 0x10761c8841c8dd3 0x225c48a815d0925) (w 0x7fe0ff866704b2 0x10dc1b145358a6a 0xbdc239844e886f 0x113e22d827f10da)) (q (w 0x1f4222dc84504e6 0x116c1eb849f0882 0x1c7418e89030822 0x104414d81510966) (w 0x546389831d0ee2 0x21c441387fd0b69 0x116e290873087af 0x16d2385c0e50b69))) (q (q (w 0xd1238bc05f00b2 0x73603b81cd01ca 0x7360e681d50681 0x1c4c0e6821f0685) (w 0x215c21641cd920a 0xd0e0ee80f8843f 0x1dc40b781510429 0x1b4c31180bb063a)) (q (w 0x1dc25484b50e56 0x11b20a8c679039a 0xe540dd8491112e 0x1c94395871d037a) (w 0xd1625784a90966 0xc6c18c85fb0b0d 0x19fc246843b0992 0x1c94395871d0932))))) (q (q (q (q (w 0x19e425784a90966 0x115a1cac6d3039a 0x4ec148813d0afa 0x9c24e81ed083a) (w 0x15741c3809d03f2 0x16a43d285b30ade 0x962013c3d30a1e 0x4ee39582cf0656)) (q (w 0x3d4290845103cd 0x9c318813b03e6 0xe1c28785ad0e7e 0x1c7430885050e62) (w 0x12a425983450e56 0x19e41ca873307a6 0x1c1437b80770d2a 0x4ee369801702a2))) (q (q (w 0x1c7209ec4bb0b69 0x4ec37384b30a22 0x4ee33c84b50cf2 0x5462ef83dd1019) (w 0xf720f3c0d91155 0x63e1d083df031e 0xa4607380830211 0x17e441880610b6a)) (q (w 0x1e441581fb088e 0x2c436981cd0e26 0x1c920e6c0b90276 0x73633c81cd095e) (w 0x21ec24488630b69 0x1b4c0e686310276 0x3643b940b18162 0x73610a87708277)))) (q (q (q (w 0xeea10ac8f10821 0x11e4151432b855a 0x51c0a287ef05fe 0xa8e0318297050e) (w 0x2c423f866b0279 0xaae07282aa827b 0xd1605885b5010a 0x2c41a2805f0a5d)) (q (w 0x2c402f88e4868b 0x3943bc80b0872b 0xd140fa83950b6a 0x3a43dd80b0868b) (w 0x6b429a40e9868a 0xe5603280b0868b 0x1c720f6c1f903d9 0x2c401c84a50546))) (q (q (w 0xeec21185b48777 0xb0c43f43bb8162 0x1c5c0b6803906ee 0xeec01085b5016e) (w 0x112423143778162 0xf7e22282fc8777 0x20f21b3c38b06cd 0x6b4058438b8a82)) (q (w 0x16fc0808576888b 0x8ac10580f50436 0x1f7c3fe825704b2 0x19438b87130e0a) (w 0x662080c0b100a6 0x4d44568425003e 0x14f423683cd02a6 0x225c38984870922))))))) (q (q (q (q (q (q (w 0x116a00fc0b104b2 0x7c265858908a2 0x1c74222825903e6 0x7d425384b10e56) (w 0x17b42ba873f0da6 0x43200fc21b0ae2 0x194263837786ee 0xc7439584a30e4a)) (q (w 0x2c438986c50822 0x1c4c452444780ee 0x116e14d841288af 0x1c4c223839508ae) (w 0x8e405080c6888f 0x6fc015820f06d2 0x133418d889d08da 0xf34282853d090e))) (q (q (w 0x96444b80770e26 0x1c74222840f0162 0x129c25883850e56 0x111c36981f5003e) (w 0x7e10d85710bda 0xc0c18b806508b5 0x77401c84fd0066 0x6b40d2872b08da)) (q (w 0x95c12a881b033e 0x2c4389801f0456 0x3d428885be803f 0x1f7c20486230a0a) (w 0x4040cc402b8e0a 0x1c4c31186df02a6 0x111412c8257003e 0x12402785b50162)))) (q (q (q (w 0x1c7422282590056 0x129c25887810e56 0x2c410d857703ea 0x1caa015c6d3003e) (w 0x95c024c1ad094e 0x2c4369802b0456 0x24409e83768057 0x1c943958077072a)) (q (w 0x6ac395846d0946 0x2c40cf81ad034a 0x11b207ac02b0143 0x66412b824110ee) (w 0x2c401588f3072a 0x1444373402b81ea 0xf7c1808409070e 0x7d440b83950332))) (q (q (w 0x161a07ac7810162 0x3d424688cd0492 0x103a07ac4990e62 0x23340f083ef051e) (w 0x662080c4990e26 0x205c1ca831d07be 0x1c14058810103ea 0x86c2bb844501ea)) (q (w 0x8a2015c02b0e66 0x6b446e40f5919a 0x152a015c0b10056 0x1c72080c12902aa) (w 0x556015872b094a 0x57c0b5801f0d59 0xf5c373401f8162 0xeba0dfc13d0b9e))))) (q (q (q (q (w 0x20fa01fc2ff007e 0x190417e41e188b2 0x22d4242421b8332 0x6b439542399126) (w 0xbf605887250946 0x2c405080490da5 0x55414b85b48093 0x57c00b80cf01a6)) (q (w 0x1edc0b586ad02da 0x12405887790162 0x17bc38587b28143 0x133a0aac0b101d2) (w 0x33c3bc421b8436 0x554356802b06d3 0x205c25182970e56 0x1edc0af80a10e4a))) (q (q (w 0x28602480170162 0x4720aac44309dd 0x6fc3ef411d8ade 0xffc00b8405080e) (w 0xd241ae86e6837f 0x24d41e385b50672 0x6fc1e683d30dee 0x7d4318859b0b66)) (q (w 0x141439841bf8142 0x1ccc0df811d03f2 0x18c4024813702aa 0x1c74253872b03ea) (w 0x47605086d30962 0x22e40aac47502c9 0x1ff412c86df02ba 0x6542e885b504ae)))) (q (q (q (w 0x1240588713023a 0x1c74253872b03ea 0x1a5405086d30962 0xca4087411d80ee) (w 0x43e02480b1023a 0xac0af80d3096d 0x5c058810f019e 0x1b4c253872b0092)) (q (w 0x1e5c35640178142 0x7d4258871d002e 0x2c438980a10da6 0x200a00bc13d0092) (w 0x11240cd402b885e 0x195c190801f0942 0x5c38287330162 0x7c0328038803f))) (q (q (w 0x220a00fc0b10e56 0xac389879906da 0xe5400b87050a26 0x11c00f80b10546) (w 0xc6c0908154803f 0x11b412c84c108ba 0xac1b686230482 0x2c40d680170e0a)) (q (w 0x10fc23e402b803e 0x45c45740398996 0x124401c8194808f 0xd94196803302ce) (w 0x13dc208840f04da 0x7c0588713008e 0x6b401580170e0a 0x42200fc01f0162)))))) (q (q (q (q (q (w 0x5ec0ba80e901ca 0x6640ca85d10e2e 0xae0588257003e 0xac0a1824508d9) (w 0xae0588257112e 0x7e015801f05f9 0x11dc17b85f30539 0x13340318363091e)) (q (w 0x1c4c0d6821b0242 0xc7440b81e50162 0x5c38284b10da6 0x7c38e84a50e56) (w 0x3fc08540178aaa 0xae2868016803f 0x6b42b482e50979 0x212c10b403980ee))) (q (q (w 0x70c2b7855707c6 0x1262858016808f 0x28606a80d30235 0x2c61e783d10afd) (w 0x209c43887fd0c2d 0x95c323889a81cb 0x27434940e980ee 0x227410940ff8c5e)) (q (w 0xf8404b410f87e2 0x73204bc0bb03e2 0xfdc3d040bb863a 0x4760dc8262822f) (w 0x5a090c7b90451 0x140c00b413d89be 0x10c004809882cf 0x26649082e10066)))) (q (q (q (w 0x6060c181811241 0x76c08182e10065 0x68c3a9403383ba 0x68e27980168307) (w 0x5a0dfc4e9002d 0x139400b41cd89ce 0x7c6269835083b7 0x5a0fac4d306a5)) (q (w 0x134c28b42178696 0x8a6269882a8437 0x5a14bc36b002d 0x134c055429d89e2) (w 0xb8626989368157 0xac2172c4d307b1 0x22c00b42b189a6 0xbf626985228117))) (q (q (w 0xd3a1a4c4d30eed 0x134c126434b89a6 0xd3e269867e849b 0x146a1a8c4d30b39) (w 0x134c164435389a6 0x3be26980ee8593 0x1062049c093002d 0x71400b436b89a6)) (q (w 0x8e62698238838b 0x9ca00bc04b002d 0x145415c88850cb6 0x7fa025c1d10e6e) (w 0x4a43fc41ff835a 0xc02c83828573 0xdde257801286db 0x1a4a1c1c7af005d))))) (q (q (q (q (w 0x1eb21cac6910946 0x129c34e43af90e2 0x1eac12543cf8d56 0xabe1f982ae8497) (w 0xf4639d834704ad 0x69e0a181a70609 0x206c182c2030d25 0x4442ff82491286)) (q (w 0xf5c1fb868887af 0x19d418243d78c36 0xb3c10480b50496 0x17c2125c3d7119e) (w 0x9244678257009a 0x30c2b9404d8496 0x151c27e853103be 0x2d2061c249081e))) (q (q (w 0x1a2205ac61b0f3a 0x92c05a81110186 0x30e467804d0bfe 0x22b420788890a8d) (w 0x44405a43d78492 0x233c06183d70d12 0x1342ff824b0d1a 0x2d60d58304809b)) (q (w 0x30e34184a70d25 0x21ec11087b50c79 0x1982125c4bb0443 0xf5e3358305896a) (w 0x31a125c24b0d06 0x18f408680150002 0x5625d824b06f6 0x23c31e847f0609)))) (q (q (q (w 0x1a0c1eb80150d06 0x5600a808f0442 0xc0c18b83270185 0x4346840f0826) (w 0x1a3c0d382028187 0xf4444d8347094a 0x1a2408885ff0be2 0x31e00a861b0186)) (q (w 0x1a0c25a806f0025 0x31c34985650407 0x226c12c834702ba 0x4442ff85f107a2) (w 0x5430d80c30d12 0xc8a110c897018f 0x103c20983f100de 0x884097812b0d1a))) (q (q (w 0x2d2000c001018e 0x1a2408885ff116e 0x5430d82210002 0x103a000c0c70256) (w 0xc5c2f940158726 0x5600a830307ea 0x1be109814d114d 0x1f6205ac1ad01e9)) (q (w 0x31e277858b0c2a 0xa60d080290199 0x2e10282090015 0xb44066c2a310cd) (w 0x18b4310827f098e 0x128c253862b0026 0x53631784a50952 0x77c2c583770c59))))))))) (q (q (q (q (q (q (q (q (w 0x53433a81ad0fa6 0x924467825702ae 0x18320a6c62904e6 0x162c1bb87e50222) (w 0x226c4a181ad03be 0x92424c88cf04ae 0xfe41fd814d00ee 0x7cc46441df87ee)) (q (w 0x106c46781c30196 0x84e03486ab0dea 0x1d0c06587590c09 0x1a8a110c5990f02) (w 0x81c3e7424b8c02 0x15b411083890b7e 0x55c0f9824b03d6 0x7f440d825704aa))) (q (q (w 0x92410984a90026 0x1dc026809d00d2 0x5340ef804d8182 0xfdc1fc83ed07f6) (w 0x250c3428012829b 0x92440d882710e2 0xd3c38c41df8ffa 0x4c07484af0966)) (q (w 0x644068844a81d3 0x226c07481ad00ca 0xa9432640e980ee 0x3a20c8c579021a) (w 0x9240fd85070a22 0x95c1fb823f0322 0x233c1f687fd0492 0x1822074c14d03be)))) (q (q (q (w 0x81e37e86290222 0x14fc0188343003d 0x77c10380e901aa 0x5341fb87fd119e) (w 0x2bc1d2401f8492 0xcf434b80ca8063 0x536276858e81d3 0x125a0efc4b50c41)) (q (w 0x12d436386d506a6 0x16a4494802e840f 0x8862d087890f46 0xbac17783830629) (w 0x88619e8221076e 0x88211fc5590cc5 0xf34296427f87a6 0x7de0fb870685d7))) (q (q (w 0x65a177c4c710cd 0x6ac029804f0142 0x39c075863e809f 0x12c3b486ca860b) (w 0x9c413584270962 0x4c4400842b0852 0x4a18bc133025a 0x6b43658323896a)) (q (w 0xd0e388866709c6 0xab435283690b79 0x14541e086ef02be 0x1a3404688f508fa) (w 0x144436580130e1e 0x12a425180490a26 0x9bc2138317094e 0x12e4099812d0856))))) (q (q (q (q (w 0x23a208bc1170686 0x9ac213804b0966 0x4b4098880104e2 0xf4c377426f8266) (w 0x1b2c3d482b1041a 0x129c02485110e1e 0x109c388804b0946 0x45c37e827104d6)) (q (w 0x4cc098812d0cbe 0x20a4334404b8e2a 0x199c0d683770e1e 0x9bc28288d70096) (w 0x45e26d80128097 0x122096c4b30b25 0x4b4400851106d6 0x16c09281270246))) (q (q (w 0x4961df80870036 0x4b61b887a70a41 0x12cc3f482c30b4d 0x4ce09f87348263) (w 0x4fe02588990f3d 0x104c20883dd05e1 0x12c04380b70eda 0x8341bc8412841b)) (q (w 0x4fe03b813f0cf6 0x22ea106c3590dd9 0x16fc33d83710602 0xce404d808d016e) (w 0x9ae03b813f010e 0x9be13682b70699 0x4b42cd856f11a5 0x1bfc383837103f2)))) (q (q (q (w 0x9ac2df86890c4e 0xafc0fa804902ce 0x23409f83390136 0xb2a096c08700ee) (w 0x9bc030812d0fe6 0x1dc04380b70802 0xb2c02d82b2825b 0x4b61bf812c84d7)) (q (w 0x219c00980490261 0x21c15f82c303ea 0x4c609680a9014a 0x4b4054826f04d5) (w 0x1732135c131010e 0xb04433826f86ee 0x4b4052813104d6 0x494085412d810e))) (q (q (w 0x49606c812d0792 0xd3413480490519 0x21c1be802303ea 0x21c26a4131824a) (w 0x4b409888930026 0x4b40eb885f0092 0x16c0c342698262 0xd6c17f8055020a)) (q (w 0x9a40f8826d06be 0x21c09681250262 0x4962598012820b 0x122096c08710ce) (w 0x7c6437813183ea 0x7c4098807904dd 0x169c288811b010a 0x21c08f8867025a)))))) (q (q (q (q (q (w 0xf0c0fa412d8096 0x2cc04380490216 0x4b4030802305fe 0x4fc0b385be8263) (w 0xf520f8c0a50166 0x18943788111094a 0x42c06783bd0dda 0x7c41b885950b3e)) (q (w 0x18409f83390136 0x1dc082808d014a 0xab404380b303ea 0x4141e1810a820b) (w 0x8c33d82ff0262 0x4160eb812d00c2 0x12c11a823d044d 0x12c0fe8492825b))) (q (q (w 0x160424781ce8263 0x40c17382a0827f 0x9040ee89430066 0x1dc3f88267041e) (w 0x22e20f8c04b0a0e 0x5740dc82b9091e 0x8d61bb87d483eb 0x135c3b5826508be)) (q (w 0x7d40f882050c46 0x141c01582e503f6 0x12cc40c41f18096 0x91409f423d9002) (w 0xd0411e426984a6 0x144413481b3035a 0x12c0ad423d8a0e 0x1e0c11e415b8a66)))) (q (q (q (w 0x141c01582e503e2 0x3400382a883e3 0x126409c81d308c2 0x99c10d858d0396) (w 0x12c189807704da 0x6b40d98234800f 0xc4c16c84cd0273 0x13440d6823483a7)) (q (w 0x74c17b8441099e 0x1e1898007014e 0x59c32982f30395 0x12c18982670092) (w 0x12b43f14007800e 0x125431181cb8faa 0x132a0e9c50505ca 0x126c17d42358a56))) (q (q (w 0x72a11ec1b3048a 0x86c24c823d0fba 0x96211ec07703a6 0x4fa134c1b90572) (w 0x9a409c85810936 0x4fe12483608273 0x8f40b341398272 0x12209cc0070272)) (q (w 0x1e003813903a6 0x10ec3b281b30995 0x7d412c41398636 0xb54240886b0b02) (w 0x56c2f081390a52 0x4fc1338007091e 0x2b42c040078096 0xf9c14b40ad8256))))) (q (q (q (q (w 0x86c16a847b039a 0x2b40d686370a52 0x99c003824100ee 0x1a0a056c40b091e) (w 0x1a2434c868704fe 0x56e00981df040e 0x73613682bb0155 0x132c266843b053d)) (q (w 0x16fc0e6815b035a 0x102c05685050092 0x4fc03b808d091e 0x225a056c007059e) (w 0x1dc046815b035a 0x14142df8049027e 0x36416441cd859e 0x2ac16d82bd0102))) (q (q (w 0x1c120826d039a 0xd02040c049015a 0x9b442482db0db6 0x12c04080070482) (w 0x75c04881268157 0x9044a180ab050e 0x562040c081000e 0x119c1a081dd0066)) (q (w 0x250c05680810c6e 0x1c095812f0482 0x1e13381f1027e 0xcec29486370395) (w 0x176c0d981b907d6 0xb8c13382dd0542 0x16fc0ad40818096 0x110442481cb059e)))) (q (q (q (w 0x9b404085050092 0x132416b83eb07f6 0x176c0d981b9035a 0x99c16e82a1011a) (w 0x206025807705c6 0x11ec2f0843b110d 0xb7416b84c90102 0x12c133800705c6)) (q (w 0x12c13940079142 0x2ae02587d08103 0x222a056c04b07d1 0x12c44e412b8096) (w 0x56602588be827f 0xa3a006c04b0019 0x12c212415b8096 0x72e02587388367))) (q (q (w 0x11ba0e6c04b0f31 0x12c3c841d38096 0x7c6025827683bf 0x124a051c04b0145) (w 0x12c33e42078096 0x99e0258756847b 0xc0a134c04b09ad 0x12c0b0426b8096)) (q (w 0x5f6025817c82c3 0x36a105c04b0415 0x12c14d40db8096 0x9be025842c84db) (w 0x1daa138c04b0b89 0x12c03842738096 0x68602581a080e3 0x178a036c04b00d9))))))) (q (q (q (q (q (q (w 0x12c22d42778096 0xa3e0258874851b 0x54214bc04b0d89 0x12c03c41518096) (w 0xa6e025838a80f3 0x87a0c7c04b031d 0x12c1d0421f8096 0x25e0258096853f)) (q (w 0x43a07ac04b01e9 0x12c0f3410f8096 0xa8602588a683cf 0x2d2037c04b00dd) (w 0x12c00a40b58096 0xa60258028802b 0x1f92005c04b0015 0x2740f6404b835a))) (q (q (w 0x9642a7820683db 0x52a154c623112e 0x1dc24c85eb03c2 0x12c15487e483c3) (w 0x12c25187028097 0x232a025c0d70e02 0x1932025c04b0ef2 0x8dc0ff42b18976)) (q (w 0x7620ffc1ad04ae 0xdda0ecc25f04c2 0x7fc33242378316 0x1b020ffc46b046e) (w 0x1dc402542378a0a 0x16641b78385070e 0x70c36084dd0bae 0x144402486b50a0a)))) (q (q (q (w 0x1a6c12f826104b6 0xacc25686b28567 0x7fe23581ff06ee 0x6b442a82cf0261) (w 0x97c13088408263 0x1ae41c382368567 0xa2c04e861f01b6 0x166412f825b06de)) (q (w 0x8de02482b30bae 0x8de11b85110d69 0x12340ad82af05c1 0x16542e981d90d86) (w 0x97c12d838506de 0x1a6a0adc6b50d82 0x1ada11bc23700d2 0x103c1e68151076e))) (q (q (w 0x168c1b783870d72 0x5342eb861f0b32 0x56c11b86c303b2 0x141428886c10d6a) (w 0x1af412f825d04b6 0xca20adc04903fe 0x131c086857b035a 0x56c0f2836d00ca)) (q (w 0x76425886b283b3 0xef20ecc15b0d76 0x37612f825d01ba 0x1aec0ec84b30cc9) (w 0x12ac35e41d982b6 0x56e0ad86bb03b2 0x56c35f84a90cc9 0x1afc25286ba83b3))))) (q (q (q (q (w 0xacc02481e582b6 0x70415541ff8bae 0x175c0f2804909ba 0x128c35e825f04c2) (w 0x7fc34d815b0d7e 0x8ec17c423783b2 0x89416183250e9e 0x15ec02e81690432)) (q (w 0x13740e08223046e 0x1a6c0b58049028a 0x129c35e86b303fe 0x97c13085d70946) (w 0x7640f2815b0d7e 0xb0c11c819a828b 0x1760ec816d00ba 0x37404d80b3101d))) (q (q (w 0x18c14388310d6e 0x1742bd40638d7a 0x1afc25186bd00c6 0x16640f281d902b6) (w 0x1ada02ec1450b46 0x1ecc06780e7077a 0x97c12e880f0136 0x5142d1859903b2)) (q (w 0x17602e81e50a22 0x1afc02e84a70d65 0x1760f2804902b6 0x1a02031c1a90331) (w 0x18a02ec05d00ee 0x58426640638286 0x5160bd826881bb 0x160a0adc1290b55)))) (q (q (q (w 0x1ba437041618b22 0x5860b0827682d3 0xf341f0850f0e05 0x12c4024871a82d7) (w 0x131c3f041a98da2 0x85c07381a90746 0x2404287c68353 0x21c3e34005800a)) (q (w 0x7061a4872c810b 0x2141d184af0e45 0x1de2042c01301ce 0x8ca042c08501ce) (w 0x144c39b4005800a 0x824102855083b3 0x3fc28886e483cb 0x7620ffc0850e6e))) (q (q (w 0x7c0b541d9810a 0x2bc1e386e50696 0x1e042ee87c7010e 0x7e40f5856d0ace) (w 0x6a4073862f03fe 0x1cb434980050d56 0x21439b81d90a0a 0x1cf2002c0e70f7a)) (q (w 0xea413540858092 0x1242638736815f 0x8843684085810a 0x183c397893f07a6) (w 0x18bc37a8111009a 0x13633883ff0dca 0x1dc34980ff0425 0x144c07f416b8dca)))))) (q (q (q (q (q (w 0x4c3a4830b08aa 0xffc31784db0e6e 0x5ac39740ff8dca 0xddc259807f07a6) (w 0xffc32a84c70026 0x3fc17486e50ce2 0x12ec04280d3009a 0x13602e80050dea)) (q (w 0x1cb42b983490b1d 0xcf4317806f0122 0x204434980050dea 0x3fe04284bb01a6) (w 0x228c39783f7030d 0x18bc3728519029a 0x5ac282872c82d7 0x3fc39b810900f6))) (q (q (w 0x34c40886930012 0x1bd419e804d0e06 0x12ec04286e5000a 0x1d2449f8116809b) (w 0x1363fe80d3009a 0xa5a042c7ed037d 0x1612057c2a1015e 0x17403f40ff80ba)) (q (w 0x17602e80b080ff 0x24a058c0770c71 0x1dc44d409382ce 0xce0978032822f) (w 0xa7a0b5c12f0301 0x141c27c410f821e 0x6a61dd81828303 0x6fe20781df0825)))) (q (q (q (w 0x18aa0ecc7870329 0x2620efc60b0222 0x83c24c87eb02d6 0x55c12480770066) (w 0x17c23983368133 0x10c07c808b023e 0x105c199808b83ae 0x7540b184c5030a)) (q (w 0x1fc404881a303ba 0xfec00f81670ae6 0x233c12b81570132 0x7e1ff80770492) (w 0x188204cc04907cd 0x81a0b1c6d503f2 0x1444315416b912e 0x57410741a38962))) (q (q (w 0x6b412c8897099e 0x14c032860283ab 0x85e430886683ff 0x7fc30184c703ae) (w 0x188c44b80de8443 0x77c3078143035a 0x2e411084b1094e 0x8443341438222)) (q (w 0x88626381d7118e 0x1cc08380f31285 0x51c00c80210e6e 0x6611081ab00a6) (w 0x225c0a9820b041d 0x6ac00c802d04b2 0x2e40a1805300ee 0xb602982b48033))))) (q (q (q (q (w 0x183c25282a303bd 0x6b443380d710b2 0x66426381d70ef2 0xb408881ff0c06) (w 0x213a039c0b90032 0x17c28081350ffa 0x75444b8199040e 0x183c0c18505035a)) (q (w 0x12c4253860d03be 0x1dc03982e9095a 0x44405c8019005a 0x14e4403880a8033) (w 0x121c36b86d506a6 0x83c18d81bb0092 0x92428280770172 0x250c2dc88970456))) (q (q (w 0x84c07e4073837a 0x234338804901d2 0x26c05980cf0dea 0x231c49f85b70fe6) (w 0x1b4402681d700aa 0x12d405c83ff00e6 0x1ce03b80130952 0x15449f831f0ce5)) (q (w 0x1b34079c1bd1286 0x12cc25a80730e7a 0x6403b80010026 0x10c400f851c80e7) (w 0x234007838901d2 0x26c15280cf01a6 0x1fcc086810b0c0a 0x2e40eb80770222)))) (q (q (q (w 0x181417e849681fb 0x14dc3eb80830c26 0x23406f81090372 0x3c3fe809101a6) (w 0x188c02480fd00c2 0x77c03b800103ae 0x1cc30686030c1e 0xddc25a84a90966)) (q (w 0x2e408880190026 0x8ac11f824a801f 0x18cc28e86350c4a 0x1f5c04182571202) (w 0x42402481b90a6e 0x34c311808d001a 0x18bc31587fd0122 0x400783ff0c2e))) (q (q (w 0x12cc25481d700ee 0x8ac11f85c08033 0x32a039c2570756 0x1d043d48663081a) (w 0xf4c03981b90a0a 0x1e43ec864b0f1a 0x424096809b0c7e 0x124167862307fe)) (q (w 0x144401b84a90b6e 0x75c25d85a7023e 0x1d02041c0130966 0x6e42ea85050cc6) (w 0xf4c1dc80730b42 0x1f64325878d067a 0x33c06b80d90f1e 0xb3c02480370106)))))))) (q (q (q (q (q (q (q (w 0x16dc08f86230a22 0x400c84bb0b4e 0x12cc25481d700ee 0x12ec2e640198026) (w 0x75c00780190c5a 0x14142cb401986ee 0x124067851d01d2 0x189404d801f011a)) (q (w 0x19ec059862b0216 0x21ec0308677105a 0xffc00984b30032 0x18aa00cc077001e) (w 0x6b431784a50546 0x29401083291042 0x1de4086886701ae 0x75c00c8065098e))) (q (q (w 0x225c3e94019801e 0x18bc03181ad0c46 0x12c425380130c56 0x46a00fc621096a) (w 0x6640cb814702da 0xdc167823c806f 0xde0988737108e 0x12d429f822f0219)) (q (w 0xe3a039c8470026 0x7c0398131006e 0x191425385b6803f 0x16402f84bb006f) (w 0x4743f140738262 0x136c041c623059e 0x1ce0398013096a 0x83c26081550635)))) (q (q (q (w 0x141412c88970346 0x4c316862b035a 0x18bc25a84ad0962 0x7c03987c50c42) (w 0x6603b800f0032 0xbba059c27511dd 0x33206fc1d710f6 0xf4c29640cd898e)) (q (w 0xd24007874481fb 0x1cb4317870303f2 0x39c01b41078d26 0x1aac17683088223) (w 0x146405c86d1020e 0x41e3a3851e8173 0x2e425383530d3a 0x2e604e81f90a32))) (q (q (w 0x4b61a984a70381 0x1b5a0a1c8d10d8d 0x11a20aac72f094e 0x5b630e868b0962) (w 0x6540f9813703d1 0x874115815f04a6 0x70c2b6857710b6 0x60e07b857282bf)) (q (w 0x108400941a3919e 0x3c07280188377 0x7063fe83ae81cb 0x75c018882d0c99) (w 0x17c19141e98ffa 0x1ff406a864d0322 0x3940f486c90382 0xc433583228323))))) (q (q (q (q (w 0x7a436481910212 0x14441f3403181ca 0x1e5423240e5802a 0xe6c03680a30372) (w 0x1dc40d982150732 0x3940184191863a 0x6ce25687d481cb 0x191409381230906)) (q (w 0xb540c4811f0236 0xe64095828f05be 0x7f433580150ffa 0x4fc0c48036824f) (w 0x49c207841307e2 0x49e3fe80150cd6 0xc607280130062 0x1352072c1a1119d))) (q (q (w 0x1492095c0130a22 0x1f400682630412 0xd443d812a80fb 0x19a095c7730eea) (w 0x2a403e812b01ca 0x19e3b98775006a 0x6140c0407d8f3a 0x91c33a83f904ae)) (q (w 0xb1c03e80670252 0x19403940678062 0x19e018877500ce 0x15436e84f50025) (w 0x2a416380670cde 0x32202ac0310eea 0xc2033c25501e2 0x12ec0914073859e)))) (q (q (q (w 0x1f63b98775006a 0x1f403380f11025 0x2a412a82590eea 0x65409240678ee6) (w 0x191203ec11b049e 0x67c0d681d90366 0x95c25980130b26 0x52c08d85a700fa)) (q (w 0x7ec25d80770412 0x1dcc3ba80350a22 0xc402a807300ce 0x19e460826e80ab) (w 0x236403380d10fd1 0x2a44168773006a 0x14443ba805f0026 0x1cc02a813b03f6))) (q (q (w 0x55c13840318062 0xe3201ac1990336 0x10f42414055801e 0x6e00d888e80e7) (w 0x91412082930fa9 0x10416787d480fb 0x1d2020c07d036e 0x157a00dc8c70036)) (q (w 0x1b3a014c1b10052 0xa40e5801b094e 0x25439180f90206 0x6c412887d5037a) (w 0x6e020807d036e 0x6c102881f0fa9 0x13fa00dc07d036e 0x1f4020801b011e)))))) (q (q (q (q (q (w 0x6c007862c8037 0x16ec05940298032 0x71c04d82550486 0x2c3ea85c7007a) (w 0x21642e6810d0dc6 0x19443d85110642 0x1b3c0e88779098e 0x1834391830f094e)) (q (w 0x2e10888550036 0x47416386750fa9 0x21ec43185cc8037 0x1d609880128083) (w 0x1b8a020c04100d6 0x1dd413a809b06e6 0x173402d82d1021a 0x4c4009806b10f6))) (q (q (w 0x1bcc02285a90f4a 0x1ca425d80290082 0x2e00587e08083 0x2e005801b0081) (w 0x43200dc4c70025 0xeb2020c065020a 0x1fa4293801310f6 0x14141c086e280fb)) (q (w 0x1dc005807d0a22 0x20a4354400b8422 0x141c2e5400b8016 0x18b41c8872707fe) (w 0x6b40e8407d8016 0x99c1058252811f 0x8d43e140958112 0x740ba817b02fe)))) (q (q (q (w 0x74424c85eb012a 0xe9c03b8505011e 0x21f40af86a8803b 0xcfc3c084eb019e) (w 0x7c4204874507ca 0xac01c84cf0602 0x1c6425287230a4e 0x2c31681f9011e)) (q (w 0x7439380770d22 0x107a04ac02900fa 0x17943c084090602 0x149c04a84510a42) (w 0x1c9c0fc8029011e 0x1dc348800b0c5a 0x256288807d003a 0x21f42b781eb0d51))) (q (q (w 0x534275859b0e52 0x2740fc858f06ba 0x1dc348800b0c5a 0x3b402f88588153) (w 0xf1c3ae85cd028e 0x1b8c1d380a90672 0x743938049012a 0x72416685a88153)) (q (w 0x12405483cd080a 0x1c9c0fc807d0052 0x254371809d003a 0x1dc348800b0c5a) (w 0x40421b81708153 0x10cc3e540b386c6 0x19441808137117a 0x27405984cb099e))))) (q (q (q (q (w 0x17340a081ce8167 0x2cc03480930112 0x12c439186cf0436 0x2a438c808f094a) (w 0x1f401480950dc6 0x18b400e8727074e 0x7603b86910016 0x1f60d680690551)) (q (w 0x1ca401c84510839 0x1bcc28c81f900fa 0x18b400e84a70e46 0xa403b86910016) (w 0x17dc1a282a880fb 0x129c39181ad00fa 0x16ec296816680fb 0x7437980290932))) (q (q (w 0x1a44005862d013a 0x1f02044c72700ee 0x18644498401007a 0x14140e8408f84ea) (w 0x22637187270112 0x53c02e84350229 0x143c29082950022 0x16a42ee80bd03da)) (q (w 0x166c3d2855d0ade 0x7e404e8367117a 0xa43868089011e 0x1b8c00e86f30316) (w 0x1dc348800b0c5a 0x1f0a008c07d0d9e 0x52c01c81530492 0xa14141864103c2)))) (q (q (q (w 0x6b40cc8197007e 0x14440e8403980ee 0x7400580650072 0x149a00ec6cf0022) (w 0x4400e82e90a22 0xe4428387268023 0x4400585cb0c5a 0x14143f4401187fe)) (q (w 0x1f5200ec0110026 0x1f843f48623092a 0x7400880130ae6 0x1243f440398016) (w 0x9ea01fc56703d6 0xd5c0a780ff0b86 0x202c290829505a6 0x177405e8409080a))) (q (q (w 0xe440fc855b0b52 0x4c014870d007e 0x7439381f90022 0x1dc348800b0c5a) (w 0x71427684be807f 0x1a406b87290b76 0x1dc34881f90052 0x18b400e87270722)) (q (w 0x7635480390016 0x89c0b9886300d5 0xfc354801d01c6 0x90409780110026) (w 0x2234035401d8072 0x1ff408480d50b9a 0x7404d809d0dc6 0x1dc00880130d22))))))) (q (q (q (q (w 0x4a005c00b0c5a 0x10e4017401183aa 0xf4c19e84ed00fe 0x1142d487f70f4a) (w 0x1a8407e86b0803b 0x1dc0cf815a805f 0x1a7c13f86b08073 0xfe06086a10d3a)) (q (w 0x14f202ec1af01b9 0x1b52034c50f0ede 0x196203ec5430a1e 0x1f439640898806) (w 0x2fc347407d8a1e 0x15240ed885c811f 0xe741e2848d107a 0x38406e80ad027e))) (q (q (w 0x24e246829d119a 0x20e43ec817901e9 0x1f9c419409590ba 0x11418340a9891a) (w 0x12c00940458812 0x1b2425387028097 0x2ce43986d4815b 0x136437d84ed0df1)) (q (w 0x1bec276884c817b 0x7ba05fc6f90c4a 0x27a064c21d031a 0x95204fc31d01b6) (w 0x151439740d183ba 0x1c0c06583d30b2a 0xcc2065c3cd10a2 0x1f9206ac411115a)))) (q (q (q (w 0x41a014c3770052 0x1b541a981630166 0x2ce04b818f02a2 0xbfa005c00b0e01) (w 0x16a413a87890656 0x35e1e9831511de 0x12fa06ec2490169 0x2a2070c1b504f2)) (q (w 0x2d402e829b027a 0x176246829d035a 0x1dc03781d50249 0x6f410a406f863a) (w 0x9a425040a9865a 0x2d646282cf10aa 0x10441d882a7093d 0x6440df818f012e))) (q (q (w 0x27a04bc31d02a2 0x1d8a00ac10f002a 0x1044044828d05ea 0x22618e81910ee2) (w 0x6ec44b815302f9 0x15c0d581990622 0x29443340578316 0xe7c263889306aa)) (q (w 0x20c204fc2e90026 0x21ec416806106aa 0x62c03c8291023e 0xed403b82bf013e) (w 0x7990c6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12214255649),(2,131956093378672),(3,16175005901),(5,15705309290),(6,98967590600851),(7,6509830169),(8,9150670542431558238254),(9,1425454),(10,1085496168158019791),(11,1139540460714762354),(12,9664471073),(13,13892739118),(14,170161290366645055612344402610657182367776),(15,13825589272),(18,70730646931628243549544618),(19,11419330889195640156312102913899290736802249515025),(20,128657894260769),(21,1761394),(22,11745411217),(23,41875103893066900871162440650368221206),(24,1761313),(25,990906829403234448),(26,833264898855452814),(27,1080977170065604742),(28,129208052736173),(31,41875712459469587563888729095205036090),(32,14161666223),(34,871582331249792817666055667744),(35,1072109273214080734491128037431),(36,1892466),(37,128657893621806),(38,16107331696),(39,127005338329233),(40,96768768565387),(42,1008919569383039001),(43,129206509232273),(46,626470506330012841877102256242),(49,1085494515534733454),(51,102266662404267),(52,309521583812322030925807845408),(53,15705161775),(54,1085495068377948360),(55,1085491219147194471),(56,139104932864207),(57,71335294376443485124878506),(58,16174489646),(59,183),(60,129207314800826),(62,871584749913088770774127009824),(63,156547503123621811077211596800599508926496),(64,14228750536),(65,132504976826446),(66,559612373299330689999435923570),(68,8892384612299747049679),(69,12254373960559955087875172556066847569956888214171530671816818),(70,14362787926),(71,128658296979510),(72,12147908752),(73,5132046387855280674658694383124594),(74,9335137998015013798062),(75,1085496168158027983),(76,13825359919),(80,11476885638),(81,121510599155912),(83,132506654998697),(84,16175079569),(85,8301989710653403234502),(86,131956429406304),(87,15101190297),(88,12483715218),(89,40047557457461413426922282636489973782),(90,9298240006264544657561),(92,2810220603309665135683127230974714937984081945),(93,132506252337328),(94,916151800548384033570558787634),(95,41875712444594356163494252680841715734),(96,1753174),(97,15100985398),(98,12765664862997775466522),(99,626471413245788028474882375852),(100,777520038599202472565867233302),(101,22655951772981378849736640055703958948436106231830),(102,1058472919918043274),(104,12617949333),(106,8855450586256848289936),(107,34396654802612746378760717693175939094),(109,16175079577),(110,139104396075183),(111,13892968601),(112,40046543104222813821102382107488616480),(116,34760011924706101771321366),(119,37222805907830878543908830464879026208),(121,16174932113),(123,139102986379445),(125,8302025709759648366730),(135,16712081633),(136,8855423556959079579782),(137,80273610948643),(139,136352059785368),(140,91819019944070),(141,94018043199622),(142,16174620825),(144,1139543212648104124),(146,1425511),(147,15101255855),(150,9298276037812422615155),(152,16174669977),(153,9298276029016866521177),(154,8892371083905390207145),(156,1085497268072374452),(158,16443531378),(159,132506252378321),(161,131956026753114),(162,103915929821352),(164,819750800968704134),(166,37783396492984790827851801),(168,132506252435609),(170,138554572914812),(172,123709622419609),(176,9335137998015014060238),(177,9150512885651294593079),(178,72846304045474638944657577),(179,2039922),(180,8486511197880870289497),(181,96768768704680),(182,9298194960924501876829),(183,102266259734699),(187,129206576603275),(190,810744151738220686),(193,1139547059932045464),(195,8117486211428514922634),(196,14429839495),(200,132506252402895),(201,1117015867454570648),(206,9335137971074227364009),(209,139104865714328),(211,127005338443921),(212,1085496718316134573),(221,12349218862),(230,139103322103961),(232,16108044518),(233,98967926202503),(235,1695883),(239,8486186900221437157409),(241,16443211957),(242,1080965626938466416),(243,1843419),(245,11437499272096421175318),(250,1135039611007344809),(251,9298276029017134923869),(254,1433773),(256,1085493966248730794),(257,13825916982),(259,810744701695393960),(261,1121498023853416620),(262,7140032169973077184319979982028832),(266,132506252345520),(267,7637740268269564182666),(268,1062978718568669323),(269,1117019165787865203),(271,16711647403),(276,15436898419),(278,13651113095329869389874),(280,1058459725174530187),(286,98967926202510),(287,2535600816705977789725482202652727),(293,8264979098125117898785),(294,1139547060938580083),(306,132502896591014),(309,15101305032),(310,995414828620832910),(313,98967590600871),(318,8671005660219488985293),(320,123708951306375),(332,8265082710607389057168),(337,1058472919918043271),(340,1085496165540429999),(344,1008890438432637024),(355,16980025497),(360,13893157003),(373,547204257560530228344279793686),(386,986390583378493498),(389,1080987069696835665),(390,127008626122806),(400,11745468558),(404,96768768532615),(410,1008923428546789520),(416,1507509),(420,9298239943588489093232),(423,626472622171607639805522198643),(424,1139547060267548787),(425,9298276019114752237646),(437,8080637785666051260531),(438,1058472368484507787),(442,26297162157928486757777430),(443,1425515),(455,16108044494),(458,131957100298294),(459,9150670557278186627245),(463,82469412519982),(467,14698274955),(472,9150598488137800417432),(473,788210208669253766),(487,131955221282874),(493,111829918476942290041921591),(499,15436726319),(529,129204361674891),(536,127007553347719),(550,7637848362908904669318),(551,72846451641941928290361510),(553,1228939),(554,284755528844462396549617623062),(568,11745280135),(575,11745304711),(580,14698094739),(581,8486322025257252348046),(587,36574286205931623916429337),(588,16980582641),(605,1253523),(609,127005405601927),(611,13892968595),(621,16107814959),(624,113813212414094),(637,8486335539904828006570),(644,131956831862838),(659,15705358542),(678,8671005660219421343883),(681,111829881506892948957519927),(683,3547451),(688,990912324880752787),(689,1058470171944280203),(693,123708951339183),(695,3547447),(709,1139544862318485692),(716,3514711),(721,3514715),(723,1035908187906162790),(727,16175145129),(728,16175169705),(731,1080944184179867760),(735,1117015867252736089),(736,1116972981198831736),(740,7896134288640320413774),(751,132506252288153),(756,136355549659256),(762,1908905),(765,139103456174248),(766,10268844167),(771,936862533691826311),(782,9298140911124588765262),(785,1974445),(795,2039989),(799,837749804301860922),(802,927821796849270862),(804,136354878570616),(805,981864992377716826),(806,1008886590141939808),(821,1433739),(822,131957100331066),(824,8855401009271242760281),(826,16980517037),(827,1794183),(829,114363102060679),(837,138553901826172),(847,9150593984536695742522),(851,126457663143994),(876,1139543212648358057),(885,131956831895610),(923,16108011726),(926,16108011694),(933,990908476590063756),(934,1414234198319259698),(936,16174940329),(943,16108044335),(946,124806650757288),(947,1139543212648366288),(952,132506252411087),(956,13892968602),(960,3514721),(966,1134987379708313724),(973,138554573168849),(989,11745312907),(994,83572481204248),(1005,16108011567),(1013,1080987070167130256),(1014,1103485275215413400),(1019,3383667),(1022,1761427),(1023,123709353853068),(1024,1035926881885814886),(1025,7651246166),(1028,14698602643),(1037,12617900177),(1044,187),(1046,13892763783),(1047,129207784136843),(1049,72846488503903778604712080),(1050,129207784128651),(1057,126458871267424),(1064,9150666047630171045977),(1066,11745435801),(1068,8633913992245169840270),(1073,14698537099),(1075,932341339932147846),(1085,13892788359),(1087,1040449725315760270),(1094,14430101639),(1099,1482928),(1105,1117016417008984216),(1112,1135030266232520905),(1113,126458468614234),(1116,132506990739625),(1121,16711540905),(1123,13892763793),(1127,2072760),(1133,131957100593242),(1137,16174686254),(1153,15101239504),(1176,1139543212648169617),(1178,129207382007947),(1183,13892796561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404417 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x194263821710b1 0x1ff42d3409f8ef2 0x774270808a81c7 0x3743f681a3002e) (w 0x74c01188cf0492 0x2c41d9847f0652 0x131c01c836d021a 0x59c024807700ca)) (q (w 0x21ec0eb82b0802f 0xec04f408b8c4e 0x1702012c779004a 0xdb443340dd8912) (w 0xc7c49840e5898e 0x31c2fa85fa81db 0x5c04a813d0b16 0x3d61bb800a81e3))) (q (q (w 0x218c03c80fd813e 0x225c0ce820681ff 0x12641a781ad04b2 0x40e1c3807e8203) (w 0x86a00ec3870039 0x22342458249043e 0x1cf403280e5021a 0x1134118410580ee)) (q (w 0x1de406682a30076 0x3dc0f281168077 0x1fc1e688cf0492 0x1c0c42886550dea) (w 0x93401d80130952 0x10bc28885050182 0x11ac1748077020a 0x1cf402b8016819b)))) (q (q (q (w 0x5e07f80cd0092 0x1d9c12183190241 0x404114843b0272 0x3b40788107891a) (w 0x2da00bc0170cea 0x43411e887f058e 0x164028803d004a 0xddc00180090f76)) (q (w 0x1dc00b800b01fa 0xcc1a0400381fe 0x1fac270823d07fa 0x43430380230652) (w 0x1cf4032805701ca 0x1e6c10c401780ee 0x131c151886702ee 0x223416885b68067))) (q (q (w 0x75c2db403d8506 0x30403f867110f6 0x195437a83d3007a 0x12a402687030e5e) (w 0x11ac17480330026 0x5c0248017085e 0x6b4194810c807b 0x14603b806501ca)) (q (w 0x16644681d701c5 0x2de43d84bb0b4d 0x164060807f02d2 0xf4c32782e903ae) (w 0x182a02cc6f10dfe 0x12ec49f862b004e 0xba40eb85a701a6 0xc0406780d6804f))))) (q (q (q (q (w 0x18433d809b0216 0x1c7c1c38027105a 0x1bc402c81671006 0x4c25987210dfe) (w 0xf425c846b00a2 0xc84031816a804f 0x61a02cc065035a 0x4240c9807b000e)) (q (w 0x1e3406984bb127e 0x4cc03f83cd03ae 0x1bec32e846b05d2 0x18e288842f0a0a) (w 0x170432581130039 0x61c17580be803b 0x26c03d8007005e 0x24fc08481930b7e))) (q (q (w 0x75c00e80d30976 0x18c060846b05d2 0x1e28880c101fe 0x7619e814d0115) (w 0x1c37687090e0e 0x12428880c10a0a 0x3fc001803d004e 0x15bc2ab80c8800f)) (q (w 0x16cc062820c805f 0x3bc0e1802f0b4a 0xbfc18080cf055a 0x19ec060809b0216) (w 0x21ec41680610046 0x1640098007111a 0x3fc01e80270092 0x75c07e40038006)))) (q (q (q (w 0x1dc28440038006 0x124066803c800f 0x1e03b8395000e 0x1c013c0510249) (w 0x1dc04780770d1e 0x41a017c00301fe 0xc3403f403d8cea 0x11ac01e869907a6)) (q (w 0x1a1c344863b05d2 0x30421780ff000e 0xbc03b80030a22 0x1c017805901ea) (w 0xbc024800301fe 0x191424485c88007 0xed41cf85c9014a 0xbe0018736800f))) (q (q (w 0x46a01ec6750201 0x6b412c84fb0cee 0x4a031c0770ac6 0x2024031807b87ce) (w 0x82c12c40638452 0x1ec045c039035a 0xbc03b80630436 0x1ff408d40638006)) (q (w 0x19c097816e80f7 0x23e417883480cf 0x62412c807b09f5 0xf9c009836d035a) (w 0x8ac11f407b80ee 0x6b404582570c92 0x1a2c459816d0026 0x8a40b086a707ce)))))) (q (q (q (q (q (w 0xbc421807b0182 0xc12017c00300c6 0x442031c10908e2 0x4c084845308e2) (w 0x3401b407b89b6 0x108c12181a503a6 0x7cc09b825504b2 0x4c0e181eb03de)) (q (w 0x129c428400d89b6 0xf1a003c4db000e 0x102419c830b009e 0xf3449a800706e2) (w 0x15b42cc878100fa 0x4c03d809b001a 0x93406083cf09b6 0xc01785050a22))) (q (q (w 0x143e2810a801b 0xda002c48901ce 0x17a405c80050cee 0x14441d380c1000e) (w 0x1dc00684db0026 0x2b401785050006 0x78c2c540058006 0x1b6401e85fb0eca)) (q (w 0x1d3412b40078cea 0x372006c1ad04ca 0xdaa01ec5bf070e 0x2600480eb058a) (w 0xca431f83050ac1 0x3840d68063079a 0x1a7c25a84ed0026 0x13e34e86b10d5e)))) (q (q (q (w 0x46425a82650025 0x4a031c6450236 0x58c09b84b5001a 0x15bc2ab81eb03de) (w 0xf1c1e684050b66 0x39c084809b010e 0xc01e80630912 0x13c33b81c30182)) (q (w 0x144428280030012 0x360178005000e 0x7d409a81a70531 0x96444b8207014e) (w 0x12d400981a9035a 0x14003800d0d92 0x45a002c02f0006 0x233c12484bb01ee))) (q (q (w 0x1b541c3807f079a 0x3602684a70c86 0x26c1858455003d 0x51c02f8471005a) (w 0x136c0098143006e 0x23c2248422803f 0x136c009800d003e 0x304217846b0286)) (q (w 0x3605685110a0a 0x1cba00fc511005d 0x7dc1c38045094e 0xf6a01ec07d0c3a) (w 0x16a43fb8143025a 0x7c060803f007a 0xc0178005001a 0xc056802f0a0a))))) (q (q (q (q (w 0x70c2a980bc801b 0x1163358012807b 0x40a026c1ad0985 0x190c36386d50c3a) (w 0x594098820e809f 0x11c2ec803d082a 0x225c12b81f30456 0x12d400981ad04b2)) (q (w 0x7c060803f009e 0x10bc235800300ee 0xbc0068007000a 0x125c3fe80c0803f) (w 0x4c433586270c9a 0x13b425a8013009a 0x1bb436487090e0e 0x340038505003e))) (q (q (w 0x160178003000a 0x360028003071d 0x95a00fc0770401 0x6b400f8897028a) (w 0xddc0d682a8805f 0x1600680050016 0x4f40dc85fb0b15 0x3602e8093012a)) (q (w 0x4f42c585b10bf5 0x36246800d02c2 0x1400180490e6d 0x1d2c1e68068807b) (w 0x2840218335090e 0x8ac016805f1172 0x1d440a9803502ba 0x225c12b811d03ea)))) (q (q (q (w 0x6b400f802f04b2 0x4c060836d0072 0xac421868b0c92 0xf4024800d0132) (w 0x14001807702ce 0xac02485268057 0x80a002c003000a 0xe002800300ee)) (q (w 0x60a002c2c706a1 0x14015c8cf07ee 0x20412087fe800b 0x20b419481d30086) (w 0xe41b6856b0502 0xf603b805701ca 0x1ba01fc1ab0025 0x6443b8827d02b2))) (q (q (w 0x2442d3404f863a 0x6e402780611002 0x188c0bb841104da 0x2a418e87710176) (w 0x2841b280fa809f 0x664135805f081e 0x964193813f02a6 0x7c017836d042a)) (q (w 0x15e0548077035a 0xaa02ec0970111 0x2bc317402b839a 0x1cb41a486f5092e) (w 0xac01980130952 0x12403c85110182 0x1860c581488057 0x4a02fc05f0025))))))) (q (q (q (q (q (q (w 0x14c00940698336 0x196032801280a7 0x4a037c47f0025 0xca4009407b847a) (w 0x1fe0fe801280fb 0x4a040c18b0129 0x206c0094089872e 0x2460be8012811f)) (q (w 0x4a049c8550025 0x4d400940958ef2 0x29619080128133 0x31a023c0470025) (w 0x69c00940a98316 0x2e61b68012815f 0x4a05dc2a90025 0xd400940bd90b2))) (q (q (w 0xe601c8012806b 0x4a05fc1270025 0x37c00940418082 0x16602c8012818b) (w 0x19a014c18b0051 0x7c00940678316 0xb60168012803f 0x4a04fc09f0025)) (q (w 0x2d400940c781ca 0x22e0458012816b 0x4a012c0250025 0xec009405180a2) (w 0xce01980128077 0x4a026c04d0025 0xe9c009402f805e 0xf601e80128193)))) (q (q (q (w 0x4a066c8c30025 0xc4060401380ae 0xd0410d808480af 0x90401880770162) (w 0x1a403d82ff08f2 0x21ec010807d0046 0x6c02080c7021a 0x6e001807700ca)) (q (w 0x6a010c05b0a99 0x904048401b8fb6 0x14c04781bb02a6 0x1cda011c039005a) (w 0x16bc2fd401b8036 0x20409e858b0152 0x19d410d800d00a2 0x6c001803100ee))) (q (q (w 0x9e013801a801b 0x9c37f80b703bd 0xc018802101e6 0x21c08d40218036) (w 0x19dc23b81090796 0x7d4016883301b2 0x7c017825902a6 0xf9c03b88e30172)) (q (w 0x9e010800d0036 0x8e01083e70045 0xcd405088b10e95 0x44021805f065e) (w 0x24c0a981f5006a 0x7c0178259112e 0x1dc47180890172 0x6c013802307ce))))) (q (q (q (q (w 0x242006c021001a 0x19401c80cd0c6e 0x126408281668023 0x3424c8737001a) (w 0x1e404587368037 0x7e03c83e7001a 0x3404580110e6d 0x6c0798016801b)) (q (w 0x6437f4011803e 0x3400180110966 0x27a006c00d07ce 0x2ea008c02510c6) (w 0x44293401791c6 0x2c257800d00ee 0x294139400b801a 0xfc029802d112e))) (q (q (w 0x11431f400d815e 0x46125806f0976 0x1dc003803b0159 0x2c00680190092) (w 0x179c28f401b8006 0x7cc11585bf008e 0x18c12c82570912 0x32405688e3009a)) (q (w 0x13b4008803100f2 0x1c1c024801b0e12 0xc005800d0032 0x31403a80368023) (w 0x189c02284bb00de 0x13b400886ed092e 0x64383801b0e12 0x2c006804900ae)))) (q (q (q (w 0x4600585050006 0x44025800d0031 0x18a008c0030016 0x188400c84890bfa) (w 0x12d402a84db0d92 0xc01880790012 0x2600580490022 0x33c04d80cb01d1)) (q (w 0x214400c893f118e 0x136c37a86ab0e06 0x2400180570062 0x44254800b0092) (w 0x3cc04186208037 0x1b22007c019001e 0x1c1c3768709003a 0xc0038057001e))) (q (q (w 0x2425a801b0016 0x2600580490022 0xa400485050015 0xa004c0030022) (w 0x603b80090002 0x1c4019400381b6 0x19b41e784a90056 0x2600086eb0d56)) (q (w 0xf2002c0050001 0x439b81d10fb6 0x12428280048017 0x136c05f40058016) (w 0x136c03f80b4801f 0x3e406881168023 0xee429d80cf0456 0x228c06a8043079a)))))) (q (q (q (q (w 0x17b403f80450022 0xcf42eb87f70b46 0x34007808d045a 0x136c0aa812d0286) (w 0x403b802b03ce 0x240e180050016 0x9d419e8374800b 0x23404d813711b6)) (q (w 0x43405e80eb05a2 0x19404a809f0a22 0x70c002875f071e 0x16005800900ee) (w 0x12004c0490015 0x1600580090a0a 0x4009804f07cd 0x123c0394009800a))) (q (q (w 0x56403680a30156 0x240c20887710bbe 0x113c1d8400b863a 0x29c03380610016) (w 0x144418e80590862 0x262005c00100ee 0xc10785110512 0x96444b8215064e)) (q (w 0x403b88e3009a 0x27405940038016 0x5442888621011a 0x125c310400d80ee) (w 0x1b1c2888083011a 0x1a7436a8353001a 0x1c0058003096a 0x400280770012)))) (q (q (w 0x1e02e85268007 0x1400180970029 0x1ac00b400b8002 0xe00280030016) (w 0x2600180490011 0xc0048049000d 0x1408780050002 0x1dc00080c30002)) (w 0x1052 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h59 h78 h79 h96 h97 h111 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have good : Claims4 f s2404417 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1426 96),Z2448,Z3902⟩,⟨(R u65 Z441 65),Z1779,(R (R Z2750 u119 119) u125 125),Z4036⟩,⟨(R u78 Z722 78),Z2011,Z3017,Z4136⟩,⟨(R u82 Z1113 82),(R u123 Z2216 123),Z3633,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1481,(R u34 (R u18 Z2551 18) 34),Z3928⟩,⟨(R u79 Z539 79),(R u98 Z1836 98),Z2805,Z4055⟩,⟨(R u18 (R Z900 u2 2) 18),Z2051,(R (R Z3096 u59 59) u64 64),Z4157⟩,⟨Z1211,Z2261,Z3737,Z1211⟩⟩,⟨⟨(R u78 Z287 78),(R u96 (R u78 Z1538 78) 96),(R u123 Z2628 123),Z3991⟩,⟨Z600,Z1893,Z2897,Z4099⟩,⟨Z949,Z2096,Z3223,Z949⟩,⟨Z1235,Z2309,Z3795,Z1235⟩⟩,⟨⟨(R u79 Z344 79),(R u34 (R u1 Z1669 1) 34),Z2691,Z4017⟩,⟨(R u78 Z653 78),(R u98 Z1944 98),(R u123 Z2941 123),Z4118⟩,⟨Z1025,(R u98 Z2154 98),Z3496,Z1025⟩,⟨(R u82 Z1331 82),Z2358,Z3860,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1437 96),(R (R Z2460 u47 47) u64 64),Z3911⟩,⟨(R u65 Z449 65),(R Z1794 u97 97),Z2761,Z4041⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2020,(R u127 (R u123 Z3051 123) 127),Z4140⟩,⟨(R u82 Z1120 82),Z2230,Z3644,(R u82 Z1120 82)⟩⟩,⟨⟨Z172,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨(R u79 Z545 79),(R u98 Z1840 98),(R u63 (R u55 Z2815 55) 63),Z4060⟩,⟨(R u82 Z906 82),Z2055,(R u123 Z3105 123),Z4161⟩,⟨Z1215,Z2267,Z3758,Z1215⟩⟩,⟨⟨Z329,(R u96 (R u78 Z1542 78) 96),(R u123 Z2635 123),Z3996⟩,⟨(R Z614 u80 80),(R Z1901 u97 97),(R (R Z2906 u119 119) u128 128),Z4105⟩,⟨Z964,Z2103,(R (R Z3227 u125 125) u128 128),Z964⟩,⟨Z1280,(R (R Z2326 u111 111) u125 125),Z3816,Z1280⟩⟩,⟨⟨Z385,(R u98 Z1736 98),Z2699,Z4023⟩,⟨(R u79 Z658 79),Z1958,(R Z2963 u125 125),Z4122⟩,⟨Z1063,(R u98 Z2161 98),Z3574,Z1063⟩,⟨(R (R Z1363 u31 31) u59 59),Z2363,Z3866,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1447,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3915⟩,⟨(R u78 Z491 78),(R u34 Z1802 34),Z2783,Z4045⟩,⟨Z795,Z2039,(R u127 (R u123 Z3061 123) 127),Z4146⟩,⟨Z1158,Z2242,Z3683,Z1158⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1527 96),(R u55 Z2595 55),Z3937⟩,⟨(R u79 Z555 79),Z1866,(R u63 (R u55 Z2823 55) 63),Z4064⟩,⟨(R u82 Z912 82),Z2060,Z3113,Z4165⟩,⟨(R u96 Z1222 96),Z2273,Z3763,(R u96 Z1222 96)⟩⟩,⟨⟨Z333,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2647,Z4006⟩,⟨Z638,(R u34 Z1911 34),(R Z2911 u128 128),Z4110⟩,⟨(R u82 Z997 82),(R Z2115 u97 97),Z3328,(R u82 Z997 82)⟩,⟨Z1288,Z2331,Z3833,Z1288⟩⟩,⟨⟨Z398,(R u98 Z1742 98),(R u55 Z2713 55),Z4027⟩,⟨(R u78 Z703 78),(R Z1980 u47 47),Z2997,Z4127⟩,⟨Z1071,(R (R Z2193 u47 47) u59 59),Z3589,Z1071⟩,⟨(R Z1388 u95 95),(R u78 Z2368 78),Z3875,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1470 u31 31) u61 61),Z2525,Z3922⟩,⟨(R Z509 u66 66),(R u98 Z1826 98),Z2794,Z4049⟩,⟨(R u82 (R u65 Z859 65) 82),Z2043,Z3071,Z4153⟩,⟨(R (R Z1180 u95 95) u119 119),Z2254,Z3722,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u78 Z1532 78),(R u55 Z2606 55),Z3982⟩,⟨Z565,Z1881,Z2859,Z4085⟩,⟨Z922,Z2064,(R (R Z3199 u61 61) u64 64),Z922⟩,⟨(R u96 Z1226 96),(R (R Z2299 u47 47) u61 61),Z3773,(R u96 Z1226 96)⟩⟩,⟨⟨(R u79 Z340 79),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2678,Z4012⟩,⟨(R u79 (R u78 Z648 78) 79),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),Z4114⟩,⟨(R u82 Z1008 82),(R u98 Z2145 98),Z3341,(R u82 Z1008 82)⟩,⟨(R u82 Z1323 82),Z2341,Z3841,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1763,Z2745,Z4031⟩,⟨(R (R u78 Z718 78) u80 80),(R Z2006 u111 111),Z3012,Z4131⟩,⟨(R u82 Z1103 82),Z2200,Z3596,(R u82 Z1103 82)⟩,⟨Z1404,(R u78 Z2374 78),Z3881,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1427 96),(R (R Z2456 u47 47) u64 64),Z3906⟩,⟨(R u65 Z443 65),Z1789,(R Z2751 u125 125),Z4038⟩,⟨(R (R u78 Z723 78) u80 80),Z2013,(R u127 (R u123 Z3045 123) 127),Z4137⟩,⟨(R u82 Z1114 82),(R Z2218 u111 111),Z3635,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3929⟩,⟨Z542,(R u98 Z1837 98),(R u63 (R u55 Z2808 55) 63),Z4056⟩,⟨(R u82 Z901 82),Z2052,(R u123 Z3099 123),Z4158⟩,⟨Z1212,Z2262,Z3739,Z1212⟩⟩,⟨⟨(R Z296 u66 66),(R u96 Z1539 96),(R u123 Z2629 123),Z3993⟩,⟨Z607,Z1894,Z2898,Z4101⟩,⟨Z950,Z2097,(R (R Z3224 u125 125) u128 128),Z950⟩,⟨Z1248,Z2320,Z3799,Z1248⟩⟩,⟨⟨Z345,(R u34 Z1719 34),Z2692,Z4018⟩,⟨(R u78 Z654 78),(R u98 Z1948 98),(R u123 Z2942 123),Z4119⟩,⟨Z1038,(R u98 Z2157 98),Z3498,Z1038⟩,⟨(R u82 Z1332 82),(R u78 Z2359 78),Z3861,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1438 96),Z2472,Z3912⟩,⟨(R u65 Z450 65),(R Z1795 u97 97),Z2776,Z4042⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2021,(R u127 (R u123 Z3055 123) 127),Z4142⟩,⟨Z1129,Z2233,Z3651,Z1129⟩⟩,⟨⟨(R Z190 u66 66),Z1500,(R u98 (R u82 Z2586 82) 98),Z3934⟩,⟨Z547,(R u98 Z1841 98),(R u63 (R u55 Z2817 55) 63),Z4061⟩,⟨(R u82 Z907 82),Z2056,(R u123 Z3106 123),Z4162⟩,⟨(R u96 Z1216 96),Z2269,Z3759,(R u96 Z1216 96)⟩⟩,⟨⟨Z330,(R u78 Z1545 78),Z2636,Z3998⟩,⟨(R Z616 u80 80),(R Z1903 u97 97),(R (R Z2907 u119 119) u128 128),Z4107⟩,⟨Z967,Z2109,Z3317,Z967⟩,⟨Z1282,(R (R Z2328 u111 111) u125 125),Z3817,Z1282⟩⟩,⟨⟨Z386,(R u98 Z1737 98),Z2700,Z4024⟩,⟨(R u79 Z659 79),(R u55 Z1961 55),Z2965,Z4123⟩,⟨Z1064,(R u98 Z2163 98),Z3575,Z1064⟩,⟨(R (R Z1364 u31 31) u59 59),(R u78 Z2364 78),Z3868,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1453,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3916⟩,⟨(R u78 Z492 78),(R u34 Z1811 34),Z2787,Z4046⟩,⟨Z830,Z2040,(R u127 (R u123 Z3062 123) 127),Z4148⟩,⟨Z1161,Z2250,Z3716,Z1161⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1528 96),(R u55 Z2600 55),Z3938⟩,⟨(R u79 Z556 79),Z1872,(R u63 (R u55 Z2824 55) 63),Z4079⟩,⟨(R u82 Z914 82),Z2061,(R Z3123 u128 128),Z4166⟩,⟨(R u96 Z1223 96),Z2274,Z3764,(R u96 Z1223 96)⟩⟩,⟨⟨(R u79 Z334 79),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2652,Z4008⟩,⟨(R u79 (R u78 Z645 78) 79),(R u34 Z1916 34),Z2912,Z4111⟩,⟨(R u82 Z998 82),(R Z2116 u97 97),Z3333,(R u82 Z998 82)⟩,⟨(R u18 Z1299 18),Z2332,Z3835,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z400 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2732,Z4028⟩,⟨(R u78 Z705 78),Z1985,Z2998,Z4128⟩,⟨Z1072,(R (R Z2195 u47 47) u59 59),Z3591,Z1072⟩,⟨Z1394,Z2369,Z3876,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1471 u31 31) u61 61),(R Z2537 u97 97),Z3923⟩,⟨Z512,(R u98 Z1827 98),Z2795,Z4051⟩,⟨(R u82 (R u65 Z862 65) 82),Z2044,(R (R Z3092 u59 59) u64 64),Z4154⟩,⟨(R (R Z1181 u95 95) u119 119),Z2255,Z3724,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1533,(R u123 Z2622 123),Z3983⟩,⟨Z571,Z1886,(R u55 Z2860 55),Z4091⟩,⟨Z934,Z2067,(R (R Z3200 u61 61) u64 64),Z934⟩,⟨Z1227,(R (R Z2300 u47 47) u61 61),Z3774,Z1227⟩⟩,⟨⟨(R u79 Z341 79),(R u34 (R u1 Z1663 1) 34),Z2679,Z4014⟩,⟨(R u78 Z650 78),(R u98 Z1938 98),(R (R Z2935 u59 59) u61 61),Z4115⟩,⟨(R u82 Z1009 82),(R u98 Z2148 98),Z3432,(R u82 Z1009 82)⟩,⟨(R u82 Z1325 82),Z2343,Z3854,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1769,(R (R Z2747 u119 119) u125 125),Z4032⟩,⟨(R (R u78 Z719 78) u80 80),(R (R Z2008 u111 111) u119 119),Z3013,Z4132⟩,⟨(R u82 Z1107 82),(R u123 Z2204 123),Z3613,(R u82 Z1107 82)⟩,⟨Z1414,(R u78 Z2375 78),Z3899,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1432 96),(R (R Z2458 u47 47) u64 64),Z3908⟩,⟨(R u65 Z446 65),Z1790,(R (R Z2752 u119 119) u125 125),Z4039⟩,⟨(R u79 Z761 79),Z2016,(R u127 (R u123 Z3049 123) 127),Z4138⟩,⟨(R u82 Z1115 82),Z2223,Z3639,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3930⟩,⟨(R u79 Z543 79),(R u98 Z1838 98),(R u63 (R u55 Z2811 55) 63),Z4058⟩,⟨(R u82 Z902 82),Z2053,(R u123 Z3100 123),Z4159⟩,⟨(R u96 Z1213 96),Z2265,Z3741,(R u96 Z1213 96)⟩⟩,⟨⟨Z300,(R u96 (R u78 Z1540 78) 96),Z2630,Z3994⟩,⟨(R Z612 u80 80),Z1898,Z2901,Z4103⟩,⟨Z961,Z2100,(R (R Z3225 u125 125) u128 128),Z961⟩,⟨Z1268,(R (R Z2323 u111 111) u125 125),Z3800,Z1268⟩⟩,⟨⟨(R u79 Z346 79),(R u34 (R Z1729 u2 2) 34),Z2695,Z4020⟩,⟨(R u79 Z656 79),(R u98 Z1949 98),Z2946,Z4120⟩,⟨Z1051,(R u98 Z2158 98),Z3539,Z1051⟩,⟨Z1341,Z2361,Z3863,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1439 96),(R (R Z2482 u111 111) u128 128),Z3913⟩,⟨(R u65 Z452 65),(R Z1796 u97 97),Z2781,Z4043⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2029,(R u127 (R u123 Z3056 123) 127),Z4143⟩,⟨(R u55 Z1142 55),Z2235,Z3661,(R u55 Z1142 55)⟩⟩,⟨⟨(R Z191 u66 66),Z1507,(R u98 (R u82 Z2587 82) 98),Z3935⟩,⟨(R u79 Z550 79),Z1852,(R u63 (R u55 Z2820 55) 63),Z4062⟩,⟨(R u82 Z909 82),Z2057,(R u123 Z3107 123),Z4163⟩,⟨(R u96 Z1217 96),Z2270,Z3760,(R u96 Z1217 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1546 78),(R u123 Z2640 123),Z4000⟩,⟨(R Z617 u80 80),Z1905,(R (R Z2909 u119 119) u128 128),Z4108⟩,⟨(R u18 Z985 18),(R Z2112 u97 97),Z3318,(R u18 Z985 18)⟩,⟨Z1285,Z2329,Z3820,Z1285⟩⟩,⟨⟨Z389,(R u98 Z1739 98),(R u55 Z2701 55),Z4025⟩,⟨(R u79 Z660 79),(R u55 Z1964 55),Z2966,Z4124⟩,⟨Z1065,Z2170,Z3578,Z1065⟩,⟨(R (R Z1366 u31 31) u59 59),(R u78 Z2365 78),Z3873,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1455,Z2488,Z3917⟩,⟨(R u78 Z497 78),(R u34 Z1812 34),Z2788,Z4047⟩,⟨(R u18 (R u1 Z833 1) 18),Z2041,(R u127 (R u123 Z3063 123) 127),Z4150⟩,⟨(R (R Z1177 u95 95) u119 119),Z2252,Z3718,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u78 Z1529 78) 96),(R u55 Z2601 55),Z3939⟩,⟨(R u79 Z557 79),Z1875,(R u63 (R u55 Z2826 55) 63),Z4081⟩,⟨(R u82 (R Z916 u66 66) 82),Z2062,Z3177,Z4167⟩,⟨Z1224,Z2276,Z3765,Z1224⟩⟩,⟨⟨(R u79 Z335 79),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2665,Z4009⟩,⟨(R u79 (R u78 Z646 78) 79),(R u98 Z1932 98),Z2922,Z4112⟩,⟨(R u82 Z1000 82),Z2117,Z3337,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),Z2335,Z3837,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z401 u80 80),Z1746,Z2733,Z4029⟩,⟨(R u78 Z706 78),Z1997,Z3001,Z4129⟩,⟨Z1074,(R (R Z2196 u47 47) u59 59),Z3593,Z1074⟩,⟨Z1398,(R u78 Z2370 78),Z3878,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1473 u31 31) u61 61),(R Z2538 u97 97),Z3924⟩,⟨Z522,(R u98 Z1828 98),Z2802,Z4053⟩,⟨(R u82 (R u65 Z864 65) 82),Z2045,(R (R Z3093 u59 59) u64 64),Z4155⟩,⟨Z1182,Z2257,Z3733,Z1182⟩⟩,⟨⟨(R u65 Z238 65),Z1535,Z2623,Z3984⟩,⟨Z590,Z1887,(R u55 Z2862 55),Z4093⟩,⟨Z940,Z2076,(R (R Z3201 u61 61) u64 64),Z940⟩,⟨(R u96 Z1228 96),(R (R Z2302 u47 47) u61 61),Z3793,(R u96 Z1228 96)⟩⟩,⟨⟨Z342,(R u34 (R u1 Z1666 1) 34),Z2680,Z4015⟩,⟨(R u78 Z651 78),(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61),Z4116⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3439,(R u82 Z1011 82)⟩,⟨(R u82 Z1328 82),Z2356,Z3858,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1777,(R (R Z2748 u119 119) u125 125),Z4033⟩,⟨(R (R u78 Z720 78) u80 80),(R (R Z2009 u111 111) u119 119),Z3015,Z4134⟩,⟨(R u82 Z1108 82),Z2211,Z3620,(R u82 Z1108 82)⟩,⟨(R u96 Z1421 96),Z2376,Z3900,(R u96 Z1421 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1433 96),(R (R Z2459 u47 47) u64 64),Z3909⟩,⟨(R u65 Z447 65),Z1791,Z2753,Z4040⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2019,(R u127 (R u123 Z3050 123) 127),Z4139⟩,⟨(R u82 Z1119 82),Z2229,Z3642,(R u82 Z1119 82)⟩⟩,⟨⟨Z158,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3931⟩,⟨(R u79 Z544 79),(R u98 Z1839 98),(R u63 (R u55 Z2814 55) 63),Z4059⟩,⟨(R u82 Z903 82),Z2054,(R u123 Z3101 123),Z4160⟩,⟨Z1214,Z2266,Z3756,Z1214⟩⟩,⟨⟨(R u79 Z328 79),(R u96 Z1541 96),(R u123 Z2634 123),Z3995⟩,⟨(R Z613 u80 80),(R Z1900 u97 97),Z2904,Z4104⟩,⟨Z962,Z2102,(R (R Z3226 u125 125) u128 128),Z962⟩,⟨Z1271,(R (R Z2325 u111 111) u125 125),Z3813,Z1271⟩⟩,⟨⟨Z349,(R u98 Z1735 98),Z2697,Z4022⟩,⟨(R u79 Z657 79),(R u98 Z1950 98),(R u123 Z2952 123),Z4121⟩,⟨Z1053,(R u98 Z2160 98),Z3572,Z1053⟩,⟨Z1344,(R u78 Z2362 78),Z3864,Z1344⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1444,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3914⟩,⟨(R u78 Z486 78),Z1799,Z2782,Z4044⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2031,(R u127 (R u123 Z3057 123) 127),Z4144⟩,⟨(R Z1150 u31 31),Z2240,Z3670,(R Z1150 u31 31)⟩⟩,⟨⟨(R u1 Z212 1),Z1509,Z2594,Z3936⟩,⟨(R u79 Z551 79),Z1860,(R u63 (R u55 Z2821 55) 63),Z4063⟩,⟨(R u82 Z910 82),Z2059,Z3111,Z4164⟩,⟨Z1218,Z2272,Z3762,Z1218⟩⟩,⟨⟨Z332,(R u96 Z1643 96),(R Z2643 u119 119),Z4005⟩,⟨Z618,(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),Z4109⟩,⟨(R u18 Z986 18),(R Z2114 u97 97),Z3327,(R u18 Z986 18)⟩,⟨Z1286,Z2330,Z3825,Z1286⟩⟩,⟨⟨Z395,(R u98 Z1740 98),(R u55 Z2712 55),Z4026⟩,⟨Z663,(R u55 Z1970 55),Z2968,Z4126⟩,⟨Z1070,(R (R Z2191 u47 47) u59 59),Z3579,Z1070⟩,⟨(R (R Z1367 u31 31) u59 59),Z2367,Z3874,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1469 u31 31) u61 61),Z2511,Z3921⟩,⟨(R u78 Z498 78),(R u34 Z1813 34),Z2793,Z4048⟩,⟨(R u18 (R u1 Z840 1) 18),Z2042,(R u123 Z3068 123),Z4152⟩,⟨(R (R Z1179 u95 95) u119 119),Z2253,Z3719,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1530 96),Z2604,Z3981⟩,⟨Z562,Z1880,(R u55 Z2829 55),Z4083⟩,⟨Z917,Z2063,(R (R Z3198 u61 61) u64 64),Z917⟩,⟨(R u96 Z1225 96),(R (R Z2297 u47 47) u61 61),Z3767,(R u96 Z1225 96)⟩⟩,⟨⟨Z336,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2670,Z4010⟩,⟨(R u79 (R u78 Z647 78) 79),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),Z4113⟩,⟨(R u82 Z1007 82),(R u34 Z2134 34),Z3339,(R u82 Z1007 82)⟩,⟨(R u82 Z1319 82),Z2337,Z3840,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z403 u80 80),Z1751,Z2736,Z4030⟩,⟨(R u78 Z716 78),(R (R Z2005 u111 111) u119 119),Z3010,Z4130⟩,⟨(R u18 Z1094 18),(R u123 Z2199 123),Z3595,(R u18 Z1094 18)⟩,⟨Z1403,(R u78 Z2371 78),Z3879,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1478,(R Z2539 u97 97),Z3926⟩,⟨Z528,(R u98 Z1829 98),Z2804,Z4054⟩,⟨(R u82 (R u65 Z866 65) 82),Z2047,(R (R Z3094 u59 59) u64 64),Z4156⟩,⟨(R u96 Z1210 96),Z2258,Z3735,(R u96 Z1210 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u78 Z1536 78),Z2624,Z3986⟩,⟨Z595,Z1892,(R u55 Z2865 55),Z4095⟩,⟨Z948,Z2091,Z3222,Z948⟩,⟨Z1231,Z2307,Z3794,Z1231⟩⟩,⟨⟨(R u79 Z343 79),(R u34 (R u1 Z1668 1) 34),Z2690,Z4016⟩,⟨(R u78 Z652 78),(R u98 Z1943 98),(R u123 Z2940 123),Z4117⟩,⟨Z1023,(R u98 Z2152 98),Z3488,Z1023⟩,⟨(R u82 Z1329 82),Z2357,Z3859,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1778,(R Z2749 u119 119),Z4034⟩,⟨(R (R u78 Z721 78) u80 80),(R (R Z2010 u111 111) u119 119),Z3016,Z4135⟩,⟨(R u82 Z1109 82),(R u123 Z2212 123),Z3632,(R u82 Z1109 82)⟩,⟨(R u96 Z1425 96),Z2435,Z3901,(R u96 Z1425 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
