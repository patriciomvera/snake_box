import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2536742 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1884262) (lf 155655) (lf 155655)) (lf 129204227498123) (lf 63228026183699) (lf 134706483716307)) (node (node (lf 5301854223) (lf 126458467762266) (lf 5301854223) (lf 5301854223)) (lf 1089973376486105234) (lf 136904298930389) (lf 1056893)) (node (lf 963870386419851398) (lf 1532087) (lf 6376087639) (lf 3522875)) (node (lf 53328528793629) (lf 120410416455883) (lf 1080992019110232232) (lf 3342697))) (node (node (node (lf 11208302727) (lf 136349911810076) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 1089990970819895442) (lf 13724918087124272185396)) (node (node (lf 88520417992841) (lf 138553901154406) (lf 88520417992841) (lf 88520417992841)) (lf 30239992635415) (lf 121510733373595) (lf 3449251)) (node (lf 87421711769739) (lf 47834058006599) (lf 123709823844512) (lf 3293511)) (node (lf 1417385) (lf 6241755211) (lf 129758144512170) (lf 3539313))) (node (node (node (lf 2885804043) (lf 119858981978166) (lf 2885804043) (lf 2885804043)) (lf 3288702993) (lf 1761367) (lf 2039929)) (node (lf 12013707411) (lf 3825655861) (lf 53332555767837) (lf 3490079)) (node (lf 51129237069837) (lf 118211393151111) (lf 56631493189671) (lf 3424599)) (node (lf 100066833784966) (lf 43435743043599) (lf 132507057873069) (lf 3375485))) (node (node (node (lf 86321394720907) (lf 138550948364346) (lf 86321394720907) (lf 86321394720907)) (lf 32439284424723) (lf 118761685827734) (lf 136904768684216)) (node (lf 47832446984211) (lf 12550824091) (lf 123709890928797) (lf 3359023)) (node (lf 10551960966121102983190) (lf 13490512009) (lf 66527500755017) (lf 3440993)) (node (lf 11879653513) (lf 53331750412305) (lf 13577380161132188991536) (lf 119856431841296)))) (node (node (node (node (lf 1204363) (lf 2031736) (lf 1204363) (lf 1204363)) (lf 128654404575370) (lf 133605092925651) (lf 134156727894226)) (node (node (lf 113809185431687) (lf 136354072559706) (lf 113809185431687) (lf 113809185431687)) (lf 7852171315) (lf 1117015867454554312) (lf 8657969249)) (node (lf 32437673631771) (lf 466993) (lf 6376054815) (lf 3440961)) (node (lf 2214830097) (lf 120410282221707) (lf 59930565173323) (lf 3457387))) (node (node (node (lf 13355835527) (lf 113260301500446) (lf 13355835527) (lf 13355835527)) (lf 2886000655) (lf 7852433491) (lf 136905641320661)) (node (node (lf 792713258540826760) (lf 133057014022256) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396146124410372118) (lf 120960977617050) (lf 3383707)) (node (lf 120407060603027) (lf 47834057990151) (lf 1859683) (lf 3293515)) (node (lf 1368103) (lf 7315628109) (lf 68727060930667) (lf 3506547))) (node (node (node (lf 5033517067) (lf 131953610063926) (lf 5033517067) (lf 5033517067)) (lf 7583703057) (lf 47834326425623) (lf 13872528070710125199448)) (node (lf 14161207443) (lf 8120639541) (lf 105181121517887267174711324) (lf 3227941)) (node (lf 720662262378037388) (lf 1035941177416278150) (lf 1612345298024710182) (lf 3211609)) (node (lf 3288670247) (lf 12322848423038629232654) (lf 139104396091597) (lf 3383707))) (node (node (node (lf 918828892453707914) (lf 126457662455886) (lf 918828892453707914) (lf 918828892453707914)) (lf 11289668611578937106450) (lf 66526426882133) (lf 139104664527069)) (node (lf 47832446984199) (lf 483373) (lf 139103053717661) (lf 3506479)) (node (lf 88521357615255) (lf 1044953874296258696) (lf 13282160193960348811304) (lf 3539297)) (node (lf 15637749897) (lf 62128917192777) (lf 16175169768) (lf 131951059927056)))) (node (node (node (node (lf 1543626759) (lf 102265050841116) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 133604958691475) (lf 2007157)) (node (node (lf 711647915559436422) (lf 131956428636256) (lf 711647915559436422) (lf 711647915559436422)) (lf 12416622771) (lf 51133398212635) (lf 3187075)) (node (lf 50029859659795) (lf 1441222253261226016) (lf 53332555800609) (lf 3547567)) (node (lf 123705863954589) (lf 129206509461643) (lf 1630362445917470762) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 128653464518686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 166029074677774) (lf 14564368595) (lf 134706483601589)) (node (node (lf 1204243) (lf 138555109113976) (lf 1204243) (lf 1204243)) (lf 12416639143) (lf 53332555817045) (lf 3522833)) (node (lf 120407194820755) (lf 12027736546106405347334) (lf 194621209395299) (lf 3490127)) (node (lf 3691307015) (lf 15906611405) (lf 68726792478765) (lf 3309941))) (node (node (node (lf 10403045515) (lf 117660227125306) (lf 10403045515) (lf 10403045515)) (lf 131953275011240) (lf 12617996332616565440534) (lf 136905641238745)) (node (lf 7748434236364146507923) (lf 101717040857256) (lf 139103322218715) (lf 3162407)) (node (lf 990878240020267148) (lf 5973286983) (lf 127558852821158) (lf 3473755)) (node (lf 3825606697) (lf 13893189774) (lf 1080994218401956012) (lf 3506559))) (node (node (node (lf 43432789811215) (lf 136353267253326) (lf 43432789811215) (lf 43432789811215)) (lf 102816485367955) (lf 66526963769429) (lf 16980476124)) (node (lf 118209782145171) (lf 8389091373) (lf 9298167940976811344028) (lf 3309875)) (node (lf 10805829783) (lf 58829979623499) (lf 132506789404873) (lf 3342691)) (node (lf 58827831877675) (lf 1728595) (lf 132506990739632) (lf 1277980)))) (node (node (node (node (lf 4764917767) (lf 126454307012636) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 133605361344659) (lf 68727329415253)) (node (node (lf 44533509398543) (lf 128658296356966) (lf 44533509398543) (lf 44533509398543)) (lf 16443154581) (lf 12765570287955624935450) (lf 3285391)) (node (lf 50031738707987) (lf 1745097) (lf 106390194929471084095537184) (lf 3293509)) (node (lf 123156108132508) (lf 1053955576194228362) (lf 130307900334251) (lf 3375473))) (node (node (node (lf 109962438189190) (lf 138549069316126) (lf 109962438189190) (lf 109962438189190)) (lf 401449) (lf 16443449557) (lf 1135043461982863540)) (node (lf 3422773267) (lf 100617327796375) (lf 68725718605909) (lf 3359007)) (node (lf 6862900449933387776138) (lf 113812943986823) (lf 16242262243) (lf 3260753)) (node (lf 10847144912192706764806) (lf 1695823) (lf 13429788191944845393964) (lf 3424633))) (node (node (node (lf 13624369291) (lf 128655343566906) (lf 13624369291) (lf 13624369291)) (lf 32439284441139) (lf 118211661586583) (lf 136905574121688)) (node (lf 116560313417877) (lf 3959775259) (lf 139103053766861) (lf 3195179)) (node (lf 18144022454287) (lf 7047159881) (lf 1908841) (lf 3244381)) (node (lf 12416524455) (lf 62127843434573) (lf 62129722695761) (lf 86871082516496))) (node (node (node (lf 5301723147) (lf 128657222615126) (lf 5301723147) (lf 5301723147)) (lf 133602945163411) (lf 136903762043093) (lf 25636634718)) (node (lf 819742003734659206) (lf 368669) (lf 6510338139) (lf 3424567)) (node (lf 720663361889681550) (lf 58829979607051) (lf 136905372803273) (lf 3457383)) (node (lf 58827831861259) (lf 63227623530515) (lf 1666395641519816786) (lf 1687630))))) (node (node (node (node (node (lf 141838208024582) (lf 1917034) (lf 141838208024582) (lf 141838208024582)) (lf 129205167022219) (lf 12470512451469814947858) (lf 134706483716275)) (node (node (lf 87420906365067) (lf 128657491050586) (lf 87420906365067) (lf 87420906365067)) (lf 1482805) (lf 136904298930377) (lf 8658034801)) (node (lf 1269787) (lf 1532063) (lf 6376087631) (lf 3277117)) (node (lf 2214846481) (lf 129206509478091) (lf 1117020816129196200) (lf 3359083))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 3288686631) (lf 1744981) (lf 13724936101522781667380)) (node (node (lf 97317584773263) (lf 131957099724906) (lf 97317584773263) (lf 97317584773263)) (lf 1396146674501828646) (lf 120410684874907) (lf 3482023)) (node (lf 102815008792731) (lf 56630151028807) (lf 123709823844512) (lf 3342663)) (node (lf 1482921) (lf 7315497035) (lf 129758144315562) (lf 3391859))) (node (node (node (lf 5033287691) (lf 123157516910646) (lf 5033287691) (lf 5033287691)) (lf 7583703085) (lf 48934106587207) (lf 66528306077785)) (node (lf 14161191059) (lf 3825655849) (lf 68725987057741) (lf 3522847)) (node (lf 121506840682651) (lf 127007486173319) (lf 1612345848116297798) (lf 3473751)) (node (lf 126456052383911) (lf 12322848423588720623686) (lf 139104127639757) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 117661569302606) (lf 95118293082253) (lf 95118293082253)) (lf 63225878470707) (lf 118211594469526) (lf 2072701)) (node (lf 30238650327047) (lf 12550758555) (lf 139103322218701) (lf 3408175)) (node (lf 10551960966121102983182) (lf 15638143177) (lf 66527500754985) (lf 3473761)) (node (lf 15637815465) (lf 62127843434513) (lf 13577380161132188794928) (lf 123154966773776)))) (node (node (node (node (lf 9799024774) (lf 2064508) (lf 9799024774) (lf 9799024774)) (lf 1417261) (lf 118211795902611) (lf 134156727894194)) (node (node (lf 113810124972175) (lf 138553095848026) (lf 113810124972175) (lf 113810124972175)) (lf 466997) (lf 1794139) (lf 1056881)) (node (lf 50029859676187) (lf 466977) (lf 6375989279) (lf 3473729)) (node (lf 6509830173) (lf 129206375243915) (lf 59930564976683) (lf 3506539))) (node (node (node (lf 11208417415) (lf 119857371365406) (lf 11208417415) (lf 11208417415)) (lf 166029477363750) (lf 6241853525) (lf 136905641320629)) (node (node (lf 792721505079378060) (lf 136355548954736) (lf 792721505079378060) (lf 792721505079378060)) (lf 12416639155) (lf 120960977551514) (lf 3211529)) (node (lf 102814874558603) (lf 56630151012359) (lf 63229100089443) (lf 3342667)) (node (lf 3691323431) (lf 14832738507) (lf 62129722712141) (lf 3178869))) (node (node (node (lf 9597722763) (lf 136351656640566) (lf 9597722763) (lf 9597722763)) (lf 132503030833297) (lf 12617996333166656897094) (lf 13872528070710125199416)) (node (lf 12013756563) (lf 8120639529) (lf 105181121531399715324264476) (lf 3260709)) (node (lf 8117288054694580748428) (lf 1035945575462789254) (lf 128108608643271) (lf 3359067)) (node (lf 3825541159) (lf 113813078204559) (lf 139104396091565) (lf 3408255))) (node (node (node (lf 1171471) (lf 128656685744206) (lf 1171471) (lf 1171471)) (lf 11289920813158069854226) (lf 53332287348809) (lf 139104597410012)) (node (lf 10256777031044682629126) (lf 483357) (lf 139103053652125) (lf 3522863)) (node (lf 88521357615247) (lf 1663051) (lf 13282196222757367775272) (lf 3162467)) (node (lf 1400875) (lf 53331750363153) (lf 132506990739632) (lf 133050571571216)))) (node (node (node (node (lf 2617368583) (lf 113260167282716) (lf 2617368583) (lf 2617368583)) (lf 401453) (lf 133605361377491) (lf 68727597867123)) (node (node (lf 927828394321764490) (lf 133055940280416) (lf 927828394321764490) (lf 927828394321764490)) (lf 16443154611) (lf 50033349713947) (lf 3195139)) (node (lf 32437673615371) (lf 630857) (lf 53332555735073) (lf 3178821)) (node (lf 123705863954577) (lf 129207314768011) (lf 1630362445917274154) (lf 3309933))) (node (node (node (lf 1188989886728839174) (lf 131951999451166) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 1450033) (lf 14832804051) (lf 139104933028053)) (node (lf 1812127763) (lf 12416639127) (lf 53332555817037) (lf 3162391)) (node (lf 120407194820747) (lf 12027736550504451858438) (lf 133606435250403) (lf 3539279)) (node (lf 6912663591) (lf 14832738445) (lf 68727060930637) (lf 3342709))) (node (node (node (lf 11476787339) (lf 119859250413626) (lf 11476787339) (lf 11476787339)) (lf 131953275011216) (lf 119311441748167) (lf 136905641238713)) (node (lf 99516339626131) (lf 1531963) (lf 123709890977949) (lf 3211559)) (node (lf 990879889489035404) (lf 7047028807) (lf 1044962122311188646) (lf 3490139)) (node (lf 7046832169) (lf 13893157006) (lf 1135037413930401964) (lf 3539327))) (node (node (node (lf 5301739535) (lf 138552290541646) (lf 5301739535) (lf 5301739535)) (lf 133603213615283) (lf 66526963769417) (lf 139104597410012)) (node (lf 118208171532423) (lf 8389091357) (lf 9298167940976811278492) (lf 3326259)) (node (lf 10805829775) (lf 58829979639883) (lf 132506789404841) (lf 3359079)) (node (lf 3959775243) (lf 50033618231379) (lf 1990771) (lf 1294366)))) (node (node (node (node (lf 4765048839) (lf 128653330300956) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 1089990970954121427) (lf 68727329415221)) (node (node (lf 82209907429036952849072140) (lf 131956831289446) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1499191) (lf 12765570287405265141786) (lf 3293443)) (node (lf 50031738707979) (lf 1745101) (lf 106390194929471084095471648) (lf 3342661)) (node (lf 123156108132496) (lf 1053962173263995018) (lf 130307900137643) (lf 3457393))) (node (node (node (lf 1138699) (lf 102266795671606) (lf 1138699) (lf 1138699)) (lf 401425) (lf 14564368533) (lf 1117027414004367540)) (node (lf 5570256915) (lf 12282290327) (lf 68725718605901) (lf 3408159)) (node (lf 8043492070650799079562) (lf 127008023060679) (lf 1892455) (lf 3162451)) (node (lf 127005875314855) (lf 44535523139655) (lf 13429788193594314162220) (lf 3449251))) (node (node (node (lf 13624500363) (lf 131953878499386) (lf 13624500363) (lf 13624500363)) (lf 63225610018867) (lf 118761685926086) (lf 136905574121656)) (node (lf 1237015) (lf 32439015923739) (lf 121510733389981) (lf 3244331)) (node (lf 18144022421519) (lf 5973286921) (lf 66528037642343) (lf 3318163)) (node (lf 11342766217) (lf 53331750412361) (lf 62129722695729) (lf 100065222246416))) (node (node (node (lf 2080497671) (lf 131955757547606) (lf 2080497671) (lf 2080497671)) (lf 133603213598867) (lf 123709622509769) (lf 8658067577)) (node (lf 963857191810515078) (lf 1024045) (lf 6510338135) (lf 3473719)) (node (lf 1318945) (lf 12175256455500821782538) (lf 136905372803241) (lf 3178857)) (node (lf 10994736881380184383498) (lf 63228026216531) (lf 1666395641519816754) (lf 1753174))))) (node (node (node (node (node (lf 1138823) (lf 1966192) (lf 1138823) (lf 1138823)) (lf 102266125508746) (lf 12470512453668838203410) (lf 134706483585203)) (node (node (lf 113809185431691) (lf 131956025983066) (lf 113809185431691) (lf 113809185431691)) (lf 3825639475) (lf 1008925627905638600) (lf 8658034785)) (node (lf 17044376608787) (lf 1499295) (lf 6376087583) (lf 3350935)) (node (lf 53328528793617) (lf 113813212455051) (lf 1117024664621220008) (lf 3391851))) (node (node (node (lf 10134610055) (lf 100066161770526) (lf 10134610055) (lf 10134610055)) (lf 3288686607) (lf 5973385299) (lf 13724936103172250435636)) (node (node (lf 6493974569610265067656) (lf 136355146301546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1396146674501828630) (lf 120960977617098) (lf 3514795)) (node (lf 120407194837147) (lf 56630687899719) (lf 15101296800) (lf 3162443)) (node (lf 1482925) (lf 6241787981) (lf 129207784521898) (lf 3424627))) (node (node (node (lf 2885902347) (lf 126456051843126) (lf 2885902347) (lf 2885902347)) (lf 3288670225) (lf 48934106587159) (lf 66528305946681)) (node (lf 10403111059) (lf 8120639543) (lf 53332555702301) (lf 3178789)) (node (lf 121506572230797) (lf 127008023044231) (lf 1612345848116297766) (lf 3490135)) (node (lf 126455112851590) (lf 12322848423588720623630) (lf 139104127639725) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 119860592590926) (lf 112710479126669) (lf 112710479126669)) (lf 63225610002451) (lf 1777753) (lf 8389501021)) (node (lf 47830836371463) (lf 102816283967642) (lf 123709890863261) (lf 3440943)) (node (lf 10551960966121102950414) (lf 14564270217) (lf 66528037642313) (lf 3490145)) (node (lf 12416524425) (lf 62128917192781) (lf 13577380161131920359472) (lf 126453501706256)))) (node (node (node (node (lf 1105927) (lf 86871887822876) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 133605361361107) (lf 134156727763122)) (node (node (lf 113810124955787) (lf 126458870415456) (lf 113810124955787) (lf 113810124955787)) (lf 7852204085) (lf 51133398278219) (lf 1056865)) (node (lf 50031738724379) (lf 401441) (lf 1843297) (lf 3506497)) (node (lf 6509830161) (lf 129207314800843) (lf 58830516477995) (lf 3539307))) (node (node (node (lf 13355901063) (lf 123155906297886) (lf 13355901063) (lf 13355901063)) (lf 166029477363726) (lf 7852466261) (lf 139104664576213)) (node (node (lf 792721505079378056) (lf 138554572243056) (lf 792721505079378056) (lf 792721505079378056)) (lf 101717107957927) (lf 120410617757850) (lf 3326221)) (node (lf 120407060603019) (lf 56630687883271) (lf 194620672491619) (lf 3359055)) (node (lf 6912548903) (lf 15906480331) (lf 62129722712109) (lf 3228021))) (node (node (node (lf 11476770955) (lf 138550679928886) (lf 11476770955) (lf 11476770955)) (lf 132503030800529) (lf 12617996333166656897046) (lf 13872528070710125068344)) (node (lf 14161240211) (lf 136901614297269) (lf 123709890978005) (lf 3309861)) (node (lf 990879889489084564) (lf 1646665) (lf 127008828350631) (lf 3391835)) (node (lf 2751782921) (lf 13893189830) (lf 132507057627309) (lf 3441023))) (node (node (node (lf 43431850270727) (lf 131955220676686) (lf 43431850270727) (lf 43431850270727)) (lf 11289920815357093109778) (lf 66526963769431) (lf 16980541676)) (node (lf 10256777044238822162438) (lf 1024059) (lf 9298167940976811344076) (lf 3162419)) (node (lf 10805829787) (lf 50033081294923) (lf 13282196226605859799080) (lf 3260771)) (node (lf 3959791659) (lf 62128917192721) (lf 16175169712) (lf 136349106503696)))) (node (node (node (node (lf 4764852231) (lf 119857237147676) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 120410953375891) (lf 66528306159701)) (node (node (lf 927828394321764486) (lf 136354475212896) (lf 927828394321764486) (lf 927828394321764486)) (lf 12416622741) (lf 12765570287955625001034) (lf 3227907)) (node (lf 50029859659787) (lf 178126521466952) (lf 53332287299617) (lf 3195205)) (node (lf 123705863938193) (lf 1053962173398221003) (lf 1630361895557480490) (lf 3342701))) (node (node (node (lf 92918464454791) (lf 133051511095326) (lf 92918464454791) (lf 92918464454791)) (lf 401453) (lf 16443416787) (lf 139104933028021)) (node (lf 3422740499) (lf 12282388647) (lf 68725987057755) (lf 3277079)) (node (lf 120409073868947) (lf 118211393167559) (lf 15705358563) (lf 3211601)) (node (lf 6912532487) (lf 15906480269) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 13624270987) (lf 123157785346106) (lf 13624270987) (lf 13624270987)) (lf 131953274978448) (lf 119311441748119) (lf 136905641107641)) (node (lf 117108525670547) (lf 3959840811) (lf 139103053766869) (lf 3309863)) (node (lf 1302559) (lf 5973352521) (lf 127558852591782) (lf 3539291)) (node (lf 7046897705) (lf 113813011087502) (lf 1135039063399170220) (lf 1179664))) (node (node (node (lf 2080497675) (lf 119861129461846) (lf 2080497675) (lf 2080497675)) (lf 133602810945683) (lf 12691900403601495457864) (lf 139104597410012)) (node (lf 118209782210711) (lf 434205) (lf 9298154428528259072156) (lf 3359031)) (node (lf 10671579287) (lf 50033081278475) (lf 136904835915977) (lf 3408231)) (node (lf 7181131819) (lf 63227757764691) (lf 64329148424243) (lf 1490998)))) (node (node (node (node (lf 9597689991) (lf 131951865233436) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 981902380739747986) (lf 68727597867093)) (node (node (lf 82209907429036952849072136) (lf 133056342933606) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 31339772796967) (lf 121510733439179) (lf 3326211)) (node (lf 85231410240267290920763402) (lf 14228750536) (lf 106390194929471083827036192) (lf 3162439)) (node (lf 368681) (lf 1679437) (lf 129207851638955) (lf 3482023))) (node (node (node (lf 1812045835) (lf 113261912113206) (lf 1812045835) (lf 1812045835)) (lf 925745) (lf 16443482325) (lf 1135041812513849524)) (node (lf 5570453523) (lf 828762948696850582) (lf 68725718605853) (lf 3440927)) (node (lf 8043618172539877081226) (lf 118210990497927) (lf 57731273482279) (lf 3359063)) (node (lf 127004935774343) (lf 44535523139599) (lf 139104396091627) (lf 3187075))) (node (node (node (lf 7453250302387237781643) (lf 133053390143546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878454323) (lf 118761685926038) (lf 136905573990584)) (node (lf 30238650327059) (lf 1414162721943142426) (lf 139103053766813) (lf 3309867)) (node (lf 17044242358287) (lf 14564270279) (lf 62129454243913) (lf 3375457)) (node (lf 15637749927) (lf 62127843434569) (lf 62129454063665) (lf 102264245534736))) (node (node (node (lf 43432789794823) (lf 138552827412566) (lf 43432789794823) (lf 43432789794823)) (lf 837769598330101906) (lf 136904298930391) (lf 8658067569)) (node (lf 963870386419851410) (lf 1024029) (lf 6510338127) (lf 3506487)) (node (lf 18144022470673) (lf 12175328513094859710474) (lf 132506789159081) (lf 3211625)) (node (lf 102815948431499) (lf 50033618214931) (lf 1666395641519685682) (lf 1785946))))) (node (node (node (node (node (lf 1204359) (lf 1982578) (lf 1204359) (lf 1204359)) (lf 128655344107691) (lf 120410953392339) (lf 133605898215603)) (node (node (lf 87420906365063) (lf 133055537627226) (lf 87420906365063) (lf 87420906365063)) (lf 434227) (lf 1117012018962530504) (lf 1056889)) (node (lf 17044376608779) (lf 12483739806) (lf 6376054863) (lf 3375425)) (node (lf 6509830175) (lf 129207314784459) (lf 1925227) (lf 3441003))) (node (node (node (lf 11208351879) (lf 102265185058846) (lf 11208351879) (lf 11208351879)) (lf 3288653839) (lf 6241820755) (lf 139104933028083)) (node (node (lf 720655664502898824) (lf 138554169589866) (lf 720655664502898824) (lf 720655664502898824)) (lf 1396146674501730326) (lf 990912328639266970) (lf 3547567)) (node (lf 102814874558611) (lf 56630687948871) (lf 15101264032) (lf 3244363)) (node (lf 12081004712) (lf 7315529805) (lf 1941613) (lf 3473779))) (node (node (node (lf 5033385995) (lf 128655075131446) (lf 5033385995) (lf 5033385995)) (lf 7583703081) (lf 48934106488855) (lf 66527500640313)) (node (lf 12013723795) (lf 66524279136297) (lf 68725987057693) (lf 3195173)) (node (lf 121506840682637) (lf 963883583378350214) (lf 1612345848116068390) (lf 3539287)) (node (lf 1384489) (lf 12322848423588720590862) (lf 130307900154029) (lf 3359103))) (node (node (node (lf 918828891648401546) (lf 123159127523406) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878437907) (lf 53332287348821) (lf 14020102025498824900700)) (node (lf 47832447049751) (lf 483381) (lf 139103322218653) (lf 3457327)) (node (lf 10551960965571011592206) (lf 15638012041) (lf 66528037642281) (lf 3514795)) (node (lf 15637881001) (lf 53331750395921) (lf 132507057856689) (lf 128652524994576)))) (node (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (lf 368683) (lf 120410819158163) (lf 133605831098546)) (node (node (lf 113810124955783) (lf 128657893703776) (lf 113810124955783) (lf 113810124955783)) (lf 958517) (lf 51133398278171) (lf 3162371)) (node (lf 32437673615379) (lf 3825606689) (lf 53332555800657) (lf 3522881)) (node (lf 88521357631633) (lf 120410416439435) (lf 1630362445917470794) (lf 3178861))) (node (node (node (lf 13356032135) (lf 126454441230366) (lf 13356032135) (lf 13356032135)) (lf 166029477330958) (lf 7852499029) (lf 139104664576181)) (node (node (lf 792721505079361672) (lf 138554706460786) (lf 792721505079361672) (lf 792721505079361672)) (lf 101717107957911) (lf 1810525) (lf 3490065)) (node (lf 120409073885339) (lf 12027664488512367419398) (lf 194621209362531) (lf 3457359)) (node (lf 56628540153895) (lf 13758980237) (lf 68726792478797) (lf 3277173))) (node (node (node (lf 13624254603) (lf 113262180548666) (lf 13624254603) (lf 13624254603)) (lf 97318323159184) (lf 12617996333166656798742) (lf 13872528070709319761976)) (node (lf 14161436819) (lf 136901614297257) (lf 123709890977997) (lf 3326245)) (node (lf 990879889489084556) (lf 5436416071) (lf 127558852821190) (lf 3440987)) (node (lf 7046766631) (lf 113813011087502) (lf 139104127393965) (lf 3473791))) (node (node (node (lf 2080514063) (lf 133054732320846) (lf 2080514063) (lf 2080514063)) (lf 133602945179827) (lf 66526426882121) (lf 16980541660)) (node (lf 118208171532435) (lf 8389091381) (lf 8265136760400524181660) (lf 3277107)) (node (lf 88521357582479) (lf 58829174317131) (lf 136905372803303) (lf 3309923)) (node (lf 7181017131) (lf 101553901283135817486237712) (lf 16175136944) (lf 138548129792016)))) (node (node (node (node (lf 2617434119) (lf 123155772080156) (lf 2617434119) (lf 2617434119)) (lf 892973) (lf 133605092909203) (lf 66528306159669)) (node (node (lf 927828394254614662) (lf 138553498501216) (lf 927828394254614662) (lf 927828394254614662)) (lf 16443187381) (lf 12765570287955625000986) (lf 3260675)) (node (lf 50031738740763) (lf 1679561) (lf 106390194929471084095537232) (lf 3227973)) (node (lf 88521290514576) (lf 981897982156300426) (lf 130307900334283) (lf 3285391))) (node (node (node (lf 92368641532038) (lf 136350046027806) (lf 92368641532038) (lf 92368641532038)) (lf 7583703085) (lf 14832836821) (lf 139104664330421)) (node (lf 5570224147) (lf 12282388631) (lf 53332555816989) (lf 3244315)) (node (lf 120409073868939) (lf 127007486189767) (lf 16242229475) (lf 3244369)) (node (lf 56628540137479) (lf 1062970472097464460) (lf 13429734148749316948012) (lf 3375481))) (node (node (node (lf 11476885643) (lf 126456320278586) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 119311441649815) (lf 136904835801273)) (node (lf 116560313360530) (lf 3959840795) (lf 121510733455517) (lf 3162411)) (node (lf 18144022454295) (lf 7047094345) (lf 127008761233574) (lf 3178845)) (node (lf 11879653543) (lf 53331750412365) (lf 1974385) (lf 85771570872336))) (node (node (node (lf 43432789794827) (lf 123159664394326) (lf 43432789794827) (lf 43432789794827)) (lf 133603213631667) (lf 123709622509781) (lf 1056863)) (node (lf 118209782145159) (lf 1024053) (lf 9298167940976408625308) (lf 3408183)) (node (lf 10671546511) (lf 58829174300683) (lf 136904835915945) (lf 3424615)) (node (lf 7181000715) (lf 63228026200147) (lf 63228563054643) (lf 1523770)))) (node (node (node (node (lf 10134560903) (lf 133051376877596) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 1089988771796639890) (lf 68727597867061)) (node (node (lf 97316511015053) (lf 136354877866086) (lf 97316511015053) (lf 97316511015053)) (lf 31339772698647) (lf 121510733439131) (lf 3350935)) (node (lf 87421711769747) (lf 1630279) (lf 15101296856) (lf 3211591)) (node (lf 160532187676712) (lf 5436448843) (lf 129758144512202) (lf 3506545))) (node (node (node (lf 1812062219) (lf 117659958689846) (lf 1812062219) (lf 1812062219)) (lf 7583703057) (lf 14832803989) (lf 1135043461982617780)) (node (lf 10403094675) (lf 1515577) (lf 68725987057749) (lf 3473695)) (node (lf 1286173) (lf 127008023109831) (lf 57731273252903) (lf 3408215)) (node (lf 127005875298439) (lf 44535523106831) (lf 132507057873101) (lf 3219847))) (node (node (node (lf 9887797121271134789642) (lf 136351925076026) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 63225475784723) (lf 972895731106496662) (lf 1121530463204868280)) (node (lf 47830836371475) (lf 12550824107) (lf 139103322218709) (lf 3326251)) (node (lf 86441664234464075638292494) (lf 15638012103) (lf 62129454243881) (lf 3408225)) (node (lf 12416589993) (lf 62128917192783) (lf 13577380161132188991568) (lf 113259361976336))) (node (node (node (lf 5301723143) (lf 123159932829786) (lf 5301723143) (lf 5301723143)) (lf 1089971177462849682) (lf 136903762043081) (lf 8658067553)) (node (lf 963870385950048390) (lf 11658900732827557789724) (lf 6510338079) (lf 3522871)) (node (lf 2214846493) (lf 12175328519691929477130) (lf 136904835670185) (lf 3309929)) (node (lf 129205167038635) (lf 63227757748243) (lf 1666395090623021106) (lf 1835104))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf0a459c23f0fc5 0x8b245ac3df09fa 0x1f243b948b780de 0x1ae63e486b88ee7) (w 0x1eec37248b98e0e 0x22342ad88948dcb 0x22f608b81609177 0x20dc42f84f9030e)) (q (w 0x1a9c38748bf9112 0xc44352870c8e1f 0x1eec3dc48c18d82 0x192c461c7090f73) (w 0x45c42a48c58622 0x2326299854e918f 0x1b82465c4170015 0x13fc28e46e18f92))) (q (q (w 0x156c32448cd830e 0x2346012800a919f 0x19e2469c6b90eb9 0x1eda354c6a90f8e) (w 0x1f243ae48d58f92 0x23663e487c691af 0x147446dc6790eba 0x20cc1f687d891bb)) (q (w 0x2386351877891bf 0x23643db48e38a92 0x2396467867911b3 0x129246ac8d50de9) (w 0x7742c248e7871a 0x23ae01283d291d3 0x1e62476c0550015 0x23c63e388ef8f92)))) (q (q (q (w 0x1b0a479c3850639 0x1ed43c848f58d4e 0x67c2dc86c911ef 0x16e447b871691f3) (w 0x1d9c35748f7862a 0x8aa47dc79f0d5f 0x18042cf48fd8366 0x2406370879891ff)) (q (w 0x19e2481c23d0621 0x1a9c3e949058fa2 0x1afa361c6c30cf2 0x2072483c6e70f3a) (w 0xc7c1e9490985d6 0x243608b81629217 0x1f8a487c1f50459 0x2372488c1870306))) (q (q (w 0x214442a885f08da 0x245632385e49227 0x1d743cc83110a3a 0x9ec00549178e0e) (w 0x1bb63de86ec9233 0x246e0cf826b0d8a 0x18fa48ec2c50545 0x241c0b1491f852e)) (q (w 0x248e148827c9243 0x67a492c21b0cd9 0x17a2493c6990d96 0x189c30649298b7a) (w 0x1f0c3e2875e9257 0x24b62bc86588ebf 0x1c34497c7670ec9 0x1cbe3ce872e9263))))) (q (q (q (q (w 0x1a3441649338f9e 0x24de34687fe926b 0x1ba4398c7670e61 0x1a8635086f89273) (w 0x57c49dc8d30a35 0x4ac005415f89fe 0x1f243a5412b824e 0x215249ec75d0e97)) (q (w 0x1a0444b493f8d1a 0x250e346887e9283 0x1b3c18a869f0e35 0x251e19f83cc928b) (w 0xc723e6c7cd0cf1 0x12aa4a4c4e309be 0x116a4a5c4d90702 0x1a8c373494d8826))) (q (q (w 0x2546385822f129f 0x2a4a9c08d0015 0x1bd24aac1310266 0x1a9437e46f58f92) (w 0x14924abc6c1054e 0x1eec3a0495989a2 0x1cf24adc6bd0e83 0x1a8435e473d8f92)) (q (w 0x1b9c3ce87ce92bb 0x257e11786e78cf2 0xc72375c6a70dd5 0x11b4425496189b2) (w 0x1d7241fc843107e 0x1f143e149638e7a 0x259e35286c092cb 0x25a642182c51129)))) (q (q (q (w 0x25ae35287650a35 0x1b0411786a50dd1 0x9b434c86ee8d4b 0x1c4c18a46998d96) (w 0x67c34f86ce8d83 0x1b2e1c784aa8d3f 0x67a367c6270cb9 0x11641ea46c78d8e)) (q (w 0x8bc370875c92db 0x215427d885092df 0x25ce20a845c92e3 0x2a4bac0cb0015) (w 0x189c3054977871e 0x25ee27e87f892f3 0x1cb24bec5330b41 0x26063ae897f8f92))) (q (q (w 0x1cfc4c1c7c50e99 0x261e3438836930b 0x15e44c4c9490a3d 0xcd41e9498b8cc2) (w 0x263e3138658931b 0x22524c8c72f0d7d 0x22524c9c67f0cf6 0x17b24cac6830d12)) (q (w 0x1a1c44a49978b92 0x1b9437c49998d1a 0x202c33e88048dcb 0xf3402a80908df3) (w 0xeac18e499b87a6 0x12924cec525079a 0xbac411499f871e 0xbac40c49a185da)))))) (q (q (q (q (q (w 0x21724d2c8571347 0x229a40fc81f05d6 0x151a4d3c81b05fa 0x23040b249a98ab6) (w 0x26ae29588309183 0x5924d6c52b111d 0x11724d7c22f120e 0x7742f749b18816)) (q (w 0x42440c49b383ae 0x1f424dac857105e 0x1b0c0b247d18ece 0x224434288aa8d87) (w 0xd8c2f74995932a 0x26e6351879a936f 0x26ee02c85a30a71 0x205c44b84bd10fd))) (q (q (w 0x1e0e3e48782937b 0xc423e4c34307a5 0x254418849bf8476 0x1e924e0c6770476) (w 0x160c2f749c38f76 0x12b41d58398938b 0x77c12749c78952 0x70e0ec81c29393)) (q (w 0x272e42081b31101 0x1fca4e0c1b31381 0x101c18e49cd89fe 0x1e8c3e286f6939f) (w 0x27364e687fe93a3 0x193a4a9c08f12a5 0x3bc00549d38f6e 0x69a4ebc0f313ab)))) (q (q (q (w 0x77c0d349d98432 0x8c437282a293b7 0x1a3a4eec26303ea 0xc36289df8f7a) (w 0x7bc0fb89e1833e 0x279630a864c93c7 0x213c413808b0fb9 0x27a627d87fa93cf)) (q (w 0x1e8a4f5c613106d 0x7d411847a38f8a 0x27a64f487fe93db 0x20e24f7c2c51149) (w 0xdac2c749eb93d6 0x1a44347800293e3 0x1a4601683d28d1f 0x1b8a4f9c6130bf9))) (q (q (w 0xb1440446e38f8a 0x27de0fa885e93eb 0x1ffa4fcc1f50fed 0x13e43fe497b92f6) (w 0x2a4fec7ff13f7 0x1a9c38049ff818a 0x1c060d985488d4f 0x1692500c6a30df5)) (q (w 0x1692501c05700b2 0xc42502c05300aa 0x156c3274a07858a 0x282e2de85a09413) (w 0x1c2a396c8ef0e59 0x184433546a38d46 0x1a8e351879a91df 0x19aa3cdc6110cdd))))) (q (q (q (q (w 0x75c0e24a0d8b7a 0x258626a8960941f 0x10e431d4a11894a 0x17e42d388ee9427) (w 0x285609a84a891df 0x1de250bc79d0f11 0x7d42c947799402 0x28663e287849403)) (q (w 0x10d420f4a1b8dee 0x287e2d38670943b 0x163c3d287bb0f0d 0x15c42f447a58bf2) (w 0x2406480822c9443 0xa8a371c6e30f09 0x169c2c747858366 0x289611985ee9447))) (q (q (w 0x1cea513c43d0ce1 0x69a39dc7130f7a 0x1ef43924a298b96 0x28ae28487f28e4b) (w 0x12b2516c61310e5 0x8ec3f44a2f871a 0x19dc5044a31847a 0x28ce31f860a9413)) (q (w 0xc7251ac33707a5 0x118c22e833508ee 0x11741ae8348946f 0x3340054a3988c6) (w 0x11ec19a84609477 0x28fe20984ac947b 0x1dda520c5a90bc5 0x133c18e47778f76)))) (q (q (q (w 0xac01784628f77 0x291621b831c9487 0xc72523c3350799 0x78c2c14a498702) (w 0xc722c1c5e90bda 0x118a525c47708f6 0x6442924a4d8682 0x2946241831c949f)) (q (w 0xc72529c35d0639 0xcb44f14a558866 0x198414b863c94af 0x13343dd4a598cb2) (w 0x9540d0825294b7 0x9560d082d084a7 0xb4252ec8ef0b1d 0x79c2c04a5f8522))) (q (q (w 0x164a530c6590cba 0x24042f14a63942e 0x1fe428187fc9203 0x1b9637282a694cb) (w 0xc5400189df0e25 0x96413089e093bf 0x29a651d845c94cf 0x149a535c5290c15)) (q (w 0x29b618b831b090e 0x1fea537c5010ff9 0x67a538c7f90a0e 0x10e43354945928a) (w 0x29be53787fa94e7 0x3fa53ac1b31001 0xc6c2794a778192 0xfb428e44f189e2))))))) (q (q (q (q (q (q (w 0x1e7e3b3879e89e7 0x182253cc41308b9 0x10342548a7b887a 0x29fe1c683cc94fb) (w 0x2a062bf847f0cb1 0x2a0e32c81e70cb9 0x2a16231835d08b9 0x2a234cc699033d)) (q (w 0x3dc0054a878766 0xeac2544a8981e2 0x9dc3074a8b895a 0x2a3e3e286ba951b) (w 0x236633c88d90c99 0x236c28c4a918c26 0x2a4e4c187ca91b7 0x12d454ac679092a))) (q (q (w 0x277a54bc4f90cfe 0xe621b6c36d06ea 0x2a6625484a500b2 0x2a6e152895d02c9) (w 0x2a7614986050c75 0x17fa54fc3b10ba5 0x1922550c59505b6 0x163a551c5590c22)) (q (w 0xd8401c4aa58b52 0x2aa60f28aa78046 0x276a555c56f0bdd 0x2a3c3a649db8c56) (w 0xff41f989de8e9b 0x29462408a50951f 0x2ab61b9810b0931 0x17bc2f4821f153d)))) (q (q (q (w 0x1e243ce8750953f 0xdcc3c4c595092a 0x58c469851c8f3b 0x582557c07107c2) (w 0x5f43f84ab18212 0x7401c417d8faa 0x118a559c0af0156 0x12d424c4ab5867e)) (q (w 0xf4c013899a956f 0x16402883d09573 0x17e43b387a89577 0x1c143954abd8ea6) (w 0x2afe001837d0d3a 0xe0c560c5c30b3d 0x1d963cf87649587 0x11d23cfc2470bc1))) (q (q (w 0xc5438a87bf0e92 0x15741f485de88eb 0x1e7e2b3879e8e93 0x1542562c3df0bbd) (w 0x1472563c1bb0ae6 0x1f443a24ac987b6 0x1f2c33c47d18cf2 0x2b3610d82049597)) (q (w 0x236a567c4c711b5 0x1f143e54ad1896a 0x1f0e33386790f86 0x169238dc71b0629) (w 0x145a3e2c5d50436 0x1d123e3c7c711ae 0x2410247458ece 0x1f4a46bc27d0f97))))) (q (q (q (q (w 0x2b4e33c82dd0d4e 0x1bfa56ac3910015 0xa943e986ff8e22 0xb422e4ad78cf2) (w 0xa41e64ad988b6 0xd2422d4adb87a2 0x2b7e2328add95b2 0x2b861e68adb0695)) (q (w 0x2982571c3df0bc5 0x11f428f4ae588fa 0x2ba6146862295cf 0x147a575c0e702c1) (w 0x23c433c4aed8762 0x1dac3de871291e3 0xb3c0d34713862a 0x2bc62ad854295df))) (q (q (w 0x2bce3b087410899 0x198257ac36b0b49 0x2bde2bb855103b2 0x154257cc2ab0c15) (w 0x182a57dc5770376 0xc5257ec62b04de 0xbc1a347178e2e 0x2c062a78aff8aa2)) (q (w 0x155a581c3430aad 0x1962474c54f11d2 0x189c3354b058ade 0x7ac1b585a2960f) (w 0x2c2e08b82dc9613 0x2b8222fc31f08bd 0x133c2524b0d8706 0x7742c04b0f870e)))) (q (q (q (w 0x2c4e08b84989623 0xc5258ac48908b5 0x14a430447198e32 0x183c149863e962f) (w 0x85447b463f8c12 0x18863d8862091ef 0x150c2a481cf0ad9 0x2c6623e8adc839f)) (q (w 0x69a3e3c7c70cf1 0xfcc1b64b1b8af6 0x1cec18a4b1d87fa 0x1d4e3b387528e77) (w 0xe5a3b3c1370959 0x15642a14b1f800a 0x2c8e07382a49643 0x2b72592c4d50cd5))) (q (q (w 0x16c1cb4b2788ee 0x19aa594c5a10b3e 0x69a595c62d09be 0x125a596c24d0496) (w 0x149a549c6791526 0x19aa597c525086e 0xc9c45a4b319292 0x2cce063800a916b)) (q (w 0x117259ac33f08b5 0x15bc2f44b379666 0x24ce49986789673 0x233a59dc07102c5) (w 0x1a3446648cf8d06 0x22f628288bc919b 0x13ca55bc4f9156d 0x142c55744f38d12)))))) (q (q (q (q (q (w 0x2b4627c8ad0955f 0x245a59ec3171339 0x1a6c00149178d0e 0x1a7634e80028d37) (w 0xa349c6930005 0x1a5c00146958d2a 0x1a5e362819e8007 0x67a362c6c9033d)) (q (w 0x1c5418a419f8d9a 0x1b263e98678862b 0x1ac233cc7cf0cf1 0x1ef43b546b18e22) (w 0x1c463de871c8d9b 0x1b42359c7bd0d65 0x1ef436b46d18f7a 0x1b663df86d88daf))) (q (q (w 0x1b1a349c7bf0d25 0x1efc18a46c78f7e 0x1c563da87ac862b 0x1b1234ac7b50d29) (w 0x1ed438b46c58f6a 0x1c763cb876c8e2f 0xa39cc7970e71 0x1d6c39040038f2e)) (q (w 0x1ca63ad87288e43 0x1c6234dc75b0d35 0x1c1435647198eb6 0x1b7e38286de8d5b) (w 0x1a72379c7050de5 0x10d454e469d8e0a 0x1d6e2848aea8e0b 0x2aba3b5c0571375)))) (q (q (q (w 0x19fc568476d830a 0x1eb64b889128f2f 0x1ed623784690e31 0xf223dec31f0799) (w 0x1cbc24d845102ba 0x1f3433c89830e82 0x6844e247bf9596 0x160c3e7c5d3043e)) (q (w 0x244e15789228fa7 0x17b24b8c3090c95 0xd544a249bb8762 0x15842b18944938b) (w 0x2abe3548706953b 0x12aa568c69b0de1 0xe045704aeb8712 0x2d062e48582967f))) (q (q (w 0x183a53dc43314f5 0x58a5a1c60b086a 0xe6a4c8c3c91322 0xf4c1e68b4580aa) (w 0x17bc10f85d2968f 0x37c34e45d38bd2 0x5945a5c0e51693 0x2d3e17d869e969b)) (q (w 0x2d46194832113bd 0x2ab25a9c9831595 0xfc458b4b55897a 0x2d5e067841c962f) (w 0x1dc25acc31b090d 0x6542924b5b8d3a 0x8225afc4e516bb 0x2abc1884b6180a6))))) (q (q (q (q (w 0xc44461864e96c7 0x17a411985591187 0x95c5354b658bda 0x2d9e2b78a9e94d7) (w 0x2b9a5b4c5c90ce1 0x105c2314b6b899e 0x2dbe1a2846296db 0x2dc6482896702c1)) (q (w 0x199a5b9c40106d9 0x259424a85f90b12 0x2dde39783c896eb 0x154002834b07a5) (w 0x2b845bdc39b16f3 0x2dfe12b85fc96fb 0x17525c0c4350cdd 0x1f142cf4b838436))) (q (q (w 0x2e1e38c877e970b 0x2ca25c4c69d0f01 0x1c643c94b8b8b7a 0x2e3610b85b70f27) (w 0x1b1c5c7c77d0ad1 0x163c50b87429723 0xdcc193852b0896 0x2b6c0054b9387f6)) (q (w 0x2e5e2518abb172b 0x16d62da85b31289 0x177a5ccc955094d 0x16a42ef4b9b91e2) (w 0x1a743918330973b 0x2e86319866e973f 0x11725d1c6330cd5 0x1a8c2f24ba587e2)))) (q (q (q (w 0x12f424b4ba78622 0x270c3a74ba98216 0x2af655e84949757 0x17a25d6c02908c5) (w 0xeac2cf4baf8ab2 0x163c10885ba9763 0x100e39d84029767 0xdcc54a4bb587ae)) (q (w 0x1f1e1ef87c6952b 0x1c8a5dbc1d50ad1 0x13ac18e4bb98d3a 0x2ef63388bbb89d2) (w 0x1e525dfc31b0911 0x10dc5394bc18d3e 0x2f0e1f8845a94e7 0x118422d80c90841))) (q (q (w 0x16de3c885b6978b 0xcec5e3c5710a9d 0x2e3e18a8b8e9793 0x2f225e5c33b0a9d) (w 0xd7c2f44bcd8a66 0x2f46299863e979f 0xca422780110791 0x2f56299859e97a7)) (q (w 0x1822574cae90c9d 0x6ec2aa4bd78812 0x2f5e3168bd697b3 0x1552574cae90c91) (w 0x18bc3054bdb8676 0xe941d083c297bb 0x113c05b840497bf 0xeb41cc44058896)))))))) (q (q (q (q (q (q (q (w 0x19245db864c97c3 0x2f8e064800a976f 0x132638b87590991 0x1d662df83870b3d) (w 0x2dba5f2c3af014d 0xd742444b6f81ee 0x1834231843917cf 0x2f2418e4be981e2)) (q (w 0x17941d488f697d7 0x11825f6c55b0bbe 0xe842c74bef863e 0x1a7c3c04bf18752) (w 0x2fd6043800a97e7 0x15525fbc33b08b5 0xcec2b88a850576 0x2fee1c984aa97f3))) (q (q (w 0x15425fec293034d 0x14625ffc55706be 0x2ebc2a14af395e6 0x2f541d58b289803) (w 0xd142304c038a66 0x2efe18b8bbe980b 0x582603cbcf08b5 0xd8c4944c099276)) (q (w 0x303612b82a49817 0x301e2de8c0b180d 0xc42607c6010cd9 0x303c5944c118e0e) (w 0x12ac066841e981f 0x133c1c38b0f1827 0xc9c2254c158636 0x30661f8844a982f)))) (q (q (q (w 0x306e18c833b1789 0x307618b85710ba5 0x17f260fc0db1749 0xdac2554c2187e2) (w 0x309629685f89847 0x12aa613cc0b0a4d 0x107c00480cd0732 0x15c429b4c299532)) (q (w 0x30ae2de89291652 0xc72616c79b11b1 0x2e0a617c4db09ae 0x2e0e2cf85a50762) (w 0x1182618c0f31809 0x1c943604c3381e6 0x30de19e8460986b 0x241261cc2670bf9))) (q (q (w 0x30ee1ef896b92d6 0x19aa61ec02f0381 0xdac52e4c3f8b92 0x297625484ab07e2) (w 0x30f62a88c3d0a9d 0x310619d847f08c1 0x2bdc33082b11879 0x16fc2f44c438aa2)) (q (w 0xffc06f8450988b 0x31262df859e988f 0xc72625c5790639 0x153a626c47f08f2) (w 0x15d45e54c4f8aea 0x153c1ae8b009797 0x2c1421e8a5898a3 0x15e452c4c538ade))))) (q (q (q (q (w 0x295456e4c558632 0x304e60984a498af 0x12a262cc5c50ce1 0x95c15e4c5b8252) (w 0x18d4166865a98bb 0x2b061c38ac098bf 0x17e2630c6350cdd 0x151a631c7cd1386)) (q (w 0x319e32c8c658ab2 0x11d2634c2cd0cb9 0xb3c33044758846 0xc35a80ec98d7) (w 0x17ac0ef866081db 0x69a2f5c5bd0af6 0x86412746b58c6a 0x2dce1fb8b7298db))) (q (q (w 0x1f4460bc3fb182d 0x31a63158c688fa3 0x30f2637ca83034d 0x10643074c7195ee) (w 0x31d64b08b0698e7 0x19b263bc24b0be1 0xeb42524c798b4e 0x13645834c7b8762)) (q (w 0x31fe218848498fb 0x320618b831b0909 0x320e2098c7b1899 0x18325cec3df1739) (w 0x31f2642c62b04e6 0x69a63ecc4d1906 0x18c05245cf8b9e 0x320e313866c814b)))) (q (q (q (w 0x2c1a643c5cb0cd9 0x2584644c31d0b92 0x2d5c3054c8b881a 0x14cc6214b578c12) (w 0x323e0f18580991b 0x153a648c5bf0639 0xd745704c93867e 0x10c44734c95879a)) (q (w 0x32661c08c12992f 0xcc264dc3830639 0x1a7455f87230626 0x125c00c80470166) (w 0x3276226844b092a 0x23ae1a088eb08c1 0x327e18c863314c1 0x2a650c08507a9))) (q (q (w 0x1c941be4ca3810a 0xa2431247258d82 0xc72652c5f90bfe 0x2e8418e4ca78c66) (w 0x326618d8c989743 0x2e8e4b08ba30639 0x1c92476c8ed07a5 0x41c5a64ca9808e)) (q (w 0x30bc255410782c6 0x186c12d85fa9957 0x112c00c83308c37 0x170c3384cad889a) (w 0x3272658c31d195f 0xcd45e24c9d87f6 0x14c1e84cb38632 0xe4465bc5a5196b)))))) (q (q (q (q (q (w 0x325e21b8c969973 0x312265dc3370799 0x3345cb4c498706 0x2e5e1c688e70956) (w 0x1a7a65ec31909dd 0x151265fc243048e 0x592660c563035e 0x4dc0054cc381ce)) (q (w 0xf42663c135198b 0xc7c2a14cc986d6 0x333619c800a9997 0x1882667c0270381) (w 0xeac52246218e32 0xa3c216862099a3 0x33561c883d099a7 0x335e20b80f108b9))) (q (q (w 0x102466cc6290c11 0x334e669866699b7 0x4d620c81350959 0x17a266ec38307a1) (w 0x15bc4a38cdf875a 0x338e1c183cc99c3 0xc74672c5790ba5 0x33a620b845c99cf)) (q (w 0x2c32646c56f1919 0x10343044b0d862e 0x302c539831c99d7 0x77c2f74ced8b7a) (w 0x251c5a283d299df 0xcd45a34b45867e 0xeb43e74cf1862e 0x33ce2c183d10f9f)))) (q (q (q (w 0x160a66fccdf0ba5 0x2aec00547cf8f9e 0x33de1d58a5499eb 0x1d7439e874b1939) (w 0x1bbc1344c9d8a32 0x33ee38c87b099f3 0x174a67ec7650a39 0xc7c1c085430ab2)) (q (w 0x129a67fc3d307a2 0x12a2680c4630796 0x7e42ca4d03881e 0x2c0e0df8b029a0b) (w 0x155262dc41918b5 0x1082683c1bf0686 0x32459a4d098862 0x23a2685c33f08c2))) (q (q (w 0x1a72686c54f06c6 0xcdc6274d0f86f2 0x34460eb81c0989f 0x344e2bb82cf0cb5) (w 0x174268ac3ad0799 0x17741884d178636 0x1ee4383851d0c9e 0x24143e686a9125e)) (q (w 0x34663b285e48bbb 0xf4a68dc3ed09e6 0xfec2264d1d8672 0x348608f81789a3f) (w 0x116a691c3fb0895 0x1142692c335082e 0x116a4c2c495130a 0x32c2693c413066a))))) (q (q (q (q (w 0xd745a34cb19292 0xd746058b469a53 0x18d432e4d2b862e 0x34be21e831c9a5b) (w 0x149c29284831291 0x34ce317866c9a63 0x34d618e83b10bd1 0x2a623bcc7790a85)) (q (w 0x147a69bc31d0862 0x19442f44d3989a2 0x19b269dc5c90cd6 0xebc0334d3d843e) (w 0x34fe086849680cf 0x2f8a6a0c53311d1 0xd042304be38056 0x1a5c36b81fa9a87))) (q (q (w 0x118c1e584ac9a8b 0x14cc2d243cb882a 0x352617e884c9a8f 0x29341a084a307a9) (w 0x352e1a083d28947 0x35362b285670b69 0x25126a7c0190d35 0x44c34e4d5188e2)) (q (w 0x8e434b4d53821e 0x45434d4d55846a 0x138418e4d578222 0x356e28f8d5989ca) (w 0x67a6aec3a70b75 0x19826afc2350472 0x2aa65538aa903d2 0x13942718d49101d)))) (q (q (q (w 0x34460138d109a93 0x18226b0c4171569 0x14cc6b1c4390862 0x359e218841c9acb) (w 0x1eea6b4c043157d 0x33425247bb886e 0x31145284d6b8956 0x146449e84949adb)) (q (w 0x35be21c8486927b 0x35c62d083ad072d 0x241267dccfb15d1 0x7845534d738d1a) (w 0x230a553c0a70156 0x54a461c23d0ab6 0x2aca05fc14f017e 0x2ace05781e906ce))) (q (q (w 0x1f165ea85330f89 0x31446bac3630639 0x182a6bbc5331aca 0x199a6bcc2730c56) (w 0x2c5c5524d7b8c86 0x42c2828162962f 0x35fe19b831c9afb 0x2441e84d819296)) (q (w 0x30064708c009b07 0x36161a0808907a5 0x15126c3c9610951 0xe3c1e64d898eee) (w 0x363630c89449b17 0x1c9a32fc6110cbd 0x27441534d8f8d8a 0x198430882bf0bf2))))))) (q (q (q (q (q (q (w 0x2f8c23049d18cb2 0x10dc2544d9188b6 0x34242304d93863a 0x365e149827c9b2b) (w 0x69a6ccc60f0c12 0x104c3074d9b8436 0x1824149860e9b3b 0x83c4f04d9f8826)) (q (w 0x367c13e860e9b43 0x2a2c6c94d9f8826 0x155c0ee81c09b27 0x2d6c2984da38a9e) (w 0x2934218846096b7 0xcec6d14da58682 0x1694566859e9b4f 0x36a63718592959b))) (q (q (w 0x364a6d5c3630aa9 0x1fea6d6c45d150a 0xcfc2ab49d593aa 0x1ffc27d89d49b5f) (w 0x27344bd808f011a 0x27344a9897a9b63 0x4c41e587fa9b67 0x1ffc27d89fd1b66)) (q (w 0xf2e6d889cd12f6 0x13f400584a30ff1 0x27f40bc81330ffe 0x15226d8c9cd0796) (w 0x36c44f44db3863e 0x4cc4b684ac9b63 0x3cc27d89d5071e 0x36d619d831c92db)))) (q (q (q (w 0x36c44f4896d0ff1 0x1ffc27e89fd139a 0x3bc3fd496d8796 0xf2c4b6813102f2) (w 0x1ffc27d89fd139a 0x25b619f8da28797 0x1ff24f4c38d0b49 0x1ffc27c89cd12aa)) (q (w 0x6d40d689e093fb 0x19b41d884ee9b63 0xa4c32d4db78cde 0x128c4fd4db98502) (w 0xf2c4e6816913fa 0xe3c1e844a38ffe 0x10546a5800b13f7 0x27340b887fd1b5a))) (q (q (w 0x1ffc27c84a30796 0x27f636b86968947 0x17f26ddc3050fe9 0x1bac1154dbd8f46) (w 0x370613182a29b7f 0xf4a6e1c33f07a5 0xdac2ca4dc588a6 0xd8c1af84609b8f)) (q (w 0x128e251897a9b93 0x8ba4bdc3890015 0xa42ab4dcb80e6 0xcec2304dcd804e) (w 0x3746218831c9b9f 0x128a6e9c94b0639 0x1fec1e589cd02e6 0x137425543cb89f6))))) (q (q (q (q (w 0x2407f44a3824a 0xf2c3ff40ff800a 0x13ee219841e8797 0x361a4e6c1b31119) (w 0xf4a6eac31d081a 0x361a6ebc5d306be 0x376618c84d51702 0xf426edc56f0aa1)) (q (w 0x23c3e44ddd8756 0x378666885249bbf 0x25226f1c3371b55 0x2c8432c4de5866e) (w 0x37a61af834a9bcf 0x37ae34986d30371 0x17ea6f6c35d0695 0x15e42f44def8a56))) (q (q (w 0x16842e281a69be3 0x2a0c491829105be 0x31345ab4df38cba 0xb7c2d2866f093a) (w 0x37d631386090c16 0x37de4918d750cb5 0x18240678df31bea 0x19b26f9c6270c16)) (q (w 0x17143364df58b86 0x19745418291034e 0x37e46b18df29bf3 0x37ce313860b1bea) (w 0x6840ef85ef0ba9 0xc741b1865b05a2 0x37dc16f8d790b42 0x182c30480cf1be6)))) (q (q (q (w 0xeb42d24df59ac6 0x114c1a34df78b42 0x8140028cb91b46 0x68c18b85bf0b02) (w 0x37dc16f827d034a 0xe2c1024df9819e 0x69432d8df90b3e 0x37dc16f827d1246)) (q (w 0x182c30480cf1bea 0x1cc04087d89beb 0x20a403787de9bf3 0xf8c2f24df99bf2) (w 0x37f604086c29bf7 0x11324e6c9cd1085 0x133c2554dff81ce 0x4244094e01870e))) (q (q (w 0x2072701c84f1052 0x381642d88330212 0x1682703c109102d 0x297c32e4e098b82) (w 0x37d63058df51506 0x13d2705c0e71535 0x383628f85270286 0x1782707c3df0789)) (q (w 0x1a245624e11847a 0x384e34d86dc958b 0x385624f84330841 0x385e3058b43123d) (w 0x155a70ccbff068d 0x14cc2a84e1b8a66 0x387e219841c9c3b 0x1682513ca270c75)))))) (q (q (q (q (q (w 0x289c31c4e218b8a 0xf841f6886c8c73 0x12d425b8822944f 0x215425b88109c47) (w 0x1a7c3b8852e9c4b 0x38a61b983c29c4f 0x1d42715c4171471 0x2dde24a831f16ee)) (q (w 0x222a716c40b0639 0x388e7118815098e 0x2282516ca2d10dd 0x38be3098617153a) (w 0x1fae3f786130fd5 0x1742718c52b1089 0xc6427a45d18762 0x388c4de4e33862e))) (q (q (w 0x388e7198524937b 0x19ba71ac5a91061 0x3e22e8c66d0ba2 0x2c4271bc45d15b2) (w 0x2c4632d865d06c6 0x74414583a51389 0x178433385df0426 0x5ec29349c58cfa)) (q (w 0xd6c00780329c73 0xce1ef851a801f 0x38ee6b18a7b0a3d 0x8f471ec55b0bc1) (w 0x15f44d985509c7f 0x390e12681a69c83 0x19c2722c7110d2d 0x16409c4e478b7a)))) (q (q (q (w 0x392e31a866c9c93 0x1262726c5bd0cd9 0x1c1a44e4f86e6 0x2e6a728c421178a) (w 0x359a5cdc67d0b52 0x2be46fa4e53989a 0x13643354af98a66 0x79c1b185849cab)) (q (w 0x7d42c841e78cae 0x395e25a882a8caf 0x39661b1835d1191 0x396e1a380070839) (w 0xc7272ec3930015 0x81272fc5bf0ae2 0x15d418e4e618602 0x399615d84609cc7))) (q (q (w 0x2a733c38d07a1 0x1a144584e699ad6 0x25024c9c993112e 0x238c33c49418d1a) (w 0xfec4c248e38a56 0x202423687fe930b 0x181406782809cd7 0xfc43074e6d8526)) (q (w 0x39c673587fa9cdf 0x2b72739c373114d 0x365a73ac45b06be 0x117430480c7056e) (w 0x365e5a18d630812 0x17ba6ebc3171bad 0xd7c3304e778af6 0xc144134e7988b6))))) (q (q (q (q (w 0x6344164e7b8602 0x1492488c9110fb2 0x292c2934e7d89a6 0x3a06040883c9cff) (w 0x3a0e38d80750d39 0x1eea31bc6370639 0x33470a4e8588f6 0x19e02780669c2b)) (q (w 0x2c92007c1cd001d 0x141458941cd8c5a 0x290633e8a409627 0x347a592c5091bfd) (w 0x140c5564d1f8a02 0x2ea62828ba8955b 0x2d5259dc50b1675 0x14144864b558a06))) (q (q (w 0x305e2818c16921b 0x330a623c509188d 0x13fc6b94cc38a12 0xce34480329ae7) (w 0x39e26ffc6831c7d 0xc6c59e4e3f88fe 0x2e763448b9c967b 0x23923e8c5030fa1)) (q (w 0x19ec54848e58d06 0x1e76281879c9523 0x2cfa5e9c50717a5 0x1a243e34b3f862e) (w 0x38463448e108f8f 0x2d32717c6151c5d 0x26543d64b4d8a12 0x1efe28587be8f5b)))) (q (q (q (w 0x32724cac68716c9 0x1404a4b6589f2 0x1c08040938126 0x1a243a4409581fa) (w 0x4062808d2281fb 0x383a3a4c47f1965 0x13f40194c9d89fa 0x1f1e27e87c68067)) (q (w 0x30aa54ac5031529 0x14044c24c2b862e 0x2e4e2838b92930b 0x2fb2461c68b1185) (w 0x2d0c5194bed8d06 0x2eb60128bac9467 0x2bfa691c4af0951 0x251257fc8c90a66))) (q (q (w 0x14ac2a24e0f842e 0x21cc1f087ee9cf3 0x3a2619385469d0f 0x2282745c7710a61) (w 0x1182746c873064e 0xb345774e8f8692 0x15445ff858495df 0x22842ad88b09d23)) (q (w 0x149452285269d27 0x25845754e9594da 0x10c34d4aeb9baa 0x167c02d82049bab) (w 0x2fcc2b54e978b42 0x3a6e1928a8e9d33 0x3a763f183e310cd 0x3a7e2d08df70ba9))))))))) (q (q (q (q (q (q (q (q (w 0x3a8644c855b1149 0x165270cce190aad 0x10d422e4ea386e6 0x3a9e062813a9d4b) (w 0x1a21b3c3670071 0x18e46434069876a 0x13945254ea98b96 0x3ab601680fa9d57)) (q (w 0x272757c6131011 0x10d431e48fb91f6 0x1c0e49387028c7b 0x212a758ca510a3d) (w 0x156c3254eb38c26 0x3ade20986089d6b 0x12aa75cc41315b1 0xe4c3b34ebb825e))) (q (q (w 0x32fe65f871a8ecf 0x19ba75ec6390cd9 0x291270ac7051c2a 0x291622e846306ba) (w 0x174475e8d170c75 0x3afe1a285549a2f 0x3b0631984370cb9 0x12b2761c339079d)) (q (w 0xfc46914ec586d6 0x3b1e19388289a47 0xf22764c2630549 0x28fa765c9050e62) (w 0x1fda766c05700b6 0x14143f9830305e6 0x29bc52584e50fe2 0xc0c3fb4ecf8ffa)))) (q (q (q (w 0x342e685800a9da3 0x134c769c2fd0fe1 0xf2c268880b1dab 0x3b66168865c9daf) (w 0x3b4c76dc1910a4d 0x14143f983cb1d9e 0x1182767ced70ffa 0x11ec29383d302de)) (q (w 0x3b3c4058949066a 0x1ff453785050fe6 0x1fda0b7c3cb1dae 0x3b5e1818ecf85da) (w 0x202c3fc850b0fe6 0xf2c0b78a6509a2 0x21a40d9883c82df 0x3b7e08488149dbb))) (q (q (w 0x195a770c163121a 0x243a371c22b0dc6 0x30f26d4c1f51b52 0x189c32d4ee38ade) (w 0x3b9e5c3856c9dcb 0x21fa774c52b1101 0x3b7a775c86706e6 0x286c1514edf822e)) (q (w 0x98c29581b30cae 0xe8c2148b869437 0x17ec1a981d30ada 0x15142a485950bfe) (w 0x14ac0fa8a1b0456 0x1bec50b88e1129e 0x98c15186f70f46 0x194c64346f78366))))) (q (q (q (q (w 0x286e07387fa8df7 0x2e1e41d81f5108d 0x2372776c68512d5 0x45c4064eef8d0a) (w 0x286c3fa4ef1821a 0x3bce4c18aac9437 0x3bd611689071219 0x3bd2352c6a51af9)) (q (w 0x36fc3644ef780de 0x212c0d9889e9b7f 0x3bee2098dac9df3 0x3bf61af83631299) (w 0x31c005838f1ce9 0x3ae44a6860d0a96 0xc74668843d14f6 0x2a2c77d8a3f1dfa))) (q (q (w 0x264277fc4130952 0x39c15349918a16 0x8ac0208da09e03 0x18445354f03845e) (w 0x1ddc325891d0a8a 0x2f72535c7b90d42 0x7fc7104f0584e6 0x3c1e13082a89c43)) (q (w 0x67a1dac3b50ba9 0x3e2784c1cb051a 0x3c2e0048005059a 0x3c364a086351331) (w 0x2ea2787c08110cd 0x1942764ba98e9a 0x2262788c14d0292 0x8bc48788470366)))) (q (q (q (w 0x9460ef82509e27 0x3c5634586871155 0x18325b1c2c516c5 0x31c22e427784ee) (w 0x3c6619383c69e2f 0x3c6e110821f0155 0x3c7608b806f02c5 0x1c6277bc1f51ded)) (q (w 0xbdc5a74f1f897e 0x3c8602081fa969f 0x3c8e26184bf0e35 0x3c861158f21045d) (w 0x3c7a564c4731591 0x187c7134f1f8986 0x75474c461f8c26 0x8b400981b89c4f))) (q (q (w 0x35ec28b4e998456 0x3c9605d84029af7 0x399a793c42513bd 0x1b4474c4f2980d6) (w 0x1ac1e94e998d2e 0x285620c8a149e57 0x3322796c0890f91 0x285c2c84f2f80d6)) (q (w 0x3cce1c78be29e63 0x27ea79ac38d15b5 0x44c3474f37810a 0x3cee2b7865a9e73) (w 0x339a2dbc6c50b6d 0xe0c2d146c5967e 0xe1c2d14f3d8b7e 0x9246fd4f3f8b7e)))))) (q (q (q (q (q (w 0x183c5a1841c9e83 0x3d16071868e9e87 0x32fa7a3c403092d 0x11c438d4cbf87ca) (w 0x3d2e3a68aac9e93 0x18927a6c4b71a7d 0x184461044298852 0x30862bc85ee8c4b)) (q (w 0x19ba7a7c6111419 0x19a432c4f518c4e 0x3d563418eb49ea7 0x1a3a7abc4b712d5) (w 0x14a432b4f5983e6 0x15241a9856c9eb7 0x6941684f5d8a8a 0x26dc1d8831c9ebf))) (q (q (w 0x6ac1514f618bda 0x98456942c7858e 0x5741544f63821e 0x6ac4f04f658462) (w 0x3d947b4c1b11ecf 0x3d8c569811305e2 0x1b2437f86eb05de 0x37407189e085df)) (q (w 0x3ce60878f3885e3 0x1a5a7b1c5a90bc1 0x3747a24f6b9e72 0x3db623985169e8b) (w 0x372a7b7ca510a4d 0x13945284dcb8366 0xc727b8c5250a4e 0x10a42ff4f738b92)))) (q (q (q (w 0x1ecc29684298bf6 0x3dd634b869f0d9a 0x17ea7bbc5331be5 0x1dbc0cf852d0c2e) (w 0x1ec03a869a9ef3 0x3df60f6822a9ef7 0x19ba7bfc0cf04f9 0xd5c2b54f818c5a)) (q (w 0x84c10b85e30bc2 0x3e0e2de85ec8ad7 0x299a7c2c1930a49 0x3d827c3c07f00f2) (w 0x3dec0cf4f89886e 0x3e36483822c9f17 0x357a70cc5331c31 0x18a46754f8f9e3e))) (q (q (w 0x86410f85a299d7 0x3e4e00b80ec9f23 0x17b42f785cd1895 0x312e03180aa8b9b) (w 0x19d27cac2970cd9 0xb2c47c4f97895e 0x3b941b18c8e9f33 0xd8c5dd4c8f8d9e)) (q (w 0x3e6e3678ee51ea2 0x18d42c083630cb9 0x1cc1e24f9d98be 0x3e861378bdc9f3f) (w 0x10b43114fa38a66 0x16ea311c64b0c9e 0xe8c2dd4bc19782 0x3e9e2b885ee9f4b))))) (q (q (q (q (w 0x16ea7d4c36b079d 0x10a27d5c3a30f2a 0x36c434f82670f66 0x3ebe5108bbc9f5b) (w 0x14ac5658a190b29 0x1a7c3c08f5c9f63 0x3ed6243851e9f67 0x149a7dbc4d316b9)) (q (w 0x24327b0cb2f1ec2 0x3dec6af4fb98102 0x3ef62be831c9f77 0x1a1c2ad89711c79) (w 0x3efe1b98a0092e3 0x148a797cf2f0b25 0xb144074fc194a2 0x9b6568826c9f87))) (q (q (w 0x2b4645884b51111 0x67a7e2c23b140d 0x15cc2f74fc79aae 0x59448382309f93) (w 0x3f2e34d8d5e920f 0xc42136c0b904d9 0x1c0c17f4fcd848a 0x542381c28705ff)) (q (w 0x171c2d14fcf809a 0x3f46300865c8b8f 0x1a5a7e9c3270e01 0x181c6fa4fd58582) (w 0x7fc2e346058c0a 0x1f7c1ef87e88b8f 0x1ec6ab4a27944e 0x10dc1b184849faf)))) (q (q (q (w 0x17ba7ecc65d0cb6 0x20927edc57b049a 0x27d43fa4e819d02 0x3f7e50d87f29fbb) (w 0x2040b24fe18882 0x1d4c22284969fc7 0x31be3138c6e9fcb 0x2afa7f3cc9b0b3d)) (q (w 0x6cc4af4abf8742 0x3a0e03d8e8292bf 0x35f42008425073e 0xd5447a84970932) (w 0x25ac36488db1306 0x3fa608584b71596 0x236c4828fe516e1 0x3fae2ac85ee9fcb))) (q (q (w 0x2f8602d859b17c1 0xca571c23d15c5 0xca3b2cae30eca 0x1f8268cc3df1a32) (w 0x20e27f6c7ef096a 0xbf44564e579cae 0x24c44814fef903a 0x1a3c3c74ff18066)) (q (w 0x3fd67a58d7c9fe7 0x130626284c10e35 0x21da262c4710d81 0xb2c5a748778d1a) (w 0x125405d868e9fef 0x1fc03c83bd0932 0x3f9608b8fe49ff3 0x7ea7fdc11716e1))))))) (q (q (q (q (q (q (w 0xba40cf4ffd9c26 0x3ffe38c82c90596 0x2102800c56f0cc1 0x35f243ac87501ce) (w 0xe9c5c6500392ce 0x92c6254b8d8cce 0x40161a883309897 0x260c803c39f0931)) (q (w 0x40262598acb12d6 0x4ee00280070275 0x22c2805cb4f1e45 0x4f2806c82105fa) (w 0x20ea807c005000e 0x1940a55011822e 0x4056319865ca027 0x229277bc23b1ded))) (q (q (w 0xe7c65449f793ee 0x405e17587d69953 0x320a80ccf451aa9 0x8f45b1501b8b8a) (w 0x9347e4501d8d0e 0x355c06f8b70a03f 0x17ba810c07b1ef6 0x6e22bec24d0afa)) (q (w 0x8b2368cd550da2 0x1adc08e502383da 0x1ade05d811d8d2a 0x125a7b6c3db1ed9) (w 0x3a225b9c49916e6 0x287c2c94e898366 0xb14236864ea04b 0x16a443650278d1a)))) (q (q (q (w 0x3f0c410502990d6 0x20f416288709f87 0x40b626e8670a057 0x17fa817c18b1025) (w 0x220a818c26307f6 0x1a6a819c8a7096a 0x2a3a81ac1190236 0x3f9a81bc3d707b6)) (q (w 0xf3a7f3c31d0b86 0xfd44ef503980d6 0x1a74804871aa077 0x1d403d815b02ba) (w 0x113474d844ea07b 0x2ba62b08ae89d37 0x1a7425887b10e36 0x37c3cb88db2042))) (q (q (w 0x1ec03a8e9b02b6 0x1d0435487b708da 0x5648034e9b8f9a 0x3a6c25988db0a2e) (w 0x1aa4565875d1306 0x7d45854e9b88da 0x401e2e48b389617 0x125a810c4b71559)) (q (w 0x40fe1fd8d1f02ae 0x410608a83790935 0x2042821c1e313b1 0x39e2810c8592042) (w 0x305c44c50458366 0x3c743f3504790d6 0x1f7a824c8591062 0x217a78ec8291e3a))))) (q (q (q (q (w 0x412e42b885b1d6a 0x413625b893b1af9 0x228a827c1c11d21 0x20e2828c85b03ea) (w 0x209a829c861121a 0x2ac282ac84f0102 0x169c48050578302 0x4124441490183d6)) (q (w 0x41667ec866ea093 0x1fca82dc1870fe5 0x1ff43fb905d9f72 0x6043f8505f8ff2) (w 0xc9c44d50618fe6 0x41961668d2ca0c7 0x131e40984c710e5 0x35f2833c0810ff1))) (q (q (w 0x208c43990698102 0x41b61ef8804a0d7 0x41c628d906f8ff2 0x5240a7843f01ad) (w 0x41ce6b18b56887f 0x1b3c6b1857f0909 0x10bc67d457f9dca 0x41de2de8e96a0eb)) (q (w 0x12ac25686071705 0x41ee1ef88dca0f3 0x118a829d0531115 0x45c445454d8a9a) (w 0x415c3f8507d90c2 0x1bc7f650578fee 0x41fe68684609fdb 0x3c764278f1d10c9)))) (q (q (q (w 0x229a83fc33f20fd 0x251a840c86103ea 0x23a459a8c1b1e66 0x3cce748833f1a1a) (w 0x1bac118804502c5 0x1d448286c912ce 0x421610185a4a107 0x21924e9c6a913a5)) (q (w 0x5840409055022e 0x34f42e8508782ca 0x11745f384629a7b 0x2c463138b1097cf) (w 0x214a844c55b13a5 0x3a9431d4e259c4a 0xc7c58a463b9426 0x17b41d68b469427))) (q (q (w 0x36ba58ac33f128e 0x8dc0cf4ea59572 0xf941f49074846f 0x3bbc46d88e50f6e) (w 0x1fe283ac55b0d52 0x23c46fd508b87be 0x3dec37848f1847e 0x346e11f8d1a9bf7)) (q (w 0x423655888bd1029 0x1f0a52ec52b14b9 0x78c2a8508f8b52 0x248411650918376) (w 0x20143e387f89243 0x206c7df8812a127 0x1cc4385095902a 0x7a41b350978fda)))))) (q (q (q (q (q (w 0x1a6110806886cf 0x3f82110c2210769 0x141c78c43b58536 0x38a62818e288a0f) (w 0x3d3278cc68b1e81 0x14148204f4189f2 0x240e34589029e9b 0x38f2564c4fd1591)) (q (w 0x1a147b64e3d8d06 0x3f8626f866e9edb 0x382a754c1a51d51 0x13fc6044e0b8a12) (w 0x6760ce856a89ff 0x37f22b5c68d1fe1 0x13e48264c098a16 0x3b2e2818eca9bfb))) (q (q (w 0x41a7f8c67f11b5 0x140481f41078a12 0x14263428d7a8a03 0x33fa6bdc5031ff1) (w 0x13e47f44cff9cce 0x3fa6299860889f3 0x3db2564c6851591 0x140c72744fd89fa)) (q (w 0x3db63168fe09c9f 0x2b8a68cc6891a31 0x1a1c7e24ae38d16 0x2d8e3438b629f8b) (w 0x1d922e6c24b0b99 0x6046fe47658d16 0x140e2818b729bfb 0x233a0c0c18109f1)))) (q (q (q (w 0x13e64368869145a 0x28b65d680291b29 0x2dd25b9c5a9111d 0x202a5bac9830f46) (w 0x3b1c4174d958c26 0x3f8608487f09d8f 0x12f642984bd1021 0x3a520bec17d0fe5)) (q (w 0x29b653685271a52 0x2146428846d10a9 0x2042001c00319f1 0x2b3e4308855159e) (w 0x21f644b846d10f9 0x104c5878a4b15b9 0x27162da89c499f3 0x3cca694c36b00b9))) (q (q (w 0x324c6d7907f03ba 0x3cce20984a49d2b 0x2e925fbcbf70639 0xcfc7524ba588ca) (w 0x3fe660e831c9d4b 0x20443ee806f1af9 0x29ec31f503f90a6 0x1b4c00081b8a083)) (q (w 0x38f2000c6c71236 0x2ee419746c798f2 0x21ec23688909773 0x214442f4c799156) (w 0x36c5f7854290a3 0x201c4018ab10a56 0x2ac623287f10fe6 0x2fa25f7d03f104d))))) (q (q (q (q (w 0x2fa620b8cd704f2 0x6624b9c0f112e5 0x40fe05680a900c2 0x202a0edc1db0389) (w 0x41fe3fb904d85da 0xc1482d50998602 0x427621e860ca137 0x13de52284f7056e)) (q (w 0x35aa84fd00b11b5 0x2e0c6b550a1871a 0x4b465550a3871a 0x37fc2d386729957) (w 0x374e19a8dd2a14b 0x4292853c30320b5 0x236c3cc8611095e 0x1fca852c6a911ca))) (q (q (w 0x12bc57950a99ff6 0x2bce25684ab07e2 0x335267eccfd0bc9 0xb2470750ab810a) (w 0x240c6ff83e50596 0x1aa43838799122e 0x42942388473047a 0x1fec66b800a922f)) (q (w 0x2b32707c46508da 0x245c40050a5871a 0x2a248bd09b2132 0x1fea0edca0f03b6) (w 0x42b6232846d08ba 0x201251dc9ff1476 0x415c3f94917922e 0x22f43fe505781b6)))) (q (q (q (w 0x42be06d87f30fee 0x42c606d8b710fe5 0x20a2859c4090c19 0x137425450b5830e) (w 0x42e60c3882ea16f 0xc4285dc18b0fe1 0x1c1c04c83eb1ffe 0x245c40440998d52)) (q (w 0x42f614181a69fff 0x208285fc2e90d3d 0x9e463950c189ba 0x236c5d2849698e7) (w 0x36c5d2c9050ea6 0xb9c13550c396e2 0x2abe55789bea18b 0x108418c84311d1d))) (q (q (w 0x37c19289de9d1f 0x431e68f810101ca 0x32d2864c7971015 0x84c1884cb580b6) (w 0x1c1c25988af1c5e 0x236c3cb89d311b2 0x158484f4e2f8d52 0x184c54886490596)) (q (w 0x243284fc7cd0f72 0x431c41450cb9d36 0x3ee441750c7982e 0x85c5e050cd90d2) (w 0xb24165852b0cae 0x22bc71790331142 0x1e5c5658a1910c2 0x1fca867c8db0966)))))))) (q (q (q (q (q (q (q (w 0x42c43fb90d1822e 0xf4286ac0f521a7 0x417c29581f51b8e 0x1fdc486806b1006) (w 0x24144b383050fe6 0x20044038acb1432 0x42be07a90ae9b8f 0x41da6e3c3011b8d)) (q (w 0x436645790d798b2 0x436408090d71d19 0x236c3a284af1972 0x11b429b89050f2e) (w 0x3a3c51c50d78ff6 0x2465c90d51d1f 0xc046e390d70a6e 0xb2c7e64dc79ffe))) (q (q (w 0x12c425980989f9b 0x259c43087ef20a6 0x24143cb88db1dde 0x226411d890e8133) (w 0xcb400a83ef10ae 0xc5439a8a8f17a6 0x113c226834f091a 0x41541e4432d8ff6)) (q (w 0x432c418473586e6 0x1eac57486c097a7 0x39ec07280df0d1e 0x229c58588388f57) (w 0x2b4c248902495d3 0x2f4c248c4af03ea 0x24144b387ab15d2 0x2b2c50c86c90d4e)))) (q (q (q (w 0x12c43e687b90f2e 0xc1423688db0966 0x2264585882e8f57 0x3d0c12b87ab10ae) (w 0x12c4259832d060a 0x1bac35388db1dde 0x1b2423687310e8a 0x242eb87fb120a)) (q (w 0xcb629a85f30076 0x1c646af8ff70621 0xbdc54b83710e36 0x200a1b8c6a90e0e) (w 0x95c24847ab952a 0x2f4e5a0831c8923 0x1ac70b81db0579 0x264829825700c2))) (q (q (w 0x259c29a8ae91046 0x1e5c36486a7120a 0x412204cc8db096e 0x77c12682bd0922) (w 0x17bc2e58a0f034e 0x3e845e98dc90bd2 0x236c86987f70132 0x24144b385351ffe)) (q (w 0x213a04ccacb1432 0x21845e98cf10e6a 0x2414398885906e2 0x2d481e41db863e) (w 0x2ba441c90531ff6 0x1b24353890512ce 0x2e9408b88308923 0x2f4a1b8c4b506e2))))) (q (q (q (q (w 0x45c414873599e2 0x390a574cba5152a 0x2f3c2f78f1d0b96 0x38a45e98dc919e2) (w 0x1cc44b38ae90a1e 0x1194230831f120a 0xdc42488fa11006 0x42b423083f103b6)) (q (w 0x11942388473215e 0x259c1828d970132 0x371c1968535120a 0xc4204ccfff0602) (w 0x2e3438c86451abe 0xbdc54b896b073e 0x1aa43e08707096a 0xfc40edc47308e2))) (q (q (w 0x24144b390af215a 0x1fec7ff85870bae 0xc0404c879708da 0x2a8c494432d9016) (w 0x236c3dc84af141a 0x32d42d143718f9a 0x2f3c1a48aa38722 0x11b43fd90af08c2)) (q (w 0x24141b8896708ca 0x2647ff832d0b7a 0x3d3441440998602 0xfec60b9047218e) (w 0x20d47dc886e865b 0x243441a432d865a 0xf4418f806b0202 0xcb4866486f968e)))) (q (q (q (w 0x1fca196c7fb10de 0x21be1e8806b121a 0x283c15e82bf0621 0x2f4c6e485ef0466) (w 0x3a3c51c80cf0816 0xe6c19690d310de 0x12c4259830516d2 0x175c8678519095e)) (q (w 0x1aa43ae87071ffe 0x24143a9874512ce 0xcb618080990fee 0x20d441889eb16e9) (w 0x124425a8ba5022e 0x43445d244919596 0xc74205800a906b 0x20d641a84af16d2))) (q (q (w 0x124441a8cb320bd 0x42bc85683f1060a 0x11b423884730ff6 0x259c3fb832d08ca) (w 0xc0404c8fff120a 0x420c74d8b4c865b 0x259c193853f1052 0x2d1c3be8bb7120a)) (q (w 0x192418f83150e36 0x18442258317069a 0x2d0c30583f117a6 0x202c00582790c1e) (w 0x3ffc2eb87fb060a 0x12c425985f30a6a 0x1d143cb875d0a32 0xcb435487b7120a)))))) (q (q (q (q (q (w 0x105c31f43158132 0x232c54244918016 0x365c869849117a6 0x2647ff8315060a) (w 0x383c180832d0a6a 0x408a18ac32d0132 0x1c646af869f00d6 0xb2416583d30e36)) (q (w 0x38bc18f834f1d1a 0x12cc45788610202 0x1e5c3a286eb0962 0x241436488db11ba) (w 0x3aa483b449188da 0x218408b88388efb 0x2b341b58a970936 0x42bc85683f1060a))) (q (q (w 0x1fec48289670ea6 0x432429b877d0922 0xc0404c85370efa 0x4322248cfff062a) (w 0x1fec236837108da 0x2c5f483151ffe 0x26604c850d0922 0xf3418b83ad0b05)) (q (w 0x2643fe4315968e 0xdc606f89e08133 0x215c248c2ed1141 0x25cc72e84ac906b) (w 0x21be232846d0ff6 0x20044038a5d1005 0x29764d981c4941f 0xa04574c2930cdd)))) (q (q (q (w 0x236c2578a0e974b 0x28643e689c30132 0x426429b877d1596 0x415a5dbc3011ffe) (w 0x2fa625490ad09ba 0x2ac4295864318c5 0x1fdc40088071006 0x1f343bb890512ce)) (q (w 0x19145bf82bc9563 0x37244b04b7f857e 0x2dfc40f4dc78bde 0x29746e382330622) (w 0xfc450784dd20ae 0x11b43fd830517d2 0x259c4e18a19176e 0x24143e68acb0e0e))) (q (q (w 0x14dc7ff877d0d52 0x207e04c90990602 0x20d63fd83271069 0x3a34507c2ed109d) (w 0x1d14225883512ee 0xc043fd846d120a 0x12ac1f884190826 0x25de04c881f0952)) (q (w 0x415c29a84d70c7d 0x104c22e886f01ea 0x119423689670ff6 0x207c18088db120a) (w 0x21be4bb84af0132 0x1c1615e87050cdd 0x36c61682bf14ba 0x24143a287fb089a))))) (q (q (q (q (w 0x11b425483f10826 0x21bc25484130ff6 0x25de7ff8099103e 0x104c22e80f517d1) (w 0x259c232846d0ff6 0x25dc257890511b6 0x26440f886f0602 0x42b485787fa903f)) (q (w 0x427c445486f88da 0x221e8678881110e 0x108418c831b0fa5 0x259c443886f019a) (w 0x3ffc2eb8301120a 0x268456747d3903e 0x25de09688878a1a 0x221e0058129110d))) (q (q (w 0x2ac2567ccc712ee 0x40c85890ad07e2 0x4cc096846d0ff6 0x11b43fd89730016) (w 0x1f4c6638acf08ca 0x280c40f47d3903e 0x1ff2558c7d30a6e 0x207c5588a3b2192)) (q (w 0x14dc50188869477 0x1fec4b9800a910f 0x280c443846508da 0x207c3e983011476) (w 0x1dcc6d947d38a6e 0x1df419687fc8ee7 0xc047ff87d30a6e 0x129450e866e865b)))) (q (q (q (w 0x236c257800b00b2 0x221e3e9832d103e 0x287615f8a5d0579 0x12bc06280cb185a) (w 0x3ffc40f888711b6 0x385415e48878fa6 0x29746168a3b857e 0x33d454c81032162)) (q (w 0x19ba558cb6912aa 0x25cc5f38acf8872 0x12bc55880c5019a 0x221c286881f11b6) (w 0x221e7ff87d3065a 0x17bc1198a3b0621 0x2da418e8a5d1b92 0x1174383849f080e))) (q (q (w 0x1fec4aa90b10d52 0x40c443846508da 0x1f4c1968fff103e 0x14dc3e983010efa) (w 0x334307432d9ffe 0x2aec82f47d38196 0x1b2447a8305027a 0x207c3e98301103e)) (q (w 0x207a443c535065a 0x2a4aac887198a 0x1c124bbc46d12ee 0x113406d8c2d057e) (w 0x2c02c84a507e2 0x236c3a084af14ba 0x1fec4bb846d0f9a 0x3ffc40f888712aa))))))) (q (q (q (q (q (q (w 0x255617587f08e0b 0x2a34005812d0fee 0x221c3e987050826 0x1c1640f832d0a6a) (w 0x3062443ca1d11b1 0x12bc26384a5106a 0x11b43e688db0e82 0x1292263ccd50ff6)) (q (w 0x16fc263841309ee 0x15c09685a30b7a 0xc04005805900a2 0x1c147ff881f0a1a) (w 0x221a04cc099065a 0x33430690ad0c22 0x3ffc04c80cb018a 0x1f5204cc32d103e))) (q (q (w 0x393c414432d831a 0x20ac72b84c79062 0x26684d809889ef 0x2022382ca7b09d9) (w 0xffc81d481f8132 0x221e12b8e6e906b 0x2e824bbc38114a1 0x28ac3fd4a1d9296)) (q (w 0x2b6a51dc3051457 0x369418e8a5d8702 0xf2c51d80f7147a 0x2ac6525851e951b) (w 0x1fe25bfca4b0795 0x542285c7f30a16 0x2a342854bb7825e 0x217417688ae951b)))) (q (q (q (w 0x2a361828a8c90bb 0x193411780730fd5 0x1ee438386e109f2 0x28c433b83110e12) (w 0x168c7c8820489f3 0x1fcc28287fc8fd7 0x2a361828a8d0a0b 0x1c6d284211499)) (q (w 0x28b60038a2c97d3 0x306618b85c31661 0x181c2aa81e70579 0x5bc28f4cc59b5e) (w 0x33d6546800a998f 0xf4a6e3c62d2165 0x2b9c31f4e0f80aa 0x356e6ad81969c2b))) (q (q (w 0x183a70bc9890795 0x1f72717c279082e 0x331c1e54e5da02e 0x28f47168a369cdf) (w 0x133c5bf4a378702 0x25cc51c8a371ad6 0xf2c67a80f1082a 0x28de2828a2b151a)) (q (w 0x2dfe1c78abb0955 0x291c18e4cf5946e 0x133c51b838f1456 0x28de1e58cf5099a) (w 0x142a67ac3890949 0x32ca51bc505146e 0x4c46814e2d88f6 0xc6c1d68c129a07))))) (q (q (q (q (w 0x28de1828a369cf7 0x11f423b847b17a5 0x3a3e1e58e171d1b 0x4de1c481370955) (w 0x2546481823d12a1 0x33525bfcb7f1cd1 0x2a245b64cd5811a 0x3a925b6c5390016)) (q (w 0x149458a80a3060a 0xe046718b6d11d2 0x11f423d8a4b19a2 0xcfc1e980551a16) (w 0x28dc54683cb128e 0x23a251bc50b1476 0x23a620984530a72 0x28da51dccf51531))) (q (q (w 0x39942aa4a37860a 0x36c1524a8d8676 0x33d61c08a4a96db 0x1fd2734ca370fe9) (w 0x114c1e64e9b858a 0x142c1e58cf5094a 0x142e51583cb0a3e 0x2d141d68d110bd9)) (q (w 0x28ae4a38daf1b86 0x292a282c50b0a09 0x16fc525450b8706 0x11ec28589470b06) (w 0x28ac74a4ea58a3e 0x3a341e54a2b8a72 0x3fde0bd89949e3b 0x3fda5cacd6b1729)))) (q (q (q (w 0x38527fbc947075a 0x14d478e831508a6 0x11dc2328ae71fee 0x38561e585251496) (w 0xda44d980210381 0x14127fbc5710aaa 0x794168450582de 0x405e3308659052e)) (q (w 0x408e4a383ab1689 0x36b25cccb990a09 0x2e641c4800b0262 0x28dc6d1845708a6) (w 0xf2c52585390a0a 0x115e0b685048713 0x64c42e909713b9 0x217c45283cb0a0a))) (q (q (w 0x39a44fa899510bb 0x115c2558303075a 0xe241a285570352 0x1414292817b08ca) (w 0xf2c5258b690a72 0x2776176883a8713 0x21325ccc4570955 0x2e624eeca3713ba)) (q (w 0x2da429283890f9e 0x22821c4c3cb1496 0x1f5a5ccc81905fa 0x2e644e087ef05fa) (w 0x14140c9819102f6 0x115c6d6503b8796 0x6cc27c48e991d2 0xf2c282819302f6)))))) (q (q (q (q (q (w 0x13e477c885c89f3 0x28dc4ee89f5134a 0xc0c1e585050322 0x13e6232850511d2) (w 0xf2c28281911fdd 0x5b41d684aa90bb 0x292c28284f90ce2 0x25ec25344f98796)) (q (w 0x3bc079845502d2 0xf2c525850509f2 0x5a61e585250712 0x5a420984571b25) (w 0x24720b4c3cb0a4a 0x5a453243898366 0x6260c487d482d3 0x14140b68e011495))) (q (q (w 0x5a41e585250796 0x24720b4c16f14ca 0x147c1e5416d84b6 0xf2c52d8169094f) (w 0x13e652d851e82d3 0x129e1e58a5b094d 0x2a620b4c16914c9 0x29c2474c31b081a)) (q (w 0x3f7470a416982d2 0x5a40b7851f146e 0x5cc6e1497b8796 0xe2444d49dd8a0a) (w 0xbf440c43899092 0x182c12b83891186 0x1bd43dc864d0c22 0x28c418887070e12)))) (q (q (q (w 0x19dc4bd89dd0a6a 0x6440bd846502d2 0x14142928fdd0326 0x28dc1e5816f0a3e) (w 0xbf441043899016 0x6441c4900c92f7 0xf2c0b785050a4a 0x114c4a983ce8713)) (q (w 0x2cc430483ad082e 0x277429a8a4b0a0a 0x254e1e5851f0a4a 0x254c308864d1011) (w 0x28c418887090f72 0x3f741c489dd1e3a 0x1494232817b0326 0xf2c33b816f0a3e))) (q (q (w 0xe260b48505146e 0xf44035903b1cd1 0x28dc7ee81690f9e 0x1f3c461885c8f9f) (w 0x147c2328a2b1732 0x5ec0c88fdd02de 0x5a42828a370796 0x5bc29247cf8712)) (q (w 0x1f3e1e587cf10bb 0x14141e5819112f5 0xf2c42e87cf1162 0x1c1c3b983ce8f9f) (w 0x6cc4e089bf00d6 0x1dce51b88490cee 0x1dcc4a9c3ad0ce1 0x228c3f4889b0a56))))) (q (q (q (q (w 0x14940c9817b1152 0x67a3b9c3cb0a0a 0x279430b871905f2 0x206444e85650ace) (w 0x1ee43268a090c9e 0x19dc51883110e12 0x3a3c7ee87731012 0x6440c98a2b073a)) (q (w 0x14942328a4b02f6 0x28dc1e589491c2e 0x1f3c1c481690a0a 0x159e0778ce88713) (w 0x21720c4c1890fe1 0x142c28283d102e6 0xe2473783cb02d2 0xf3a253c4a70713))) (q (q (w 0x1294255845302d6 0x33d43dd85250a0a 0x129c1c481690796 0xe6a1c4ca6f02d3) (w 0x115c25444a7800a 0x39bc0b484870862 0xf2c1c48a5b0a4a 0x12ac0b583d082d3)) (q (w 0x11ec663416b8a0a 0x37221c4c1690796 0x4cc5fd445782e2 0xe261c48a708cef) (w 0xf4a3b9c1731ccd 0x5bc28f835d02e6 0xf2c282838902d2 0x5a442e83ca82d3)))) (q (q (q (w 0x5bc5738a7082d3 0x25321c4c3cb02d2 0xd0461945059b6a 0x5bc5738a6e8f77) (w 0x182a3e7c1690796 0x227632e8a8314be 0x5bc28f897702d5 0x5a41e583890f9e)) (q (w 0x1f6c78c884882d3 0x15bc628416b907a 0x15440eb8e7682df 0x1fda1c4cee30ade) (w 0x5a442e47cf9342 0x2cd457241698796 0xf2e23e8433087a 0x22b242eca5b11d1))) (q (q (w 0xe524d0c6830cf6 0x9423043958756 0x8f440240298052 0x19ec33e88aa9383) (w 0x27960048e3693bb 0x20ac4148a951061 0x5a408b84969413 0x28de45e874d1457)) (q (w 0x241252fc0db07e2 0x2044af4a6582d2 0x20c4423889914df 0x42d44334a7182d2) (w 0x2e660c3888e966b 0x246a5fdd05b0ffd 0x61c415491b816a 0x331e5cc88309867)))))))))) (q (q (q (q (q (q (q (w 0x236a674ce4f1005 0x260428c4d9382d2 0xec453d84f49c03 0x205270acc030a66) (w 0x15ec6364e1785fa 0x31142c185a30bda 0x13d40c98aed0756 0x385456e84330a4e)) (q (w 0xc642764aed9c66 0x18ac5824e69862e 0x39de1f88a949cdf 0x2b72196c32d0ffd) (w 0x1fba747c8731cee 0x5a44398e871f3e 0x3c663a68e4e9d0f 0x5a40d986e70461))) (q (q (w 0x3c76619887e8dcf 0x300c29983b10e09 0xf8449d8b3a8e0b 0x14a4820493b82d2) (w 0x40ee1d885829f3f 0x3e444dd503d89da 0x15ec63550418756 0x415e0c187d4a08f)) (q (w 0x196282fca2b1411 0x426627084e51cc6 0x153a84dc1911ee1 0x2fdc2ba833b0c02) (w 0x244a84cd0991ab2 0x152c304509f818e 0x38d441950ad8cb2 0x42be856845a9c6b)))) (q (q (q (w 0x1fc24d0c9a11161 0x2dcc44850b182fe 0x42ce3e3880496e7 0x221285ad05b11b5) (w 0x2a92863c86507be 0x3ee441650c986e6 0x39dc31f50cb90fe 0x252273bc8a70a6a)) (q (w 0x149c0b884610676 0x2a5469f881aa19b 0x3d46cc50cf82d2 0x433a868c56708ba) (w 0x433e0b48acb1306 0x433c869c2eb1029 0x433429a90d107e2 0x139c16987f9095e))) (q (q (w 0x39947fb50cda09a 0x15c419d8ff78aaa 0x117406d908ca1ab 0x433c72783f11062) (w 0x259c56589831de2 0x1ff4846c169120a 0x12bc8668e390ff2 0x2082866d04d09ce)) (q (w 0x435e34390cf85d6 0x39d286cc6871111 0x433252fcdc914be 0x433682684e721ae) (w 0x1ff286bc1690d51 0x1fe44cc90db8f56 0x13ac2578bf707e2 0x4134866895509d2))))) (q (q (q (q (w 0x1ff425787aaa1bb 0x43441f887f91332 0x433416990dd0a6a 0x21947a088128f57) (w 0x5a483850d190ce 0x205c556882ca1bb 0x2b2c8308983111e 0x1fe44cc8169211a)) (q (w 0x2f4a846d0d3095e 0x14d45eb84ef062e 0x1eac866908ca1bf 0x1d743a58ce8a11b) (w 0x205c0bf882c99d3 0x2c4c4165061a0c2 0x2eea870c88f1dd6 0x31c30750e3a1aa))) (q (q (w 0x439e22e90e59b32 0x439c06d886f117d 0x14d482f83f108ba 0x259c87088db21c6) (w 0x12bc56589051306 0x1eac866899905a6 0x21be0b4904d211a 0x4334257905b21c1)) (q (w 0x26644378b530f56 0x21be3fe8169219a 0x260c497907121c1 0x12bc0b48acb120a) (w 0x1eac866899917f6 0xf7c776505f90de 0x222443f88851866 0x1eac437905f10ca)))) (q (q (q (w 0x1eae0b484af219a 0x115e61384571251 0x1c3c7ee89031211 0x115c18281690d92) (w 0x1eac27184df063a 0xbac40b486fa09a 0x2522437c86f1867 0x21bc4cc8f1508ae)) (q (w 0x42a222bc7ab209a 0x125c1f8845d01b6 0x5a47788acb1306 0x297a437c457095e) (w 0x261c49489490ae2 0x115c43789991e2a 0x115e3d5904d095e 0x4134437c4e70ffd))) (q (q (w 0x2f5c277445788ae 0x297e60185330762 0x207222bc4570ff9 0x1fe469f803317a6) (w 0x2b2c4828983125e 0x12bc56e83f10866 0x417e0b4850d1332 0x1ff265ec3171979)) (q (w 0x1eac52f8cbd20be 0x417e22b850d209a 0x16f4846cc0f180d 0x12bc482892f20e2) (w 0x5a4275850d1332 0x417c22b87ab1776 0xf7c4194457a09a 0xb2434b505f9052)))))) (q (q (q (q (q (w 0x30de07b8c36a0e3 0x2b7481d843309dd 0x309c65e50a99292 0x309e2de8c032152) (w 0x34fa854c52714bd 0x25240b4881716a6 0x2d4e2578add07e2 0x42a45a98e391979)) (q (w 0x115c0bd87ab209a 0x309a5a9d04d10de 0x43364cc8f1509ce 0x43345a9852710fd) (w 0x41343d5845702f6 0x2b1447b85e496a7 0xf7c3e3855b08e2 0x208440e881909fa))) (q (q (w 0x1e643a98d3f21a2 0x143435489050eba 0x62c40a48f782d2 0x10cc277839d11ee) (w 0x42a465e8add07e2 0x161c33184af184e 0x1eac22b817b219a 0x23de5a9850d209a)) (q (w 0x2b162de908d0639 0x2a9a613c4e909d6 0x5dc1968d3f80c2 0x117422d8ad913aa) (w 0x1434607817b0882 0x2b8c402450d89d6 0x14342d387f9181f 0x5ec86686a90f32)))) (q (q (q (w 0x115c5a988f7184e 0x416c0b487ab209a 0x227222bc45716a6 0x372429a860b055e) (w 0x196436789490aea 0x10cc6db450d8c4e 0x115c2868627215e 0x2f5c6db47aba09a)) (q (w 0x143431387ab0a6a 0x244a3d5d04d08ae 0x14d473a860b082e 0x1eac5dd85751b92) (w 0x189c32c86cf05a6 0x2be23d5d04d08ae 0xbac40648f78c4e 0x5ec0b890d3146e))) (q (q (w 0x25246e48d3101b6 0x36dc3138659095e 0x244e21983f10c4e 0x22443458e9d174d) (w 0x289c346896a95f3 0x28c4196816915f2 0xa54090814900c2 0x3cc0b882d10016)) (q (w 0x3d620b82bf01ea 0x2d4e43f8a371059 0x28de06d8a370fe5 0x28dc432856b1109) (w 0x2fec06d82bf16a6 0x2eec2bc8dc901ea 0x39d41f8891309ce 0x1b3c25787ab11ee))))) (q (q (q (q (w 0x189c32c85591506 0x384207ad04d08ae 0x368a22bc9030d46 0xcec5ff84610056) (w 0x25223d5c5330d47 0x32f424448f788f6 0x413407a88f7086e 0x32f452f903a9227)) (q (w 0x41344378912946f 0x14a48728a4490df 0xdcc54a859507e2 0xb4c40181f50ff2) (w 0x5a45658a19095e 0x12bc85a8999060a 0x139c4cc84eb08ca 0x3d4826886f02d2))) (q (q (w 0x13ac67687fd1226 0x244e07a904d1226 0x40bc3e3818b1039 0x424a5a9c16911b6) (w 0x3d42578c2788ca 0xc42437c86f1226 0x10dc6db49139fba 0x3d4437847d0c4e)) (q (w 0x11fc8268bbb209a 0x22c207ac0f510de 0x20da437c6810d0e 0x21c441088a5155a) (w 0x35243838b630e96 0x5a42578fdd0622 0xc044dd8233211b 0x21bc07a87f70606)))) (q (q (q (w 0x13c4293817b09ea 0x3bce7798acaa127 0x8cc6a48b632019 0x42a60b483011376) (w 0x116c56e854b0ba5 0x424c18d843314f6 0x42c43f950939c66 0x1fdc18190a9216b)) (q (w 0x3d4849843709ea 0xbf4408509389e2 0x4232866c8612153 0xc041818fef047a) (w 0x4074806508d90de 0x35260b48fef1a92 0x229c41c8f4b20d5 0x13d27a5c8731046))) (q (q (w 0x424c07a90cd211a 0xc0c3f9500d89e2 0x4334806906ba162 0x2a5440d500d81ea) (w 0x260c24b810b1026 0x42360b48a091596 0x2a5450c8611162d 0x2c5e1b98acb211e)) (q (w 0x433413b83031c6d 0x11dc522860d018e 0x403418d8433087a 0x315a13bc4f101ea) (w 0x1fda62bd03b1496 0x10cc593500d81ea 0x2e9e1f18ba6964f 0x403462b83011a91))))))) (q (q (w 0x9dc70a8b2709ea 0x40348358e3309e2 0x5a458b42778ffa 0x26864ee89a0962f) (w 0x229a4eec0f51da1 0x1a044454c579d1e 0x209c5d48bee9a93 0x2ea642988611022)) (q (w 0x3d2a747c3032199 0x3d42578e8f1da6 0x385c4454e8f82f6 0x11f42938e8f1c2f) (w 0x747c4f104ee 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(7,145141507874825),(20,118761685377159),(25,12987016787981905813536),(51,111611974123661),(52,130302598029450),(73,113260302041231),(74,117659959279767),(76,614087779472288341232139903070),(82,53199119357155448965939336),(95,990879889489027212),(118,3173083187703512645638),(122,8966113035201688485947),(126,13577312604388663763017),(127,117659959222411),(128,12618090910408166268998),(131,123623216985036756825120782),(142,17530531315172179787726854),(149,102814874558598),(154,1094495119531794579),(155,990912328303599755),(157,981871590655615111),(175,2596388617443280652359075392307214),(180,95),(181,111230030769542853118722102),(182,11437526324480443850790),(183,75264524642109967430238414),(190,86871888756769),(192,4722884450159213928477),(196,10470162465),(206,111234457636805685535359021),(207,222104838832168),(225,126456253825191),(230,1139544312226996437),(231,891425031574052344718489616454),(237,174245343505403525254527278995948522061856),(243,131957033476281),(272,138554573168781),(283,1819516375354712104),(296,131953811923116),(297,16107577488),(298,101717040857261),(310,34456525915544701768908806),(315,623996742166760800759678877852),(355,1396182408629731369),(375,316950432457173936011221483551),(376,16624648679265192862998538),(383,4575053767648611729436),(394,74962293200719308108980422),(406,15033565217),(435,15637487750),(438,27506161805062804009533446),(440,215417284494804797527227973638),(452,1121528813870399670),(458,1053963823470985419),(474,86867257516055),(485,616566683415326501548989210824),(513,34457559077345613054541842),(514,6937420966373282454330931436748870),(532,921139219441970303187357696050),(543,6641548528797816602764),(555,4169450606599229341728),(559,972895731106103367),(570,7858853456289592868936),(584,138553900974139),(593,1139531115805270173),(595,1053962173263995015),(606,8043618171438351753274),(608,1837521980522823709),(610,14315218390085811142728),(611,856725236946700783730016108570),(612,37480131907821365445066780),(632,1135030266232520860),(633,106389641527148872540094481),(635,7018337715373481954044633355108378),(636,123709756735688),(637,1089992620221554834),(638,12987052816778924777545),(639,316941969902744220258676195350),(640,7018560508610361091499881717309471),(641,856689267197407851383156326406),(642,73450766923757856256327884),(643,12322888959833724805134),(644,63145469517485573163278127267844948048),(645,8670983143871089336523),(646,626472924476845015610620051671),(678,8523418197380820164758),(691,1094493471136538771),(693,4169401060405050540064),(702,132504641413265),(703,626472924476808986263375249577),(705,1117025214578606280),(730,37783101318056363772248104),(731,33853944816841031007174696),(739,1058458625931436205),(742,1121528812594897041),(743,1139541011611418792),(744,1139544862251368620),(745,1135039612953886924),(750,316949224232501754411876810784),(757,9335174030111171870889),(770,9187573052623585460403),(781,13651153627726985224245),(783,37783396502000237560561704),(784,36272091640008665385730100),(785,7627107077052457967525339045756980),(786,1666466566462398514),(795,1139545409590984885),(796,1117027414004564148),(797,9150688575523980214422),(798,1135041812513841332),(799,9298276039463033012434),(811,1630362445917470779),(815,1121523865061097589),(827,1058466873409265803),(828,28455207006),(839,213856219643910),(840,113809588076679),(841,216055242899462),(842,218254266155014),(843,213308745809960),(844,34456525915544702910005266),(845,222652312666118),(846,224851335921670),(847,224853617901608),(848,3449143),(849,8523413694331284431030),(850,27504833454818269948256270),(851,3547451),(852,27717009502),(854,3350797),(855,3514641),(856,3547409),(857,3186967),(858,1139547611365474472),(859,25087350714439489479065606),(860,3383583),(864,213310893555784),(865,4722789838828884639758),(866,5111783787106199810167836115632335),(867,111230510555992018222112816),(868,28992077918),(869,990912328437547147),(870,3187043),(871,1139547611231617208),(872,30829600882747125929402374),(875,3186987),(876,3219755),(879,3350827),(880,3383599),(881,32644945174211963858010150),(882,1364621477110136854),(883,576517380843585550),(885,3547439),(886,3186995),(889,3350835),(890,3383607),(891,297140370178357800864439533623),(892,16913399937),(893,9335174030111037399213),(895,3547447),(896,1612345298024710199),(897,4575053767098855915548),(898,623995230714383416589069009102),(903,3547457),(904,3187015),(905,195168951697480),(906,3252597),(907,218258695880776),(908,222656742391880),(909,224306009833544),(910,3285347),(912,3318087),(914,32039633624114613744893962),(916,3318091),(918,3023183),(919,3481935),(920,3514703),(922,5132063720829772909830683879964879),(924,3285329),(925,186372858675272),(926,3383639),(928,3449175),(930,3514711),(932,9187568539678377894089),(933,3383643),(934,2842911),(937,3514715),(940,1085496717980950733),(941,10551929453568162258970),(943,3121505),(946,4169450602750603288608),(947,1058466323049701515),(949,1090000867430719627),(950,38689205292378633242099729),(953,1058466322848161951),(955,3449191),(956,1400676665629884486),(958,76473708765689471985008826),(961,3383659),(962,1396172513092231218),(964,264948790558054204299589271594),(969,200666509836360),(971,563003285842886688),(973,16980344949),(974,32342381650910976496230442),(975,13577380165530571079721),(977,3416435),(978,35063092006408789468790858),(981,73450914551753641461096630),(982,614090803299830711702534963232),(986,1824024375511933004),(988,3449209),(989,972895730904850567),(990,13893189703),(991,316940156329556390618482655263),(993,4722929496601989464156),(994,76171292834334579537576138),(995,508960090381549647),(996,127007485706375),(997,102266125508755),(998,28186771550),(999,16912957596),(1000,38689869442725882091987023),(1001,133605830647955),(1013,8707921659766498533514),(1039,74961887142613322904117342),(1050,34759827421229969580310534),(1055,9150593984536427307062),(1064,9150593984536695742522),(1070,73450877631245545411035336),(1079,16913465473),(1082,8043744286519219970071),(1083,123159664664662),(1086,9298167937122211668057),(1091,133605830058035),(1102,9187577560622266253494),(1113,1008885488952279089),(1114,100949475365906288218857546),(1115,1360113478563782673),(1116,2629919),(1117,9150621011627119288416),(1118,10551947470165694996502),(1119,708176663915671796788658708502),(1120,316941061880069820791631560718),(1121,4464621029226359226400),(1122,38690090862208706440200224),(1123,8264979067335235330075),(1124,1094503917638443206),(1125,1094492921112117382),(1126,1585320401054597151),(1127,13872496542763753201752),(1128,83022926962826),(1129,2892063),(1130,3088695),(1131,6863008549520195027115),(1132,4722911482202540408888),(1133,4722803383716721393696),(1134,4722803383716452892704),(1135,8855148803293056737310),(1136,3481959),(1137,38689869460746878073749542),(1138,4464634545523806421080),(1139,1058466873409683663),(1140,8966171583096624423118),(1141,118761685901447),(1142,932356736584663174),(1143,111834973357709642949214290),(1144,4722875446808451604497),(1145,954876934080757899),(1146,3547423),(1147,1139534415615697111),(1148,37480722275684918531293224),(1149,111526358554691710335696904),(1150,1360143716006101034),(1151,9039999100585275711690),(1152,71635164175162867347488782),(1153,175929444204576),(1154,28723642462),(1155,28411306458600357314609166),(1156,131951865233467),(1157,13892698183),(1158,10551947470165694996494),(1159,1360145915297792014),(1160,123155906691105),(1161,11807033199945849372704),(1162,911162559004888571988586995760),(1163,72544035503380765550059614),(1164,1094477525801844870),(1165,34456378341592113233592343),(1166,1396182408629731366),(1167,1135043461982617785),(1168,28411527837543640338743310),(1169,837771247731761298),(1170,139104596893867),(1171,220455571390504),(1172,139104396075240),(1173,1139547611231568050),(1174,1121530463808848073),(1175,3514721),(1176,2892097),(1177,22482518110),(1178,123155906568222),(1179,1835137),(1180,2744623),(1181,316941969902739716659048824849),(1182,2596388618048186549767876863672352),(1183,123157785616442),(1184,16913268865),(1185,123159933100122),(1186,3099395317540793450536),(1187,127008023109834),(1188,139103322218696),(1189,1139531116141191322),(1190,1094495120471548102),(1191,3481903),(1192,508937546768842766),(1193,139102986543307),(1194,1278011),(1195,1292563883072208918),(1196,139103322202272),(1197,2810143),(1198,2547999),(1199,4722830405312002261006),(1200,139103053766856),(1201,2892119),(1202,3416445),(1203,3514655),(1204,1117015865104793657),(1205,4722803383716721328160),(1206,8523413693780991590534),(1207,194067023839246),(1208,113652604392412726822797415),(1209,986407080079843475),(1210,98416693690502),(1211,9187491979034602627275),(1212,1139547611231699122),(1213,136349911851128),(1214,1094504467595583658),(1215,3383631),(1216,2892111),(1217,3416411),(1218,34760011924705551143452694),(1219,136350046101534),(1220,139103322177736),(1221,9335174030110500782264),(1222,118211393167502),(1223,1139547611231748312),(1224,23879015370781403396653070),(1225,138555109933185),(1226,8892393559566422835232),(1227,139104395829424),(1228,16644833409),(1229,932353985121222790),(1230,8301989710103177642144),(1231,990912328639307915),(1232,138555110064257),(1233,126454307012667),(1234,126456320720998),(1235,138554169852010),(1236,13208413754460270542886),(1237,8633787858466026315806),(1238,8634085096041432768608),(1239,28411527819529241829228558),(1240,972895731307430035),(1241,16174620839),(1242,8486340030308973068315),(1243,132505715417264),(1244,3481969),(1245,132505983885488),(1246,1135030266030686301),(1247,1441222253261094929),(1248,1966129),(1249,3449203),(1250,4237642504136466491769222900821201007961079848),(1251,8634062630277010899082),(1252,101716705247376),(1253,1035947773277192231),(1254,1035951071812124711),(1255,986406530055766216),(1256,5050894460773731803735194545209366),(1257,4722911475605470642232),(1258,716155363141926998),(1259,118208171532426),(1260,98967926169768),(1261,9187582064219141841068),(1262,8966113035201688486047),(1263,3099395317538511470598),(1264,1918659564040838266886),(1265,3947837442596651810822),(1266,7969961829223346978955),(1267,6862832853051513225232),(1268,1058470171944542378),(1269,9298275992726473170974),(1270,1360145915297710094),(1271,1117021357562339383),(1272,1630414672786972770),(1273,13651153631026661179442),(1274,16643465271),(1275,1117021362931564587),(1276,12483125291),(1277,120410415939723),(1278,164380478373928),(1279,85222285721734),(1280,1630362445917274171),(1281,129207784136843),(1282,129207784038539),(1283,11806492734450561318944),(1284,579421832443497163427190292510),(1285,1139543212648317098),(1286,1139544862318485724),(1287,113262180933710),(1288,1139531116342493384),(1289,74961665925842512922607687),(1290,1094495670428459155),(1291,3481963),(1292,3416427),(1293,117659958239255),(1294,76473745560086331094794394),(1295,16980344941),(1296,132506990731465),(1297,1630433364417462346),(1298,16175136817),(1299,1080977169931051089),(1300,1139543212782157992),(1301,12765561280206010277919),(1302,8929206034601757237383),(1303,1058466323049865370),(1304,16107307057),(1305,9298276039463032750258),(1306,127007486189710),(1307,2821381868102298412940850185595832734234288284),(1308,8486470663288824971398),(1309,8634067138824709456011),(1310,1013428127551529110),(1311,1094495120404332698),(1312,13577366650333239574576),(1313,118211594215559),(1314,995413729243398294),(1315,118211393175753),(1316,986404880519880904),(1317,123709622509772),(1318,968389382498336903),(1319,123709823377565),(1320,136904298930380),(1321,119311240364231),(1322,121510196510920),(1323,264950301456979708518854885394),(1324,9298280542513307254996),(1325,123709890977992),(1326,120410416455815),(1327,42041764574133294031844151901581590684),(1328,9187577558973267247304),(1329,1914089222441615402),(1330,3506304),(1331,17833685210871661313736710),(1332,7969961798984629567622),(1333,8539496120686536751460354921783334),(1334,74962034905763282190721184),(1335,38689426680329117131735071),(1336,579425458335512291777595433008),(1337,139104060383445),(1338,15435489319),(1339,963886330949066886),(1340,1094495120471548054),(1341,133605831188693),(1342,1094498968963555482),(1343,129207314800838),(1344,1121530462063894697),(1345,136905573990569),(1346,118211594494102),(1347,8154384215269987958920),(1348,118209782145162),(1349,120410617782426),(1350,8560329700476840386743),(1351,27506272503542194532073478),(1352,4612231017210527285304),(1353,4722789871818260496410),(1354,4722848418613416312911),(1355,563003285842837578),(1356,8634067138824709456076),(1357,232749654376493142173167042574),(1358,36573880323514957748928556),(1359,1135039612953886941),(1360,7505387856700126030729720984199195),(1361,129758144356491),(1362,13356005721448725102666),(1363,896304296508899468),(1364,136903694803081),(1365,136905372786864),(1366,104576031414278396255133725),(1367,576512433108287505),(1368,123709823836364),(1369,1049435480939176076),(1370,1040449725517127830),(1371,12765709902292852490266),(1372,932353985725317264),(1373,13892804747),(1374,287236849347507371761057022026),(1375,32039965665507386935296006),(1376,1139539913509396685),(1377,1139539913509298381),(1378,5132051341429416895471237310562508),(1379,1085494518957400233),(1380,12987052816778052313120),(1381,27918336094),(1382,1058470170803519626),(1383,139102986641621),(1384,9298276025712023183453),(1385,4722789853673566847002),(1386,1058459725509836934),(1387,4722789852024635015190),(1388,118761685926023),(1389,13893189767),(1390,8486475169637500305608),(1391,8486470663288825380953),(1392,1035945575932575944),(1393,1657386792527863887),(1394,75264635363109005894017224),(1395,136904298954967),(1396,139102986346675),(1397,9335146996416430424203),(1398,2810224689523265964437254589957076358163325084),(1399,136901614297260),(1400,13208413754460270772294),(1401,36391713812676230963383885471431262230),(1402,129207784259659),(1403,1121523315976634537),(1404,4868332964278993592984267527684128),(1405,1121523315976364201),(1406,1121529913046130869),(1407,73450914556265487358607560),(1408,8560329705974331457736),(1409,1040455772629557383),(1410,1121530463808970968),(1411,1139547611231781084),(1412,129758143275051),(1413,11585037213481465954335),(1414,1058472370632253645),(1415,1058469622188753101),(1416,76473745663680668939780263),(1417,12765561280205473407007),(1418,72846414748459278966317232),(1419,601677549331117465749892587599),(1420,75264118786712700272099528),(1421,1121528814004240556),(1422,27506272503543844001349638),(1423,981897982156300423),(1424,1612416766616289350),(1425,11437373169657520209951),(1426,12617969311018801094687),(1427,69521536658088076288573640),(1428,8707921672962785788108),(1429,1139544312227045589),(1430,132503232192657),(1431,15101239456),(1432,1139544861982859464),(1433,98416425255046),(1434,1008919576832491553),(1435,7969961829223145488518),(1436,136905372827879),(1437,10551893412126692425745),(1438,1013423729370775712),(1439,1035948325181448397),(1440,9335169526511208865992),(1441,133605831123122),(1442,8634116677871190270156),(1443,1053962173465329862),(1444,15089828482505968271366),(1445,1842020078430904330),(1446,123623216985036756824997898),(1447,27448549416),(1448,26297235985448724523532298),(1449,72543149938068035941924952),(1450,104576695564619044209549341),(1451,9003105606939157643476),(1452,1117012018962473160),(1453,4206335084793312657414),(1454,123709823361169),(1455,123708816728209),(1456,128654404575375),(1457,544987235649716256),(1458,174243681666147888533857810186315397447712),(1459,9298280541963685781725),(1460,139104395952333),(1461,1121520016971981005),(1462,1396198901371297842),(1463,1040449725516931207),(1464,4722789838828884672534),(1465,8855491120847081283680),(1466,69288605738238080202272175032671887442),(1467,492728548786953075409384194062),(1468,8486466158039729242251),(1469,579425459663930110101102878920),(1470,70730646931632093518201032),(1471,990912328437940358),(1472,139102986608851),(1473,9298240006267967611082),(1474,9298240006267967471818),(1475,1053944579600334891),(1476,198463056855046),(1477,76473450479738995181469900),(1478,63140926257732844179407098236942032968),(1479,33853797224878442478633000),(1480,33853797224871843798024232),(1481,284758853980834210783664201807),(1482,990912328437940362),(1483,129207382008015),(1484,1053965465220816927),(1485,4612194984016132948048),(1486,111225787599529900205940815),(1487,30830486416546749686562822),(1488,1139547609688015048),(1489,9335174027361318961352),(1490,9335142493365619548306),(1491,316946806048740046140057321489),(1492,5111707018198229858482824394784800),(1493,3039579),(1494,118211594018951),(1495,16175169641),(1496,1062978719844114637),(1497,7383693401798483610300883088785451),(1498,2312434881178916340665532132425746),(1499,8117553783565471350924),(1500,25994783138088232987738118),(1501,139103053611165),(1502,139104060244125),(1503,136354476007629),(1504,37480832969660159670714408),(1505,118761685827667),(1506,8929206035155875692742),(1507,1085494518957547718),(1508,1085494518957662409),(1509,1121523315976626377),(1510,8966203116541158547657),(1511,132506990485703),(1512,76171477315286115515269330),(1513,9335169526511208923336),(1514,1094504467595583690),(1515,1139544311555875029),(1516,1044962120432017577),(1517,1044962121573015718),(1518,1139544311555596466),(1519,12322848430735546228806),(1520,130305953980587),(1521,116009685147786),(1522,7564079388915934544008),(1523,9150593985088197378198),(1524,8929206034605582499975),(1525,8892371099301170544844),(1526,61147003124512628533347499552801423432),(1527,708167595791306964464969400352),(1528,1630361895557636173),(1529,198465338834984),(1530,716152614832693386),(1531,8523368657785053659340),(1532,8892371093253520957623),(1533,15033679905),(1534,134702188298408),(1535,127008761258150),(1536,15680817959912600256582),(1537,73450951463264434129682638),(1538,1040450275608019079),(1539,9335137998014275797193),(1540,576504185160458262),(1541,1139543212648243401),(1542,1396214294534086678),(1543,1657456611516227663),(1544,1855553418979311648),(1545,8929215044004330766538),(1546,8929282601297611768013),(1547,103367400792108542938767439),(1548,1139544861915750605),(1549,8929264583050610270409),(1550,1135039612953878729),(1551,118761684885527),(1552,136905372541104),(1553,120960977158219),(1554,111838699131638170830815314),(1555,1080983221405753436),(1556,599233709292125307270466224332),(1557,76473487400253688167121097),(1558,76472675234545006568734776),(1559,121510733349021),(1560,1040450275608092807),(1561,123155772080187),(1562,181974812164168),(1563,972895730502393991),(1564,13651113095329265180691),(1565,38689795628729639025369120),(1566,1044962122311057576),(1567,1139544862318362829),(1568,1121523315238314134),(1569,1121523866068074712),(1570,132506923630797),(1571,12618090908207934595091),(1572,1085496717980852429),(1573,8892109854235006476430),(1574,136903762043084),(1575,1121523315976560841),(1576,8560329705974532849870),(1577,76171514204273961841959128),(1578,9298280542513911234761),(1579,343043510440671743884583286069348790927451),(1580,139103993299117),(1581,1094495670428213395),(1582,828762947891413043),(1583,1139547610493149365),(1584,139104932823221),(1585,4722888963654916227154),(1586,1612416766616059942),(1587,108208048433055081739894822),(1588,1121529912375042229),(1589,1121523865061089449),(1590,97318256050320),(1591,9335174031209408135340),(1592,9187523510829668040886),(1593,1094498968963309715),(1594,9335174031210750632136),(1595,1085497268139040913),(1596,9150666047630171045977),(1597,130306826453197),(1598,9335174031209609765079),(1599,1008925627905630408),(1600,123159866687693),(1601,139104933011692),(1602,1121529911972421813),(1603,139104597450925),(1604,76473745663681218024734920),(1605,76473745663681217957617864),(1606,9187573055923731357912),(1607,76473745663680668939780273),(1608,1085497818096500936),(1609,1044962122311327951),(1610,1035947225669820618),(1611,1058466323519676623),(1612,8929215044004330725581),(1613,1058462474557808840),(1614,12322934001327489499150),(1615,9335174029561080512725),(1616,932356186828841099),(1617,932325396946477190),(1618,921139219441970303187357958226),(1619,1139547611365736648),(1620,32039633637626512138633243),(1621,986399382491603083),(1622,6937391252185562137352696987500616),(1623,139103993299149),(1624,1139539913442230472),(1625,8929206035155875651785),(1626,13892935819),(1627,1058470171139195019),(1628,129207784562827),(1629,127007486197961),(1630,1008927827197239452),(1631,34155733450810477590773809),(1632,13208413748962376736809),(1633,10551929453568162258958),(1634,330794342172799683370721218246018749218966),(1635,1053965468711075873),(1636,13892698187),(1637,1612398074985767010),(1638,932355637140144266),(1639,100066833784975),(1640,121510599155912),(1641,63140926257734053179022696360545189960),(1642,129206509101195),(1643,1094493471136735379),(1644,1121529913046376658),(1645,1121529913046393045),(1646,129206509478030),(1647,1135039612953886923),(1648,9187564043225576104141),(1649,129206509478086),(1650,9298280541963685560521),(1651,9298280541963685626060),(1652,13024455208935390568474),(1653,1121529913046425813),(1654,1139543212648243404),(1655,132506721919145),(1656,1053962174002225353),(1657,623996742093032377856529334414),(1658,8302021240799134081227),(1659,121510196502728),(1660,601709891971112877298493800648),(1661,62476312257366017395436919340032163912),(1662,2596428235151942711924782415609888),(1663,886441239347285044121161228386),(1664,544759813907237043329574289551),(1665,990912328840241299),(1666,13355924648406880313355),(1667,1044962121035997319),(1668,1089990971155439762),(1669,8523368657784717525126),(1670,9150666051479267909830),(1671,15089918587487354241030),(1672,100067437764751),(1673,1121530463137489065),(1674,130306021105862),(1675,76473708765688922161709228),(1676,34155991763780352463994912),(1677,316946806048821131826755272721),(1678,113812943519879),(1679,12618090910408166268950),(1680,5903674262249538740366),(1681,120406858768467),(1682,8966090515553747280019),(1683,8966104026902922125513),(1684,6272586617478584557643),(1685,9335137988668561154249),(1686,1139547609419415733),(1687,134705007132872),(1688,139104932864160),(1689,139104530301109),(1690,1085495068377907400),(1691,70730278001255868154872008),(1692,139103322202328),(1693,9335174030110165246157),(1694,1139544862251368625),(1695,7342524803598175551627),(1696,74962367014719950362837190),(1697,972895730904776839),(1698,32038674276311596202786826),(1699,1094503917571096746),(1700,138553095888986),(1701,118211392684167),(1702,37783396483989687744757812),(1703,1823996883291488266),(1704,299610809242050439560963653672),(1705,1842004685268148230),(1706,26038665265),(1707,1824007878944710662),(1708,123709890822301),(1709,8302007720650778853520),(1710,13429788193594314203180),(1711,27112407089),(1712,8966158069548157419667),(1713,133605831155925),(1714,1094503917571219669),(1715,981904030141407378),(1716,32039412254177976394047494),(1717,120960977551507),(1718,9187564045425740357849),(1719,1117027412326662344),(1720,71032730812578762820239498),(1721,28723388447),(1722,128107668996300),(1723,73450914551754191149842636),(1724,1121529913046163637),(1725,117580801518802893183508495),(1726,10551947455322220896270),(1727,1040448076048335047),(1728,76473081472792229632860314),(1729,7637861860511566610566),(1730,118211392708743),(1731,1139531116342476954),(1732,1896072624640639014),(1733,120410416398475),(1734,309520375144662246738926862376),(1735,181972664418344),(1736,972895730300936330),(1737,576514084792107040),(1738,138546586230899),(1739,1094498968695120058),(1740,8966135548799832473746),(1741,130304208887976),(1742,1094498968963571890),(1743,73450582456316567458594962),(1744,1918655060441210896390),(1745,1040455772025569414),(1746,968391031765778567),(1747,8523413693780588937350),(1748,3984978645767281836046),(1749,1040450824424702118),(1750,986406529988247702),(1751,1040455773166624934),(1752,3800263490556664102922),(1753,1612398074918617126),(1754,1040449725651321031),(1755,9335151502766045298844),(1756,75264561540079722029277330),(1757,1302582),(1758,1878064824006098994),(1759,576512432571498534),(1760,11437499272096421175334),(1761,127008023109774),(1762,977399330801049742),(1763,1139544310817661106),(1764,128107534688406),(1765,11142297334716589015057),(1766,127008760782983),(1767,1040450275608436886),(1768,119311173255368),(1769,76472638732920062094139546),(1770,1823999081979174918),(1771,9298244509316563935374),(1772,139102919499930),(1773,1121528813870399654),(1774,121509928083598),(1775,127007485845639),(1776,1013429226794713248),(1777,1040450824827379878),(1778,9335092956520846581959),(1779,108208048433055081740124230),(1780,1049465171377447046),(1781,30829600828698431366184966),(1782,1035947225669755014),(1783,13651113095330943262770),(1784,136905372827849),(1785,9335174031210683580598),(1786,9187577560622870315190),(1787,129207784546474),(1788,113260302041103),(1789,168777115385871),(1790,38689205305889981880049678),(1791,1657391190910009447),(1792,101252260196108910103035936),(1793,7600896314770914394139),(1794,8855274911783164182555),(1795,8264843959344266731547),(1796,1085496717980573866),(1797,26296202859679909463449614),(1798,76170628652458287556034715),(1799,113813078196363),(1800,1657386792527921249),(1801,164378196393990),(1802,623995230714383414939600142492),(1803,138553096110170),(1804,73450914551752541345202310),(1805,1094503917571063974),(1806,1094503917638443174),(1807,995415378779332754),(1808,1139539913509134509),(1809,9298172442926029996188),(1810,8265123232005697019962),(1811,36271648864101102483046444),(1812,12322906976431257542726),(1813,73450730012249808406995078),(1814,8929237561452778873033),(1815,1094498968694874259),(1816,8486321992267675230262),(1817,1135028616763613340),(1818,8855491084563197567006),(1819,7969961829223346978962),(1820,15101263905),(1821,133605831221461),(1822,13577348635934797389872),(1823,1121514518809747640),(1824,1085494518957547689),(1825,1085466478122467473),(1826,179773641162792),(1827,139104396075228),(1828,7490215850328657715346),(1829,139104932954293),(1830,139104597450987),(1831,12765628834750780792858),(1832,4908912642396202648349303235002568),(1833,9187460452737296728210),(1834,1139544861982810317),(1835,9298140884736309698590),(1836,1094503917571219657),(1837,65894353330339971014918343),(1838,102265051545616),(1839,8892398125847945208020),(1840,100616858067082),(1841,1121524415823773900),(1842,972895730301067431),(1843,129207314800782),(1844,1135030266232520905),(1845,136354474958935),(1846,134704335896755),(1847,9187573055923462799541),(1848,136354475982937),(1849,9298212923638247186507),(1850,8597218685024632193230),(1851,343045836853380262709939717155284495065167),(1852,13208386729564038815782),(1853,8929291605748087439565),(1854,123709756276893),(1855,123709488201888),(1856,927841589400092687),(1857,3099395317539383951375),(1858,1013431426891849943),(1859,100954604024655382099796042),(1860,13208337187767973437495),(1861,224308023345251),(1862,9335137995266167873751),(1863,623995230677444889146438566044),(1864,9150666051479267508390),(1865,9298276032309361516649),(1866,74962330121229603585056975),(1867,1062978719843827884),(1868,747746613329252432615513079848),(1869,12214804537),(1870,8265069165717538734161),(1871,9298240006267967209642),(1872,9150639029324163661929),(1873,13355924648408021327914),(1874,74962293205220159091564751),(1875,8043492070650799120522),(1876,1139547061408899245),(1877,1013431426757615773),(1878,963879732268687506),(1879,136347831410803),(1880,136904298954956),(1881,9150404784419448447030),(1882,113643749955257346237980728),(1883,1099011914909573335),(1884,1094495120471548039),(1885,990912328102273181),(1886,1139547061408858292),(1887,1044962121572728967),(1888,1139547609755197624),(1889,932356187030143111),(1890,120410617364555),(1891,8486430102296889712670),(1892,11437499272096421175318),(1893,4722776353871411855374),(1894,1094495120404078731),(1895,1523837),(1897,1278077),(1898,123709890977917),(1899,1302653),(1900,9187577545775906193576),(1901,123709554942109),(1902,1035941176207327271),(1903,981870484633411611),(1904,708167594684214036332414230542),(1905,9187564043226314096808),(1906,1139547611231748280),(1907,36271907132035531643879464),(1908,8486484121854260568154),(1909,8265123242997524987979),(1910,4464548966684787605536),(1911,4464548966684519170080),(1912,711654509138894875),(1913,316944992291134308760793899037),(1914,27505239328229385457360910),(1915,3948013091777675517969),(1916,1117019163639873575),(1917,1094495120403939478),(1918,1094502817254269129),(1919,1094502817254269082),(1920,11437373169657520111647),(1921,91275818058482943380307974),(1922,1139544311555645621),(1923,11437247068317056942099),(1924,1819518574713471015),(1925,9187311814154826997899),(1926,134705208270977),(1927,1008919572671356943),(1928,5111721883152100106344667381137553),(1929,91282533493058972573630478),(1930,16644964481),(1931,972895731106341011),(1932,10588913034053053702170),(1933,1067448230181216398),(1934,1008926173902356513),(1935,1824026575072108616),(1936,91284894117785883143143462),(1937,1837537373954220104),(1938,34457559077345613054541851),(1939,26901661988254890229579782),(1940,129207314800655),(1941,13893156879),(1942,127007485730951),(1943,13356375013869389955087),(1944,1914089222441812010),(1945,1094495670428688586),(1946,129207314800775),(1947,120410415964299),(1948,1751932692720738310),(1949,1121530463808970936),(1950,1085496716705767594),(1951,1085496717511073962),(1952,12765583798204147130397),(1953,8966135553199758000274),(1954,1751930493697449994),(1955,470969739224293079701220480315445999779858),(1956,15053088153034193207368),(1958,12765628834200420605963),(1959,1139543212648267893),(1960,139104933011676),(1961,9335174027911947329752),(1962,13872496542763753201720),(1963,38689205319406831364472861),(1964,1751932693525970950),(1965,1630427866926506043),(1966,891425031574052344718489354278),(1967,101717040799912),(1968,1085491220086915232),(1969,111225898334040836727963696),(1970,767614100285683726121861111835),(1971,16624648679264642234662918),(1972,2029376059480547147786),(1973,17833574498879822037737478),(1974,139104530211029),(1975,136904298823840),(1976,136904298463389),(1977,1139543212782420168),(1978,61479310120983581885907971940762877992),(1979,9335174031210683621558),(1980,8195009592078595304595239553302568),(1981,222653185146895),(1982,1360119526280503334),(1983,950361788171845811),(1984,139104530170069),(1985,139104396075184),(1986,123709823377553),(1987,23878461900915643932540943),(1988,132505983983792),(1989,1918659564041710747663),(1990,157783140155406),(1991,4612122918723365797937),(1992,129206173704365),(1993,3173083196499941277706),(1994,139104060121269),(1995,139104597409885),(1996,307045703770685282121968681004),(1997,1139547611231355037),(1998,626472924366146514227314466984),(1999,9298276039462697451619),(2000,1139544311555612853),(2001,9335147005214604058805),(2002,13429788193594314154028),(2003,132506654941360),(2004,113812742193227),(2005,15053101672080754696236),(2006,4125806661722910735585412702219999988033052682),(2007,1139543212715466909),(2008,38689869460746878073782314),(2009,7261399777570449922909246547361830),(2010,9150598491436738052296),(2011,123709756252305),(2012,10551947481162623221791),(2013,234214120738668559),(2014,1085495617529675945),(2015,13355929156955451023419),(2016,1121520017038999712),(2017,1116992773615460380),(2018,1441218404903288849),(2019,27504981055796855435386886),(2020,132506654736553),(2021,234214119866187782),(2022,11806492734449621663761),(2023,8117337594290481823883),(2024,9187573048225874731192),(2025,13208332681419566997559),(2026,1747427995192492072),(2027,1824007878944710671),(2028,9187577550176570228920),(2029,136905372278929),(2030,16644489273),(2031,117659959279639),(2032,85765866643483),(2033,10551960991959693385750),(2034,2596388618048186549767325564010527),(2035,9335110971468507898056),(2036,1099011915513651410),(2037,16174678121),(2038,76170370064709454267670543),(2039,138554572505200),(2040,4612122919274464084000),(2041,200662080110598),(2042,264946977058585738679398146062),(2043,72846340961481884616433862),(2044,9298244509318174638284),(2045,38689094625413994817773590),(2046,32038674240282247750041606),(2047,74962256289190917616443486),(2048,1121528813870317752),(2049,15827716260403152658446),(2050,12027736552154121953286),(2051,1139547611097522381),(2052,38689205319406831163146266),(2053,563003285976973352),(2054,8966113035201688486074),(2055,981886983952621703),(2056,6863008500583537827867),(2057,66498483964537087903039633),(2058,1139547609419653304),(2059,1121523865061081225),(2060,2029376062228789387274),(2061,1139547611231772845),(2062,544997683627483168),(2063,132506654679185),(2064,7018293135022669957784852675117087),(2065,8634116679520659103951),(2066,13356582241024900415530),(2067,13872496536165609562167),(2068,8855491110951476633678),(2069,1117005969499996217),(2070,139104060399773),(2071,927827291655487521),(2072,111829881506892948957519927),(2073,9298212975316300472413),(2074,1824007880823758854),(2075,240187873893867318274211004422),(2076,113813011087375),(2077,9150670554528803823816),(2078,5111781311225973638434198656811208),(2079,67706339863981644793864328),(2080,1085496717645291693),(2081,128105185681579),(2082,13208386729564038815799),(2083,1121528812863414441),(2084,5801348568476083368658189708673056),(2085,7626800101776549144912080545464376),(2086,2064443),(2087,74962256293718160368271494),(2088,1080992565912535083),(2089,708177872841491411418101317646),(2090,927843788423381007),(2091,9663946783),(2092,9335174031759701098680),(2093,10603995169),(2094,10552249228936069210144),(2095,8855364983771751915550),(2096,123155906789409),(2097,8855473044873370263623),(2098,1139547609419407541),(2099,13824679951),(2100,10551947481160811274269),(2102,131947905556559),(2103,131955220553809),(2104,1747463179698798632),(2105,9003105606939157668054),(2106,21270163250965454835942610633312895008),(2107,9335137998015013798060),(2108,623995230898868868974619549850),(2109,38689795628729638756933664),(2110,9298140900131283918875),(2111,2064570),(2112,1135035761441079339),(2113,4722789842127486705675),(2114,1058470170803527819),(2115,5801308950768048777618012655312918),(2116,38690090848697360352739384),(2117,113257281757265),(2118,4746623651377128888916124323504210),(2120,1040455771018895529),(2122,896339318646771018263444283420),(2123,1117005966950203407),(2124,41377150566335502281676800138623418525),(2125,136904298455197),(2126,1094496219781808306),(2127,102266997989527),(2128,1058466873409659027),(2129,76171182131347190535807123),(2130,8670987648569691291786),(2131,12550152225),(2132,102265051390010),(2133,129206508986507),(2134,75264635376620353927921863),(2135,75264635376620353927962834),(2137,1080917243057602639),(2138,10604478497),(2139,1139531116342124698),(2140,1035914782559707169),(2141,10469777441),(2142,11544100917),(2143,224854087729192),(2144,9335169515515353694236),(2145,4361035006755085726420843729510426),(2146,11289920815906983141394),(2147,8855419053355559501905),(2148,109412398870107956041179215),(2149,708169410360627974136431861792),(2151,136349911810107),(2154,1085494518286573769),(2155,3383424),(2156,136354072633434),(2157,8634058081589755789391),(2158,106394327491054646451732512),(2159,344406966321081348933933545709041872461980),(2163,73450582442805770187129014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536742,get4 s2536742 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536742 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b46040810b1241 0x20647a5c0810dcd 0x1fe417e880d101e 0x3b4441c506b8d02) (w 0x5a483588731046 0x3e4432e8aef1c2e 0x26ec0f586010466 0x33dc57685a30b3e)) (q (w 0x5ec27a83b11632 0x3a3c70a8b270a4e 0x13c413b847d1c66 0x1f940d987da95db) (w 0x2bb447f8a609c2f 0x2c9c67b84f50762 0x11f47478e151632 0x9de71984f104ee))) (q (q (w 0x13c627084e51ff1 0x427247fcf171c6d 0x25ac4164aed8866 0x1b435b4b1982d2) (w 0xf1424a8e4f007e 0x146c3ae897f0e96 0x1f640b4837307c2 0x11c4792406d9062)) (q (w 0x13de41b8a0909ee 0x24ec0b18f190fcd 0x3c640b146b782d2 0xbdc7e547d982d2) (w 0x1f6405d80e3022a 0x2045b18a951812 0x223c44a882d1086 0x13da593c16910ce)))) (q (q (q (w 0x236c56584f79306 0x5a458c83d707b6 0x117e1f8845e9633 0x5a41b98a950792) (w 0x100e23884029c2b 0x44470a88a503b6 0x1cbc4b380db02c6 0x3024232835507ae)) (q (w 0x236c4b58679120a 0x5a404085f30882 0x3a3e25785d703b7 0x117423083f116ed) (w 0x3a3c58c4b7782d2 0x2c9c2f984410ff2 0x403427889410606 0x2ed2593c4af04ee))) (q (q (w 0x302421280b708e6 0x22c454a88db12d6 0x21cc4538839112e 0x17cc2578441164e) (w 0x403418184f11282 0x13da593c16904ee 0x25ac565847307ae 0x13de0b4883711b6)) (q (w 0x2d9c8068301164d 0xf5c17b8944964f 0x8e411a847108e6 0x21045b188db12d6) (w 0x214c18081691112 0x3524278887f16ce 0x12bc59388651116 0x1ffa593c27701ea))))) (q (q (q (q (w 0x3d43fb90a709e2 0x2162593c277164e 0x223a5dac84f152a 0x2a545cc4d49952a) (w 0x36c6e485d29733 0x5ec0b4886f0d86 0x149c50481951bf2 0x13946ac8eab1db6)) (q (w 0x29ec31f83f104ee 0x12bc593886f0a6a 0x35240ed8e769d1f 0xfc44378a090ff2) (w 0x76e18185350c7e 0xc0c59a8b991411 0xfc45da8e8f03b6 0x3d4257886f0c7e))) (q (q (w 0x2c9c29a8a7b0bae 0x13946728d5883b7 0x3d9400a826c9733 0x16242c585490dce) (w 0xbdc56e83f1152e 0x253c232835519a6 0x25ac4b286a10eee 0x1f3433c90c311b6)) (q (w 0x20f476e90831596 0x21cc43588691052 0x16260b4894110ce 0x211c53880472031) (w 0x2a5454b84971812 0x2b7417b83f11412 0x236c4c1846518ae 0x16243ff81691596)))) (q (q (q (w 0x16264a086410be6 0x22344218a6f1059 0x12bc2c4458b82d2 0x13b41ce8e6901ea) (w 0x29ec13b81db1732 0x2fec4ee8b270a6a 0x277413b81db1732 0x76e3fe900d0602)) (q (w 0x4324333879f0c3d 0x1d2c4dc8a170f82 0xdcc24a82fb0ea2 0x2fda2c4c1690b52) (w 0x187e27084e51d56 0x1e643e085091739 0x16a43c58783125e 0x4322284c16907be))) (q (q (w 0x187c42a85091f3e 0x216c42f858907e2 0x12bc427885910c2 0x4072284c86f0a76) (w 0x21c4436883d1c72 0x7ac172458982d2 0x259c0b3822d0206 0x2414040823d129e)) (q (w 0x2a5441888a30cf2 0x21bc25783030b12 0xc040b4860707e2 0x187c19d846101b6) (w 0x35622c4ceab1ab2 0xc042c48eab0d46 0x302458c882c8b13 0x224230fc5f30882)))))) (q (q (q (q (q (w 0x1a8e44b888f162e 0x1cbc1ef8e151145 0x19e44b580db0102 0x1a8c82d861f09ee) (w 0x12bc22083030ff2 0x14242c4886f0be6 0x5a407a827703b6 0x13dc21b848889ef)) (q (w 0x76c28485891cd2 0x228a27bc0f504ee 0x11f484c450987be 0x29022c4c4e109ca) (w 0x24bc3cc8033061a 0x187e1ef878b0f06 0x1b2351c79d1005 0x246235bc7ff0d6e))) (q (q (w 0x43223cfc60f15b2 0x218442d88550c3e 0xb9230fc84f10b2 0x2409389658412) (w 0x198430182551c6e 0xc042a58303215e 0x14a430f8c8508b6 0x3d40ed82770b12)) (q (w 0x1422093c4f7095e 0x5a41e483c706e6 0x20cc71a876484ab 0x25fc12a80811072) (w 0xc7c3ff85190eba 0x3e421f846302f6 0x5a44a084650ff2 0x95449c822c8a13)))) (q (q (q (w 0xc7c5188df90ffe 0x70401c8555150e 0x7ac10482190342 0x25c30682e50ca2) (w 0x4ac284800904f6 0x12bc18087f90606 0x31341d98c850b12 0x24446fc86b6812f)) (q (w 0x12bc0818143014e 0x20ca284c941027e 0x3f8c41c88312192 0x1da43ae88f50f06) (w 0x10fc0bd87ff0a32 0x3cc00f87f90a12 0xd145d6846301b6 0x31341d98097000e))) (q (q (w 0x39a4642812708ca 0x1624294861f1282 0x3d40ed827709ee 0x1fe204bc169095e) (w 0x4ac17281eb0d46 0x1b441641278a52 0x24446fc88f502c6 0x50c24b80a70eaa)) (q (w 0x5a409f84af0206 0x2a0c7af865c80db 0x1fe403682e50412 0x30c46028029003e) (w 0x225a00fc0051282 0x416c28c406d96e6 0x200c1b9858f00da 0x1d443a58a170eba))))) (q (q (q (q (w 0x25040818123092e 0x7ac351450982d2 0x11943fc850905ca 0xecc0938301003e) (w 0x10cc303860109da 0x14a430f809707e2 0x76c13b84f70b12 0xf2200fc4af01ea)) (q (w 0x156418f85e10e5a 0x8f40408c431b46 0x2244416806d06e6 0x25e0b48941111e) (w 0x1e7a093c23d1a31 0x24cc12a45099196 0x69c0fe805d00d6 0x2bdc18f812b0a12))) (q (q (w 0x250418180971b46 0x1fdc3fc8d790766 0x155a04bc1690b12 0x25c00283451b22) (w 0x69a04bc7f70602 0x380412a41fd95f6 0x1740bd806b0ffe 0xb8416f8919087e)) (q (w 0xc7c229860f04f6 0x250418087f91b46 0x9560b484651af2 0x1ffc82d8ce90a31) (w 0x11943fc81030246 0x8cc543412382d2 0x37342ac802119fa 0x20141ef854f0aae)))) (q (q (q (w 0x5ec18187ff0336 0xd143fc8123087e 0x25042578255000e 0x11946bc83b30b12) (w 0x13b43fb809702d2 0x13dc2c4801f14f6 0x76c1ca827701ea 0x12bc5da401f8ffa)) (q (w 0x37fc43440979342 0x21cc438902910da 0x29c411e88a28247 0x1e640918a9504ab) (w 0x268425783010d52 0x18fc1f880970606 0x76c00f853514f6 0x25e3fe816901ea))) (q (q (w 0x95c15f8b6d1b91 0x1a84305865d0cb2 0x20f43e187cd0c22 0x40a4340830102d2) (w 0x3f8a091c53510e6 0x2ddc47a80db1c72 0x282424a80810eaa 0x23fc307439582d2)) (q (w 0x9541b9839507e2 0x356409185350606 0x25c07a87f708fa 0x12bc13b81db003e) (w 0x3d43fb83010df2 0x61c61d409783b6 0x1be445688971072 0x1194859412382d2))))))) (q (q (q (q (q (q (w 0x95454a83f115ba 0x1fe437c87ff0606 0x39a407a87f7095e 0xc040ed801f012e) (w 0x7e3fe80f50fee 0x125204bc1870065 0x23fc1f8860715ea 0x385a0edc16905ca)) (q (w 0x7ac1188fdd155e 0x19e44c1894f03b6 0x6540b48df91596 0x149c706886f02f6) (w 0x3aac6ac83030f56 0x403400f84af0602 0x76e13b84e509c2 0x149a12ac7071225))) (q (q (w 0xb145354395832a 0x10cc21b8adc8767 0x1c14734903d09ef 0xa8a284c01f03b6) (w 0x1f342c4c6a114ea 0x3f743fa861f82d2 0x226c85c85dc8d47 0xa8c3c28ef9111a)) (q (w 0x22aa354c16908ca 0x25c41246b78f8e 0x25e41e88491086 0x1a8c09182f704d9) (w 0x11c00689930ff2 0x105c24a84970016 0x260c2f98add07e2 0x48e0b489931596)))) (q (q (q (w 0x2c023800d04d9 0xfc420b8495092e 0x17cc30882890c1a 0x1adc44a46a382d2) (w 0x1a8c35446b790e2 0x119435b82c511b2 0x168c10182df0246 0x260c18184af012e)) (q (w 0x1a84482892f1596 0xeac0b489930f9a 0x3d427b84ed0762 0x7c3828e69201a) (w 0x403418081db0a12 0x6542e089c8812f 0x149c6f88c210cc2 0x3f4471f41238af2))) (q (q (w 0x2e0c3838311057e 0x80c11683970dc2 0xb945188df903d6 0x13940bd8143032a) (w 0xc0c7b886f908fa 0x403423e8d590246 0x23fa0edc277003e 0x11f418181db0c0a)) (q (w 0x76e00f8097201a 0x69c5bb82011a51 0x15643308c6b0566 0x6543ee809311e2) (w 0x216c7b88e0d028e 0x138425786810246 0x21844278c6909ca 0x41546ac8c370016))))) (q (q (q (q (w 0x335c13b8305003e 0x3d404b847d03b6 0x24e0ed830102d2 0x1b8411680810fe5) (w 0x3c440bd83110e0e 0x250415f82950ff2 0x1bac040822c8247 0x416c28c87690fe6)) (q (w 0x197423287f90b16 0x18ac0b489410246 0x7ac1718c6d034e 0x168c11983030af6) (w 0x12bc4dd85e90b8e 0x48e27683ab0762 0x21b476e823d1b7d 0x6cc42441db82d2))) (q (q (w 0x139611e84e19136 0x142656e860114c1 0x142423290b30ffd 0x167c2d181eb03b6) (w 0x9dc0918941095e 0x40341d583b1012e 0x39a438284f709da 0x20ca00fc01f0126)) (q (w 0x24e44d88491e96 0x10f46428a831db1 0xc0480640978866 0x1eaa00fc7fd003e) (w 0x23dc86a41239cb2 0x221c30f41db9292 0xb142578535211a 0x5a44ab8fe284ef)))) (q (q (q (w 0x9de13b87fc89db 0x20dc08580810fb1 0x9dc4448821114a 0x149c0bd87f90606) (w 0x12bc80681db11ee 0x36c3724277803e 0xdcc11d8b77045e 0x229477c87ed212e)) (q (w 0x14260c989f50d0e 0x1a1c4108ff51149 0x436428489870102 0x149c0bd87f904ee) (w 0x7c25781db11ee 0x29140b8882483b7 0x2a544c183f1155a 0x203c42386871596))) (q (q (w 0x149c0ed88411096 0x7c27184af11ee 0x436a0edc1690ff2 0x23dc5fb83f11e2a) (w 0x1fe426f84e3095e 0x303213bc01f03b6 0x291430786ff01b6 0x12bc54a83f10d92)) (q (w 0x64c293450982d2 0xb1428488028b17 0x3bcc41b45c78a6a 0x187e0b48821114a) (w 0x1ff42578f150b8e 0x76c271900d0606 0x171e00f82770ff2 0x5ac556858b1049)))))) (q (q (q (q (q (w 0x19e456589b91306 0x211c42288490ab6 0x171c420884b101e 0x1fe400f84af11ee) (w 0x5a413b81db1e2a 0x260c06e8f4682d7 0x2dc4804835508e2 0x5a477688db1596)) (q (w 0x204c414810b03b7 0x9de433886510e2 0x12bc4cc85f30882 0x5ac806830320c2) (w 0x26ec1198b628b8f 0x89c70a46a382d2 0x1bfc39780db123a 0x1b2433c8b6315ae))) (q (q (w 0x69a354c169058a 0x2cb464386b79f92 0x223c085893b0fce 0x95c13986a91062) (w 0x13bc21e8dc7086e 0x1a8e25783030d46 0x4441eb83db0805 0x2a540ed8eed11b6)) (q (w 0x1a8c40d880d102e 0xc0c2f984af0882 0xc0c257861f02d2 0x7c18190611332) (w 0x1ff42e3816b201a 0xf7c0c5896a83b7 0x223c779882c8317 0x2072201c169102e)))) (q (q (q (w 0x260c1ef905f155a 0x171e0b48acb12d6 0x90c12382f50d2d 0x1dc3878f450622) (w 0xcc27f8dfd0ed2 0x20c4451810b07be 0xb1420185c71036 0x100e4cc90610c3e)) (q (w 0x221443f82c50ad5 0x9dc20190611112 0x11040ed89dd20c2 0x5ac4cc85f3095e) (w 0xfc456f41db8fea 0x9de0b48a9511b6 0x1e405a847113bd 0xa9c2b0851900fe))) (q (q (w 0xecc497822f123a 0x1c2438686e10dea 0xb140d983110e0e 0x76c86f440382d2) (w 0x422227fc16b003e 0x22446a483f115be 0x266444a888d12d2 0x9dc40145c782d2)) (q (w 0x354213bc9990b8e 0x1ee432782f508e6 0x34643b08243048e 0x21fc2ad82c50066) (w 0x20544448881110a 0x418213bc99904ee 0xe7465e82770606 0x7c29a8bd709de))))) (q (q (q (q (w 0x5ac0ed84ff0ff2 0x21220edc4af201a 0x76c40788430316 0x266425784ff0ff2) (w 0xc720b5c16902d6 0x297c5eb84e30246 0x2b120c5c01f0a66 0x76e00f84df09c6)) (q (w 0x3b7448183b30e11 0x9de434855b107a 0x40ac43688f71c72 0x1fa227fcf1510e2) (w 0x1c7a2e3c89b1b96 0xdd419981fb0db2 0xf1c11682110362 0x1cc2f1822f078a))) (q (q (w 0xcce0b487e507c6 0x8ba30fc55b0765 0xccc0d9861f212e 0x1b844bf89b90b8e) (w 0xc4438387090e16 0x11042c589f51462 0xcce23d834d1e2a 0x171e40c9069105d)) (q (w 0x1ae42e381b30c3d 0xb1448187070e12 0x3be404086a48b8f 0x8f42e38821106e) (w 0xcce78a8333100a 0x6cc481861f0e11 0x22244408885058a 0x161c07a89490666)))) (q (q (q (w 0x62c0ed84ff1e2a 0x1f6a199c01f02d6 0x171e2c58fdd174e 0x2046be86b904a9) (w 0x156c11e85c7104a 0x203c422884911ee 0x3c5419988411096 0x5ac0c581db09fe)) (q (w 0x23dc29341db803e 0x76e00f81db02f6 0x21c4815827710d9 0x13f417a8d5084ab) (w 0x9de0b487610a32 0xd240118029150d 0x11945a9433388c2 0x1a8415380db0666))) (q (q (w 0x28c411c823504ee 0xb140d984030466 0x22ac40e889b1122 0x266412a839d095e) (w 0x1c240d983b284ef 0x15ac481888d1176 0x27d42b54333858a 0x12bc13b8333112a)) (q (w 0x9de4cc8255197a 0x2114424855b024d 0x9dc42581279086 0x13dc2778a3704aa) (w 0x5ac0c5801f095e 0x5ae0ed8cbd1332 0x1ffa13bd02f10cd 0x76c0b58403a176)))))))) (q (q (q (q (q (q (q (w 0x20ac08e84c682d7 0x104040807f016a 0x8ac117891d054e 0x1c1c37086f50e96) (w 0x3e9a08ec2c50622 0x15540d4811d0466 0xc0c404833b0ae2 0x12bc3fc899901ea)) (q (w 0x225480e8890823b 0x309c5e141db82d2 0x15ac44288a3152a 0x30ec45544c7858a) (w 0x1fe408e81db098e 0x139c4cc813f095e 0x7c0b58bbb0676 0x4763fa8169201a))) (q (q (w 0x27d440185090ff9 0x13ac3fc85351332 0x47400f816b09ce 0xccc402411d8fea) (w 0x2044b741db895e 0x3be441b823d0066 0x49a199c8ab112a 0x954181833303b6)) (q (w 0x12bc08e8ac50246 0x139c4cc84e909d6 0x7c0b5900d1776 0x22540c38836823b) (w 0x40341818bfa8247 0x7c0b584e7023a 0x49e0b48a92823b 0x323a0b5c47d0a19)))) (q (q (q (w 0x10dc04b41db83be 0x5ac313900d1b6e 0xb9204bc01f023a 0x320c07c85990276) (w 0x105c3028d3102e2 0x252432c8e751b92 0x62c313900d08fa 0x7c08e80971be6)) (q (w 0x32f427b8db68277 0x25c0c586270276 0x227204bc01f023a 0x313432c85750a6a) (w 0x57c419413b8c4e 0x2be43468a2708ae 0x36c4888a311bf2 0x50c0a28dc91566))) (q (q (w 0x94417283030206 0x17142cc81a704e6 0x169c257813b1be6 0x15647cd82bf1502) (w 0x313432c857909ce 0x320c5dd862709d6 0x7c806811d012e 0x394200fd00d0602)) (q (w 0x25e00f8add09ee 0x4766ac8eab1835 0x59209dc16902c1 0x5a4225414382d2) (w 0x57e0b4851c828b 0x58a0b0c1690a31 0x5a40b3416382d2 0x59e0b4849882cb))))) (q (q (q (q (w 0x12520b5c169092d 0x5a428d418b82d2 0x9560b4851684a3 0x1142199c169089d) (w 0x5a4226444b82d2 0x113e0b4849a889b 0xf1a1e2c1690789 0x5a41e143c782d2)) (q (w 0xf260b483c88787 0x26ba228c1690d85 0x5a4460445782d2 0x125e0b48a9a892b) (w 0x2a4224cc16909e5 0x5a456b449b82d2 0x13ae0b488d8898f 0x1f32277c1690d91))) (q (q (w 0x5a456544f382d2 0x13f60b4867889ef 0x2b4a27fc1691579 0x5a4202450982d2) (w 0x14360b48b70880b 0x1e2228bc16917bd 0x5a4656451982d2 0x14760b488dc8a37)) (q (w 0x238a2b5c1691735 0x5a463145c782d2 0x187e0b4896a8c0b 0x1f0a33cc16911c9) (w 0x5a477046a382d2 0x1aa60b48b628d4b 0x3bb2361c1691ddd 0x5a417746c982d2)))) (q (q (q (w 0x1b660b48f5685df 0x3fc2372c1691f61 0x5a46df46f982d2 0x1cb60b48fe48e0b) (w 0x40223a5c16912bd 0x5a480e475582d2 0x1e0e0b490748ec3 0x24823c2c1692091)) (q (w 0x5a468d478982d2 0x1eae0b490888f3f 0x274a3e1c169120d 0x5a484347c782d2) (w 0x1f660b48b748f9b 0x262437c16919f9 0x5a4557409982d2 0x22760b48ffe910f))) (q (q (w 0x41ea460c169122d 0x5a42ee48cb82d2 0x23660b48ffa8bbb 0x2bca46dc1691fc5) (w 0x5a461648dd82d2 0x23960b4893c91c7 0x29920b4c169103d 0x1d4c532481fa006)) (q (w 0x24163408b5511e3 0x17b457083ad16f5 0x245e69d8a50920f 0x202a490ca5b012d) (w 0x120c64486818d02 0x24e63a283329267 0x24ee23e89771929 0x69a49ec2ab1245)))))) (q (q (q (q (q (w 0x24b464449419cde 0x276c33049578c4e 0x37c42bc821f0cb2 0x24cc28f495f9842) (w 0x17047c885ec9267 0x24cc240851e92d7 0x256c2254933900e 0x2524528895e92df)) (q (w 0x382c414495f89c6 0x17b2431c863107a 0x257c340497f8b82 0x220a499c8071266) (w 0x27941cd498783ea 0x264e1e983d10696 0x50a4d0c36b0315 0xe044a349af80de))) (q (q (w 0x276e0128a2c93a7 0x2c1480082970c79 0x476269811c93bb 0xf4a14bc29705a1) (w 0x3c44d849e5810a 0x9441d485e29363 0x28261f2875d0f32 0xf1a516c0f71a85)) (q (w 0x12cc1284a378102 0x37242c04a5f87ae 0x298608481628b03 0x3ea535cf8d0285) (w 0x57a537c0050012 0x277a538c6b90eba 0x8aa4efc4270176 0x72c6d04a818396)))) (q (q (q (w 0x8b40598045002e 0x1bac0a18163045e 0x2ad2543c28b11ea 0x18cc5824a91882a) (w 0x26064c082509527 0x2a6e59c821f1555 0x2ab60fa82ed0b71 0xc42557ca811d31)) (q (w 0x67a543c70f150e 0x7b40f9869b05ce 0x8bc11681ab0362 0x23d427741ed8dd6) (w 0x149255ec1651567 0x68c2c24ac589ce 0x2b4e1b280389597 0x3c0256bc1f50a11))) (q (q (w 0x29fa56fc6bd0d42 0x8fc45b4af386ba 0x2bd64c1844e916f 0x2be62ff8bab089d) (w 0x1cfe39f89830315 0x2f4a58bc3fb024d 0xc5c18d8c450ae6 0x2c9e7de89289633)) (q (w 0x113a5a9c7450201 0x3e5432e4b5587f6 0x2db6345880496c7 0x20225b8c52b1149) (w 0x35b45824b738d0e 0x3fcc2dd4b758ade 0x2e6e1d583969733 0x2e7639988f502c5))))) (q (q (q (q (w 0xf44054804f00d1 0x1a044c5893680d3 0xcd456a8b469317 0x25247168d25148e) (w 0x147c47584d109c6 0x2eae3408999174f 0x13444af8e2d1291 0x3c340d34bb58a3e)) (q (w 0x15e45e1c5cb0cb2 0x19b25efc6811be2 0x17242f486538ca6 0x2ed40ef8bdf063a) (w 0x262e5d5898b0d02 0x17bc2f685791ee5 0x262e3408bab1316 0x2fde346868b1121))) (q (q (w 0x262e340898b174e 0x2fdc31983cb0cdd 0xf2e18c86811e2a 0x2eac34086331c99) (w 0x1bdc4214ba78796 0x1a34446888f1126 0x18cc219866e8def 0x3b22606c6811756)) (q (w 0x224c421852b0ef2 0x1de6346888d111e 0x69c78580911325 0x19bc643830312c2) (w 0x2a0c3408779127e 0x197415f86590ab2 0x2b6418f82b301b6 0x2f5c606845d08b6)))) (q (q (q (w 0x2a4c32e8ba70a6a 0xf2c5d58bb50c66 0x1a044c583190636 0xf2c23e89368797) (w 0x262e33686808ef3 0x2524549cb690639 0x266478a847708f6 0xf2e34083cb0ef2)) (q (w 0x8223bcc68710bd 0x22325d3c219196a 0xe6c5704bab8d1a 0x17bc65a85c90af2) (w 0x22a25dacaab0bda 0x19645b948a98d16 0x21ec1fd8884981b 0x5c5c44c278d16))) (q (q (w 0x1d142a481cf0896 0x1e9c3d4837911c2 0x226c29585f90a32 0x1a2c43d88851146) (w 0x22a46068611184e 0x2c1a680b1131e 0xc7c56d8ae11bd2 0x190465a8b470736)) (q (w 0x147c27184af03d6 0x2dcc5d38bb517ee 0x2d1a28cc6810796 0x138c28c87a79bca) (w 0x2e9c5da8bf70a3e 0x14665b983cb0d02 0x37c418e8b391619 0x1ea4319866c8f53))))))) (q (q (q (q (q (q (w 0x2db42de83cb16e6 0x146628c887b8d02 0x33ba454c68d111d 0x15e45be4b898af6) (w 0x17b455585ef0b92 0x179c3294b7d9f06 0x2f0c2f4465396fa 0x2e2434083cb0ca6)) (q (w 0x15e47a94ba796e6 0x147c4a48bb59be2 0x1a045b98ba71787 0x30362f38660974f) (w 0xeac613c6710d01 0x14dc5bc8a0b0736 0x30346f88b3915c2 0x1a045be8ba70d9e))) (q (q (w 0x2db428c8b730796 0x18cc26a866e8a33 0x25825bcc68109ab 0x2e243304ba7976a) (w 0xc742bc8bdf176b 0x2e9c4ab8c130702 0x255e5bc86811a72 0x1a044ab8d3917ed)) (q (w 0x24d47ef814292af 0x1a344494b799222 0x2dcc4ab8518981b 0x120c5fb45198796) (w 0x5cc0cb49579e2a 0x1344292835d07a6 0x2292616c5190d02 0x2edc3bc4c3b8d0e)))) (q (q (q (w 0x68c00380d71b52 0x1ac119824f0122 0x13446168a4f1876 0xc641e989b70906) (w 0xdac1ae8a7f0b4e 0x17a42e58067071e 0x14644ab868106c6 0xc0447a8b7880cf)) (q (w 0x163c49f878d0606 0x313c5d5852b1b52 0xf2c7a88539181a 0x17a42d389b70466) (w 0xf4c035868106c6 0x29fc454836b12ae 0x1464033899906ba 0x19a44e4865a8ef3))) (q (q (w 0x172c03389990ef2 0x255c4db86810bd2 0xf34695851906c6 0x1464340835d12ae) (w 0x1de6567868080cf 0x19c28c8961063a 0x304a3c6c3810d02 0x2fdc26884811ea2)) (q (w 0x1a0428c83cb1e2a 0x322c20f49578f1a 0x25845088d6b0862 0x1a0403385190796) (w 0x2dfa4abc9570f1a 0x255c4cc84d115b6 0xc723c6c6810f1a 0x255e2408ae1200e))))) (q (q (q (q (w 0x24da5bcc95b0899 0x14640338b7312ae 0x255e5b686810796 0x3c5443d8b4116f5) (w 0x1e3403383cb0d02 0x334469d478d92ae 0x1464528868100ce 0x1a2c40289570f1a)) (q (w 0x2b3c18e468b926e 0x2fdc59c8cd10b92 0x19c28c86811332 0x19ba345c68b12ae) (w 0x14643408439086e 0x14641e584868f1b 0x29421e5c78d00ce 0xf2c3c6ccd112a6))) (q (q (w 0x146403389570d16 0x401c5b640678d02 0xf2e28f868114a2 0x2dca28cc0a307a5) (w 0x1de428f43cb8796 0xd7428c89b68d17 0x3c54746868b090e 0x19c292851f0d02)) (q (w 0x245c5b643cb8796 0xf2e340851f0796 0x172c0d38f0d0cdd 0x26645fb8fdb184e) (w 0xf2e34080670796 0x2fdc4cc8ba70d01 0x3c342f386588d17 0x1a2c5be824b034e)))) (q (q (q (w 0x2fdc0338fdb0d02 0x92c0d38e4b1332 0xf2c340868b16fa 0x26640338bf71fb6) (w 0x69c7868b628d17 0x3f6c34085ed0496 0x1de64cc806717ee 0x2d8475382e5060d)) (q (w 0x1a422e80850116 0x10cc2f382cd0522 0xc7432c865d1552 0x16f433481a7168e) (w 0x2eec3bc85cb0b92 0x1a043458bdf174e 0x19c5fb8fdb0796 0x9c4172468b9332))) (q (q (w 0x2d840058da9127e 0xdac250806b0112 0x34ac1e683d313ca 0x16f418e88a906ba) (w 0x8cc34085a70b92 0x3f6c21b85cd034e 0xf2c3458f891332 0xc1a138cbf700ce)) (q (w 0x9c433644a1857a 0x10dc2e681a71e1a 0x26645fb8fdb0d16 0x9c61e580670d02) (w 0x14662f68bcf0a31 0x317c50d89850ff9 0x1fec5b989330fe6 0xcd418f858b095e)))))) (q (q (q (q (q (w 0x28c0d383d106d6 0x2d1c1af85ef049a 0x14642e584e30b7a 0x25242688d2b0a4e) (w 0x1a0403383cb04e2 0x129c64a406796da 0x9365a38c4d1bda 0x9c6033868d10cd)) (q (w 0x305c2d38c010e85 0xf2e29583271726 0x1dd450c81f51d45 0x129e29582710a86) (w 0x1a2e200826715f1 0x7c60fc81f11731 0x1d4c3a1cf971c9d 0x1a2c0f88ea30f16))) (q (q (w 0x17e23bac3730cc6 0x1e1c3ce89c3085e 0x7c43608ea307ee 0x1dd408d81190d1e) (w 0x198c25383230656 0x9c45fb85d70d02 0x10bc3d244a78a56 0x1e1c4e1848f194a)) (q (w 0x46c3a1448f8b1e 0x46608c868a8237 0xfdc227848f0315 0x46434e87b30e36) (w 0x150c00d83230236 0x1e2c3bb87530a8a 0x1944253858f0f0e 0xe742e485e90ab2)))) (q (q (q (w 0x14ac1e58877189a 0x2fdc23286810cc6 0x9c41b989990c82 0x313407a8c3e8233) (w 0x30343138d6316ae 0x19c34089430232 0x196a07acbf71332 0x322c067893d06c6)) (q (w 0x46631389790c12 0x77c0d38c5f0ded 0x17bc32d85cb057e 0x4642eb86410bd2) (w 0x14d45d588a901ea 0x1a044cc8bf705a6 0x258469d8d368237 0x30a4334811a8647))) (q (q (w 0xc641b18df108fe 0x3d408c8323062e 0x19c34088a90a6a 0xb4c5d58bf71332) (w 0x24a4328866c81eb 0x266434080f50b7a 0x19444c540f597ee 0x1a042de89290233)) (q (w 0x17a208dcbf71332 0x4665fb89990232 0x2e4c606862720e5 0x266423286811286) (w 0x236a1e5c87704e2 0x1d1c26e88f5216a 0x24d47ef83330cde 0x1a0413883010606))))) (q (q (q (q (w 0x19a4614448f90ee 0xc8c18c848f0c4e 0x313443b83270796 0x14d408c85a70b92) (w 0x3d449f811b1152 0x119403386811756 0x3d61388bf71332 0xb9449f81f50dc5)) (q (w 0x1c1048d67093e 0x15540d481c1000a 0x10dc306831d06ba 0x2bbc0d3866f0522) (w 0x14e43138ee503be 0x22a46268c510a52 0x24a411985a70b92 0x15bc5558b391536))) (q (q (w 0x2664033868101ea 0x138c5b4406797ee 0x19c5288b7281eb 0x46e2718d3a8233) (w 0x19c5b981190d02 0x644291406796da 0x39d432c411989ce 0x3e0a138cb050413)) (q (w 0x106a191c5bd0fd6 0x42c41043cb9ca2 0x123e5ce83c48837 0x361c1b581031321) (w 0x172c33844a7894a 0x2bdc2f585388d17 0x2ed22f5c57b131e 0x92c0cb46e38af6)))) (q (q (q (w 0x2dcc5e189368def 0x19e340806716da 0x17ac340ca9b034d 0x30422f5cb050c6a) (w 0x2e2435a4743a1ae 0x17a433086590b96 0x1ad42bd8a288d6b 0x1de658d86b48eeb)) (q (w 0xc1418e86331db1 0x1e1e04683d1070a 0x253c5f7890f0f09 0x299427e82e512ce) (w 0xe144a5805d00d6 0x25244888abb0f17 0xc741c283b71776 0x9fc37d865d0c66))) (q (q (w 0x874125823300ce 0x86464185371416 0x1dd43bc87870bda 0x1e9635a85790af6) (w 0x2aec18082810f15 0xedc5dd89491222 0x19c319831d070a 0x1bc0b142819906)) (q (w 0xa0437d865c870b 0x87412582330f4a 0x86464185371416 0x1de400587870bda) (w 0x1ad42bc857b0eea 0xa061d58d82843b 0x19c4319831d060a 0xede00485790cda))))))))) (q (q (q (q (q (q (q (q (w 0x3c4c42b874b1075 0x18cc6ee831c8df7 0x1bec035866d0ce2 0x15e403384fd129e) (w 0x92c10e83b70466 0x320c29b8a0b0d6a 0x1dd42f687790432 0xc0c140831c876f)) (q (w 0xedc33686710c66 0x1ad42bc821d0012 0x1dd43bc85ed0496 0xa061d58ada843b) (w 0x19b43388633063a 0x1dd410e86b50af2 0x3c2c7538964843b 0x10cc5be8a450606))) (q (q (w 0x17242de85e71b6e 0x392c5d38bbb1292 0x69435a857918c2 0x87431a865d0522) (w 0x264c0358450876f 0x1dd603387f3216a 0x1c1c19689bf1cb9 0x1dd40bb806921ae)) (q (w 0x10cc5be8a4501b6 0x19bc5d38bbb1292 0x197416682bf00ce 0x172418e85e70c6a) (w 0xd9c1db85bd0af2 0x19ba034c6b5043a 0x1a47ca43b792c2 0x19741db865311d6)))) (q (q (q (w 0x1ad42bc821d0c6a 0x8761fd844a80d3 0x2152034c5eb00d1 0x18cc54143b79866) (w 0x172c82086708bcf 0x194e03487f88bd7 0x13f235ac4af04a1 0x9242f147759372)) (q (w 0x1d0c4dc89148ef3 0x1d14225478789fa 0x59422483c88f17 0x36f427b47a58e62) (w 0x21de04081648fd7 0x113c0b283c10895 0x22a653184fc90f7 0x196248ac4b502c1))) (q (q (w 0xa5c33049178a96 0x285c27e42978cb2 0xf4c1c08d7e9267 0x33c13f493587a2) (w 0x24de1f68250819f 0x1a6249ec10b0a19 0xa1c34c493f816a 0x255e1ef815e9287)) (q (w 0x17424b2c4b702cd 0x25c22e8c1a50c6a 0x25224b8c6110b4e 0x74c5c849859f4e) (w 0x264e21b84849317 0x299214ec29d1eb9 0x156446249998e62 0x23162f685e90466))))) (q (q (q (q (w 0x154e2a98d1107a5 0x22a24dfc08b07a5 0x33420e48a986e6 0x113a50dc433093e) (w 0xeac1e64a2986e6 0xb86170860c94c7 0x2aa6233846b0e35 0xf661ee83d90e35)) (q (w 0xf7620a841304fd 0x2adc2578ab11085 0x25960868964956f 0xc9c49cc93914c9) (w 0x2be630986a2959f 0xf441e9835d19a1 0x14c40da8548960b 0x129472484a89637))) (q (q (w 0x28400e803696c3 0xda42aa83d303b2 0x15d419b85270cc2 0x19c27b401d8906) (w 0x4041fd873e806f 0xda649985948143 0x204239fc2c510bd 0x24ce40688151626)) (q (w 0x2d8e442811710b5 0x14225b6c5cb0bd9 0x8f41154b7384c6 0x19f633e8a6496f7) (w 0x1ea25bfcced0ca5 0xb9c34b47a98b7e 0x3ce47ea4b919e8a 0x299c5c8850d098e)))) (q (q (q (w 0xb541514b9180ce 0x32da5c9c1c903a2 0x8f42f24b99871a 0x18cc5298660973b) (w 0x2041e44a538cb6 0x2eae0378456974f 0x330a4d7c183135d 0x13ca4b7c0e712de)) (q (w 0x37c41294bb59b12 0x26b44464253843e 0x2ede218865c935b 0x1d046c98d230899) (w 0x8f45204bc389e6 0x2d7c0ca8fc09483 0xc9c10e4bdf9ab2 0x2fbe6f78882843b))) (q (q (w 0x10825fbc06714c9 0x8f44564435886a 0x303611e886c9803 0x304668484350cb9) (w 0x20b260bc4812029 0x2044174c279cae 0x289c74e8890985b 0x202c11e8f62944f)) (q (w 0x123a61dc8051006 0x243262bc88f06e6 0x6547b84c639566 0x321e1ab8e2698d7) (w 0x322e166862b1e75 0x224445984571059 0x22ce53087f088af 0x59c49982f31115)))))) (q (q (q (q (q (w 0x3b7c35286bb1306 0x149469589488d4b 0x1ffa35dc52712b2 0x240c4024c8f830e) (w 0x326626c8c98994b 0x32b618e89b70a3d 0x58265ac07b13c5 0x101c6c34cb788da)) (q (w 0x22468e4cbd8632 0x33a622687fa99cb 0x3674209854d0a69 0x18b4206860c8a9b) (w 0x33f64f2899a99df 0x418268cc23d20a1 0x256c1994d1ba16e 0x348e313860892b7))) (q (q (w 0x2da2694c1ff1c11 0x139c5274d3789b2 0x24de3448936949f 0x255a48ac67f1229) (w 0x1a1404c49578d12 0x350e1d88e7a8133 0x28224cfc99f1475 0x1a1c7e64a098d12)) (q (w 0x1e7e344879e9477 0x21ba3e6c1550f99 0xc5c81d486f8d12 0x33f60028cfc9a93) (w 0x1772460c6891181 0x331455a45dd8d1a 0x2ab61088aac998b 0x23121d9c6870765)))) (q (q (q (w 0x1a1c47148c58d0e 0x238e04583d08d0f 0x1eaa04cc6410131 0x19ec57c47ab8d06) (w 0x35461668f9c95f3 0x3312344c6891195 0x1a140c048cb867e 0x33162bb85348303)) (q (w 0x359e33783b11905 0x262a6bfc2c51049 0x33444a34d83846a 0x36864cf800a9b13) (w 0x370a6d4c3d1003d 0x50a6dec96d1b9a 0x8ec3ea4dbf81b6 0x224c4d68bb49b97))) (q (q (w 0x427c3064893911a 0x377631490ac976b 0x58a6f2c0171bd5 0x2ca23a6c16b0e9a) (w 0x410c2f44deb8baa 0x37be6fb85bf0bda 0x20a44328117109d 0x28a608b8a289bfb)) (q (w 0x380645682ed10b5 0x382620b827b0c1d 0x187a705ce731115 0x9b20c2c18507c2) (w 0x53c830426d850a 0x35fc41b4e0d82f6 0x1cfe39f883a9c2b 0x38b642482c51155))))) (q (q (q (q (w 0x38e64178eb5106d 0x20b443f8c5710cd 0x39264b3816298af 0x39466fc8a310f11) (w 0x318a538ca7102c5 0x3134330407180e2 0x3976787882c9caf 0x21b2734c4b510e5)) (q (w 0x19ba737c8330102 0x39a44324e738c5e 0x106413d860c9cd3 0x39ee19381449cef) (w 0x12b2747c23b0fc1 0x169227dc4ab09f6 0x149a6cdc59f1b36 0x238e71188e31bc2))) (q (q (w 0x147a655c38f1955 0x147a6f0c58308f6 0x2dd46b6801d1a5e 0x2825bac56f188a) (w 0xf441e9836b063e 0xbb413188ae8143 0x418c4364d2f85ba 0x2114073882e9adb)) (q (w 0x34d621b8d349c47 0x51274cca510cc1 0xf7c42d496392c6 0x14cc57b8d9a9d3b) (w 0x18ac57e8df49d4f 0x3aae1c38c4c8c57 0xe4c22e89ff0951 0x27fe799841315b2)))) (q (q (q (w 0x183256cc62b1b35 0x69c3178ae91ba2 0x57c1ed8f229ba3 0x383c5234eb582c2) (w 0x2eec5494e0f866a 0x11b475c87fa9527 0x2d7c73f4eb988ca 0x13e649d84f89cff)) (q (w 0x314e2b78d3518a5 0x281e4238a071149 0x398e27184df1cc5 0x393a641cc83100d) (w 0xdcc1e248f191e2 0x42c77888109da3 0x288276ccedf10a6 0x189c5414edb8b96))) (q (q (w 0x3bb617588129dc3 0x2c9a3d2c9670f49 0x1f92593c5bd1656 0x2102777c7ed0ab6) (w 0x60c5434ef1a022 0x3bce0338a310fd2 0xdc5fb87a515e9 0x1de23d2c08106e6)) (q (w 0x8f42f143e387c6 0xf8e1f187d48ef3 0x251c1e980551a15 0x28fc00f405591d6) (w 0x22540c687ec95eb 0x38ae0038e2a9a17 0x1a5a785c5f318a9 0xb041618d551efa))))))) (q (q (q (q (q (q (w 0x7cc03c86e69e1b 0x3c1e0708f0683e7 0x3c4e1cf83a70b1d 0x72e0ea81cb0a89) (w 0xc723d4c31b0f51 0x23ec2f24c219842 0x1f4a1adc35906b6 0x36445ff48fb8a66)) (q (w 0x3646299833b1cb2 0x10245a18d63166d 0x3c562748f80966f 0x13641d58947003d) (w 0x7a78bc5c90ce2 0x2fe40e04f19968a 0x19bc78c84131486 0x15544d981a70c5e))) (q (q (w 0x33b419d85711db6 0x1a8a521cf17063a 0x14ac42b467f8cfe 0x38c44234edb90b2) (w 0x3c5e236851c9c63 0x33b278cc1f511f9 0x2bcc18e4f239a6e 0x1e042b64c97992e)) (q (w 0x3d1e39883c89e4b 0x13cc2c687771fa5 0xc9c4cc83c90dce 0x3d2e2098bac8b1b) (w 0x3d4e5fd84d32169 0x2ec62de8bb11715 0x288a7abc55b2089 0x29447ec4a2386d6)))) (q (q (q (w 0x16927afc6270d9e 0xc722cfc59f1202 0x53a480cd651cb2 0x15646654f6380c2) (w 0xfec08b844e9997 0x1dd63ba85e49ee7 0xe8c10b8d8f06f5 0x3df60378a869b1f)) (q (w 0x3df25a4c0751691 0x8cc3a14f7d8476 0x38e64f58e389f03 0x3e363f4806f1065) (w 0x1d0a7c8d0570fe5 0x27043a14f979462 0x359e3138d669f3b 0x13ba7cfc3831599))) (q (q (w 0xbb444b4fb19efa 0x3e727e0c8551f7b 0xc043fb4f9d80ce 0x14345a48a869f97) (w 0x201450487f30e36 0x435c277846708d6 0x2e965d282bc9693 0x12bc1e98f51005e)) (q (w 0x3f3600380671b26 0x28243f98d531551 0x2d2686b88051692 0x2e927e6c6911f99) (w 0x3f347a88025004e 0xc245a48d93095e 0x1fec003800d00ce 0xbb440583050602))))) (q (q (q (q (w 0x9e7e58f9d0ffe 0x9e01382bf1f39 0x19d25a4c56f1a0d 0x1a42e586551f12) (w 0x20140d387f7209a 0xb3c3a189030466 0x13bc38782bf059a 0x1fba166c30100ce)) (q (w 0x38043cf87dd05da 0x29445fd8fc10cab 0xaac26a865d08ca 0xc7420686290c1a) (w 0x1f240448a5d0602 0xc142ac8b490aea 0xd0c53f479f9a0e 0x1e7e581879f0a72))) (q (q (w 0x2a2460288cb17d1 0x2d1a465c1bf000a 0x15d41a184850636 0x2d243cf88cb1a0e) (w 0x9bc06b81509197 0x1e7c180900f057a 0x2cf40cb82810902 0x1c5a481e7060a)) (q (w 0x294456d83af1e5a 0xd0c0df8e1b1196 0x5463e480251a0e 0xaf20f3c30517f5) (w 0x1f2432e80250c06 0x232e0a88b03037e 0xe6c1d58f511875 0x386c2ac8067079e)))) (q (q (q (w 0x26e46838343037e 0x232c15f89030e16 0x2d243cf81e7000a 0x8b44fc878494bb) (w 0x1b8452e806b0112 0xafc48187070d72 0xc0411e8ddf1196 0x79c1a181bf1c36)) (q (w 0x232e5a488050f3e 0x232c28f8281168d 0xd0c0df8e1b02a2 0x8f43ba41518f3e) (w 0x36c62e4281900a 0x1904403813b0852 0x3b7c5de907c9197 0x1e4438a87f31196))) (q (q (w 0xba42d383a70b72 0x1e8c7e582ed0bc2 0xb3414589670f32 0x2fdc86b84f70e86) (w 0x161c2948575047a 0x2fec1408b030a72 0xc040df8151060a 0x2d2468385590f3e)) (q (w 0xa065a4880500ce 0xc745288d5b165d 0xc141408ce31e5a 0x2c0c2ba81510a72) (w 0x2aca0a8c3431a0e 0x120c3c6428180ce 0x12bc2738932859b 0x2b6c1b582cd0a3e)))))) (q (q (q (q (q (w 0x1d4c176880b05d6 0x42d2166c7f717ee 0xb3238ac17b1ee2 0x25dc56d42cd860a) (w 0x1e3618082cd0a3e 0x13443cfc4d30f9d 0xc04166878d1197 0xaf42bf8db8859b)) (q (w 0x2ae4012824f1392 0x15e468e8ce504a6 0x339c18e8c210672 0x2cfc1668301000e) (w 0x54456d838d0a6a 0x229a3c6c4d504a7 0x228445790810dca 0x960128690915f))) (q (q (w 0x19c45782ed1f95 0x2b6c1c6836b0602 0x14d4675878d02a2 0x54456d838d04a6) (w 0x2dfc1264253860a 0x1a469584850636 0xc04129907f0772 0x1fca126c2cd02a2)) (q (w 0x52c4de8ba90d4a 0xc0457e900f01ae 0x79c6848535160e 0xe0467183ad075e) (w 0x1ac047819b06d6 0x313423f83f119ee 0x36946a58d8515b6 0x28b407b8341149a)))) (q (q (q (w 0xb340a88007049a 0xeb458386548337 0x196c6268cf70ab2 0x11fc23282bd1cda) (w 0x2c447f6822e849b 0x364c12686eb0352 0xc1420988df09de 0x293451880670602)) (q (w 0x2b6c516846501ee 0x5440cd82cd004e 0x5445248be882a3 0x11fc07b8da515b6) (w 0x66c1668027145a 0x28b423280670a3a 0x5460cd82cd004e 0x19c0a882bf1f2d))) (q (q (w 0xb3401341518336 0x5460a88d850336 0x20b2126c06709dd 0x1f8c6a5808f1f62) (w 0xb340a880671b0a 0x79c0cd82cd004e 0x8f44374027859a 0x66e07b8a4c82a3)) (q (w 0x1b0a0f3c23d0e85 0x25ba129c23d0f0e 0x299a166c31f00d6 0x191c4e243af81d2) (w 0x255a242c2c90596 0x27ca32ac9031262 0x20c0bc469187e2 0x11646cc46a58242))))) (q (q (q (q (w 0x358400547879b46 0x1e36047808d13ae 0x36bc4b68ccf1a95 0x408c72c8cd090df) (w 0x7c19f83cd00aa 0x11745da865c915f 0x81246fc4090c52 0x24c679e838312d6)) (q (w 0x1a923c6c78d1b85 0x3d0440d46a5831e 0x245e48b845a92ef 0x313418e8ddd08b5) (w 0x116c2a590e6937b 0x152c0638462938b 0x38224f9c6090c1a 0x194422d89c50a96))) (q (q (w 0x1d4c0c549c593e6 0x27e66e187fa93e7 0x23c644788f110cd 0x39fa524c2ed10bd) (w 0xfcc54a4a4d832a 0x1a4c3554a5d8972 0x14942678f6e8d57 0x2c465cc90a49567)) (q (w 0x13f42288a171e5d 0x2cf626e8eba965f 0x44428680b7089d 0xf125a4ca650ea6) (w 0x12a41b584af1302 0x1ad42524981895a 0x123c35c836b0eba 0x1ad64c0810302c6)))) (q (q (q (w 0x7541ac86471dcd 0xe9e1d388f88c8f 0x384a4c0cbe10ce1 0x12341e14ba5816a) (w 0xff406f887a891b 0x2ea61ab898a90f7 0x3c7c38c84711b25 0x9041f583e7033e)) (q (w 0x435c38382f71476 0x78c0eb85548483 0x143416b84c687cf 0xc5c5a043eb80ce) (w 0x2ed608b81649477 0xfc4255836b1541 0x17fa550d0b709ba 0x1a3c38b825f07f2))) (q (q (w 0x16ec5e0878f0f22 0x5410a81d30bb6 0x8c438283530086 0x238427786eb1cf2) (w 0xe8c27b87a309fa 0x19e212fc52b06d2 0x20241d1ccb11b2a 0x14a4470854287f3)) (q (w 0x13de331863f09fa 0x13dc4058949195d 0x20042ad83f9100e 0x338c4a3831f08a6) (w 0x292c23d84650706 0x11f4404868308ee 0x114c68a43f98ff2 0x19e430886091662)))))))) (q (q (q (q (q (q (w 0x11ec29a8a4b08ca 0x20243fc8e8d100a 0x26a227bc80108fa 0x67c38c834f0446) (w 0xa3430e81d1041a 0x1eac2b585e10b26 0x11942ad85a90cf2 0x238486b8799073a)) (q (w 0x200c33d84fd142e 0x292c1b5847d1012 0xa342c18804851b 0x292c23d847d075a) (w 0xa3627b880b1002 0x11f423b84530c7d 0x1fe427b828d079a 0x1ef4578428d8a6a))) (q (q (w 0x1fe434184fd11c2 0x2a7227bc47d1012 0x19242c8828b041e 0x13f421387b7142e) (w 0x126c57c860521ae 0x202c2d386130cf6 0x20241ce8b410b06 0x202a213c8010a56)) (q (w 0x184c1d583ad0ce2 0x109c402867909ee 0x200414688070a56 0x11f4404847b08ca) (w 0x266a146c8031496 0x149468880a3060a 0x276c74a8daf162a 0xcfc23e85f30a72)))) (q (q (q (w 0x251c1c08dc30756 0x109e52587f9051a 0x5ec0b98a870fe5 0xeac58a85250466) (w 0xe042778dc300d6 0x292c3fc828d128e 0x5ec6df8ab489ef 0x202c598899d0c02)) (q (w 0x14a43c68aa50fe6 0x285c27b88051a1a 0x11f427784fd11ea 0xdac19f880308f6) (w 0x251c6e1806b075a 0x292c3fc8477051a 0xa360338427100e 0x2012213cd491d49))) (q (q (w 0xe0c4a3842707f2 0x292c23e87f9051a 0x435c3cc8dfe851b 0xfe640486830b4e) (w 0x230c213c17b0a49 0x1dd430e83d889ef 0x19c44058b4f0cf2 0xb2c11e855b0d06)) (q (w 0x202423283f909ee 0xa341dc801f08fa 0xa341dc847b19f2 0xe8c40343f99002) (w 0x11ec23283f91012 0xe8e23e880108ee 0x20146a485bf1bc1 0xe8e525847d0746))))) (q (q (q (q (w 0x3a5c18086a90fe9 0x16fc299897d0432 0x1eda1fcc17b0466 0x19ec27bc64921ae) (w 0x201c658880b0c26 0x11ec232852507f2 0x31142ac847d1012 0x11dc52585bf0bda)) (q (w 0x184c27b43f98746 0x202c457867b100e 0x15641fc894914b6 0x292c23d8465188a) (w 0xfe61d1847d1012 0x1a5c1fb86cd1849 0xfde30982171a9a 0x2be425c8b4f0e35))) (q (q (w 0x13cc4e1828b07ee 0xfde2b281d50d06 0x114c2fc85291a19 0xfdc3fe8b0f07e2) (w 0x13cc3db89c30c92 0x201c309849b21ae 0x161c525839d08ca 0x202434183a30a76)) (q (w 0xe761fc880508fa 0xe746a0845317a1 0x11dc23d847d0cc6 0x202a1cec3f90746) (w 0x11ec23b839d1962 0xe8e4a4866e873b 0x126c275880b0c22 0x3f744a4868687ef)))) (q (q (q (w 0x11ec23e88090602 0xb844e343f988ca 0x3df209bc1370826 0x1fc452687d520ae) (w 0x13bc18187f3120a 0xe7440183f91016 0x4da170c067051a 0x184417087fd14b6)) (q (w 0x3f741fb880709d6 0x11ec232830100ce 0xee423e88091496 0x3b3c09bc28d073a) (w 0x29341f1880485c3 0x19c43f885a70b92 0x292c86b879905d6 0x296c09b87f7051a))) (q (q (w 0x19c170880b08f6 0x3f74182905c873b 0x13bc47a88090d0e 0x11f4232842700ce) (w 0xe743fe81370fee 0x4de23d8949051a 0x4de09b82e11015 0x1fca146c6110cf1)) (q (w 0x149c0bd81911f62 0xbf43f88a4d0faa 0x202c404867b026e 0x5ec257852485c3) (w 0xf8e7bd8230873b 0xfde6928e0f0015 0x7a1fccae705c1 0xfe44908c551daa)))))) (q (q (q (q (q (w 0xfe6170880b026e 0x3b4a213c3f718a9 0x23ac21384779ab2 0x4dc17083f90a3e) (w 0xcfc02a42e19016 0x109e4a688ae87f3 0x2f1452d85711fed 0x147c22d8433084e)) (q (w 0x109c19d8476884f 0x4dc170880b0a3e 0x109e4cc8e2885c3 0x134400f88eb07ed) (w 0x4dc170851f1292 0x1fcc033893c87ef 0x149c06d817b02e2 0x134427387f10ffa))) (q (q (w 0x5c617081370a3e 0x84414486151539 0x163c2ff88091e26 0x270c32c8e290a86) (w 0x184439788e1142e 0x13fc3ce87510e9e 0x5c422e83f10316 0x30ac401852b06e6)) (q (w 0x32cc18f835f0ff2 0x12bc4008807178a 0x147c26887fd1292 0x5c61fb82e1026e) (w 0xb840b884df0a3d 0x4dc69c4171826e 0x306c4c4447785c2 0x11dc0b8813705c2)))) (q (q (q (w 0x4644aa417187ee 0x1fdc09b82ed1016 0x25f440342e18606 0x3d44731898e87ef) (w 0x11ee18486c688ef 0x1fc45268f7d0fa9 0x13bc17087f305d6 0x139c29144b980ce)) (q (w 0x12e426fc17b216a 0x12e682682e1026e 0x1fda27bc26701d9 0x268476144b98972) (w 0xfc433e80290ea6 0x28f4180845b01f2 0x1ff400f83351a4a 0x201409b84d31ab2))) (q (q (w 0x12bc25c82e102e2 0x202c17e87f11016 0x67c6ab850289ff 0x20411781ad036a) (w 0x13bc3a986eb047a 0x32cc40087f90cfa 0xd3427f8807023a 0x1fc42698d590ffa)) (q (w 0x202c17e82fb05ee 0x19c0b88805026e 0x47625782e10fe6 0x143400887530a05) (w 0x32cc3fc881f14ca 0x137c2578067100e 0x42c4a4834d026e 0xb843f984d10ffa))))) (q (q (q (q (w 0x5c608e84e70fe2 0xc0407c80291a39 0x5c400f8d25147a 0x4dc08e894909a2) (w 0x4dc28f84b905c2 0x302c53984868053 0x1c43ea411d8b7a 0x293c0ca87f300ce)) (q (w 0x35bc1d1407182f6 0x1c44aa41378052 0x169c7df40718ffa 0x393c4c1803682e3) (w 0x12bc27387f1021a 0x200c3fe80710a4a 0x4362d38f5a80e3 0x39ec4008a2118a2))) (q (q (w 0x299427e8745142e 0x134454c83f100ce 0x4dc18b836300e2 0xa43fd811d1006) (w 0x1c623288050ff2 0x2014038811b14a1 0x14cc3ac8d7680e3 0x119414b8e6a8237)) (q (w 0xb8670d8806826f 0x11ac28a8b1d0785 0xc9c567844b069b 0xd8e53287450e62) (w 0x15bc402908b1739 0x15542ac90271012 0x1e643db88010747 0xe8a25cd0d706c6)))) (q (q (w 0x11140b543a38d1a 0xc3438244ff8a22 0x1fc19483c68a47 0x119c288818b06da) (w 0x1b02288c46b0a2a 0x13fa259c4b10966 0x39ec288844b0166 0x1fc1b144ff864e)) (w 0x13fc28a84450a0e 0x299439887450ea6 0x6c7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(7,145141507874825),(14,1121523315909451977),(15,1094496220117393614),(18,13892771975),(19,136903090692231),(20,1843415),(25,12987016787981905813536),(27,416),(42,1040450275608486086),(51,129),(52,1139547611097399503),(54,9298240005718076661856),(56,9335065930524028436539),(73,594280738806936855076787576874),(74,117659959279767),(75,69521389070625237620080840),(76,1035928528602734689),(80,62567150558338534093815895),(82,53199119357155448965939336),(95,990879889489027212),(103,1089987120515678387),(118,3173083187703512645638),(122,139104395993293),(126,13577312604388663763017),(127,117659959222411),(128,12618090910408166268998),(131,123623216985036756825120782),(134,1630433372470599739),(140,1139534415279677597),(141,601711705544336761577249882318),(142,9335169526511544508630),(145,1117015863494377505),(147,576511335945879578),(149,102814874558598),(154,1094495119531794579),(155,8560298156584596086871),(157,1288047087694594070),(161,1288047087694561294),(162,1540279456911474758),(168,4169432588351825379360),(175,12987084341976047943712),(176,12987084341976316444704),(177,1288047087694594062),(178,1288046537603203086),(179,1558296054712582170),(180,9150620989088540393569),(181,1558296054712647706),(182,11437526324480443850790),(183,75264524642109967430238414),(184,13356510121307381817403),(190,86871888756769),(192,4464630033127280205853),(194,4722803382616336883729),(196,10470162465),(197,1558296054712647754),(205,968389382498607239),(206,111234457636805685535359021),(207,222104838832168),(225,126456253825191),(229,1612345298024603689),(230,1139544312226996437),(231,891425031574052344718489616454),(237,76473745663680668939722921),(243,70376327938080),(246,15975146110450277695502),(248,2515296122368783587787465577086982),(249,4722830397065933545483),(254,9187519004478375624876),(260,75264635318065312367788238),(270,103367400792108542871592982),(272,138554573168781),(283,1819516375354712104),(288,316950433453469267070961319953),(294,432),(296,12987084341976316379168),(297,4722911480553474228256),(298,12987084341976316444752),(303,2596455473157795774643870345019430),(310,34456525938062699905761286),(312,75264635367604908268863694),(315,1008919576698273825),(320,287),(326,1103448436743397464),(331,1121523865061081256),(334,59822521210098784730594229708680224808),(355,1396182408629731369),(358,60149335686491133622616095),(368,1058472919313989746),(375,38690238179429178918912031),(376,16624648679265192862998538),(383,4575053767648611729436),(394,74962293200719308108980422),(401,9335137998013403185290),(406,15033565217),(409,1540279456911376406),(422,55497236443083780865298014210797871110),(429,2596428230617843604473831256891406),(433,316943783475990653875274768417),(435,15637487750),(436,576519582752784426),(438,27506161805062804009533446),(440,215417284494804797527227973638),(450,1288047087694594065),(452,1121528813870399670),(458,123709554925713),(462,15100256289),(465,7627097204665009152393687608254519),(467,37480722275687667310362664),(471,215419400520867039493761458186),(473,127248408177052279909048358),(474,86867257516055),(475,123157785837664),(481,1504246261309063238),(482,1504246261309063182),(483,1504246261309030414),(484,1504245711217672206),(485,599232500292505204447992463560),(492,1837530776011939919),(494,8080642294215360282803),(497,14943222809884497272850),(499,127006882013353),(501,2176968032515577339926),(507,1062978720179241074),(508,127008090284239),(513,15033663521),(514,846853145309220565352855535686),(525,9150287688078612226075),(531,4722848418062922276934),(532,921139219441970303187357696050),(538,1103514964244193426),(543,6641548528797816602764),(549,1540278906820018198),(550,1540279456911474710),(551,1558295504352788506),(552,576478346570022926),(555,4868332949771883721548032964214798),(559,972895727079022663),(570,7858853456289592868936),(571,9335174031210415136984),(573,111230510555992018222112825),(578,63145794036039231885188840001519550521),(582,100948737442092447257190470),(583,24181431311140196295327758),(584,138553900974139),(586,38687692479194765440761870),(587,16926990841650492131688462),(588,12987016787981636993041),(589,563016481593032760),(592,6863017555619065610390),(593,1139531115805270173),(595,42041298039091981039655947453574930446),(601,1747449987975569480),(604,2297246286667332867995387645189418523484667910),(606,8043618171438351753274),(608,1837521980522823709),(610,14315218390085811142728),(611,576491542320398358),(612,37480131907821365445066780),(618,139104932815061),(623,1139534415279669281),(624,1080990366620844071),(626,1080990366620327975),(629,576527280542253112),(630,23878351220444054044270614),(631,3539072),(632,76171219020334487509377181),(633,3440768),(635,284752203117718200870749945862),(636,9187514500331408580808),(637,8929210537655118545042),(638,3473536),(640,7018560508610361091499881717309471),(641,856689267197407851383156326406),(642,73450766923757856256327884),(643,12322888959833724805134),(644,576493191252230170),(645,8670983143871089336523),(646,576478346570055702),(648,57495885382693105128683563256369127442),(651,1504253408134668358),(652,8892393606853006991505),(653,846849518089030855946956030024),(654,576514084523606048),(657,70371563061281),(678,73450877604221746274427030),(681,70126220951337874474057905),(691,1094493471136538771),(702,132504641413265),(703,626472924476808986263375249577),(704,8855486620552029077654),(705,1117025214578606280),(708,1896141890718720050),(709,123709554942097),(710,38689574294818503111663630),(719,581900130225998084409697632270),(730,37783101318056363772248104),(731,33853944816841031007174696),(739,4722884455657577693222),(742,1121528812594897041),(743,1139541011611418792),(744,1139547611030438069),(745,1135039612953886924),(750,4464621025927824343072),(755,1139547609419653289),(757,1139543212648145069),(770,576524531696156754),(781,13651153627726985224245),(783,576514084792041504),(784,36272091640008665385730100),(785,7627107077052457967525339045756980),(786,1666466566462398514),(789,1121529913650462901),(795,1139545409590984885),(796,1117027414004564148),(797,9150688575523980214422),(798,1135041812513841332),(799,9298276039463033012434),(803,4132543599405718667321),(809,1139547611097399374),(810,4169401058206027284512),(811,1630362445917470779),(815,1121523865061097589),(827,1058466873409265803),(828,544999334170386520),(831,563013732344275036),(832,1121528813870022824),(835,1139531660124684344),(836,508960090113040416),(837,139104395952301),(839,213856219643910),(840,13651540942794041221170),(841,216055242899462),(842,218254266155014),(843,213308745809960),(844,34456525915544702910005266),(845,222652312666118),(846,224851335921670),(847,224853617901608),(848,3449143),(849,576529479565672540),(850,716158662482206859),(851,3547451),(852,66524144861216),(853,145686498721798),(854,3350797),(855,3514641),(856,3547409),(857,3186967),(858,4442367676705420938909741954097166),(859,1085494515870335148),(860,3383583),(861,1139543211977072800),(864,213310893555784),(865,544988887132012576),(866,5111783787106199810167836115632335),(868,544988887400448032),(869,990912328437547147),(870,3187043),(871,1139547611231617208),(872,30829600882747125929402374),(875,3186987),(876,4722803382066648186909),(879,3350827),(880,3383599),(881,136905372663977),(882,4722884455657577725994),(883,576517380843585550),(885,3547439),(886,3186995),(889,3350835),(890,3383607),(891,8892127875780610080924),(892,563003285909995552),(893,747786514375157185347024453646),(895,3547447),(896,1612345298024710199),(897,4575053767098855915548),(898,70371965747238),(903,3547457),(904,3187015),(905,195168951697480),(906,136904298446881),(907,218258695880776),(908,222656742391880),(909,224306009833544),(910,3285347),(912,3318087),(914,32039633624114613744893962),(916,3318091),(918,316941969902793790093026131999),(919,3481935),(920,3514703),(922,5132063720829772909830683879964879),(924,3285329),(925,186372858675272),(926,3383639),(927,1116994974383554617),(928,3449175),(929,70372502667296),(930,3514711),(932,9187568539678377894089),(933,576517380843634702),(934,27808651527870649867649038),(937,3514715),(938,4722803382066446860314),(940,1085496717980950733),(941,10551929453568162258970),(943,3121505),(944,66528037232672),(946,4169450602750603288608),(947,1058466323049701515),(949,1090000867430719627),(950,38689205292378633242099729),(953,1058466322848161951),(954,576522881690370096),(955,3449191),(956,1657395039200706640),(958,76473708765689471985008826),(961,2596455474971368998528150712025120),(962,708172432675303145588157923360),(963,4929197530297747504654025319661702),(964,1771076599854733148174),(965,1932092074401251350),(969,200666509836360),(971,563003285842886688),(973,16980344949),(975,1135030815988342970),(977,3416435),(978,3948013107173992423450),(979,626468390562259068386314674380),(980,9187564045424532250829),(981,544997684231733304),(982,614090803299830711702534963232),(986,1824024375511933004),(988,3449209),(989,972895730904850567),(991,316940156329556390618482655263),(993,1549697656571709014030),(994,76171292834334579537576138),(995,576527279736946744),(996,127007485706375),(997,102266125508755),(998,86446239810705903323439126),(999,16912957596),(1000,38689869442725882091987023),(1001,133605830647955),(1004,8458081755156015649691427482067026),(1013,576524531696025650),(1039,4722776328030002585614),(1050,34759827421229969580310534),(1055,9150593984536427307062),(1064,9150593984536695742522),(1070,73450877631245545411035336),(1073,4340945741489597362302450498011150),(1079,8523413693780991590568),(1082,8043744286519219970071),(1083,1288072926217846806),(1085,7018560560291902968517781446934547),(1086,9298167937122211668057),(1091,70372502536209),(1097,599233709661082659456545456166),(1102,9150666050926625685601),(1108,4722852930459380867114),(1111,1094501717876883671),(1113,10552240204141474078734),(1114,100949475365906288218857546),(1115,1360149212691685393),(1116,2629919),(1117,9150621011627119288416),(1118,10551947470165694996502),(1119,708176663915671796788658708502),(1120,8855473083908315029601),(1122,8892393559568301883424),(1123,8264979067335235330075),(1124,1094503917638443206),(1125,123709890977978),(1126,1585320401054597151),(1127,13872496542763753201752),(1128,83022926962826),(1129,2892063),(1130,3088695),(1131,6863008549520195027115),(1132,4722776342873476685846),(1133,1288072926284996630),(1134,4442347877523953975019148354519062),(1135,9187573042178493685946),(1136,3481959),(1137,623989789920897730672067838097),(1138,316941969902793790644325793824),(1139,1058466873409683663),(1140,8966171583096624423118),(1141,118761685901447),(1142,932356736584663174),(1143,111834973357709642949214290),(1144,579423645832091459789945266202),(1145,954876934080757899),(1146,3547423),(1147,1139534415615697111),(1148,37480722275684918531293224),(1149,1094503917570711699),(1150,1360143716006101034),(1151,7969961829223347151006),(1152,1094503917571219660),(1153,175929444204576),(1155,596757829582484924594896044208),(1156,131951865233467),(1157,13892698183),(1158,10551947470165694996494),(1159,1360145915297792014),(1160,123155906691105),(1161,11807033199945849372704),(1162,12987070831177367224352),(1163,75264635322574959376261330),(1164,1094477525801844870),(1165,34456378341592113233592343),(1166,1396182408629731366),(1167,1135043461982617785),(1169,837771247731761298),(1170,139104596893867),(1171,220455571390504),(1172,139104396075240),(1173,1139547611231568050),(1174,1121530463808848073),(1175,3514721),(1176,8892389103253648261258),(1177,856720400505552597449374777372),(1178,1040451924674601102),(1179,12987016787981905428497),(1180,576509136654090262),(1181,9187514500331408662735),(1183,34456525915544702910005271),(1184,75264598474125007253766312),(1185,4206118885624664883218),(1186,3099395317540793450536),(1187,127008023109834),(1188,139103322218696),(1189,1139531116141191322),(1190,1094495120471548102),(1191,3481903),(1192,508937546768842766),(1193,139102986543307),(1195,12987016787981637378080),(1196,139103322202272),(1197,1292581477405999126),(1198,2547999),(1199,9335174031211086225629),(1200,139103053766856),(1201,1589819052812550214),(1202,12765583798203610259485),(1203,3514655),(1204,1117015865104793657),(1205,132506923385005),(1206,8523413693780991590534),(1207,26297162157928485549760526),(1208,113652604950925601607131239),(1209,986407080079843475),(1210,98416693690502),(1211,856725235101792191927217176635),(1212,1139547611231699122),(1213,136349911851128),(1215,132506923172013),(1216,1139531665829879979),(1217,3416411),(1218,9335137995815923720368),(1219,1053962165612404779),(1220,139103322177736),(1221,33853797224871843798065196),(1222,118211393167502),(1223,1139547611231748312),(1224,23879015370781403396653070),(1225,1008927827130237128),(1226,8892393559566422835232),(1227,139104395829424),(1229,932353985121222790),(1231,1053963273782313099),(1233,126454307012667),(1234,126456320720998),(1235,138554169852010),(1236,13208413754460270542886),(1237,8633787858466026315806),(1238,8634112177563386011744),(1239,157232243326993),(1240,972895731307700371),(1241,16174620839),(1242,8486340030308973068315),(1243,132505715417264),(1244,3481969),(1245,132505983885488),(1246,75264598429080214484648136),(1247,113812742332561),(1248,1966129),(1249,3449203),(1250,616567590404884153696295239827),(1252,101716705247376),(1253,1035947773277192231),(1254,1035951071812124711),(1255,986406530055766216),(1256,5050894460773731803735194545209366),(1257,1040451924875927757),(1258,716155363141926998),(1259,118208171532426),(1260,98967926169768),(1262,76171514204273961841918163),(1263,28110587807869520008265734),(1264,1918659564040838266886),(1265,3947837442596651810822),(1266,113812742217867),(1267,6862832853051513225232),(1268,1058470171944542378),(1269,9298275992726473170974),(1270,1360145915297710094),(1271,1117021357562339383),(1272,1630414672786972770),(1273,1932094823784398922),(1274,16643465271),(1275,1117021362931564587),(1276,127007485706326),(1277,120410415939723),(1278,164380478373928),(1279,8966176086696251818199),(1280,1630362445917274171),(1281,129207784136843),(1282,129207784038539),(1283,792356587177355434948380983328),(1284,15200626076826045120544),(1285,1139543212648317098),(1286,1139544862318485724),(1287,113262180933710),(1288,1139531116342493384),(1289,74961665925842512922607687),(1290,1094495670428459155),(1291,3481963),(1292,3416427),(1293,121510397894811),(1294,76473745560086331094794394),(1295,16980344941),(1296,132506990731465),(1297,1630433370859987042),(1298,16175136817),(1299,1080987069696835665),(1300,104576031409769848825667615),(1301,12765561280206010277919),(1302,972895730905047175),(1303,1058466323049865370),(1304,16107307057),(1305,9298276039463032750258),(1306,127007486189710),(1307,1504246261309030431),(1308,8486470663288824971398),(1309,1139547061341700301),(1310,1013428127551529110),(1311,1094495120404332698),(1312,1657393389933256784),(1313,76473524293739636495933652),(1314,995413729243398294),(1315,118211393175753),(1316,136351925117048),(1317,123709622509772),(1319,139103321710749),(1320,136904298930380),(1321,9335174025161289031864),(1322,121510196510920),(1323,264950301456979708518854885394),(1324,9298280542513307254996),(1325,123709890977992),(1326,38690238395621754725376079),(1327,106390194929469433955590176),(1328,10551803340134145040398),(1329,121509928083654),(1330,3506304),(1331,17833685210871661313736710),(1332,7969961798984629567622),(1333,1771076599854733115406),(1334,74962034905763282190721184),(1335,117658348609675),(1336,316941969755170267668999782414),(1338,15435489319),(1339,963886330949066886),(1340,1094495120471548054),(1341,133605831188693),(1342,1094498968963555482),(1343,129207314800838),(1344,1360118426768850985),(1345,136905573990569),(1346,118211594494102),(1347,15975456854975201927182),(1348,118209782145162),(1349,120410617782426),(1350,8560329700476840386743),(1351,27506272503542194532073478),(1352,8523382168583599734931),(1353,1139543211104600221),(1354,4722848418613416312911),(1355,563003285842837578),(1356,8634067138824709456076),(1357,136905372786861),(1358,36573880323514957748928556),(1359,1135039612953886941),(1360,503678055741790088286143465109240276279323),(1361,129758144356491),(1362,13356005721448725102666),(1363,896304296508899468),(1364,1837521980254511180),(1365,136905372786864),(1366,1639370192847331371),(1367,747746613439941906456316837930),(1368,123709823836364),(1369,136904298946720),(1370,1040449725517127830),(1371,57493472040896943377563325027922133018),(1372,932353985725317264),(1373,13892804747),(1374,576477796478664718),(1375,32039965665507386935296006),(1376,1139539913509396685),(1377,1139539913509298381),(1378,139103321718941),(1379,1085494518957400233),(1380,12987052816778052313120),(1381,1117024664621220021),(1382,1058470170803519626),(1383,4722830402015615115286),(1384,9298276025712023183453),(1385,119308287025286),(1386,1058459725509836934),(1387,576519580135342106),(1388,9187573052624592257192),(1389,13893189767),(1390,8486475169637500305608),(1391,10588822942266880737311),(1392,1035945575932575944),(1393,1657386792527863887),(1394,75264635363109005894017224),(1395,136904298954967),(1396,139102986346675),(1397,9335146996416430424203),(1398,133605495578802),(1399,136901614297260),(1400,13208413754460270772294),(1401,1058466323519627465),(1402,8966113033551817031834),(1403,1121523315976634537),(1404,563016481593196636),(1405,1121523315976364201),(1406,1121529913046130869),(1407,73450914556265487358607560),(1408,8560329705974331457736),(1409,1040455772629557383),(1410,121510599188622),(1411,1139547611231781084),(1412,129758143275051),(1413,11585037213481465954335),(1414,1058472370632253645),(1416,1058470171944542394),(1417,12765561280205473407007),(1418,72846414748459278966317232),(1419,4722884447410435317786),(1420,9335169526511544410281),(1421,108211921663782136048041991),(1422,27506272503543844001349638),(1423,981897982156300423),(1424,1612416766616289350),(1425,11437373169657520209951),(1426,12617969311018801094687),(1427,76473524293741836055969961),(1428,8707921672962785788108),(1429,1139544312227045589),(1430,132503232192657),(1431,512545865875353730115111739414),(1433,98416425255046),(1434,1008919576832491553),(1435,8966135551550423122054),(1436,136905372827879),(1437,10551893412126692425745),(1438,1139531115805499549),(1439,1035948325181448397),(1440,9335169526511208865992),(1441,133605831123122),(1442,8634116677871190270156),(1443,1053962173465329862),(1444,4722776351119813894163),(1445,1842020078430904330),(1446,123623216985036756824997898),(1447,27448549416),(1448,26297235985448724523532298),(1449,15827824379233628250182),(1450,12765664862997775466522),(1451,9003105606939157643476),(1452,1117012018962473160),(1453,4206335084793312657414),(1454,123709823361169),(1455,123708816728209),(1456,66499000698567076326113426),(1457,8855419042361449373723),(1458,174243681666147888533857810186315397447712),(1459,9298280541963685781725),(1460,139104395952333),(1461,1121520016971981005),(1462,139104395591853),(1463,1040449725516931207),(1464,9150638968851158327395),(1465,4722884429266077171738),(1466,9187564045425673248975),(1467,534855082268526168386226962446),(1468,1292581477406097430),(1469,166033839439910),(1470,76473745654661373983580336),(1471,9335174030111171772494),(1472,139102986608851),(1473,9298240006267967611082),(1474,9298240006267967471818),(1475,1053944579600334891),(1476,136905372410025),(1477,76473450479738995181469900),(1478,63140926257732844179407098236942032968),(1479,33853797224878442478633000),(1480,146093548989188213655050731526),(1481,11437247068317795311657),(1482,990912328437940362),(1483,129207382008015),(1484,1058470171944542347),(1485,995415378242396298),(1487,30830486416546749686562822),(1488,1139547609688015048),(1489,9335174027361318961352),(1490,1346604327673872390),(1491,1504245711217672223),(1492,33853797224876791600390188),(1493,1771058585456223633425),(1494,118211594018951),(1495,16175169641),(1496,76473450479738995382894798),(1497,7383693401798483610300883088785451),(1498,10551947470165627813902),(1499,1121530461929758904),(1500,25994783138088232987738118),(1501,139103053611165),(1503,136354476007629),(1504,37480832969660159670714408),(1505,542264285573855104046893105174),(1506,8929206035155875692742),(1507,1085494518957547718),(1508,1085494518957662409),(1509,1121523315976626377),(1510,8966203116541158547657),(1511,132506990485703),(1512,76171477315286115515269330),(1513,9335169526511208923336),(1514,1094504467595583690),(1515,1139544311555875029),(1516,1044962120432017577),(1517,1044962121573015718),(1518,1139544311555596466),(1519,1121520015696437393),(1521,116009685147786),(1522,7564079388915934544008),(1523,9150593985088197378198),(1524,8929206034605582499975),(1525,8892371099301170544844),(1526,61147003124512628533347499552801423432),(1527,916146359274931756155043266610),(1528,1630361895557636173),(1529,198465338834984),(1530,716152614832693386),(1531,428),(1532,8892371093253520957623),(1533,15033679905),(1534,134702188298408),(1535,127008761258150),(1536,138554572242993),(1537,73450951463264434129682638),(1538,1040450275608019079),(1539,9335137998014275797193),(1540,576504185160458262),(1541,1139543212648243401),(1542,131955220398129),(1543,1657456611516227663),(1544,9187568539678109270162),(1545,8929215044004330766538),(1546,8929282601297611768013),(1547,1139547610023633080),(1548,1139544861915750605),(1549,8929264583050610270409),(1550,1135039612953878729),(1551,118761684885527),(1552,1121528812595151024),(1553,120960977158219),(1555,9298167939323516395550),(1556,599233709292125307270466224332),(1558,1035914782559559695),(1559,121510733349021),(1560,1040450275608092807),(1561,123155772080187),(1562,181974812164168),(1563,972895730502393991),(1564,13651113095329265180691),(1566,1044962122311057576),(1567,1139544862318362829),(1568,1121523315238314134),(1569,1121523866068074712),(1570,132506923630797),(1571,12618090908207934595091),(1572,1085496717980852429),(1573,8892109854235006476430),(1574,136903762043084),(1575,1121523315976560841),(1576,8560329705974532849870),(1577,76171514204273961841959112),(1579,38884462676264129894350790795062362126),(1580,139103993299117),(1581,1094495670428213395),(1583,1139547610493149365),(1584,139104932823221),(1585,4722776342873476685838),(1586,1612416766616059942),(1587,108208048433055081739894822),(1588,1121529912375042229),(1589,136904298438801),(1590,97318256050320),(1591,9335174031209408135340),(1592,9187523510829668040886),(1593,1094498968963309715),(1594,9335174031210750632136),(1595,1085497268139040913),(1596,9150666047630171045977),(1597,130306826453197),(1598,9335174031209609765079),(1599,1008925627905630408),(1600,123159866687693),(1601,139104932954226),(1602,1121529911972421813),(1603,36271648864106050285371436),(1604,76473745663681218024734920),(1605,9187573055923462529205),(1606,9187573055923731357912),(1607,15032655903),(1608,1085497818096500936),(1609,1044962122311327951),(1610,1035947225669820618),(1611,1058466323519627468),(1612,9335142492817743012045),(1613,1058462474557808840),(1614,12322934001327489499150),(1615,9335174029561080512725),(1616,932356186828841099),(1617,932325396946477190),(1618,175937967030304),(1619,1139547611365736648),(1620,32039633637626512138633243),(1621,986402131270672523),(1622,8892344074404670046384),(1623,139103993299149),(1626,32340684329751772506767375),(1627,106390195037559124419862560),(1628,129207784562827),(1629,127007486197961),(1630,1139531116678127770),(1631,34155733450810477590773809),(1632,13208413748962376736809),(1633,10551929453568162258958),(1634,1121524965713928361),(1635,1053965468711075873),(1636,13892698187),(1637,1612416773058781282),(1638,932355637140144266),(1641,63140926257734053179022696360545189960),(1642,129206509101195),(1643,1094493471136735379),(1644,1121529913046376658),(1645,1121529913046393045),(1646,129206509478030),(1647,1135039612953886923),(1648,9187564043225576104141),(1649,129206509478086),(1650,113812943544455),(1651,9298280541963685626060),(1652,1540348726211133462),(1654,1139543212648243404),(1655,1139544311086096562),(1656,1053962174002225353),(1657,623996742093032377856529334414),(1658,8302021240799134081227),(1659,121510196502728),(1661,62476312257366017395436919340032163912),(1662,113812742324363),(1663,886441239347285044121161228386),(1664,544759813907237043329574289551),(1665,990912328840241299),(1666,13355924648406880313355),(1668,1089990971155439762),(1669,1117015862554853409),(1670,9150666051479267909830),(1671,15089918587487354241030),(1672,100067437764751),(1673,1121530463137489065),(1674,130306021105862),(1675,76473708765688922161709228),(1676,1080992565912018987),(1677,76472823218374094898806817),(1678,113812943519879),(1679,12618090910408166268950),(1680,5903674262249538740366),(1681,1139547611231699154),(1683,8966104026902922125513),(1684,1085496717980688557),(1685,9335137988668561154249),(1686,1139547609419415733),(1687,94909975088665088936460314),(1688,139104932864160),(1689,139104530301109),(1690,1085495068377948360),(1691,139104395944141),(1692,139103322202328),(1693,9335174030110165246157),(1694,1139544862251368625),(1695,7342524803598175551627),(1696,74962367014719950362837190),(1697,1090001416650145997),(1698,32038674276311596202786826),(1699,1094503917571096746),(1701,118211392684167),(1703,1823996883291488266),(1704,76473745650164369345388712),(1705,1842004685268148230),(1706,26038665265),(1707,1824007878944710662),(1710,13429788193594314203180),(1711,27112407089),(1713,133605831155925),(1714,1094503917571219669),(1715,139104933011661),(1716,32039412254177976394047494),(1717,120960977551507),(1718,8855473096552094556231),(1720,71032730812578762820239498),(1721,28723388447),(1722,128107668996300),(1723,73450914551754191149842636),(1724,1121529913046163637),(1725,117580801518802893183508495),(1726,10551947455322220896270),(1727,819742001720664094),(1728,76473081472792229632860314),(1729,4132543606551738744881),(1730,118211392708743),(1731,1139531116342476954),(1732,8523391176882903441608),(1733,120410416398475),(1734,309520375144662246738926862376),(1735,32946549349753918840963082),(1736,8966176092743297212554),(1737,576514084792107040),(1738,138546586230899),(1739,1094498968695120058),(1740,8966135548799832473746),(1741,1058470170803470504),(1742,1094498968963571890),(1743,73450582456316567458594962),(1744,8634067138824708964486),(1745,1040455772025569414),(1747,8523413693780588937350),(1748,8966113035201688453262),(1749,1040450824424702118),(1750,986406529988247702),(1751,1040455773166624934),(1752,3800263490556664102922),(1753,1612398074918617126),(1754,1040449725651321031),(1755,9335151502766045298844),(1757,1302582),(1758,1040455773166624950),(1760,11437499272096421175334),(1761,127008023109774),(1762,977399330801049742),(1763,1139544310817661106),(1764,128107534688406),(1765,1179697),(1766,127008760782983),(1767,1040450275608436886),(1768,626471110239488793536271581352),(1769,76472638732920062094139546),(1770,1823999081979174918),(1771,9298244509316563935374),(1772,139102919499930),(1773,1121528813870399654),(1774,75264598429080764441837767),(1777,1040450824827379878),(1778,30829600828698431701794826),(1779,108208048433055081740124230),(1780,1049465171377447046),(1781,623994324019996184319509495980),(1782,1035947225669755014),(1783,1085496717980836020),(1784,136905372827849),(1785,9335174031210683580598),(1786,9187577560622870315190),(1787,129207784546474),(1788,113260302041103),(1789,168777115385871),(1790,8043708259925788049435),(1791,1657391190910009447),(1792,138554572750960),(1793,7600896314770914394139),(1794,8855274911783164182555),(1795,8264843959344266731547),(1796,1094498968694907027),(1797,9298212975317508284491),(1798,8265132223811655139361),(1799,118211393167499),(1800,1657386792527921249),(1801,164378196393990),(1802,1116992773749678110),(1803,1035927979517337616),(1804,73450914551752541345202310),(1806,1094503917638443174),(1807,995415378779332754),(1808,1139539913509134509),(1809,8486322015906839584791),(1810,8265123232005697019962),(1811,36271648864101102483046444),(1813,8966153565948462940307),(1814,1117024661197946937),(1815,1094498968694874259),(1816,8634112154473641828406),(1817,1135028616763613340),(1818,8855491084563197567006),(1819,7969961829223346978962),(1820,62478827583198944797349875342035583006),(1821,133605831221461),(1822,13577348635934797389872),(1823,1121514518809747640),(1824,1085494518957547689),(1825,1085466478122467473),(1826,179773641162792),(1827,139104396075228),(1828,1932061834408574990),(1829,139104932954293),(1830,139104597450987),(1831,12765628834750780792858),(1832,594273484366512354084528578586),(1833,9187460452737296728210),(1834,1139544861982810317),(1835,1121523864994152632),(1837,65894353330339971014918343),(1838,1008919576832638991),(1839,8892398125847945208020),(1840,100616858067082),(1841,9335174025712856998109),(1842,972895730301067431),(1843,129207314800782),(1844,9298140911124588765262),(1845,136354474958935),(1847,1080977170870697999),(1848,136354475982937),(1849,139104530170037),(1850,8597218685024632193230),(1851,1099011914439549075),(1852,13208386729564038815782),(1853,12618036865563303231567),(1854,123709756276893),(1856,927841589400092687),(1857,3099395317539383951375),(1858,1013431426891849943),(1859,100954604024655382099796042),(1860,13208337187767973437495),(1861,224308023345251),(1863,119856431841329),(1864,9150666051479267508390),(1865,9298276032309361516649),(1866,74962330121229603585056975),(1867,1062978719843827884),(1868,1121523865665241272),(1869,12214804537),(1870,8855274878243026100282),(1871,9298240006267967209642),(1872,9150639029324163661929),(1873,13355924648408021327914),(1875,75264598447103409489789108),(1876,1139547061408899245),(1877,9187537015030876397771),(1878,963879732268687506),(1879,136347831410803),(1880,136904298954956),(1881,9150404784419448447030),(1882,1010265462251925877840346210336),(1883,1099011914909573335),(1884,8966103982366392066137),(1885,990912328102273181),(1886,1139547061408858292),(1887,1044962121572728967),(1888,1139547609755197624),(1890,120410617364555),(1891,8486430102296889712670),(1892,11437499272096421175318),(1893,4722776353871411855374),(1894,1094495120404078731),(1895,1523837),(1896,12322906976431257542670),(1899,1302653),(1900,8043618172539943247899),(1901,8634112156672665083962),(1902,1035941176207327271),(1904,1139547611231617193),(1905,9187564043226314096808),(1906,1139547611231748280),(1908,8486484121854260568154),(1909,8265123242997524987979),(1910,113260167282747),(1911,9150620967646654177296),(1912,8043618185727237677083),(1913,15975961310915394265102),(1914,27505239328229385457360910),(1915,3948013091777675517969),(1916,1117019163639873575),(1917,1094495120403939478),(1918,1094502817254269129),(1919,1094502817254269082),(1920,11437373169657520111647),(1921,91275818058482943380307974),(1922,1139544311555645621),(1923,11437373171306787553299),(1924,1819518574713471015),(1925,9298280541962477576307),(1926,14316033520725496619046),(1927,1008919572671356943),(1928,5111721883152100106344667381137553),(1929,1630361895557537869),(1930,139104530112669),(1931,4722911471756710117408),(1932,11142315362309506523184),(1933,1067448230181216398),(1934,1008926173902356513),(1935,1824026575072108616),(1936,91284894117785883143143462),(1937,1139543212648259801),(1938,15053083657681976754216),(1939,26901661988254890229579782),(1940,129207314800655),(1941,13893156879),(1942,127007485730951),(1944,1914089222441812010),(1945,1094495670428688586),(1946,129207314800775),(1947,120410415964299),(1948,1751932692720738310),(1949,1121530463808970936),(1951,1085496717511073962),(1953,8966135553199758000274),(1954,1751930493697449994),(1955,1932087675817869326),(1956,15053088153034193207368),(1957,1094495120403849351),(1958,12765628834200420605963),(1959,1139543212648267893),(1960,139104933011676),(1961,121510733004833),(1962,13872496542763753201720),(1963,108203325485551235583762487),(1964,1751932693525970950),(1966,891425031574052344718489354278),(1967,76473745663670222505738424),(1968,1085491220086915232),(1969,8117288054694580723851),(1970,767614100285683726121861111835),(1971,16624648679264642234662918),(1972,2029376059480547147786),(1973,17833574498879822037737478),(1974,139104530211029),(1975,136904298823840),(1976,136904298463389),(1977,104576326557677776622018591),(1978,61479310120983581885907971940762877992),(1979,9335174031210683621558),(1980,8195009592078595304595239553302568),(1981,222653185146895),(1982,1950129009543340049),(1983,950361788171845811),(1984,97315369451552),(1985,139104396075184),(1986,123709823377553),(1987,23878461900915643932540943),(1988,132505983983792),(1989,1918659564041710747663),(1990,1080950781652107279),(1991,4612122918723365797937),(1992,10604380193),(1993,3173083196499941277706),(1994,139104060121269),(1995,1080943083996512288),(1996,307045703770685282121968681004),(1997,1139547611231355037),(1998,16106586144),(1999,8670987641972487307402),(2000,1139544311555612853),(2001,9335147005214604058805),(2002,13429788193594314154028),(2003,132506654941360),(2004,113812742193227),(2005,15053101672080754696236),(2006,4125806661722910735585412702219999988033052682),(2007,1139543212715466909),(2008,70370891915281),(2009,7261399777570449922909246547361830),(2010,9150598491436738052296),(2011,123709756252305),(2012,10551947481162623221791),(2013,234214120738668559),(2014,138553498271803),(2016,138553499009120),(2017,1116992773615460380),(2018,1441218404903288849),(2019,27504981055796855435386886),(2020,132506654736553),(2023,8117337594290481823883),(2025,13208332681419566997559),(2027,1824007878944710671),(2028,9187577550176570228920),(2029,136905372278929),(2030,16644489273),(2031,117659959279639),(2032,85765866643483),(2035,9335110971468507898056),(2036,1099011915513651410),(2037,16174678121),(2039,138554572505200),(2041,200662080110598),(2046,32038674240282247750041606),(2048,1121528813870317752),(2050,12027736552154121953286),(2051,1139547611097522381),(2053,563003285976973352),(2057,66498483964537087903039633),(2059,1121523865061081225),(2060,2029376062228789387274),(2061,1139547611231772845),(2063,132506654679185),(2064,7018293135022669957784852675117087),(2065,8634116679520659103951),(2066,13356582241024900415530),(2067,13872496536165609562167),(2069,1117005969499996217),(2070,139104060399773),(2072,111829881506892948957519927),(2073,9298212975316300472413),(2074,1824007880823758854),(2075,240187873893867318274211004422),(2076,113813011087375),(2079,67706339863981644793864328),(2082,13208386729564038815799),(2083,1121528812863414441),(2085,7626800101776549144912080545464376),(2086,2064443),(2087,74962256293718160368271494),(2088,1080992565912535083),(2089,708177872841491411418101317646),(2090,927843788423381007),(2091,9663946783),(2092,9335174031759701098680),(2093,10603995169),(2096,123155906789409),(2098,1139547609419407541),(2099,13824679951),(2102,131947905556559),(2103,131955220553809),(2104,1747463179698798632),(2107,9335137998015013798060),(2108,623995230898868868974619549850),(2110,9298140900131283918875),(2111,2064570),(2112,1135035761441079339),(2114,1058470170803527819),(2120,1040455771018895529),(2122,896339318646771018263444283420),(2125,136904298455197),(2128,1058466873409659027),(2129,76171182131347190535807123),(2132,102265051390010),(2133,129206508986507),(2138,10604478497),(2139,1139531116342124698),(2142,11544100917),(2143,224854087729192),(2144,9335169515515353694236),(2146,11289920815906983141394),(2147,8855419053355559501905),(2149,708169410360627974136431861792),(2151,136349911810107),(2155,3383424),(2158,106394327491054646451732512),(2163,73450582442805770187129014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536742 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c72246c48d04a9 0x35ec1e483731636 0xf5c28986c10d9a 0x24bc470848d07b6) (w 0xfec5fb84fd0ea6 0x2fdc398832707e6 0x201a1f9c7ff0d1a 0xf6c2898d990a06)) (q (w 0xc7c2a4848d0a52 0x1fd408184630366 0x21c182830302f2 0xfc40bd800701e6) (w 0x3c3405e868e89ff 0x6cc0f982a70552 0x28e43fb87f501b6 0xee41f88303060a))) (q (q (w 0x13bc37f86eb0a76 0x13fc3ff868d20b6 0x1d4c39883f30ff6 0x13f44708bf7125e) (w 0x1ffc346832d20b6 0x6d4186822e87e7 0x13bc37583f300fe 0x34fa1f9c7ff0d1a)) (q (w 0x117422d89d702ee 0xfcc23283630ff6 0x1ffc82d84030d1a 0x5de1f8817b065a) (w 0x416c041817b154d 0x100c19680610ffe 0x2ac1f38ad286c7 0x1841b1845b014e)))) (q (q (q (w 0x20041f880050106 0x5ec196840302ee 0x7b21b1c7ff20b6 0xfce27783e7861a) (w 0xdcc40185331599 0x2fdc39883c906d6 0x5e403583f289ff 0xd1400580b1023e)) (q (w 0x1fd41b189d708c6 0x1a3418183050fee 0x5ec3ff905b0806 0xd8e0bb880107e2) (w 0x123207fc0ff0d49 0x1fc03c834d206e 0x1d741fd880709fe 0x1a34532873121ae))) (q (q (w 0x3c347ac8704869b 0xe8c0d482a7061e 0xd3418f83290892 0xff41dc83030fee) (w 0x1bfc37581771002 0x435c3db879909de 0x3fc34687fb0fea 0x1ffc82d840306c6)) (q (w 0x1e41f34177865a 0x62c1dd82548653 0x64190868f0966 0x1d4c288844d028a) (w 0xca43ae87310e8a 0x1a3427790d714ca 0x2a542898ed08317 0x8f44028f831006))))) (q (q (q (q (w 0x1a3427781ed0466 0xc866b3880684ab 0x1cc412a4329989a 0x27540bc806b14ca) (w 0x5ec00580b10316 0x1fea0c5d05b0d1a 0x275c016802b0972 0x34043817901b6)) (q (w 0xc143fa868d0316 0x62e82d817b0772 0x38fc13189f5098d 0x13a414a88070842) (w 0x10fc0a4801f1776 0x18407f80db029e 0x1a340c580090d4a 0x5ec82d83050fea))) (q (q (w 0x303a0c5c3b90916 0x200c33885a70b7a 0x1d4c257844f06e6 0x435c53281270f32) (w 0x1fdc0c581030d1a 0x100c18281770606 0x5de19687ff20b6 0x416c0bb8ed71015)) (q (w 0x237c18e41778ffe 0x194553418b989a 0x3484005425587a6 0x3614553806113ae) (w 0xf4214ac08b137e 0xd8e299834d8736 0x15241f9c31f137d 0x201c1b188010366)))) (q (q (q (w 0x22c24585292062 0x270c27e88e10ff2 0x37cc403436389e6 0x3c6c05085d5087f) (w 0x38f428985151012 0x200c2d085a70ef2 0x8f45bd8f1903d6 0x22c346817b0bae)) (q (w 0x2863fa81b320b6 0x8141cd8a0b2099 0x9542458c4b07a2 0x36c28a8332891b) (w 0x47c2d381790ef2 0xe6c00580631d2e 0xf44796831f154e 0x22c12a868d137e))) (q (q (w 0x284400817b20b6 0x3fc1b1848d100a 0x1fdc12a82950ff6 0x1bac04587f50606) (w 0x1d1486b879909de 0xc140bb87f914ca 0x5ec196905b0806 0x28624587ff0d1a)) (q (w 0x137485b8b811269 0x16a478c880b1002 0x5de7338803047a 0x2c18e8c2f1a05) (w 0x17a44df802506be 0x164c2d38177100a 0x13bc27e86eb142e 0x9543fb81f506d6)))))) (q (q (q (q (q (w 0x5e4181880307a2 0x494346808b1cce 0x1fd407f80a10ffa 0x1ffc82d8403060a) (w 0x20020bbc17b065a 0x112c18f83270746 0x36c3fc83f117c6 0xa5485b904c852b)) (q (w 0x29943cc87b70e8a 0x1fd4092868d21ae 0xf9a14ad05b060a 0x1ac043800b0162) (w 0x1a34277829502f2 0x416c18287f5024a 0x1ff418187f702f6 0xc143fd80ff0142))) (q (q (w 0xcb43ff905b0806 0x10545fa40ff82ee 0x5de4eb8dad02f2 0x5dc82684dd1ec5) (w 0x49407f83030fee 0x416c20180a10ffa 0x2863ff817b065a 0x201a07fc1f505dd)) (q (w 0x24044ff41779b3a 0x57e342815e852b 0x115a177c4d10f4d 0x27343f180e700de) (w 0x23dc29243639086 0x96c4f143a38a4e 0x1dec7ae440384ca 0xa43fd44578d1e)))) (q (q (q (w 0x12e618f8fa8891b 0x12a2277cdd719e5 0x183c40344ff89a2 0x144e42e88068a23) (w 0xfc429485f70a21 0x1596073848c8a2b 0x201a2b5c9c31ee9 0x24ac40345bb9806)) (q (w 0x183e0408bb48bb7 0x34b230ec01f160d 0x3924532467b989a 0x1a0e71588068cfb) (w 0x2502177c4e305dd 0x2cb435b46859536 0x19c040867c8d1b 0x1ade50788728cfb))) (q (q (w 0x19c3ba46c78cfa 0x1d4675088a28e9f 0x19c1fd86130c09 0x12ec2d986a28eeb) (w 0xdd422744bb80ce 0x44443d46a3822a 0x216c57888568ef3 0x2f443188fe88f1b)) (q (w 0x1e46299862a8c63 0x201a3cecc650cc1 0x9bc40344138826 0x9ce139880684df) (w 0x201a13ac275100d 0x182c403462f8c5e 0x182630488068c17 0x201a306c60d100d))))) (q (q (q (q (w 0x246440345338a66 0x14e62f985388f4f 0x201a301c603100d 0x180440346078c0e) (w 0xc4603383108c03 0x108213fc5f304fd 0x19c0b044218be6 0x189e313880682c3)) (q (w 0x1932316c62d100d 0x19c327464d80ce 0x192603386488c9f 0x201a325c0670c95) (w 0x103440344098812 0x10462088806881b 0x201a20fc5f3083d 0x105c40344198832))) (q (q (w 0x178e03385e2882f 0x199a2efc0670bbd 0x19c2f0466780ce 0x94603382508bc3) (w 0x201a314c629100d 0x9e4403427b84f6 0x179603385e484f3 0x1252228c06708a1)) (q (w 0x17cc3b5449580ce 0x1ef651f88068ed7 0x296229bc5f30a6d 0x19c6c9485d8be6) (w 0x230e53e880690f7 0x1db231fc63f100d 0x19c263476d80ce 0x24165838806898f)))) (q (q (q (w 0x201a48ccb2b100d 0x2f4440349219eda 0x24f62f98bc49257 0x201a4a0cbd7100d) (w 0x23244034955979a 0x1efe03387be9193 0x13aa4bec06721ad 0x19c27944eb80ce)) (q (w 0x13f603384fc89e7 0x201a284c0670a11 0x2d0c403499994f6 0x7360e68806933b) (w 0x201a286c0670a19 0x323440349a199b6 0x27565ea8806938f 0x334a4ebc5f31835))) (q (q (w 0x253440349db80ce 0x27fe2f98c28929b 0x304a507cc7d100d 0x2d5c4034a3f8be6) (w 0x296666b8806949b 0x201a532cc69100d 0x17cc60a4135826a 0x1f4603387d094e7)) (q (w 0x201a53dcd41100d 0x349c4034a7d9ac6 0x1d262f98748952b 0x201a569cd65100d) (w 0x19c5b24af198b6 0x2c3e6cf8806960f 0x147258dcdf5100d 0x1f14403451d80ce))))))) (q (q (q (q (q (q (w 0x2cae6bc88068f8b 0x201a598c06719f5 0x17cc31c4b439aee 0x171e03385c68c73) (w 0x201a302c0670c09 0x25e44034b579c76 0x28ce519880692f3 0x201a57fcaff100d)) (q (w 0x2bac4034b659d6e 0x187e033861e95d7 0x201a5cec5f31d51 0x2f744034bb59b2e) (w 0x2f162f98ebc977b 0x201a5e6c5f31a2d 0x32144034bd19dca 0x2f5e6cc880697ab))) (q (q (w 0x201a5eececd100d 0x3bfc4034be198ea 0x2fd677d880697c7 0x3b2a601cf05100d) (w 0x3bf44034c0f80ce 0x30567a888069827 0x201a367c6cf100d 0x3e8c4034c1b9f36)) (q (w 0x30a67d08806984b 0x201a57ecafd100d 0x3ddc4034c2b9e86 0x188e03386229877) (w 0x67236cc0670db1 0x351c403419d80ce 0x285650a880698ab 0x1c12372c0670dc9)))) (q (q (q (w 0x19c396470580ce 0x1d2e033874a8e5b 0x30225c6c0671719 0x19c3aa4c0980ce) (w 0x316e03390dc8eab 0x1e0a62ec0672095 0x17cc74a478380ce 0x18ee2f9863a98d3)) (q (w 0x201a63acfe9100d 0x15fc4034c7da0f2 0x1f1e03387c68aff 0x221a3ecc0670fb1) (w 0x19c44e488780ce 0x32167178806913b 0x201a639cc73100d 0x17cc3be4c8d9b8e))) (q (q (w 0x236603388d88efb 0x350a46ec06711b9 0x17cc5f44cb18be6 0x239603388e497d3) (w 0x201a0b4c06702d1 0x7c40347d38fa6 0x1b9e03386e6803f 0x201a489c0671225)) (q (w 0x23a44034cb3a1ce 0x333e799880691d3 0x201a668d01b100d 0xecc40345058a0a) (w 0x49e03381268767 0x24a2b3c567100d 0x76c403409380ce 0x27762f989dc83b7))))) (q (q (q (q (w 0x2a1a52fc06714bd 0x19c58b4a8780ce 0x1d0e0338742962f 0xf2a37dc0670df5) (w 0x348c40343cb8be6 0x263e4c7880699a7 0x201a4afc95f100d 0x17cc31e4c899912)) (q (w 0x2dce0338b728c7b 0x2b3a66bce1d100d 0x19c40f4acf80ce 0xda60338368903f) (w 0x32da454c0671151 0x19c5e14cb780ce 0x2af60338abc9787 0x201a49cc0671271))) (q (q (w 0x17cc6084c8b9916 0x32662f98c989823 0x224a66dc5f31a11 0x201a449c0670be6) (w 0x19c3f5454d8a9a 0x33ae67788068fd7 0x201a21ac5f30869 0x37744034cef9b52)) (q (w 0x336666c880699e7 0x29c227dc5f309f5 0x31bc4034a7180ce 0x2c9e593880698df) (w 0x201a57acaf5100d 0x39cc4034cf99d4e 0x18ae315880699f7 0x34ba56bc06715ad)))) (q (q (q (w 0x19c6314d038be6 0x341e770880698c7 0x201a684c0671d69 0x38244034d179d72) (w 0x349673b88069a47 0xd6a693cdd1100d 0x19c503435b80ce 0x2b6656c8806940f)) (q (w 0x201a0f9c06703e5 0x290c40348af915e 0x34be0338f809487 0x3ec269fcf15100d) (w 0x36444034d4180ce 0x351e7af88069a87 0x201a629c5f318a5 0x240440348fb91f6))) (q (q (w 0x23c603388f09203 0x3e5a0f3c06703cd 0x19c0c24d4980ce 0x26f64de8806830b) (w 0x94a2c6c0670b19 0x1e1c403425380ce 0x35360338e388f0f 0x201a46fc8df100d)) (q (w 0x29e44034b37966e 0x167e033859e94f3 0x33a6acc0671ef9 0x19c52e40cf8be6) (w 0x27164e288068be7 0x201a52ec067165d 0x19c35a4b2f9e96 0x2d260338b488d6b)))))) (q (q (q (q (q (w 0x3c5a120c0670481 0x38644034d5b80ce 0x97e033825e9ac3 0x109a576caed100d) (w 0x11dc403442780ce 0x46e08d880688ef 0x201a291c0670a45 0x19c07f418b8316)) (q (w 0x3fe14a880680cf 0x201a14acd33100d 0x1a14403461d8c3a 0x18c631888068d0b) (w 0x8ba3c8c791100d 0xba434b4807847a 0x358e16182c11a67 0x3a8a484c90910b5))) (q (q (w 0x184c3254d658a56 0x35be7ee87429acf 0x18da6bbc0571f9d 0x1726338866f0b92) (w 0x18de27e852b1e61 0x16426bcc86910d6 0x13f450b88a91dd2 0x21fc23688889af7)) (q (w 0x213c45488529b23 0x322c29a8afc9b27 0x21642e388569b2f 0x367648788029b33) (w 0x20bc41889ab0cad 0x97414787ea9b3f 0x2fc09e814e9b4b 0x4f62ad8e78817f)))) (q (q (q (w 0x53e2f18c870bc1 0x20ea643c1a31aa1 0x354642c8857208a 0x10a265fc3e9197d) (w 0x98c2634da98f5e 0x36fe1318ad69b73 0x12962528431147d 0x371e68f874109e5)) (q (w 0x58c6e8c04316a9 0xd3c259868f022a 0x37c07286c310f6 0x2fdc3a989671b8e) (w 0x375e065860c8d87 0x18226eec2570c19 0x2bc46d04ddf87e2 0x37560088dd49bc3))) (q (q (w 0x37ce3718579052d 0x187a6fac3871d75 0x19144ed4e09896a 0x187c33f887b07d2) (w 0x402a322c97d0f82 0x19142f1835703aa 0x1e643a18a090bc2 0x172c641464592fa)) (q (w 0x304e60985e89c33 0x3be270dc97d0e0d 0x20dc0738bab1442 0x1fb4175885f0606) (w 0x92c19686a91042 0x13742e5829b0466 0x172c3fd85ed09a2 0x172c4b08c1312c2))))) (q (q (q (q (w 0x172c64185cb0ce2 0x304e2e58df09757 0x1ce11980730e95 0x2e743458c1312c1) (w 0x2ebc3254bab9756 0x184427987b9175f 0x304e68585cb0cda 0x2db6609824b16d9)) (q (w 0x2024293846509d5 0x172c336861116da 0x34c25b6c9f502f6 0x15e463b4c1382f6) (w 0x31dc5dd868a98ef 0x304c0504c778b96 0x2f3c5e34b6d96da 0x342e12585ec978f))) (q (q (w 0x213a70ec8e109f9 0x10a2714c81305d6 0x1a7c3d78781053a 0xa7616082c3124e) (w 0x175c14e8d2f0bd9 0x2db42e5820b0cc6 0x38ae27989c30eee 0x2dfa717c2391f65)) (q (w 0x17ae2f58b8b0772 0x194c3288df11a69 0x1cc3f34b8b8b96 0x2e2c2e585ed0b9a) (w 0x14ac338866d0c66 0x17ac32085cb1c56 0x2e744008bab0a6e 0x2e742e58b3880e7)))) (q (q (q (w 0x1d74128407380e6 0x342c44387ec8bd7 0x2db427987b9175e 0x172c641866d0c22) (w 0x1cc64189f500e6 0x42c33e40738b96 0x318c4124b6d82fe 0x36aa5c5c83b1082)) (q (w 0xd9422d435d86ba 0x346a553c0a7154e 0x2de40a14b9d89fe 0x1f4c0638bf496f3) (w 0x3772063cb0f02ee 0x2f1c18e47d38c22 0x14cc3ac85bd039a 0x2c3e2948de6839b))) (q (q (w 0x2f843138c0b1259 0x10bc302492d8b7a 0xc942a14bab87ea 0xfec28d432586ae) (w 0x132228dc4b30e22 0xa2c17f4baf86ae 0x240c0a8821703aa 0x1da438783df15c6)) (q (w 0x5464ab87631372 0x3e723b1c2e91ee9 0x2b4444a4ae38142 0x2f1e2d4863695a3) (w 0x7ea5f0c5630c95 0x11b42ee4d0b8422 0x32fc30f4d1b858a 0x377607b8be89b57)))))))) (q (q (q (q (q (q (q (w 0x379e1f682490bc5 0x2442468c08d11a1 0x23cc1e64ca39946 0x1bc22848f39c1e) (w 0xa44884e2b8faa 0x38ae06d87f31c56 0x38aa71cc1e710b5 0x1154516800b13ca)) (q (w 0x9407d4e2b8192 0x38ae71580fb8192 0x3ab23c5c78b17ed 0x38ae0648e2b08b2) (w 0x20e44168e350c89 0x21f445846459066 0x38ac47580f890fb 0x3ee07d84550192))) (q (q (w 0x113a475cfdd03cd 0x420445b4e358ea6 0x38540f34e3b915a 0x9453b4e3f9066) (w 0x396618280fa9c93 0x3922736c49d1c3d 0x3244764e499cb2 0x3ec724845901e6)) (q (w 0x234646883d491db 0x3964016845914ed 0xb406488d0805b 0x1b9a016c0fb11da) (w 0x108400f40c983ea 0x193c309887c81f7 0x114c6f644218c96 0x58c0a0805e88b3)))) (q (q (q (w 0x2fdc35789670136 0x16b42d5871b0d5a 0x8fc1ad842b0bc6 0x2cc355800e80bf) (w 0x50c0b1809d002e 0x1bac47a86b1045e 0x1264128805f0f42 0x25f43ae400f847e)) (q (w 0x1abc04d400f801e 0x1e2445b803d0dd2 0x1ac007823f03ee 0xf614f8742801f) (w 0x338402fcc4d07f1 0x2761198f828137 0x24020a0c2c50622 0x3fa11fc5331892))) (q (q (w 0x1d645b2831d087a 0x251a07fc53312aa 0x83c6a2435b871a 0x12660de82e0887b) (w 0xfe2355c5331621 0x14cc6de46ad88fa 0x28445798a948d5f 0x12aa358c413071a)) (q (w 0x69a374c3931406 0x25ac3c4d04714ca 0x46e11f811a916f 0x309450589d91f05) (w 0x3982468c533158e 0x1f241cb48ed834a 0xa4c16f8d9b1bee 0x774304851117ae))))) (q (q (q (q (w 0x373400380051192 0x1f2617081bf0a66 0x1c124aac53316ad 0x397c2f681eb0466) (w 0x350c18e8a7b1bee 0x6a43e48955083a 0x1400385331192 0xeac28f47c985c2)) (q (w 0x2b643148651063a 0x14cc3e48b1b0aea 0xb840df88c903ba 0x1f242998da28f93) (w 0x27662088cd892d7 0x144253bc3d3072d 0x2bce1708533056a 0xb8429982b51339))) (q (q (w 0x399420e4c2592d6 0x37dc4808af3184a 0x244b582e10a66 0x161418b87c495e7) (w 0x2bf4614899d1cbe 0x16c4ea8d9b04de 0x23240ee853315e6 0x1ff2579c96b05c2)) (q (w 0x139c3f98ed90e9a 0x19c4182817b095e 0x1ac51983f10a4e 0x29dc2cd81a50a22) (w 0x2c566820504f2 0x34342c283170602 0x1f2446481dd0a66 0x1d3657982e112d6)))) (q (q (q (w 0x14443288cf70a3d 0x15d456c82b50c16 0x28ca0eec1dd0a66 0x1d3415a88d111da) (w 0x2324170853303ba 0x2a0eecaf312d6 0x266a3a6c99d04f2 0xc1433484f5072a)) (q (w 0x240402a8a4d0a3e 0xfdc62a8df7072e 0x25ac579874d03ba 0x24aa02ac5330f92) (w 0xab45fe8e990b8a 0xc745ff83f70376 0x147a0eec5331bee 0x31c449542ad8cd2))) (q (q (w 0x30ac20e81dd055a 0xcec1cb8a4d0012 0xfdc18e833706be 0x14cc6fb890118aa) (w 0xe4457f41dd80aa 0x3a442c2802f0016 0xbe29985d50342 0x37dc156c9010a3d)) (q (w 0x77629981dd1332 0x2664334801f1499 0x2d5c18e43918a3e 0x24042998391066e) (w 0x396a1c8c0550b86 0xcdc64d458588a6 0x19a42dd86708cd3 0x1541c8891913aa)))))) (q (q (q (q (q (w 0x2b9c3288afe8723 0x14cc2c286091256 0x161628f839100aa 0x16123a6c4170015) (w 0x19a459485bb062e 0x2d5c4ea80550a66 0x9bc61e45bb8a66 0x9f23e4c5330346)) (q (w 0x335c3e48d9b0376 0xec42c247c98a66 0x16164aa85bb063a 0x30f461583010f95) (w 0x17bc52681d717fa 0x2ffc1af833b0f8a 0xe4402a8533062e 0x7742dd821b0b36))) (q (q (w 0x25bc3fa41d792aa 0x14940b9817b0fe6 0xec418f8f9f0602 0xcfc3fd831d1972) (w 0x16141e8806b0a66 0x16ec2cd805503ae 0x14420eec95503ba 0x7747cf83f10f4e)) (q (w 0xc742c283431972 0x14cc02a895503ae 0x75e2ba829680ab 0x4540b141dd863a) (w 0x7c60a429780ee 0x10e427486728723 0x9240c187428873 0x150c22f85fe8493)))) (q (q (q (w 0x58c45c831088bf 0x193430b898a89d3 0x134c29045858c9e 0x19ce1eb82508b77) (w 0x4e23e5c4151b59 0x291209cc4ab1ad6 0x30b476e449d893a 0xc742038a109173)) (q (w 0x23e0478d4a91db 0x246622e843717cd 0x9b24aac1170ff9 0x330c1548f01007e) (w 0x25ae47a86ff0eb6 0x15fe2bf8cc517a1 0x12d448a875f0ccd 0x12dc1868daa8ccf))) (q (q (w 0x12de121824705fe 0x2f02078c0f11521 0x85610a823d0472 0x24023afc5331465) (w 0x26662998a791582 0x291618e89011b9d 0x2efc22e8c050e99 0xe0c30e8df700b6)) (q (w 0x266402a85c313aa 0x18762998941148a 0x1d364b487c71129 0x21344ccc2c50f8d) (w 0x239647284b515a2 0x239444489991081 0x31b42f6474d8e9a 0xdac3a6817b17ca))))) (q (q (q (q (w 0x37dc53d85bf13aa 0x15446485590a66 0x23963288b1a8e9b 0x239453d8e470e99) (w 0x6f41f8841301f6 0xb8423181bf0042 0x2b4c4808dc31192 0xd146e68d4308ca)) (q (w 0x14cc0028007180a 0x105c59b892a8043 0x1f223a6c5330012 0x413a464c27d1596) (w 0xeb44648a330346 0x2f5c2048a45062e 0x2326010874d0a66 0x2404522840908b9))) (q (q (w 0xeb484288c891cb 0x239429985bf0016 0x2d8a464c0210e9a 0x28c47288df90b3e) (w 0x7a470680a9144e 0x28cc0d387c92122 0x1fcc2998a0500aa 0xa646bb87ce8f93)) (q (w 0xc143e4826f0c16 0x13457a85bf1192 0x80410189d51972 0x1d34005805700b6) (w 0x23946fb81eb0042 0x2bf40d3404d8a66 0x33e202bc53315f6 0x368c5eb84530c56)))) (q (q (q (w 0xe2c100820300ae 0x23946fb80210012 0x15e30e804d0a66 0x9d40e081a111ad) (w 0x32144e2851119ae 0x15c00584171a46 0x23946fb8021009a 0x5da026c61d0a66)) (q (w 0x1345ee8bf512ea 0x14cc01088e51bee 0x21b481581e6809b 0x9340408a8680af) (w 0x1fc03c868e80b7 0x19f40228f448383 0x80418188328403 0x70411882d510b6))) (q (q (w 0x1aa405a82871aaa 0x22ac71682a70546 0x15c475884909c2 0x13f44a784f30d42) (w 0x9be0c78d208403 0x1d0c03d822712d5 0x9d60738451049a 0xa660a18fd70275)) (q (w 0xfc0888015173d 0x1144286878b08d6 0x19221c5c3fb1b8e 0x14462b0854306a2) (w 0x31d22a1cbb11c8d 0x57a30ec6310c5e 0x3d14259415f88da 0x21ec4b383db052e))))))) (q (q (q (q (q (q (w 0x109a318cbf70a3a 0x109e28784b306a2 0x11ac3a6c46706d9 0x2326639800a8f93) (w 0x235e152895d0275 0xb82472cdc917b5 0x86010802b068a 0x5dc3418e670a69)) (q (w 0x15a2015c0cb018a 0xb3453f40c58f02 0x3eec38242cd9cce 0x15a627e894f13da) (w 0xf9a4aec52b1145 0xf9e0bd817900d6 0x3a8a4bac0ef0099 0x131a4ccc3731766))) (q (q (w 0x3b623e9c4eb0fa6 0x3ec70f49c582aa 0x23062eb88c081f7 0x1f3a028c05113f5) (w 0x360419b89d59956 0x12b420683cd0602 0xa045304a05871e 0x28ce6a087d6944f)) (q (w 0x289c522cd410fb9 0x289e85a87f31466 0x1fb2519c2d90459 0x8ec61087e30132) (w 0x58a530c0050466 0x9344b386eb1466 0x29845228a7797ee 0x134c65183010fe6)))) (q (q (q (w 0x1ac5028b3f144e 0x240028f3707a2 0x10343de83050602 0x28161c784ab095a) (w 0x1740548219040d 0x42ac650806106c2 0x1f72054c38f010a 0x187c7798a7707da)) (q (w 0x3f04180824d0c8a 0x3522103ca310602 0x6840e282bd057e 0x168c3e28c7d0baa) (w 0x27ec0358053040e 0xc0400284dd0152 0x3d4c50284af1c56 0xc141c784ab095a))) (q (q (w 0x1ac51340a9862e 0x2a44fd80850602 0x2bac4ea40a9860a 0x289a054c3010152) (w 0x134c4fd806b010a 0xc041c784ab0152 0xf42054c051060a 0x291c65541c580d6)) (q (w 0xe3c00484fb071e 0x4b63e7812d0152 0x4b2103cd411065 0x374c1e6412d8602) (w 0xe3c00484fb197a 0x2a655d812d0152 0x4b641c82fd1019 0x212442189370fb5))))) (q (q (q (q (w 0x24bc49b87fe85fb 0x2162103c20717ee 0x20b21b0c8a705da 0x214488436386c6) (w 0x39f2322c9fb011a 0x5f432287c582f6 0x5f64fd808d010a 0x11947ef8b790fe5)) (q (w 0x149a322c3f10ff6 0x2140358645032e 0x2a436584d302fa 0xe3c25689fb011a) (w 0xe3c3658a5b148e 0x3fbc70b88068c8b 0x1ac12686eb040e 0x5f44fd808d010a))) (q (q (w 0x26ea103c0a90c8a 0x93437586fb0466 0x6941ee82e48d97 0x160c4dd86e3049e) (w 0xc741d882070d96 0x374c19a84591956 0x251c29b8b991b16 0x2a400284ab095e)) (q (w 0x27ec029808500d6 0x12b4203838f0f7a 0xfb40074207871e 0x3e3ed8849108e) (w 0x39ac46e8b791059 0x37a46f6898f1fbe 0x19140be806b1b02 0x23405480050ff6)))) (q (q (q (w 0x81c00484fb13f6 0x12ac256843307e2 0x39c22843dd871e 0x3e007806b07db) (w 0xf761c783dd0799 0x339c4b7883f10f5 0x3c1e68b3f063e 0x5f44fd808500d6)) (q (w 0xfc410387fb0c8a 0xf742558433095e 0x3e054838f095a 0x1ac00783ed1085) (w 0x1fec322817d13f6 0xbf2007c0a9040e 0x1be43ae883f1672 0x21341d8884312fa))) (q (q (w 0xc7c19b896f063a 0x214035800f079a 0x1fec322817d13f6 0x12bc1f882070152) (w 0xe3c25684ab0866 0x27ec04687f307ba 0x20fc4b18cb6801f 0xc7c6f486591096)) (q (w 0x1fcc3fd83cd059a 0x2e6430083b1192e 0x3c02985a318aa 0x12b41f884ab095e) (w 0x1914103800909f6 0x2a44fd808d02fa 0x17aa029c005071e 0xb3442140858d72)))))) (q (q (q (q (q (w 0xfc400787f300a6 0x191410387fb095a 0xe3c4fd808d02fa 0xaa2007c0510152) (w 0x4284005405184ca 0x119c2644053801e 0x187c466851708d6 0x25f43ae84fd0e5e)) (q (w 0x2a61df8332811b 0x1d0c1ed828f1b05 0x61c6ad84eb0f8e 0x81e20984a882fb) (w 0xb36705907d1321 0x24c217ece1d1cf1 0x1fe21c7c5bf1546 0xe944ef43bf8cfa))) (q (q (w 0x17d415243dd869e 0x1782152c2c50c9a 0x25f438287990a7a 0xbec16586968b7f) (w 0x377a2f5c2f70e86 0x17d64678e7b0c22 0x188a1bbc3771a09 0x1ecc31b85910a7a)) (q (w 0xb9c184869f042a 0x191627e8a1705da 0x1b2e4c78d070b01 0x209a403c53317ad) (w 0x61c41c4911830e 0x1a841858ec89263 0xf7c35a493789e6 0x97e12f863692c7)))) (q (q (q (w 0x21625a80851219 0xfec3bc87c90f7d 0x1d144b383270fa2 0x2fda3dfcbf70ea6) (w 0x389a3e4c3271e8e 0xc444ab828b06b2 0x192a3e8c7070eba 0x343c38d49579316)) (q (w 0x1d540b380110802 0x42c40f850d024e 0x1722085cbf70ea6 0x12bc34345c99776) (w 0xf141d0861e903f 0x25be5fb873107ae 0x140e0b1807d0a05 0x17942f182170fa1))) (q (q (w 0x264654387688bc7 0x18c24eac68f0965 0x259c14b8f45098a 0x6cc15344c597ee) (w 0x237e23c88de93bf 0x1ffa4fdc6a109e5 0x14cc61e4a058052 0x298620b8dd6944f)) (q (w 0x29ee2308cdb08c5 0x2152548c0290141 0x24c444b49119222 0x3bc09887ca9263) (w 0x1f2e23283f88263 0x29c05581e10071 0x2ae0908f628073 0x22c2090ca850639))))) (q (q (q (q (w 0x18a430641e19492 0xb92551c4091493 0x10ec230427f84fe 0x2940a9802301ae) (w 0x63c54883110466 0x386c03180f3010e 0x70434b4063834e 0xb5411c88730dce)) (q (w 0x9643a182ed05d2 0x8cc05640a584c2 0x33ec03180350e86 0x3704151801f014a) (w 0x3cc0bc81251522 0x27ec0d98087031e 0xe5c2ac8c44806b 0x81429485a30a8a))) (q (q (w 0x6cc03990770b7a 0x1fe4344880480c7 0x198423280a58ffe 0x2b206bc2bf1522) (w 0x35c2c081e903c6 0x200a0a9ca910402 0x54c03183091e32 0x1ddc12686eb0a76)) (q (w 0xc146a5803509e6 0x3cc0bc81250606 0x41340058087031e 0x15a01ac3050fea) (w 0xdcc7348a43182a 0x18e00f8a911dd6 0x33ec4518c4b0d19 0x223c43590330d12)))) (q (q (q (w 0x2a440b5844f00c6 0x2fdc3a98103060a 0x352c00f8c3108ca 0x21c0c78179024a) (w 0xd1423183f10812 0x290c445406381e6 0x21fc28e90c705da 0x29ec231840900c6)) (q (w 0x2a44618834508ca 0x3cc0bc81251a96 0x287a031c087031e 0x7d445488a1003e) (w 0x220444c82ed1b7e 0x40c092806310d2 0x21c6a5818f02f2 0x16f4100406381e6))) (q (q (w 0x2a4400f8671182a 0x7ac6b88acc82a7 0x22840a98b730a6e 0x29ec026415385da) (w 0xc140318153068a 0x5e40818125006a 0x3cc0438d4b031e 0xc143fa83030016)) (q (w 0x2fdc1b98e34806b 0x118c01083f110b2 0x214c079834514f6 0x30544db8bd280c7) (w 0x54467d885b165a 0x1194218879710c2 0x4fc548846108c6 0xc7403280a682a3))))))))) (q (q (q (q (q (q (q (q (w 0x8c043818f0812 0x38742a44153867a 0xc7c0a98bd70a52 0x6cc429801f02a2) (w 0x352c427806310ae 0x3cc0bc8103024a 0xc1441d8087031e 0x2b345f2839682a3)) (q (w 0x14dc18f80231b32 0x215c0d9815114f6 0x20ec42a884f00c6 0x5e40818125006a) (w 0x2c04380f31a96 0xd61818305031e 0x18e1cb8b9b2025 0xc7403283b10295))) (q (q (w 0x21e2f685ef1b92 0x2b3437d82331382 0x30c12686eb00c6 0x1a0c51c85370816) (w 0x63c0988007060a 0x9bc045806b023e 0x23945dd406381de 0x8bc0d4814d1e22)) (q (w 0x201412686eb047a 0x1ac08f818f0262 0x30c20580ef04de 0x21c04f814881e7) (w 0x63c20580c301e6 0x18c077826f023e 0x522043c303006a 0x390a04fc12100ca)))) (q (q (q (w 0x3545f38aab0b9a 0x10dc0a640c381a6 0x47c0c780c3013e 0x119405280ef08ba) (w 0x2a44031808708ba 0x3bc137808b0606 0x2a9c01c4035806a 0x29c1b3901680c7)) (q (w 0x36c6dc87f6810f 0xd435283051fba 0x2aa04fc3031b76 0x104c07d40a5831e) (w 0xb40528433013e 0x18c01a86a50012 0x1840418005031e 0x1154031409f806a))) (q (q (w 0x1840418005031e 0x21c04f40638d4a 0x20c0028305031e 0x18601a806300c2) (w 0x36c2031ce5d18ad 0x1bac3828a33007e 0x2a1c1264083849a 0x118a04fc23d010f)) (q (w 0x49a052c4611b8a 0x1312053c50d183e 0x25f43ae88d914be 0x1b0438883308157) (w 0x34e7f587c68187 0x116c15f831f0f39 0x35606d802d054e 0x1412077cca9152d))))) (q (q (q (q (w 0x3ce62689bd0632 0x3ee36c83bb12c9 0x171a08fc1110a19 0xdea092c013002a) (w 0x11c1b441318626 0x98c154414b808a 0x5460e88a80829b 0x14520a9c5291641)) (q (w 0x6cc7e982a904ae 0x5e668f888882d7 0x2aba0f1c81f10f5 0x137440b41e985d2) (w 0x96659685ee840b 0x2a2130c5330a85 0x14745fb84510e8a 0x1a7474583248153))) (q (q (w 0xa94226426f963a 0xa963dc86a10e82 0x2d4a189c8d302c1 0x1a3a192cd730d86) (w 0xf7428e433d83f2 0x114401f801510f6 0x2fdc3a2844d0a1a 0xd9e2068cd8868b)) (q (w 0x1d1443383450665 0x22321a2cbf7159e 0xd161a288690152 0x1d14080834f0a35) (w 0xdee5fb887b0a3a 0x21ea1d8c2331555 0x1cec20243dd895e 0x1cbc28b84bf07b6)))) (q (q (q (w 0x13f443d851d0e82 0x3b1c49c440589e6 0x3d343474345868a 0x10ee5bf880a886f) (w 0x1dc0b180470f91 0x145c1ed8e7b106a 0x39447a87410e5e 0x13cc27e887b0a3a)) (q (w 0x11561938acf049a 0x145613183fb10a5 0x58a28dc8c710fd 0x259c3aa8b551ad2) (w 0x5e2341cbf70ea6 0x37020bcc741054a 0x1a362ac864f11aa 0xc920a6c0e70299))) (q (q (w 0x214422a46a588da 0x1b0e3fd8827109e 0xe2c3aa8b4b1551 0x1d4c7a646d986f6) (w 0x226a37dcbf70db2 0x3c22388c8690d12 0x39421b473b8e32 0xfec39684b301be)) (q (w 0x364445f8837114a 0x1fec235846d10a2 0x1e761928884886f 0x318a40fc37b1101) (w 0x20ec77886d91ba2 0x22a65fb87531086 0x39c3ad838b0a35 0x1fec5fb89671152)))))) (q (q (q (q (q (w 0x231e17688389153 0x330a1a3c317068d 0x346411748d395be 0xef40b348d58462) (w 0x16f47d748e58c3e 0x26de08b87f692cb 0x217c41d8ac90989 0x13165fb892f14be)) (q (w 0x22943188f45084d 0x2fdc4b382971096 0x255e17d8956884f 0xa0c4f18019181d) (w 0x21640d38d9306e6 0x3e0c7e485a70b96 0x3d222e5c3b90bda 0x172c8298797169e))) (q (q (w 0x2b2454382330472 0x146c088885f14be 0x55433e87cd121a 0x2fdc49789670772) (w 0x24c22e5c24d0102 0x14b43ba86051e9e 0x12bc663869d0ee2 0x28ac51486a301ca)) (q (w 0x48c1fd87790c1e 0x172c54887fb1222 0x55401b89830a76 0x48e5fb874512ce) (w 0x5c34782e71aa9 0xdfc00c8ba68c1f 0xb6c7bc87290d36 0x183c4f682db8462)))) (q (q (q (w 0x44c0878239046a 0x25bc33e87cd1466 0x21fc78e88531112 0x1cc437580810246) (w 0x2fdc12687a312ce 0xee429d8155006e 0x131626288548247 0xdcc351cb490d1d)) (q (w 0x259c14b88470d82 0x12c456480ab17ee 0x24bc52f88e5084e 0x259c0b1807d0a1a) (w 0x17240d3442797ee 0x9843d28cc68e53 0x55454887fb0772 0x984176893084c3))) (q (q (w 0x5542e58911022e 0x1fd2091c7fd0246 0x45c33e42618aca 0x14023bcc7f70b97) (w 0x260c3a284af08ca 0xdc5fb85250a4e 0x1de40bd8a910ff6 0x139c27845018246)) (q (w 0x1de40bd90b50a4a 0x48c0aa850100aa 0x159446b41238ffa 0x14063fa826309e3) (w 0x17245dd863b1419 0x1b640c087fb1026 0x213c631807510e2 0x391a2b2c50d01b6))))) (q (q (q (q (w 0x28842b288671292 0x16f429d81551bfa 0x6044b288108acb 0x370a3bcc85510be) (w 0x2afc5aa48d780d6 0x370c3fd8b1701be 0x1d4c035807500f6 0x45c5fb88d918c6)) (q (w 0x1de62c3877911cb 0x3d46768a211311 0x48c2de85650ef2 0x357c165874281eb) (w 0x9741748f7b033e 0x318c3538b0b04ce 0x213c438886b049a 0x28c05f45658246))) (q (q (w 0x408c1e989e500ca 0x19619f8b45162a 0x1943fd88510649 0x6046a088110fba) (w 0x15940aa885f10aa 0x33245aa406581ea 0x1ac6e187fb017f 0x45c01b8c631306)) (q (w 0x3d42b280650303 0x2c540518ab880cb 0xc966e18daf067e 0x260c05fc06b017d) (w 0xc943fd803718c6 0x19435d87f7022e 0x55407a85390aca 0x21c40a0883c80cb)))) (q (q (q (w 0x391c6058d8881eb 0x7e45c8456587f2 0x370407182e90392 0x40ac46c86a916e6) (w 0x37f4438886b107a 0x93437f8155109e 0x1de609186b683f3 0x48c2c388e50fed)) (q (w 0x1fea498c0650ef2 0x12d437c87cb8f96 0x217c43088550d4a 0x60603287790302) (w 0xc9619290230a49 0x1fdc08b80bf18c5 0xc943fd80371306 0x1de449885390302))) (q (q (w 0x21ca032c06502aa 0x126c43040bf85da 0x318a0c0c85f0e7e 0x48c3fc432591ae) (w 0x19bc2e4863a8df3 0x22c22e4cbc91776 0x2a2455a463b85da 0x235e17688a68ef3)) (q (w 0x102464682b708b9 0x1a2c67d81a6856f 0x26f62b98bd89263 0x22bc11f8b691689) (w 0x298c5a349e587f2 0x2eec3968c32941b 0x12bc1778a0d066e 0x2da45a34a1f8ff6))))))) (q (q (q (q (q (q (w 0x28e616589e09457 0x2b5c343828705d2 0x1114175881b1042 0x37c1e8836b089e) (w 0x1ac03a807b1306 0x45c631803711b2 0x27944688a1f0ff6 0x298e03286f90fee)) (q (w 0x298c5b48d3f0639 0x279450f8a2b066e 0x19437c88d10fee 0x1be60aa830680cb) (w 0x214448a406580ca 0x11944ca48d190aa 0xf345a3851f075a 0x19482643cd941a))) (q (q (w 0x1ac4f640658fee 0x155e2ab83d30352 0x1a32032c0650ff9 0x36bc64984650352) (w 0xd5c2c2468d87f2 0x3644813815f0b0b 0x57e44482c510fe 0x1fe40bd86bb17f5)) (q (w 0x41fc03281550246 0x48e02a8a6c80cb 0x216c4f2c3df04a5 0x213c42f8a1f90aa) (w 0xdf61be8b489457 0x7a2531c5cb0ff1 0x11cc3184a6d8592 0x19440240ab8156)))) (q (q (q (w 0x29ee0ca8ac48c63 0x19f4604815d013d 0x2a9e427885b1503 0x298e3fe8a6300ca) (w 0x1d46e186d90ff5 0xfe44284abb80d6 0x2aec6314abf88ca 0x2aee08b83b90a76)) (q (w 0x7d45574acb912a 0x239416482e915a3 0x1c3c3758903047a 0xa6c1dc853b049a) (w 0x11b41fc87fa91cb 0x23944024ad388ca 0x1fdc53180651596 0x220c21186689597))) (q (q (w 0x7d41e983d1128a 0xb2c5578a0907d2 0x79c11e825300d6 0x1bac17482e7013e) (w 0x298c29d824d12fa 0x221444487f70536 0x19a6565887f00ca 0x318c4848a7b1f19)) (q (w 0x29ec410494582aa 0x18ec03782eb0fda 0x19a440288e518c6 0x1ff40328a630fee) (w 0x1cfc2ee88548cd3 0x119419288e590be 0xee429d88a907f2 0xc96318866914c6))))) (q (q (q (q (w 0x1772454cabf11c9 0x210468d82c50f96 0xc94444888510fe 0xc963348a6300ca) (w 0x45c1318fdd09e1 0x20ea278c85f1096 0xc9431884f10ec2 0x3a6c27847cb8cd2)) (q (w 0x19a43e581170a02 0x132a192c7fd064a 0x1dc429687751756 0x132e347869d0eae) (w 0xd4400a84690185 0x21dc3c58dc702ca 0x113c1d0824d11ea 0x2c5c1fd8bf70ea6))) (q (q (w 0x243c02484ca802b 0x56c07280df045a 0xe84404823d002a 0x2c5c3758753089e) (w 0x5fc0c3824d17ee 0x18c43fb811707f6 0x14ec1928a910ff6 0x2ac46c40498ffa)) (q (w 0xf7c3e885e48157 0x29ec77b87ec8187 0xbb417588b11042 0x1c943514325914a) (w 0xf941f484b10966 0x94c43d807b00ea 0x217c42a8abf013e 0x2ab2259c5870772)))) (q (q (q (w 0x2abc34787550f1e 0xa2c11e8895029e 0x93437582e903ce 0x37c51c897d0f32) (w 0x1d406d804d0ff6 0x236414582e900f6 0x12cc08b81e718c6 0x1642259c29b0a76)) (q (w 0x1a7c2ec852f041e 0x1b0438d8b310d9a 0xfa425887b71432 0x1e5c16482cb07ca) (w 0x147443d897d006e 0x215455f88590bba 0x2265c53b10be 0x1c140a882e905ce))) (q (q (w 0x27dc4818b0b047a 0x93438786eb0d4e 0x614d853b114a 0x1ac6e183710ff5) (w 0x236416482cb05d2 0x8f453b807b00ea 0x132c000837183ce 0x12403288050966)) (q (w 0x2514456400194c6 0xc92259c85b05da 0x15425987f706e2 0x298c02480650002) (w 0x22a442d40018ffa 0x210c41f85dc864b 0x12ce3b0885a86e3 0x12c41f490bf0e35)))))) (q (q (q (q (q (w 0xb2c3968d5b0eaa 0x12c608b89690592 0x600088eb0c61 0x358462a8df7163d) (w 0x8bc11681a903d6 0x8f4040824d0dd6 0x1542998b351122 0x132e0c38a9102aa)) (q (w 0x132c40187a50ff1 0x1fec03287f7022e 0x1ff400080491522 0x55402a8bfa8997) (w 0xe6a024c0010092 0xf4419b8039009e 0x243c03583d304aa 0x8f412686eb1006))) (q (q (w 0x20143fb90571e5a 0x42d40bd80650092 0x6265800102aa 0x44c087860f05b5) (w 0x1bac2288bf70e62 0x19f411a8239049a 0x130c128403992de 0x3c7c57c404987ae)) (q (w 0x218417b8d5f0b6e 0x8cc11c82351f06 0x2b2482a8a8712de 0x554427885f10aa) (w 0x1d7412685d70b0e 0x259431d404f92fa 0x21c433e81091042 0x28844b0867080cb)))) (q (q (q (w 0xe443942558b7a 0x9343758a3305da 0xb6e04080be8073 0xe616d80391f79) (w 0xe4261c67d017d 0x1e8c027806504aa 0x4245853b006e 0x1aa4426404f8b0e)) (q (w 0x35043f6406585da 0xdc3d1803884ab 0xbdc4ab40398cfa 0x25f40c087b708e6) (w 0x217c43086130e7e 0x13c60278a2a8997 0x25f4061c7990185 0x8f4455853b05d2))) (q (q (w 0x13c40245019156 0x13c4027850113ca 0x2dc30a8c3889e3 0x3ce4347871b0a1a) (w 0xba43d186970d3e 0xf941f4807b00ea 0x27c01b82c90596 0x1fe2280c1e704a6)) (q (w 0x2a0444844f189e2 0x17663b088428b6f 0x13c42dbc5b710cd 0xb247c7404f809e) (w 0x5f443d83db150e 0x415429d8d5b049a 0x21842eb885f02aa 0x3fc0e687fb10a2))))) (q (q (q (q (w 0x13c642a804f0002 0x2a1c1b587331939 0x41542cfc23d0b3e 0x13c442d83df02aa) (w 0x13c6027853310aa 0x41c2318c1cd0c75 0x8e411a817d1e72 0x2a433e8a7701ca)) (q (w 0x18c40bec46d0102 0x1fec2eb84f10a76 0x3fe027800101fe 0x1d746a980491551) (w 0x2a44be850d00fa 0xf7c2cf40a988a2 0x14122cfc0811156 0x1a240be46319282))) (q (q (w 0x19a63fd817d88da 0x14ec56089010c62 0x24aa318c0010a66 0x19a42998413176a) (w 0x429d859f0c62 0x3fc278804f0a66 0x3fe578800a809f 0x1ffa278c2e90185)) (q (w 0x280c5f1404f809e 0x5dc15c8b3319ae 0xae6299804d0042 0xc8a027c04f0ff1) (w 0x2e5a191c00f071a 0xf7409c459f985e 0xd6c3fd846d0b3e 0xe3465d800f02aa)))) (q (q (q (w 0x18c617688548b3f 0x2024191859f1f81 0x27a2cfc04f0002 0x29da0e2c85b038a) (w 0x714402823d1e52 0x4027859f071a 0x7164b08b96809f 0x13a152c0e70549)) (q (w 0x10c428f459f8052 0x40c11984a9195a 0x1fe4040867d14ee 0x167c53987f71196) (w 0x2a9c2cfc04f0002 0x2044e08a768cd3 0x1fe4334859f0d47 0x7343cf851e8b3f))) (q (q (w 0x13c2cf82b90236 0x2b04156411b8002 0x24aa0e6c53309a2 0x14cc2668b831cda) (w 0xbc0d08e96855b 0x6fc1708bff1d22 0xae4566800b070e 0xab4374853318e6)) (q (w 0xae4639811b039a 0x167c2998001009e 0x103447d8806805f 0xc1a08dc5331186) (w 0x296a017c155005e 0xe345cb82b99976 0xbe000804f005e 0x14a027c15517f6)))))))) (q (q (q (q (q (q (q (w 0x1f1485a459f985e 0x554000804f0cd3 0x2f24428402f805e 0x21543e7887b12c2) (w 0x3bb2027c4af0a72 0x17bc1198a770102 0x13c3e789610ae2 0x1b22027c02f0002)) (q (w 0x217c42a885b07be 0xcc40b46c1909e 0x55433e81091c0a 0x1b044be875d1dda) (w 0x2152027c4af009e 0x27b2360c85f196e 0x1b2643888a50102 0x32dc4478e5d13d9))) (q (q (w 0x1d7437586c10d92 0x1fec0d4897d049a 0x14e40aa8bc917fe 0x1b3642881808d93) (w 0x3f02364c02f0d91 0x1b244be875d18b6 0x402784dd185e 0x13747de404f895e)) (q (w 0x13c4889061030e 0x27fa027c00102aa 0x34dc54c8b8117d6 0x1b2601785390002) (w 0x27fa374c04f0f9e 0x1a2c39483191792 0x27b2392c5391a6e 0x43c0408c091f26)))) (q (q (q (w 0x21c4452867d0226 0x110412686eb0536 0x243c0e48de48e53 0x30244f68113021e) (w 0x14ec01c867d0102 0x2fc12686eb0536 0x1c9424587290073 0x13c29c8ac70dd2)) (q (w 0x3422394c02f0002 0x5745a687579552 0x19f405480490226 0x1d7443888951162) (w 0xe45fb896712fa 0x1c9424587290ff6 0x1ba43fb8539158e 0xe6000802f009e))) (q (q (w 0x2a62374d0cf10bd 0x14e45e48d37139e 0x20ec26586a88e4b 0x43c30744cb90aa) (w 0x30244f6867d0226 0x19412686eb0102 0x1adc1b081e10996 0x13c000853b0e4a)) (q (w 0xd8601780390bae 0x34dc54c8b8113fd 0x1b340be8fbc8e4b 0x1fec39286b703c2) (w 0x429d803906c2 0x8b201cc04f005e 0x20411e84f10dc2 0x217c44a88ab13ee))))) (q (q (q (q (w 0x287c427404f90e2 0x228c30789ec86c3 0x29dc089810f047a 0x1bac040867d1812) (w 0x1404436460f849a 0x27a307c60f0d9b 0x183c44887259cba 0x14ec0aa804f06c2)) (q (w 0x36e201cc039005e 0x13e3fa896901ce 0xe60aa8bfb0071 0x2b2438d84711a11) (w 0xdac81243618092 0x155c19b89611ad6 0x229442f89f70c1f 0x2c0c005824d0dd6))) (q (q (w 0x286431d800f0a72 0xbc42f8001006e 0x324c2b9886e8c77 0x1dd61748b908e53) (w 0x2c8c08980130586 0x1fec0a6875b1986 0x98c4b386a10e52 0x18ec4258bf709e6)) (q (w 0x18ee017853910be 0xbe654382f91f15 0x3dec4f180e508a1 0x85610a8d5f0b26) (w 0x3dec78186d50371 0x85454386d580f6 0x1a1c1b582cb0592 0x1bac29d86631ad6)))) (q (q (q (w 0x2e3a10ac0b10536 0x12fc32482cb06ae 0x85443086130936 0x3c425783a50ff6) (w 0x2afc005887b0a3a 0x3c29d885510b2 0x25f43db824d0bae 0x2a10ac5391606)) (q (w 0x3c6581800f01e2 0xc2425fc6d514ed 0x1bac29d800b0162 0x14e4581829b049a) (w 0x3c34382c90596 0x1b442b446d5895e 0x7d416582c9097e 0xbac5d784208da3))) (q (q (w 0xfd436883a505da 0x311c49c814501ca 0x1b5446b8557063e 0x14ec2368d5b196e) (w 0x1d7412686eb0916 0x2fdc3a2897d0f6e 0xdc50c82150536 0xe407887fb0c76)) (q (w 0x155e000802f0a72 0x2c37581f50c1d 0x223c7de800f1606 0x429c82150aae) (w 0x18ec01b8a19049a 0x2ea210ac02f0072 0x13ac3e382130c2e 0x20ec39f851d0d52)))))) (q (q (q (q (q (w 0x155e29d8855157e 0x183e3fa82c50d19 0x1fec23682a50fe9 0x13c27985390c1e) (w 0x8542ab860f0ff6 0xbc29c85d70c76 0x27dc0f4404f8072 0x132210ac28b10be)) (q (w 0x402c17c89350846 0x28241f480b100d6 0x1eb4360800b013e 0x1d743fd848b10aa) (w 0x854165828b12fa 0x934375829b047a 0x2c0c40281e70a76 0xe46348001001e))) (q (q (w 0xbe60178539009e 0x132418f83f50289 0x11b450483e907a6 0x25f43ae8d5b196e) (w 0x223a1facbf70e8a 0xbac03583f515a2 0xbe41768a7705d2 0x79c11e828b042a)) (q (w 0x122c29d829b100a 0x93437587fb0002 0x14e401c804f18d2 0xcc42254215805e) (w 0x2f0c39183f108d6 0x4c0818d53216e 0x39c0a6875b1986 0x225442586e903c2)))) (q (q (q (w 0x1a845fb874512ce 0xbac1fa414d89e6 0x24d42118cbf05da 0x27a17ccd5b0916) (w 0xdc416482f900d6 0x13cc23682a51092 0x25a41318b22854b 0xc940a682a51086)) (q (w 0x1fec27986a1042a 0x429d804f18d2 0xe41dc802f0a72 0x15c42a985ee8073) (w 0x42dc207831d1b02 0x2fec01c404f8252 0x34dc027403982aa 0x23a450984a6809f))) (q (q (w 0x104c5fc89610102 0x3c20987788253 0x2c1a189bc829b 0x81a10acaf11262) (w 0x21ec28684af0206 0x119418988da854b 0x136c542850501b6 0x37842578c2f09ae)) (q (w 0x19f217cc41316de 0x1fdc77687f71fc2 0xc4c17c87f88627 0xbe601c8001005e) (w 0x1f0a179c2f3102d 0x2a142aa80db0352 0x39740fa85710676 0x225c1798de1185e))))) (q (q (q (q (w 0xbe444788670252 0xbc0aa841316de 0x4a63fb80390002 0x3bb4179c53b02f9) (w 0x4a417987fa85f3 0x1f7a179c8090fee 0xbcc0d38d41203e 0xbe426e8cfb0d16)) (q (w 0x20243fb81290ff6 0x2fa179c0010072 0x1fdc29d82f302fa 0x1ffc40481290ff6) (w 0x20483686b48253 0x378217cceed05e7 0x2dbc17c841309ba 0x29b40f343138826))) (q (q (w 0x21b437581f5047a 0x5f60be824d10d6 0x429d83130ff6 0x2fa189c29b005e) (w 0x316c3b488f511b6 0x12bc6178a8501b6 0x104c5b782f91bc2 0x14ec189817d0ff6)) (q (w 0x202401c8001005e 0x5f609487f70536 0x16da17cc1550e49 0x5545fd812902fa) (w 0x5f64c587c68253 0x1be2189c0e30285 0x40c5e141298252 0x1b4440143258a1a)))) (q (q (q (w 0x1bac14d853b0d0e 0xcc607280df049a 0xa6c29d86d111ad 0x2eba1b8c24d0dd6) (w 0x1f1c17582ed085e 0x394198837109d6 0x12bc1d2832501be 0x11b42458d5b10f6)) (q (w 0x5343fd802f0fee 0x202409487ff0002 0xb2425f40398072 0x228c2ee823d0596) (w 0xe2094c24d0dd6 0x1f4a01cc15517f6 0x11941628ab501b6 0xcc61fc87f50826))) (q (q (w 0xa9201cc0390df1 0x104c232846301b6 0x1b22152c3f9067e 0xdc601c800109a2) (w 0xfd6000879f0071 0x1922207c4650a3d 0x1edc20784a79b2a 0xa4580855912fa)) (q (w 0x20241b88c1d07ea 0xdc601780390a72 0xfd64388a811155 0x1fe225fc40f0071) (w 0x3ce46aa44d79812 0x419c26dc1631466 0x1a1c16484d701ca 0x134401487fb097e))))))) (q (q (q (q (w 0x9343758bf712ce 0xe41b88aa707ea 0xbb460044bf8002 0xb6c0b18a330aa7) (w 0x1bac1b88aa7097e 0xdc65fb824d12ce 0x13342678e850a09 0x153448f82bc897f)) (q (w 0x2d84544827914c2 0x23a4103899f1bc2 0x13362098b6f097e 0x147c2eb80710fed) (w 0x1c6000803909a2 0x2a9c4e0906714ed 0x296c7da407180e2 0x5542668c1d0a26))) (q (q (w 0xb6c2a98a76899b 0xbc03884cd154e 0x1c600083710072 0xb6e0aa8e7d2169) (w 0x1c40bd80390002 0x2864500880280e3 0x12941b580370fee 0x169c017853901e2)) (q (w 0x13440388d390ce2 0x129a1b8c0010072 0x1edc23285d30ab2 0x147c5ac897d0c76) (w 0xdc460e80f114b6 0xe4038802f0a72 0x38ec3f740f18002 0x9343758a4505da)))) (q (q (w 0xe41b887cf1f6e 0x3c6078802f0002 0x3c416dc17b05b5 0x24d2078c0010072) (w 0x9e46758cad0146 0xe040cb8f2d0016 0x2564268800f0272 0xe4268800f042a)) (q (w 0x403880f102aa 0xdc61c287d4842b 0x121c20684a90206 0x2fdc4b387cf1f6e) (w 0x307452d851f029a 0x4078802f042a 0x10ac0710072 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019715812147231),(1,17531416866987303042629638),(7,14698537099),(10,299616249887921613548036505622),(14,1121523315909451977),(15,995415378846400626),(16,1058472920454586482),(18,13892771975),(19,136903090692231),(20,1843415),(21,69521315270104604231188594),(22,14161666199),(23,1117021915707818015),(25,12987016787981905813536),(26,8265109706363475468426),(27,416),(28,1117019716214800415),(30,247724370401951767),(36,12987070831176561827872),(38,1058472920454709362),(39,5132046386646613168019437572563091),(40,11437499269896189689875),(41,1058466873409659014),(42,1058472921126355058),(43,9150666037732418633760),(45,43433930784799),(47,1121523315238363340),(48,1008924524702572689),(49,4746638510286148668743993016975386),(50,9297978734806208741408),(51,4612167936026800963615),(52,1139547611097399503),(54,9298240005718076661856),(56,9150625505336041594911),(57,139104395567159),(65,255033481667305233049528262674),(66,309514329630138465305336471566),(67,26390426804238),(70,20605001551253254401820074633257541660),(71,118211392823431),(73,72544035498893657992978474),(74,117659959279767),(75,69521389070625237620080840),(76,1035928528602734689),(77,1121528813870309583),(78,139104396075057),(79,62124554706958),(80,1835041),(82,968387732626915470),(83,65289926773522866186215450),(84,309514329482560009116032688150),(85,299610809315850919508059619359),(95,138552290164795),(97,8356649896469834682729152039452704),(98,15053047625036465766440),(99,8338914727845095194738),(100,481941788937347086),(103,950359589014364275),(105,1085464275340427320),(106,59489240974911546821687636308655530022),(107,75264487753124319992594489),(118,3173083187703512645638),(119,20771337609745171374369273957776424987),(120,9150625494340723433503),(121,75264155653179249926963314),(122,6490997545790706143291930548224032),(125,856683826994272049810003722269),(126,13577312604388663763017),(127,8117553767071521751154),(128,12618090910408166268998),(131,123623216985036756825120782),(133,19109822897423932674628262017269751837),(134,1630433372470599739),(140,1139534415279677597),(141,71032915284526946693070962),(142,9335169526511544508630),(143,409845160357314579),(144,968390482211733654),(145,614088083253648096734506909810),(146,517972787932028935),(147,50583642456090),(148,2676407948225836399620015278321309587905699858),(149,102814874558598),(150,138549069578270),(152,12175256455500754657290),(154,986399381619105906),(155,8560298156584596086871),(156,66499000662538279307149450),(157,1288047087694594070),(158,108203325485551235583762470),(160,96723400707168341942788128),(161,1288047087694561294),(162,1540279456911474758),(165,58830448975883),(166,8523382168583600005234),(167,7464223873909382567510261274902572),(168,166030081343529),(169,1612416774937829446),(175,281388759007465396295782325568666292221718630343475232),(176,1585320401323098144),(177,1288047087694594062),(178,1288046537603203086),(179,1558296054712582170),(180,1117019163707097185),(181,886458763679773548575596142614),(182,11437526324480443850790),(183,75264524642109967430238414),(184,13356510121307381817403),(187,1017933926738837618),(188,1042420474522404676952757035030),(190,2454448891441507397899174631841836),(192,76171477058551791911370810),(194,436899746691670033),(196,10470162465),(197,9187446934790850691186),(205,968389382498607239),(206,13578425000094365171757),(207,222104838832168),(224,213860313350159),(225,126456253825191),(226,1139539913039536328),(229,1612345298024603689),(230,9335110974218159480946),(231,891425031574052344718489616454),(235,9187518998982025461928),(237,76473745650164368942637170),(238,75264155639666801374576808),(240,138555109621880),(241,9334597490184164933664),(243,7583760416),(244,747746613513742394649817251882),(246,15975146110450277695502),(248,2515296122368783587787465577086982),(249,463914196288331787),(252,337598992326523045658965520909663547424799),(254,9187519004478375624876),(256,9150666050928169631776),(258,9335061429124296605724),(259,990912328974418034),(260,75264635318065312367788238),(266,74962293187184317620813855),(270,103367400792108542871592982),(272,138554573168781),(283,1819516375354712104),(287,8892389116448593272946),(288,37783396411916696785518609),(292,62126165319697),(294,432),(296,1585320401323032608),(297,544997683829014560),(298,1116971880478408735),(300,132506721878161),(303,37480943641132247355310118),(304,123707272192023),(310,34456525938062699905761286),(311,32702370422052108271164855555639993704510256136198),(312,75264635367604908268863694),(313,102816485367922),(314,34457595853725325345423391),(315,1008919576698273825),(316,100617327632498),(317,102816350888050),(319,56523997492568145945313395),(320,287),(326,1103448436743397464),(330,139104060088434),(331,10551947481160811274251),(332,14943150779228091572246),(334,503677388511116232134092336718140674596908),(338,571994494771501847447356047391),(342,343045836792535510081774765780566616981618),(347,9335025397028340818034),(348,8523409193480704614602),(355,1396182408629731369),(358,41875428490870181241535359303859560462),(365,123709755236383),(368,1058472919313989746),(375,9335106470618532126927),(376,16624648679265192862998538),(377,72543629796591288629592095),(380,8265069148673967128607),(382,517972787999858726),(383,4575053767648611729436),(392,175925618933792),(393,10551785325735635435527),(394,74962293200719308108980422),(400,139104932700274),(401,9335137998014544208058),(402,66192267688615845080326166),(404,1139547609486778482),(406,15033565217),(408,69823546725036851175825522),(409,1540279456911376406),(414,14352048806944638648326),(418,569520125517943521181190848534),(419,963883583713894534),(422,8634058125027981770890),(429,1058472920723677391),(430,127008157278374),(432,123323420671536547729367072),(433,4868347825001033401583770371022880),(435,1121520566727778418),(436,58830449360938),(438,27506161805062804009533446),(440,1288108660412899354),(443,13355924648407215857675),(445,284757040223115862520848039968),(446,6693457639999320171120349900070922),(450,1288047087694594065),(452,1121528813870399670),(453,2332729673507765141262236626706454),(455,1085496716705767610),(456,9335174017465445892210),(458,123709554925713),(462,15100256289),(465,139103322169504),(467,37480722275687667310362664),(471,215419400520867039493761458186),(472,136905372786737),(473,127243907139973097386860582),(474,86867257516055),(475,123157785837664),(479,113251845398554),(481,1504246261309063238),(482,1504246261309063182),(483,1504246261309030414),(484,1504245711217672206),(485,569518312498392242719450267763),(486,4888640138428559196232951429267488),(492,1837530776011939919),(494,121502545149984),(497,14943222809884497272850),(499,1072104134504741746658267897874),(501,2176968032515577339926),(502,391843406298734606),(505,113810124972103),(506,9150666037728257507359),(507,1062978720179241074),(508,127008090284239),(513,34760565164878382554742790),(514,2535583480105187805648709883576352),(516,118211795902578),(518,120410819158130),(519,15101296729),(520,117112149532786),(521,120410953375858),(523,118211661160562),(524,120410684416114),(525,9150287688078612226075),(527,963886882650996851),(528,7626810007714493832351594782195768),(531,470992006632982652573970021221136905527322),(532,921139219441970303187357696050),(538,1103501769634365555),(539,31608162251443157933511146419649506518672821919776),(540,1139540462661181597),(541,9187564045423860482126),(542,3910970980995000762378),(543,9335174026812032729202),(549,1540278906820018198),(550,1540279456911474710),(551,1558295504352788506),(552,17594266599438),(554,284757342454557254828966543391),(555,59485386977857125768418501220448157702),(556,1035947225468428422),(559,61484056442545548688442607980019204146),(570,7858853456289592868936),(571,9335174024612942643314),(573,111230510555992018222112825),(578,63145794036039231885188840001519550521),(582,1843286),(583,24181431311140196295327758),(584,138553900974139),(586,2066251526631850164238),(587,16926990841650492131688462),(588,8671010155020405497970),(589,563016481593032760),(590,8154447287109207810198),(592,6863017555619065610390),(593,1139531115805270173),(600,337597330061151096909732099735223561093151),(601,8855274891435621933088),(603,307043285476256645498293092401),(604,113808983547975),(605,563013732679770189),(606,8043618171438351753274),(607,8523409193480704680050),(608,1837521980522823709),(609,9298086787110593093658),(610,41210611589652314130810148616587698199),(611,30790016974870),(612,37480131907821365445066780),(613,343045836467895623486319381243539615072288),(618,139104932815061),(619,113251845398550),(621,747802224101422137497679413254),(623,1139534415279669281),(624,1080990366620844071),(626,1080990366620327975),(628,2066251526631850197006),(629,66528238829624),(630,23878351220444054044270614),(631,76171477306278366437564558),(632,8356649896469834682729152777682976),(633,420),(635,284752203117718200870749945862),(636,9187514500331408580808),(637,8080637785666051260531),(638,424),(639,1139534415481421978),(640,36574249303439573898231839),(641,57494911871598273567982749339076517914),(643,12322888959833724805134),(644,32438948806682),(645,8670983143871089336523),(646,17594266632214),(648,113652235457531251960594505),(650,65893319875754501448589363),(651,1504253408134668358),(652,8892393606853006991505),(653,8265123232001669980187),(654,53332220182560),(657,2818883617),(665,129208120270962),(667,15436898419),(668,15705333875),(673,9335137998015014060238),(690,9335137998015349579983),(691,972895727683526770),(692,32340942624702301068320786),(693,69953138594112420575669741950050074664),(702,132504641413265),(703,626472924144758580237777051762),(704,8855486620552029077654),(705,1117025214578606280),(706,511804786755282130628301400631031204552748),(708,1896141890718720050),(709,123709554942097),(710,3948067150369521065998),(719,8670956116774759932038),(730,37783101318056363772248104),(731,8855446074953256140831),(733,1013430327178428573),(735,4169450606049607680042),(739,517972787932479526),(740,5132063720829662211350189952909427),(741,409871000759697439),(742,1121528812594897041),(743,1139541011611418792),(744,1139547611030438069),(748,8264961066682098122784),(749,1139547609016713330),(750,4464621025927824343072),(751,1657386792527921232),(752,1657386792527921200),(753,68462706006797076615730139629256835104),(754,1657386792259289136),(755,1139547609419653289),(757,1747465383017054240),(761,4612167953621134778447),(762,62480652945560966867165760774480781391),(768,134705409843314),(769,134705409581170),(770,63779392733266),(771,124808731189362),(772,134155586912370),(773,134155586650226),(774,134154512908402),(775,571996610391686210433418420283),(781,13651153627726985224245),(782,9150643533480057020530),(783,53332488618016),(784,36272091640008665385730100),(785,931043344219167655751412285492),(786,1666466566462398514),(787,139104933027954),(788,136905641074802),(789,1121525514999603314),(790,139104664330354),(791,139104664068210),(792,123157785583712),(795,517973337956999210),(796,1117027413601452147),(798,1135041810433212531),(799,9298276030116244635762),(802,511804786593000562112082112537377099808807),(803,4132543599405718667321),(805,1693419988130267192),(806,1693419988130136120),(807,1693419987324829752),(809,1139547611097399374),(810,4169401058206027284512),(811,1630362445917470779),(815,1121523865061097589),(819,37783211994024354503131168),(820,123709756260385),(825,12986944727638216384544),(827,1058466873409265803),(828,544999334170386520),(829,9335174015815440072885),(830,43432857034778),(831,563013732344275036),(832,1121528813870022824),(833,156547503022194906266844678020992598163462),(834,9187564043225642893426),(835,1139531660124684344),(836,508960090113040416),(837,139104395952301),(839,213856219643910),(840,13651540942794041221170),(841,216055242899462),(842,218254266155014),(843,213308745809960),(844,34456525915544702910005266),(845,222652312666118),(846,224851335921670),(847,224853617901608),(848,3449143),(849,1080907345237901343),(850,36574249231378683204468767),(851,3547451),(852,66524144861216),(853,8671010166567828144242),(854,1121523315909517519),(855,8671010164368804855922),(856,9335110967620418527346),(857,3186967),(859,138552291049550),(860,3383583),(861,1139543211977072800),(865,337597330710398676098632265746109478420512),(866,5111783787106199810167836115632335),(867,9298086856929581457434),(869,626472924366146531821647741042),(870,4868288372746835709792133247664159),(871,1139547609419415666),(875,3186987),(876,19109721485375612037220242445979303946),(879,3350827),(880,3383599),(881,136905372663977),(882,517972787932512298),(883,56628540162062),(884,136351925371000),(885,3547439),(886,3186995),(889,3350835),(890,3383607),(891,8892127875780610080924),(892,12483739679),(893,156547669277121283889316653893686420299802),(895,3547447),(896,1612345298024710199),(897,4575053767098855915548),(898,3221569574),(903,3547457),(904,72544035606949261717733408),(905,195168951697480),(906,136904298446881),(907,218258695880776),(908,222656742391880),(909,224306009833544),(910,3285347),(912,3318087),(918,29319845736439718850330655),(919,3481935),(920,3514703),(922,5132063720829772909830683879964879),(924,3285329),(925,35364179619045444489150503),(926,3383639),(927,1116994974383554617),(928,3449175),(929,3758489632),(930,3514711),(932,9187460451637516640371),(933,56628540211214),(934,1967619063543171546052846694842374),(935,62129386946608),(936,9150666053128802877545),(937,3514715),(938,436899196801646618),(939,1010265462141119307110360383520),(940,1085496717980950733),(941,10551929453568162258970),(943,76171477279255116050219122),(944,66528037232672),(945,61479310120983581885907975789187842088),(946,4169450602750603288608),(947,1058466323049701515),(949,1062974317032202355),(950,3579064710499651502097),(953,1058466322848161951),(954,17833685161325467738914822),(955,3449191),(958,76473708761182573218447475),(961,307045703955184262902547415072),(962,708172432675303145588157923360),(963,4685796232327918672635962653196402),(964,9187564034977091125362),(965,47834259308566),(966,886437612163849164542370693178),(968,1121525515335147634),(969,200666509836360),(971,563003285842886688),(973,16980344949),(974,39881261738457322508150149482696409119),(977,3416435),(979,842271545871089778),(980,9187564045424532250829),(981,544997684231733304),(986,1824024375511933004),(988,3449209),(989,972895730904850567),(990,986406529451376754),(991,284757342454570765627848646662),(995,66527433523256),(996,463918595677175822),(998,86446239810705903323439126),(999,16912957596),(1004,1032479775976032704315389599826),(1013,63779392602162),(1027,71032915243979706371031154),(1039,4665493985457393509916897540948000),(1050,34759827421229969580310534),(1064,9150593984536695742522),(1070,9298280537014675341427),(1073,4340945741489597362302450498011150),(1082,8043744286519219970071),(1085,53332488683552),(1086,9298276029016866521177),(1091,3758358545),(1097,70730646958599258543751206),(1102,1117024664419754081),(1111,1040453024588947570),(1113,10552240204141474078734),(1114,100949475365906288218857546),(1115,75264524660118867374694514),(1116,69520835506141546326319119),(1117,9150621011627119288416),(1118,10551947470165694996502),(1119,708176663915671796788658708502),(1120,1035928527730253921),(1122,8892393559568301883424),(1123,138549068783646),(1124,8338914710249687531634),(1126,1585320401054597151),(1127,13872496542763753201752),(1128,7140022266452615480466820164960288),(1129,26296202859673312393682958),(1130,11142914413086481104910),(1131,138554169442363),(1132,409860003831472150),(1133,1288072926284996630),(1134,542278793642921171429886263318),(1135,1121514519010951282),(1136,3481959),(1137,623989789920897730672067838097),(1138,614085966194455548264196816928),(1139,1058466873409683663),(1140,8634067138824910782578),(1141,136351656583200),(1142,9335038907826619105480),(1143,111834973357709642949214290),(1144,70730425516595134570651674),(1145,968390482010357899),(1146,3547423),(1147,1139534415615697111),(1148,37480722275684918531293224),(1150,1360143716006101034),(1151,7969961829223347151006),(1152,1058472920589369458),(1153,175929444204576),(1154,1139547610761887858),(1155,596757829582484924594896044208),(1156,131953878859888),(1157,13892698183),(1158,10551947470165694996494),(1159,1360145915297792014),(1161,1441288232414609440),(1162,12987070831177367224352),(1163,75264635322574959376261330),(1164,9150593988386933588118),(1165,34456378341592113233592343),(1166,1396182408629731366),(1168,139103322153074),(1169,837771247731761298),(1170,139104596893867),(1171,220455571390504),(1172,139104396075240),(1173,76171477279255118197964914),(1174,9335174030111171895410),(1175,3514721),(1177,856720400505552597449374777372),(1179,517946396431884310),(1181,9187514500331408662735),(1182,8043753311868605218931),(1183,34456525915544702910005271),(1184,1139534964968824946),(1185,4206118885624664883218),(1187,127008023109834),(1188,139103322218696),(1189,1139531116141191322),(1190,986407080079966322),(1191,3481903),(1192,508937546768842766),(1193,139102986543307),(1194,119850727104539),(1196,139103322202272),(1197,1292581477405999126),(1198,8855491060922825105507),(1199,9335174030110500823154),(1200,139103053766856),(1201,542281209981927381692559122446),(1202,1139543212648358045),(1203,3514655),(1204,1117015865104793657),(1205,71946777681972486200700469567958466566),(1206,8523413693780991590534),(1207,436892599731879950),(1208,113652604950925601607131239),(1209,986407080079843475),(1210,8671010164365583343730),(1211,856725235101792191927217176635),(1212,1139547610090455154),(1213,136349911851128),(1214,413),(1215,132506923172013),(1216,1139531665829879979),(1217,3416411),(1218,9335137995815923720368),(1219,1053962165612404779),(1220,139103322177736),(1222,118211393167502),(1223,1139547610493419634),(1224,1589797058888589326),(1225,1008927827130237128),(1226,8892393559566422835232),(1227,139104395829424),(1228,7383693401798483610300884095459404),(1229,932353985121222790),(1230,124259109585010),(1232,1121520566459342962),(1233,126454307012667),(1234,126456320720998),(1235,138554169852010),(1236,13208413754460270542886),(1237,8633787858466026315806),(1238,8634112177563386011744),(1239,157232243326993),(1240,972895731307700371),(1241,16174620839),(1242,8486340030308973068315),(1243,102260688543771),(1244,3481969),(1245,132505983885488),(1247,113812742332561),(1248,1966129),(1249,3449203),(1250,981886983817388059),(1251,9187564045425673175154),(1252,101716705247376),(1253,1035947773277192231),(1254,1035951071812124711),(1256,5050894460773731803735194545209366),(1257,1040451924875927757),(1258,29319882629919617180581894),(1259,8523377665534265466995),(1260,1121520566324584562),(1261,7707625170669437038695704552898632),(1262,76171514199764863649734771),(1263,1396172513092231190),(1264,1918659564040838266886),(1265,3947837442596651810822),(1266,544997683829006368),(1267,6862832853051513225232),(1268,1058470171944542378),(1269,9298275992726473170974),(1270,1360145915297710094),(1271,1117021357562339383),(1272,1630414672786972770),(1273,1932094823784398922),(1274,16643465271),(1275,1117021362931564587),(1276,127007485706326),(1277,311),(1278,164380478373928),(1279,579422437386274564424498511987),(1281,129207784136843),(1282,1761376),(1283,96723216208173269390852128),(1284,15200626076826045120544),(1285,1139543212648317098),(1286,1053963823470993606),(1287,9335174018015335997554),(1288,1139531116342493384),(1290,990912327095312498),(1291,3481963),(1292,3416427),(1293,121510397894811),(1294,76473745560086331094794394),(1296,132506990731465),(1297,1630433370859987042),(1298,16175136817),(1299,8671014676762847412338),(1300,104576031409769848825667615),(1301,74962256262181968127934496),(1302,972895730905047175),(1303,1058466323049865370),(1304,16107307057),(1305,1360119526280355854),(1306,127007486189710),(1307,1504246261309030431),(1309,1139547061341700301),(1310,1013428127551529110),(1311,8117553798412569755763),(1312,1657393389933256784),(1313,76473450461719648668385394),(1315,118211393175753),(1316,1121513419297931378),(1317,123709622509772),(1318,9003029041347177382002),(1319,139103321710749),(1320,136904298930380),(1321,9335174025161289031864),(1322,121510196510920),(1323,264950301456979708518854885394),(1324,972895729294139506),(1326,62565896143685233074757654),(1327,12986944727088460570656),(1330,1121515066753458290),(1331,17833685210871661313736710),(1332,7969961798984629567622),(1333,1771076599854733115406),(1335,117658348609675),(1336,29319698112917294823981070),(1338,15435489319),(1339,265738768441663502),(1340,986407080079573106),(1341,139103321694353),(1342,124259378307186),(1343,129207314800838),(1344,62127708831775),(1345,136905573990569),(1346,118211594494102),(1347,1950085029078229006),(1349,120410617782426),(1350,8560329700476840386743),(1351,27506272503542194532073478),(1352,1761313),(1353,1139543211104600221),(1354,8080646800015688802418),(1355,563003285842837578),(1356,8634067138824709456076),(1357,136905372786861),(1358,36573880323514957748928556),(1359,1135039612953886941),(1360,503678055741790088286143465109240276279323),(1361,1121514519010885746),(1362,13356005721448725102666),(1363,8855364999162297057311),(1364,1837521980254511180),(1365,136905372786864),(1367,747746613439941906456316837930),(1368,123709823836364),(1369,136904298946720),(1370,1040449725517127830),(1371,57493472040896943377563325027922133018),(1372,932353985725317264),(1373,571990864304198780211976994847),(1374,17044175241230),(1375,74961924220789191112073274),(1376,1139539913509396685),(1377,1139539913509298381),(1378,139103321718941),(1379,1085494518957400233),(1380,12987052816778052313120),(1382,1058470170803519626),(1383,463919145969901590),(1384,6125552650300996912119509047181356),(1385,1040445321497026649),(1386,1058459725509836934),(1387,58827831918618),(1388,9187537018878160076914),(1389,13893189767),(1390,8486475169637500305608),(1392,1035945575932575944),(1393,16107962424),(1394,75264635363109005894017224),(1396,139102986346675),(1398,121510330515570),(1399,136901614297260),(1403,1121523315976634537),(1404,563016481593196636),(1405,1121523315976364201),(1406,1121520564311597170),(1407,71032952232058840738758770),(1410,121510599188622),(1411,19109802627395240610011181250073182240),(1412,129758143275051),(1413,11585037213481465954335),(1414,1058472370632253645),(1415,108208048433061136637419590),(1416,1058470171944542394),(1417,12765561280205473407007),(1419,517964540790104090),(1420,9335169526511544410281),(1421,9187577556224219463794),(1425,11437373169657520209951),(1426,12617969311018801094687),(1427,76473450479738444485828722),(1428,8707921672962785788108),(1429,1121520564580032626),(1430,132503232192657),(1431,986406525491798130),(1433,98416425255046),(1436,136905372827879),(1437,10551893412126692425745),(1438,1139531115805499549),(1439,1035948325181448397),(1440,9335169526511208865992),(1441,71032915275520298536501362),(1442,8634116677871190270156),(1443,1053962173465329862),(1444,409868250168680467),(1446,123623216985036756824997898),(1447,27448549416),(1448,26297235985448724523532298),(1450,12765664862997775466522),(1453,4206335084793312657414),(1454,123709823361169),(1455,123708816728209),(1456,66499000698567076326113426),(1457,8855419042361449373723),(1458,1099002568590942322),(1459,9298280541963685781725),(1460,139104395952333),(1461,1121520016971981005),(1462,50033080918045),(1464,9150638968851158327395),(1465,517946396431958042),(1466,9187564045425673248975),(1467,534855082268526168386226962446),(1468,26599578134303431016497166),(1469,166033839439910),(1470,76473745654661373983580336),(1471,9335174030111171772494),(1473,9298240006267967611082),(1474,9298240006267967471818),(1475,1053944579600334891),(1476,136905372410025),(1477,65893320177534707198853134),(1478,7707625169460437423097580949741640),(1480,146093548989188213655050731526),(1481,11437247068317795311657),(1482,990912328437940362),(1483,129207382008015),(1486,9335038905074752634913),(1488,1139547609688015048),(1489,9335174027361318961352),(1490,1346604327673872390),(1491,1504245711217672223),(1492,33853797224876791600390188),(1494,118211594018951),(1499,1121530461929758904),(1500,25994783138088232987738118),(1502,1139534962686836850),(1503,136354476007629),(1504,37480832969660159670714408),(1505,66194370657973198062354454),(1506,1139547061005746291),(1507,4612203994514123972650),(1509,1121523315976626377),(1510,76473708756678420748140659),(1511,132506990485703),(1512,1139547610493157490),(1513,9335169526511208923336),(1514,1121511768487010418),(1516,1044962120432017577),(1519,1121520015696437393),(1520,13872496542763081728041),(1524,8043748803866770071667),(1526,61147003124512628533347499552801423432),(1527,916146359274931756155043266610),(1528,1630361895557636173),(1529,198465338834984),(1530,986406526230118514),(1531,428),(1532,8892371093253520957623),(1533,15033679905),(1535,127008761258150),(1536,138554572242993),(1537,1139534963089514610),(1539,9335137998014275797193),(1540,43432857034774),(1542,131955220398129),(1544,9187460449436949430387),(1545,139104932864033),(1546,139104932823154),(1547,1139547610023633080),(1548,1139544861915750605),(1549,1139547607271710834),(1550,1135039612953878729),(1552,1121528812595151024),(1553,120960977158219),(1555,9298167939323516395550),(1556,1139534962821079154),(1557,8338910223695174844530),(1562,181974812164168),(1563,972895730502393991),(1565,9335174026812368273522),(1566,1044962122311057576),(1567,1139544862318362829),(1568,1121523315238314134),(1569,1121523866068074712),(1570,132506923630797),(1571,12618090908207934595091),(1572,1085496717980852429),(1574,136903762043084),(1575,1121523315976560841),(1576,8560329705974532849870),(1577,76171514199764863985188979),(1580,139103993299117),(1582,931005871798895159290219675704),(1583,1139547610493149365),(1584,139104932823221),(1585,409860003831472142),(1586,1612416766616059942),(1587,108208048433055081739894822),(1589,136904298438801),(1591,9335174016363585175666),(1593,1017933924591100018),(1595,9335174030107010637969),(1596,9150666047630171045977),(1597,130306826453197),(1599,1008925627905630408),(1600,123159866687693),(1601,139104932954226),(1603,9335174029561080242357),(1604,76473745654662473360932978),(1605,9187564043223428407410),(1606,1139528917520367730),(1607,15032655903),(1608,1085497818096500936),(1610,1035947225669820618),(1611,1058466323519627468),(1612,9335038907277064642675),(1615,9335174029561080512725),(1618,175937967030304),(1619,1139547611365736648),(1623,139103993299149),(1624,1067473522573025395),(1625,68312278770055771986509938),(1626,32340684329751772506767375),(1627,12987052816778924843040),(1628,129207784562827),(1629,127007486197961),(1630,1139531116678127770),(1632,13208413748962376736809),(1636,13892698187),(1637,1612416773058781282),(1638,932355637140144266),(1639,990912328974811250),(1640,1139547610694393970),(1641,1139547610090717298),(1642,129206509101195),(1643,1058473471284396146),(1645,981904029939548275),(1646,129206509478030),(1647,1135039612953886923),(1649,129206509478086),(1650,113812943544455),(1651,9298280541963685626060),(1652,1540348726211133462),(1654,1139543212648243404),(1655,8154442783509445722226),(1656,1053962174002225353),(1657,75264155639667351533183090),(1658,8302021240799134081227),(1661,139102986346610),(1662,113812742324363),(1663,886441239347285044121161228386),(1664,544759813907237043329574289551),(1665,94909974516707936260407322),(1667,1139547609419292786),(1669,10994750418568285085706),(1670,9150666051479267909830),(1672,100067437764751),(1673,1121530463137489065),(1674,130306021105862),(1675,8080281956762583310425),(1677,4464621025927757226016),(1678,113812943519879),(1681,1017931725836279922),(1682,1098998718152204402),(1683,626464158805286995980201558130),(1684,1085496717980688557),(1685,9335137988668561154249),(1686,1139547609419415733),(1687,11878727712),(1688,139104932864160),(1689,213309215637544),(1690,1085495068377948360),(1691,139104395944141),(1693,9335174030110165246157),(1694,1139544862251368625),(1695,139102516387954),(1696,2147737617),(1699,76473745564587181741637746),(1700,131951059468320),(1701,118211392684167),(1702,7626810007714714941075601494573086),(1703,1823996883291488266),(1704,886435798775119776134854410298),(1705,1842004685268148230),(1706,26038665265),(1707,1824007878944710662),(1708,238046415151121),(1709,544988887064903712),(1710,13429788193594314203180),(1711,27112407089),(1712,71032915262005098922950770),(1713,213309215678519),(1714,109412029908202684592807978),(1715,13872514559911175979064),(1716,32039412254177976394047494),(1717,120960977551507),(1718,8855473096552094556231),(1719,136351656050720),(1722,128107668996300),(1724,70730646877534465519370282),(1725,69521277926230652866912298),(1726,10551947455322220896270),(1727,819742001720664094),(1730,118211392708743),(1731,1139531116342476954),(1734,309520375144662246738926862376),(1735,32946549349753918840963082),(1736,9150593986729276547159),(1739,9187564044872695849074),(1740,70730646787462470421659686),(1741,1058470170803470504),(1742,1360215734286155790),(1743,896339319089276680710371368990),(1744,8634067138824708964486),(1745,1040455772025569414),(1746,63227422007349),(1747,8523413693780588937350),(1748,990463861641951598581708652594),(1752,3800263490556664102922),(1753,1612398074918617126),(1754,1040449725651321031),(1755,9335151502766045298844),(1758,1040455773166624950),(1759,517972784979566618),(1760,11437499272096421175334),(1761,127008023109774),(1764,128107534688406),(1765,1179697),(1767,1040450275608436886),(1769,76472638732920062094139546),(1770,1823999082314743823),(1772,139102919499930),(1773,1121528813870399654),(1774,8043748803868984664179),(1777,1040450824827379878),(1779,1657386792527863825),(1780,1049465171377447046),(1781,623994324019996184319509495980),(1782,1035947225669755014),(1783,1085496717980836020),(1784,136905372827849),(1785,1121528812863561910),(1786,8670960626971792859293),(1787,129207784546474),(1788,113260302041103),(1789,168777115385871),(1790,8043708259925788049435),(1791,1657391190910009447),(1792,138554572750960),(1793,7600896314770914394139),(1795,8264843959344266731547),(1796,563003285842821152),(1799,118211393167499),(1800,1657386792527921249),(1801,164378196393990),(1802,1116992773749678110),(1803,1035927979517337616),(1804,1139547611097047154),(1805,321),(1807,995415378779332754),(1808,1139539913509134509),(1809,8486322015906839584791),(1810,8265123232005697019962),(1812,113262181187662),(1814,1117024661197946937),(1815,7261399777570449922909246882938918),(1816,8634112154473641828406),(1817,1135028616763613340),(1819,7969961829223346978962),(1820,1080966169043075104),(1822,13577348635934797389872),(1823,9150666024536668110878),(1824,1085494518957547689),(1826,179773641162792),(1827,139104396075228),(1829,139104932954293),(1830,139104597450987),(1831,12765628834750780792858),(1833,9187460452737296728210),(1834,1139544861982810317),(1835,1121523864994152632),(1838,1008919576832638991),(1841,9335174025712856998109),(1843,129207314800782),(1846,995413179554685074),(1847,1080977170870697999),(1848,136354475982937),(1850,8597218685024632193230),(1853,12618036865563303231567),(1856,927841589400092687),(1857,3099395317539383951375),(1859,100954604024655382099796042),(1860,13208337187767973437495),(1863,119856431841329),(1865,9298276032309361516649),(1867,1062978719843827884),(1868,1121523865665241272),(1870,8855274878243026100282),(1871,9298240006267967209642),(1873,13355924648408021327914),(1877,9187537015030876397771),(1879,136347831410803),(1880,136904298954956),(1881,9150404784419448447030),(1887,1044962121572728967),(1888,1139547609755197624),(1890,120410617364555),(1891,8486430102296889712670),(1892,11437499272096421175318),(1895,1523837),(1896,12322906976431257542670),(1901,8634112156672665083962),(1902,1035941176207327271),(1905,9187564043226314096808),(1909,8265123242997524987979),(1910,113260167282747),(1911,9150620967646654177296),(1912,8043618185727237677083),(1914,27505239328229385457360910),(1916,1117019163639873575),(1920,11437373169657520111647),(1921,91275818058482943380307974),(1923,11437373171306787553299),(1925,9298280541962477576307),(1926,14316033520725496619046),(1927,1008919572671356943),(1929,1630361895557537869),(1932,11142315362309506523184),(1935,1824026575072108616),(1936,91284894117785883143143462),(1937,1139543212648259801),(1938,15053083657681976754216),(1939,26901661988254890229579782),(1940,129207314800655),(1941,13893156879),(1942,127007485730951),(1946,129207314800775),(1948,1751932692720738310),(1949,1121530463808970936),(1951,1085496717511073962),(1954,1751930493697449994),(1962,13872496542763753201720),(1963,108203325485551235583762487),(1966,891425031574052344718489354278),(1968,1085491220086915232),(1970,767614100285683726121861111835),(1971,16624648679264642234662918),(1972,2029376059480547147786),(1973,17833574498879822037737478),(1975,136904298823840),(1976,136904298463389),(1977,104576326557677776622018591),(1978,61479310120983581885907971940762877992),(1980,8195009592078595304595239553302568),(1981,222653185146895),(1983,950361788171845811),(1985,139104396075184),(1986,123709823377553),(1987,23878461900915643932540943),(1988,132505983983792),(1989,1918659564041710747663),(1990,1080950781652107279),(1992,10604380193),(1994,139104060121269),(1996,307045703770685282121968681004),(1999,8670987641972487307402),(2002,13429788193594314154028),(2003,132506654941360),(2005,15053101672080754696236),(2006,4125806661722910735585412702219999988033052682),(2009,7261399777570449922909246547361830),(2011,123709756252305),(2012,10551947481162623221791),(2013,234214120738668559),(2016,138553499009120),(2017,1116992773615460380),(2018,1441218404903288849),(2019,27504981055796855435386886),(2025,13208332681419566997559),(2028,9187577550176570228920),(2029,136905372278929),(2030,16644489273),(2031,117659959279639),(2032,85765866643483),(2035,9335110971468507898056),(2037,16174678121),(2041,200662080110598),(2046,32038674240282247750041606),(2048,1121528813870317752),(2050,12027736552154121953286),(2051,1139547611097522381),(2053,563003285976973352),(2060,2029376062228789387274),(2063,132506654679185),(2064,7018293135022669957784852675117087),(2067,13872496536165609562167),(2069,1117005969499996217),(2070,139104060399773),(2072,111829881506892948957519927),(2074,1824007880823758854),(2076,113813011087375),(2079,67706339863981644793864328),(2082,13208386729564038815799),(2083,1121528812863414441),(2086,2064443),(2088,1080992565912535083),(2089,708177872841491411418101317646),(2090,927843788423381007),(2091,9663946783),(2092,9335174031759701098680),(2098,1139547609419407541),(2099,13824679951),(2102,131947905556559),(2103,131955220553809),(2107,9335137998015013798060),(2110,9298140900131283918875),(2111,2064570),(2112,1135035761441079339),(2120,1040455771018895529),(2122,896339318646771018263444283420),(2125,136904298455197),(2129,76171182131347190535807123),(2132,102265051390010),(2133,129206508986507),(2138,10604478497),(2139,1139531116342124698),(2142,11544100917),(2144,9335169515515353694236),(2146,11289920815906983141394),(2147,8855419053355559501905),(2149,708169410360627974136431861792),(2151,136349911810107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536742 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121c19b8ab91bc5 0xa040b144a59f6e 0x2c30080d10206 0x343415d82b500d6) (w 0xcdc6f18a351e5a 0xc74317819701b2 0x129409c83810cde 0x134428f89591242)) (q (w 0x5540a6800f0072 0x85400080f100e2 0xba48408aae80e3 0x240c14587f705da) (w 0x1c1c3758e01047a 0xa6c29d897d049a 0xb6c0388215005e 0x55418380390002))) (q (q (w 0x12fc67a8cce8003 0x408442a403987f2 0x21fa038c853109e 0x25dc44740d191e2) (w 0x19f477640d99106 0x21fc7758b5481e3 0x2d240068ff28273 0xdcc14b80991332)) (q (w 0x216441d8edb14be 0x214c427885f10aa 0x2fdc4b3897d0eba 0x220c7dc886a829b) (w 0x19ba10acbf712ce 0x1c61b8435012e 0x219a04bc45d02d2 0xfc404b887f1452)))) (q (q (q (w 0x25e5fb875308ba 0x160c2d38d7b1af1 0x1c66d8a8503ea 0x1f40f8416982d2) (w 0x318c7518b490b1e 0x3bac43380d117e2 0x5a44d6887f0a36 0x8543e680db012e)) (q (w 0x2fdc4b385d70cc6 0x364204bc5370a86 0x259c0aa8345117a 0xd3c4ea40d197ee) (w 0x1d14631810100ea 0x40628e887b17ee 0x404440845510c9 0x1d4c4b38155086e))) (q (q (w 0x34406f80e517ee 0x4e2068c0010ff6 0x1d4c10a80d10a36 0x14dc2a187fb17ee) (w 0xdc50c80970002 0x3bc421340978002 0x25c4208843107a 0xdc3a98a19029a)) (q (w 0x429b854317ee 0x1df204bc5d70cc6 0x3b2068c0010a6e 0x302433e814b0166) (w 0x264361800d0882 0x216441d88571db6 0x554427885f10aa 0x7d432289ec8203))))) (q (q (q (q (w 0x206c41082350472 0x26d4084896f14ee 0x40aa867d0102 0x934375897d0f6e) (w 0x55470180f08273 0x19f409c8e0681e3 0x4068810101e2 0x1a3c6d28d548273)) (q (w 0x12ac1b58ba70032 0x40c089810f14ee 0x1cc4604867d0102 0x23bc31b414d97ee) (w 0x21ac43481f50a56 0xfc427989c3029a 0x40409c84dd1532 0x404b8d3701a2))) (q (q (w 0x40670d8140812f 0x2ac40a413990be 0xedc37482eb1dda 0x1c65fb875300e2) (w 0x3304263820d0e05 0x3b6c26286a91aca 0x217c42c873f10ae 0x1ddc14d8853109e)) (q (w 0x401b8a1909e6 0x109a038c071027e 0x2ae5fb8753022e 0x3220a6c1f910c9) (w 0x2ac44088830102 0x1c40a690cb0536 0x5545fb89670536 0x130433940718002)))) (q (q (q (w 0xbd40cf869f0e32 0x185c14385fa8157 0x11c405580c985fe 0x2b240f18cc10426) (w 0x1cfc42b8edb0d52 0x198c427885f10aa 0x1ddc4be875d0536 0x27820a6c4f31386)) (q (w 0x6bc0db837701ba 0x14ac1f582e705d2 0x206440d8fc3123a 0x13cc350829b0dd2) (w 0x17f20b4c2eb04c6 0x270c54c83f10f36 0x5a440941af89e6 0x98c17581af09ba))) (q (q (w 0x28640388d37029a 0x404b80d1006e 0x28ec1cd40718cc6 0x1f746c28ce515c2) (w 0x217c04c80051a82 0x38940858810812f 0x322085c85310aa 0x11c4239810b027e)) (q (w 0x3304119821301a6 0x25c41d873f0d52 0x216442a80710cc6 0x1ddc42f8edb10ae) (w 0x406884f31386 0x2b845118582812f 0x35043ee8d8519ca 0x32642c885f0132)))))) (q (q (q (q (q (w 0xdac085ca4711d9 0x21442f685a70b1e 0x1cfc35481e30466 0x25c69b80c91076) (w 0x216476d80371432 0x1c4000885f10aa 0x2d240f8409781a2 0x318c00883690b1e)) (q (w 0x286466480c991b2 0x53601b875500d6 0x229408b8c630a56 0x175c0008889113e) (w 0x34745a0834c82d3 0x3a3c53b41af800a 0x6bc0358089121a 0x5a404c8bf712ce))) (q (q (w 0x34403886630002 0xea406441af812e 0x2864664858f1626 0x318c01b875300d6) (w 0x26b443f888f17ee 0x5345c540c98bae 0x210477888471c62 0x40aa80c9035e)) (q (w 0x34403885d70cc6 0x98c58540c9812e 0x117a0a6c24d0d4e 0x22045f7852b0c86) (w 0x1fec2328803029a 0x8cc06d80e701a6 0x1aa41f587771386 0x5a4162826309e6)))) (q (q (q (w 0x34403886630002 0x223a0b4c0970192 0x3240b4851b1b7e 0xda2064c09701a2) (w 0x12aa0b4c8a513ee 0x6be08181092182 0x1c9c18f8131039d 0x1a3c34a83d50ef6)) (q (w 0x39406f806b0086 0x1fec0d7850d02c6 0xee42eb836b0216 0x1ddc5fb89670916) (w 0x2294295816909e6 0x4c669b8001113e 0x110404c800d01d9 0xf4c03581430fea))) (q (q (w 0x44c0878cbd1ba6 0x5a65fb89670206 0x203a0dbcd4b0131 0x163c2d382eb205a) (w 0x58c03581b71c62 0x5a65fb896702d2 0x7c634b833d0b25 0x39406f82e91782)) (q (w 0x78c19282c90596 0x356c2368cb7074a 0x175c33181690ff6 0x5a6401897d0eba) (w 0x1fec65b84af1729 0x34dc0b4836b0216 0x5a64be875d001e 0x169c085836b03e1))))) (q (q (q (q (w 0x17b440180dd0ff6 0xfac59180170392 0x247411982e705d2 0x5a413186a9058a) (w 0x13cc01b86a11432 0x3240988d370002 0x1c603880d1012e 0x40c0848aa1102d)) (q (w 0x1c603887fe812f 0x31742388617096d 0x20ec39f88e50d52 0x25f43db88c10193) (w 0x217c42a885b10a6 0x42e03886630002 0x5546fe89e516c5 0x4c433e86cc8263))) (q (q (w 0x219a098c07107ea 0x259c0aa81312196 0x37c341413197ee 0x1a3c6b1890282d3) (w 0x212c5b980dd0082 0x45c6318011113a 0x55444488ab117e 0x2fdc4b3897d0e0e)) (q (w 0x3dcc17584c883e3 0x2b6c1f4861506d6 0xe943ce881f119e 0x1fec6ad846d196e) (w 0x1edc3ae80991bba 0xee45fb875312fa 0xb9c1748f9883f3 0x21243aa81e71bfe)))) (q (q (q (w 0x1e6442288411de2 0x58a109c00112fa 0x5c0e48f6b044e 0x24741f582e705d2) (w 0x84c13186a9058a 0x2fdc4b381f103f2 0x7c600084f30d42 0x3dcc06f83a11ad1)) (q (w 0xaf20fcc011162e 0xafc2d386390526 0x79c6ff81a908f6 0x1e64052831f1352) (w 0x1ac279877712fa 0x36c0fc87fb0bb2 0x22344488c6311b2 0x7c443f851b112a))) (q (q (w 0x2fdc3a981310772 0x161c03886630002 0x2c441fa410b8216 0x43c07641318a6e) (w 0x34604867d0226 0x1104436829b0132 0x2b242388bec83e3 0x84e1ef86890066)) (q (w 0x42c09885011009 0x4c600087f700e2 0x1f2210ac5371621 0xfc41b5878b02ba) (w 0x205c26e90b70956 0xa4e19381030212 0xad609880710b6d 0xbac40b84dd172d))))))) (q (q (q (q (q (q (w 0x42c0988855056a 0x4038889c8217 0x216c06488528263 0x3264be87b710be) (w 0x2224452814d1095 0x1d425884f6829b 0x236409281e71616 0x211c42288411716)) (q (w 0x201412686a702aa 0x4c433180c9029a 0x1d8403880010216 0x4c4064814d100a) (w 0x4038810b0cc6 0xb9c1338db08193 0x37fc58580750b5a 0x22344488c63027a))) (q (q (w 0x21fc4478855112a 0x1ddc4be87990192 0x42c12686a709e6 0x1fea064c00100e2) (w 0x226c0f88c7908aa 0x14041fa8a2b10da 0x1c40008a2b07ea 0x200c295845e8263)) (q (w 0x17743fd80db08ca 0x1c40988200829b 0x2b4444c41318002 0xad6000889c83e3) (w 0x90c1478e45065d 0x346c62e84730036 0x1e3409e8cc10d52 0x3b6c41d873f11ca)))) (q (q (q (w 0x217c42c885b10ae 0x13cc3bb897d0f6e 0x13743cd85fa8037 0x212c374852b04c6) (w 0x13cc4e1889f114a 0x226c3b088448487 0xb9c03a8d8e851f 0x37fc15dc1ad06d2)) (q (w 0x38c409e8b87013e 0x25f41dc8799108e 0x42798777051e 0x346c0a683ea857b) (w 0x156c15e8263058a 0x6c121828f100a 0x1ddc09883b9056a 0x1c408584f31386))) (q (q (w 0x6e064848b0002 0x1e646ff81f50575 0x58c17c83b912fa 0x22344488097027a) (w 0x26b44478855112a 0x2864064848b0036 0xdc4b387771386 0x1c40858bf709e6)) (q (w 0x11c45c6401b8002 0x12d470487971592 0x2184429884f0c26 0x25f43e0875d10be) (w 0x25e176888a80e3 0x175c03880bf0b96 0x21547dc886680e3 0x2fdc4b380c990fe))))) (q (q (q (q (w 0x1a42038c01b00e2 0x40c05984a904d2 0x2b3424e8c090cfa 0xa6c04c800501ee) (w 0x2f845a740f78a6e 0xbdc37980f70e7e 0x213c361861306c2 0x55442f886110ae)) (q (w 0x270c4be87b70eba 0x4134000801b09e6 0x161c03887590036 0x6c7e080010a6e) (w 0x11c42398b8c80e3 0x1f0425a8e090f2e 0x85442940f792fa 0x161c430861301ee))) (q (q (w 0x1045c982f081ef 0x213468182e705d2 0x1ac3fd81b700ca 0x41f482988d90d4a) (w 0x2fdc4b381551116 0x93435384f30d42 0x3dc58882ed00cb 0x3f04000853703c2)) (q (w 0x1c603885d70036 0x192a07bc01b1015 0x1f042388473090a 0x25f433c87990f6e) (w 0x218442b855b0c26 0x192085c85f10b6 0x1e6410988731622 0x22c4456897d0eba)))) (q (q (q (w 0x42c2c385371142 0x1c4000810b05da 0x3c00540658036 0x1ffa038d0a31e6a) (w 0x9041f7406580ca 0x17ac57c861f0b5e 0x1bb439c8f1f06c2 0x4c637786f10de6)) (q (w 0x11c454e8f130c3d 0x60432582fb2016 0x9a414d82c51982 0x14442fd80bd0262) (w 0x1ddc4e18a1905ee 0xdc2eb892f0f6e 0x2fdc302897d09e6 0x215c76d810b0c26))) (q (q (w 0x42e42f885910c2 0x3da098cdb10ad1 0x6c032810b05da 0x6e00d8fc10002) (w 0xb542c88fa506d1 0x1a7c3ca87b30852 0x13cc4e182e705d2 0x74c0e482fc80cb)) (q (w 0x3de295874300ca 0x14340b18dd506d1 0x10a413382d705aa 0xba434f819f0f66) (w 0x270c5fb896705ce 0x11941ca410b89e6 0x346068880a827b 0x1fe43ea81950d75)))))) (q (q (q (q (q (w 0x29dc040806f0fe2 0x536175801b0612 0x1a7c32b8fab06d1 0x20640c0c52b03ea) (w 0x6043f241959036 0x6542738b5d0fce 0x5343a1823b0472 0x6c17582e705d2)) (q (w 0xdc50c80d10bae 0x34640587f70002 0x17940a6c217074d 0xb2416583091c7a) (w 0x201440081818ab6 0x3d5440241c98b0e 0x1fc4273866f0c22 0xbac4be87b71002))) (q (q (w 0x20244be87990392 0x1fdc00d800101a2 0x19d43da828c8393 0x67c27385a70b56) (w 0x20043f88e3d0ff6 0xc2440188050052 0xbac4be87990596 0x2422109c2e905ce)) (q (w 0x29ec3f242159206 0x90420787aa8483 0x85427388050492 0x724109897d0e0e) (w 0x344404801b0fee 0x177a00dc80b0002 0x3b3c00d40d18b56 0x357423887928037)))) (q (q (q (w 0x187c43d8f1306aa 0x5841aa8b8c8393 0x2c64593421384a2 0x19c44b8866e842b) (w 0x161c0c081e68483 0x1fda121c97d0f32 0x15f45e9424992aa 0x69c6a087ed051b)) (q (w 0xad626e8cfb0d16 0xaee17382e90105 0x21c41c689f7047a 0x1cc41b5810f116a) (w 0x29ec12a42bd97ee 0xad445582bd112a 0x42dc103840d0ff6 0x22c40d7882109ba))) (q (q (w 0x6be0848103113e 0x81c0ae83f119d1 0xb2425784db0952 0x3468b81e302c2) (w 0x25f43ae81030132 0x1bac5fb874512ce 0x50429a4255849a 0x34ca15ac7f5018e)) (q (w 0x39416482cb1e72 0x1fec2368bc303c6 0x1c1c0818255056a 0x42dc40b425592fa) (w 0x134410242bd89fe 0x350414687e2840b 0x35043ea428d834e 0x1a2c1468b5d05b7))))) (q (q (q (q (w 0x103410287f119f6 0x6c0008255057a 0x6bc40581090206 0x400d82490fee) (w 0x119454a881284ab 0x12bc40e887b0066 0x104c10390b71b0e 0x136a103c97d0eba)) (q (w 0x132421784eb0592 0x12a41f88145069e 0x12bc1d2815d01ca 0x11b46ad8cb71786) (w 0x42424582070ff6 0x1d144b3897d0eba 0x6bc12686eb17ee 0x6c12481030fee))) (q (q (w 0xaea0d7c2550002 0xe34447823d03ea 0x2244446829310ce 0x42410284ab021e) (w 0x29ec16d42058206 0x1fec0008fe1040a 0x42415e801b0826 0x9243fb81af0206)) (q (w 0xc720d7c80b04aa 0x250439a4205931a 0x2d409842078a6a 0x2b5c03a82e705d2) (w 0x21a4435816303ea 0x2fdc286867d12ce 0x2c707831c8263 0x33b452c8a2d056e)))) (q (q (q (w 0x160a12ac207071e 0x16f449483d306be 0x37a412c428d80d6 0x28ec1e8839b000a) (w 0x14d461487d5062a 0x58c1c2806b051a 0xefc12a8bf712ce 0x16000801b0df2)) (q (w 0x19f4481818110d1 0x1e6438381551cde 0xa040b1825592fa 0x119434342598b0e) (w 0x96400081308503 0x1fdc40480050002 0x165c33a4131835e 0xc741f8862d0c12))) (q (q (w 0xf4c18f8339028a 0x32dc2578b0d15b6 0x1d740db87fb08da 0x2645fb874512fa) (w 0x58c03581b6828b 0x228a0dbcbf712ce 0x95c56b81290f06 0x1fec61580df08da)) (q (w 0x1c0a28535036e 0x1ac286829b0132 0x4c45fb896702c6 0x6c3fb8809000a) (w 0x223204cc1af0002 0x142c28f41298486 0x2014094894907a2 0x29603580a5066a)))))))) (q (q (q (q (q (q (q (w 0xc744848b5f1f19 0x246a094c891147a 0x2b5c17382e90596 0x51614d888f03ce) (w 0xb9c174824103e1 0x28f44a481e7047a 0x14d44a08129028a 0x1edc3cc829b014a)) (q (w 0x36c12686eb12fa 0xba41658f8a814b 0x2014094c1e705ce 0x26405287fb01be) (w 0x2fdc286896702c6 0x1400d800102aa 0x4c40d787f71012 0x29647588048133))) (q (q (w 0x202c0d780050132 0x150c0a98928800b 0x4c60cd800a8133 0x5162de8c070b05) (w 0x31cc00784130261 0x2b5c37890c482a7 0x6de452819b9ef6 0x2c3168d1d17a5)) (q (w 0x33345e942418c12 0x1ac1e98241081a 0x31cc5fb896702c6 0xefc00783230a6a) (w 0x161c12a88088487 0x9565fb896702c6 0x9541cc8c7b0ce1 0x2a14508805912c2)))) (q (q (q (w 0x143406d8bf50826 0xac50880590262 0x36c2098bf5150a 0x259c0b1806b0a1a) (w 0x34438d405997ee 0x1a74237846907b2 0x22ec447803b0bea 0x2c4338891111a)) (q (w 0x103c73d40d18a6a 0xfc43fc81319002 0x227406884d11b42 0x39ba068c53518e6) (w 0x96668b87110f06 0x2d842fa8b5f0fd1 0x20041f884451532 0x14d40aa8b3b0262))) (q (q (w 0x96478787f909a2 0x14d4639880901a2 0x25f43db879904aa 0x259c0b180110e8a) (w 0x1643fd80df17ee 0x34628681550486 0x228a098c29b036d 0x3ca409881290336)) (q (w 0x1643fd80df01a2 0x2fdc286896702c6 0x1fdc405829b0486 0x140d7801b0002) (w 0x165c21c812080b3 0x25845088b61070e 0x29e4542802b0a6a 0x3f7c20980c717ea))))) (q (q (q (q (w 0x36c00d800502aa 0x2fdc4b3816300d6 0x6bc00080590a1a 0x37ec0b140059016) (w 0x3b3c002401b84d6 0x1e5c23280a6800b 0x357c2f5402b896a 0xbdc03a8f7b0d1e)) (q (w 0x346209814480b3 0x2002090cc8f0009 0xe7458b41298002 0x9243fe8a910ff6) (w 0x2a3a098c121000a 0x1f403b8acf08de 0x1fec22787c902b6 0x393c1b985171522))) (q (q (w 0x1de54887fb064e 0x56c072826f0a0d 0x1cc403b8acf06ea 0x13cc3bb8bf70ea6) (w 0x1de54887fb07fa 0xdac03b8c950ff1 0x12bc232812702ce 0x5ec82b8b5d0a4e)) (q (w 0x2fdc3a98155216a 0x5ec56240779522 0x20244db8076824f 0x1409881210252) (w 0x42d203bc7fd0002 0x11942dd4127824e 0x55c25483f1089a 0x2a443fd817b0206)))) (q (q (q (w 0x19a4090412989a6 0x1603b800502aa 0x1db203bc9c92001 0x225c43987ef20fa) (w 0x1b1c767907c8243 0x4c6002856f1252 0x2a6c0b780771555 0x2aac4d9824e80ef)) (q (w 0x14e46ed81579536 0x3b8a0adc0050262 0x2a6c80f81a718be 0x204166419b8ade) (w 0xbb442941af90e6 0x6dc3338630836f 0x119479d8611035e 0x169c1c48c430562))) (q (q (w 0x153c18f8ddb1672 0x14e40ad819b0ade 0x349a098c0050262 0x55c0ef835d1a6a) (w 0x263c54d8aab200e 0x1a120abc56f17a2 0x180c250415b8dc6 0x11947678120835f)) (q (w 0x4c4002815702b6 0x69c64583068243 0x4c40aa8a9b203e 0x41bc090c121000a) (w 0x143c1bd4131940a 0x259c553872d1f72 0x1fec29d90c717ee 0x4c45fb89670192)))))) (q (q (q (q (q (w 0xacc32e40c98242 0xc7c49e84610c66 0x3ee435f872f078e 0x1fe43fe80810fee) (w 0x2d8c7378a708263 0x419c543415782aa 0x23343b48157047a 0x170c584415788ca)) (q (w 0x18c247823d1dea 0x146c4488e5d189a 0x55c42a886710fe 0x1a0a031c1550262) (w 0x28dc4328dfd0df6 0x55428e8447088a 0x1f3406f80e50e62 0x16dc3fd8bf712ce))) (q (q (w 0x32437c853b00c6 0x3802031c0050242 0xc42064c6b707be 0x2040424131848e) (w 0x13c2042c885115a 0x190411e8fb90d72 0x1fdc04287fd0a76 0x2167e080c90d6e)) (q (w 0x214c0abce0910c1 0x140318084836f 0x3a7442740638242 0x77e2578c14810b) (w 0xe443fd82438e5a 0x9263ff87fd0fee 0x130a12ac67d10e5 0x214a0abc157022e)))) (q (q (q (w 0x3f040648157012e 0x1409080630492 0x25e161813080c7 0x2e9a03ec07d0625) (w 0x26643c7868f0656 0x1cc450c8a5f052e 0xdc5a4875d12ce 0x21644be8bf706e6)) (q (w 0x32642b884f1db6 0x286407b81cb00c9 0x13cc01b852b0eee 0x14320886910d6) (w 0x198c2a180c90b96 0x2a5a032c5370bae 0x1fec1de8add07e2 0x1d14704821d08a2))) (q (q (w 0x3263cb846517ee 0xd24211800d06d9 0x2b742308b770796 0x1fec07287be801b) (w 0x32406d815d001a 0x11942818f0b0222 0x1e5c4b3875307b6 0x213c25a8bf71c12)) (q (w 0x952006c85710c2 0x34176800d022e 0x2162006c00500ca 0x13cc1b987770132) (w 0x213c82a83270f92 0x1fec121815510ae 0x17340d340658722 0x169c59685ec8133))))) (q (q (q (q (w 0x11944ed87dd14ca 0x6143e083d707b6 0x12d44be8e090f2e 0x1943208861109e) (w 0xbb4032880a8193 0x14031800d0192 0x172c553400d8ffa 0x2212031c00d0ff2)) (q (w 0x3403188651502 0x16f4482400d8ffe 0x3600686f880c7 0x1da032c1bf1d7d) (w 0x344c0d340778336 0x32664586271c32 0x1da088ca870f41 0x1de2b789290a72))) (q (q (w 0x1fdc04083b114ed 0x401c6264117800a 0x2fa090c0bf0ca6 0x1408b812100ee) (w 0x31640d340778fee 0x170c72a4117a0ca 0x258408b8c4d0ca2 0x12aa08bc5750aee)) (q (w 0x4442f241219706 0x4461ef8081047a 0x30d2098c559100a 0xd441d0837f0856) (w 0x28dc1e288cd04a2 0x2c39987690076 0x8f44b18415150e 0x19483688050102)))) (q (q (q (w 0x161c03b848b0262 0x1dc4024131801a 0x153a088c5590222 0x2a1c3998a37063e) (w 0x20440283df047a 0x1dc09881110a72 0x30c1238f748223 0xbb417382e905ae)) (q (w 0x14ec3208587100a 0x270c4be80770fee 0x30e002867d09e6 0x1a2404684471811) (w 0x122c331880507be 0x354c3ab408d8ff6 0x22b4054804901ca 0xdbc1d485928153))) (q (q (w 0xbb416c84c9114e 0x1a24019846708d6 0x1d74245808d0152 0x1fec33e810912fa) (w 0x44401b8a190186 0xce03b87f7001a 0x2bbc2e18a5317b1 0x12ac62c876b034e)) (q (w 0x35aa046cc5f0726 0x366a054c9731d56 0x2c1c9808d15f6 0x45c0328c5f0152) (w 0x258423f8a8c80cb 0x19605f811700ca 0x2e842e885cf0ce1 0x2f2c29c8afb12c2))))))) (q (q (q (q (q (q (w 0x19603280bf0a72 0x27fc62c859703f9 0x19c451f86351962 0x21cc26e84d50cde) (w 0xcc03282ed1dda 0x1fdc006800500ee 0x19663d8b388067 0xbcc2098bf90316)) (q (w 0x33ca03bc0050826 0xb845ff831d081a 0xe4c480800b037e 0x31cc57e8d9b070e) (w 0x56a046c53315f6 0x2d9c474831d1902 0x32460e808d0192 0x27c402408d811a))) (q (q (w 0x1dc002808d0102 0x3bb203bc00d0066 0x1dc05f8c1509ba 0x3400287f70066) (w 0x41dc10c8f828067 0xb9c0ca40779416 0xbac50c8239046a 0x175c26e803714ee)) (q (w 0x23629b80770cc6 0xdac5d3801901d9 0x44c08784ab0153 0x19f460487310206) (w 0xa6c220808d17ee 0x21ea046c0810fee 0x3b625780c39552 0x1f2444c81b913d9)))) (q (q (q (w 0x1b4c07684ab06d6 0x39411c8b4d0d26 0x1bac0818113021e 0x302453b896f12ce) (w 0x1fec5fb824d0cfa 0xa6c0408077011a 0x2b72046c7f70a6e 0x3c2a084c40708f2)) (q (w 0xa6c054411188fe 0x26ec255810f0226 0x29dc39881030466 0x2045fb867d1812) (w 0x11040888109063a 0xcc04687f7000a 0x1d5c45040a9801a 0x4c661187c8822f))) (q (q (w 0x30e0618117095e 0x25bc0818113169a 0x1d744b380810cfa 0x2a43fd897d17ee) (w 0xcc00687f7011a 0x2a626e89a2811b 0x1fe404686a30fed 0x189c5078270811b)) (q (w 0xbcc82681178826 0x19ba0aac7f70826 0x4c2054c6270152 0x30c4b780a901da) (w 0x1d7408180e51aa6 0x25f433e8c0912de 0x2043fb81550ff6 0x340468033000a))))) (q (q (q (q (w 0x189c50782088153 0x1435b80c38826 0x69c167857e81cb 0x14d40788afd18ee) (w 0x2fc002884f125a 0x3944278d410fbe 0xcc054800d011a 0xafc60d8eec801b)) (q (w 0x21b4427800503ce 0x2a4427800d017e 0x3637c87ff011a 0xce4be87990bc5) (w 0x36c0d483f113a1 0xcec620855508b6 0x135418e408d8aea 0x2fe5608bcb0153))) (q (q (w 0x27c089807b0ee9 0x25f438380971b7e 0x3b67868dc081cb 0x3c62098b6b01e5) (w 0x117423084071b69 0x4c60de81a681e7 0x5562b88e41144d 0x314c64b89dd11cd)) (q (w 0xe341ad8cbb0f52 0x616232852682af 0x28ca0cac6110fd5 0x3cb4005419b82b2) (w 0x55629981548373 0x14cc08d87590639 0x17b468a8b46837f 0x8261f289da83fb)))) (q (q (q (w 0x8666048edd0551 0x6a121c1b31b65 0x14344b380b5050e 0x324200dcbf715ae) (w 0x3745dc42478af2 0x97a124c0e701c6 0x1ec2014251978e 0x13cc35084510552)) (q (w 0x96c52b825084ab 0xaa46cc855f04ca 0x20ec42b81b31aa2 0x13cc3bb86a110b2) (w 0xaa413682a684a3 0x96601f81b300f6 0x1d2c022820d1ff9 0x374071815d0dce))) (q (q (w 0x4ec12c814284d7 0x213a12cc8f50dfe 0x87642b8853043a 0x2182136c46507b9) (w 0x21544298abf0f2e 0x9c61fd8a9684df 0xa3642988d110c1 0x29fa149c5670015)) (q (w 0x7160e285bd179e 0x9746d2849305b9 0x1d3212ec24d0d4e 0x1e5c54b80e901c2) (w 0x6dc430821d07b6 0xfec5fb8745109e 0x4cc1c984fa843b 0x5ac3c542978012)))))) (q (q (q (q (q (w 0x7cc7838b5b01d2 0x161c0d983271fa6 0x13cc3bb824d0dfe 0xdac5108a108563) (w 0x14d432b83690b4e 0x7d406384130a52 0x1012159c0371432 0xfe440042b78f2e)) (q (w 0x3cd400542bb88ca 0x25e47bf8cd2857b 0xfc476283688593 0xb2e27989c30bfe) (w 0x2a7a166cd6d0e01 0x24ec27c851f0af2 0xb6e54887fa85af 0x8e05680231bd1))) (q (q (w 0xb7629490310a65 0x2b346d18347072d 0xbd600287f285e7 0x24240308c7903c5) (w 0xbd416287611a92 0xbe43b0889085f3 0x40417cc8090142 0x15142ac89288623)) (q (w 0x3be444f84f30eee 0x1dc294829b0622 0x1c02189c0a105f2 0x370418f87710a62) (w 0x1ddc17383d30d3e 0x22c11a82390dfe 0x1fbc354824d09e6 0x218445088870366)))) (q (q (q (w 0xd41464315858a 0x42ac3ae87cf1cce 0x221c3ee89e712fa 0xc5417683b9000a) (w 0xb1418982f50b0e 0xc560308850806b 0x9142b187dd0f8e 0x1d743e78361169e)) (q (w 0x218442786a912fa 0x1fea122c2c510ae 0x184153891d075e 0x22843f781f30366) (w 0x1bfc3e782ed0d6e 0x1aa412682350472 0xc4c17a8245110e 0x2843ff8035058a))) (q (q (w 0x3f7c15340359012 0xa020f9c24d0dfe 0xb1408cc11909ce 0x9143b08908848b) (w 0xd44be87070282 0x3d847c2428185ea 0xc8e0c887dd0627 0xc8c17683130fdd)) (q (w 0x1aa411987cf0322 0x1d8470082c5110e 0xd614082f5006a 0xa8c3fb82d50a45) (w 0xd40d9824d0dfe 0xd64048801058a 0x198432e86251ce9 0x3054061801e8323))))) (q (q (q (q (w 0xa0603d8f028187 0xaa478380e91e05 0xa6c18342d58366 0x313464f831c8627) (w 0x10421e43258e92 0xcae42b874b11fa 0x98c17482d51ee9 0x25c0f3828b0656)) (q (w 0x1bac4be8707047a 0x13cc4e1824d0dfe 0xc943fd880505ab 0x161c29b8b111586) (w 0xcd601a86630c82 0x79c15f8c1b1b6d 0x237c402833b8c4e 0x351c60a433d8d62))) (q (q (w 0x20141a2c1e7057e 0xd419a833d161a 0x1d3c0a685e0867b 0x1e6433180d70ab2) (w 0x35e145823d12fa 0x79c06b82d50ff5 0x1c1c3318641012e 0x320a06bc80512fa)) (q (w 0x226a0a6c3450b86 0x30c3fd814d059a 0xcf406b843f0a52 0x13cc3bb85870536) (w 0x2e940fd40d7806a 0xa9c0208011041e 0x1d2c47e8dc10546 0x6ac7ba42cd8366)))) (q (q (q (w 0x98c1748dc105ce 0xcf611e82cd10ae 0xb3206bc0a101ad 0xb0419542cd847a) (w 0x216c71c823d012e 0x934375897d0e0e 0x1fec23e81908657 0x19040f382d5057e)) (q (w 0x98c40284f31386 0x198c2c383350656 0x35a0c8c03501ae 0x6460c880351826) (w 0x242216ac30b0679 0x139c698817b03ce 0x29443678c15057e 0x35c0c886271832))) (q (q (w 0x156432f40d7806a 0xc7c1f885470fd6 0xaa406d846108ba 0x13cc3bb824d0dfe) (w 0x1d403d8b908323 0x25c174883920a6 0x23d44be870705da 0x35c8264335849a)) (q (w 0x284195c5870656 0x1bac16a88ac867b 0x13cc4e1824d0dfe 0x36c07083e6868f) (w 0xbb41a3434985b6 0x19042c3832b0fee 0x90a1a3c0d7006a 0x2c3c58d42438a52))))))))) (q (q (q (q (q (q (q (q (w 0x22841588872869b 0xdbe59f8f6e86db 0x426c1b788e30311 0x2a440bd80d70e2a) (w 0x35e01a833d0656 0xac63fc82b11001 0xcac16d80d70fee 0x2b0c5bf40d7868e)) (q (w 0x3d14076432b8772 0x222c46c81b300ea 0xbb441c88a120a6 0x23d437587f71622) (w 0x14dc195824d0dfe 0x2172076c03501ae 0xc7c20585470ab2 0x354230845d0016))) (q (q (w 0x1ddc12686ff0f76 0x119c07740d589e6 0x3543fd83fb162e 0x1e5c1aa846519aa) (w 0x6cc42981b7096a 0x215442b88611622 0x14dc19583b90b0e 0x4134076803501ae)) (q (w 0xd406b85370656 0x2c441218a7e81ab 0xa4a076c4f30eee 0x110c54b408f811e) (w 0x1844310834d073e 0x23c3fd84670426 0xbdc1aa846519aa 0x214c25a8e090f2e)))) (q (q (q (w 0x215c430831301da 0x175c320858710aa 0x1ddc4be87c10eba 0xe3c14d8b7f09e6) (w 0xee406b803501aa 0xee41c7843a811f 0x23c176803501ae 0x31346f9818a811f)) (q (w 0x2184138885281ab 0x28404740ed90aa 0xfec4f98bf6811f 0xcac83f40ef90a6) (w 0x84e29b803501ae 0x2bb400389230cb9 0xf4c27a834b0c52 0x1dcc0b9909b1c66))) (q (q (w 0x3dbc5bf83070a3e 0x84c1c780d514a2 0x35c14d83b9011e 0x42418e408f806a) (w 0x191a06acc4d1e16 0x8cc73d874308ce 0x15641ed85ef106a 0x1241e1807f00f2)) (q (w 0x218419387c91d12 0x1d742eb8857109e 0x2fdc3a2873112fa 0x3c32084c4f30eee) (w 0x1f246e08f070382 0xbb443988a10366 0x5ce12686ff0dd6 0xdac0b9810910a9))))) (q (q (q (q (w 0x3543fd8297159a 0x1dc04780350eb2 0x42618980d70a6e 0x44456e84750795) (w 0x1e5c1ed87fb08ca 0x21840db8049043a 0x1d74320884f10a6 0x4243ff904d12fa)) (q (w 0x14dc03b8035011e 0x2a2a084c0a101ae 0x25342318c4d02ea 0x104c2948701063e) (w 0xc1c2798777018e 0x5d640081738536 0xf843ee80610f9d 0x213c42988611c12))) (q (q (w 0x170437181a6836f 0x18ac6f78c4d1652 0xf0411d874a8427 0x208c0308e870fde) (w 0x84c294870101f6 0x1cc443988a11116 0x13cc3bb8bf70ea6 0xc1c0db82ed0186)) (q (w 0x35c14d80c302ea 0x3f0401a808f0212 0xd4084808f0186 0xd64233871281f7) (w 0x3a2402482b70a62 0x213c43083271fa6 0x25f43ae885510ae 0xdb2024c4f30eee)))) (q (q (q (w 0x23c2c3804905da 0x12607d87fb0212 0x12407dc5bd1905 0x126084803501ae) (w 0x42642b8fd3109d 0x5d62f682470bdd 0x41fa024c0a10091 0x6de06b853700ee)) (q (w 0x7a031c95f00c5 0x5ce23e851f02e6 0x3a6415f8d2f0bdd 0x1fec7448559188a) (w 0x213c279877702e6 0x12406b808f10ae 0x2002109c1b7006a 0xac43fd417382e6))) (q (q (w 0xd40db821302e6 0x1f3a047c049011e 0x5ec0db80631ee2 0xd406b8049011e) (w 0x12615c8052806b 0x8a434d803f16e5 0x370416381ed033e 0x3a407082e905ce)) (q (w 0x93426382db0dfe 0x209c0f3823d04c6 0xa6c41b8d7f1066 0x23e259885e80c7) (w 0x15aa06bc7611009 0x13cc16182c105d2 0x22ac0f382ed02e7 0xd429d858701ae)))))) (q (q (q (q (q (w 0x7b2047c08f04c6 0x40c5b9830d0452 0x36c0708dc107ce 0xb6c12684c70dfe) (w 0xb143fb81b784c6 0x23c01a802f00c6 0x217c18581b683db 0xbc031808f03da)) (q (w 0x132c42f4063806a 0xd429d829b0272 0x16146ad408f8bae 0x1843fd887d0842) (w 0x1f3c41c88970fde 0x5041768fc5046a 0x175c29d82c50d52 0x23c4be87b70e0e))) (q (q (w 0x18c4048035005e 0x217c0808062811f 0x8cc19187ce8203 0x209c08086a9110e) (w 0xbc14d885f0e7e 0x23e0478063006a 0x433a080c1412099 0x40417688b112ca)) (q (w 0xd4047897d0e0e 0x6c4154408f80c6 0x1844726410181d2 0x98c27989c30bf6) (w 0x1fdc03180770a52 0x27d40db88c680c7 0x23c01a802f00c6 0x25d43c340638fee)))) (q (q (q (w 0x23e2998021009a 0x31e411a82e702f9 0x4e616281e70d52 0x31e46ad83570f8d) (w 0x1fec0f381391122 0x79c4554139858a 0xd4031853300ee 0xba447c814e82fb)) (q (w 0x25f43cc8a0903db 0xb0c16088ab047a 0xc4442f889502fa 0x1dc331853b0b0e) (w 0x1de01a80630a66 0x1dc0bec1cd00a9 0x213a03bc063006a 0x11b409c885b0caa))) (q (q (w 0x7361628fc10ff6 0x734588813904dd 0xa6c04785330a76 0xd401780630fe6) (w 0x73603b81e100ee 0x30f40d1827d0ebd 0x6fc49585710832 0x409a0dfc5330236)) (q (w 0xb9c44b8d5b1752 0x1edc11a828d05da 0x14ec4be86a90eba 0xbc3f9808f0ff6) (w 0x18c0e681bf0bae 0x78403b829b006a 0x2d0c28f41cd80ee 0xab433b8acd070e))))) (q (q (q (q (w 0x46c0df892b0832 0x23c0e680550d56 0x14cc01787f300ee 0xbe031829b006a) (w 0x256402a40778142 0x5ec031803500ee 0xab429241cd805e 0x46c0df892b0832)) (q (w 0x2a440e6807700aa 0xa6c031802f02f6 0x234054402f806a 0x18e01a802f189a) (w 0x275c6308a55122d 0x245a03bc635189a 0xc74319866f0866 0xc72046cc4d13ae))) (q (q (w 0x19c2054cc4d0bce 0x18a0dfc5c309b2 0xd401780bf0a52 0x1564708880480c7) (w 0x25f43cc829b187a 0x15dc6288af6817f 0x2e8c2d380be839b 0x2c440e68c3d0aea)) (q (w 0x2fe01a802f0536 0x2b8c109c2bf20b1 0x6fc03181a70c6a 0xafc571421d805e) (w 0x98c2fd86110cb6 0x15dc27989c30fee 0x196a11dc035005e 0x17ec2ba861105a2)))) (q (q (q (w 0x6942e282631746 0x8ec4e1821d0fee 0x18c05f852909e6 0xbc01a829b037e) (w 0x2fe11e85e080c7 0xa6c61e8559100a 0x294a0dfc97d0f32 0x15dc2a8854f03b2)) (q (w 0x8742d381be843b 0xd40178e970b86 0x15d46538924837f 0x366c61e85a10756) (w 0x6940d085c518b2 0xbc01a829b037e 0x34b4232887a837f 0x170c3358f95095e))) (q (q (w 0x2a203bc63500ee 0x19b2054cc4d13ae 0x1fdc13185fb0c22 0x69c05485c30477) (w 0xbc27989c300ee 0x8ea03bc529006a 0x13cc03b89c30b8a 0xb743fe40778a52)) (q (w 0xd403b87fb0fee 0x13cc4e18063037e 0x98c0b981e680c7 0x161c03188551122) (w 0xd433186410a76 0x15bc4944063805e 0x18e01a802f00c6 0x270c2fd85150c09))))))) (q (q (q (q (q (q (w 0x284031407789e6 0x3184731865880c7 0x294410e81a70c6a 0x5cc2e18e9682e7) (w 0x31647318c3c82e7 0x3ac20b9c1730342 0xbc03184d1195e 0x252452881d6837f)) (q (w 0x75e0d38c6109c6 0x1fec03bc61100ed 0x14a452880a91506 0x6fc14d806302e6) (w 0x32ba054c035005e 0x18c0eb80a909c6 0x2a614d8035005e 0x75e0178eb100c5))) (q (q (w 0x25242ba80770cb1 0x294404687fb03ae 0xbc03181730a52 0x1de0df829b006a) (w 0x2a403b84e318b1 0x175474b406380c6 0x21411e803280ef 0x1d8a042c85b109e)) (q (w 0x2360f380970582 0x1fdc17680631015 0x2a62d3814e80c7 0x1fdc17683351159) (w 0xbc2998c3b00e2 0x3401a80630536 0x16d40a741738fe6 0xb0c1f4879908ce)))) (q (q (q (w 0x25f43cb82f705f6 0x214c11e81e71c12 0x190429d885b10c2 0xd401780631876) (w 0xb9c0f641bf8536 0x30040f380971412 0x25f43cc8707115a 0x3f040df81d785da)) (q (w 0x161c038808f0ff6 0x14cc61d86410a76 0x18c14d8035005e 0x75c042408f82e6) (w 0x14ec2c3808f1f82 0xbc0318c3b0c82 0x772042c29b006a 0x73456c83871686))) (q (q (w 0x46c0788071011f 0x14cc61d808500aa 0x18c14d8035005e 0x27647cf831c810b) (w 0xc6c03b40f18012 0x30ac13e841d034a 0x1c462780f1100e 0x4820b9c5331876)) (q (w 0x1da090c3930266 0xc742ba8a270342 0x46c0908acd070e 0x37aa03bc5331876) (w 0x107413e831b034a 0x46e29988071856 0x46c003800905e5 0x1dc183411b8a66))))) (q (q (q (q (w 0x21454881730236 0xa6c01a802f1876 0x24040ad407780c6 0x14cc03b87911bde) (w 0xbe01a802f00c6 0x200a01ac95d1135 0x64c1d14063805e 0x249c1328da880ef)) (q (w 0x83c092808593c6 0x157c16088d516f6 0x216c71c81b30ab6 0x215c76d8d5110b2) (w 0x1ddc12686eb0536 0x46e01784f31386 0x6cc78c83091b81 0x40d481689ca8243))) (q (q (w 0x53c0cf81b10b4e 0x8f40f3809716f6 0x48444d828f134a 0x7d46df82e705d2) (w 0x1c1c14d811b00c6 0x1bfc375897d0f32 0x1812031c663049a 0x11244f185ff0512)) (q (w 0x157c07480e116f6 0x216c12881b30e02 0x215c76d8d5110b2 0x1ddc12686eb0536) (w 0x46e01784f31386 0x226416a82c50599 0x93437f86eb1146 0x198c01784f31386)))) (q (q (q (w 0xd24711413380c6 0x36fc09089370206 0x18c16d811b0266 0x93437f86eb0536) (w 0x1ac1e7884e80c7 0x235418f836b0782 0x21840d98701154a 0x215c76d885910b6)) (q (w 0x13cc3bb824d0dd6 0x18c01780371432 0x46c031904c8237 0x46e64c8ba080c7) (w 0x229a000c0011c7d 0x228a099c2ed01ca 0x231c09988ad00ce 0x3943f9406784c6))) (q (q (w 0x240c16082e91eea 0x19044be8707012e 0x13cc4e182630cc6 0xb9c1748f6881cb) (w 0x36fc7b28113021e 0x39445190511066 0x1bfc29d87f704c6 0x1bac14d80630002)) (q (w 0x1fda000c02f049a 0x6017800100ce 0x19e2d482fb029d 0x281a072c9611439) (w 0x23aa089c8a3047a 0x18451841338536 0x207445586a90272 0x4e629d82eb0266)))))) (q (q (q (q (q (w 0x25f4383808d1145 0x23627989c304c6 0x1a3c05d81950cd9 0x53c0d8803f0b4e) (w 0x240c5bd890f0d2e 0x1e64383823d012e 0x7d412686eb12fa 0x98c17482e71b7e)) (q (w 0x65620f90b682e7 0x190404681731009 0x4e6331853b0272 0x1aa20b9c76102e5) (w 0x20744558a7b1462 0xa6c08982eb02e6 0x20720d0c97d0e0e 0x2340b982eb149e))) (q (q (w 0x198c09c81a10c82 0x401780630a76 0x63fb904d0fee 0xb9c17480e11ecd) (w 0x36fc01f893716f6 0x1bac4018d9d03ea 0x93437f82630202 0xfe11e82db005e)) (q (w 0xc340cd83491065 0x228c6df89370206 0x93437587f7007e 0xb22000c001005e) (w 0x4017829b0ba2 0x12bc2d38764807f 0x53a031cc151906 0x25f416082fb0f32)))) (q (q (q (w 0x2363b0823d03ce 0x1a5c26380e10381 0xc841a240e194ce 0x20cc03188288203) (w 0x169c6414139905a 0x200c01b8a190cae 0xbc17c803f0a52 0xbb440587f70002)) (q (w 0x29ec40e41738fee 0x3f7448981e71462 0xa6c4be870705d6 0x7820cdc1730fee) (w 0x66e0cd8e010ec2 0x11dc24189491829 0x401f85350343 0x41fc017819b02e6))) (q (q (w 0x66e53d90b4807f 0x1ac3088d3d0159 0x11941b2890f09d6 0x3f7424388091006) (w 0x2a440bd829b0b16 0x66c11e824d0dd6 0x293c0c440ad9242 0x43fb80ad1f22)) (q (w 0x34c4017803f02e6 0x201401f817302f6 0x4342a84001a0fe 0x17bc01189be807f) (w 0x1acc23680ea8047 0xba4119869701a6 0x247400b80050d52 0x98c263824d0dfe))))) (q (q (q (q (w 0x6cc0b640058002 0x78a00bc85705fe 0x1843fd80ad88da 0x5c6e089cd1c2e) (w 0x221c17a86630536 0x8d412686ff058a 0x5e09f86a90472 0x3ae3ee831501a5)) (q (w 0x57c0278dd90329 0x175c14d860f0ff6 0xe64251404f8a76 0x17243fd815f1a6e) (w 0x40d4347803b009e 0x67c5b981030166 0x36c0d882231aaa 0x3ac1738ec91b82))) (q (q (w 0xbd42eb80170a76 0x1edc5fb892f110e 0x8cc12686ff12fa 0x43548239046a) (w 0x5e0178539058a 0x13044f181c90c6d 0x96c34f85610032 0x20446a88d99016a)) (q (w 0xa9c48e88591db6 0xa6c4d281b31b82 0xb1400085d7005e 0x13cc3bb824d0dfe) (w 0x8e411a80371432 0x2ac408403b8d52 0x36fc0598004809f 0x38a402782e71d92)))) (q (q (q (w 0x200c238847315a6 0x5c1db803b01a6 0x24bc1628663005e 0x412686ff17ee) (w 0x1aa411c82350466 0x1f7418a81e2800b 0x31c103401790aa 0xa6c0f1846d0ff6)) (q (w 0xbc29a82c50002 0x8e04580228077 0xec3f18061031e 0x4162888705ea) (w 0x2ae00286a90466 0x1f7c3f081710ce1 0x184063801f0fce 0x18617a802f0536))) (q (q (w 0x35544f68f070381 0x2b444789cd10ce 0x14d405580610ff6 0x1bac354802f0536) (w 0xdc50c824d0dfe 0x221c002801705ce 0x2a4a00bc2c505ea 0x8cc69f80171f4e)) (q (w 0x5e00280010d52 0xa1c6aa81c113d9 0x247402780d9016a 0x6cc71483f1054e) (w 0x269401d82b51966 0x24bc3a9802f0a6a 0x93437f86eb17ee 0x11943548239046a)))))))) (q (q (q (q (w 0x1fec0f1847308e2 0x1c1c00b83b7015a 0xa6c00082c512fa 0xacc84a403b800a) (w 0x169c02782eb1036 0xec56985ed1c52 0x2b423884730ff6 0x1400b83b703c6)) (q (w 0x286411982350472 0x2fdc01b86a9125e 0xb14000802f0536 0xfcc3ee40059012) (w 0x3b6c0c687010212 0xb6c0db885510ae 0x8d43824017805e 0x2d4074869913c6))) (q (q (w 0x158c48e82a70512 0x214481381b309d6 0x1edc162885510ae 0xee12686ff12fa) (w 0x1bac1868f191001 0x1ddc00b803b049a 0xb6c17a82c509e6 0xbc00288031522)) (q (w 0x1e40d580e0802f 0x3c644d240138026 0xfc510403b861a 0x1c1454981a90ae2) (w 0xdc50c830d1a7e 0x188a01fc80303ea 0x1c742ac87af05ce 0xda42d3852f0bd2)))) (q (q (q (w 0x22c1e8836b0b26 0xdc50c897d0f6e 0x243c0098704809f 0x9dc18682e905ce) (w 0x6dc01f832d009e 0x5c29d87f703ea 0xb6c17a8663058a 0x412686eb1006)) (q (w 0x16404802f000a 0x1b9c48e8f870ff1 0x6cc03b81930046 0x206c4d287d703ea) (w 0xbd43fb82eb0232 0x93437f82c5110e 0x1aa411c82350466 0x4e000802f000a))) (w 0x1f7400bc9851f09 0x47 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107651127),(1,17531416866987303042629638),(2,1139547060200489015),(6,1008919578711162911),(7,14698537099),(9,76473708711616032234987552),(10,299616249887921613548036505622),(11,76473450461724044097216657),(13,34458333727990772299718682),(14,1121523315909451977),(15,995415378846400626),(16,1058472920454586482),(17,5132046386646576125895458475687952),(18,13892771975),(19,136903090692231),(20,1843415),(21,64984374927203939310100506),(22,14161666199),(23,15772106807),(25,297139765346468063436345835552),(26,8855491124144945102947),(27,416),(28,8523409192380924551282),(29,747785303825888943006271594529),(30,247724370401951767),(36,71032915311551844401627270),(38,1058472920454709362),(40,11437499269896189689875),(41,1058466873409659014),(42,1058472921126355058),(43,9150666037732418633760),(44,37783396119155231135227910),(45,43433930784799),(47,1121523315238363340),(49,76473745082646489094283296),(50,9187564043225844564173),(51,7464236255425580095622085901451312),(52,1139547611097399503),(54,9298240005718076661856),(56,9298240006267967594703),(57,139104395567159),(62,10551893424771143294983),(65,255033481667305233049528262674),(66,4125806661722910745488932868929089597750968326),(67,26390426804238),(70,4612194984565754224672),(71,41376988307058975225972327074143584370),(73,72544035498893657992978474),(74,117659959279767),(75,1441214006856851488),(76,9187564032777866510481),(77,1121528813870309583),(78,139104396075057),(79,62124554706958),(80,1835041),(82,136355549462560),(83,65289926773522866186215450),(84,7464513553994379998260925821222956),(95,202317723697256),(97,9335174024062515658866),(98,15053047625036465766440),(100,9335174030110903165042),(103,950359589014364275),(104,626472622171607642006760382578),(106,5111783787106052186673450977951859),(107,131949515956256),(114,9335174018014664786074),(118,623989487689348226678755246138),(119,65893319875757250496249914),(120,616565172294882412767007105138),(121,8523382169133892862102),(122,6490997545790706143291930548224032),(123,60150082125198666234387639801284591648),(125,1139547611097555058),(126,13577312604388663763017),(127,8117553767071521751154),(128,9335174015259643879456),(131,123623216985036756825120782),(133,2515315931222800982372999326072863),(136,9298280541962410467443),(137,96723216235223459558146080),(139,76473745654661923806494834),(140,9335065898634902970424),(141,626472923628227228177316511859),(142,9335169526511544508630),(143,409845160357314579),(144,93702893371527069541294135),(145,614088083253648096734506909810),(146,517972787932028935),(147,139103321702433),(148,103371459598258596007370779),(149,102814874558598),(150,138549069578270),(152,1040430481513177223),(153,136347025596448),(154,986399381619105906),(155,8560298156584596086871),(156,5132066196407250982686719008309278),(157,1288047087694594070),(158,123705595404377),(160,96723400707168341942788128),(161,1288047087694561294),(162,76473708761182573487120594),(165,58830448975883),(166,76473745627637570484445216),(167,7464223873909382567510261274902572),(168,166030081343529),(169,8338914727846504489074),(170,8892389116447519326322),(171,623997044324491785664011559027),(173,1121528813870317682),(176,1585320401323098144),(177,1288047087694594062),(178,1288046537603203086),(179,1558296054712582170),(180,156547503022194906266844678020992598204422),(181,886458763679773548575596142614),(182,11437526324480443850790),(183,75264524642109967430238414),(186,1121528814138720432),(187,1017933926738837618),(188,1042420474522404676952757035030),(190,1139539913844990066),(192,111225750742073848474951737),(194,15100805209),(197,9187446934790850691186),(200,5050854846392788943917650935169062),(206,13578425000094365171757),(207,222104838832168),(208,1139547610426384498),(215,606659232653117013927694352498),(220,1040445323175141514),(225,126456253825191),(226,1139543212648259791),(229,1612345298024603689),(231,891425031574052344718489616454),(237,76473745650164368942637170),(239,139104931954781),(241,9334597490184164933664),(243,7583760416),(244,747746613513742394649817251882),(248,50183103494211076549645555246727299116),(249,7896026205545046663206),(252,470969905621178990970224987483604441554959),(254,8892384605701469159600),(256,9150666050928169631776),(258,968390482010407054),(259,5132063720829772909830683879923826),(260,517249969341432040698140380590894528208968),(265,9335174031759701098553),(266,76473708761182573151199346),(268,6288116491816483679071803713773590),(272,138554573168781),(283,1819516375354712104),(287,8892389116448593272946),(288,344406966280489292627176340900462405435506),(290,9335065898634902970423),(292,23576710133417695275835402),(294,432),(297,544997683829014560),(298,2332742040212665789989130447609878),(300,1072090532207288853195393327126),(302,4243161005754933485610),(303,37480943641132247355310118),(304,123707272192023),(309,32040334510305874335195159),(310,121510598287392),(313,102816485367922),(314,34457595853725325345423391),(316,100617327632498),(317,102816350888050),(319,56523997492568145945313395),(320,747731501535092272172355436559),(330,139104060088434),(332,14943150779228091572246),(334,503677388511116232134092336718140674596908),(338,571994494771501847447356047391),(349,118211392356441),(350,1058466322848039050),(356,76473745587089785239273586),(357,66194370739048437453832234),(358,767614102499576776932266016823),(363,623997044324487281515031126223),(365,704545),(368,1058472919313989746),(375,9335106470618532126927),(376,16624648679265192862998538),(378,16644522142),(382,517972787999858726),(383,4575053767648611729436),(400,139104932700274),(402,5132066196407472397690141375299699),(404,1139547609486778482),(405,9335174030111171952847),(408,69823546725036851175825522),(409,1540279456911376406),(413,626472923775796676061612089376),(429,1058472920723677391),(430,127008157278374),(432,123323420671536547729367072),(433,4868347825001033401583770371022880),(435,1121520566727778418),(436,58830449360938),(440,1288108660412899354),(446,6693457639999320171120349900070922),(452,1121528813870399670),(453,2332729673507765141262236626706454),(455,1085496716705767610),(456,9335174017465445892210),(472,136905372786737),(473,127243907139973097386860582),(474,86867257516055),(484,1504245711217672206),(486,4888640138428559196232951429267488),(497,14943222809884497272850),(502,391843406298734606),(507,1062978720179241074),(508,127008090284239),(516,118211795902578),(520,117112149532786),(521,120410953375858),(523,118211661160562),(524,120410684416114),(525,9150287688078612226075),(532,921139219441970303187357696050),(543,9335174026812032729202),(549,1540278906820018198),(550,1540279456911474710),(552,17594266599438),(555,59485386977857125768418501220448157702),(556,1035947225468428422),(582,1843286),(584,138553900974139),(586,2066251526631850164238),(587,16926990841650492131688462),(588,8671010155020405497970),(589,563016481593032760),(604,113808983547975),(605,563013732679770189),(606,8043618171438351753274),(611,30790016974870),(618,139104932815061),(619,113251845398550),(623,1139534415279669281),(624,1080990366620844071),(626,1080990366620327975),(628,2066251526631850197006),(629,66528238829624),(630,23878351220444054044270614),(631,76171477306278366437564558),(633,420),(636,9187514500331408580808),(638,424),(644,32438948806682),(646,17594266632214),(652,8892393606853006991505),(665,129208120270962),(667,15436898419),(668,15705333875),(690,9335137998015349579983),(704,8855486620552029077654),(705,1117025214578606280),(708,1896141890718720050),(710,3948067150369521065998),(719,8670956116774759932038),(735,4169450606049607680042),(739,517972787932479526),(742,1121528812594897041),(744,1139547611030438069),(749,1139547609016713330),(761,4612167953621134778447),(768,134705409843314),(769,134705409581170),(770,63779392733266),(771,124808731189362),(773,134155586650226),(774,134154512908402),(781,13651153627726985224245),(782,9150643533480057020530),(783,53332488618016),(787,139104933027954),(788,136905641074802),(790,139104664330354),(795,517973337956999210),(798,1135041810433212531),(799,9298276030116244635762),(805,1693419988130267192),(806,1693419988130136120),(807,1693419987324829752),(809,1139547611097399374),(810,4169401058206027284512),(811,1630362445917470779),(820,123709756260385),(829,9335174015815440072885),(830,43432857034778),(831,563013732344275036),(832,1121528813870022824),(833,156547503022194906266844678020992598163462),(839,213856219643910),(841,216055242899462),(842,218254266155014),(843,213308745809960),(845,222652312666118),(846,224851335921670),(847,224853617901608),(848,3449143),(852,66524144861216),(854,1121523315909517519),(855,8671010164368804855922),(856,9335110967620418527346),(860,3383583),(861,1139543211977072800),(866,5111783787106199810167836115632335),(869,626472924366146531821647741042),(871,1139547609419415666),(875,3186987),(876,19109721485375612037220242445979303946),(879,3350827),(880,3383599),(882,517972787932512298),(883,56628540162062),(885,3547439),(886,3186995),(890,3383607),(891,8892127875780610080924),(895,3547447),(896,1612345298024710199),(898,3221569574),(903,3547457),(906,136904298446881),(907,218258695880776),(912,3318087),(920,3514703),(925,35364179619045444489150503),(926,3383639),(928,3449175),(929,3758489632),(930,3514711),(932,9187460451637516640371),(933,56628540211214),(935,62129386946608),(936,9150666053128802877545),(937,3514715),(940,1085496717980950733),(941,10551929453568162258970),(944,66528037232672),(947,1058466323049701515),(955,3449191),(962,708172432675303145588157923360),(964,9187564034977091125362),(965,47834259308566),(971,563003285842886688),(977,3416435),(979,842271545871089778),(980,9187564045424532250829),(988,3449209),(990,986406529451376754),(995,66527433523256),(999,16912957596),(1004,1032479775976032704315389599826),(1013,63779392602162),(1073,4340945741489597362302450498011150),(1082,8043744286519219970071),(1085,53332488683552),(1091,3758358545),(1097,70730646958599258543751206),(1111,1040453024588947570),(1113,10552240204141474078734),(1115,75264524660118867374694514),(1116,69520835506141546326319119),(1117,9150621011627119288416),(1122,8892393559568301883424),(1123,138549068783646),(1124,8338914710249687531634),(1129,26296202859673312393682958),(1131,138554169442363),(1132,409860003831472150),(1133,1288072926284996630),(1134,542278793642921171429886263318),(1135,1121514519010951282),(1136,3481959),(1141,136351656583200),(1145,968390482010357899),(1146,3547423),(1147,1139534415615697111),(1150,1360143716006101034),(1151,7969961829223347151006),(1152,1058472920589369458),(1153,175929444204576),(1155,596757829582484924594896044208),(1157,13892698183),(1161,1441288232414609440),(1162,12987070831177367224352),(1164,9150593988386933588118),(1166,1396182408629731366),(1168,139103322153074),(1172,139104396075240),(1175,3514721),(1177,856720400505552597449374777372),(1181,9187514500331408662735),(1183,34456525915544702910005271),(1184,1139534964968824946),(1185,4206118885624664883218),(1187,127008023109834),(1188,139103322218696),(1189,1139531116141191322),(1191,3481903),(1192,508937546768842766),(1193,139102986543307),(1197,1292581477405999126),(1199,9335174030110500823154),(1200,139103053766856),(1202,1139543212648358045),(1203,3514655),(1204,1117015865104793657),(1205,71946777681972486200700469567958466566),(1206,8523413693780991590534),(1209,986407080079843475),(1212,1139547610090455154),(1213,136349911851128),(1214,413),(1215,132506923172013),(1216,1139531665829879979),(1217,3416411),(1219,1053962165612404779),(1220,139103322177736),(1223,1139547610493419634),(1224,1589797058888589326),(1225,1008927827130237128),(1226,8892393559566422835232),(1227,139104395829424),(1229,932353985121222790),(1230,124259109585010),(1232,1121520566459342962),(1235,138554169852010),(1237,8633787858466026315806),(1239,157232243326993),(1240,972895731307700371),(1244,3481969),(1248,1966129),(1249,3449203),(1250,981886983817388059),(1251,9187564045425673175154),(1253,1035947773277192231),(1254,1035951071812124711),(1257,1040451924875927757),(1263,1396172513092231190),(1264,1918659564040838266886),(1265,3947837442596651810822),(1268,1058470171944542378),(1269,9298275992726473170974),(1271,1117021357562339383),(1272,1630414672786972770),(1274,16643465271),(1276,127007485706326),(1277,311),(1278,164380478373928),(1281,129207784136843),(1282,1761376),(1283,96723216208173269390852128),(1284,15200626076826045120544),(1285,1139543212648317098),(1286,1053963823470993606),(1287,9335174018015335997554),(1290,990912327095312498),(1291,3481963),(1292,3416427),(1293,121510397894811),(1296,132506990731465),(1298,16175136817),(1303,1058466323049865370),(1304,16107307057),(1310,1013428127551529110),(1312,1657393389933256784),(1313,76473450461719648668385394),(1316,1121513419297931378),(1317,123709622509772),(1318,9003029041347177382002),(1319,139103321710749),(1320,136904298930380),(1321,9335174025161289031864),(1326,62565896143685233074757654),(1330,1121515066753458290),(1332,7969961798984629567622),(1333,1771076599854733115406),(1335,117658348609675),(1338,15435489319),(1339,265738768441663502),(1342,124259378307186),(1343,129207314800838),(1344,62127708831775),(1347,1950085029078229006),(1349,120410617782426),(1352,1761313),(1355,563003285842837578),(1357,136905372786861),(1359,1135039612953886941),(1361,1121514519010885746),(1362,13356005721448725102666),(1364,1837521980254511180),(1365,136905372786864),(1367,747746613439941906456316837930),(1368,123709823836364),(1369,136904298946720),(1370,1040449725517127830),(1371,57493472040896943377563325027922133018),(1373,571990864304198780211976994847),(1374,17044175241230),(1377,1139539913509298381),(1379,1085494518957400233),(1382,1058470170803519626),(1386,1058459725509836934),(1387,58827831918618),(1392,1035945575932575944),(1394,75264635363109005894017224),(1396,139102986346675),(1405,1121523315976364201),(1406,1121520564311597170),(1407,71032952232058840738758770),(1410,121510599188622),(1411,19109802627395240610011181250073182240),(1416,1058470171944542394),(1425,11437373169657520209951),(1426,12617969311018801094687),(1429,1121520564580032626),(1430,132503232192657),(1431,986406525491798130),(1433,98416425255046),(1436,136905372827879),(1438,1139531115805499549),(1442,8634116677871190270156),(1443,1053962173465329862),(1444,409868250168680467),(1447,27448549416),(1448,26297235985448724523532298),(1450,12765664862997775466522),(1457,8855419042361449373723),(1458,1099002568590942322),(1460,139104395952333),(1462,50033080918045),(1464,9150638968851158327395),(1466,9187564045425673248975),(1468,26599578134303431016497166),(1469,166033839439910),(1470,76473745654661373983580336),(1471,9335174030111171772494),(1474,9298240006267967471818),(1476,136905372410025),(1486,9335038905074752634913),(1488,1139547609688015048),(1491,1504245711217672223),(1494,118211594018951),(1499,1121530461929758904),(1502,1139534962686836850),(1503,136354476007629),(1506,1139547061005746291),(1507,4612203994514123972650),(1510,76473708756678420748140659),(1512,1139547610493157490),(1514,1121511768487010418),(1519,1121520015696437393),(1524,8043748803866770071667),(1529,198465338834984),(1530,986406526230118514),(1531,428),(1533,15033679905),(1535,127008761258150),(1537,1139534963089514610),(1540,43432857034774),(1542,131955220398129),(1544,9187460449436949430387),(1546,139104932823154),(1547,1139547610023633080),(1548,1139544861915750605),(1552,1121528812595151024),(1555,9298167939323516395550),(1565,9335174026812368273522),(1567,1139544862318362829),(1571,12618090908207934595091),(1572,1085496717980852429),(1574,136903762043084),(1575,1121523315976560841),(1576,8560329705974532849870),(1583,1139547610493149365),(1584,139104932823221),(1585,409860003831472142),(1586,1612416766616059942),(1587,108208048433055081739894822),(1589,136904298438801),(1591,9335174016363585175666),(1599,1008925627905630408),(1600,123159866687693),(1601,139104932954226),(1603,9335174029561080242357),(1604,76473745654662473360932978),(1605,9187564043223428407410),(1606,1139528917520367730),(1610,1035947225669820618),(1611,1058466323519627468),(1615,9335174029561080512725),(1618,175937967030304),(1626,32340684329751772506767375),(1628,129207784562827),(1629,127007486197961),(1632,13208413748962376736809),(1637,1612416773058781282),(1640,1139547610694393970),(1641,1139547610090717298),(1643,1058473471284396146),(1646,129206509478030),(1647,1135039612953886923),(1649,129206509478086),(1651,9298280541963685626060),(1654,1139543212648243404),(1655,8154442783509445722226),(1656,1053962174002225353),(1658,8302021240799134081227),(1662,113812742324363),(1663,886441239347285044121161228386),(1664,544759813907237043329574289551),(1667,1139547609419292786),(1669,10994750418568285085706),(1672,100067437764751),(1673,1121530463137489065),(1681,1017931725836279922),(1682,1098998718152204402),(1684,1085496717980688557),(1685,9335137988668561154249),(1690,1085495068377948360),(1691,139104395944141),(1693,9335174030110165246157),(1696,2147737617),(1699,76473745564587181741637746),(1701,118211392684167),(1702,7626810007714714941075601494573086),(1703,1823996883291488266),(1706,26038665265),(1707,1824007878944710662),(1708,238046415151121),(1711,27112407089),(1712,71032915262005098922950770),(1715,13872514559911175979064),(1719,136351656050720),(1722,128107668996300),(1726,10551947455322220896270),(1727,819742001720664094),(1730,118211392708743),(1734,309520375144662246738926862376),(1739,9187564044872695849074),(1741,1058470170803470504),(1743,896339319089276680710371368990),(1745,1040455772025569414),(1747,8523413693780588937350),(1752,3800263490556664102922),(1755,9335151502766045298844),(1758,1040455773166624950),(1761,127008023109774),(1764,128107534688406),(1765,1179697),(1767,1040450275608436886),(1777,1040450824827379878),(1779,1657386792527863825),(1780,1049465171377447046),(1782,1035947225669755014),(1783,1085496717980836020),(1784,136905372827849),(1786,8670960626971792859293),(1787,129207784546474),(1788,113260302041103),(1796,563003285842821152),(1801,164378196393990),(1802,1116992773749678110),(1803,1035927979517337616),(1807,995415378779332754),(1808,1139539913509134509),(1809,8486322015906839584791),(1814,1117024661197946937),(1815,7261399777570449922909246882938918),(1816,8634112154473641828406),(1819,7969961829223346978962),(1820,1080966169043075104),(1822,13577348635934797389872),(1823,9150666024536668110878),(1827,139104396075228),(1829,139104932954293),(1830,139104597450987),(1833,9187460452737296728210),(1835,1121523864994152632),(1843,129207314800782),(1846,995413179554685074),(1847,1080977170870697999),(1848,136354475982937),(1856,927841589400092687),(1857,3099395317539383951375),(1865,9298276032309361516649),(1871,9298240006267967209642),(1879,136347831410803),(1881,9150404784419448447030),(1888,1139547609755197624),(1891,8486430102296889712670),(1896,12322906976431257542670),(1901,8634112156672665083962),(1911,9150620967646654177296),(1916,1117019163639873575),(1920,11437373169657520111647),(1921,91275818058482943380307974),(1925,9298280541962477576307),(1929,1630361895557537869),(1936,91284894117785883143143462),(1937,1139543212648259801),(1938,15053083657681976754216),(1939,26901661988254890229579782),(1941,13893156879),(1942,127007485730951),(1951,1085496717511073962),(1954,1751930493697449994),(1962,13872496542763753201720),(1963,108203325485551235583762487),(1966,891425031574052344718489354278),(1976,136904298463389),(1977,104576326557677776622018591),(1980,8195009592078595304595239553302568),(1981,222653185146895),(1985,139104396075184),(1988,132505983983792),(1992,10604380193),(2006,4125806661722910735585412702219999988033052682),(2009,7261399777570449922909246547361830),(2013,234214120738668559),(2016,138553499009120),(2019,27504981055796855435386886),(2028,9187577550176570228920),(2029,136905372278929),(2030,16644489273),(2031,117659959279639),(2035,9335110971468507898056),(2037,16174678121),(2050,12027736552154121953286),(2060,2029376062228789387274),(2069,1117005969499996217),(2070,139104060399773),(2076,113813011087375),(2079,67706339863981644793864328),(2082,13208386729564038815799),(2083,1121528812863414441),(2086,2064443),(2088,1080992565912535083),(2089,708177872841491411418101317646),(2091,9663946783),(2092,9335174031759701098680),(2099,13824679951),(2110,9298140900131283918875),(2111,2064570),(2112,1135035761441079339),(2120,1040455771018895529),(2132,102265051390010),(2133,129206508986507),(2138,10604478497),(2142,11544100917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2536742 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac08c80170fad 0x221c11980130046 0x400282f50d52 0x293c4104013858a) (w 0x217c00282f505d6 0xec40140138026 0x4c17a87f7048a 0xbc002824d0dd6)) (q (w 0x25242d38a20802f 0x14a4401866f0cae 0x13ac2ac861118a2 0x149c35d84650f8e) (w 0xbc01b8a19002e 0x4c3fb8a9102f6 0x20241628001000a 0xc8433d8d46800b))) (q (q (w 0x25e4164829115d2 0x5e5f9856c8027 0x8e0f7823511f9 0xe4201dc3b10e85) (w 0x13e04d803f822e 0x1bfc37581211005 0x1fdc0178801049a 0xbc14d85350026)) (q (w 0xafc01d4013800a 0x15bc1c4853917a2 0x4017829b0026 0x14e41c4403b800a) (w 0x4002802f0536 0x10c469a8c88805f 0x95c0d485db06ba 0xafc4c78b231e02)))) (q (q (q (w 0x13c3fd856f17a2 0x186011829c809f 0x30fa017c02f0025 0x28203bc3171a6a) (w 0x189c4c7807714a2 0xec009856f005e 0x683f8001000a 0x1ddc3a182f71c5d)) (q (w 0xb0c7d9400589e6 0xbdc11c893e8027 0x1bfc3a182a3054e 0x319466f402f849a) (w 0xee1e983d1063e 0x31203bc3670d89 0xcfc1e6408b969e 0x34441e840a18072))) (q (q (w 0x2ae2b78aab19be 0x1fd2056c8c7104d 0x9b468040c58002 0x2322063c41512e6) (w 0x3f410440d3801e 0x16a425a8e090f2e 0x215c430885510a6 0x1f043cc885910b6)) (q (w 0x258408d40d992fa 0x11f43a4898881c3 0x31344d8831c81d3 0x104452440eb8222) (w 0x25f43cc81808213 0xc1417a410d83ce 0xc140624111818a 0x1bac17381e8822f))))) (q (q (q (q (w 0x46611e824d03ce 0x223c448811b83ea 0x3c9c54b41218002 0xf44005836b0162) (w 0x1e5c70483552156 0x157c2dc80be827f 0x1d434786970f1e 0x282417382e900f6)) (q (w 0x2c11e809f0162 0x1e647b98881110a 0xb64041415f92fa 0x2d5405882e705d2) (w 0x20bc415800b047a 0x57c43f40839066 0x260c1b580831ee6 0x1fec65c8037159a))) (q (q (w 0x9c3318ac3064a 0x2c442c38111018a 0x3042041c7f70a6e 0x3134102845d1362) (w 0x36c0fc8cdd0ff6 0x1ac0f3850d057e 0x414c456907d1116 0x2fdc176898312ce)) (q (w 0x44406283b9006e 0x2b429b8b110b0e 0x20e3fb808302bf 0x53435888df0675) (w 0x5c642d814d8222 0x1d409f8e6710a5 0x28243ee806b00f6 0x9c4be8d41013e)))) (q (q (q (w 0x8f44138111018a 0x21540b8886110b6 0x165c64a413f8106 0x11940ef887a82e3) (w 0x5344488cd118de 0x4440628c870106 0x20c826813e8107 0x14c65d89608107)) (q (w 0xe0c4a3413f871a 0x5740b4414d80be 0x214c04f838b00f6 0xee442d882710aa) (w 0x1fcc7b987fc82d3 0x7ac2d385a306d6 0x260c3cc8119029e 0xdc4be82e705d2))) (q (q (w 0x190400081e7047a 0x5343fd813f0a76 0x201408880c5004e 0x5343fd816902e7) (w 0x4440628027027e 0x4fe041853b0b0e 0x1fc409681071551 0x29fc03583370b3e)) (q (w 0x2fdc1f2896707a2 0x1fec7e0887b0c3e 0x14c40284af128e 0x4440628027071a) (w 0x1fea029c13f0106 0x161c0888169029a 0x41e02980830a76 0xbb47e08abb1115)))))) (q (q (q (q (q (w 0x41c029813f0106 0x14e09f8107118e 0x2bf40788ad51b35 0x14c2998afb189e) (w 0x44406280270106 0x3bc175893280a7 0x260c1b584af09ce 0x294401b8acd0a3e)) (q (w 0x3a456187fb1972 0x14dc588811100a6 0x1f7463587ce8107 0x209c077c24d1ab2) (w 0x20c0af80f18222 0x3344637408380a6 0x321c3138c1914a2 0x20c0888053018a))) (q (q (w 0x3be07781108107 0x413404180f100a5 0x5cc3fb40838106 0xe3402441078106) (w 0x12608880c5004e 0x143401b898303f1 0x22b483e888b013e 0x41c07888c705da)) (q (w 0x1ab43fd85870772 0x14c04180490222 0x14c041804900aa 0x12438a8bfb0093) (w 0x1ec421440498222 0x1ec03a8f7b0006 0x27c3d1828b00a7 0x38e400580b1006e)))) (q (q (q (w 0x12432080011db6 0x3140888027100a 0xd7c5294083801e 0xf441e98381063a) (w 0x79c53b82bf00d6 0x44426a8805047a 0x2032041c6630106 0x367c17585a7205a)) (q (w 0xdc0418a19104e 0x2c465a40838092 0x2c04f81cb178e 0x216442b8edb10c2) (w 0x79c14584f30eee 0x42046d88704820f 0xbb40f880b100ea 0x41c0058a7705d2))) (q (q (w 0x9340f386eb0516 0x20c056823d0002 0x44401388050092 0x17fa083c00f018a) (w 0x14c08f8401016a 0xdc04f87a30516 0x209c76d8e3910a6 0x444320800110b6)) (q (w 0xd3c197413f8092 0x151c3a788830d06 0x157c0fa82d91126 0x1ddc6d8819f0e0a) (w 0x3dec349871f09e6 0x200a0afc07500f6 0x43e133810f15ae 0xa2c174815f03e1))))) (q (q (q (q (w 0x411e81e714ee 0x57e12686eb0772 0x3dc085c1510215 0x226c82888a3006a) (w 0x2864375810f02be 0x4443208037049a 0x43e083813f0092 0xde47d641518cc6)) (q (w 0xa2c17481ad0f46 0x1d0c382803706d2 0x20ac418823d03ea 0x544419882f1356) (w 0x4443208663027e 0x36320a8c1070092 0x7bc33f80fd07ca 0x290414581cb096a))) (q (q (w 0x38e44298bc70b52 0x216442d88571db6 0x43c3cc877705da 0x1244be84f31f82) (w 0x2b60a88107015a 0x14d4088802701a5 0xafc5db833a81a7 0x3640f3862719a6)) (q (w 0x14d4088864110b6 0x3f653e8c9e81b3 0xcec8288b630a11 0x14d44bc825701fa) (w 0x413408880d301b2 0x12405680d301b2 0x3c19d40d3818a 0x25e407e82790016)))) (q (q (q (w 0x209c41982ed1072 0x9c29a80ad01a6 0x2b60248111018a 0xe2a033c28b00cd) (w 0x38442986d902ba 0x370c3fd806710c2 0x27c0f3806b00ea 0x216442d8855047a)) (q (w 0x1e6429d86410772 0x44429c8c4f12fa 0x370c070908081a7 0xbb453b806b0232) (w 0x14ec0008805047a 0x3660888539189e 0x455d89870231 0x2aec44240fd8a76))) (q (q (w 0x34c09080d901fa 0x40443040d38a76 0x79c03580671b86 0x216442d809f047a) (w 0x25f43cc853b0c82 0x40484040d98222 0x29dc03581191b86 0x14ec000823d05da)) (q (w 0x34c06c88050222 0x3052069c049015a 0x10642ed40d99c3e 0x9c007800b04f2) (w 0x30542a58a0c81fb 0x334c2ed82ab17a2 0x46c418410181fa 0x14ec06988271066))))))) (q (q (q (q (q (q (w 0x2b60248001015a 0x4443c28c6b1035 0x42a069c0ad0092 0x93437581f50a56) (w 0xba40f880d3020f 0x259c37582eb05ce 0x4fc5fb824d03ce 0x44432080010106)) (q (w 0x34e11e86630092 0x252418e895307a1 0xafc60b809f00d6 0x444069801d03ce) (w 0x413407840d3815a 0x34e056880501a6 0x29340168a3d15c9 0x189c490853519a6))) (q (q (w 0x3c41778c1481e3 0x41f400d410b81fa 0x42c82680ee8037 0x31402480ad01a6) (w 0x14ec04140d38222 0x20cc00088c70232 0x209c024883103ea 0x99c2ff408381a6)) (q (w 0x9741fd87a31b62 0xdc38285ad06f2 0x26ac31b86e50ff6 0x2b4088882f01d2) (w 0x20c40fa8833047a 0x20c41588270092 0x14ec08c408381a6 0x3bc04188c681df)))) (q (q (q (w 0x20c40fa88330002 0x20e06988270092 0x209c041810b118d 0x31408880ad01a6) (w 0x1c545fd80498092 0x3aa024c0490222 0x20e29b832b1892 0x1fec570836b01d9)) (q (w 0x3c2c855800b0106 0x1e5c6a084650fba 0x9c42a885310c2 0x1241958b11018a) (w 0x2a041c1110a6e 0x42ac66e87fb01d6 0x260c3f7806b03f2 0x236401b8d4118c6))) (q (q (w 0x9c1dc907d1116 0xcac5888587018a 0xbb408885370092 0x2002041c083015b) (w 0x313464a836b0dca 0x119443d84af1a76 0x34e088804900d2 0x2234075c10701ed)) (q (w 0x286440181f501a6 0x20c2eb8641006e 0x1fdc08880490cc6 0x169c4f88ae081a7) (w 0x17bc2f680c70af2 0x58c06d82330206 0x33fc0358451150e 0x215c42a8edb0016))))) (q (q (q (q (w 0x124062802710b2 0x2864126800f01a6 0x1ddc5fb8967006e 0x31e041811109e6) (w 0x1ac2f6823314ed 0x14ac31b8cff0b4e 0x12440fa84f30eee 0x20c02480c711ae)) (q (w 0x18643ec40c781a6 0xfbc39b8717084a 0x1e5c25a83551e26 0x21844298d411c12) (w 0xee442c88551db6 0x3ac45040ed9432 0x235c17681110c82 0xdc50c80ed01d7))) (q (q (w 0x20c06380490bae 0x1ea45bf408381a6 0x2bec34040c78772 0x15bc62f80c70a72) (w 0x1ac54340d38136 0x17bc66f823307a2 0x3be2b780ed849a 0x12404180d320fd)) (q (w 0x2dfa041c111018a 0x44402483b9071e 0x11645068c8881ef 0x3dc29a8cd314fa) (w 0x9c03480fd1a56 0x3de0248111018a 0x44464b838d116d 0x25fa07ec049018a)))) (q (q (q (w 0x1f745328789165a 0x31443d8d4108ca 0x37c2083c1110092 0x62c6108789043e) (w 0x41a085c8df189a 0x21544308853096a 0x1241c780fd01ee 0x3dc40540fd8106)) (q (w 0x42c062410785da 0x3f2085c1110092 0x1da07ec083020e 0x117203bc53502a6) (w 0x19745518409055e 0x17340fe86291bd2 0x1f7423281a7165a 0x3b46a087970af6))) (q (q (w 0x214c4308d97004e 0x31402480f700ee 0x3f404188550222 0xbb4000801a820f) (w 0x3dc07e807711ae 0x44406280490106 0x8fc4e34001820e 0x18a40328ce68037)) (q (w 0x32413c84190c1a 0x196013800f0016 0x1a40808d2b18fd 0x31407780650136) (w 0x44402480010036 0x337c1e840018106 0x600087f280cb 0x24ec27c86531e15)))))) (q (q (q (q (q (w 0x28c12740778772 0x14e484883d10107 0x2dd455580d319be 0x2acc03b856f1536) (w 0xf4c051899a80ef 0x1aec0748b7d1bda 0x2b43fb40c980d2 0x1f745ef90a8815b)) (q (w 0x21840768d410af2 0x12400080770192 0x2b408880c5004e 0xdc50c80ea81d3) (w 0x403b80c90bae 0x44406280270092 0x149203bc0e9015a 0x14e484883d10106))) (q (q (w 0x2aac0698cdf153e 0x1dc2b78a9b16ea 0x1240008111018a 0xd2c125899a80ef) (w 0x69c2e08df10bda 0x2944085904714ca 0x4440628027071e 0x120405340838092)) (q (w 0x173425e89c5120e 0x1f740d38bdf165a 0x3b46a0857b0af2 0x214c062880b1b2e) (w 0x4088808305ae 0xbb4024807701ee 0x20e03b80f71016 0x344c0488a6f035d)))) (q (q (q (w 0x28c56382cf0376 0xeb41e881a70a4a 0x2aac6458d3514a2 0x2a6c00e815b1672) (w 0x1dc041856f0136 0x408880c5004e 0x2fec000c7f30092 0x45c08880010e2a)) (q (w 0x8f412980328003 0x3f6460a401d87be 0xce04088b2804f 0x12606580c10291) (w 0x372a006c0010019 0x2040198a7718d6 0x1fdc3fc8bf712ce 0x1fcc00682f50002))) (q (q (w 0x42d47b88bfa8003 0x45c17a800102f6 0x22c2006c2d30003 0x359a019c89f178e) (w 0x2294453875113de 0x1de4be87b7108e 0x2019c0331155 0x7fc000408384e6)) (q (w 0x28e10180008123 0x2053c7a70001 0xb9400040ad825e 0x31600681fa8183) (w 0x2064c00d04d1 0xc0c00040cb8602 0x3a616f800081a7 0x2075c2e30001))))) (q (q (q (q (w 0x4d400040ed84f6 0x3de595800081df 0x3c8207ec7670001 0x2f540004101801a) (w 0x42e6018000820f 0xbfa087ca150001 0x4ac0004111801a 0x4667108000822f)) (q (w 0x208dcd290001 0x349400041219a46 0xe00680028257 0x2097c00d1a15) (w 0x2cf400041359bea 0x526006896a827f 0x20a8c00d04e9 0x34135400184fe))) (q (q (w 0x57e006894282a7 0xba0b4c00d04b1 0x34029402f801a 0x4fc26e8980801b) (w 0x2dc71885fe80a7 0x305205ac0dd016a 0x3acc2fc413f893e 0x227a0b9ce31109a)) (q (w 0x2f1c426418196e2 0x1aa44124189908a 0x63604181a68317 0x14343a98b5510e9) (w 0x73a0c7c7fb17ee 0x64e7a282490ef6 0x14ac0328ccb07a5 0x66e0c58836832b)))) (q (q (q (w 0x3c040a4807d2055 0x212203ec0e70dfe 0x334a0a4c8470312 0x44286413f827e) (w 0x465fb896702c6 0x1fd20c4c69d06c1 0x3a4c82241ad854e 0x6be42688a1114e)) (q (w 0x21120dbc58909e5 0x79c77c82c5021a 0x43627e894f16f6 0x20142c3866303d6) (w 0x8f447e88008377 0x13f44a781eb037f 0x38b478041c18fea 0x7040e4c83309c2))) (q (q (w 0x1a840dd82db0fea 0x86c5e641bb89e6 0x22e20ddc1bb178a 0x8f45bd822d11fa) (w 0x704049886c8383 0x1c427e894f0fea 0x12ec1be40938a6e 0x1d4309872b1ef6)) (q (w 0x3be44e5869f033e 0x2dec17d82f7045a 0x13f44a7810d047a 0x38fc10083b9100a) (w 0x388c0ac8014839b 0x23f477c89cb105e 0x253c11e8b7b045a 0x7243fa82db09fa)))))))) (q (q (q (q (q (q (q (w 0x1a840e682db0fea 0x69c0e3809309e6 0x560f585870122 0x1dc01980d70291) (w 0x6bc5e388008067 0x13f44708077100a 0x560dd81eb002a 0x2012048c15302c5)) (q (w 0x161c3318093821a 0x246048845081af 0x27c14582290501 0x71c40281e7047a) (w 0x408c81a70162 0x13f471f894f01ae 0x29d44a840d78a6e 0x35e00a80d6821b))) (q (q (w 0x67c0acc1d5017d 0x2f140ddc20b0b4e 0x1d4058869b179a 0xa2c04f800100f6) (w 0x20144be879903ce 0x35e00a80d71c7e 0x1fd44008fdd0599 0x13f4279894f0d42)) (q (w 0x2e7406780c0839b 0x411426f88ba819f 0x61c0bc880108ca 0x20da0e7c2db01ce) (w 0x7340e7882f1eae 0x13cc47086a10392 0xb6c3fa80cf09fa 0x3a7a067c01501ae)))) (q (q (q (w 0x278a06bc5a10376 0xcc0d785a902b2 0x2c47bd80d700ee 0xa2c543800100f6) (w 0x1e6447081e7047a 0x25f427e824d1c7e 0x201406780150a6e 0x402480c081af)) (q (w 0x5fc3f885a10442 0x3532024c17b0a6e 0x38f440441599c2a 0x1e642d4823d1002) (w 0x12403b81af12fa 0xb6c3fa81c902b2 0x1edc47086a101ae 0x33c4be84fd09e6))) (q (q (w 0x2c47814015802a 0x7ac11480498002 0x1c1c04b81bf019f 0x2a1c03d81e70516) (w 0x8f427e894f049a 0x311c00640d792fa 0x1e6405f85bf0a7e 0x253c5bd823d12fa)) (q (w 0x37c14c415989fa 0x56410b819f1b62 0xa2c27e894f16f6 0x934543807503ce) (w 0x1fec0e380cf047a 0x4641928841034e 0x211441e8ac31cce 0x2a1c035807b01ae))))) (q (q (q (q (w 0x54320853700b6 0x1d144b3824d0cc6 0x253c01b87a317ee 0x8f40f3828b09fa) (w 0x5664fe810081bf 0x23f404b81af841e 0x37c41788250366 0x13f44a787070b0e)) (q (w 0x25f411e81e70516 0x7ac05c82ca81bf 0x47c000850d1082 0x211c00680b1016a) (w 0x190454380d71c62 0x1e8c1268663002a 0x8f40f3828b006e 0x494024400d81be))) (q (q (w 0x23f43a5809703d6 0x20bc41288310366 0x8f414580df001a 0x13f4383894f03ce) (w 0x27f4097400d92fa 0x3440240498422 0xbec7e38880801b 0xf445080710a1a)) (q (w 0x25c38288fd0382 0x1ec0f382c10e0e 0x253c4be823d013e 0x1ec06780d789fa) (w 0x79c04b82c1013e 0x25f43838537047a 0x33e3fa84fd129e 0x1a5c02086d70189)))) (q (q (q (w 0x2dec11782fb05ee 0x20e40d9823d012e 0x253c067882f104a 0x161c4be84fd0e0e) (w 0x226403388a0819f 0x7ac058800081bf 0x37c0d988fd1e06 0x25c54382c100f6)) (q (w 0x1c1c126823d03ce 0x13f44a7897d0f32 0x1ac25c8e808377 0x27c55282290b8e) (w 0x21347188149108e 0xdc50c81bb108a 0xdac81c88288293 0x2a9418f83bb045e))) (q (q (w 0x26ac2e38a41047a 0x209441888390366 0x1e644a78149105e 0xdc4be84fd1432) (w 0xa8a067c641019e 0x4020a4c25b0582 0x3dec36d8d5f05f6 0x2e141b58b490d2a)) (q (w 0x1d40388cdd110a 0x2440358e6f00f6 0x253c41988ad0b0e 0x4c00241bb89fa) (w 0x1601a88a30046 0x238435081490376 0x13f42798967129e 0x226c45684e117ee)))))) (q (q (q (q (q (w 0x14dc00680cf1092 0x302006c0150c82 0x31ac40c401383d6 0x33e0d98e17139a) (w 0x2dec009c2570025 0x5fc0c180cf0552 0x1fd416d80e7030e 0x13cc35084fd129e)) (q (w 0x5400688050fe6 0x342de8bc4801b 0x24741328f7a802b 0x171a067c8a51abe) (w 0x23f4067817f84be 0x52427e894f0dce 0x278a067c4f30d42 0x24405a80e30472))) (q (q (w 0x2fdc4b384510e96 0x13cc35081491386 0x83c0c0829c8307 0x60c11287430d52) (w 0x13f447085d7019e 0xf8a067c4f31386 0x9946af80e313c6 0x247435481c7054e)) (q (w 0x227c44c81a7058a 0x1cc53a8149019e 0x1a8427e894f0cc6 0x169c5e2418789e6) (w 0x88c54341bf8c6e 0x156451241c18452 0x38c412681c10a8a 0x72642284fd11c2)))) (q (q (q (w 0x16c5438f2b1079 0x7042a4831f0392 0x21147188847037e 0x13f4470824d030e) (w 0x5600680150fe6 0x2dfc0c3c09d00b5 0x69a0dfcdef0fe6 0x5fc0e4c7e71fb6)) (q (w 0x7360d986e700de 0x7243a1852b00c1 0x7340c1806f044a 0x253c32085d70366) (w 0x13cc4e184fd11c2 0x1fd433180731002 0x540df87f300c3 0x406200ac00d0a6e))) (q (q (w 0x2440a482a700ea 0x259c45882c50d52 0x6cc27986a117ee 0x2fdc4b38090837f) (w 0xa9c06e80588123 0x161c048807b1fba 0x72627986a10366 0x1aa46aa8f45054d)) (q (w 0x13cc350902b0292 0x6fa0e6c0750102 0x7262c380150392 0xdac5a482fb13c1) (w 0x71c733888907a2 0x7240d388710292 0x1ac03d808100ea 0x540d981bf0122))))) (q (q (q (q (w 0x3429b811b0b0e 0x22a0e4c4f30d42 0x126c325808b86b2 0x69c30982c5038e) (w 0x1edc0e4889f1142 0x46c00a85d712fa 0x19320e4c537001a 0xb143db864b0116)) (q (w 0x1edc7f5864a8117 0x35fc0c5897d0466 0x540e489eb106e 0x28bc815418b801a) (w 0x11c3258841174e 0x36c429e85411aae 0x3120e4c84b036a 0xfc40e48231008a))) (q (q (w 0x1bb406487eb0bf6 0x8d46af8d550dae 0x11440b18a870166 0x1cc44b3824d0b0e) (w 0x253c4be87b717ee 0x32627989c309fa 0x21041e8836b1691 0x1ec74080591cce)) (q (w 0x3acc17b80c900d6 0x2114412884d1096 0x952064c0150316 0x97c0fb81ef05e2) (w 0x229c29585c71982 0x6cc0b684fd11c2 0x67a0c5c4f30d42 0x7bc295869b1982)))) (q (q (q (w 0x24405a80e303ee 0x13f447084510dce 0x1a840d9816d1386 0x7dc22b416d89e6) (w 0x1b9c05a80e303a6 0x13cc4e184510e96 0x13f447081b30a8a 0x270c05a80588393)) (q (w 0xa9c0b6807b09e6 0x13cc350818b058a 0xf4c438416d8366 0x72418f806b0102) (w 0x5b40c088a50e02 0x5b627e88e10bae 0x184c35482390115 0x175c0b6889f1142))) (q (q (w 0x10c4f0416d92fa 0x18dc1b481250b62 0x5b43f940438dce 0x2f4143800282db) (w 0x6d400c85c68007 0x11440b1814b0006 0x270c2fd8bf712ce 0x13bc740400389e6)) (q (w 0x3acc423800300d6 0x20940b9884d1c62 0x13cc4e1816d108a 0x2f600a800d0192) (w 0x39c3fd8c4d0321 0x6cc15182a9057e 0x3c02064c4f30d42 0x3d741a9832f03aa))))))) (q (q (q (q (q (q (w 0x6060d987010a8a 0x118431e831f18cd 0x39c3fd8c4d08ba 0x1fea0c5c1b301b6) (w 0x151c3c585591cae 0x3c0a0c8c4fd11c2 0x1ec34782c31aaa 0x161c048894f00ea)) (q (w 0xa9c064825b04ca 0x1a8427e88e10316 0x1f920c5c1b309e6 0x20020dac06f1fb6) (w 0x2f46f780150316 0x62e3f98537001a 0x726048852b0391 0x73e27e88e10075))) (q (q (w 0x77603581d78366 0xa140e589e30085 0x143415382a90172 0x41142e383530326) (w 0x77443588730a56 0x72403d808100ea 0x238432085d70366 0x200427986a109fa)) (q (w 0x74c0f780168087 0x20ba00bc74b0dce 0x17c20c9c06b039e 0x2cb41e0858f0b4e) (w 0x5c0c98df91052 0x1c042ac83530c36 0x20e44d581b3208a 0x270c021882f1062)))) (q (q (q (w 0x13f427988e1142e 0x190400a85d70316 0x3c9200ac00d017a 0x641a981d30d3a) (w 0x10e2e382fd045e 0x1d2a00ac0150fe9 0x3f7415340bd861e 0xb6c07384f30d42)) (q (w 0x3120c5c7f50366 0x834022819393fa 0x1d2c373816503a2 0x5962c382db01ce) (w 0x64418f83d30ff1 0x1dfc39181810bee 0x20403a8f7b0d3a 0x37bc0b2806b00f6))) (q (q (w 0x99412d818b0c82 0x1a8415382a9057e 0x13f4279896711c2 0x39c2eb81b317ee) (w 0x14dc00a82db0fea 0x3d720b2c801001a 0x27bc29582c50396 0x1cc0d3418b8bae)) (q (w 0x1fe40c581dd1fb6 0x2047bd877f20ae 0xa9c1548265017a 0xb6c3fa80e70366) (w 0x13cc35084fd11c2 0x5400681651002 0x894049400d8fe6 0x2446b786630b0e))))) (q (q (q (q (w 0x1d8444f40158b0e 0x160200ac0151136 0xafc32c82a701b6 0x18d40d1867b189a) (w 0x196c6ba865c8127 0x1fec78082bf1d82 0x13cc35081b30126 0x170c400863518c2)) (q (w 0x5600680151c96 0x1c12049c1a51d3d 0x35a05ec1ab0472 0x6cc0dd41658a6e) (w 0x59444d8bf712ce 0x14dc00a809303d6 0x2dea00ac00d0506 0x8f448182c3035e))) (q (q (w 0x20bc41981b30127 0x1c1c0068283002a 0x161c27e894f12fa 0xd4c12440158fea) (w 0x41142e381f702cb 0x44c5bd83b904aa 0x80440289030586 0x253c4be87070ba2)) (q (w 0x62e0d984fd11c2 0x157c540824904a9 0x2384822835303ee 0x6460d985c709fa) (w 0xce03b8033100a 0x83c0c880750325 0x240c1618b7b0306 0x13f44a7897d0e0e)))) (q (q (q (w 0x1445640778366 0x62c019864100ee 0x23844a782830366 0x174444f400589fa) (w 0x8f448182c501be 0x1e6438380051136 0x2dc2ff400592fa 0x4944f182650552)) (q (w 0x157c11e8b7b0e96 0x20c44d581b3208a 0xa0c002882f1066 0x1a8427e88e1129e) (w 0x543fa84f31386 0x6cc3824005801a 0x13f44a7822c802b 0x11470980c48067))) (q (q (w 0x32412b80c0808b 0x14dc00a81eb1bee 0x32413289e080ef 0x3414185371892) (w 0x8d411c807500f6 0x200403b85870122 0x99410c40b7800a 0x357c6aa8f7b1e8a)) (q (w 0x341418077016e 0x24403a84f30d42 0x56203bc5871002 0x1d0c16180b785f6) (w 0x6fc27e894f0366 0x37402840c98b0e 0x8e411a89e100a3 0x1ec03a80770192)))))) (q (q (q (q (q (w 0x161c00682830122 0x200427986a10366 0x17b42cd83d080ef 0x1de03b87f28193) (w 0x3e0c0f582330029 0x14dc40080771416 0x1b740804077800a 0x1de03b87f481bf)) (q (w 0x4066308b050ca5 0x604295820f0189 0x1a7436d87230f02 0x14403d80810d2a) (w 0x10432081b30bae 0x543a580418fe6 0x13cc35084fd11c2 0x1403b816d1002))) (q (q (w 0x1447dd81c8818b 0x13cc35085d70506 0x8d47d941598366 0x3140ac89ab0472) (w 0x34141816d0c82 0x13f447080050bae 0x31640081b300ee 0xa8c02080cf1c29)) (q (w 0x1d2c0f580c104ae 0x1a8427e88e1002a 0x10633181b309e6 0x7240408f890ca5) (w 0x175c32087f318c2 0x33c3f941598466 0x314331804102b2 0x1400688010366)))) (q (q (q (w 0x2d46d8404180ee 0x8bc22881f703de 0x270c27e894f0066 0x654740403389e6) (w 0x211c27e88e100d6 0x10c11a8db0818b 0x10e2eb82830c82 0x10c0b98eb30005)) (q (w 0x58c01980b50296 0xa0c42680c508a2 0x13f44a78bf712ce 0x209442284f31386) (w 0x171a001c8471c62 0xdac18f85950382 0x1ac74083d107a6 0x285c12682830066))) (q (q (w 0x38c4412884509fa 0x642a44033908e 0x2d40a5869b1b62 0x2fdc4b3845102c6) (w 0x13cc4e184fd11c2 0x89412f85488033 0x8d46af8019044e 0x211c00186630066)) (q (w 0x10442288251c62 0x1403b84fd11c2 0xaa2001c00d0506 0x6cc00a80058026) (w 0x1a8416d80e71002 0xc3fa87f309e6 0x1a841878f00801b 0xb6c40081b309e6))))) (q (q (q (q (w 0x7ca009c0030fea 0x4c41781b3061e 0x3400187f51522 0x36309808a8007) (w 0x4e6268d4b14d1 0x6603780590fd9 0x361408b805912f5 0x312400981bf0032)) (q (w 0x24403580111406 0x143406e80db0b0e 0x40c33e87f90206 0x200428680e70ff6) (w 0x4e29b80030206 0x1fec2578ab1184d 0xdac4158b5502ce 0xc08185a513d2))) (q (q (w 0x32200cc5371892 0x54373823300d6 0x56417801903d6 0x16941cb80ad0259) (w 0x280c37381eb1bee 0x1d4c00a85370006 0x66009882f17ee 0xed4019c16b0895)) (q (w 0x106414882f1d8e 0x37dc2d280d5072d 0x10e29b8a0301d6 0x357c15182650d35) (w 0x1fec021819b1c2a 0x6403c807f0082 0x1a840a480151052 0x13cc3a2875311c2)))) (q (q (q (w 0x20bc0d98bf709fa 0x63a009c0030026 0x21041b58167156e 0x58c0358e6707a2) (w 0x20f44b387531892 0x2094426867d17ee 0xc08185370026 0x25c17b80488027)) (q (w 0x228444d808d01ae 0x564be87070b0e 0x33422e8cdd1899 0x280c0388be90016) (w 0xbec11e80de8033 0x640df88051ef6 0x36c27e894f0b0e 0x58c035850d01ba))) (q (q (w 0x2fdc4b3875b0ff6 0x3c0a00cc1b30206 0x1060a4823d012e 0x540d980191cde) (w 0x440b180dd00ea 0xc08185370a1a 0x25f43838bf712ce 0x13cc35084fd129e)) (q (w 0x25c05b40158026 0x20cc0d98149047a 0x161c00a882f1072 0x13f44a7897d0e0e) (w 0x1fd400984f30d42 0x14dc0758a0a8027 0xb0414f8f02802b 0x240c11e8019812e))))))))) (q (q (q (q (q (q (q (q (w 0x10440240439136 0x1c1c00880430366 0x1a8427e894f12fa 0x5428680dd09e6) (w 0x1fcc00181030026 0x157412440118fea 0x1512009d0450b8e 0x238401a870102ca)) (q (w 0x200a00ac1b309fa 0x75c00a81b30026 0x143433e84fd11c2 0x259c0b1807500d6) (w 0x44400810317ee 0x5942e340358006 0xd4020c86b208a 0x13f447088010366))) (q (q (w 0x58c03a850d0cfa 0x40c0088bf712ce 0x18201ac7f30006 0x6cc33180cf0202) (w 0x1060d980408087 0x24a009c1b30025 0x10c00a80130292 0x1d440081b30082)) (q (w 0x143433e816300d6 0x1bac4be87070206 0x1ddc12686ff11ea 0x754042401389e6) (w 0x49411286a90e86 0x13cc3bb90451386 0x6cc0a4817f03de 0x353a00ac24d0dfe)))) (q (q (q (w 0xb1448e82a704ca 0x8bc11e8d5f002e 0x1bfc3758149002a 0xd4c0bf81f7049a) (w 0x171c2798777208a 0x20bc41889ab0366 0xc01a86630026 0x240a001c7f50022)) (q (w 0x370c4368c0d0032 0x14343ad80dd0ff6 0x1c1c040807b00d6 0x93437588f512fa) (w 0x93437f80048023 0x2f411b822a800b 0xa9c7bd8285000a 0x1bac37f80510552))) (q (q (w 0xb042634005849a 0x1ec03a89e104b6 0x1cea009c1ab02ba 0x11343f5842d06a2) (w 0x2e405d8c47098e 0x29742d685ab0026 0x2fdc3a280050452 0x1fec402815d0206)) (q (w 0xc008806b1b86 0x1dfc0ce819e800b 0x40298812802b 0xa64058810510ca) (w 0xb042e880151ef6 0x15c4818761012e 0x1e64383808110da 0x40c12688f512fa))))) (q (q (q (q (w 0x355c00a400182ba 0x313c07082c11106 0x44c4818761012e 0x46e180051146) (w 0x14e4001853b0022 0x1e64383807b00d6 0x357c115400192fa 0xa9c0a482c313c6)) (q (w 0x4c10b8a5c800b 0x1ec7bd80050452 0x57412686ff0dd6 0x2e44fa84c6800b) (w 0x14e41c4815d000a 0x23d43ad89f8800b 0x1ac0028011849a 0x73411386a8800b))) (q (q (w 0xa9a009c08110e2 0x281c4f78017844e 0x4c008800502ba 0x1c1c37f80010712) (w 0x14e4001897d049a 0x5246af400180d6 0x8c411781f70d36 0x114407180dd0dfe)) (q (w 0x3292002c24d0dd6 0x25f43838005053e 0x27c451400588a2 0xf41174005800a) (w 0x11c85e89e08023 0x15cc2f685a70b26 0x1cc0d482230aa2 0x4e11c82350466)))) (q (q (q (w 0x4c118814913c5 0x14e400280110472 0x37401b8a190dfe 0x23d40b186eb01c6) (w 0x44018451049a 0x63fa87f30006 0x302435c870701e9 0x3c8c07940058286)) (q (w 0x259440940139a6e 0x219438386b91afa 0x1fec009818701ea 0x1600280db01ce) (w 0xa009c09d0929 0x1600087f3000a 0x16f472686111189 0x1404088712056))) (q (q (w 0x16f459c80010fe6 0x42002c0030002 0x93422886eb1382 0x1401ac7f30033) (w 0x1fea002c7f320ce 0x4014592403d87da 0x1c847bd83ff188e 0xb043a28799002a)) (q (w 0x79c5fb897d0586 0xf4402801580f6 0x19040a687fb018e 0x1fcc00180010a76) (w 0x2012020c0050772 0xc00085650266 0xf4021c041000a 0x1d8400a40478fe6)))))) (q (q (q (q (q (w 0x14ec0238805002b 0x141dc87f30006 0x5a023c0430ff6 0x27d41268d6f0dfe) (w 0x22244b2841a802f 0x934286870f0282 0x1fec0738047038a 0x1fcc00280410086)) (q (w 0x63fa80030002 0x1dbc6af852d0c35 0xec400840059aae 0x10612684510dd6) (w 0x8bc118820d0089 0x8c415085fe8087 0x2a2c29481eb07e2 0x93437587591e7e))) (q (q (w 0x2022022c4f31386 0x119440589f50936 0x11606d804501e6 0x355c088825b1ef1) (w 0x11e44588b116da 0x8e400680051111 0x140238872800b 0x40c11a8239008a)) (q (w 0x1bac4e181630022 0x25f427980e312ce 0x14ec2288bf7049a 0x10401e85d70b0e) (w 0x1601a80010006 0x1fca01ac5990181 0x163f99067000a 0x8c200cd0670031)))) (q (q (q (w 0x106160829f13c6 0x4411c800d1011 0x1bac228897d0a76 0xe242eb880b049a) (w 0xc00c90670a72 0x163f980050002 0xfc42ff82a10085 0x1fec6de8ab50a52)) (q (w 0x37407380e302c6 0x259c37589c301b6 0x2fdc12684f308a2 0x36f401e400d8b0e) (w 0x12006c00d0a72 0x4603580031b86 0x1fec40283b90029 0x14006853b0022))) (q (q (w 0x3abc302400d8006 0x202c1f8896d0a52 0xd6c04d8ab517d2 0x114406d80e70ff6) (w 0xc0008005001a 0x3f6c09b8b06802b 0xee43ff87d5096a 0x15bc0ab880b0ffa)) (q (w 0x1fec2c3853b16ea 0x443fd80e7002e 0x14006801500de 0x1fb2000c0030002) (w 0x5c22840118372 0x1fec073800d0712 0x1400085391b7a 0x32c3fa87f30006))))) (q (q (q (q (w 0x79c3cc80668003 0x1b7c554400392fa 0x1994097806d10f6 0x53c5578c6b0b66) (w 0xbec4d387e710f2 0x79c11e828b00ce 0x1e6412686eb0c82 0x19a4000400592fa)) (q (w 0x2006c00117f6 0x1674060401597f6 0x13cc0c28178802f 0xb6c3fa80e702f6) (w 0x540008715001a 0x606987f30196 0x15c0f3801d12d1 0x2002006c2010a76))) (q (q (w 0xca00ac7f513be 0x181c0604019864e 0x2c05180fd003b 0xd433640338256) (w 0x4313843f014e 0x40fc02580ae806b 0x416416881db03ca 0xd400480d9020e)) (q (w 0x10fc0198c3b0186 0x2122004c0010c4e 0x125c431884300c6 0x95c053805d00d6) (w 0xafc2cb85990182 0x19bc82c866d028e 0x10fc09c86270332 0x30ec0618bfb1fbe)))) (q (q (q (w 0x1252004c0090002 0x189c6fc8a310426 0xce0008bfb0272 0x1c1c40282131205) (w 0x24081813b0d72 0x2fec01981390c4e 0x461d80c31fbe 0x166400e84ac8013)) (q (w 0x4313866d0b2e 0x20424b87f4803b 0x189c82c82bf0ff2 0x95c5fd8fdf0272) (w 0x30ec06180010bb6 0x40c28640338002 0x1c01980d9003a 0x10fc0618fdf0012))) (q (q (w 0x45fd81391876 0x166450d80c0800f 0xb443368083020e 0x189c3678d07182a) (w 0x32046764009887e 0x30ec0618009000e 0x2942003c0010196 0x30c00480071832)) (q (w 0x431380cb1876 0x2ccc00b8120800f 0x1ef45fa80fd01f2 0x369a00bc0010826) (w 0xc7410080010a66 0x19bc338862d0b86 0x48407c401d8002 0x72019c533009a))))))) (q (q (q (q (q (q (w 0x2fec0038001003e 0x841004017802e 0x45fd8007002e 0x1fcc04084e8802f) (w 0x1c7ee823d0ff2 0x5c081880517f6 0x1f47408142802f 0xc7c199874711ea)) (q (w 0x1fcc6b08da30352 0x763fd80010a66 0x39bc42484e111a5 0x1ffc3fc86551066) (w 0x21c201acbfb1fba 0x23d43db88db0c9e 0xc7c19987470e7a 0x6f466b82e10ab2))) (q (q (w 0x740858119034e 0x39c401a85330fe6 0x400b87fb1fbe 0x5e5fd80071fba) (w 0x4068801f1c8d 0x7e0108032803b 0x4a00ec001003a 0x3f7c3f987f90102)) (q (w 0x3f745fd8017003a 0x40be4013800e 0x760148012802f 0x20427684e50929) (w 0x863f987f90fea 0xce11e90670929 0x69a010cfdd0041 0x147c14a84e70dee)))) (q (q (q (w 0x85408e85ed0a4e 0x3f7c09380210b7a 0x40098017003a 0xca003c0cb000e) (w 0xfda009c8051fbe 0x83c14589b90152 0x236c53586bf03d6 0x8f429d80010102)) (q (w 0x1fcc00987f9100a 0x2fec000801f1fbe 0x5c0b789c6802f 0x400f85330c82) (w 0x4e5fd8012802f 0xc640d3857315fd 0x14cc08d863f0c3a 0xfc48338b78803b))) (q (q (w 0x3f747388013003a 0x1fcc0038bfb002e 0x400f8fdf0ff6 0x14cc1b3808e800f) (w 0x15a009c00100aa 0x148200bc7f31812 0x42d426981351202 0x76000805502f6)) (q (w 0xc742b9818d1339 0x46c3ac815515fe 0x154009801d002e 0x14cc00f8fdf000e) (w 0x24440040078002 0x5d2009c0810fea 0x161c00940178466 0x1c5fd87f30ff2))))) (q (q (q (q (w 0x1a8400c88008027 0x1fd400cc7770e82 0x123200ec8db0d7a 0x236c35e87f50032) (w 0x4c00387f904c2 0x4f419940198fe6 0xc9c15386fd0e8a 0x31ac7ee88010366)) (q (w 0x1fd47c887f91fbe 0x6454882db216a 0x1e06580070026 0xfc40280630ffd) (w 0x3440240138002 0x290c6e7831c801b 0x2fd4457866f0c5a 0x8cc08180db132e))) (q (q (w 0x3402d867d1812 0x363fc80010026 0x135a00cc627004d 0x2fec006801f9fbe) (w 0x8602d87f8801b 0x1ffc40581891011 0x1fd43fe80e3022a 0x40c05980db17ea)) (q (w 0x2fdc33e8c09125e 0x411e88051556 0x2fec01087f90466 0x365fd801f001a) (w 0x1b9c0db828713c5 0x200440181a7038e 0x1cc60480dd01c6 0x14d4085810d100a)))) (q (q (q (w 0x2040008007001a 0x1fd45fd80131fba 0x10401740138ff2 0x16c37582350472) (w 0x29d44058803049a 0x460480dd01c6 0x4c3fc87f50102 0x4e0068bfb000e)) (q (w 0x1fe47ef801d0ff5 0x1fcc5fd800d0026 0x4e00f8029001b 0x1dbc5a8852f1e25) (w 0x355c76881150792 0x1ff40d885f306e6 0x286405c81291e02 0x131c39887450dfe))) (q (q (w 0x93401b858d157a 0x49c405880317ee 0x3f7c63580811fba 0x42d43fa8f910ff2) (w 0x40098a9105b6 0x32c3f9800d000e 0x44af8c14800f 0x225445d83b2801b)) (q (w 0x442189cd111a 0x1e06980068027 0x1b2c2298ce31ca5 0x32c357802d082e) (w 0x23fa00ec0010d62 0x32c00e85db0652 0x3d5415d401d8002 0x18446db401f8c9a)))))) (q (q (q (q (q (w 0x32343588809003e 0x1ac67740218002 0x16642ce822d0ce2 0x435880c103d6) (w 0x184400f8808804f 0x1fca00fc0010c16 0x40c08b8d8506e2 0x201400f8021004e)) (q (w 0x9407c401f803a 0x180c303866f1232 0x8600080ed0196 0x36146f38eef017d) (w 0x32e42d080a70b4e 0x1ae400f80e90042 0x4c3dc87070dc2 0x1c2c4dc86af0e12))) (q (q (w 0x8f4065801d1226 0x747ee8001100a 0x4e01480070196 0x10fc00481711905) (w 0x1c00080cb1876 0x4c46d140098026 0x4647f3833717fe 0x32c2998bbd133a)) (q (w 0xd0c24c40138002 0x32e408c80a7034e 0x429980130216 0x32c00480a48027) (w 0x1c1c37a80148013 0x20147ee8fdf1206 0x7600080fa802b 0x24a40a2802d1b91)))) (q (q (q (w 0x4c00e85bd0b06 0x39c44ca8808803b 0x65a00fcfdd0b7a 0x147c2c1851909ce) (w 0x31c08e801f0d76 0x4c00485bd003a 0x17a004c0070196 0x2a009c0010642)) (q (w 0x33f41e9810f165e 0x24bc0b084af168e 0x2efc48187ff0e1a 0xfe4232833f100a) (w 0x400380cb1fba 0x1fcc06d8450803b 0xeb4335860108c6 0x292c47b894700d6))) (q (q (w 0xcfc009801d1b86 0x1c0658dbd07f2 0x932009c0010012 0x3c419d401f82d2) (w 0x2014003862716ca 0x2400985351282 0x32c47540138002 0x2252009c8050026)) (q (w 0x26c06582a50662 0x78c41b40218002 0x119404d8021105a 0x245df8b4507f2) (w 0xfe4065809b1fba 0xe6a012c0070026 0x941778cf516d2 0xfe419f894719fa))))) (q (q (q (q (w 0x9600980070012 0x334c50784531419 0x9e0008069182a 0x5dc1208bad014d) (w 0x9c103800f0826 0x4c01285350242 0x4e00480070002 0x378c64089931741)) (q (w 0x6416881d91a0e 0x42e880070196 0x2400080130342 0x1fd40a887f2804b) (w 0x4c0128fdd0ff6 0xd8a012c0010196 0xc4232808911ba 0x70c16881e51a0e))) (q (q (w 0x19bc2688d471cda 0x29c4a580e50672 0x3b406c800f027e 0x1744313897919a6) (w 0x14d404a8fdf0ff6 0x1c06580250012 0x9400a80130002 0x242a00ac0cb0026)) (q (w 0x1d140a1833300d6 0x9623286fd12ce 0x32c012804f0fe9 0x1fcc00080070ff6) (w 0x32c0098fdf00d2 0x542012c007002a 0x32c013c7f50002 0x947ee87fb0fe6)))) (q (q (q (w 0xb42012c0cb0026 0x3407b80191712 0x5400980010196 0x2600480250a6a) (w 0x4c3fd80270fe5 0x2606580091fba 0x26004812717f5 0x1ffc3fe89911229)) (q (w 0x17c4e986ad1016 0xfe42328dc300d6 0x1c402823d0fe6 0x14cc038400d8012) (w 0x8f4001880a8027 0x4c29d8803100a 0x1c00486410002 0x20142d4808c8007))) (q (q (w 0x3a0a009c80b1006 0x47c1aa84670b66 0x1e5c04684511c12 0x1ffc40588050ffa) (w 0x14ec3f980550fea 0x340018fdf0ff6 0xe00080cb0012 0x1d442480051099)) (q (w 0x1fcc22889af0026 0x3f7c001824d11ea 0x14ec00480cb001a 0xc7c4ad81428007) (w 0x1942aa846500d6 0x1fec2b780ab02b6 0x400d80cb0136 0xc04d8fdf0fe6)))))))) (q (q (q (q (w 0xe00480070196 0x41c680ef0579 0x360038005801e 0xd045978381079d) (w 0x5dc71b80a7189a 0x406584130242 0x7c0094015801e 0x3f7c3f987f50002)) (q (w 0x32c0068535002a 0x360018009000e 0x14d41b380150d89 0x1c000800d000a) (w 0x2002002c0030012 0x1fd4006c001003e 0x102447f8aa28027 0x1ac66e8c4d040a))) (q (q (w 0xaa00ac0010196 0x2814405880102a6 0x3741618f028033 0x1ec3fa828b14ea) (w 0x9340f380870dd6 0x1fcc11e80cb0026 0x1ff2009c003100a 0x6e2c3800d0032)) (q (w 0x26bc0da80990fc9 0x23d4000845102d2 0xb0c020401f849a 0xec011806b005e) (w 0x38c00c880b1002 0x7c3fe8a7501ba 0x93427986eb0eee 0x6c29a80f71342)))) (q (q (w 0x268404c40198002 0x5a00dc00101ee 0x2a1c00580a70212 0x6c29a80152156) (w 0x35043ed8d851fb6 0x40658019049a 0xc00980050012 0x1fca002c7f3000e)) (w 0x1fd40658fdf001a 0xe0658003000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,16711401504),(3,206),(7,14698537099),(8,74961924144194459121156112),(14,614090803668842175270172737568),(16,596756922666763788887882203167),(19,819702964695597087),(28,8523409192380924551282),(80,40047740028864153322337664588296159264),(101,183),(105,159),(127,8117553767071521751154),(145,614088083253648096734506909810),(168,4206249492763375829023),(175,513438398019862546),(214,1396215943801389078),(219,126447595741234),(243,7583760416),(294,432),(365,704545),(508,127008090284239),(516,118211795902578),(523,118211661160562),(552,17594266599438),(855,8671010164368804855922),(895,3547447),(906,136904298446881),(929,3758489632),(1091,3758358545),(1145,968390482010357899),(1277,311),(1352,1761313),(1370,1040449725517127830),(1533,15033679905),(1656,1053962174002225353),(1920,11437373169657520111647),(1941,13893156879),(1942,127007485730951),(1992,10604380193),(2030,16644489273),(2138,10604478497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2536742 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x1abc01c80210039 0x400380cb0006 0x1401387fa800b 0x1606580031fba) (w 0x122447980a10021 0x2ad46788409082e 0x2014795845101b6 0xfe419f81e7110e)) (q (w 0x2600080cb0d5e 0x243fd81510fe9 0x32c0018fdd000a 0x163f98001000e) (w 0x1d0c22882270359 0x26065824d0dfe 0x406e815f036d 0x8d411c80090fea))) (q (q (w 0xc0028fdd0e86 0x3fa001c7f30196 0x48c000800f09a6 0x42d4548817b1e5a) (w 0x1c5fd87151f22 0x3c02000c0030002 0x440081b313f6 0x1c547ee87f505b6)) (w 0x1fcc065800317f6 0x1a6 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h23 h30 h32 h55 h59 h61 h76 h95 h104
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2536742 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3934 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1059,Z2083,Z2946⟩,⟨⟨(R u23 Z320 23),Z4127,(R u23 Z320 23),(R u23 Z320 23)⟩,(R Z1286 u81 81),Z2261,(R u63 (R u32 Z3268 32) 63)⟩,⟨(R Z563 u76 76),(R u127 (R u95 Z1592 95) 127),(R u63 Z2394 63),Z3596⟩,⟨Z781,Z1880,(R Z2696 u114 114),Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),(R Z2115 u97 97),(R Z2989 u50 50)⟩,⟨⟨Z384,Z4157,Z384,Z384⟩,Z1355,Z2311,Z3333⟩,⟨Z646,Z1751,(R (R Z2483 u104 104) u111 111),Z3649⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),(R (R Z2748 u119 119) u125 125),Z3832⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4040,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1196 32),Z2170,Z3071⟩,⟨(R u65 Z440 65),(R u32 Z1395 32),Z2342,Z3465⟩,⟨Z680,Z1790,Z2610,Z3719⟩,⟨(R (R Z964 u81 81) u87 87),Z1971,Z2783,Z3873⟩⟩,⟨⟨⟨Z275,Z4064,Z275,Z275⟩,Z1247,(R (R Z2221 u111 111) u123 123),(R (R Z3122 u123 123) u128 128)⟩,⟨Z528,(R u95 Z1485 95),Z2368,Z3536⟩,⟨(R Z747 u31 31),(R u98 Z1829 98),Z2655,Z3760⟩,⟨(R u82 Z1008 82),Z2020,(R Z2881 u55 55),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3938 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1072 u81 81) u87 87),Z2093,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z333,Z4131,Z333,Z333⟩,(R u18 Z1297 18),(R Z2275 u76 76),(R u63 Z3272 63)⟩,⟨Z621,(R u32 (R u30 Z1617 30) 32),(R u63 Z2401 63),Z3616⟩,⟨(R u32 Z791 32),Z1887,Z2706,Z3806⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3969,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u23 Z1141 23),(R u34 Z2125 34),Z2994⟩,⟨⟨(R Z402 u104 104),Z4162,(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3341⟩,⟨Z651,Z1764,Z2488,Z3668⟩,⟨Z917,(R u34 Z1922 34),Z2755,Z3840⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4046,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1202 32),Z2185,(R Z3092 u59 59)⟩,⟨(R u65 Z447 65),(R u32 Z1407 32),Z2354,Z3491⟩,⟨(R Z718 u94 94),(R Z1795 u97 97),(R (R Z2620 u55 55) u59 59),Z3726⟩,⟨(R u18 Z971 18),(R Z1984 u55 55),Z2793,Z3881⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4108,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1256 u17 17),Z2226,Z3220⟩,⟨Z532,(R u32 (R u30 Z1502 30) 32),Z2374,Z3542⟩,⟨Z751,(R Z1850 u104 104),(R Z2670 u50 50),Z3764⟩,⟨(R u82 Z1012 82),Z2028,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3945,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),Z2100,Z2965⟩,⟨⟨(R Z347 u87 87),Z4137,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u82 Z1316 82),Z2285,Z3318⟩,⟨Z631,(R u32 (R Z1631 u31 31) 32),Z2448,Z3620⟩,⟨Z807,Z1894,(R (R Z2722 u55 55) u61 61),Z3813⟩⟩,⟨⟨⟨Z139,Z3976,Z139,Z139⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u98 Z2145 98),Z3001⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,(R u95 Z1372 95),Z2330,Z3399⟩,⟨Z657,(R Z1769 u33 33),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3686⟩,⟨(R u23 Z934 23),(R u98 Z1948 98),Z2762,Z3848⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4054,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1230 u87 87) u96 96),(R Z2196 u59 59),Z3111⟩,⟨Z455,(R (R Z1441 u76 76) u96 96),Z2358,Z3498⟩,⟨(R Z722 u94 94),(R u34 Z1801 34),(R (R Z2642 u119 119) u123 123),Z3738⟩,⟨(R u18 Z981 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z2802 u114 114),Z3885⟩⟩,⟨⟨⟨Z309,Z4112,Z309,Z309⟩,Z1267,Z2235,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z554,(R u30 Z1509 30),Z2378,Z3560⟩,⟨(R u95 Z756 95),Z1860,Z2679,Z3774⟩,⟨Z1032,Z2064,(R (R Z2911 u104 104) u128 128),(R (R Z3918 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3955,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),Z2109,Z2971⟩,⟨⟨Z363,Z4153,Z363,Z363⟩,(R u82 Z1334 82),(R Z2300 u61 61),Z3324⟩,⟨Z637,(R u98 Z1736 98),Z2458,Z3639⟩,⟨(R (R Z826 u76 76) u96 96),(R Z1901 u97 97),Z2733,Z3826⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3980,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u32 (R u23 Z1187 23) 32),(R u98 Z2157 98),(R Z3013 u114 114)⟩,⟨(R u1 Z423 1),Z1381,Z2335,Z3460⟩,⟨Z665,Z1779,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3692⟩,⟨(R Z941 u17 17),Z1958,(R Z2778 u50 50),Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4060,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1236,Z2211,(R (R Z3118 u123 123) u128 128)⟩,⟨(R (R Z511 u66 66) u76 76),(R u30 Z1455 30),Z2363,Z3519⟩,⟨Z726,(R u34 Z1813 34),Z2647,Z3745⟩,⟨(R u82 Z998 82),Z2014,Z2871,Z3897⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4119,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1277,Z2252,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z559 u76 76),(R u32 (R u30 Z1514 30) 32),(R u63 Z2385 63),Z3575⟩,⟨(R Z772 u111 111),Z1872,Z2690,Z3789⟩,⟨Z1043,Z2074,(R (R Z2933 u59 59) u61 61),(R (R Z3928 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3935 u12 12) u76 76),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1069,(R Z2088 u33 33),Z2947⟩,⟨⟨Z328,Z4128,Z328,Z328⟩,Z1288,Z2266,(R u63 Z3269 63)⟩,⟨Z618,(R u127 (R u95 Z1595 95) 127),(R u63 Z2396 63),Z3602⟩,⟨(R u32 Z785 32),Z1881,(R Z2697 u114 114),Z3801⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z1130 23),Z2117,(R Z2990 u50 50)⟩,⟨⟨Z387,Z4158,Z387,Z387⟩,(R (R Z1363 u31 31) u59 59),Z2320,Z3335⟩,⟨Z647,Z1752,(R (R Z2484 u111 111) u128 128),Z3651⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),(R (R Z2750 u119 119) u125 125),Z3835⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4041,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1197 32),Z2172,Z3085⟩,⟨(R u65 Z441 65),(R u32 Z1399 32),Z2343,Z3467⟩,⟨Z701,Z1791,(R (R Z2615 u55 55) u59 59),Z3721⟩,⟨(R (R Z965 u81 81) u87 87),(R Z1979 u55 55),Z2787,Z3874⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3177⟩,⟨Z529,(R u95 Z1487 95),Z2369,Z3538⟩,⟨(R Z748 u31 31),(R u98 Z1839 98),Z2656,Z3761⟩,⟨(R u82 Z1009 82),Z2021,(R Z2883 u55 55),Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3939 u12 12) u76 76),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1076,Z2094,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z335,Z4132,Z335,Z335⟩,(R u30 (R u18 Z1299 18) 30),Z2276,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z622,(R u32 (R u30 Z1618 30) 32),(R u63 Z2402 63),Z3617⟩,⟨(R u32 Z793 32),Z1888,Z2710,Z3808⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3971,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u34 Z2128 34),Z2995⟩,⟨⟨(R Z403 u104 104),Z4163,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u95 Z1368 95),(R (R Z2326 u111 111) u125 125),Z3352⟩,⟨Z652,Z1765,Z2499,Z3670⟩,⟨(R u23 Z922 23),(R u98 Z1936 98),Z2756,Z3842⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4048,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1224,(R Z2191 u59 59),(R Z3093 u59 59)⟩,⟨(R u65 Z449 65),(R u32 Z1412 32),Z2355,Z3493⟩,⟨Z719,(R Z1796 u97 97),Z2623,Z3733⟩,⟨(R u18 Z972 18),Z1997,Z2794,Z3882⟩⟩,⟨⟨⟨Z300,Z4109,Z300,Z300⟩,(R Z1259 u17 17),Z2228,(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z534 u12 12),(R u32 (R u30 Z1503 30) 32),Z2375,Z3543⟩,⟨Z752,Z1852,(R Z2671 u50 50),Z3765⟩,⟨Z1023,Z2029,(R (R Z2907 u119 119) u128 128),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3949,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u30 (R u18 Z1087 18) 30),Z2102,Z2966⟩,⟨⟨(R Z350 u87 87),Z4138,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u82 Z1323 82),Z2294,Z3319⟩,⟨Z632,(R u34 Z1719 34),Z2450,Z3632⟩,⟨Z812,Z1898,(R (R Z2724 u55 55) u61 61),Z3816⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z3977,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,Z1182,(R u98 Z2148 98),Z3003⟩,⟨(R u1 Z417 1),(R u95 Z1373 95),Z2331,Z3422⟩,⟨Z659,(R Z1770 u33 33),Z2525,Z3688⟩,⟨(R u23 Z935 23),(R u98 Z1949 98),Z2767,Z3849⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4055,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1232 u87 87) u96 96),Z2198,Z3112⟩,⟨Z491,Z1447,Z2359,Z3500⟩,⟨(R Z723 u94 94),(R u34 Z1802 34),(R Z2643 u119 119),Z3739⟩,⟨(R u18 Z983 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z2804 u114 114),Z3886⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4113,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1268,Z2240,(R (R Z3228 u94 94) u125 125)⟩,⟨Z556,(R u30 Z1510 30),Z2379,Z3561⟩,⟨(R u95 Z758 95),Z1866,Z2680,Z3784⟩,⟨(R u23 Z1037 23),Z2065,Z2912,(R (R Z3919 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3956,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),(R Z2111 u97 97),Z2972⟩,⟨⟨Z377,Z4154,Z377,Z377⟩,Z1341,(R Z2302 u61 61),Z3325⟩,⟨Z638,(R u98 Z1739 98),Z2459,Z3641⟩,⟨(R (R Z828 u76 76) u96 96),(R Z1903 u97 97),Z2736,Z3829⟩⟩,⟨⟨⟨Z194,Z4034,Z194,Z194⟩,(R u32 (R u23 Z1190 23) 32),(R u98 Z2158 98),(R Z3015 u114 114)⟩,⟨(R u1 Z424 1),(R u95 Z1384 95),Z2337,Z3462⟩,⟨Z666,Z1780,Z2594,Z3697⟩,⟨Z952,Z1959,(R Z2779 u50 50),Z3861⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4061,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1239,(R (R Z2217 u111 111) u123 123),(R (R Z3119 u123 123) u128 128)⟩,⟨Z512,Z1464,Z2364,Z3521⟩,⟨Z729,(R u34 Z1814 34),Z2652,Z3756⟩,⟨(R u82 Z999 82),Z2016,Z2872,Z3901⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4120,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1280,Z2254,(R u63 Z3265 63)⟩,⟨(R Z560 u76 76),(R u32 (R u30 Z1515 30) 32),(R u63 Z2388 63),Z3577⟩,⟨Z777,(R Z1874 u33 33),Z2691,Z3793⟩,⟨(R Z1048 u17 17),Z2076,(R (R Z2934 u59 59) u61 61),(R (R Z3929 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3936 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1070 u81 81) u87 87),(R Z2089 u33 33),Z2948⟩,⟨⟨Z330,Z4129,Z330,Z330⟩,(R u18 Z1290 18),(R Z2271 u76 76),(R u63 Z3270 63)⟩,⟨Z619,(R u127 (R u95 Z1598 95) 127),(R u63 Z2398 63),Z3613⟩,⟨Z786,Z1882,(R Z2699 u114 114),Z3803⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3964,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z1132 23),(R u34 Z2119 34),(R Z2991 u50 50)⟩,⟨⟨Z400,Z4160,Z400,Z400⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3337⟩,⟨Z648,Z1754,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3661⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),(R (R Z2752 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4044,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1199 32),Z2174,Z3087⟩,⟨(R u65 Z443 65),(R u32 Z1401 32),Z2344,Z3488⟩,⟨Z706,Z1792,(R (R Z2616 u55 55) u59 59),Z3722⟩,⟨(R (R Z966 u81 81) u87 87),(R Z1982 u55 55),Z2788,Z3875⟩⟩,⟨⟨⟨Z288,Z4104,Z288,Z288⟩,Z1251,Z2223,(R u30 Z3197 30)⟩,⟨Z530,(R (R Z1498 u94 94) u125 125),Z2370,Z3539⟩,⟨(R Z749 u31 31),(R u98 Z1840 98),Z2664,Z3762⟩,⟨(R u82 Z1010 82),Z2025,(R Z2884 u55 55),Z3912⟩⟩⟩,⟨⟨⟨⟨Z88,Z3940,Z88,Z88⟩,(R u18 Z1077 18),Z2096,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z341,Z4135,Z341,Z341⟩,(R u18 Z1303 18),Z2281,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z628,(R u32 (R u30 Z1620 30) 32),Z2435,Z3618⟩,⟨(R u32 Z797 32),Z1892,Z2719,Z3809⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3972,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u34 Z2131 34),Z2997⟩,⟨⟨(R Z404 u104 104),Z4164,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1369,(R (R Z2328 u111 111) u125 125),Z3380⟩,⟨Z653,Z1766,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3680⟩,⟨(R u23 Z924 23),(R u98 Z1937 98),Z2757,Z3845⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4049,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1227,(R Z2193 u59 59),(R Z3094 u59 59)⟩,⟨(R u65 Z450 65),Z1424,Z2356,Z3495⟩,⟨(R Z720 u94 94),Z1799,Z2636,Z3735⟩,⟨(R u18 Z973 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2795,Z3883⟩⟩,⟨⟨⟨Z307,Z4110,Z307,Z307⟩,(R Z1260 u17 17),Z2229,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R Z536 u12 12),(R u32 (R u30 Z1504 30) 32),Z2376,Z3553⟩,⟨(R u95 Z753 95),Z1854,(R Z2673 u50 50),Z3771⟩,⟨(R u23 Z1025 23),Z2031,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3951,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),Z2103,Z2968⟩,⟨⟨(R Z351 u87 87),Z4139,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u82 Z1328 82),(R Z2297 u61 61),Z3321⟩,⟨Z633,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2453,Z3633⟩,⟨Z818,(R Z1899 u97 97),(R (R Z2726 u55 55) u61 61),Z3817⟩⟩,⟨⟨⟨Z173,Z3978,Z173,Z173⟩,(R u32 (R u23 Z1184 23) 32),(R u98 Z2151 98),Z3004⟩,⟨(R u1 Z420 1),(R u95 Z1378 95),Z2332,Z3427⟩,⟨Z663,Z1777,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3690⟩,⟨(R u23 Z936 23),(R u98 Z1950 98),Z2768,Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4056,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1233 u87 87) u96 96),Z2200,Z3113⟩,⟨Z492,(R u30 Z1452 30),Z2361,Z3505⟩,⟨Z724,(R u34 Z1810 34),(R (R Z2645 u119 119) u123 123),Z3741⟩,⟨(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),(R Z2805 u114 114),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4114,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1271,(R Z2247 u12 12),(R (R Z3229 u94 94) u128 128)⟩,⟨Z557,(R u32 (R u30 Z1512 30) 32),Z2380,Z3572⟩,⟨(R u95 Z762 95),Z1867,Z2681,Z3786⟩,⟨(R u23 Z1038 23),Z2067,Z2922,(R (R Z3923 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3957,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1114 82),(R Z2112 u97 97),Z2977⟩,⟨⟨Z378,Z4155,Z378,Z378⟩,Z1343,Z2307,Z3327⟩,⟨Z639,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2460,Z3642⟩,⟨(R u18 Z890 18),Z1905,Z2745,Z3830⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4038,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 (R u23 Z1191 23) 32),(R u98 Z2160 98),(R Z3016 u114 114)⟩,⟨(R u1 Z426 1),(R Z1391 u123 123),Z2339,Z3463⟩,⟨Z670,Z1781,Z2598,Z3716⟩,⟨Z953,Z1962,Z2781,Z3866⟩⟩,⟨⟨⟨Z244,Z4062,Z244,Z244⟩,Z1242,(R (R Z2219 u111 111) u123 123),(R (R Z3120 u123 123) u128 128)⟩,⟨Z524,(R (R Z1473 u31 31) u61 61),Z2365,Z3524⟩,⟨Z735,(R u98 Z1827 98),Z2653,Z3758⟩,⟨(R u82 Z1000 82),Z2017,Z2878,Z3902⟩⟩,⟨⟨⟨Z318,Z4123,Z318,Z318⟩,(R Z1282 u81 81),Z2255,(R u63 Z3266 63)⟩,⟨(R Z561 u76 76),(R u32 (R u30 Z1516 30) 32),(R u63 Z2390 63),Z3578⟩,⟨Z779,(R Z1875 u33 33),Z2692,Z3794⟩,⟨Z1057,Z2077,(R (R Z2935 u59 59) u61 61),(R (R Z3930 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3937 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1071 u81 81) u87 87),Z2091,Z2958⟩,⟨⟨Z331,Z4130,Z331,Z331⟩,(R u30 (R u18 Z1293 18) 30),(R Z2273 u76 76),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z620,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u63 Z2399 63),Z3614⟩,⟨(R u32 Z787 32),Z1886,Z2700,Z3805⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3965,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z1135 23),(R u34 Z2122 34),Z2992⟩,⟨⟨(R Z401 u104 104),Z4161,(R Z401 u104 104),(R Z401 u104 104)⟩,(R (R Z1366 u31 31) u59 59),(R Z2324 u111 111),Z3339⟩,⟨Z650,Z1763,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3665⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1917 34),Z2753,Z3839⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4045,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1200 32),Z2179,Z3091⟩,⟨(R u65 Z446 65),Z1403,Z2345,Z3489⟩,⟨Z712,(R Z1794 u97 97),(R (R Z2619 u55 55) u59 59),Z3724⟩,⟨Z970,(R Z1983 u55 55),Z2789,Z3880⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4105,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1254,Z2224,(R Z3198 u61 61)⟩,⟨Z531,(R u32 (R u30 Z1501 30) 32),Z2371,Z3540⟩,⟨(R Z750 u31 31),(R u98 Z1841 98),Z2665,Z3763⟩,⟨(R u82 Z1011 82),Z2026,Z2898,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3944,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u30 (R u18 Z1081 18) 30),Z2097,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z344,Z4136,Z344,Z344⟩,(R u30 (R u18 Z1306 18) 30),Z2283,Z3317⟩,⟨Z630,(R u32 Z1623 32),Z2446,Z3619⟩,⟨Z805,Z1893,(R (R Z2721 u55 55) u61 61),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3975,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u34 Z2134 34),Z2998⟩,⟨⟨(R Z405 u104 104),Z4166,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1370,Z2329,Z3397⟩,⟨Z654,(R Z1768 u33 33),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3684⟩,⟨Z926,(R u98 Z1938 98),Z2761,Z3847⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4053,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1229 u87 87) u96 96),(R Z2195 u59 59),(R Z3096 u59 59)⟩,⟨(R u65 Z452 65),Z1429,Z2357,Z3496⟩,⟨(R Z721 u94 94),(R u34 Z1800 34),(R (R Z2641 u119 119) u123 123),Z3737⟩,⟨(R u18 Z974 18),(R (R Z2006 u104 104) u111 111),Z2799,Z3884⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4111,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1265,Z2231,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z551,(R u30 Z1507 30),Z2377,Z3559⟩,⟨Z755,Z1855,Z2678,Z3773⟩,⟨(R u23 Z1027 23),Z2034,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3952,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u30 (R u18 Z1094 18) 30),Z2106,Z2969⟩,⟨⟨(R Z352 u87 87),Z4140,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u82 Z1329 82),(R Z2299 u61 61),Z3323⟩,⟨Z634,(R u98 Z1735 98),Z2456,Z3635⟩,⟨(R (R Z824 u76 76) u96 96),(R Z1900 u97 97),Z2732,Z3823⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3979,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u23 Z1186 23),(R u98 Z2154 98),Z3010⟩,⟨(R u1 Z421 1),(R u95 Z1379 95),Z2333,Z3445⟩,⟨Z664,Z1778,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3691⟩,⟨Z937,(R Z1955 u104 104),(R Z2776 u50 50),Z3858⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4059,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,Z2205,Z3117⟩,⟨(R (R Z509 u66 66) u76 76),(R u30 Z1453 30),Z2362,Z3517⟩,⟨Z725,(R u34 Z1811 34),(R (R Z2646 u119 119) u123 123),Z3742⟩,⟨(R u82 Z997 82),Z2013,Z2859,Z3896⟩⟩,⟨⟨⟨Z315,Z4115,Z315,Z315⟩,Z1274,Z2250,(R u63 Z3235 63)⟩,⟨Z558,(R u32 (R u30 Z1513 30) 32),Z2381,Z3574⟩,⟨(R u95 Z767 95),Z1868,Z2682,Z3787⟩,⟨(R u23 Z1039 23),Z2070,Z2932,(R (R Z3924 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3958,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1115 82),(R Z2114 u97 97),Z2978⟩,⟨⟨Z382,Z4156,Z382,Z382⟩,Z1349,Z2309,Z3328⟩,⟨Z645,Z1746,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3644⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1906 34),(R (R Z2747 u119 119) u125 125),Z3831⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4039,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u23 Z1192 23),(R u98 Z2161 98),(R Z3017 u114 114)⟩,⟨(R u65 Z437 65),Z1394,Z2341,Z3464⟩,⟨Z671,Z1789,Z2604,Z3718⟩,⟨Z963,Z1965,Z2782,Z3868⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4063,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1245,(R Z2220 u123 123),(R Z3121 u123 123)⟩,⟨Z525,(R u95 Z1484 95),Z2367,Z3525⟩,⟨Z746,(R u98 Z1828 98),Z2654,Z3759⟩,⟨(R u82 Z1007 82),Z2019,(R Z2880 u55 55),Z3906⟩⟩,⟨⟨⟨(R u23 Z319 23),Z4124,(R u23 Z319 23),(R u23 Z319 23)⟩,(R Z1285 u81 81),Z2257,(R u63 Z3267 63)⟩,⟨(R Z562 u76 76),(R u30 Z1525 30),(R u63 Z2392 63),Z3579⟩,⟨(R u32 Z780 32),(R Z1877 u33 33),Z2693,Z3799⟩,⟨Z1058,Z2080,(R (R Z2938 u59 59) u61 61),(R (R Z3931 u12 12) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
