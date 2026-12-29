import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342629) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745452199) (lf 14295916693) (lf 3244331)) (node (lf 1220629) (lf 12282290327) (lf 12839492372788570325020) (lf 3342709)) (node (lf 6862900449933387776138) (lf 1532087) (lf 129758144512170) (lf 131951865233436)) (node (lf 1026919682631073954) (lf 14698504331) (lf 9298276040563618513076) (lf 126456051843126))) (node (node (node (lf 11208302727) (lf 136355146301546) (lf 11208302727) (lf 11208302727)) (lf 132503030849705) (lf 119311441649815) (lf 3522875)) (node (lf 47832447049751) (lf 136901614297241) (lf 139103053652125) (lf 85771570872336)) (node (lf 1288047087694594070) (lf 12953526433) (lf 139104396091565) (lf 131951999451166)) (node (lf 3288670217) (lf 1679501) (lf 136904768684216) (lf 133053390143546))) (node (node (lf 13624254603) (lf 133603213598867) (lf 123709622509721) (lf 3375437)) (node (lf 84628054252200188107210772) (lf 1414162721943142426) (lf 1941733) (lf 136349106503696)) (node (lf 123705863954589) (lf 12027736542807803314182) (lf 16175177961) (lf 1835171)) (node (lf 129205167055019) (lf 16174915729) (lf 3162371) (lf 1835075))) (node (node (lf 792721505079361672) (lf 12685058197) (lf 1558296054712582170) (lf 3162467)) (node (lf 50029859659787) (lf 106115557187741) (lf 132506789404841) (lf 136349643374616)) (node (lf 811043) (lf 1646791) (lf 133605831098546) (lf 119858445107246)) (node (lf 15906218155) (lf 133605361377491) (lf 3522841) (lf 15369715802)))) (node (node (node (node (lf 1204363) (lf 16242221170) (lf 1204363) (lf 1204363)) (lf 35737416622097) (lf 16443482325) (lf 3244337)) (node (lf 117108525670547) (lf 66524279136309) (lf 123709890977949) (lf 3424633)) (node (lf 1286173) (lf 1499295) (lf 129207784521898) (lf 10940039198)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 2039929) (lf 136351656640566))) (node (node (node (lf 9740205152083120300038) (lf 138554572243056) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7084346957107568115856) (lf 972895731106496662) (lf 3440961)) (node (lf 118208171548823) (lf 106115288604825) (lf 123709823844512) (lf 100065222246416)) (node (lf 87971601793174) (lf 614467) (lf 925803) (lf 11677319203)) (node (lf 15637749927) (lf 1654982) (lf 1711436585663037532) (lf 119859653066816))) (node (node (lf 42333143965709) (lf 8929061901273685835922) (lf 136904298930389) (lf 3424599)) (node (lf 6789122479188201341064) (lf 12550824091) (lf 6913024071) (lf 95667712540696)) (node (lf 88521223381137) (lf 118210990497927) (lf 1990771) (lf 15704809578)) (node (lf 1417261) (lf 16175079569) (lf 3285391) (lf 119861129461846))) (node (node (lf 3422724115) (lf 1499191) (lf 120410684874907) (lf 3342691)) (node (lf 87421711769739) (lf 139100906021021) (lf 136905372803241) (lf 10940022812)) (node (lf 1859747) (lf 1908937) (lf 112434528969722038816768052) (lf 128654538260526)) (node (lf 12684992653) (lf 981902380739747986) (lf 3522845) (lf 133055537627226)))) (node (node (node (node (lf 1105927) (lf 16913309820) (lf 1105927) (lf 1105927)) (lf 62126769446957) (lf 1761367) (lf 3408183)) (node (lf 17044108140563) (lf 66524279136297) (lf 121510733389981) (lf 3219847)) (node (lf 103914654638235) (lf 35738222010417) (lf 110016382146554406048989228) (lf 105563719991326)) (node (lf 127005875364007) (lf 7315628109) (lf 1693419988130267192) (lf 117660227125306))) (node (node (lf 106507) (lf 63225878470707) (lf 66526426882121) (lf 3547567)) (node (lf 118208171532435) (lf 7084382990303170461848) (lf 1053968771944571042) (lf 117657408552976)) (node (lf 35736342749213) (lf 1679561) (lf 876591) (lf 12482723875)) (node (lf 15637881001) (lf 1843401) (lf 139104664527037) (lf 126456722931776))) (node (node (lf 2080514059) (lf 4094074901) (lf 123709622395033) (lf 3391835)) (node (lf 7969822190145161560200) (lf 35738222026797) (lf 127558852821190) (lf 117657945423896)) (node (lf 123705863905425) (lf 15503777927) (lf 1666395641519685682) (lf 16643981347)) (node (lf 7315234859) (lf 63228026183699) (lf 3449251) (lf 126458199326806))) (node (node (lf 12013707411) (lf 1396146674501730326) (lf 120960977551514) (lf 3244399)) (node (lf 120407060603019) (lf 139100905971869) (lf 9150666052578913616040) (lf 105563585773596)) (node (lf 1417379) (lf 15638012041) (lf 136905641320629) (lf 138550143057966)) (node (lf 26941189349415) (lf 1744981) (lf 3490079) (lf 1876192)))) (node (node (node (node (lf 2617434119) (lf 136354877866086) (lf 2617434119) (lf 2617434119)) (lf 91882494582086001678942224) (lf 1540279456911376406) (lf 3359035)) (node (lf 30238650327059) (lf 66524816023577) (lf 139103322218701) (lf 3441021)) (node (lf 8117414157133615939732) (lf 1441187618913386528) (lf 139104127639757) (lf 15033679902)) (node (lf 8486322021408760414342) (lf 14832738507) (lf 136905641238713) (lf 15369453626))) (node (node (lf 2885902347) (lf 133603213615283) (lf 136903762043093) (lf 3211591)) (node (lf 6715326495144419672198) (lf 1531963) (lf 893029) (lf 126453501706256)) (node (lf 18143888220177) (lf 1876173) (lf 7584194665) (lf 14362001443)) (node (lf 90068884478223274941366282) (lf 1843345) (lf 139104597409980) (lf 136352327729216))) (node (node (lf 3154370567) (lf 16443154611) (lf 8265118743802991411352) (lf 3244381)) (node (lf 50031738724379) (lf 68723570860061) (lf 127008761233574) (lf 126454038577176)) (node (lf 8265006124671624741008) (lf 5973286983) (lf 133605898215603) (lf 102266258800686)) (node (lf 7315365933) (lf 118211795902611) (lf 3383707) (lf 136353804124246))) (node (node (lf 12013756563) (lf 12416639143) (lf 68725718605901) (lf 3391859)) (node (lf 102815008776331) (lf 1581243) (lf 7181459531) (lf 15033663516)) (node (lf 1876137) (lf 15772262603) (lf 139104933028053) (lf 117659958689846)) (node (lf 3154468903) (lf 7852433429) (lf 3227941) (lf 16242180210))))) (node (node (node (node (node (lf 1138823) (lf 15705350250) (lf 1138823) (lf 1138823)) (lf 96768768688294) (lf 14832836821) (lf 3309867)) (node (lf 10182981059645553156114) (lf 828762948696850582) (lf 123709890978005) (lf 3252619)) (node (lf 8043618172539944263826) (lf 1532079) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 1368103) (lf 15772246155) (lf 9150688575524852891828) (lf 128655075131446))) (node (node (node (lf 11208417415) (lf 138554169589866) (lf 11208417415) (lf 11208417415)) (lf 132504104607917) (lf 118211661586583) (lf 3350935)) (node (lf 87421443301523) (lf 106115288703129) (lf 8265136760400524181660) (lf 86871082516496)) (node (lf 10805829787) (lf 106115557171377) (lf 8855504637150434525356) (lf 133051511095326)) (node (lf 7046832169) (lf 15906611405) (lf 1121530463204868280) (lf 136351925076026))) (node (node (lf 11476885643) (lf 6863008549520194945170) (lf 136903762043081) (lf 3342675)) (node (lf 84628054252200188107210760) (lf 12685107379) (lf 2007269) (lf 138548129792016)) (node (lf 123705863954585) (lf 14430052551) (lf 16175177905) (lf 1876131)) (node (lf 129204361715851) (lf 16175079625) (lf 3187075) (lf 15435874371))) (node (node (lf 1204243) (lf 16443220149) (lf 1558295504352788506) (lf 3228003)) (node (lf 50031738740763) (lf 103916399665309) (lf 136904835915977) (lf 138548666662936)) (node (lf 1368227) (lf 14564270279) (lf 2007157) (lf 15033810990)) (node (lf 12685025453) (lf 120410953375891) (lf 3244315) (lf 126458467762266)))) (node (node (node (node (lf 1335435) (lf 16643981413) (lf 1335435) (lf 1335435)) (lf 62126769446959) (lf 14832803989) (lf 3277107)) (node (lf 117108525703317) (lf 35737953558569) (lf 139103053766869) (lf 3449251)) (node (lf 51131384569877) (lf 1433759) (lf 1941613) (lf 95668115193886)) (node (lf 127005338443943) (lf 6241755211) (lf 66528306077785) (lf 138550679928886))) (node (node (node (lf 84122371432583) (lf 136355683172466) (lf 84122371432583) (lf 84122371432583)) (lf 8855301943827363070096) (lf 118761685827734) (lf 3473729)) (node (lf 100615582834823) (lf 136902151184553) (lf 1859683) (lf 102264245534736)) (node (lf 1318945) (lf 680003) (lf 925799) (lf 11678277678)) (node (lf 12416589993) (lf 1843405) (lf 1711436585663037500) (lf 15033958464))) (node (node (lf 86321394720907) (lf 3825639475) (lf 123709622493337) (lf 3490135)) (node (lf 7969714099905612644488) (lf 12550758555) (lf 128108608643271) (lf 100065759117336)) (node (lf 123705863938201) (lf 127007083520135) (lf 64329148424243) (lf 16107044899)) (node (lf 3288703019) (lf 1080987069563076752) (lf 3293443) (lf 15034138710))) (node (node (lf 3422740499) (lf 11437233557518980268054) (lf 120960977617098) (lf 3244397)) (node (lf 120407194837147) (lf 139101174472885) (lf 132506789159081) (lf 95667980976156)) (node (lf 368681) (lf 1646729) (lf 112434676557187076642734132) (lf 131953073193006)) (node (lf 15906349229) (lf 1089988771796639890) (lf 3359007) (lf 136354072559706)))) (node (node (node (node (lf 73735) (lf 128658296356966) (lf 73735) (lf 73735)) (lf 35737416572945) (lf 48934106587159) (lf 3424567)) (node (lf 30238650343447) (lf 66524279136281) (lf 139103053766813) (lf 3375485)) (node (lf 121508719730837) (lf 11806208974138999439392) (lf 139104396091627) (lf 10603749406)) (node (lf 127005338427527) (lf 7315496973) (lf 1693419988130136120) (lf 119859250413626))) (node (node (lf 2885787659) (lf 92484965266054652776169490) (lf 48934106505241) (lf 3227973)) (node (lf 118209782145171) (lf 9150449853405433594024) (lf 1089997568963535010) (lf 119856431841296)) (node (lf 18144022437905) (lf 1745097) (lf 843823) (lf 12885426211)) (node (lf 15637749897) (lf 1974473) (lf 139104664395965) (lf 128655746220096))) (node (node (lf 2080514055) (lf 7852236853) (lf 136904298930329) (lf 3440987)) (node (lf 1269787) (lf 35738222026781) (lf 127558852821158) (lf 119856968712216)) (node (lf 123708011454617) (lf 127008023044231) (lf 1666395090623021106) (lf 16912449571)) (node (lf 4094042157) (lf 102158438020455122562727954) (lf 3482023) (lf 128657222615126))) (node (node (lf 10403111059) (lf 1396146124410372118) (lf 120410617757850) (lf 3285391)) (node (lf 120409073885339) (lf 139100905906333) (lf 1925227) (lf 10469531676)) (node (lf 1482915) (lf 1663051) (lf 139104664576213) (lf 102266795671606)) (node (lf 3288719403) (lf 5973385299) (lf 3522847) (lf 15436873830)))) (node (node (node (node (lf 4764917767) (lf 138553901154406) (lf 4764917767) (lf 4764917767)) (lf 106114751783085) (lf 1540278906820018198) (lf 3391803)) (node (lf 47830836371475) (lf 136901614297269) (lf 123709890863261) (lf 3539325)) (node (lf 8117414155484147122316) (lf 1441187618644951072) (lf 139104127639725) (lf 15369224222)) (node (lf 8486322024707295297670) (lf 15906480331) (lf 136905574121688) (lf 126456320278586))) (node (node (lf 5033385995) (lf 133602810945683) (lf 119311441764505) (lf 3342663)) (node (lf 7895918115861830975622) (lf 1414163272303001642) (lf 958565) (lf 128652524994576)) (node (lf 35736342732825) (lf 1876181) (lf 7584194609) (lf 14362632278)) (node (lf 129204361732267) (lf 1974417) (lf 139104597278908) (lf 138551351017536))) (node (node (lf 1215997189231296518) (lf 12685090997) (lf 1794139) (lf 3277149)) (node (lf 32437673615379) (lf 68723839311925) (lf 1908841) (lf 128653061865496)) (node (lf 319523) (lf 7047028807) (lf 134156727894226) (lf 105564793733166)) (node (lf 7315234829) (lf 133605361361107) (lf 3211529) (lf 138552827412566))) (node (node (lf 14161240211) (lf 12416639127) (lf 51133398229021) (lf 3424627)) (node (lf 120407194820747) (lf 1581239) (lf 130307900137643) (lf 15369207836)) (node (lf 1482925) (lf 129207314784459) (lf 139104933028021) (lf 119858981978166)) (node (lf 385067) (lf 14564368595) (lf 3260709) (lf 16644833400))))) (node (node (node (node (node (lf 1204359) (lf 16107044965) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 16443449557) (lf 3326251)) (node (lf 86321931657363) (lf 1515577) (lf 123709890977997) (lf 3375481)) (node (lf 8043618172539944263818) (lf 1532063) (lf 129758144315562) (lf 136349911810076)) (node (lf 30239724216359) (lf 129207314768011) (lf 9298262528114529304756) (lf 131953610063926))) (node (node (node (lf 13355901063) (lf 133057014022256) (lf 13355901063) (lf 13355901063)) (lf 132504104607913) (lf 118761685926086) (lf 3375425)) (node (lf 118207768879251) (lf 136902151184565) (lf 9298154428528259072156) (lf 10939924496)) (node (lf 10805829783) (lf 869298094524989600) (lf 9298226494919463764140) (lf 136350046027806)) (node (lf 11879653543) (lf 15906480269) (lf 2072701) (lf 138550948364346))) (node (node (lf 13624369291) (lf 8929061901273753084066) (lf 119311441666201) (lf 3359063)) (node (lf 101715631349911) (lf 103916399648939) (lf 1892455) (lf 85772107743256)) (node (lf 123705863954577) (lf 15503794375) (lf 16175145137) (lf 15436374118)) (node (lf 129205167022219) (lf 15101141137) (lf 3195139) (lf 15704342595))) (node (node (lf 1543675923) (lf 16443154581) (lf 121510733439179) (lf 3260771)) (node (lf 85231410240267290920763402) (lf 139100906021045) (lf 136904835915945) (lf 86871887822876)) (node (lf 1400995) (lf 15638012103) (lf 68727597867123) (lf 15369355310)) (node (lf 11879686285) (lf 133605092909203) (lf 3391773) (lf 128657491050586)))) (node (node (node (node (lf 1335443) (lf 16644874360) (lf 1335443) (lf 1335443)) (lf 62125695688721) (lf 16443416725) (lf 3309875)) (node (lf 954862087519248530) (lf 35737953558553) (lf 121510733455517) (lf 3539321)) (node (lf 85837127663781805736280084) (lf 864793395251757214) (lf 68727060930667) (lf 100066161770526)) (node (lf 127005875314855) (lf 7315497035) (lf 66528305946681) (lf 105565599039546))) (node (node (node (lf 900812294115631238) (lf 138554706460786) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466419) (lf 118211594469526) (lf 3506497)) (node (lf 118207768879239) (lf 136902151184537) (lf 106993846205060452603936802) (lf 105562780467216)) (node (lf 18144022470681) (lf 811075) (lf 925743) (lf 12214255651)) (node (lf 15637815465) (lf 1974477) (lf 1711436585662906428) (lf 12885729344))) (node (node (lf 918828891648401546) (lf 4094074931) (lf 136903762026649) (lf 3539287)) (node (lf 7969822190145161576596) (lf 1548349) (lf 128108608413863) (lf 102264782405656)) (node (lf 123705863938193) (lf 15503909063) (lf 1666395641519816786) (lf 16107462768)) (node (lf 4094009387) (lf 1728595) (lf 3326211) (lf 14362124374))) (node (node (lf 5570224147) (lf 1396146674501828646) (lf 990912328639266970) (lf 3309933)) (node (lf 102814874558611) (lf 139101174472877) (lf 8855486620552901755048) (lf 100066027552796)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 139104933028083) (lf 133052584837166)) (node (lf 15906218125) (lf 1089990970819895442) (lf 3408159) (lf 138553095848026)))) (node (node (node (node (lf 188423) (lf 131956831289446) (lf 188423) (lf 188423)) (lf 62126769446953) (lf 1540279456911474758) (lf 3506487)) (node (lf 47830836387863) (lf 66524816023605) (lf 139103322218709) (lf 3391869)) (node (lf 6936696433977169445004) (lf 1441187618913452080) (lf 132507057873101) (lf 117658348077086)) (node (lf 127005875298439) (lf 12249124504285601153036) (lf 1693419987324829752) (lf 15033909306))) (node (node (lf 352267) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3293509)) (node (lf 118208171532423) (lf 9150449853405433594008) (lf 1089999767986790562) (lf 15033565200)) (node (lf 35736342749209) (lf 1876169) (lf 1648379043383132206) (lf 12886237248)) (node (lf 1400875) (lf 1646737) (lf 139104127525053) (lf 131954281152576))) (node (node (lf 3154370577) (lf 12416622771) (lf 136903761928345) (lf 3490139)) (node (lf 32437673631771) (lf 68723839311931) (lf 1044962122311188646) (lf 15033630744)) (node (lf 7084274890716363292816) (lf 1035945575462789254) (lf 134706483716275) (lf 16912769148)) (node (lf 3288702989) (lf 120410953392339) (lf 3514795) (lf 131955757547606))) (node (node (lf 12013723795) (lf 12416639155) (lf 1810525) (lf 3457393)) (node (lf 102815008776339) (lf 7084401006900703232156) (lf 7315742795) (lf 117658213859356)) (node (lf 1417385) (lf 12175328511995280900106) (lf 139104664576181) (lf 105565330604086)) (node (lf 3288719399) (lf 7852433491) (lf 3178789) (lf 15705309290)))) (node (node (node (node (lf 4765048839) (lf 131957099724906) (lf 4765048839) (lf 4765048839)) (lf 97318524526737) (lf 119311441748167) (lf 3440955)) (node (lf 30238650327047) (lf 136902151184567) (lf 139103322218653) (lf 3383707)) (node (lf 8117414157133615890572) (lf 12953559217) (lf 130307900154029) (lf 126454441230366)) (node (lf 7046766631) (lf 1810637) (lf 136905574121656) (lf 128655343566906))) (node (node (lf 5033517067) (lf 133603213631667) (lf 123709622509769) (lf 3260747)) (node (lf 7896026202252887867526) (lf 1414163272303001626) (lf 1876195) (lf 131951059927056)) (node (lf 35736342732817) (lf 125358554317000) (lf 7584161841) (lf 14631067738)) (node (lf 129205167038635) (lf 16175079629) (lf 139104060407996) (lf 14362001475))) (node (node (lf 1187857) (lf 12416622741) (lf 1558296054712647754) (lf 3318163)) (node (lf 50029859659795) (lf 35738221912093) (lf 136905372803303) (lf 131951596797976)) (node (lf 352291) (lf 7047159881) (lf 134156727894194) (lf 11677491246)) (node (lf 11879686315) (lf 120410819158163) (lf 3244303) (lf 15034171482))) (node (node (lf 14161436819) (lf 12282388647) (lf 68725718605853) (lf 3506547)) (node (lf 120409073868947) (lf 1581231) (lf 129207851638955) (lf 126454307012636)) (node (lf 1876141) (lf 129206375243915) (lf 136905641074869) (lf 15033876534)) (node (lf 385063) (lf 14832804051) (lf 3326245) (lf 16913268860))))) (node (node (node (node (node (lf 1335431) (lf 16108003440) (lf 1335431) (lf 1335431)) (lf 35737416622125) (lf 14564368533) (lf 3211569)) (node (lf 117108257235091) (lf 35737953558581) (lf 139103322218715) (lf 3408249)) (node (lf 8043618172539877081226) (lf 1499311) (lf 1062978719843958954) (lf 138548935098396)) (node (lf 30239724199943) (lf 1053962173263995018) (lf 9298276040562678857908) (lf 133053121708086))) (node (node (node (lf 13356032135) (lf 136355548954736) (lf 13356032135) (lf 13356032135)) (lf 132504104607889) (lf 118761685926038) (lf 3408193)) (node (lf 87421443301511) (lf 136901614280857) (lf 9298167940976408625308) (lf 95667175669776)) (node (lf 10671579287) (lf 581699) (lf 9298240007367613317292) (lf 138549069316126)) (node (lf 12416524455) (lf 1663175) (lf 68727329235005) (lf 117660629778496))) (node (node (lf 13624500363) (lf 8929061900174174208146) (lf 136903762043033) (lf 3408215)) (node (lf 119309428007061) (lf 12550824107) (lf 57731273482311) (lf 86871619387416)) (node (lf 123708011454623) (lf 127008023060679) (lf 132506990739632) (lf 15704342563)) (node (lf 6862972516324592599178) (lf 16174882961) (lf 3227907) (lf 16107044931))) (node (node (lf 1812111379) (lf 9002857885867424759956) (lf 121510733439131) (lf 3309923)) (node (lf 87421711769747) (lf 139100906021037) (lf 136905372803273) (lf 10469269532)) (node (lf 1466531) (lf 1777865) (lf 68727329415221) (lf 126455514972206)) (node (lf 15906250925) (lf 133605361344659) (lf 3490077) (lf 131956025983066)))) (node (node (node (node (lf 89070240874630) (lf 16912449637) (lf 89070240874630) (lf 89070240874630)) (lf 35737416605713) (lf 9003002018649834406036) (lf 3359031)) (node (lf 1237015) (lf 66524816023607) (lf 139103053766861) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 1581121) (lf 68727060930637) (lf 102265185058846)) (node (lf 127004935774343) (lf 5167996941) (lf 1693419988130267224) (lf 12482797626))) (node (node (node (lf 1138699) (lf 138555109113976) (lf 1138699) (lf 1138699)) (lf 32439284441139) (lf 1777753) (lf 3522881)) (node (lf 118209782161559) (lf 136901614182553) (lf 133606435250403) (lf 9664225296)) (node (lf 18144022470673) (lf 11953940565911115726914) (lf 876647) (lf 12215148598)) (node (lf 12416524425) (lf 1679505) (lf 1711436585126035516) (lf 15369502784))) (node (node (lf 918828892453707914) (lf 7852204085) (lf 136904298930377) (lf 3359067)) (node (lf 7969822190145161576584) (lf 35738222026805) (lf 127008828350631) (lf 105563317338136)) (node (lf 123708011454621) (lf 14430036103) (lf 1666395641519816754) (lf 16241680498)) (node (lf 3020251149) (lf 63228026216531) (lf 3350935) (lf 15369683030))) (node (node (lf 3422773267) (lf 1396146674501828630) (lf 120960977617050) (lf 3342701)) (node (lf 120407060603027) (lf 139101174472861) (lf 9150634525732254580904) (lf 102265050841116)) (node (lf 1384611) (lf 14564270217) (lf 136905641320661) (lf 136351119769646)) (node (lf 1433647) (lf 1089990970954113170) (lf 3440927) (lf 1835109)))) (node (node (node (node (lf 319495) (lf 133056342933606) (lf 319495) (lf 319495)) (lf 62126769446929) (lf 1540279456911474710) (lf 3522871)) (node (lf 47832447000599) (lf 66524816023593) (lf 123709890928797) (lf 3416479)) (node (lf 8117288054694580748428) (lf 1441187618913452064) (lf 132507057873069) (lf 119857371365406)) (node (lf 6715398561535624495238) (lf 1679563) (lf 136905641238745) (lf 12483076154))) (node (node (lf 614411) (lf 133602945179827) (lf 123709622509781) (lf 3342661)) (node (lf 118209782145159) (lf 9150449853405433495704) (lf 827491) (lf 15369109520)) (node (lf 35736342749201) (lf 1745101) (lf 1974385) (lf 1335363)) (node (lf 58827831894059) (lf 1974497) (lf 139104597410012) (lf 133053792796736))) (node (node (lf 3154370571) (lf 12685058227) (lf 9150593986187843240136) (lf 3539291)) (node (lf 50029859676187) (lf 68723570860077) (lf 127558852591782) (lf 15369175064)) (node (lf 8265006124671624773776) (lf 1646665) (lf 134706483585203) (lf 100067235512366)) (node (lf 7315267629) (lf 133605092925651) (lf 3547567) (lf 133055269191766))) (node (node (lf 14161207443) (lf 101717107957911) (lf 68725718605909) (lf 3359091)) (node (lf 120407194820755) (lf 9298023808194401697964) (lf 7315742763) (lf 119857237147676)) (node (lf 1482921) (lf 14698520779) (lf 134706483601589) (lf 12214362166)) (node (lf 401455) (lf 6241853525) (lf 3195173) (lf 16107962480)))) (node (node (node (node (lf 10134560903) (lf 133056611369066) (lf 10134560903) (lf 10134560903)) (lf 132503030849709) (lf 119311441748119) (lf 3506491)) (node (lf 47830836371463) (lf 136901614297257) (lf 139103053717661) (lf 83572547584016)) (node (lf 1302559) (lf 12953559201) (lf 139104396091597) (lf 128653464518686)) (node (lf 3825606697) (lf 1941709) (lf 136905573990584) (lf 131953878499386))) (node (node (lf 10403029131) (lf 133602945163411) (lf 136904298930391) (lf 3342667)) (node (lf 7896026205551422750854) (lf 1414163272302936090) (lf 1908965) (lf 133050571571216)) (node (lf 35736342700049) (lf 1630279) (lf 1657386792527921200) (lf 1835043)) (node (lf 129204227498123) (lf 15101173905) (lf 1139544861982818492) (lf 14630469699))) (node (node (lf 11879587985) (lf 16443187381) (lf 1558296054712647706) (lf 3514795)) (node (lf 32437673615371) (lf 68723839311901) (lf 132506789404873) (lf 133051108442136)) (node (lf 417827) (lf 7047028745) (lf 134156727763122) (lf 117659421818926)) (node (lf 12684992683) (lf 133604958691475) (lf 3277077) (lf 14630559834))) (node (node (lf 7748434236364146507923) (lf 12282388631) (lf 12839352759550854397980) (lf 3539315)) (node (lf 120409073868939) (lf 1581215) (lf 129758144512202) (lf 128653330300956)) (node (lf 1876149) (lf 15772377291) (lf 139104664330421) (lf 15369420854)) (node (lf 11879702699) (lf 16443416787) (lf 3309863) (lf 15436914790))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d6a418c3e10849 0x1ab2106c20d042e 0x83610686a70416 0xea2419c3670679) (w 0x14b43b3483586c2 0x14cc3b54767902a 0x1ae23b3c7670a56 0x1a742f5483780aa)) (q (w 0x48441cc6250bd7 0x20f634e86249077 0x48241fc8390631 0x175c317484181c6) (w 0xc6c2ea862c8c5f 0x1a2c344462d8be2 0x1e52421c6290d13 0x12bc268484581c6))) (q (q (w 0x1116222833c908f 0x1862424c69d0d09 0x212430746198d3a 0x212e1bf846a9093) (w 0xea2426c33f0751 0x6a4278484f8846 0x214e1a783a890a3 0xcf242ac3971065)) (q (w 0x17ca42bc3af076a 0x28442045f38bae 0x216e169870090b3 0x217638581c10e1d) (w 0x205242fc0ad0855 0xea2430c5290a5e 0xe041d4486390aa 0x219e09b86b490cb)))) (q (q (q (w 0x21a60b38241001d 0xc52435c28f04d9 0xd9c215486d85aa 0x954121486f86c2) (w 0x77c0f085b890e3 0x21d630c862490e7 0xdfc37f48778576 0xfec42a48798dee)) (q (w 0x21ee238846f0952 0x157a43ec19109a5 0x144c27f487f8ada 0xbfc17e870a9103) (w 0x22160a587189107 0x189a2e8c5d10c25 0xc64309c6950d2e 0x222634e864e910f))) (q (q (w 0x186a445c5d50c3d 0x22362f6861b8d2e 0x3a445c88b0ca9 0x2224349473d8e7a) (w 0x224624987fc911f 0x3a3aac755001d 0x1d0400747358e6a 0x224e1d8833c8e83)) (q (w 0x12a444ac499092a 0x224e2428892912f 0x112c44cc3ab0679 0x227644b889b88a2) (w 0x227e24c84950679 0x40a222c43b0889 0x3a081c1050012 0x183a082c33d0e86))))) (q (q (q (q (w 0x2124138460f8d3a 0x228642185928e87 0x9c4451c60f0c49 0x229e11682bc914b) (w 0x9c4454c5d50c29 0x130c2db48ab8be2 0x1a2c32448ad8982 0x1064457c5ef0c93)) (q (w 0x22ce34e86449163 0x17442f748b58d0a 0x1cbe397800e916f 0x1e9c3bc828f0fb1) (w 0x22ee247833c9173 0x17c234ac6970d29 0x111c2cf45d58baa 0x191641e86448be3))) (q (q (w 0x1df43d5828f0ff5 0x1dfc44e878a907b 0x8d42e4860a917b 0x1cec0c045c98bf6) (w 0x130c2dc473b8f9e 0x173c2fe48bf8982 0x1dc23745cf82da 0x23062b6859e8bfb)) (q (w 0xaf4461c61b0c21 0x15b42ae48c584e6 0x23262578500918f 0x1942465c3c3113d) (w 0x233e32388cd8d2e 0xedc41448d188be 0x23562b6859a91a7 0x235e3ea84dd0fa1)))) (q (q (q (w 0x23660c584e109ad 0x98420581130119 0x9861c0846a8227 0x236e39085290e3d) (w 0x237616a82d30e0d 0x237e3cd82d30df9 0x238638182d30f41 0x238e37582df0ee1)) (q (w 0x1f72472c72b001d 0x140a473c6f901ae 0x23a61bc81bb0a3a 0x10ec475c3d9084d) (w 0x151c1b484ee91db 0x14bc295881c89df 0x12fc261859c91df 0x174e2e9867491e3))) (q (q (w 0x19d640e85310ed5 0x19d429685290ed1 0x1da629887f48ceb 0x7ac28248f38ec6) (w 0xe7c29348f583be 0xcdc1e548f78982 0x5dc15a48f98666 0x1a2c33d42b5856e)) (q (w 0x19da33dc61d056f 0x1a2e31286778d3a 0x1a760ba817b0565 0x16b4309c613062d) (w 0x23f634b861091f7 0x130429248ff8cf2 0x24061b9884c8a4b 0xaf2481c625062d)))))) (q (q (q (q (q (w 0x1a3c2e0490590ea 0x241e0b680010bea 0x1c92484c4db0b21 0x1a5c33c490b8aca) (w 0x2436203808c8cf3 0x1eca487c36f0059 0x1c9a488c821051e 0x1704000490b9216)) (q (w 0xd841aa45c18b86 0x244e2b285508b87 0x1b822e1c5c30751 0xafa370c28d051e) (w 0x6dc3b7491590ea 0xa3c3ad49178f46 0xecc19e49198eae 0x175e2eb86209237))) (q (q (w 0x12ca310c37f10a5 0x1a4a259c169097a 0xe0c1d448538c32 0x247e1bf83a8923b) (w 0x1402490c28f0635 0xb342dd49238a26 0x144c2db49258ac6 0x24a61478710924f)) (q (w 0x22ea495c2310aa5 0x24b623588bb8916 0x9ba497c4050b05 0x15435a49319146) (w 0x16ea49ac7191267 0x230c15d49378ac6 0x16f413185b69187 0x24ee11882bc9273)))) (q (q (q (w 0x148a49ec3ff07d5 0x60c26a493f8a86 0x250620485bc89ab 0x11ca449c4831125) (w 0x15e42dd494386fe 0x1dac10486bc928b 0x16ba105c1ef0416 0xa4c3dc450d8a1a)) (q (w 0xd0c21b833c928f 0x10aa4a4c42d084e 0x11ca4a5c43d0686 0xd341d4494d87c2) (w 0x2546242833c929f 0x1bc24a9c48508d5 0x1d0c2c8495585b2 0x255e201833c8e87))) (q (q (w 0x8aa4acc86f084e 0x101419e422b82f6 0x10dc21e833c92b7 0x257e1a7842c92bb) (w 0x258619e840308dd 0xcf24b1c44f0679 0x23f4328496586c6 0x259e1fe833c91fb)) (q (w 0x166c2d0825f0b09 0x25ae241895092d3 0x12a24b6c4350b25 0x6c42764125824a) (w 0x4924b7c59b0b3e 0x65c269497187fa 0x22661d8889892e7 0x17662ec86930b5d))))) (q (q (q (q (w 0xcf20b7c16f001d 0x130c4b449758786 0xe7425449778b36 0x25ee20285b692f3) (w 0x1b224bec3fb08d5 0x12c24bfc757051a 0x1141d444b1897a 0x260e1f084269303)) (q (w 0x156a42fc44510bd 0xf6c23789858812 0x262624385ba930f 0x262e2cd81b10b3d) (w 0x26362168363084d 0x263e3ab80550d51 0x105a2e4c5c902d9 0xe642374991915e))) (q (q (w 0x254090499388e6 0x265e26784b2932b 0x9ba4ccc6970bd9 0xf3c118845f11fa) (w 0xda41b084d691fb 0x2676257855a9337 0x109a4cfc88d057d 0x7ac0c049a1887e)) (q (w 0x167c4c585b704b6 0x269616f83169347 0x193a450c8a1062d 0x151a2ecc45d0bb2) (w 0xb543c5464f844a 0x19464cc8650934f 0x2666228844b0679 0x25d24b1c44912c5)))) (q (q (q (w 0xe7c2814975877a 0x140e1b38855067a 0x1b124d4c0d50241 0x10b24d5c69f025e) (w 0x6bc01649ad869a 0x1734311863e835f 0x13fa4d7c00106ea 0x13c24d8c3790a32)) (q (w 0x15dc2b781810a2e 0x26d609583169367 0x9bc454c8a90c95 0x26e645b826e936f) (w 0x22c409049bb8242 0x134a4dec0a11163 0x27060c689bf89c2 0x26fa31bc637065d))) (q (q (w 0x26fe0c08527031e 0x26cc268802709a5 0x15dc2b989bf02ea 0x26fe19b84af0ab6) (w 0x1d8c4e1c3b70ecd 0x271e2a0859a938b 0x27263ad82d50eb1 0x21a2325c65f0c95)) (q (w 0x240e349cb838a 0xe0c00749cd8486 0x2746182870a939f 0x109a30bc6310c2d) (w 0x27224e9c425004a 0x27263858883060a 0xaf24eac3b70ec5 0x8fc00749d785b2))))))) (q (q (q (q (q (q (w 0x142426981970706 0x12bc0ba81e11366 0x26cc4ea85269367 0x1cac3b289bf066e) (w 0x12bc2ad85730ac2 0xa7c2d049b3938a 0xcf428a8766937f 0x25ba4ecc7651366)) (q (w 0x272c4e649db887e 0x13442698027031a 0x9640c0858709ca 0x12bc2ad85610a12) (w 0xe6c28c851d13b2 0x1d9439589b3067a 0x273615086c89367 0xcf24ecc0a10241))) (q (q (w 0x277e1eb89dd873e 0x139426981a70b41 0xcf428e818093c3 0x27842cf83ff0ae2) (w 0x63426949e3895e 0x8dc2ae49e589ca 0x268c2dd49e78ae2 0x15b419e83fb07fa)) (q (w 0x27343ab49a38a32 0x1d941ff89dc939b 0x1d944ee49e99366 0x238c23e85d893d7) (w 0x1d6c0a583730dd6 0xc8413a82b10a12 0x27844f1817b03c2 0xfec1fe85270952)))) (q (q (q (w 0x157403e83e9066e 0xf34285845b13d2 0x1cac4d18771095e 0x26cc3b189df138a) (w 0xb2c0e345d98eca 0x147428484710086 0xf6c19e839b0746 0x1d9439585d90ec2)) (q (w 0xb2e4e284af1366 0x273a2ecc633065d 0x142426884d3004e 0x18ce0ba81e109e2) (w 0x13624d1c35109b1 0xc62428c4d110a2 0x142410681b510ee 0x1d643ad83a70772))) (q (q (w 0xb34161831f0256 0x149c11685bb0952 0xffc1fe86330aba 0x27ac19b83df07f6) (w 0x21443b189b30e56 0x27143b58765095e 0x13742cd42cb8596 0xb2e4ea82ca8c67)) (q (w 0x246414981530d91 0x15b42db48778eae 0x254e1bd89529233 0x157a4d9c5630b59) (w 0x11624e7c571046e 0x38c23049d58542 0xcbe31a832e93bf 0x161a31ac37b08d5))))) (q (q (q (q (w 0x278e2ad856104b2 0x19524f4c44d0b3d 0x27443ac46558cbe 0x27ae050826e93a3) (w 0x274606b80d913a1 0xc5a4f6c48b0b6d 0x12542db48439086 0x1d5a4f8c57313df)) (q (w 0x120c42549f38142 0x27de44f85b693eb 0x8fc0ba84f112e5 0xd44434800f038e) (w 0x15842ad856f10a2 0x1d9439583b7008e 0x1cac1cb833c8e57 0x232425784ff0eca))) (q (q (w 0x1092395c2cb138a 0x1cac3b14973869a 0x271609689948e57 0x91a258c1690961) (w 0x58c0cb424782ce 0x66e0b1819a832f 0x16122c1c4c30b05 0x5a425a45858986)) (q (w 0x71e0b281c6896b 0x9220ccc1630331 0x130c2c0424982ce 0x9160b382448b03) (w 0x161a121c1670485 0x130429145878986 0x13b625f84ec8a47 0x149a278c4bf09e1)))) (q (q (q (w 0x59c43845278982 0x24be261892e90e3 0xdd20dcc15d0371 0x12ec2b543758652) (w 0x15a625d85688ad7 0x8ca11ac15f0469 0x12e4288415f82be 0xf4e19583d28467)) (q (w 0xd020c4c15b0311 0x5842564341864e 0x144605288ec895b 0x26ba476c4c1127d) (w 0x172c000493f8652 0x17362e680008b97 0x22e2c5c50001 0x17d40b640018b8e))) (q (q (w 0x17d62fb816c8b8f 0x5b22fbc5f902d9 0x19041ca416d8bf6 0x14d63388534872b) (w 0x179a2f2c6970bc9 0x18c42f045e78cbe 0x17a631885e88bc3 0x17122fcc68f0cc1)) (q (w 0x1a442fa45c58d22 0x17ee34186628beb 0x17da000c6830001 0x1a0c2ec45f78d06) (w 0x18c633986648bb3 0x5b231ec6730c79 0x19742e5416d8ce6 0xcbe32e832e8b97)))))) (q (q (q (q (q (w 0x1732302c6230c09 0x58c00745cd8c46 0x5ce0b9800e82c7 0x3a0b4c169001d) (w 0x59c007416582ca 0x5c60b8800e82cf 0x3a311c737001d 0x1d1400746418e12)) (q (w 0x197e3a7800e8cbb 0x3a330c74d001d 0x1d2400746638dd2 0x3e352800e8ccb) (w 0x602003c0070301 0x340c0400b8016 0x12dc19684ac801b 0x12b625e84b48303))) (q (q (w 0x21c225ac39f11d9 0x13642cf8195058e 0x15741db835110a2 0xf7c1fd83ff02ca) (w 0x90a338c047067a 0xe5c3384673832a 0x13fc3b2872b1192 0x19c64e182cb095e)) (q (w 0x21c2341c0d913ad 0x1c0b3427784ee 0x38c4ca468f8016 0x52c0a086c90e16) (w 0xb4c18b46918256 0xfa403e855c8d2f 0x1c2c18487568d4b 0x105c04a80970dd3)))) (q (q (q (w 0x1cae16a82bc8e13 0x1cde2c988b5082d 0x1d163ab88770142 0xb4c3a4c0d50579) (w 0x1d3e06b89d88e9b 0x1582476c3fd1309 0x19d24c2c55d07fe 0x19c633889af876e)) (q (w 0x16ec4ebc1eb0a45 0x11824f7c9ef13f3 0x11f406c85af111e 0x15bc31949fb85b2) (w 0x27fe1eb897293fb 0x20fa500c5cd0cd1 0xc043ac869105aa 0x3400388e48d23))) (q (q (w 0xf342af483f8016 0x35c4ca4a03845a 0x54c0a786c90dd6 0xbec4f94a058256) (w 0x3cc3ac49f39106 0x269418b86eb05aa 0x281e180875881e7 0x16b2504c44913f9)) (q (w 0x223c22f4a0b8d2a 0x117c4678416941b 0x283e1e78435012a 0x16b2508c9d108bd) (w 0x1d6444482d90d26 0x284e4e882f908be 0xf3c50ac9730ebd 0x2842509ca13142f))))) (q (q (q (q (w 0x16b43498889142e 0x11d4509875b11c6 0x125c20186eb0ee2 0x1594241876107fa) (w 0x1dc4338876d0ede 0x270c3b2833d092a 0x1b2421a87449387 0x28460a381530e16)) (q (w 0x48416c8a0b0bd9 0x220c17c812f0eb2 0x1cde04b87369417 0xb7c4e48a050eb5) (w 0x22242f986930b5a 0x27441e7845f0cae 0x1024201896e940b 0x284e4e18765067a))) (q (q (w 0x274417c88fd0eb1 0xa743648757012e 0x23f61428475055a 0x1a4c18a853b0b5d) (w 0x117c32b88890c5e 0x23f43ad88e313a2 0x1bac3b88475079e 0x284c2cf8a15050a)) (q (w 0x10241fe84950806 0xcf42418761092e 0x270c338876d0eca 0x117a47ec3b70ed6) (w 0x35c4ca89c38ca2 0x51c0a9870b0d92 0x28342d64a138256 0xc5a506c2d901b2)))) (q (q (q (w 0x281c3a24a159072 0x1b24507843501c6 0x1bac0a0814b0e16 0xf3c47e84a9140a) (w 0x1d16338876d0aca 0x25420b86450635 0x1b2438584350532 0x52c0a0820d0eb6)) (q (w 0x1916095814d029e 0x1d1423e86eb0952 0x1dac3b788fd0ee2 0x1d16338876d079e) (w 0x1c2c36480d7141d 0x21da0a2c14502a2 0xc6418d82d3140e 0x1d6c10686570c5e))) (q (q (w 0x5144e88a1308be 0xf3c32286eb0256 0x516338876d0ed6 0x21dc385862d13b1) (w 0xc143ad820d0eae 0x18b609582f90602 0xbec18f89371421 0x27c028893e926f)) (q (w 0x1ba2502c9a90136 0xaf42318a050462 0x18942f586191112 0x1d6c10682d30632) (w 0x27443168759126e 0x51423d83b90d4e 0x12a409586450dd6 0x13cc3b588fd0e52)))))))) (q (q (q (q (q (q (q (w 0x1d14338876d079e 0xcfc20d41458ede 0x142c27f462d8752 0x8c44dd46e98956) (w 0x21dc3ac80930e8b 0xbec17c86c90eae 0x21de09581531106 0x11f416f88870b59)) (q (w 0x25cc3b348878aca 0x494090870a926f 0x1d9c1a6842b011e 0xb3418c86250bd6) (w 0x1dc449b83ff0b76 0x21dc3ad820d110e 0x12a4095876b13a2 0xba42dd41258772))) (q (q (w 0x21042b287590ee2 0x10ac255808f0a9a 0xd341e683ff10a2 0x17ac33b876712e6) (w 0x1c2c14c831b0c4a 0x5043ad820d0d92 0x494375814f0296 0xcf4254812b0772)) (q (w 0x1db43b788fd0eca 0x5143af876b0ce2 0x5160f08526824b 0x24de27f88778a12) (w 0x10944b983a70966 0x281647e84a893a3 0x26da092c1250ce9 0x105c1498a078462)))) (q (q (q (w 0xbe44f987570eb2 0xc6a4f9c42f05f6 0xee4353820d027e 0x15942c9868d0c5e) (w 0x1c22507c75b0532 0x83418a86251166 0x1dc42dd82cd0772 0x27cc3ad8299141e)) (q (w 0x1014217876b11fa 0x1d7c1e7844b0d92 0x1db43b2833d086e 0x496092876f0ce2) (w 0x492384c2930e6d 0x24942c94125876e 0x22cc3178685062e 0xcbc33647378c9a))) (q (q (w 0x28040c049f38466 0x283e42586749403 0x1a542a686e90b55 0xdfc31286270cee) (w 0x159416f86750632 0x14450046e98256 0x4842a6809f0136 0x14ac29f80d30b16)) (q (w 0x17ac33b85d308e2 0x189431584f306fe 0x7ac28583190a46 0x1dc44c485b7059a) (w 0x283c1e683ff0dd2 0x834353870b0dd6 0x5440a1814b0eb6 0x1d7421a86c902a6))))) (q (q (q (q (w 0x23f43b2833d0e52 0x4ac3b586710eda 0x274c03988e48a7f 0x11ac2378045084e) (w 0x1d9419e858b87aa 0x213420a45d391fa 0x148c312837f1166 0x16dc16681eb0632)) (q (w 0x83437487711312 0xee409581530eb6 0x283c1e686450dd6 0xdfc33a462b8ed6) (w 0x17cc4ca80d308e2 0x213604a84170c9a 0x1054291833f123d 0x26242db873703d6))) (q (q (w 0x83414c86e90ee2 0x213438581470eb6 0x1914375862b0d92 0xee450783cd07fe) (w 0x4ac2e9875f0a7e 0x23f43b2833d0952 0x1dbc3b586710eda 0x164a29fc1250ec2)) (q (w 0x14fa2a5c26f0a96 0x4cc4ca453f876e 0xfec1db8a0e8ba7 0xcf409287610a7e) (w 0x24fa092c8fd0eca 0x11f4506453f871a 0x4942248a048c57 0x1a0a322c765067a)))) (q (q (q (w 0xc5c11886250c32 0x1d6c3ac875712fe 0xc1418489c90dd6 0x47c0a08143028e) (w 0x96c41f41478256 0x167c2db85bb0a36 0x1ba63b285791316 0x35c2b180931415)) (q (w 0x1bac2cf875708fa 0x53c19082fb0d92 0xf4429f475982a6 0x11842d7805300a2) (w 0x189c444869508be 0x11f406b83190c4a 0x1dc439486eb11c6 0xf3c4e8875e87a3))) (q (q (w 0xd023b7c76d079a 0x3741ac85cd0c76 0x22cc4ca841b082e 0x189402980510bd6) (w 0x25fa426c0950636 0x1ca43ae884d0d22 0x1a460a586c90256 0x17ac08d80d30241)) (q (w 0xb8c0018625009a 0xc3405c831b02f6 0x23c13d82850562 0xf64215898b0b3e) (w 0x27441a683ff0802 0x1d9c29586910ebe 0x1dac10683d10296 0x51c38587590eb6)))))) (q (q (q (q (q (w 0xee435384f30ee2 0x1ba43b7876d0256 0x1d8433a8449076e 0x23f41db86710c8a) (w 0x51e3b2833d024a 0x15e413dc9f90b6d 0xf46069847085c7 0x17ac2e989d91399)) (q (w 0x1c2c3ad80f30c4a 0x34c09182850642 0xffc23887710b3e 0x4ac4fa837f0dd2) (w 0xee4353858b0ebe 0x15e42db40f38892 0xedc07986748247 0xcf447e81470c8a))) (q (q (w 0x24da079c1250eca 0x158c2cf412586fe 0x11f422f4147850a 0x98c2c1432181ae) (w 0x13fa2c5c5b70b7a 0x1d9441f4645872e 0x1a4605484268ce3 0x1a9e24f84a10679)) (q (w 0x100c4bd46e98b7a 0xfb23acc58b0e53 0x1d86215842500ee 0x1342335c66b0465) (w 0xd1c268476b89be 0x1dc61a3842a8edf 0x278a41fc3690a8d 0x12bc27f484d895e)))) (q (q (q (w 0x15cc1eb855a91c7 0x23f62ba855c91cb 0xe142384937846e 0x14541bd84fe92f7) (w 0x13641b284d292ff 0x27261a9842a86cb 0xfaa4e6c22d04dd 0x254c4e8c47100f6)) (q (w 0x27e619b848506f6 0x11bc2af80d3114d 0x85414b886c914f 0x280604a8418852f) (w 0x28164ba84370951 0x282e19983610ec1 0x162a506c3cd0aa1 0x123419e4a0f8a3e))) (q (q (w 0xe8c0a2448d8922 0x6e20a2c4ff0a12 0x65a248c5f70c02 0x147c2db4601804e) (w 0x134c30084d09423 0x27842d082790c03 0x145427f427989a6 0x110c21c833c9427)) (q (w 0x286627184d0942f 0x27223b7c4e30edd 0x113419e4a1b816e 0x10244b44a1d88aa) (w 0x288626e8633143f 0x288e201839d1065 0x139c4b44a259442 0x51c18b4a278666))))) (q (q (q (q (w 0x11aa0a3c2d50b5a 0x23d42de49d193a2 0x146419e48f58a36 0xab42d04a298b7a) (w 0x28ae16a8316855b 0xc62516c0ef08dd 0xa6c2ce4a2f85aa 0xbcc2de4a318af6)) (q (w 0x26fa51ac51b1467 0x6ac2d04a3789ca 0x28e628984e90a8e 0x3ca51dc1dd0451) (w 0x1612079c333066e 0x1802276c4ed02ee 0xf9c2b04a3d93c2 0x9e62578278947f))) (q (q (w 0x16ea520c8bb1231 0xb241214a4383d6 0x291612a807904ea 0x16ba523c39d0679) (w 0x11d41e84a4988ea 0x292e29085b887a3 0x293619e851f1231 0x156a527c3db1176)) (q (w 0xd3443146a58d4a 0x51419b89d094a3 0xd342684a53824a 0x295e1fd884a94ab) (w 0x218a52cca230b6d 0xddc4e84a5b883a 0x297e0f081c694bb 0x181e10c85f50c0d)))) (q (q (q (w 0x2986199857912dd 0x212a531c51b0b71 0xcf2532c40907fe 0xcdc52e42e385c6) (w 0x299e53289c694bb 0x48e45d81230679 0x11c2529c37f14a5 0x6c1a04a69891a)) (q (w 0x162a535c417082a 0x247a536c33d0a32 0x100c52b4a6f869a 0x284e1bc8a1294af) (w 0x16b2538c08700fd 0xccc2514a738aca 0x84410a85ce94eb 0x29e62b7855a94ef))) (q (q (w 0xeb448d4a7b87ae 0x9e626e82789237 0x144c1b387290679 0xcc419b845694fb) (w 0x29fe12b824288af 0x259a327c4e10c9d 0x137452a49678732 0x2a0e1a883a89503)) (q (w 0x28b2542c1951345 0xd4426b4a2d87ce 0xd3448e4a87832a 0x10ac03b89729513) (w 0x69426b4a8b869a 0x1ec03989ac951b 0x14041c181c6951f 0xdb44284a9189fe))))))) (q (q (q (q (q (q (w 0xcdc5074a9389a2 0x139415785a0941f 0x28661a28a18952b 0x275a54bc2d3057d) (w 0x275e2dd85b7073e 0x2a66272829f0b39 0x4a254dc3cf082d 0xf3c20a4a9d81ce)) (q (w 0x22862b288a0882b 0x2a7e1a183e50849 0x2a861f083430849 0x2262536c89f14d9) (w 0x1d8e3b1876501e6 0x16723b2c57b0b3d 0x288c2cd4aa3880a 0x15d42dd4aa58b6e))) (q (q (w 0x2aa61d58962954f 0x1612555c2ab0b41 0x117a556c59d080a 0x12bc4284aaf81b2) (w 0x8c03b816290a3 0x2ace1a7842a9563 0x142255ac2990f11 0xfec4314ab7895e)) (q (w 0x257c1a78ab98856 0x36c06f85cc92bf 0xc5c12785ac8b9b 0x2454517424f85b6) (w 0x3842e542db85aa 0x125c19e4abb81ba 0x1dfc4314abd8936 0x10141fd855a957f)))) (q (q (q (w 0x2b0e185870c9583 0x164c14c82fd0ee9 0x2b1e1db877c958b 0x14b4564c30b0ead) (w 0x2b02565cac70f0a 0x295c4314acd895e 0x26444204acf8efe 0x1e1c3b98991879e)) (q (w 0x1e043ab8acd0606 0x14ac2968133012a 0x1e1435487790d96 0xedc1dc84370896) (w 0x2afc568c77d085e 0x2b2c3868acf0ef6 0x2b2e5638784957f 0x2afc567c7830a52))) (q (q (w 0xcf41fd8260957f 0x1dfc5118367075a 0xfac257850295a7 0xd340e18a571096) (w 0x14ac29487810f06 0x1dfc5118ad30f0a 0xfa2281c009157e 0xe7c2824ad387f6)) (q (w 0x1c3256bc33d15ab 0x70c56b830b15a2 0x1dfc3c285290f06 0x2b1c281877b06ce) (w 0x1dd2281cabf074e 0x2b5e3868ad185fe 0x2b2e3ab852d1595 0xf3c46845038a06))))) (q (q (q (q (w 0x22643be48d1882a 0x2b1256cc77f066e 0x26643c486cb0aca 0x22cc342877d12c6) (w 0x10bc52b877b082a 0x1ca43c58abf067e 0x1dfc1b38ad9067a 0x2b2e3c38ac59596)) (q (w 0x11e404f8037127d 0x2344231812100c6 0xd44069812b0e5e 0x7ac3c0811b023a) (w 0x1e14293852b03da 0x169419086ed158e 0x100c27985030e5a 0x19342f983cf080e))) (q (q (w 0x1dec20a8647119a 0xd9c56c833d14ae 0xcfc3c3842f0efe 0x140e3bc8acb157e) (w 0xdd431e865b0901 0x118c15f838b007a 0xba43b980e311a2 0x19342eb83cf0212)) (q (w 0x1e2c20a8647119a 0x27143654109859a 0x1bb406b877d1332 0x140c3c585bb0212) (w 0x1de420a864d0be6 0x13cc55f833f085e 0x1dec202840307e2 0xd9c56c833d14ae)))) (q (q (q (w 0x1df2084c7870efe 0x1dfc56c810912ba 0x1e042998ac88213 0x2b0a174cabf069a) (w 0x258c3c443f18212 0x142c2d585650efa 0x1dcc3ba82d5158a 0x29f43c5830505fe)) (q (w 0xfc43ab852d0f0a 0x1de420a86470d2a 0x1e1c084870d05d2 0x1dec55f833f085e) (w 0xd9c56c833d14ae 0x280436541098efe 0x1dfc4ae89990ef2 0x1df455f833f085e))) (q (q (w 0x38c15e861f0c96 0x1dd43b9822d05aa 0xbf4181855f0e1a 0xcf41fd84050616) (w 0x29f43c5877f06ce 0x14ac29987850eae 0x1dec0848acd0f02 0x1dfc56c833d14ae)) (q (w 0x15244cb410986ce 0xfc61db878485d3 0x2542240c7830a52 0x1ec23545038806) (w 0xbc42dd463d88e2 0x234617f870c8cb7 0x134a084c109159d 0xb5445049518316)))))) (q (q (q (q (q (w 0x265e1cb83869143 0x16f24e2c3bf1331 0x662500c1e303ce 0x12bc43b4abf8352) (w 0xdb419e487791c6 0x8e42b8855c9587 0x4640f4804c958b 0x22ec23741e9822e)) (q (w 0x287e50f859a9593 0x25ba565c2310a9d 0x80a276c96909da 0xbd40ba81e30332) (w 0x1094558842a92d3 0x5d410f84ee959f 0x2b6e1a183a895b3 0xc6a48ac9150631))) (q (q (w 0x2d43a048a5914a 0x2b7e03a816695bb 0x11cc23883fd148d 0x2b8612c8242948f) (w 0xea2571c5610ab6 0xf842b04997932e 0x156c12c856095cb 0x90c2b04ae787c2)) (q (w 0x2582573c3e115ce 0x2d44af49619326 0x229614688a495d3 0x134426c81a9032d) (w 0x2ae655c89ac95d7 0xc62074c0e90251 0x332576c2d3027a 0xeec35a4aef8802)))) (q (q (q (w 0x2bce182879495e3 0x297e2848a5f09fd 0x2586213898d12c1 0x291a57ac34d09b1) (w 0xcf257bc3a906c2 0xd345754af9868e 0x2bf6118855095f7 0x2bfe1b9850b0a09)) (q (w 0xf2a406c8f11019 0x8c413648f1873a 0x12fc52a87fe9603 0xd3455c4b03897a) (w 0x296e1fd8a5a9573 0x12de19684b7120d 0x2c1623983a70859 0x2f20f8c1f10575))) (q (q (w 0xfaa583c0030012 0x13742694b0987fa 0x28f40d38aa29617 0x2262551c4d30c02) (w 0x2c3e2548b0d892e 0x1a3a588caa9112d 0x12fc16385010a36 0x262c2cd887104aa)) (q (w 0x285c3524b138b3e 0x14242dd84c108ca 0x157416382c30a02 0x1672161c56d0ab6) (w 0x90c438817f1586 0x1f458982c31587 0xb0e2b6855d0ab6 0x95c28382c50485))))) (q (q (q (q (w 0x14642db85b90732 0x146c17385b8858b 0x21c412a84bf0d1e 0xe662cf898b0b36) (w 0xb141cc8ac10585 0x15b42ae855b00fa 0x142426088548587 0x1f456182c70a02)) (q (w 0xb16560855d0ab6 0xe66280839b0a11 0xb16162839f0c89 0x1c02283c0a1082d) (w 0x19163cf872101aa 0x1c82561c5170a01 0x2c4e3c288d713b2 0x1e1458988b704d9))) (q (q (w 0xd4426c81830a5a 0x1314116838302ce 0x1c8406b8700916f 0x4ac45b852d0fce) (w 0x136455880210196 0x46c1c1816706a2 0xbe416482cb0562 0xf6c20083050606)) (q (w 0x25bc19e8a7b11da 0x14241cc8ac3050a 0x6f428081ed03d6 0x167c12a868f10e2) (w 0xb142cd84bf1316 0xda42ae855b00fa 0x197a010c2c50b36 0x956404800b000e)))) (q (q (q (w 0xb1623383fd07d9 0x1c6c003800b0c81 0x1cd2164c71b001a 0x1ebc003800b001a) (w 0x151c1cf85248597 0x197e25784d88a4b 0xfa239ac4af09a5 0x25042c148b787fa)) (q (w 0x25be52185b69283 0x1402521c52115b1 0x2c4e0dd8a7b8a36 0x151a2c0c9410b01) (w 0xe8408e49418a26 0xf6419e4b158936 0x1841d0804e962f 0x33c48680c8809f))) (q (q (w 0xe8e1d18522921b 0x129619883330949 0xe8e2dc83a30b75 0x164c23a842f0951) (w 0xefc1e2833c8a47 0x227c45d84a29633 0x2c6e20486a7073a 0x1c2a58ec1bb1585)) (q (w 0x2c861838b1f8a5a 0x1342591c1ab0a8d 0x16f2275c4eb06c2 0x151a58dc5b91636) (w 0xedc38c4b2589ba 0x2ca60228100964f 0x2cae2bd82e50b71 0x1c74596c52f0e3d))))))))) (q (q (q (q (q (q (q (q (w 0x2cc62bc891a965f 0x14bc38e4b339316 0x1c7c25681a709a6 0x15b42748a390b42) (w 0x15ec2cd4b359316 0x1c6444f85ba966f 0x139c2bd871b04b6 0x2cee28985b89673)) (q (w 0x15ec59b8b390b3d 0x2cb259acb350592 0x137438e8597124e 0x2cb659a871b1446) (w 0x1c6c39489750e31 0x258c38c4b378a86 0x1c6c59b85470a3e 0x16da596cb2d166a))) (q (q (w 0xf1c19e4b358af6 0x2c865908720966f 0xdb61b68363108d 0x2ce61bc839f11c5) (w 0x62c121800914bd 0x13942694b3d831a 0x2d065938876967f 0x144c5a1c52d0e41)) (q (w 0x14240e1870b1682 0xf7c320838311c6 0x2cf42694b41895e 0x7844e582c909c2) (w 0x12bc471850910ee 0x7ac08d86e49397 0x142c29389fb03da 0xe9c4e549fb8e4e)))) (q (q (q (w 0x2d042ad85770ae6 0xd1459c833d130a 0x272e257871b06a2 0x2ce61f383850c81) (w 0x82384c4350e11 0xcf259ec55d046e 0x21da5a0c51509be 0x15d45a084f10662)) (q (w 0x15744c28571168b 0x238c57582c9046e 0xc02381c3037e 0x12bc26c81a90e36) (w 0x19025a3c9cb108e 0x15740e3807d0326 0x2b162b88ac50ab6 0x8e43208193038d))) (q (q (w 0x8e62ad855d00fa 0x2b1411c85771689 0x1c6c0f084fb0592 0x211c25784d90352) (w 0x71a5a2cb471396 0x1c825a4c1910602 0x1c2c38d852d1236 0x2d1c0bd82390aee)) (q (w 0x2d2e25789cb09b2 0x11d437288850231 0x2216231845d01b2 0x33438c81530e21) (w 0x163c2c8842f051e 0x1b1c44286530d12 0x1ec38b87150e12 0x21743208b3907ca))))) (q (q (q (q (w 0x1c345a581ef0326 0x278c1e68ab11692 0x98c12f82650aea 0x8e439285630aee) (w 0x136438d817b158a 0x272c42384db095e 0x2d144718373168e 0x99633986408473)) (q (w 0x994002823f15d5 0x2c9c5a1426589b2 0x8e416481bb0e16 0x211c25784d90352) (w 0xe0c32042399396 0x1c84296870b0326 0x14244e584d90a26 0x190625782390a02))) (q (q (w 0x5ec0c883030485 0x161c2ae8b1f0323 0x13640d484f10666 0x5ec39089cb108e) (w 0x140432083990a4e 0x82339c4af0472 0x211c271833d0ade 0x12bc11c83991396)) (q (w 0x1144fd470b8e36 0x1c2c11e870f04ca 0x6441ed84010e2e 0x15bc47689850ab6) (w 0x5ec33984e3067a 0x1364423871b0a4e 0xdcc1cc85011396 0x190425782390a12)))) (q (q (q (w 0x8ec4c24191964e 0x1c6c5618b410592 0x272c42384d90352 0x64425782390a02) (w 0xccc2b78850847b 0x278c271833c84cb 0x156c164851b04ca 0x6a438d807d0476)) (q (w 0x14044e5884709b2 0x64425782390732 0x146c2c34191847a 0x15d429342658592) (w 0xcf4271826502f6 0x8f40c8855d130a 0x6a411c85010732 0x12bc4e5884709b2))) (q (q (w 0xa0421541918e36 0x1a9c17985be8473 0x1e8c21a86cc847b 0x1e2421a86ca84cb) (w 0x19061b484f08503 0x19ce3fd84350da9 0x9642ab807d048d 0x217633987ca8e17)) (q (w 0x132442c36b0059 0x9fc57043a5874a 0xf5c213855b00ea 0x1c8a4e5c9851582) (w 0x13a429249e38322 0x18fe302863e93f7 0x16f2433c8670e31 0x89c4c74ac38a32)))))) (q (q (q (q (q (w 0x2b142968784958b 0xbf43ab82ff0e1a 0x2b86244887a958b 0x12a44cc839715a9) (w 0x2c7e21b889895ab 0x16ec59cc57f0679 0x2d160bd88f7073e 0x11242cf84090951)) (q (w 0x16ec1cf895a968f 0x256e1b38a231636 0x12d2281c43d0a05 0x1ec16244b583ce) (w 0x2b1617d8ac4858b 0x27b2433c8670f55 0x3434749ed8ae6 0x290e0be8a428d1f))) (q (q (w 0x12da513c335144d 0x13045a0416182c2 0x298619d8a60896f 0x27ea11ec17d0479) (w 0x13045a249fb82ea 0x282e2218a0a9683 0x16a56cc17d15b1 0x157202dc0010bba)) (q (w 0x4022c3c9850b0e 0x11ba2eec003000a 0xdfc57b4b4588ea 0x9c2668abe9693) (w 0x12fc2608546804f 0x134c1b284f0899b 0x98e131859c957f 0x20d25a5c2d914e5)))) (q (q (q (w 0xe642934b4d86fe 0xbd42dd4b4f8a02 0xc1c185c296a3 0x1f5c2b287da96a7) (w 0xc8444785ac96ab 0x14842c08a4a911f 0x2c006816896af 0x58a5acc4bd000e)) (q (w 0xffc2c24b5b801a 0x20a42b288248b0b 0x2d7e1f089d296bb 0x16e25b0c3830a11) (w 0x10d454d4b638b02 0x15e4201859e96cb 0x10fc22980ba96cf 0x2d3c0f3850096d3))) (q (q (w 0x2db6295871c96d7 0x1c8c5b7c1910e3d 0x2dce118826e96e3 0xa7e14d829f16b1) (w 0x137451e8aa312c9 0x2c0038664947b 0x592551c803001a 0x151a5bac00d000e)) (q (w 0x16825bbc59d0b62 0x2de62c4880d12b6 0x15e419e851f1635 0x147c5b3833c96f7) (w 0x139c5bd85b90b76 0x2d9e2c4880d16f2 0x2de629985311025 0x18025bdc0d50ded))))) (q (q (q (q (w 0xbf43384b7d89ba 0x248c55185310ce3 0x2c0038b5902ca 0xbb42c4880d001a) (w 0x17ba406cb6705d6 0x15b42ce4b7f856e 0x2dee0718b7a9703 0x203411284e916ed)) (q (w 0x227c254422596ce 0xa942908670901b 0x2a8c29882250556 0xaac15285130a42) (w 0x14cc32e4aa3844a 0x2dde29987fe96cf 0xaac1528b67000e 0x2ddc0054b67844a))) (q (q (w 0x89415282ab16ce 0x12fc191854696cf 0xaac5518b67001a 0x130c2dc8225054a) (w 0xa945518b67001a 0x7bc5be82250556 0xa941558b59053a 0xaac1528671044a)) (q (w 0x1664525429d844a 0xbb411182250a8e 0x1b42112caa3053a 0x1d0214ec0a10126) (w 0xa96005800d000e 0x47408c803f0099 0x36407186e48647 0x19c606b86ee8b33)))) (q (q (q (w 0xa7436580950ef1 0x2d9e09986b49547 0xa925bbc00b001d 0x1c32e42a58fe2) (w 0x2e0e3ff800b001a 0x1c7a12ac00d04a9 0x14c45c2c6bb00aa 0x25861f08960970f)) (q (w 0x109a138c0a104e1 0x6f453d4b8995be 0x29ee41c89d8837b 0x2e2e1468135062d) (w 0xaec15e80390371 0x2e3e29487f6971b 0xf3c57e4b918fea 0x130c25f859a95fb))) (q (q (w 0x82c10687b49727 0x83624d89988417 0x223a5cac0090485 0x1d12447c2df08fa) (w 0x1c525cbc7791546 0x2e663af86b100aa 0x268a336c66d0465 0x5ac0c449a38326)) (q (w 0x8c45808019171a 0x5ae30c860f16e6 0xa2614882890b9d 0xa463eb8b551595) (w 0x2bda565c4af0fa1 0x6ec4644b8d8702 0x2e761bf863c9737 0x18025cfc17b0b0d))))))) (q (q (q (q (q (q (w 0x37c2e04ba1834a 0x12bc29587d09747 0x2e9e26e859c974b 0x29ca5d4c52b0fa9) (w 0x1f6445c8b550a46 0x167a291c7d70b4a 0x34c57b4bab88a6 0x2cfe0c58b3e975b)) (q (w 0x17dc3354baf895e 0x1f441db8ba88cd7 0x1f4c2ae84af1753 0x2ece1db87d49763) (w 0x12bc1008975157d 0x15dc3e987cf1752 0x161a2bbc1770ae2 0x1cec5d484af175e))) (q (q (w 0x2ec40dd85a50aee 0x148a2bbc7d30f96 0x148e3d388b9136a 0x26d629182a71755) (w 0x1a2429184531315 0x2e2c36886930c3a 0x8c415d86190c4a 0x1de43d382d50fae)) (q (w 0x2afc4da873a957f 0x1b44349861d0d12 0xaec30c86251716 0x1e9c16a87d70462) (w 0x4ac18c49b58ef2 0x235c254853b157f 0x80429184d308a6 0x16ac2d684ab08ea)))) (q (q (q (w 0x13144da85630a9e 0x1a4c5c586d11752 0x186434482b70c4a 0x1f5c11882bb0c3a) (w 0xb543bc87cb0aee 0x6ec0da87150f4e 0x14a45d945238fa6 0x1e4429185778f96)) (q (w 0x26d61db87ca8a47 0x1f545d28b9f169d 0x1f525cfc5a5136a 0x2e963e8852b136a) (w 0xcf25d8c3790a09 0x12bc1cc89851432 0x1f4c3e78b9f174a 0x6042e68668973f))) (q (q (w 0x2dcc15e82910032 0x183c30c867710d6 0xb542d287390f7a 0x27ca148c7d70462) (w 0xfdc1ae83910a76 0x164453985ab03ae 0x1a14349886d0b26 0x22e45aa82910c4a)) (q (w 0x16943e687bd0fb2 0x1de43eb87a705aa 0x17fc301816a83af 0x6404c80390b96) (w 0x9b45b982bb057a 0x66118860f0c32 0x4ac29d8a4915a9 0x2e2c18b886d0da2))))) (q (q (q (q (w 0x1f2c00c86250d26 0x1f3c3de89b50faa 0x13143eb82d50e72 0x141200cc7d3174a) (w 0x1f220b5c51506f6 0x34c07183cd1286 0x186433b82bd0aa2 0x14ec55f8ad48523)) (q (w 0x1a4c2d685ab08ea 0x235c2b182910c4a 0x1f2c22985a10b3e 0x64142828d0da2) (w 0x1f3c5d284c503ae 0x8c43e987a705aa 0x2e7c38a87790fae 0x125c58c401983de))) (q (q (w 0xefc4cc81d78952 0x125e35886f50523 0x1e4429185770031 0x4c424b87ca8033) (w 0x1b443e7812b026e 0x26141f44497826a 0xc2c00c45158ac2 0x148e50489748033)) (q (w 0x1f2a00cc2fd0031 0x131446b45778296 0x1ac45d485a1042e 0x22e43e5815108a6) (w 0x189418b8319050a 0x1bd406a82bd0c32 0x1e9c16a822d0aee 0x24c45c545778f22)))) (q (q (q (w 0x1de43688aa3051a 0x1f6624b87a68c07 0xa2c143820f120d 0x48418b83190132) (w 0x14c02885d50c4a 0xb5415e861f0c32 0x38c57087c891af 0xa4435888d701a6)) (q (w 0x1ce43e787cd0f7a 0x22e45a38b18936b 0x1ac43128317050a 0x35415e88d70c32) (w 0x15dc3e589b50dea 0x1f3c3e687bd0fb2 0x1c5430187790e72 0x6411687a705aa))) (q (q (w 0x2742e040198f22 0x60c0da82028aef 0x183c30c826b0576 0x2a8c1468b8b0c4a) (w 0x62135c7790da2 0x1f4200cc2fd0616 0x14a429587d30e6a 0x8840d681a50faa)) (q (w 0xbc4179873a8c07 0x235e27089408fb3 0x14842de883f0d4d 0x1f4428d8b9a936b) (w 0x1f54294852b0fa6 0x24224dac7cf136a 0x266425449098ac6 0x62c25783649413)))))) (q (q (q (q (q (w 0x20fc45d4a498fa2 0x250429787d2957f 0x6a43e8852b0faa 0x266c3e849418316) (w 0x144c19e87d30a5e 0x28a23e8c7cf0a3e 0x14a429587d31492 0x1cec4a087d10faa)) (q (w 0x16ec2de85730aea 0x52c44e47d18f9e 0x643ed87cf0f96 0x1f64553873a9283) (w 0x1f2c24e8a010c06 0x26d43e846038fb6 0x1f6624e87ca8fa3 0x14a42958acb0fa5))) (q (q (w 0x22624dac55d1766 0x1f3c3e589b50ae6 0x12a24dac0190fb6 0xfd42b54a0192b6) (w 0x13a450e85a087eb 0x1f2a2b5c2af0a3e 0x14a410c4a299756 0x140430480510fa6)) (q (w 0x7240ef85f702c2 0x1ce43e685bd05ea 0x148439d41618956 0x6020e4c7cf0ad6) (w 0x14a42958a770cd2 0x153c0b081c90faa 0x27451485630af6 0x22e414582870132)))) (q (q (q (w 0xc5c18c89a9050a 0x1f6c0f787390f9a 0x189430e82b70032 0xaf430f85d50c32) (w 0x3543bc87d70462 0x1e443d386f505a6 0x26d438a894102c3 0x22e42b68a288393)) (q (w 0x18643128317050a 0x1bd40b080d5057a 0x643ed87911282 0x72411687150f4e) (w 0x95c12c85ba82c3 0x16fc0a483a48433 0x5ec12c81190236 0x914004807900e2))) (q (q (w 0x7b41d242498492 0x1c408c811b0292 0x1c2c571800900f2 0x9242dd85bd0aaa) (w 0x58416682d30dea 0x643ed87910392 0x26d43eb40718f4e 0x1de43c8822d0462)) (q (w 0x814498831282c3 0x1b4414687151546 0x72638a826b0ef2 0x262423785631419) (w 0x34c07186790f92 0x1f2c5b98b970c22 0x1f6c30182498fae 0x1b4414687151546))))) (q (q (q (q (w 0xb4c37a82cd0ef2 0x1f6a135c7a70392 0xb4c37a82cd0fa2 0x1c413587a70392) (w 0x9243c8801902c2 0x2a8c14681c9059a 0x1de43c880710da2 0x1c543d380190fb6)) (q (w 0x354482407182c2 0x27401885c08393 0x7542e389a90132 0x187c2f385d5021e) (w 0xc5c1458287057a 0x1ce43e687bd0632 0x35423a87a70ef2 0x1c543ec86f50392))) (q (q (w 0xb4c3ec86f48063 0x58403887a70062 0x125c00c87db0f22 0x12a200cc7a70e2a) (w 0x249a018c9750892 0x271425440718ac6 0x5862b685ba813b 0x24ea00cc30b0031)) (q (w 0x23c20e4c6250c32 0xbf400c41d5906a 0x9261dd86b08033 0x12bc4238a131479) (w 0xc4e2968bb284d7 0x6600c87cb0ebe 0x1f5438a80550491 0x2e8a124c75f0a5a)))) (q (q (q (w 0x2642bb43a581b6 0x15ae28f833c8aab 0x6042a783f50aa5 0x171c2e785f90d02) (w 0xb0e25782c287eb 0x16ea2bbc49f1235 0x14b43af45c19176 0x17de03e82428bcf)) (q (w 0x1c522fcc5730b75 0xc2400c46039546 0x14240218af68c13 0x1b461bf8a5f0d63) (w 0x79e0ee81e70a09 0x1d7a385c3c1166d 0x251239cc019060e 0x15ec1d1475f8d4e))) (q (q (w 0x1ba61e386e88ef3 0xc4e39c83130f95 0x12a239cc23f147d 0x54404e479192c6) (w 0x21844778812813b 0x15461e785508f97 0xc9e193832b0835 0x84e14582130635)) (q (w 0x236c390819116d9 0x2844dc89d88323 0x147628e85048f9b 0x155e2ab85590041) (w 0x15660f581e31649 0x1b0a3e7c0550d79 0x14a43f347d180aa 0x1f661e783208fa7)))))))) (q (q (q (q (q (q (q (w 0x1b2a3edc4e509ad 0x1b3a409c6e1156a 0x1b1a370c6e1128e 0x22e62088aa3012e) (w 0x2dd2135c4dd04d5 0xa9c2cf48f18016 0x14645d849318af6 0xb9c17282a49283)) (q (w 0x251631c834085cb 0x14c439085130e3d 0x202412a49478a5a 0x1b0414786a884ab) (w 0xc6418b8209136b 0x1c0416f88289373 0x1c0406b87e6938b 0x9cc0fc82c0941b))) (q (q (w 0xafc0f983189453 0x17b42f5861b0c4a 0x28f65b8871c83e7 0x189430c81fb057d) (w 0x7ec16d4a3f8632 0x168216dc0e303ee 0x2843bd4a4989ba 0x345bb4a778f92)) (q (w 0x12bc33a4aa7800e 0x38c3b94ab58ece 0x2b562bc859e9597 0x2caa48bc9171041) (w 0x178c0724b2b8a26 0x102c06540018002 0x3433140e58806 0x4722f1c00b000e)))) (q (q (q (w 0x3433046638116 0x154a59bc00b000e 0x14925a3c231079e 0x21c25aac54703d6) (w 0xabc5ac4b6d80fa 0x7760ee88f0855f 0x14525b8c2ed16ad 0x1aea5bac68f001a)) (q (w 0xbac5ac4b7780aa 0xbac1d14b9785da 0x1a3c28a43a382f6 0x2e7e09786f89737) (w 0x28a2286c6930a19 0x17b42f7861b0ba2 0x1f3e3e787209747 0x2e6e0068b591735))) (q (q (w 0x3400580070e79 0x193e289864e8e7b 0x1cf259bc807166d 0x1adc553473d8fc2) (w 0x2adc0f088e2954f 0x2ea634788c6974b 0x2a425b8c17b16e1 0x38c3f64bb18a26)) (q (w 0x38c3554bb38f4a 0x2ed609080550d66 0x2952236c0f108d9 0x12fc2684bb78c82) (w 0x25cc1ff87609773 0xd342154bbb869a 0x2efe0e28508977b 0x2d6e005800716b5))))) (q (q (q (q (w 0x1bda531c2ed14c5 0x14225e0c9a91082 0x1bec2f14bc382ca 0x2f1602285c28bc7) (w 0x22e2105c1ef0415 0x8945b848b984d2 0x13be26684ee96e3 0x2d5a4f7c49513dd)) (q (w 0x12e44f94b5782f6 0x19ae25c866a93e7 0x27ba148c1490521 0x78447849ef8ae6) (w 0x2f2609986a0978f 0x1c024d5c9ab0d8d 0x27425e5c721025a 0x4b45e4485590aa))) (q (q (w 0x112c4ba4bc99356 0x1ef25e7c4a9179b 0x3643f14327864e 0x2e7c38c4bd18dfa) (w 0x22140684b9f8d6a 0x1e74297879a910b 0x1f8c29787e497a7 0x2f5e183876297ab)) (q (w 0x1be25e5cbcb0db9 0x280c5574bd9825a 0x280e30c8889057a 0x295457a81a9176d) (w 0x2f6e1f0846a976f 0x2be23a4c2d90e91 0x2d2a4bcc42b12f2 0x4e43514b4b88fa)))) (q (q (q (w 0x26ae5e489ab0dca 0x2f263cf852b0f35 0x2f763fb852b0fe5 0x2f7e2cc8b7b0e2d) (w 0x2f86413852b1031 0x19725a7c165169d 0x157a5f1c6610a56 0xc1c3b34be58812)) (q (w 0xdfc0a2863c97cf 0x29a60788a6897d3 0x157a5b0cb610f95 0x124c2374beb87ae) (w 0x33448780c897db 0x19742978664921f 0x2fc65bc876297df 0x14cc40d4bf3860e))) (q (q (w 0x248c0ef8b5697eb 0x248c2c34bf79762 0x5a40b2817302ce 0x2fee14c896c97f3) (w 0x2ec25fec5330ec5 0x2afa5d8c92303be 0xc2c3b14abf8b6a 0x30060ac832297ff)) (q (w 0x300e03c807b0ac1 0x2082602c3fb0679 0x2d42603c8190a5e 0xd442594b5192de) (w 0xc1bf891f14be 0x44608889889813 0x2626198851913ed 0x25225f5c57317d5)))))) (q (q (q (q (q (w 0x302e1d5889907ae 0x303611f83e50ac1 0x25264a58b171291 0x2a4a4a5c4010195) (w 0x5a457a4a939772 0x2a2e1a68a8b159e 0x10fc4ae839f0eb1 0x2ee61ea8898962f)) (q (w 0x1d8a309c6130b55 0x19ec49d4c0f85fa 0x30461bb895c8cf7 0x180a609c37912b9) (w 0x27bc44c46039172 0x1a7a4f7c3b70756 0x4fc3504c15827a 0x30543624c178276))) (q (q (w 0x1af409f86dc982b 0x5a40b88b4e9833 0x25ee07d897a969f 0x27ea418caf91061) (w 0x2df426e84d3034a 0x2be60a184a893f7 0x3d607a80f90cc1 0xff4204897313b5)) (q (w 0xea207cc43f1726 0xc2c3004c1b870e 0x201c19e4c1d8ffe 0x3086182879e983f) (w 0x13fa504c3ab1411 0x232611c4bd0982 0x23606580cf04ba 0xc5260acc171829)))) (q (q (q (w 0x1dd2482c8dd120a 0x4c43504c178dc2 0x38c22f4c25826e 0x30a64208651184f) (w 0x2d9e36a8b670e31 0x1bc4367812d0e21 0x30b609a86c49857 0x20ea617c2db17ad)) (q (w 0x1ad241dcb8b0126 0x1cf2618c6d5027e 0x1d413b4c3389d2 0x30d610b86b884ef) (w 0x30de2cd84cb0ab5 0x1d8a616c1311859 0x14ac4144c3983fe 0xd2442f4c3b9036))) (q (q (w 0x5e425f86008693 0x4c438c4c3d897a 0x158261fc7ab0df2 0x31062138ae300ea) (w 0x20fa455c8ab0241 0xcc453a4c438a26 0x31161ce84a294eb 0x26a2623c3c314e9)) (q (w 0x1eaa624c2d3142a 0x10f444f4c4b9862 0x216e42d87b4887b 0x280a626c8130635) (w 0x14a43cf4a0381b2 0x4ec3724c4f8f3a 0x30ae6158c2d0d8e 0x1f6a5f2c3fd17c9))))) (q (q (q (q (w 0x64c26c47db8316 0x4f4351419386a6 0x14b43fb4c2d8dca 0x314e2898b1a98a3) (w 0x2d645d44c55917e 0x30966128c2c9753 0x214e5a588530d05 0x2aaa5a5c9c70b6d)) (q (w 0x13a41558aad09d2 0x2932155c22502ee 0x180c3864a4d915a 0x9d443846039546) (w 0x1a942b88b749557 0x2dd609986ac955b 0x2aba457c8af0835 0x21043384c2d9116))) (q (q (w 0xbec00c46718242 0x316602a876298af 0x25e262dc2030ec5 0x97c2c2497987fa) (w 0x45a2c2c6331492 0xc0c3b14c5d8096 0x318612f82b098bf 0x3e61d880f91131)) (q (w 0x109a631c05517ad 0x2bc22084a912f2 0x23aa0a8c15112f3 0x2dc55948eb8166) (w 0x7b60f6811a9567 0x319600180090175 0x18ca633c3e31359 0x145c5924c698af2)))) (q (q (q (w 0x304033812098d7 0x14b441240678122 0x1db2636c3bb0123 0xbfc3914c6f8122) (w 0x31ce296876c98e3 0xf2463ac82505fa 0x4cc6384c778ff2 0x31de36f8c770d7e)) (q (w 0x2af4381812f18e1 0x25d435f844b0952 0x4ac40483c30792 0x2802638cc770ff2) (w 0x31c463a4a01893a 0x4f4586870298e3 0x31c43db87f91012 0xc2c6394c778d7e))) (q (q (w 0xa4438181310e46 0x31c43db87f91012 0xf24412470398ee 0x1c0e3fc8c770e06) (w 0x1c0c3fc88091411 0x31b435f47038256 0x1edc38186df027e 0x4d43918bff18e2)) (q (w 0x31c43db87030dbe 0x31b609986ce8e07 0x1f324b6c56512d9 0x31ce1188c7181aa) (w 0x105263bc2310f99 0xf3c2314c798c96 0x167c12d85ba98f7 0x19ec57e4c7d8af6))))))) (q (q (q (q (q (q (w 0x194632884628cf7 0x1e7a63fc30318b1 0x22344ec4c818462 0xbd400481e89907) (w 0xafa642c24300f2 0x305a0e8c1d903a2 0x53425441d99026 0x8c41394813893a)) (q (w 0x321e1848784982f 0x322624e81410951 0x271a406c3c31019 0x148451949c78af2) (w 0x278451c84ac9467 0x246a51cc4e911aa 0x31a63198c690986 0x1c478892317dd))) (q (q (w 0x2fbe5ac800d0016 0x124032852f127d 0x4344ef801500a2 0x239c3ca8671021e) (w 0x1fcc37c87190d6a 0x179439f82e50fba 0x189431385eb1112 0xb3443387ab062e)) (q (w 0xeb41d98b930246 0x48e63483bb076e 0xb962a085b10b35 0xb9409182f30549) (w 0x2b5448d4123876e 0xedc09182850fe2 0x1e5434b86f88247 0x271c48d42e58f56)))) (q (q (q (w 0x16c61d988bf1636 0x1d7e1d9875f1235 0x2cca091c1230b61 0x1e4a091c12302f2) (w 0x96c2cf49c78ce2 0x271a599c57b13bf 0x2cac3ca49c79782 0x20ec29782d30fea)) (q (w 0x1be43be86d511ce 0xa9c14d87ab0fe6 0x2ccc3af85c10b3e 0x5ec0bf857b165a) (w 0xedc43383b30246 0x2cc2091cc690776 0x239e5a5875f8986 0x48e0918b2b88ea))) (q (q (w 0x168e2748b230b45 0xedc3f889df17dd 0x168e2da85b30b46 0x248c4efc52f0fe9) (w 0x240a591c7f30966 0x2c8c46082851406 0x1e5445d813d0fba 0x77c3d586b50df2)) (q (w 0x16cc2d182f305ce 0xedc1d987f1059a 0x2cac47385b10776 0x16c60018c1a8b47) (w 0x22922d1cc690b45 0x20ea2d9c093026a 0x18fc0dc483b826a 0xf41c5837586ea))))) (q (q (q (q (w 0xaf46138463039a 0x19f42eb86550582 0xf607185530cfe 0x1c520e6c1351329) (w 0xe2e24b8313060a 0xe2c3d382f918ad 0xf0c55e8bce8717 0x125e18286088787)) (q (w 0xc4c24b83030491 0x125e18180188493 0x1682131c25b04c5 0x2272304c59b18c2) (w 0xc145cc463f8286 0xf1444f47a78032 0xc0c2f348a5813a 0x5ec3bc40198032))) (q (q (w 0xf0e0a583c28bcf 0x1f541dd84970f4d 0xd9c2b540198032 0x157c0d583fb0a8e) (w 0x15b42748b8111aa 0x13a6318860a892f 0x13d62d784f508c1 0x141c5b9858d15f9)) (q (w 0x192432b86170142 0xade1e78653056e 0x241a2b5c5650c55 0x68400981d304a2) (w 0x30c18d80670182 0x11ac594846e8027 0x686098869680cf 0x57c53584c70aa5)))) (q (q (q (w 0x2aec2e2860d0c72 0x27c28380e301c2 0xd6c1e784170136 0x4c18b409f882a) (w 0x2cc05b86608027 0x1e8c147878c8167 0x1f9c071879e816f 0x5d429084ee84a3)) (q (w 0x131e446874886b7 0x13be04b8a070831 0x28aa306ca7d0b45 0x1fe2315cb731146) (w 0xfcc1e946318772 0x1d8a1e9c4190836 0x194e17e83f38a5a 0x1fe23bcc30b18dd))) (q (q (w 0x1de63bc87a7876e 0x77e2de81df0a01 0x2463b187a70121 0xb54416849d0ff1) (w 0x1f5a3fcc7a111c2 0x210442c808f1572 0x1de439187031012 0x1f5c5d689d891cf)) (q (w 0x239c3f4837f129e 0x205c2f583070f0e 0x14ac312876d103e 0x1fe418c852d0a52) (w 0x1de439187031012 0x22bc09047f98f42 0x34c1e6833f1207 0x241e238846b0752)))))) (q (q (q (q (q (w 0x241c1bf8529103d 0x1c0c18387870142 0x1fe41f987790e46 0x207c5378816920f) (w 0x241c3eb85290a56 0x24c454a82548faf 0x20ac5618a35143a 0xa3c16688e10dbe)) (q (w 0xc6c18c882d051a 0x239c2f58625145e 0x207c40b83070f0e 0x14b4294852b0eda) (w 0x1fa43d087031012 0x1afa12ac7f90fae 0x95612a82170c62 0x18c61c181c30a11))) (q (q (w 0x95612a87a71049 0x1b7e12a8c750f6d 0x1c8c02a83bb0d7d 0x1edc17e87630ef2) (w 0x249a12ac6df04aa 0xecc48d88bb14ca 0x1ac61bf86b08d7f 0x2ef22fec0730bf9)) (q (w 0xd2236fc08f085e 0x310c62943498662 0x3341b789568e07 0x114453640c98192) (w 0x25942d0436f8896 0x1eaa225c59d0af2 0x167636a8719026a 0x2af41df814d0f21)))) (q (q (q (w 0xfb61ff83ec8edb 0x1de63da89c50631 0x14023c3c44915a9 0x5f429141c18382) (w 0x1e4619b8c1a8a47 0xa6e14d8571174d 0x10141b3897508b1 0x11662668ba71492)) (q (w 0xea23d0c0031789 0x131c4d447a7872e 0x1ede3d3833c898f 0x21523ebc48f14b9) (w 0x1fa62548405162e 0x30fa3fcc4c1178d 0x4bc356480997da 0x205e61286f10e22))) (q (q (w 0x168a40fc56d0ab5 0x123c50745a3844a 0x20ae19c8988904b 0x287a416c4cd1445) (w 0x22fc58d48559726 0x12460ae849091c3 0xdba306c2250c19 0x1dfc44c436f88a6)) (q (w 0x13b65c984ec91cf 0xd22483c2571909 0x5e424b4349866a 0x255e39b8416892f) (w 0x2772494c9290e19 0x53c2544965906a 0x265606c86f89313 0x244a4eec3cf1851))))) (q (q (q (q (w 0x1c5c3928a03879e 0x9de13b855e940f 0x1b52507c56f186d 0xfc08e4a1f97b2) (w 0x71a01fc1070206 0x9042b041c7972a 0x24a4392424187ca 0x2de05b877294bb)) (q (w 0x1e143da828f104d 0x5840f5891894df 0x2aee1478a2a9233 0x2432561c2d51075) (w 0x2b0c3d5490d82ae 0x1bbc16f87a495ab 0x15d432d48dd91ba 0xfe01f8118962f))) (q (q (w 0x2c262388b0908e5 0x6c035803b127d 0x13fc3fc85089637 0x29a61c08a688ff3) (w 0x8c4231888b0581 0x22a420d4b23879e 0x14ac3d848a984e6 0x28741564b298f6a)) (q (w 0x1eac09e86b4855b 0x258c2d04b2b8df2 0x2cc62238426965b 0x278625789e10ff1) (w 0x2cf2599c2fd10cd 0x5a42b045718ae2 0x109c2378adf00e6 0x2f6c1f089d3070a)))) (q (q (q (w 0x2d2e2b887f8967b 0x2e5603d807910fd 0x15d410c8c050abd 0x344c281049733) (w 0x2c347800716b2 0x72c24840079732 0xe615e82bb0072 0x1c443728c2b1349)) (q (w 0x288c4df82c8820b 0x64414d84dd0a46 0x14b45eb429b8e36 0xa6c5128b208593) (w 0x41214dc71b113e 0x41638886c70532 0x1a8c3b18209110d 0x25e40a883070256))) (q (q (w 0x54617d87110e36 0x13e40c084e902bd 0x117c22e854d00de 0x1c5c1e78a070ad6) (w 0x54438a406f8e4a 0x131438b829500de 0x1a4c33b888904d2 0x1c4416f872514e6)) (q (w 0xf24390406f85f6 0xc5418b853d184a 0x1a24082806f0b22 0x29cc34d86990c5e) (w 0xbec38882df1216 0x1be39287270dca 0xc1c082c5310ec5 0x1bc3918b6f02a3)))))))))) (q (q (q (q (q (w 0x25ac44f8abd0536 0x642037c4750e36 0xff444c415f876e 0xa5621f89728413) (w 0x1664557888b1275 0xc0c1f9429b85b2 0xf3c14d870e85bf 0x1b9414a871505be)) (q (w 0xa6e1188852852b 0x1c9414d82df0e1d 0x1c5c23a8209052a 0x1c3455e86e512d6) (w 0x1c9c037815f0e46 0xedc390871b113e 0x57e1db872080df 0x1bc38e82098a56))) (q (q (w 0xa561508baa80df 0xa8638e852b0e41 0x30d21f9c40912e9 0x14ac3ff44e98a56) (w 0x126424a889f183e 0x14f618387848a47 0x148a34cc30317a5 0x1bea291c3b70762)) (q (w 0x227438d86b7025e 0x208238ac49d1356 0x1c8e3d987831242 0x214e067825d0195) (w 0x1bba443c1310635 0x30a206bc0d70b32 0x166637786ed0142 0x227a490c7af113d)))) (q (q (q (w 0x1e4a4bcc49d0df6 0x4824dfcb7b01ae 0x138c44f49c39386 0x29ce2b6898a940f) (w 0x186c49d892515f9 0x4dc35449258cf2 0x2b2c3bd4aaf8eea 0x235e11088d69597)) (q (w 0x1ea43f58bfb0da5 0x14ac37e47c98f92 0x4c43804b218e02 0x10d43634b6f8e42) (w 0x1546074b7b8e4a 0x8c443e86ec9733 0x2eb62a689130956 0xa6437682fb0de1))) (q (q (w 0x289a14cc6c50526 0x146c0ef4a278a92 0x146e1cf8b2483bf 0x167a5e2c3371235) (w 0xf6c52b855f148a 0xecc48d8a470ade 0x96c5d44a4586fe 0x5844608a731726)) (q (w 0x29ce2578c02948f 0x2e4e1eb843b084d 0xd1c1b68acf06c9 0x2b045c44347895e) (w 0x17e25c4c3d7130a 0x22fc4ad45f9893e 0x2ea609d86f892b7 0x2f1e3be87cd0e31))))) (q (q (w 0x25aa419ca571065 0x24645234a57878a 0x2c940d28b7c948f 0xedc10541a59616) (w 0x4dc390420b8772 0x1c325e7c7b50d7a 0xf0c6364aaf955e 0xf0a3d7c7af0d5a)) (q (w 0x4d409b869f0d6e 0xadc61346b78f5e 0x2a2454547af879e 0x2f662b28afc9513) (w 0xdb6566836d0679 0xf6c2ee848d1095 0x2eec3331692 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782645162543749576811622776838),(3,5132051337499854574891833459310760),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,239478555724302879372056982676053456799775627191435274),(12,14362787926),(16,9187577560622870315190),(19,128106460790951),(24,9187564041576979857568),(28,52174349017582079009859655311515041832),(30,2332739577330310856679650824142879),(31,4462669911486872350414054800654482),(39,53199082463666751790989448),(45,19948973277228446670471174),(51,66499000698567076326113426),(55,1013431425616298014),(56,1139543212648267893),(70,534854175943384603354314457224),(72,16241770610),(78,1026944424863801489),(79,4126103387115895442750361603291121354371489819),(89,8855405529915917942896),(91,9150449853955188408377),(100,564567458592767445992035500180),(107,6862900449929091866651),(114,8154420235271450837128),(116,720663362091008139),(121,123709353738286),(122,8855279415932480438384),(124,9187559537977352495319),(129,981886983952629915),(130,1425515),(132,14564114486),(136,76473561115163589048770715),(137,121508719665298),(145,9335174030109896605854),(146,9298240006267967594700),(162,9298240006267967611082),(163,7708108006276379231926934898696224),(168,1499243),(175,123705662242846),(176,1139547611231649980),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,1085496717511073962),(182,14794739135668052885538),(183,92918531571846),(184,95117554827398),(185,99515601338502),(192,194620672491619),(196,10847144907794660253702),(200,133606770196510),(201,1040455773166362759),(203,819750800968704134),(204,1035927981128999046),(205,1035927981531652230),(208,11806208973589243486237),(210,75264524664630714949877934),(215,900821639964467334),(220,10994736874783114616842),(222,1139539913509134509),(224,1062978719843836079),(227,56221766037669437796352171),(228,11843327642267988451354),(230,10551929459065653248025),(232,1414190210337841178),(234,1080987070703943824),(235,8412728726285708402833),(236,1116998272919207993),(238,1026919682966642856),(239,1139539913509404845),(243,129206173704365),(244,544755278406032920444406988938),(246,71636972226331059042861204),(248,94902890714777104454901799),(249,86742825904327641916506138),(260,123705662169118),(261,123707943428143),(262,8412728729038312677529),(265,11806208971389213605905),(268,139102986346675),(274,139104932995265),(277,8855301946026721869968),(281,13429734148749316948012),(282,11289920815357093109778),(284,972895730301067431),(286,9335151509361906786461),(288,1094498968694907027),(289,837769598330101906),(290,1089973376620331187),(291,1089973376486105234),(292,1753174),(295,114859759342597481028821024),(296,8855419042361449373723),(298,16241868914),(304,120960977617035),(305,136904768463029),(306,9150422813659485626426),(309,616567590700050082071458529454),(312,11437373169657520111647),(315,9003105598140916899991),(316,75264598474127207284015278),(317,9335151511563212128460),(320,9150404799260976144438),(324,123617129618052973334986786),(328,1026944420635943057),(330,1121530462734835865),(331,96718677800186443045756969),(332,702645112874147868),(333,37783396492986988307603485),(334,963853886832238615),(335,1121521114201645228),(336,131956831666206),(338,123157383315624),(341,1121529364297031849),(342,9187523509178924015769),(343,9187500967539676381337),(346,1116998273120780440),(347,859166961513258265664530341919),(353,9335174031210683621558),(354,133055739748507),(356,1499249),(357,864790096045736000),(365,37782289463144991374442527),(367,1532017),(369,626472924366164552817562976456),(370,96722330575308749361578016),(372,124807925784691),(393,14362820694),(400,12765709898993713274909),(401,544755279439118145865691332752),(403,188030850195478),(407,14942313105852063088706),(416,1468229558448218118),(419,8966176092743297212554),(420,118210990121095),(429,9335169526511208628397),(434,127008761258150),(438,8966176092744169758924),(439,76473487373228242582053017),(442,32039338462682140754927626),(453,14362001441),(458,15200603556079129411596),(460,129207784546474),(465,9335151511563211907253),(466,117570471193471488694116358),(481,1085492869622636697),(488,120410079993883),(489,846853145309220564801958363154),(502,1103514964244193426),(504,123707272855606),(505,1103514415159582941),(506,4125806661722910743014263376384913609589063714),(522,12618090910408166268998),(542,9335079445721964552407),(546,1026940026482163865),(549,76473745614134474224230584),(555,1117015867454570701),(556,75264524642103368145567896),(566,8117553796212875042955),(576,128657961435190),(582,1026942225773822109),(584,262473513392659557448776220682),(587,9335174031211085840553),(594,1135028616763613340),(598,16242262243),(600,15705358563),(601,16242229475),(602,15906717873),(603,8892398125847945208020),(611,37781108803955435071840278),(614,16175112368),(618,1044962122311188519),(628,1035907086716248113),(629,1085494518957547689),(630,623997044361407791259610415304),(631,284752808613717738307371589657),(632,1117024664621220008),(634,940939006552453628518105317402),(641,8412728729038447386839),(643,12617969311018801094687),(646,15200680128819680215100),(648,118211795427475),(650,8966135553199758000274),(653,1121528813870227632),(654,1058458625931321514),(657,139103657795805),(658,9298244509318241452204),(659,1135039063399170220),(666,1783487032204247086),(670,131953140301878),(671,32947139632030936394186758),(677,7626953570371634206016490371997718),(680,13651113095329869389874),(682,117570471175457090184601610),(683,9187573052623585460403),(684,1121528813870096557),(692,13724918087124272185396),(693,37783396492986989851140125),(696,1121529913650462901),(699,1139543212178514077),(704,9150688575525389566132),(705,1117027414004367540),(706,76171514204273961841918163),(707,9298276039463032750258),(709,9335169527061367455956),(716,30908242686812259557619734455641169948),(718,1008911880251703329),(721,139104932995288),(728,1053962173263954055),(729,2398324453952576544793),(736,9335151504965135564988),(737,126458200146054),(738,14499438098204019736582),(739,14315123789751604543522),(740,2312442300355490579888528234397714),(741,14942159955973048975366),(742,123615100291544634567647238),(743,15089887040847405711394),(744,3449143),(745,10551929440373620023313),(746,3514655),(747,3547451),(748,14647165200672710262850),(750,601709891897298876105409937543),(752,3547417),(753,810742502202245148),(754,3416349),(755,9335174029561348718773),(756,3547421),(757,3383583),(760,1121530462063755417),(761,3547423),(762,14499591230488700059682),(763,950361788171845811),(764,1139544310683238557),(765,3252579),(766,120960977133715),(768,8560329705972183711912),(769,963870386419859479),(770,3350827),(771,2271877479334687806636249575604240),(772,75264192533143952200892568),(774,9335174030111171969228),(775,3383607),(777,37783211994006760236449824),(779,3547447),(780,3383611),(781,3416379),(784,129207314866311),(785,80273610948675),(789,309519768837001462063827255318),(790,1540342129074257942),(791,3547457),(792,129207784300683),(793,1121530463808970968),(794,1058466873409683661),(795,15052993570294320398402),(798,120960977551507),(799,1139536065151099033),(800,136355549880488),(802,8855274911783164182555),(804,3449175),(805,3514711),(807,9335137998015349399721),(808,1292583126337929242),(809,1581169),(810,3514715),(813,1139544860908757149),(814,1035908187906162790),(815,1094503917571063974),(816,1080944184179867760),(817,66498779238544706291048588),(818,1053922586415644778),(821,277331515939561726010775109666),(822,14905473674646081077292),(824,86445058993852977741291542),(825,1117015863091470423),(826,16108044462),(827,3383667),(828,3416435),(829,287236849089221411937397956634),(833,11585118278274758623261),(836,3449209),(837,3039553),(839,1026919683100868776),(840,972895731106177177),(842,3416445),(843,11806208973589243494429),(844,128658296922170),(846,1116998273120780461),(850,9003105606939157643476),(851,1139536064882999453),(856,1058471271926030475),(859,72846082531392026856136735),(863,1139543212648333531),(872,8670996659618042036398),(879,127008022142999),(880,1116998270905163831),(884,76473450484243692306800785),(897,9335137998015148032176),(900,4464634531228745654297),(901,132506453704849),(906,76472860120841953781874721),(913,792356587177400500631468638240),(916,139104060383445),(917,11585118263981107462170),(919,819735405792378934),(922,1094503917638443174),(923,849303339624973870246088081440),(924,1094498968963309715),(925,963869287847886934),(926,981883686357368922),(928,123155101335686),(929,36574286156372784414244886),(930,284744042757759830836367278102),(932,11585118260681968443421),(934,11584848044704326213661),(935,86441553801710807428620317),(938,1134987379708313724),(940,9335169527061367455961),(943,139104933028081),(944,8929206035155875692742),(945,1425454),(946,1139547609419415733),(947,16108011694),(948,15705309231),(949,1085494518957547718),(950,9187505493130878361745),(951,1121523315976626377),(952,1040450275608436886),(956,792357796324581029851909455904),(963,1139547610023633080),(968,1053962173867933834),(976,126458199761035),(979,1679558),(983,299616249518986732075724759071),(987,125358554284230),(996,931005870987166365753912754266),(997,16108044518),(998,26296202859679909463449626),(999,1080950781652107311),(1000,1134986279256449055),(1001,131956025942106),(1003,1139543761330290893),(1004,104576695600647841765384221),(1005,1121523314097250473),(1012,626471715514104891236194934944),(1020,1058470170803470504),(1028,626465367804920604102992543777),(1030,9335137994166656237728),(1033,1139534415279661201),(1035,864778000343892001),(1039,1139547611231699154),(1042,9335169527061702992077),(1045,1139544861915750605),(1046,132505983983792),(1048,601708682971479263127449272524),(1049,1058471271456252108),(1050,1654985),(1051,1035907085977903135),(1052,2629919),(1053,2398346975798534291481),(1054,1117015865776586809),(1055,132506990485680),(1056,10551947470165694996502),(1057,1697892797673570336),(1058,1008908577219534875),(1059,1094503917638443206),(1060,3088695),(1061,129207382008018),(1062,623996742166823858302160109778),(1063,118211661611159),(1064,614091710584585833374241325254),(1065,7969808679346279465096),(1066,9298280542513307295960),(1067,15302557841),(1068,86441553801713007995387935),(1069,8855301932278463569979),(1070,1117015867252736089),(1071,8412683683694915035271),(1072,16108011627),(1073,125358889926854),(1074,14698463371),(1075,1008911880251637793),(1076,1094477525801844870),(1077,11437526296992653131814),(1078,11806479192865622130736),(1079,14430052502),(1080,837771247731761298),(1081,139104596893867),(1082,2629947),(1083,76171292834334579537576138),(1084,914316493377454108),(1085,8412728728488691105946),(1086,1044962122311065775),(1087,1139547611231568050),(1088,1139543212648317130),(1089,12952387614),(1090,534845713757813220527819587718),(1091,11806208971939439173661),(1092,3383643),(1093,2842939),(1094,2580767),(1095,37783211917454912755327005),(1096,1008927827263987836),(1097,125359426871515),(1098,139103523578077),(1099,1139536065151565984),(1100,15302664404),(1101,125359426838681),(1102,1139536065151107225),(1103,1139536065151606984),(1104,309521584070535900715809177632),(1105,2629943),(1106,1139536065151049873),(1107,777500098112323837167787278395),(1108,26297162157928486757777430),(1109,16926990787607296603275286),(1110,16980418780),(1111,1292580927314640918),(1112,26599578080260235488083990),(1113,3383639),(1114,3088727),(1115,995415378779332754),(1116,711652309847171095),(1117,1139536064883155144),(1118,8301854576272678551606),(1119,16980418748),(1120,1139547611231617208),(1121,1400652473420890154),(1122,18136064257745605194104854),(1123,1139547611231699122),(1124,1094504467595583658),(1125,1139543212178546909),(1126,3416411),(1127,2842967),(1128,106115086336030),(1129,138553565610096),(1130,1139547611231748312),(1131,9335137998015349252265),(1132,1085494517078286505),(1133,131957100101662),(1134,1135009371148263485),(1135,8486340029205837258813),(1136,139104060244156),(1137,1094504467595583690),(1138,1139544311555875029),(1139,123709286694966),(1140,1058470171004756141),(1141,972895731307700371),(1142,133605831188693),(1143,16108044391),(1144,1026919682631098536),(1145,15705309358),(1146,1139539913106604205),(1147,138554573168812),(1148,131956429463696),(1149,37783211921949166198521888),(1150,1139544311555596466),(1151,3039543),(1152,614471),(1153,26297162157915841098891286),(1154,623968930305139101836910133274),(1155,299482382099009004660265329923766229303440),(1156,1693488165703065656),(1157,9298275992726473170974),(1158,304924905965468774488509382595634906923144),(1159,455612715245090992391564951686),(1160,9150639008432972570679),(1161,13651153631026661179442),(1162,19647258443765338347929626),(1163,9150639005139001606187),(1164,1139547611231649965),(1165,16175104212),(1166,15772205195),(1167,15772377286),(1168,9335065932722649694272),(1169,1139543212648317098),(1170,8458391268877788209022059355234330),(1171,1139544862318485724),(1172,7084369466306188484638),(1173,13651108582383788974135),(1174,9335079442422691348680),(1175,1117027414004408500),(1176,1139547609419391129),(1177,123154966372383),(1178,123155906691119),(1179,1139544311555612853),(1180,139104060407989),(1181,11585073225236054728730),(1182,1103514963975757970),(1183,32039338462675541940060166),(1184,139103993176234),(1185,129207314825370),(1186,1765467133854670854),(1187,1139541008456212510),(1188,8412728725738905321619),(1189,65289853522512868277403784),(1190,1094495120404332698),(1191,15503909066),(1192,1044962122311000233),(1193,1058469622188753101),(1194,7084252354570109820987),(1195,42041297796418856933272514776873041942),(1196,8412710711340798935190),(1197,16980320444),(1198,1026944424662982860),(1199,125358755201159),(1200,8966144560948835467414),(1201,1121521666642092236),(1202,130307430449354),(1203,1026942225236975816),(1204,38219199569457789082617262005680308358),(1205,1026944424931451080),(1206,113643639274792352479641625),(1207,139104597278893),(1208,8302007727800959885463),(1209,127008090284242),(1210,132506453811412),(1211,9298280542513307254996),(1212,1139534415615557660),(1213,1058466873409265803),(1214,990912329109119178),(1215,1085496717980950733),(1216,13288824971),(1217,1094495120471548054),(1218,133605831123122),(1219,1094498968963555482),(1220,1013430876934512797),(1221,136905573990569),(1222,118211594494102),(1223,819750799357165599),(1224,284753715345052498618726211606),(1225,120410617782426),(1226,1008892084545347611),(1227,128657491804298),(1228,1026944424662892697),(1229,15503794342),(1230,1099011915513651410),(1231,1292566082363932698),(1232,1121520016703504534),(1233,127008761045127),(1234,11806479192865420607517),(1235,9297978704020017471542),(1236,10551803340134145040406),(1237,711654513233231905),(1238,127008023134358),(1239,15705317550),(1240,139103993348301),(1241,1711502556964552764),(1242,9150404794861318774800),(1243,1544765462205054998),(1244,792356585258722879859044245536),(1245,16926990841650492131721238),(1246,26599578080272879938953242),(1247,8043618172539943247899),(1248,1085494518957400233),(1249,27808651527870649867649046),(1250,9298239962829606625341),(1251,86446239720617418101612566),(1252,1040450275608019079),(1253,1094498968695120058),(1254,1396214294534086678),(1255,1121529911972389045),(1256,8929215044004330766538),(1257,118761685926023),(1258,616561847416868611005405929655),(1259,1139544862251368668),(1260,10551929453568162258970),(1261,616567892894588977933727752392),(1262,284754017687187866718277197846),(1263,15705309287),(1264,75264598447103409489789108),(1265,1058472916629209118),(1266,1121523315976364201),(1267,1121529913046130869),(1268,1121530461929537689),(1269,11437373169657520209951),(1270,1139544312226996437),(1271,1139544312092852449),(1272,1139544312227045589),(1273,277331515939597768003812868140),(1274,1058469622188777682),(1275,9335151509363786260680),(1276,8929282601297611768013),(1277,623997044324487282064853745838),(1278,9187573055923462799573),(1279,1094501717541314773),(1280,9335079445719749492893),(1281,111830250545370408986271794),(1282,8892357587952868188320),(1283,76473745618639724729868509),(1284,1026944424863858841),(1285,1121529362753708233),(1286,8855419025868774957083),(1287,75264598429080764441837767),(1288,1139544862318362829),(1289,132506923581645),(1290,1292568831210225696),(1291,1121521666105204940),(1292,136904701657289),(1293,1040450275608289415),(1294,1121521666105114777),(1295,1008892088638775327),(1296,623997044361412295409798979800),(1297,15302631641),(1298,76171514204273961842016477),(1299,9298280541962477576307),(1300,777520038599202472565867233302),(1301,11806479192865622130720),(1302,1094495670428213395),(1303,11806479192865622065184),(1304,1139547610493149365),(1305,1139543211641249949),(1306,1139539913106366621),(1307,1121523315305275561),(1308,9335174030110903435433),(1309,7084346957107501006992),(1310,711631420401696798),(1311,19647258443765338683473946),(1312,76473745663678469782593736),(1313,9335169526511208620205),(1314,9187573055923731333339),(1315,1139547611231650008),(1316,1121528813870317752),(1317,1139544862318100653),(1318,76473745663681218024734920),(1319,626472924476876542457144828104),(1320,1040456872812536020),(1321,76171255940846431783051478),(1322,127558852821207),(1323,1026944424931451025),(1324,1139544861982884057),(1325,125358889951443),(1326,9150449851754554531870),(1327,8670987639222433071242),(1328,9335174029561080512725),(1329,1139544861915488429),(1330,134705946779861),(1331,75264524669136513131020501),(1332,1026941124986773643),(1333,103375185313602399407587400),(1334,626472622208501129055070486728),(1335,9150666030035837517881),(1336,64383048328715367900954771),(1337,1094503917570711699),(1338,1008927827197239452),(1339,8043744286519219970071),(1340,1121529913046376658),(1341,11843201538727830872090),(1342,9335137998015148269772),(1343,851282596369686674),(1344,1121528813870399703),(1345,15503802503),(1346,127008761110663),(1347,127558852468871),(1348,1058472920522350726),(1349,1040450275607920774),(1350,1044962120431968425),(1351,127008022683795),(1352,8707921672960638042284),(1353,9150666051479267909830),(1354,1121523315305160857),(1355,11584848044703789326362),(1356,1121530463137489065),(1357,12618090910408166268950),(1358,720663362091008147),(1359,1094493471136882835),(1360,1094495120471548105),(1361,963870386016215063),(1362,9335174031760506552548),(1363,810742502202146832),(1364,136904500322521),(1365,102266997989522),(1366,5050921699085469258634026959601832),(1367,7084369466307731963937),(1368,116009685147786),(1369,118761685704839),(1370,133606770761902),(1371,1094503917571096746),(1372,127008895590550),(1373,96718677800160054364004384),(1374,1026944424931295389),(1375,76473450448211049077776560),(1376,133605831155925),(1377,37781330205429360616488985),(1378,12953460790),(1379,16174727222),(1380,9335079442422691332250),(1381,8043618185727237677083),(1382,1094503917571219669),(1383,972895730300936330),(1384,100066228961334),(1385,981904030141407378),(1386,554655170651143626399246663705),(1387,100059853537310),(1388,9150670557827942441133),(1389,14430060745),(1390,8265109706363072823434),(1391,98416425255046),(1392,8412728727934975844506),(1393,8966135548799832473746),(1394,1094498968963571890),(1395,73450582456316567458594962),(1396,125358755274887),(1397,8523413684433464967302),(1398,11806208973588706598929),(1399,65289853522526062886723734),(1400,16175071248),(1401,15033688122),(1402,127008761372838),(1403,125359024062618),(1404,1013430876934234265),(1405,8523413693779313803398),(1406,111829918476942290041921591),(1407,129204025663563),(1408,11437499272096421175334),(1409,15369691238),(1410,986406529988247702),(1411,963870386017198219),(1412,8929210537655118545042),(1413,1121528813870399654),(1414,125359426871453),(1415,1026944424595423389),(1416,1139547610225057952),(1417,1139539913509036205),(1418,8301958174457740894356),(1419,1139544311152943261),(1420,125359426797713),(1421,262466260686404690902738231319),(1422,1085496717980590253),(1423,125359426838743),(1424,131956831649820),(1425,284753715308100463677694885914),(1426,1121528814205984944),(1427,16174530590),(1428,131956831944768),(1429,1008911880117420065),(1430,9187523509180333392056),(1431,128658296782878),(1432,1121514518809354390),(1433,1008902534402801697),(1434,1139547610761887925),(1435,1080962878159519856),(1436,9335156008563756302517),(1437,1139544862318485692),(1438,8966176086696251818199),(1439,1121523315976298665),(1440,8855504629451973951669),(1441,131951998918686),(1442,120410617364573),(1443,111829881506892948957519927),(1444,129207918878874),(1445,9187573052624592257192),(1446,15772377289),(1447,9298240006262598221958),(1448,76473561092630749182853276),(1449,129208053055627),(1450,9298244509318241558704),(1451,9335169527061702738093),(1452,124806650757288),(1453,1026919682631073959),(1454,9298249016208954138736),(1455,1094495120471548039),(1456,1080990369574109323),(1457,9335169527061367193780),(1458,103367622207080622914215958),(1459,1008893188151312417),(1460,75263934283211826116313222),(1461,9298240006267967250602),(1462,950361788373188787),(1463,8855148809891133005857),(1464,1139543762806513837),(1465,11437499272096421175318),(1466,7084198277837396107289),(1467,1053921484755820575),(1468,15705358383),(1469,9150296712869919252510),(1470,75264524642109965081100456),(1471,3039519),(1472,1139547611231748280),(1473,1035926881885814886),(1474,1053929183887835183),(1475,128653464829999),(1476,8966135551550423122054),(1477,11806208974138932191257),(1478,125359023669387),(1479,16107962475),(1480,16108044512),(1481,1094492921246458006),(1482,1139547611231117459),(1483,1139535513248047272),(1484,12952264721),(1485,73450656238788712510881960),(1486,129207382007955),(1487,1008893188419747873),(1488,70126220951324129169359015),(1489,86742604520875811462660118),(1490,1094503917571096749),(1491,1121530463808970936),(1492,1008892082800304153),(1493,1121530462734844057),(1494,4125953682149676098323362418033412746221412380),(1495,9187573052624927580329),(1496,76473450479738993235148974),(1497,9298140900131283918875),(1498,708167595791243854139286085654),(1499,1117024664487215319),(1500,1026944424797200595),(1501,9039994594235728462039),(1502,127008090284182),(1503,1058470170803527819),(1504,86446239585456102966550550),(1505,8670987639219748421766),(1506,16175104205),(1507,554652149554205800031737610266),(1508,131956831895610),(1509,8855148809893817745441),(1510,1085492869623128217),(1511,8855301933380123099169),(1512,8486484144393913065499),(1513,128658297012282),(1514,128658297274458),(1515,1499182),(1516,916113412467674390415538610231),(1517,1094495670428688586),(1518,16108011744),(1519,981871590654828571),(1520,136355549855864),(1521,1080990364205138054),(1522,133605495578802),(1523,16108011703),(1524,9298240006267967594643),(1525,1139544310817661106),(1526,1139531116342124698),(1528,15705358510),(1529,15705358519),(1530,138553901154351),(1531,626472622208528154501192302766),(1532,74962367019223544285446278),(1534,1425511),(1535,1302574),(1536,304929558669131933395574768967812839014544),(1537,133605830647955),(1539,136355147202680),(1540,8929282597996861964423),(1541,1094500068877852822),(1542,1094498968694874259),(1544,8412728727938801524939),(1545,8670996659068152242379),(1546,702645114417717281),(1547,11437499272096353927190),(1548,8855121781696299016225),(1549,1053962173263954058),(1550,70126147164347833727049830),(1552,131952066560058),(1553,15772459210),(1555,12765561280206010277919),(1556,27808651527885493341773846),(1557,864778000343957537),(1558,11621863147636018077725),(1559,55312968343251016309014559),(1560,1008889889078911009),(1561,75264524651112766155096154),(1564,11879669806),(1565,138554573111420),(1566,127008962429102),(1567,1008911880251736097),(1568,73450582442805770187129014),(1569,1139543212648112304),(1570,1008927827197329564),(1571,1085489020862537884),(1572,19647221536757595215470614),(1573,1008911879848984609),(1574,96723215973969593341706272),(1575,131957100331066),(1576,16107962415),(1577,9335137998015148130492),(1578,1139543212648104124),(1580,11677196305),(1581,96768433111086),(1582,66496823744058005491163275),(1583,1531950),(1585,12281176081),(1586,963857191877664907),(1587,1040451924875460755),(1589,9187564045425672847533),(1592,215419400557778545337688121373),(1593,284752505349182113926925770781),(1595,284752505349182113926925770778),(1596,15827824379233628250182),(1597,12765664862997775466522),(1598,1139547609688113333),(1599,12549611537),(1600,8855274888140710928435),(1601,11621840609843316252698),(1603,131952066560054),(1604,1139534415279677597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fbe17d83b90f55 0x1c425fdc0e308c5 0x1ab4184830718b2 0x32a5f7c2fb17de) (w 0x280c3614c0587f6 0x12a2501c6b30d82 0x19d2607cb0d1552 0x14b43cf4c1f860e)) (q (w 0x9440e686dc984b 0x137454341cd8e42 0x30de29687ce986b 0xc241dc83070ec6) (w 0x31443b14c57986a 0x315c634c30718c3 0x20e44204c35986a 0x30d45f34c579456))) (q (q (w 0xb6c3f14c6d876e 0x31d65fa8c6f8e3a 0x1fca642c53318dd 0x32363b18c8b8a66) (w 0x30d661a8c6d060e 0x22ea602c4011809 0x1cc4a14c6d969a 0x308c6364c8f80ee)) (q (w 0xee440b4c2386fe 0x14a437f4c6d987e 0x8ae0bb822a9923 0xdc61b881b309e1) (w 0x14ac37f8a890df9 0x19dc4894c938a52 0x325631586250826 0x1bf45de80ad1925)))) (q (q (q (w 0x226264bc4410a56 0x15341e68c9993ea 0x294e2a48a530956 0x1ac00d809f0001) (w 0x92c22f8bad0076 0xf3c22e8a9b082a 0x1bd452986f70aa2 0x22cc4448677192e)) (q (w 0x14e437585a90d26 0x163c14c84db0a5a 0x1bcc37386fb0b26 0x14a437f85a50a6e) (w 0x2c6c22f40018aca 0xf3c22e8a9b082a 0x1bd452986f70aa2 0x6e37f86e70df6))) (q (q (w 0x15341e68b1f12e5 0x143c00d8bb70956 0x222433b86950b52 0x434286871166) (w 0x169429b86fb1642 0x1c142b285290df2 0x21e406b89c28003 0x253c18186e51356)) (q (w 0x23c57483cd0772 0x325c5de8c9312e6 0x1bf429686eb0df6 0xc0c2cc401b8a56) (w 0x1bba01dc6f5060e 0x19fc181862f145e 0x85c01d86f714a6 0x50c0a986e50de2))))) (q (q (q (q (w 0x14dc1fe84a90256 0x1a8437d88990b4a 0x2374378403b8772 0x1bb434982fb0b5a) (w 0x1bbc61382b71112 0x1bac18185650b4a 0x10bc00d86f50a5a 0x438286f90a52)) (q (w 0xc2c372406b8dee 0x226401d89f500d6 0x14b437586ff0df6 0x6c37a84350d8a) (w 0x1be42b28529085e 0x1bda01dc0010e0a 0xec1e683cf1932 0x1be437d801b0dea))) (q (q (w 0x421785290dfe 0x14b418386ea8003 0x2dcc36f85928037 0x19fc33b86170d0a) (w 0xc0c37782310a9e 0xa64255801b0dda 0x1bac3828c97176e 0x14ac37e85370a5a)) (q (w 0xa644b686c48037 0x1bc414789ea8077 0xec0a181530dca 0x19fc33b86170d0a) (w 0x2f6452986f680d7 0x1bd42b285a50df6 0x12a444d803a813f 0x27c33b806b0d0a)))) (q (q (q (w 0xee37a86fb0462 0x1bbc01d83070dd9 0x1bfc29b852d0dd6 0x1bac00d83030a52) (w 0x1be400084750a5a 0x2b8a000c7050aca 0x1eca00dcaeb0846 0x2c2a01dc6bb042e)) (q (w 0x134a035cb5b16b2 0x151452a409f9742 0x2bec011895e81af 0x288c4ff424b95ea) (w 0x9dc2cf42999236 0x9de1eb856f084e 0x1eda20ac52d0cc1 0x310221ac34d1606))) (q (q (w 0x10b222ec4250996 0x156c2af84cb00ea 0x1174265824088bf 0x117622f8597084a) (w 0x208222fc2370a29 0xc0c12a450f8a52 0x181433740918122 0x12427b81b90466)) (q (w 0x43c2d781cf0066 0xcc02483748373 0x43c15f8461039e 0xce2f2861b119a) (w 0x2a320e7c1531411 0xf3c01e41ad835a 0xbec183875a8467 0xbde2ac82f684ab)))))) (q (q (q (q (q (w 0x95206cc0d90de1 0x1b5c44c43758a5a 0x281c46a4545886e 0x2a2436c454d948e) (w 0x163e294852b0db6 0xc2c2ccc52d0d91 0x12a22d4c3b70dba 0x8c401e4605893a)) (q (w 0xf3436584ab0da6 0x274c50d81930c42 0x163c36d86d90ec6 0x1514294852b0a5a) (w 0x16a436383b70dba 0x64a2d4c6cd0122 0x1b6c36c8763095e 0x14a4295852d0b1e))) (q (q (w 0x15141db86dd0b52 0x1b7418185988327 0x9ea0c9c193076e 0x197c048454587fe) (w 0x8c40f88b008b1f 0x1666572809083e3 0x16a636e80970f09 0x281232fc9bd0e31)) (q (w 0x203221ec80d087a 0x24c0c9466f979a 0x1b26243846e8d0f 0x24236fc3cd1341) (w 0x20fc47045618ac2 0x1bae49285ec8dcf 0x242379c2f91521 0x1a1c14e46f590fe)))) (q (q (q (w 0x1a1e29487b4853b 0x6c406847058f66 0x13d21b8c37109e2 0x1b5227ac8cd0d2a) (w 0x4dc3d8475b812e 0x7343da47b78d72 0x4741d08322839b 0x1a7a08ec25d04b6)) (q (w 0x1b1a12ec6a3026a 0x97612e813f026e 0xe2191c0e30e55 0xe60cf8231050e) (w 0x11b61c0848d08d9 0x1c8234fc8c90121 0xb6439346a385fe 0xf861f080908e57))) (q (q (w 0x242123c549048d 0x8ec0484237846e 0x15d62ba80908477 0x2422aec55d0121) (w 0x157c048455b8ab6 0x12be25780908abf 0x2422c1c5490b05 0x1524256486990d2)) (q (w 0x15b62b68090895b 0x2422b9c5730121 0xf6c04843d787ae 0xf7e1ef809087b7) (w 0xfba1f5c54907d5 0xf9c04843ef8a92 0xf961f2809087cf 0x242122c5490489))))) (q (q (q (q (w 0x8fc048456f8ade 0x21e64a68090847f 0x12ca43fc5491279 0x152449744b38a92) (w 0x23262a489769137 0x24246ac9870121 0x27c404848e1939e 0x21364268090924b)) (q (w 0x1d822c5c5490b15 0x27f404847618a92 0x23964728090925f 0x242423c8470121) (w 0x261404848ed91da 0x25364f68090927b 0x2424b6c5491441 0x238c048427984f2))) (q (q (w 0x229e453809091c7 0x2424bbc54913a1 0x1a940484985949e 0x261e2a489f88d4b) (w 0x1d624dec54914d9 0x214404847598a92 0x273e560809090a3 0x2424e8ca9f0121)) (q (w 0x152450549d39542 0x27c6566809093db 0x2424fcca2d0121 0x8404849fd95ce) (w 0x21de43b80908043 0x2152276c54909d9 0x15242c048558a92 0xb162a482c48b03)))) (q (q (q (w 0x242463c8c70121 0x2d7c04845878b0e 0x28162a48b5693ff 0x242503c54916b9) (w 0x23f404849cb9396 0x282e2a48b6291fb 0x24250dcb810121 0x29040484a2195c6)) (q (w 0x25864b08090945b 0x2420b0c1610121 0x24dc04848c19182 0x279e4f38090926f) (w 0x24228ac5150121 0x9ac04842c38586 0x290655b809084d7 0x242527cbaf0121))) (q (q (w 0x2ad404841918322 0x29b65d2809094a7 0x2eea4cec99d0121 0x15245b84a8d8a92) (w 0x2a866068090953f 0x24239cc7390121 0x15245fb4ab597d6 0x20962a48824956f)) (q (w 0x242560cbf90121 0x15246044acd9816 0x2b96601809095c7 0x242573cbdb0121) (w 0x155c04848319062 0xaae2a482aa8aaf 0x2422c2c5490b09 0x2ab40484ae99736))))))) (q (q (q (q (q (q (w 0x207e40f8090955b 0x242526ca4d0121 0x1cd40484497892e 0x27be4f780908e6b) (w 0x1fa23ebc5490fad 0x15241b747e98a92 0xfb62a483ec86df 0x242507ca0f0121)) (q (w 0x15245844a7994f2 0x246648c80909607 0x242584cb950121 0x27840484b1b967a) (w 0x2c5e58b809093c3 0x2422b8c5710121 0x9040484a45948a 0x1e00380908483))) (q (q (w 0x242590cb4b0121 0x17e404842998532 0xd1e1a380908bf3 0x2422a4c5491449) (w 0x29cc048445f88be 0xdb61b68090944b 0x24200dc01b0121 0x9dc0484a47948e)) (q (w 0x29ce5c4809084ef 0x2424c1c9830121 0x17740484b3d9726 0x117622e80908bbb) (w 0x2425a5cbe50121 0x26d435640918a9a 0x26d652b809c8a9b 0x1a0a52bc85b0f3d)))) (q (q (q (w 0x183c5b94683985a 0x147c59c4b578c4a 0x2ce60bf85bd0b76 0x1f925aec86b0fd5) (w 0x14a43c247d38fa6 0x10fc4de4b5f8f06 0x25da4dec3370662 0x123c4bb497d92fa)) (q (w 0x1aa2247c33706f6 0x2b141924b63914a 0x5040758ae0958b 0x4ec0968ad681d7) (w 0x1df424e8ae18dda 0x2d8c3be4b718d96 0x2e063bf813d16c7 0x23443bf812f16c5))) (q (q (w 0x23465b88b810eea 0x2344376849d0ef9 0x1dfc452877c91a3 0x2d8c57086ca96c7) (w 0x1df4084881295c3 0x31c58a481395c2 0x1df42548ac51332 0x2abc09982ef0d96)) (q (w 0x2344095877f0e1a 0x31e17f88130d52 0x4fc3be88bd0d95 0x169409580c70eea) (w 0x2b5a063c8130d52 0x31c376812f027a 0x1aa2063c8130d52 0x1df409788138772))))) (q (q (q (q (w 0x22f617f870d0dda 0x1dd43be813d1025 0x157a409c6ed117a 0x28243be48bd80f2) (w 0x1df2468c12b0efe 0x2344409877f161a 0x1c3409f8ad091a3 0x2af41e286a90266)) (q (w 0x204c095877f0952 0x1df408488d10d96 0x4240a681d6827f 0x2c7c4c441d78efe) (w 0x1dfc58646cb961a 0x23c5de86029027 0xc0c5a48aca91a3 0x2abe468812101a6))) (q (q (w 0x31343c086250bd6 0x14b410b852b0ec6 0x5043c28b5f0e1a 0x262425483b70eea) (w 0x75c354813f0efe 0x2c3a409c8130212 0x2b460a08ac58efe 0x204c4cc849b1411)) (q (w 0x2b460a0877f15a2 0x2b14568844911cd 0x14ac3c244498282 0x239e1db87818f02) (w 0x1dfc587814b155d 0x424224870d027e 0x14b43ab8b5f11ce 0x11262f583b70f0a)))) (q (q (q (w 0xb54517853b0b55 0x1dcc3c389a68a77 0xc6418d8303050a 0x52c3ba8813042e) (w 0x2c3c3548899029e 0x1d5c224862503ae 0x4241db87850a5a 0x303a0ebc13f0efe)) (q (w 0x8345874449829e 0x1dfc409814b1412 0x14844a6891a841b 0x78c1ad475782fa) (w 0x239e51185a29027 0x165c2d1494d82fa 0x16f40f185978a8e 0x25364a6896f0a42))) (q (q (w 0x1d5c4a688131409 0xa3c0f883149027 0x185c3178763122e 0x245e11885d70576) (w 0x269e1db830b187d 0x2a3c49d8c830031 0x9a4564806701a6 0x269e4d3830b164e)) (q (w 0x22ec4b7858b07fe 0xb9c1668a9f02fa 0x78c290883f05e6 0x1d5c4a68a051026) (w 0x25bc2b18590955f 0x1a344108abf051e 0x5f45578917020a 0x151c26d82e7059a)))))) (q (q (q (q (q (w 0x253450281e30a42 0x269c3b1468d8eae 0xcf4298896f07fe 0x5f434687b3157e) (w 0xb9c1668825153e 0x1484409883f05e6 0x1d5c4a68a0503c6 0x204e1db87948d1b)) (q (w 0x253450282e70d1a 0x1a360be86bf0eae 0x34400f83bb0059 0x9a40bd82b3019a) (w 0x2a6c3e442b382ea 0x1854307864b0d0a 0x1e5442e875b16e6 0x9a400c812b0566))) (q (q (w 0x1d6e0be891a8567 0xbcc53a47c98666 0x1a343e482b2904b 0x4ac0be880d153e) (w 0x2814412858a8567 0x1a342c5c3330a42 0x8f41e08b2a8f93 0x5f40bd8583067a)) (q (w 0x2caa2c1ca9f0a42 0x8f611e88258776 0xacc3e48583081a 0x5f44068a9f0a42) (w 0x148411e42b38256 0x4ac0be880d153e 0x20342c582b30ac6 0x8f6095868d02fa)))) (q (q (q (w 0x288a159c2f31409 0x8f444d896f02fa 0xb9c505423d82f6 0x148411e858382f6) (w 0x16e42b9875a847b 0x1b9a2c5c23d0a42 0xcf2111c5210446 0x24944ba46e78932)) (q (w 0x20943e4c52102fa 0x8f42c582f305da 0xbb41798824847b 0x10f6095817d087a) (w 0x246a2c5c9790b7d 0x5f450285b90ae6 0x8f611e843d0a42 0x10f61348223107a))) (q (q (w 0x10f2406c3bb10cd 0x5f411186e10cde 0x209221ec23d0256 0xbcc095817d0cde) (w 0x10f411e82ed0dc2 0x10f61128824847b 0xc609588cb0061 0x28ca21ec43d0479)) (q (w 0xf1e0be83c70d4e 0x168a337c53117fd 0x30c451984a1143a 0x5f421e83c70f56) (w 0x8f4018823d044a 0x87c5be403182fa 0x28ca1e3c175164a 0x1daa21ec17d11ce))))) (q (q (q (q (w 0x10f415946e186c2 0xacc2fc875a8567 0xbb411142b385e6 0xbb65bc8c5e8447) (w 0x1a620dec79b037a 0x6f42998763163a 0x29642d141bd8966 0x1d8c10f8ad90b2e)) (q (w 0xbce290817d0a66 0x20642d187291235 0x18643128697051e 0x1bf43d882d31276) (w 0x14840be82f317a2 0x1a3411182b30062 0x20f417241bd837a 0x36606c87a885e7))) (q (q (w 0x12b46298c470b79 0x14840be83c70ab2 0x16dc4658794887b 0x18a434485910ac6) (w 0x1e8c05b878d062e 0x1f722cbc54709b6 0x186449d8699932a 0x9a441e82e50c4a)) (q (w 0xb340f185971196 0xacc21e8583140a 0xc411181bd0d1a 0xb96134817d0a42) (w 0x1f723adc8430b21 0x7e45ae476b8cf6 0x186433b82bb0aa2 0x1d8c4dc86250c1e)))) (q (q (q (w 0x1dac5ef80d90616 0xedc54683bb0032 0xb943ac896f0ac6 0xb340f185970462) (w 0x6f421e8a050b06 0x1a34290817d04d2 0x36611182b30062 0x168a0dec28f0eb5)) (q (w 0x1eaa172c919105a 0x151c26d87fb037a 0x10f611180310a42 0x5f421e88e71231) (w 0x1024622443d81b2 0x16f4159868d0b72 0x10f6290843d03c6 0x1fd2173c2e70f29))) (q (q (w 0x1a645e385838cde 0x1a7c14c8019107a 0xff42af822d06b6 0x21cc0be839d0946) (w 0xacc34682e703c6 0x158c52585210b6e 0xc411180d9087a 0x292c0f182e504d2)) (q (w 0x1f2406c843d0ac6 0xfcc2dc403181b2 0xc4166817d0b7a 0x16e42048c450a42) (w 0xacc01882cd0b7a 0x392018c5210d1a 0x36620580cd035e 0x127c43387f10e15)))))))) (q (q (q (q (q (q (q (w 0x89c266870a81cb 0xa8c154800c83c7 0x1cc45f800d8192 0x2d9c0268085022a) (w 0xbbc063823d03c6 0x128407282fb044a 0x326004812b093e 0xbe43ca87af0abd)) (q (w 0x3456f80a50716 0x102424587dd0ff6 0x287c385808707fa 0xf043f8800508ea) (w 0x8f4004812b173e 0x30fc17d80c7044a 0x2a006c7190192 0x342064c2a30552))) (q (q (w 0x20b42a3800b0366 0xc942da811305d6 0xac02740c98192 0x1c6450f80c90e82) (w 0x89411380c7047a 0x30fc5cf87f105f6 0x362bb800d0256 0x32063c0ad0e81)) (q (w 0x2d0c441400d8fe2 0x34632987f68193 0x47c24e800d0b3a 0x44e1e289aa81cb) (w 0x287c44f811f143e 0x1b5c09686fa822b 0x32072c0e5022a 0x220a08ac49d05fe)))) (q (q (q (w 0x39408a86a30a5a 0x4b624e87aa822b 0x215a0d9c0b115b9 0x4540968c310fe2) (w 0x1eaa08ac49d093e 0x1ab2096c6d51752 0x1b3c4908139078a 0x78e08a812d0de2)) (q (w 0x2c6436b813b0df5 0x12540f18c15025a 0xbfc09dc115025a 0x78c089806e83c7) (w 0x1c62089c11501ca 0x4ec072811305fe 0x2cac17f8b9e81cb 0x2a9c09e85e28227))) (q (q (w 0x114444b41158596 0x4540bc813b8dce 0x44c24a80e50256 0x5fc44e411585fe) (w 0x4ac0728113022a 0x4540be813a822b 0x44c24a80e50256 0x44c0958714822b)) (q (w 0x4561dc8113822a 0x45400680d1187d 0x4ee3648808801b 0x1664572807512c1) (w 0x4244ff41e393fa 0x1cc08489828447 0x11bc02282230e5e 0x1df2111c3e115ce))))) (q (q (q (q (w 0x88c3bf89d312d6 0x95c12242238212 0x2c0447f8b46847b 0x18cc12f806a8547) (w 0x87e110821f1492 0x1b6a12fc28f062d 0xaa614686dd0a52 0xace46e89550f75)) (q (w 0x51e3178693028d 0x2042172c4871159 0xb3416a82d30b16 0xb9e26084c3066a) (w 0x14ac175c3b7100d 0x5fc0bc8b83064b 0xf24114433582fa 0xd6e0be8179099a))) (q (q (w 0x1d8c1ad852d100d 0x12fc25e833510fa 0x231411886a4866b 0x7043cc82e701c6) (w 0x130419d84c3097a 0x5f439d80a10fc2 0xbaa0e0c17902fe 0x29540e088030a52)) (q (w 0x5f40bf81790596 0x134c0c183350efe 0x1ffc61e84bd097e 0x1a420bfc335064a) (w 0xc9460e41c18882 0x5e419a84bd097e 0x200a0bcc17f0e36 0x12f44038529024a)))) (q (q (q (w 0x5e417283b70672 0xbf437941798fe2 0x5e4260817d097a 0xbf40bc417d9006) (w 0x22940bcc17d020a 0x105c45a859482fb 0x57e296815e82ff 0xb2e38c83070ec6)) (q (w 0x246a172c1791131 0x38c32842e782f2 0x1acc3558bb505d7 0x3c1c08301064b) (w 0xcd61e6805506e6 0x219c12e8b750325 0x2bc1d482fb066a 0x1dc165841f1566))) (q (q (w 0xbac42040af811e 0xcd64ef87f285d7 0x31a2057c0af17ad 0x2be05783b90776) (w 0x2fd219cc91f17e5 0x1d9c3cd8c6f124e 0xc1c3b1853316f2 0xffc45b8bef0602)) (q (w 0x2bc19c807707d2 0xcdc2c78c1a8673 0xcf219dc3e907de 0x1e9c256899b07b6) (w 0xd6e0bc84d9123e 0x2bc03b83390676 0xee412e43399562 0xee4007433b8b3a)))))) (q (q (q (q (q (w 0x4dc19d80ab0e82 0xbec03b8bef0672 0x260408b40ab8596 0x31b409588670096) (w 0x11408b404b85f6 0x12a402540418082 0x22dc1f484010256 0x1e52025c86515a6)) (q (w 0x10208bc7dd05d6 0x6dc54b43398296 0x1ea43f287930dee 0x17b430d88cd08c6) (w 0xc920dbc9c7137e 0x6dc020814900aa 0xdcc1c183070ec6 0x12c17d83cd011e))) (q (q (w 0x100445b82cb18ca 0x2bc055830107d2 0x2ac43283a900ee 0x5e42338b8c8097) (w 0x3c463689028157 0xf34055847101a6 0xc4c1c0833f05f6 0x1d8c0828b768157)) (q (w 0x23c18080aa815f 0x2ae02584230596 0x271a0dbc14918b9 0x48406981b70602) (w 0xcee1808312864b 0x29041e2c30711e5 0x31b402081b70086 0x19342f983250256)))) (q (q (q (w 0xcec1dc82fb0836 0x100445b833f079a 0xfa4199835507de 0xcee5da8bd6864b) (w 0x9521e4c5290d75 0x21dc1e4813700aa 0x31b45e78041113a 0xf260bc82fb0256)) (q (w 0xc4c1e488af0675 0x22dc1e683b70602 0xfa4200833707de 0xf263e787628677) (w 0xc4c3b188af1769 0x219c19f83cd060e 0xc9419d830105f6 0x2ac1f4833306aa))) (q (q (w 0x2ec19f82cb011e 0x12c2118077004a 0x2d2408286648157 0x3c1dd84148177) (w 0x2ac183876300aa 0x1dc165804b004a 0x247c1db87ca801f 0x3c03b80bf004a)) (q (w 0x2fc012802306b6 0x1fca025c00f00ee 0x23743c640ab8a5e 0x12c05542b38566) (w 0x12c012891f0fea 0x12e0078077017e 0x2ae38c8b990d69 0x94011835b0095))))) (q (q (q (q (w 0x12e0078077017e 0xb2e3f3852b0fc5 0x12a4095832585d6 0x6443b383031792) (w 0xe1c2c78373079a 0x23c56988b70752 0x8c00183e9066e 0x2fc012804b07de)) (q (w 0xccc1e5800f00ee 0x1dc02583e9066e 0x219c1b981168677 0x23c18182fd0752) (w 0x14cc41b43cb804a 0xf341db83cb0ec6 0xcec1f780230b1e 0x3c05f80250096))) (q (q (w 0x942d843cb80ee 0xfcc1e5871887e7 0x3c05f833b076e 0x1dc02583e9066e) (w 0x8c2c78bdc8677 0xc1f48337070e 0xee41dd80250752 0x2fc02583ef0676)) (q (w 0x215a025c00f00ee 0xcee0bc804b07ae 0xea41c1891b17c5 0x107c03b80ad1512) (w 0x5e402583d70846 0x8c2c787668797 0x2e41eb84231236 0x12c03b800f0796)))) (q (q (q (w 0xc945e443f382f2 0xdcc1f983030322 0x8c2c783a91236 0xcec1e580b916ce) (w 0x1dc1e6808f07ae 0x5e40258423001e 0x1c3c146862a864b 0x1c4438687270d8e)) (q (w 0x23c18182fd022e 0x249c1b98b67079a 0x1d8a19dc07707da 0x23e419d83cb926a) (w 0x1d841fe800f0752 0x12c20f8423064a 0x2b448e87408677 0x12c21180770676))) (q (q (w 0xfce18187668677 0x23c3fb82df022d 0xcec1dd83cd0e32 0x12c21183a906e6) (w 0xc74177804e882b 0x167400f8a630b76 0x7e063812b0172 0x7c05683bb169d)) (q (w 0x1d841fe833b082a 0xc941f6841f0846 0x7e03b800f0096 0x38c49d888b08c5) (w 0xb7c01f8795059a 0x1c643ee87f7143e 0x7c1dd83a906e6 0xf3420a812b027e))))))) (q (q (q (q (q (q (w 0xff4200800f00ee 0x107c21183250ec2 0x108c48e833b0096 0x12c211891f0096) (w 0xfe427804a803f 0x1f2a027c3030f1d 0xfc1c08ab115ea 0x12c1f0801f095a)) (q (w 0x5e402583d51236 0xb7e00f8b2e807f 0x7c1eb891b11b5 0x1c9a177c1790096) (w 0x219c3888a5d0c56 0xc0c441870f0b6e 0x236c54083bb0a82 0x13440118afb03de))) (q (q (w 0xfb425683fd15ea 0x1c3416f82ef0ec2 0x107c0078077011e 0xfc00f804b0846) (w 0x1ea4147862a85bf 0x1d0a177c2eb0fd6 0xbbc3d180b70aca 0x1fb417587a485df)) (q (w 0x1dec1758772863b 0x16dc433831d05de 0xea4181837305fa 0x2bec54084db0a82) (w 0xbbe1dd84ad09a2 0xc765e982eb17a9 0xc0c1d483731666 0x60c1dd82ef0336)))) (q (q (q (w 0x66e57d819a85df 0x30fa192c0230606 0x66c192811705fa 0xea41b98045036e) (w 0x8c05c82ef11f2 0x3c1e6808f159e 0x12b403b83ed05be 0x1d841fe8401003e)) (q (w 0xfc025841f0846 0x4ac0208c3e808b 0xea417e8373063a 0xb7c1e6808f17e2) (w 0x108c3b083fd0802 0x11457a803f083e 0x45e00f84ad0096 0x107c21187910ec1))) (q (q (w 0xfc08b801f0096 0x12b40228af505da 0x19d2022c01f0096 0xb9c00f81178606) (w 0x66e022804b07ae 0xdcc3e982eb189d 0xf5c17383cd0752 0x7c01f808f0336)) (q (w 0x12c211804505be 0x219c17e80ae807f 0xf5c16f801f10ae 0x5e401f804b008a) (w 0xfe0bc8856803f 0x12c2118bb9132d 0x2ee2022c179003e 0x2a2c5f1419b82f2))))) (q (q (q (q (w 0x7c1db841f00ee 0x228c5c541b78096 0x2f245948b730542 0x2d442dd820d059a) (w 0x80c0ec822b16d6 0x12cc181819305fa 0x2dca16fc17913b6 0xb345e482311186)) (q (w 0x5540ec820d0236 0x6ec02684a905fa 0xee44ed82df036a 0x10041d88967076e) (w 0xc0c44c83d707fe 0x167c320404d82f2 0x80c11581ad0562 0x135c57a84fd05fa))) (q (q (w 0x247c1818107009a 0xedc1dc87a70752 0x1360bc889907fe 0x1d8c1db83b9186d) (w 0x1140db80ad009a 0x3c03b808f1562 0x7c0258423083e 0x108c48e89ae808b)) (q (w 0x136025801f008a 0x41e40b83390751 0x2edc46d83030639 0x41c25480c50be2) (w 0x10041ff81cf095a 0x22641db896707ae 0x66c1b983b10772 0x2e4026891d0752)))) (q (q (q (w 0x108c00f80450006 0x23c007804b083e 0x3e0bc8077079a 0x3c44c83fb12e1) (w 0xeec625401f82f2 0x12e184800e808b 0x8d43fe850b1415 0xb4c4d2810b072a)) (q (w 0x18dc04180290092 0x99c2ef860b0bb6 0x1a40b685f50b9e 0xd7c04083f9045a) (w 0x68c16681d304a6 0x97c06180c104de 0x18bc2f08617189a 0x5fc32688b30ac6))) (q (q (w 0xad43fd84170e12 0x1cfc1e6808f0ce6 0x1eac14687ef0f82 0x2f4008877d0daa) (w 0x9ea008c0770822 0x11941bf83fb0b46 0xa61f783eb0fae 0x12617383fb0b45)) (q (w 0xa2026c465116d 0xdfc13d402990fe 0x291c2db8ad30736 0x1ff402480290ada) (w 0xa603b804d003e 0x2bca024c52d17fd 0x1fdc17383db0c56 0x1df4007808f0092)))))) (q (q (q (q (q (w 0xa6014804b003e 0x163c034c30b1919 0xfbc1f48337070e 0x8c01280110052) (w 0x1dc20880bd160e 0x1eac1468373001e 0x7c36a804b0efa 0xa62998bfe8023)) (q (w 0x12b419a830b15d5 0x14a43fb82e707ae 0x108c0d983830fea 0x3c0088019016a) (w 0x3c17f804b003e 0x5bc0b98ae88023 0xdfc1c183ef02e2 0x4405480a700ee))) (q (q (w 0x160a008c179001e 0x44040c00f003e 0x3c0938af68023 0x2f6008808382f2) (w 0x5dc30085411681 0x24f45df824314fe 0x12bc47181650386 0x204060c3331482)) (q (w 0xfbc1f4833306aa 0x1dc2118025116e 0xea405e80110096 0xa400740118022) (w 0x5a41f785148053 0x197457d81270176 0x3c185804b0052 0x5e403b816915be)))) (q (q (q (w 0xfbc25783868053 0x2ac403b835b09b2 0x943d383a9016a 0x1d9a012c00f0052) (w 0xc2c17f8c4b0776 0x3c00880a7003e 0x102012c029004a 0xed442b89670802)) (q (w 0xea417f8c4b025a 0x12c00f8b070846 0x3c01280110256 0xeec33a402982f2) (w 0x10417f830b1656 0x10609583a90706 0x160a040c30b0ce9 0x1041aa83a70182))) (q (q (w 0xfa445b83330802 0xc00f807707de 0x3c01480a9004a 0x20a007c04b0022) (w 0x3e012800f0702 0x5e4210843b10c5 0x25cc3658c8c8023 0xbf43b3401f82f2)) (q (w 0x3c17e801e804b 0x4417d8003017e 0xbec00180b9017e 0x7e0bc833c8023) (w 0x225a014c1791139 0x5e444f404182f2 0x20e0bc844480ef 0x22ea053c17910f5))))) (q (q (q (q (w 0x5e442f40b982f2 0x2f60bc895c8177 0x218a061c17912e9 0x5e44ed40c582f2) (w 0x42e0bc8962820f 0x213208dc1791331 0x5e4005412782f2 0x5b60bc89f68017)) (q (w 0x285a0b7c17912d9 0x5e4171417182f2 0x66e0bc8a7c82ff 0x26120d1c1791445) (w 0x5e424641b382f2 0x74e0bc8aa4836f 0x214211ac1791439 0x5e4554425382f2))) (q (q (w 0x9be0bc86a684cf 0x2ae215ac17912bd 0x5e457b42df82f2 0xbae0bc868e85c7) (w 0x296a176c1791259 0x5e458c42ef82f2 0xc960bc8892863b 0x28b219cc17912b1)) (q (w 0x5e44b0433b82f2 0xd6e0bc86e8867b 0x2c32135c17904d5 0x5e404e435f82f2) (w 0xa460bc8290813b 0x29421c3c17911e1 0x5e4566439582f2 0xfae0bc89488737)))) (q (q (q (w 0x304a1f6c1791821 0x5e441843ef82f2 0x10460bc896a87f3 0x1c2a20ac1791579) (w 0x5e42e0441f82f2 0x108e0bc8ae88843 0x2ab221ec1791401 0x5e41e1444582f2)) (q (w 0x11460bc863e8787 0x1afa0eec17903b9 0x5e4358446782f2 0x12560bc860c891b) (w 0x2d6a250c1790ed9 0x5e44f744bd82f2 0x112e0bc844a897f 0x2c42260c1790fd1))) (q (q (w 0x5e41b744c382f2 0x13360bc896486df 0x2cb2156c1790559 0x5e453444d782f2) (w 0x14be0bc8bc489fb 0x2d222bbc1791489 0x5e4003458b82f2 0xa660bc8298800f)) (q (w 0xdb22a4c1790a91 0x5e4125436d82f2 0x1ae0bc806a8497 0x73a2cbc1791411) (w 0x5e436841cf82f2 0x16d60bc85dc8b63 0x2422e0c1791065 0x5e44da409182f2))))))))) (q (q (q (q (q (q (q (q (w 0x3e60bc80f88bb7 0x11b22eec1790e05 0x5e44de446d82f2 0x3ae0bc80ea8bbf) (w 0x1b2a2f1c1791129 0x5e458745f182f2 0x11260bc84488beb 0x140a0f1c17903c5)) (q (w 0x5e410f450382f2 0x87e41c89a882f3 0x4c609880a11891 0x14a43fb81a30b45) (w 0xac20b0c7f502c2 0xd8c08282fd0fb6 0x241a22ac7f508aa 0x101c24b83bb02b2))) (q (q (w 0x284452682a5046a 0xbf43fb81a30ab2 0x1fd408285290b06 0x166c22a856d0b36) (w 0x115612d82b90ada 0x1fd422a84dd171d 0x2db42ae416182c2 0xae40b084b10ab6)) (q (w 0x14cc51e41618ada 0xc9a15cc763020a 0x2ef2193c7bd0142 0x41222ac973001e) (w 0x5c422a449785fa 0x1c4a2d1c3ad0b07 0xedc3e0460b8616 0x81416685dc8c1b)))) (q (q (q (w 0xa3c18d825f0c6f 0x9bc03881bc8c7f 0x177462184db059a 0x24aa038c5130a8e) (w 0xdb20dec32b065a 0x2fea196c4af1426 0xb02194c32b0652 0xe9c520432b83f6)) (q (w 0x11541d6819a8a8f 0x170c2da82e68ca3 0xca4305465386fe 0x19762b7859e8653) (w 0xdfc092839f09fd 0x199625785b0824b 0x1d72337c43f08a9 0x1a3630687c70a5a))) (q (q (w 0x182e34683270c15 0x18343e3852b0f85 0x182e325860a8d1f 0x1a4651283e71285) (w 0x26b419488cf064d 0x1a8e4a180750f7e 0x1efc32388cd0651 0x1a341f283e7064e)) (q (w 0xc9c3518560864f 0x188c512830b0e26 0x6f425786311346 0x1f1433e868f0d1a) (w 0x13c30687c70a52 0x1f02027c60b0d1a 0x13c22a894f07de 0x14a43e2404f8d1e))))) (q (q (q (q (w 0x13e30687c7009e 0x6f602783070eed 0x13e02783090eed 0x1abc1dd852d0f8d) (w 0x13e027871300aa 0x12c09080d31285 0x68c22a404b811e 0x13c0de875c864f)) (q (w 0x115421b80c4809f 0x15bc32040c5869a 0xbac34f851705ca 0x15845108259058e) (w 0x1442381a90ab6 0x6f62c78195095e 0x24f42ab83b704a5 0x94a194c4af0666))) (q (q (w 0xfa41a3801f077a 0xc00281bd0652 0x7a0dec58f032a 0x138c590856f072e) (w 0x6a425781bd0042 0x6f62c78195108e 0x272c1cc8369003d 0x211c2c783030402)) (q (w 0x94e0de84af15d6 0x19041a3c3df14f1 0x6a40b182e5076e 0x288419483e8877b) (w 0x163c18183bd0012 0x6f42578aeb108e 0x9f42b0425384a6 0x24f2194c58f095e)))) (q (q (q (w 0x94c2c784af04fa 0x9f411c83e884fb 0x12bc1cc836d0652 0x8e600482530b1e) (w 0x12dc278833110ed 0x8dc4f38937127a 0x8e402388e30ff2 0x163c42381a9095e)) (q (w 0x12bc1de41a984a6 0x6a42c781bd108e 0x6f61b0801e8353 0x1e3211bc5470351) (w 0x186c31282bb0632 0x73211cc5ed0bd6 0x3cc10582390a5a 0xbd40e183090296))) (q (q (w 0xb3418f81650182 0x8644ce85bb07be 0x1dc124812b0ae6 0xd141a68041003e) (w 0x6d411682c706a2 0x144c11b81e109f6 0x3060d4851906da 0x1464060893d0379)) (q (w 0xb92060c1a9095e 0x238a060c0c1124a 0x21da079c1a9074e 0x13ec0608337076e) (w 0x7a0d4c23701e6 0x7360d480f3073e 0x30419880c310ed 0x6a411b80f309f6)))))) (q (q (q (q (q (w 0x138c30440c1839a 0x1ecc28687ba81e7 0xaf448286190f6a 0x73650a81208353) (w 0x406238863d0201 0x21e20f0c3e51319 0xf64538420b86fe 0x8de4cf81208433)) (q (w 0x1b3c35681330e21 0x38c11b423984ba 0x94e25785868493 0x2f212ec3b90d85) (w 0x9f61f08b1b12a6 0x1dc2163c9090ab9 0xe5218fc01f06da 0x238a194c9c913e2))) (q (q (w 0x239418f8519072e 0x29cc0934331895e 0xd86257800907ca 0x1e144138abb0f3d) (w 0x109a1cac8290f6a 0xdb418f83bd87ae 0x11c1cf88e2863f 0xe64194836102ca)) (q (w 0x2a023c4af063e 0x2e25789e513ce 0x288420e857113c1 0x6fc0e2800b15d6) (w 0xca4004837d0386 0x11c257831f0732 0x5d40e3400b8662 0x1cd411d8201032e)))) (q (q (q (w 0x904550845d0ac2 0x11c005816507ca 0x12bc18f83990652 0x7bc3b3400b8662) (w 0x8c1a9858e808f 0xd3454940238652 0x11542238bb6832f 0x70e1c9866a837f)) (q (w 0x19b20e2c10f049e 0xe3401b81db0b96 0x43c2d7806d002a 0x1a54090832108c2) (w 0x189c2f588890bca 0xde027847d0c4a 0xc84230806d0a7d 0x1a4c0e2406d88fa))) (q (q (w 0x1b432b88890bd2 0xe3c49f406d88fa 0x43c086846100ca 0x1a6c34985e91112) (w 0x19623e806d0b5e 0x43c12781c30b5d 0x4842f685e50d2a 0x81c02c805700ca)) (q (w 0x1de40cf83030ec6 0x271423e8037134a 0x13cc187874b1052 0x15e3f387010e42) (w 0x20ea02ccc670f95 0xbf4032c7b514ae 0x2cc4537406d8e42 0x18944ec81a10faa))))) (q (q (q (q (w 0x1d3430f86190baa 0x1b7417e87b516de 0x1ec03980d300da 0x3bc38080f70e42) (w 0x1e1407e879f0462 0x43e4ec87d4821b 0x34c0cfc1f7147d 0x2dbc07e8a570f3e)) (q (w 0x1d8c07780f70f6a 0x70e26684fe8343 0x2fa41bf884b0916 0x716259807b0f96) (w 0x4bc3fb85db0d79 0x71e38087211796 0x17b42f286950371 0x1f5405089d9046e))) (q (q (w 0x20a435e81e105b2 0x34c24383b90822 0x3f43cf872100e6 0x14cc5f387850e02) (w 0x1ec4258475102a 0x3bc0e281c70f96 0xbf43da41b981ee 0x6e60dc87f6838b)) (q (w 0x209c3da8a5704bd 0x3bc07e8b0905fa 0xafa0edc3070f0a 0x20a416c85ab09ee) (w 0x186c34a862503b6 0x1e144ec85ed0bd6 0x157c18387d50ac6 0x289440e867500b2)))) (q (q (q (w 0x1ec03c807301a6 0x3f43cf80f70e42 0x1660dc80ef0e02 0x276203cc3070219) (w 0x1f5411880a11746 0x68417d8c670f0a 0x1cc06980790ec6 0x3f43cf80f70e42)) (q (w 0x3bc0e380590372 0x140c3fb405981ee 0x1e624487f680e7 0x102400f807313a1) (w 0x264c19e80750abe 0x1ce1f3805908de 0xf9c02c89430101 0x1a544d9855e80f7))) (q (q (w 0x26a426385ed045a 0x1ed2040c2d90142 0x20441440f785fe 0x12243648701038e) (w 0x1fdc390879f08ea 0x1f541f3805908de 0x1d42af407380e6 0x1e1403d807281fb)) (q (w 0x1ee1838a5280e7 0x1f3a039c0730e72 0xc0c086c763007e 0xf9c237855f0812) (w 0x14004807310d2 0x1ce039830500b2 0x68638081c7098d 0x140048adf1609))))))) (q (q (q (q (q (q (w 0x307a0dcc05900fa 0xe8c52b41db9286 0x14c440e41e197da 0x1e40d087208403) (w 0x1c84050846f0f3e 0x1e63ea81db0f0a 0x19143da8a6f0399 0x179c1d181e10276)) (q (w 0x28403c882917da 0x8043b1830b0e42 0x76c3c2823d048a 0x1f402c8943045a) (w 0x1e60dc87d500e6 0x19d203ec46505c5 0x4ee18380591286 0xd04454836909a9))) (q (q (w 0xddc00f8357068a 0x23bc31c807d08e2 0x162c2e284ad0f96 0xfc35e805300a2) (w 0xf34039874b00c6 0xc2c39080a107ba 0x13c1f187d500b2 0xc0c3cf407d8a7a)) (q (w 0xc1c3c282310343 0x19d203ec07300fa 0x1f40dcc0590b16 0x76e18581b880fb) (w 0x29bc50c81b70bf9 0x17440f0cb730f96 0x1f44a184ad0c3a 0x1cc3cf826900b2)))) (q (q (q (w 0x18440f04201811e 0x16403e8943095a 0x23c039879f04d2 0x13dc5a285ae83c3) (w 0x2fb441487b505aa 0x1a543cf8943103a 0x8c410082bb03c2 0x20a43da82d500e6)) (q (w 0x1e7c02c807d17da 0x24c09a862a83c3 0x1e412c82448403 0xa34100407980e6) (w 0x1fc04286dd0403 0x1e7c03987b503c2 0x9a403c81db0e42 0x16403e8bed1052))) (q (q (w 0x1b203cc1b905fa 0x1754087406d8c8a 0x1d343e5861f037e 0x1b436e82fd0f6a) (w 0x1e438081c70c8a 0x12b411881db0e42 0x1cc02c807d1286 0x1e12036c1b90f3e)) (q (w 0xc0c03e806d0276 0x16403e89430cea 0x1b65ab869680b3 0x1ce33a80c10ecd) (w 0x28c3fb81430251 0x20a422887f680f3 0x1c0402c87e708fa 0x1a0a03ec07901ce))))) (q (q (q (q (w 0x19d45128231079e 0x1e7c02c87e70ece 0x1f54547876680ff 0xc2c014882900fe) (w 0x1c0400280f50286 0xc243c2807901ce 0x2a03cc7f700fa 0x3043fb407d8162)) (q (w 0xc2c03fc7670cea 0x26dc54d40a380b2 0x1ed42178231051a 0xc1417f85f50f3e) (w 0xc242d487850282 0x1b7405180590fce 0x39e3ea87f700f2 0x1b207ac3b90fed))) (q (q (w 0x1af409c80f7051a 0xc242d48c210f0a 0x1c043ea80790dba 0x1e605180e701ea) (w 0x2c418582df0ecd 0x1104213407980f2 0x28e3ea80a507ca 0x20a2058c3b9179d)) (q (w 0x20ec16682d5087a 0x39e36e879f04a2 0x3de1f980c1022d 0x3dc03980e70389) (w 0x39e03c872100b2 0x3de2cb81a30be9 0x10142af40e781ce 0x1e1411f82e507be)))) (q (q (q (w 0x1c82073c5f501ce 0x1af4087c07918c6 0x4ee073814d022f 0x50e3cf82511585) (w 0x1af20dccc630d79 0x39c0dfc14d18fe 0xb920e2c0790e42 0x20a416681db8bf2)) (q (w 0x71412881431076 0x1b743da813b0f0a 0x164073814b029e 0x3da073c0790e42) (w 0x30bc3cf40f78296 0x45a09dc7210fce 0x19e457e41178772 0x14427c893e838b))) (q (q (w 0x9445a38c7b00a6 0x7863f3874b0f3e 0x281c1708a6f0b25 0x78407680290232) (w 0x22cc46686790d0a 0x126c1e785070c8e 0x46c3ea88270712 0x18c217844108a6)) (q (w 0x1e439080590fce 0x21407381170f0a 0x17d414886bd0296 0xeac05e40ed8296) (w 0x2240f441198bea 0x174c1d582e501a6 0x10bc54d864d0be6 0x4643ea835f0952)))))) (q (q (q (q (q (w 0x1643f380090d7a 0x3b414e86dd01ce 0x45c3c280790e42 0x9443a240898772) (w 0xa340df81198f3e 0x4ac36e814f0f6a 0x1e14076829d0112 0x1e439080e7022e)) (q (w 0x1784009408980b2 0x1934028862f0be6 0x106a009c04f1536 0xf3c073cc7b1202) (w 0x19242f688cd0fce 0x22450681210bde 0x3b603c872100b2 0x1e7c17e885b1275))) (q (q (w 0x1c840448a0d0606 0x17b430d805900f2 0x1640448a0d0242 0x1d9a08bc0790e42) (w 0x3b43ea8117018a 0x4bc1dc86bc81db 0x1c84044870101da 0x40c10c40ed80f2)) (q (w 0x103c2bf8303048a 0x110417283d9010e 0x9a402c8c590a46 0xa742208a8b011e) (w 0x3b405087d50012 0x22403c8721000a 0x1a0c36f8826810f 0x68423e82310536)))) (q (q (q (w 0x1f5404787e71052 0x1af41e480870142 0x3b402c80890e02 0x21e1dc80790e42) (w 0x1ed44148b6f0275 0xc0402c807905f6 0x3b604480870f0a 0x1af40438c630f09)) (q (w 0x1c8404a86dd02fa 0x39a04ac0ed00f2 0x17b42f788cd0c92 0x1f9c1e780950242) (w 0x2dbc02c8721141a 0x21c3c282fb0f6a 0x1f2a04ac0790112 0x2f42ef84ad032e))) (q (q (w 0x2543ea80ed087e 0x2cc24c83ea81cf 0x1e1404a87d50012 0xc72059c0ed010e) (w 0x21c3c280e711d6 0x12a2076c0950faa 0x1e407381550166 0x21c3c282fb0112)) (q (w 0x144417240b381da 0x25604a87d50166 0xb7431282130b91 0x26ec0e685eb049a) (w 0x29bc050874f0262 0x291c08780b38f0a 0x1f9c402874b00c6 0x1c840448a0d0e02))))) (q (q (q (q (w 0x4ac04a805900f2 0xb92073c7b50952 0x7341428a6f0cba 0x12a409587850142) (w 0x1543b183070f6a 0x54c3da80e7138a 0x28c04e84a90d7a 0x1e43908089141a)) (q (w 0x2ca073c09500b2 0x1ed409788050e96 0x27435e81cf021e 0x39c22084530faa) (w 0x283438087e700c6 0x16403c87210112 0xc1c5374063812a 0x207427a8627134a))) (q (q (w 0x1ed44e288290e02 0x15c01b8394813b 0x271404e84f3060e 0x1c043f3874b1052) (w 0x31b43da8721141a 0x16423a80730bc6 0x22403c809500c6 0x15e05081cc806f)) (q (w 0xa542cf8785050a 0x2742b782e4813b 0x2ce0d18a0d138a 0x2741e4830314ad) (w 0xdc059817d0ada 0x1ed463681a3141a 0x22404a80630146 0xde02c80790e42)))) (q (q (q (w 0xccc00280fd01b1 0x54c172840907be 0xee40318095006e 0xdc1d5811a806f) (w 0x18e17e8072806f 0xc1c3c2830300c9 0x18c36e8a0d00e6 0x25402c8721006e)) (q (w 0x15a01bc0790112 0x15e3da878514de 0x1762031c04f0b95 0x13c1974065809e) (w 0x22602785c480e7 0x27ca04ec04f0b99 0x13c2aa40a3809e 0x39e02783a48167))) (q (q (w 0x13fa027c04f00b5 0x26fa02dc67514a6 0x2400840ed823e 0x3f60bd811c8023) (w 0x4a07cc3b701f1 0x91c14140138266 0x2a1c32081770362 0x30d41838767032a)) (q (w 0x40e3f3830100b2 0x3c45b78a57033d 0xc24581876301a6 0x1e7c17d87b5060e) (w 0x40c33083810602 0x432081c7e700b2 0xc241ed852d060e 0xf6c17383070ec6)))))))) (q (q (q (q (q (q (w 0x43e1c082e2821b 0x19a08bc3811069 0x4341848009073a 0x46e08780f10602) (w 0x12c45a9827f0671 0x46c00f88ed1696 0x240788067022e 0xc24180810f021a)) (q (w 0x7c03d88ec8237 0x3c40338117073a 0x43418483010012 0xeec5c34067821e) (w 0x2904183876300ce 0xc2408780430236 0x1adc40b40678702 0xedc1e5407b90ce))) (q (q (w 0x4361dd8309060e 0x1af208bc0fb1685 0x45e08b80550a5a 0x7cc4a7804b0205) (w 0x1c8429988150cea 0xe0422d852d0f3e 0x3ec069810d00ce 0xbec15983070ec6)) (q (w 0x40e1ba87b48097 0x31b417d810d0096 0x170a025c2fb01f6 0x43a086c3810006) (w 0x2b6c236404b8096 0x21bc27e411b8702 0x436086811b001e 0x19c1c080091605)))) (q (q (q (w 0x4344a7804b01e2 0x43a025c3810096 0x2e2025c04b01fe 0x11cc238800f10de) (w 0x19c1c080091606 0xd9c212410d8096 0x46e16280b90686 0xf54173803f022d)) (q (w 0x19c1c0811b08d6 0x45e08687630096 0x9ec1dd81051709 0x96c14184cf0b62) (w 0xbec2dd8b5104ae 0x1f5c07887630612 0x1e841d4897707fe 0x45c025846b001e))) (q (q (w 0x4341c080670602 0x19c41a80b880cf 0x12e183804b0702 0x133449c89690b79) (w 0x20d417680b907aa 0x10c17e80f10606 0xc1c0894f0096 0x4361db833480cf)) (q (w 0x10c259848d16c2 0x80a08bc381129e 0x5ec0cc85270a86 0x14145a5824302ee) (w 0x10441ce84b1094e 0x19c08b8ae703c6 0x24001804301e2 0xe044a78303106a))))) (q (q (q (q (w 0x19e1c082e30096 0x2a8c08bc6731161 0x24440e6411b921a 0x15c5af85290142) (w 0x31dc5af411d8e0a 0x2eac09dc285189e 0xacc0aa88db023a 0x21fc1fd827b0952)) (q (w 0xb941d5846b07b6 0x241db83b90822 0x19c0258019106a 0x31b407f80d30702) (w 0x47607880fb05fa 0x21fc1fd813b0b3d 0x8c40d4413b8032 0x80c1028c4f16be))) (q (q (w 0x21542cf8027050a 0x98423a81a30812 0x10c06980090276 0x9e07f80f10566) (w 0xf6c13081a3141d 0x4ec01388da8277 0x14a43c1402781f6 0x28445789d8829f)) (q (w 0xf3446d8b5f02ab 0x9c00f839d08d6 0x641d4833f106a 0xc03385c30096) (w 0x3ec63680d30702 0x1612013c2fd01e2 0x4ec2a4846b12fa 0x170c1d4802705ce)))) (q (q (q (w 0x9e1c0800300ce 0x4ee0d9897d0245 0x5fc1cf87d70675 0x9c17680b90276) (w 0x3ec0338381106a 0x180c08b402785fa 0x1a74016811a822f 0x16f446d82f502ea)) (q (w 0x20d4266803f1272 0x1512016c019017e 0x1c62016c02d066e 0x46e30186731162) (w 0x2d4412d8177121e 0x55c1ff84010b76 0x2e401683bb05ce 0xea419f883505da))) (q (q (w 0x2fc07f80d30702 0xbf463680030012 0x9c08e80f101f6 0xb602580670032) (w 0x100460281af0199 0x6438c811707f6 0x197c3be411782ae 0x9840d180d90ce6)) (q (w 0xeec1738157022e 0xe041d4833f106a 0xc00480bf01a6 0x9c08e80fb18da) (w 0x3c402580670032 0x73438f40d985fa 0x1fdc29489110f66 0x2840a741178efa)))))) (q (q (q (q (q (w 0x6408b871900ae 0x4ee29487f4822f 0xb415980d9022d 0x12c033811d004e) (w 0xbf463680ff01a6 0x46a013c0f101f6 0x8ac1dc805f019a 0x16ec5a8840104b6)) (q (w 0x166c29382ed0172 0x1704532854303ce 0xba41cf84cd0406 0x12342828a410996) (w 0x20d417e8c6d004e 0x170c00c83a9067e 0x3c402180d30702 0x2407d80bf01fe))) (q (q (w 0xe033804b0006 0x9e46d80a116bd 0xe1c0800305c5 0xb608280af0e3d) (w 0x23dc1dd89330571 0x122c5a5824302f6 0x133457383e113ea 0x12342828b530966)) (q (w 0x1d8c02583810012 0x3ec07f80430006 0xc3b18b79021e 0xeec1db8b9e80bf) (w 0x19e08780fb01e2 0x1d8c033852d038d 0x43c07d80f10006 0x24ec4a3872a80cf)))) (q (q (q (w 0x1c6205fc67f0bae 0x2fc2a983cd13ea 0x123428284ab099a 0x1d8c29882310e3e) (w 0x1c3402180d30006 0x3c437283810096 0x43c07f80fb0e1e 0x43c07d80030572)) (q (w 0x1334173805a817f 0x1bfa02dc3810006 0x14c43c188230102 0x204298879c8103) (w 0xf6c176826108ea 0x3c4001876300b6 0x253c00c883501fe 0x290405f80670096))) (q (q (w 0x17c08780430702 0x19d41dd802c80b7 0x43c07d8003005b 0x1ff411884c68103) (w 0xbb44fa86f90f2a 0x34c0508155079a 0xcfc41a80ff01e2 0x16c05f80670752)) (q (w 0x1334025894f0032 0xe0404080430a0a 0x263a021c05f021e 0x2fc021877d0772) (w 0x2de2001c04b0006 0x2f0a021c7630b62 0xc0b48003173a 0xc94254404b8c7a))))) (q (q (q (q (w 0x17e147854a80b7 0x4d43fb82910db9 0x1ed43908b6f179e 0x214015866080cf) (w 0x2060a480cd019e 0x462042c1c90631 0xc4a05fc28d0126 0x1f34066c08f05be)) (q (w 0x9443cf82310232 0xd601a849081b3 0x3c627981ef100a 0xc4c04784470101) (w 0x187c2ea89d90242 0x295c31880f10582 0x9443cf823105a2 0xa1405f86dd0966))) (q (q (w 0xc3c1348a6f0516 0xf6433040f1850e 0xebc213801f005e 0x111c4f682b5009e) (w 0x54189808f0132 0x187c2ea89d90242 0x1e7c3a580f11276 0x7bc05f86dd04a2)) (q (w 0xc3c1348a6f00ba 0x1af416f881511de 0x23c4ec8313041e 0x186431283170242) (w 0x187c2ea81f70ec6 0x9443cf80851276 0x13e02880b2802b 0xa1c00a85c70c0e)))) (q (q (w 0x48418b81f70516 0x187c30c85d50c4a 0x1d2c402893b010a 0x1af200ac2510f3e) (w 0x111c01780510102 0x484189808f0166 0xd2017c74b13b2 0xfd440284f30a66)) (q (w 0x17b430d86790582 0x29bc14785c7005e 0x1d2c40282850516 0x1b74128823104d2) (w 0x295c16882cf017e 0x13cc00a82d5061e 0x158f3e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150287690829002579996),(1,1794187),(3,626464158805286995980201558130),(5,1058472920454709362),(6,1139532212364083233),(7,1728663),(8,869281600038428811),(9,1282428976984032725543442498211747406125645841),(10,326710122738502948880034163708071736770591),(12,14362787926),(13,38386042735230309766337391595998986354),(15,14228750536),(16,9187577556224219463794),(17,1058472920454586482),(18,16108011713),(19,8855491097759551512599),(20,139103321718937),(22,15704899742),(24,139104395567159),(25,567608602161276513951392656056229189337105),(26,32040223802814887383883816),(27,131956496031856),(28,427413762655321143917864083924467887513646),(29,8633940996796946661425),(30,2332739577330310856679650824142879),(31,1736849),(32,139103322177696),(33,1035952173807517870),(34,1085490668384747553),(35,16108011567),(36,1302641),(37,1058466873409618054),(38,995413179554685074),(39,14351814606019314769937),(43,41210936123061253803760776063729524762),(44,131956093378672),(45,123709756735648),(47,7626953570371634206016490975977494),(49,1823976541990764550),(50,1787984033285242952),(51,1080969474289303585),(52,15436873887),(53,9187564043223227007144),(54,284745856257174233466464870422),(55,1013431425616298014),(56,5132046387853694033956232042569760),(57,1824012830304206920),(59,139103322218696),(60,131952066846832),(61,8892195421527541555231),(62,8671010164365583343730),(63,1080983769014222960),(65,119311441690777),(66,284745856294081232413839851546),(67,8855450546118566215735),(68,1769933346462318598),(70,534854175943384603354314457224),(72,9335174024612942643314),(74,1080987615492989040),(78,15089702383366206349318),(79,8560329705972183736494),(81,33853944816845430664527916),(83,1013430877135569050),(85,123158255616144),(87,128654538571807),(88,8855450570860463521825),(91,9150449853955188408377),(92,139103053766856),(93,968386083359498375),(94,123709622509772),(95,39881261899389527615105451885873848345),(96,1058472921126355058),(97,16175079636),(98,15503990999),(99,8265109703064537940106),(100,131954348638238),(102,127006075961367),(104,16107962561),(107,1085494518957662385),(108,39881525649963996145275594637578600479),(114,139103053217825),(115,14351832620417824284678),(116,720663362091008139),(117,123709756268701),(118,981886983817388059),(121,616563963000100890667562369176),(122,16107315312),(123,15100780697),(124,136904298963159),(126,8117400657879807271056),(128,66499000662538279307149450),(129,131954281734208),(130,1425515),(131,75264635363109005894017224),(132,14564114486),(133,136904298930380),(134,16175153382),(136,76473561115163589048770715),(137,1139532212229767201),(138,1139534415615197217),(145,9335174030109896605854),(146,1135039063265132763),(147,76171477279255118197964914),(150,1008911880117485601),(152,26296534919090934823247901),(157,15705309297),(159,12214255649),(161,4868318102953192130084776423186457),(162,9298240006267967611082),(163,8783303496237146274366720655712288),(168,1499243),(170,26297162157928485549760538),(175,123705661710366),(176,626472924144758564294723780667),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,1085496717511073962),(182,1139544861982859464),(183,76171514199764863985320051),(184,136903762043084),(185,99515601338502),(188,9187564043225642967215),(190,139103321661585),(192,194620672491619),(196,10847144907794660253702),(200,131951999467550),(201,123709487775768),(205,1139543212648243404),(209,1810649),(210,75264524664630714949877934),(214,127006882013353),(219,121510733349021),(220,1080964525547454495),(222,14228750535),(224,1013428127752511641),(225,129207784603850),(226,126034796857414182844719159),(230,19647258430245742634549270),(231,123709823656089),(232,1414190210337841178),(233,1139547611298889960),(234,1080987070703943824),(235,123707273224246),(236,1116998272919207993),(237,1139534413400612978),(238,98967926169768),(239,1139539913509404845),(241,8338914727845095194738),(246,71636972226331059042861204),(248,6369444173129812637842476311650351),(256,37783174906860529969782809),(260,123705662169118),(261,1058466323384975474),(262,1117016414861107254),(271,11843075425293813653526),(273,986406528108871734),(274,139104932995265),(281,2332739577330310879197648960995359),(282,136903761952921),(284,864778000075456545),(285,99517816004722),(287,100617327632498),(289,837769598330101906),(291,837768498751094899),(292,27505276271257128777539606),(293,1040455773166420142),(296,8855419042361449373723),(297,76171477279255116050219122),(298,12281446446),(302,138553565610000),(303,11806461178467179749408),(304,120960977617035),(305,136904768463029),(306,9150422813659485626426),(307,16711950553),(309,75264524660127112369651826),(311,139103053611165),(312,11437373169657520111647),(315,9187451444438664429682),(316,75264524660127114651353202),(318,8670983145520625279090),(320,9150404799260976144438),(324,123617129618052973334986786),(331,96718677800186443045756969),(332,1085494518622118002),(333,37783396492986988307603485),(334,1013393482733314071),(335,1121521114201645228),(336,131956831666206),(337,284755831075917288663650066470),(338,123157383315624),(340,8855491081260635725879),(341,1121528811319795827),(342,1121523864255864985),(343,9187500967539676381337),(345,1135012671697158205),(346,14429634695),(347,859166961513258265664530341919),(353,9335174026812368273522),(355,113647624244424871515144248),(356,1499249),(357,131956832157786),(365,37782289463144991374442527),(367,15503909014),(370,1843412),(371,1974484),(373,98968060395688),(375,14564384979),(377,792356586808465621361402019872),(379,623997044324473749823011897524),(393,14362820694),(401,94905288935630121780789279),(402,15101305051),(403,15503958231),(405,1414162721943183386),(406,1085496718316478578),(410,15705358560),(416,1468229558448218118),(419,1121520566324584562),(420,118210990121095),(429,9335137998562219237521),(434,127008761258150),(438,1058472920589369458),(439,9335110970919087186035),(440,614090803631881119930512515220),(442,12281847872),(451,98967590625448),(453,14362001441),(458,6490995069910590485377454237941792),(460,129207784546474),(461,123709487759474),(478,972895731307430002),(481,132506251927705),(482,15705309367),(483,75264524664630714949877933),(488,120410079993883),(489,846853145309220564801958363154),(491,118211795902578),(493,120410819158130),(496,120410953375858),(498,118211661160562),(499,120410684416114),(502,1013430327245988043),(504,123707272855606),(506,4125806661722910743014263376384913609589063714),(508,69823546729544850863652978),(522,123709890822301),(527,16174973073),(528,1139544860841803964),(529,8043744285425212391538),(538,1040449725651288166),(542,1139534413400637597),(546,616562451916671906465533198450),(548,136904298733725),(549,9335174025161289031864),(552,139103321710745),(554,15503917271),(555,1117015867454570701),(556,75264524642103368145567896),(559,68312352552513623454531698),(563,139104396075227),(576,128657961435190),(583,9335110967620351402099),(586,1139547611097555148),(587,1581163),(592,1121520015696437393),(594,1135028616763613340),(598,15705333875),(599,129208120270962),(600,15705358563),(601,15436898419),(602,15906717873),(606,98967590600871),(607,139103926231154),(608,76473598008652290116026483),(609,139104932864160),(611,37781108803955435071840278),(619,1121523865665241272),(628,1035907086716248113),(629,1085494518957547689),(630,623997044287575771271648575603),(631,284752808613717738307371589657),(632,1117024664621220008),(641,1013431426891849943),(643,12617969311018801094687),(647,136355146301553),(648,118211795427475),(650,8338910223695174844530),(653,1121528813870227632),(654,1058458625931321514),(657,139103657795805),(658,9298244509318241452204),(659,1135039063399170220),(663,1974477),(666,1783487032204247086),(669,940931148534666677368243314720),(676,9298280541963484373107),(678,9150449851753615007760),(680,13651113095329869389874),(684,1121528813870096557),(687,134154512908402),(688,124258908258418),(692,13724918087124272185396),(693,37783396492986989851140125),(694,139104933027954),(695,136905641074802),(697,139104664330354),(698,139104664068210),(699,1121528814138777714),(704,9150688572223633391731),(705,136904701567180),(706,76171514199764863649734771),(707,9298276030114096889970),(709,15772377242),(716,1017933926738837618),(718,1008911880251703329),(721,136905372786903),(724,8855256894083166822423),(728,1058470171944370350),(729,2398324453952576544793),(730,71032472535632734613201010),(736,129207314882764),(739,14315123789751604543522),(743,15089887040847405711394),(744,3449143),(746,3514655),(747,3547451),(749,123709756219537),(750,1139543212648005808),(753,16980386013),(755,9335174029561348718773),(757,3383583),(760,123709488111773),(761,3547423),(762,123709554950301),(763,950361788171845811),(764,1139527816330846322),(765,3252579),(768,8560329705972183711912),(769,963870386419859479),(770,1139534415279685789),(775,3383607),(777,37783211994006760236449824),(779,3547447),(780,3383611),(781,3416379),(784,129207314866311),(789,309519768837001462063827255318),(790,1540342129074257942),(791,3547457),(792,129207784300683),(793,1121530463808970968),(794,1058466873409683661),(795,1139543212646965297),(799,792358098593123057195991621664),(800,136355549880488),(804,3449175),(805,3514711),(807,9335137998015349399721),(808,1139543212648358103),(809,596758131813944331850407460978),(810,3514715),(813,1139544860908757149),(816,1080944184179867760),(817,66498779238544706291048588),(818,8671010166566418759794),(821,277331515939561726010775109666),(823,136904701649111),(824,86445058993852977741291542),(826,16108044462),(827,3383667),(828,3416435),(829,287236849089221411937397956634),(833,37782326473739374294351901),(835,131954281111616),(836,3449209),(837,3039553),(840,1058472920723120242),(842,3416445),(844,1008926173767884827),(880,132506655146185),(885,5821678020403071053908916688052250),(890,1139547609016713330),(898,131957100380224),(913,792356587177400500631468638240),(916,139104060383445),(922,1058473471284396146),(923,849303339624973870246088081440),(926,981883686357368922),(928,123155101335686),(930,284744042757759830836367278102),(932,11585118260681968443421),(938,1134987379708313724),(939,1139543211574141042),(943,139104933028081),(945,1425454),(946,1139547609419415733),(947,16108011694),(948,15705309231),(951,1121523315976626377),(960,131956831862838),(963,1139547610023633080),(983,299616249518986732075724759071),(987,8486367044206531452959),(997,16108044518),(998,26296202859679909463449626),(999,1080950781652107311),(1000,1134986279256449055),(1001,131957100593242),(1003,1139531116610953331),(1004,104576695600647841765384221),(1020,1058470170803470504),(1030,1085490668384796705),(1033,16174759994),(1035,864778000343892001),(1039,1139547610090717298),(1045,1139544861915750605),(1046,132505983983792),(1053,2398346975798534291481),(1054,1117015865776586809),(1056,10551947470165694996502),(1058,1008908577219534875),(1059,1058473471284658290),(1060,3088695),(1061,129207382008018),(1065,7969808679346279465096),(1066,9298280537015010918515),(1068,86441553801713007995387935),(1069,8855301932278463569979),(1072,16108011627),(1075,1008911880251637793),(1077,11437526296992653131814),(1078,11806479192865622130736),(1079,14430052502),(1080,837771247731761298),(1082,2629947),(1087,1103499570611110003),(1088,1139543212648317130),(1090,534845713757813220527819587718),(1091,11806208971939439173661),(1092,3383643),(1094,2580767),(1095,37783211917454912755327005),(1096,1008927827263987836),(1104,309521584070535900715809177632),(1105,2629943),(1107,777500097263769101223275757627),(1109,16926990787607296603275286),(1113,3383639),(1116,711652309847171095),(1118,1098993768202395762),(1120,1139547609419415666),(1122,18136064257745605194104854),(1123,1139547610090455154),(1124,9298280537014675341427),(1126,3416411),(1128,8523368639639487447063),(1129,138553565610096),(1130,1017933926604423282),(1131,9335137998015349252265),(1132,1085494517078286505),(1133,131957100101662),(1135,8486340029205837258813),(1136,1121511768218574962),(1138,1139534964968824946),(1140,1058470171004756141),(1143,16108044391),(1145,15705309358),(1146,1139539913106604205),(1149,37783211921949166198521888),(1150,1139534962686836850),(1151,3039543),(1157,9298275992726473170974),(1161,13651153631026661179442),(1162,19647258443765338347929626),(1164,1139547609687761010),(1167,15772377286),(1169,1139543212648317098),(1170,1139540463198052466),(1172,7084369466306188484638),(1175,9187564043225643262066),(1176,1139547609419391129),(1177,123154966372383),(1178,123155906691119),(1180,139104060407989),(1181,11585073225236054728730),(1182,124259109585010),(1183,32039338462675541940060166),(1184,139103993176234),(1186,1765467133854670854),(1189,65289853522512868277403784),(1192,1044962122311000233),(1195,42041297796418856933272514776873041942),(1197,16980320444),(1207,139104597278893),(1211,8117553798412569755763),(1213,1058466873409265803),(1215,1085496717980950733),(1219,8670983144970533838963),(1220,1013430876934512797),(1221,136905573990569),(1224,284753715345052498618726211606),(1229,15503794342),(1232,1121520016703504534),(1233,127008761045127),(1236,10551803340134145040406),(1237,711654513233231905),(1238,127008023134358),(1240,139103993348301),(1245,16926990841650492131721238),(1248,1085494518957400233),(1249,27808651527870649867649046),(1254,1396214294534086678),(1255,124259378307186),(1258,616561847416868611005405929655),(1259,1139544862251368668),(1260,10551929453568162258970),(1262,284754017687187866718277197846),(1265,1058472916629209118),(1266,1121523315976364201),(1268,1121530461929537689),(1269,11437373169657520209951),(1270,1121516168412733555),(1276,990912325082046578),(1277,623997044324487282064853745838),(1281,7505115550092362133623752429551632),(1282,9335169526508390031475),(1283,9298239943588489093232),(1289,132506923581645),(1292,136904701657289),(1293,1139547610493157490),(1296,8338874179505261527154),(1298,1058472916428152946),(1299,9298280541962477576307),(1300,777520038599202472565867233302),(1301,11806479192865622130720),(1303,11806479192865622065184),(1304,1139547610493149365),(1305,1139543211641249949),(1306,1139539913106366621),(1307,1121523315305275561),(1308,9335174030110903435433),(1309,7084346957107501006992),(1312,1058472919582457970),(1313,9335169526511208620205),(1315,1139547609688113266),(1316,1121528813870317752),(1319,9187537021625127215218),(1321,131956630470770),(1322,127558852821207),(1326,9150449851754554531870),(1327,8670987639222433071242),(1328,9335174029561080512725),(1330,134705946779861),(1331,75264524669136513131020501),(1333,103375185313602399407587400),(1334,1058472919582482546),(1335,9150666030035837517881),(1339,8043744286519219970071),(1341,11843201538727830872090),(1345,15503802503),(1346,127008761110663),(1352,8707921672960638042284),(1354,1121523315305160857),(1356,1121530463137489065),(1357,12618090910408166268950),(1358,720663362091008147),(1365,102266997989522),(1370,1139528917520367730),(1371,626472622171607639805522198643),(1373,96718677800160054364004384),(1376,74962293205176722878677106),(1379,16174727222),(1381,8043618185727237677083),(1386,554655170651143626399246663705),(1391,98416425255046),(1393,8670956105228142829683),(1395,990912328974811250),(1398,11806208973588706598929),(1399,65289853522526062886723734),(1400,16175071248),(1402,127008761372838),(1404,1013430876934234265),(1406,111829918476942290041921591),(1407,129204025663563),(1408,11437499272096421175334),(1409,8080637785666051260531),(1413,1121528813870399654),(1417,1139539913509036205),(1419,1139531664151781490),(1422,1085496717980590253),(1425,284753715308100463677694885914),(1426,1121528814205984944),(1427,16174530590),(1428,131956831944768),(1429,1008911880117420065),(1434,1139547610761887925),(1435,1080962878159519856),(1436,9335137989766931775669),(1437,1139544862318485692),(1438,968391028141899890),(1439,1121523315976298665),(1441,131951998918686),(1443,111829881506892948957519927),(1445,121510330515570),(1446,15772377289),(1447,9298240006262598221958),(1448,76473561092630749182853276),(1450,9298244509318241558704),(1452,124806650757288),(1455,131957100298294),(1458,103367622207080622914215958),(1459,1008893188151312417),(1460,75263934283211826116313222),(1465,11437499272096421175318),(1468,15705358383),(1469,9150296712869919252510),(1470,75264524642109965081100456),(1471,3039519),(1474,1053929183887835183),(1477,11806208974138932191257),(1479,16107962475),(1480,16108044512),(1483,1139535513248047272),(1491,1121530463808970936),(1493,1121530462734844057),(1496,76473450479738993235148974),(1497,9298140900131283918875),(1498,708167595791243854139286085654),(1499,1117024664487215319),(1504,86446239585456102966550550),(1507,554652149554205800031737610266),(1508,131956831895610),(1515,1499182),(1516,916113412467674390415538610231),(1518,16108011744),(1519,981871590654828571),(1520,136355549855864),(1523,16108011703),(1526,1139531116342124698),(1530,138553901154351),(1534,1425511),(1535,1302574),(1536,304929558669131933395574768967812839014544),(1539,136355147202680),(1546,702645114417717281),(1547,11437499272096353927190),(1548,8855121781696299016225),(1551,16108044471),(1553,139103993307355),(1554,131953878057007),(1556,27808651527885493341773846),(1557,864778000343957537),(1559,55312968343251016309014559),(1561,75264524651112766155096154),(1562,16711606407),(1564,11879669806),(1565,138554573111420),(1567,1008911880251736097),(1573,1008911879848984609),(1575,131957100331066),(1576,16107962415),(1578,1139543212648104124),(1579,309512515282083774287235506198),(1581,96768433111086),(1583,1531950),(1584,16107962542),(1588,16107962551),(1589,9187564045425672847533),(1590,105563720744993),(1592,215419400557778545337688121373),(1593,284752505349182113926925770781),(1594,5111736738430579021288643240517664),(1595,284752505349182113926925770778),(1596,15827824379233628250182),(1597,12765664862997775466522),(1598,1139547609688113333),(1600,8855274888140710928435),(1602,569518310358178036727345963040),(1603,131952066560054),(1604,1139534415279677597),(1605,15436873775),(1607,129207314342035),(1608,128653330358300),(1610,3579439765654531617179110517549393493321203744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2882017c0490f69 0x2d643fc4049895e 0x206640878480bb 0xa4c049c0931375) (w 0x21d412f40998462 0x9bc59c40b39276 0x38c3c640f185e2 0x86c43340ff8f52)) (q (w 0x294063410f843a 0x2b40158852818f 0x466045801e822f 0x1b5208dc43904ed) (w 0xeec3fb411d8326 0xbf409ac7630a5a 0x18020a7c3b90293 0x17c44d54157895e))) (q (q (w 0x53e17f814f16ce 0x638380010e01 0x1b0c14d82f90d55 0x409786c10d66) (w 0x454252806f01f2 0x53c2f884410952 0xc9409582fb027e 0x4ac0a784410952)) (q (w 0x5dc4424001876e 0xbec17c8aab0486 0x294056840b1696 0x1104254839b05ca) (w 0xee4095814f0002 0x2344a584268003 0x2ac000814880df 0xf9445e40018002)))) (q (q (q (w 0x5a40b38586811b 0x617f8000814b 0x182055c0b50569 0x4e437840618742) (w 0x8e205acc150d5a 0x105425440f98772 0x8e443388170882 0xdac05580010256)) (q (w 0xac1dc859c822b 0xae0558001022a 0x3e6055800101f1 0x2b4065808b05c9) (w 0xac09580f90882 0x3e4056844100de 0x1601580050256 0xe5c29485050fe9))) (q (q (w 0x33c0d581dd073e 0xd2400f8061022e 0x32c045841f00ce 0x30fc2ce802b015a) (w 0x14095800110ce 0x10ec01f402b8156 0x142ce88670056 0x205a002c0010156)) (q (w 0x1fca015cc2b0bb6 0xc2c3b1853305be 0xfe000812d0152 0x1d02030c30b0269) (w 0x2a40748005153a 0x18409580011896 0xcdc1724005807e 0x17d2030c005007f))))) (q (q (q (q (w 0xff400f406f817a 0x22e05481c110de 0x1bc04580b50325 0x4ac05e84a90002) (w 0x141dc800500c2 0x1860438660800b 0xeec041845517b9 0x42ce8867075e)) (q (w 0x3dc40b406f800a 0x22e1dc80878472 0x6002800100de 0x163b18307027d) (w 0x2972037c343003d 0x292054c54d026e 0xbbc21640a582e6 0xbf45fe40ab8856))) (q (q (w 0x2d61d68082815b 0x2e1205ec9cd0abd 0x1d8c33a83bb05fe 0xb3412f40cb85fa) (w 0xc1c46840cf8b76 0x21645bf8bd881d3 0x554264803c81f3 0x1ce0398666822b)) (q (w 0x105a08bca9b0fd5 0x1a242e8864900be 0x4be42287dc80bf 0xe65b983110071) (w 0x17e324805f022d 0x28ba08bc4751385 0x18bc30b85d70072 0x16544248b008073)))) (q (q (q (w 0x28460b413589b6 0x52602c86608273 0x25120a7c0a11321 0x1f6437640898112) (w 0x1bb20b9c1d70ef6 0xb542b580b303ae 0x5fe648870082f7 0x64e41485291045)) (q (w 0x6562ba82f11675 0x8a20cbc2d30165 0x2cec1ad858102ee 0x6662898a050bba) (w 0x1e2441782d51275 0xb54059419f8f72 0x28400583128343 0x315c3fe41a9811e))) (q (q (w 0x6be1dc86aa8357 0x1a8420483af0945 0xb4c0cc8b3b0b7a 0x7ec02a8915059a) (w 0x38c3b1851303ee 0xc1c3ca81b18f56 0x6fe0a8879c8367 0x2be18383bb015d)) (q (w 0x19c20d9c3b70366 0x17ac3ca82650786 0x284312862900be 0x1e343d187730c7e) (w 0x8c43be405f8626 0x14d42fd8181007a 0x13cc29b84c503de 0x17c1db81b1079e)))))) (q (q (q (q (q (w 0x17e0d986510626 0x150425e882d1271 0x295408484e10062 0x12b422a80d715ea) (w 0x8c41478bc681af 0x38c08f81b18efa 0xedc3fd87ab0383 0x17c40980d70626)) (q (w 0xeec3e8405f8366 0xc1c3b182db01af 0x1541dd86ac8367 0x208a0d9c1b304aa) (w 0x5440e3c7b3185e 0x17c0d9881282a3 0x210442c80cc8367 0x1e240cf861f0baa))) (q (q (w 0x2d4371419f81c6 0x68405a86ce8393 0x115408480990392 0x8c414787cc816b) (w 0x38c0e0817b0f16 0x3e43dd417b879e 0x2d4189817b0eea 0x6cc40980e3033e)) (q (w 0x2c5c5ac405f80be 0x2ec462a40b59466 0x5ee25786e101f3 0x1ca20d9c49f05cd) (w 0xb9c4ad800703d6 0xecc07c4007875a 0x2bc183817a81f3 0x2364003417b80be)))) (q (q (q (w 0x11541a6829906ce 0x70611d88fc800f 0x18c44d184231582 0x1c25788d7163a) (w 0x77631282f28393 0xc4c3be88590bd6 0x924050877c83c3 0x12d40c58203036a)) (q (w 0x17e42db8423059a 0x7840d980f11466 0xedc1d982e70ae6 0x72400383131026) (w 0x17c0bd811f061a 0x3c61db87aa800f 0xe0c22f8a6d00b9 0x211a02ec4af0012))) (q (q (w 0x24f400f834509be 0x115402e8ac1047e 0x27045428a1306da 0x17c0df805d895e) (w 0x17c003805d02a2 0x26b404781aa80bb 0xb9c04183d703b2 0x3c40628455075a)) (q (w 0x174003805f1026 0x3b415981cc80bf 0x28441e8c568107 0x1eac3fe81518efa) (w 0x17c1898813076e 0x1aca003c05d000e 0x1f7202ec0550776 0x1e003805f876e))))) (q (q (q (q (w 0x295421781830269 0x1ea09ac45515ea 0x1e003811f0776 0x10f20bdc4750f5d) (w 0x1c63441ab829a 0xb241dc81b88367 0x3620d9c0070366 0x6cc003878514de)) (q (w 0x17cc02788408373 0x8c42e383f50cfe 0x1f3406689ba809f 0xb44167804f0516) (w 0x38c2628217010a 0x23c3a2404f8462 0x21622a82df0212 0x20f404281b10625))) (q (q (w 0x47c3ca80e30ff6 0x13a042c7dd0366 0x1e8c3a8880b0a52 0xa744dd40cd8f12) (w 0x1b040be81d90363 0x38c11885a5019a 0x3363d18789033e 0x106c00e84310111)) (q (w 0x9c428380e101ba 0xc4c1e789d90142 0x17ac30788b3018a 0x131410b831b0c4a) (w 0x1dcc05b81af0e62 0x6cc04281b9019a 0x11ec04d893e803b 0x2224019884118f6)))) (q (q (q (w 0x14431286270bd6 0xc4c1698aed00a6 0x75c10b80c50dda 0x334147854d0e5a) (w 0x2de294852d01c6 0x42422082310361 0x11ec49f40cd88aa 0x26c444803318f6)) (q (w 0x14c02886250c4e 0x85c1698887039a 0x1cb40eb86a90dda 0x3341898c7701c6) (w 0x38c2968529016e 0x6cc0dc801d0772 0x29dc5b9401d810a 0xc6c31280c50c1e))) (q (q (w 0xce3bd87e7042e 0xa3c01983b90d65 0x743c987eb0ef6 0x7600381b3010a) (w 0x74003811f00cd 0x192c31640338592 0x2dcc231861506e6 0x4fc41e80a1056e)) (q (w 0x1f7409783cf18d2 0xe2c00387950ff6 0x280a033c01d0002 0x2a40148b7311fe) (w 0x41c5812b0472 0x6bc1dc813f0462 0x47c019813f0142 0x7400081370716))))))) (q (q (q (q (q (q (w 0x16340e2401d80ce 0x53c42c87cd0bda 0x1dd411880c50626 0x3fc3d487ab06ea) (w 0x1c08140338f1a 0xa243344067803a 0xf430b818113d6 0x19ec294867f05ae)) (q (w 0xa43dd856517b2 0x14b43d583b90472 0xf3c033813f0462 0xcc09580010716) (w 0x3fc3c687b90f6a 0x7439987ad0f52 0x7600384c5023e 0xa600e80c10f29))) (q (q (w 0x1fea019c0070fed 0x20f2033c01d0182 0x21600e81b30182 0x8b439a8689058d) (w 0x21643e681830bde 0x12bc3be81a91156 0x2edc042831301c6 0x304257802900ce)) (q (w 0xa60d9801d000e 0x19e0148007189d 0xca042c28f16bd 0x20a2019c0290276) (w 0xc4c02b82d5097e 0x6cc00e8007018a 0xcc03380e30052 0x6ac01d831a80af)))) (q (q (q (w 0x5fc41182cd0c4a 0x14a462b81cd0bd6 0x2d7c05088590262 0x143c0628313010a) (w 0x19c071803300ae 0xa60d980070052 0xa43e980c10fb9 0x1eaa014c01d000e)) (q (w 0xa4019c01d0182 0x19e29487b280af 0x1c01487b500ae 0xd9408c83708053) (w 0x15e1b684af0e6a 0x2161dc811f010d 0x12bc58981c10845 0x8441178034810f))) (q (q (w 0xa5c4368323057e 0x189404387fd05aa 0x9c4308860f0c36 0x15c3a081830316) (w 0x1d8c1d789a30c62 0x4bc3f7883d0a5a 0x1fec3ee88670fee 0x304257859d0f2a)) (q (w 0x31b4095800709e6 0x6cc09f801d023e 0x7601480010716 0xa400e80851721) (w 0x19c019801d800e 0x1e003801d0f6a 0x24d200ec0d30b15 0x47c18387630776))))) (q (q (q (q (w 0xce57181488053 0xc1c3b1852d0006 0x18aa014c0070052 0x12a01ac7fd0142) (w 0x224437c40579506 0xc4c0508c710c56 0x8c4541804b064e 0xa43ca877d107a)) (q (w 0x592014c00706fe 0x29042d889a30d22 0xdfc0018029095e 0x49a014c7ab000e) (w 0x12bc2418145009a 0xf6c5128048809b 0x442033c4af11aa 0xb94238810114ca))) (q (q (w 0xc1bf84870082 0xdfc19280568083 0xa60038029010f 0xed454181b70095) (w 0x47c61f886706fe 0x15a04dc029000e 0xac02bc48906fe 0x1c014809b023e)) (q (w 0x42414781348053 0xf74173402b88aa 0x20f204dc0ef17da 0x33a054c029078a) (w 0x26c5f6862510fe 0x1be4069860f0926 0x8c46398bc713d6 0x2a4015811f0efa)))) (q (q (q (w 0xf143ca802b0626 0xa425687fb000e 0x2a401a877c8137 0x1e5401583130136) (w 0xa41e284ad0ff6 0x208429488268057 0x1fd42948148806b 0x12b401586751346)) (q (w 0xae00380030052 0xac04dc11f1019 0x1eac01487f5171e 0xc3446c80b48057) (w 0xd4446c40a98926 0x2de1a083d2816b 0x9840b381690b31 0x3361f0849313f2))) (q (q (w 0x78c06683530151 0x2be01480ae8153 0x2be0578029183d 0xbcc37c808f043d) (w 0x47c1f080a9135a 0x1e54057802b000e 0x1d0405a82a48153 0x1be424989f9162e)) (q (w 0xc3405483130262 0xc015811f0eae 0x20f43be8795000e 0x158c05e40a9815e) (w 0x10bc4d68593011e 0x165205ac45507c2 0x6241a0819d0862 0x18ec32185ff07a6)))))) (q (q (q (q (q (w 0x37c06d809d00c6 0x2844ec8271002e 0x22cc34480b50626 0x189431485eb0c1e) (w 0x2a429887fd1576 0x1e5439f877d107a 0xa422d84c50fea 0x1c01587fb015e)) (q (w 0x18e0148b5e8057 0xae014802b1721 0xac3fa809b171d 0xfe2015c7ab0052) (w 0x26e24184850a06 0x121c1db84c113ad 0x2d61db802a8153 0x1c8a05ec029189e))) (q (q (w 0x14a40a686250076 0x2dcc030817f0c1e 0x19d414789a318e6 0x2f45af80a1006a) (w 0x2a405a8bb70626 0x2bc0038003095a 0x12fa01dc02b0052 0xee015803b0052)) (q (w 0x18a054c3ed15cd 0x143a031c0b5015e 0x64a066ca6f051e 0x28405e80cd0c56) (w 0x2d45db831300c6 0xa401d80af095a 0x115404d80a8817b 0x313c06a817e8137)))) (q (q (q (w 0xd02054c2b3039a 0x141c20d863b0862 0x56c00b83cd013a 0x22cc069827108de) (w 0xb5431281cd0c1e 0x313c01a81931576 0x28406680a90912 0xedc031809b0626)) (q (w 0x1c262803b017a 0x1e057802b0052 0xa43d980b50d0d 0x1e0158085000e) (w 0xae2598307156d 0x1df201ac1ff00e1 0x18640ee403b8056 0x10a2031c0ed0582))) (q (q (w 0x118c04783cd074e 0x187c2ea86550242 0x38c59182c10626 0x66c1b98923036a) (w 0x8c425988811426 0x21401a87ea810b 0xac01d823100c6 0x22040da837f0f2a)) (q (w 0x1c2598ab71246 0x171a015c007066a 0xd607180e70fbe 0xac01dc00717b9) (w 0xafc1e885ae8057 0x189431386190d2a 0x684183877c80c7 0xac3fe87fb025e))))) (q (q (q (q (w 0x1fcc29987630f2a 0xc1c41e4085800e 0x142c0da80631456 0x2141bf84ff0a12) (w 0x1ff429982d50ec6 0x1c25987950fe6 0xae00383350056 0x1c5f08063876e)) (q (w 0xdbc0a58604810b 0x170402040af8dfa 0x1b7405f87848083 0x2f2442d80f7060e) (w 0x12cc4d880410ece 0x1e0205ac11f0f96 0x38c04c80bd97ce 0x2bc36c40bf9792))) (q (q (w 0x2f2416980b50a56 0x2cc05e40af8f96 0xb2c07180bf015e 0x12cc08f89b10082) (w 0x18c61d87cb1792 0xae042802b000e 0x19aa042c4410625 0xc1c3c040af8e96)) (q (w 0x2ce3b38be1051e 0x196407180d508fd 0xd74051806503a2 0x186434485910a72) (w 0x189431484b90722 0x28ac47d861307ee 0xb5443080b31142 0x18c5f085651792)))) (q (q (q (w 0x2ca2015c0070056 0xae003802b01e2 0x2cf41d6806f0155 0x12c447282e680c7) (w 0x66c1de801e80cb 0x19405583ad0686 0x1061d580408147 0x2ce25d84b90b55)) (q (w 0x158c13e84750b59 0x8b42cc855f0962 0xf8430d8695057a 0x2f64098bc8816b) (w 0x158c04640bf800e 0x23c051408d91f6 0x1fec49280c28147 0x20bc5f08c070a26))) (q (q (w 0x1541dd86b88187 0xc1c066c7630a66 0x1c41e80cf97ce 0x1c4110873c81ab) (w 0x38c0768acb032a 0x28e051812080e3 0x189418b86370635 0x35403880a30bd6)) (q (w 0xac05f80cf00ca 0x18fa032c0071486 0x33c038877d14f6 0x1c521802b017e) (w 0x1c19a80650626 0x1c067811f061a 0x14ac46f4065876e 0x2504037407190b6)))))))) (q (q (q (q (q (q (q (w 0x8b40da80ab156a 0x23c30c82bd057e 0x1be18b81cd0c4a 0x1c616681db00e1) (w 0x732037c7cb00de 0x1bc18980a100e2 0x1e04071828f0076 0x30c06780650596)) (q (w 0xee003802b017e 0x206c29588d30ff9 0xee003803b00cb 0xec00384670219) (w 0x1f2c0208bdc80df 0xec003811f00de 0x47201dc00700ca 0x315c41d808f00c6))) (q (q (w 0x1f74097877d107a 0x32143b182d5060e 0x47c00380bf0076 0x5443ee40638056) (w 0xec6428763060e 0xc4c08f8007017e 0x2f74031c3b700c6 0xe6c1894065800e)) (q (w 0xa3c62b808f0142 0x2f8403283070f02 0x32143b180630596 0x2fc0158007023e) (w 0x11d404640638076 0x88c5738ac1051e 0xdfc001820b0c42 0x7600e89d880cb)))) (q (q (q (w 0x28ac31285eb0efa 0xc1c0328313107a 0xec03187fb05aa 0x1c066802b017e) (w 0x1961db8007066a 0x2d2037c00717ba 0xc4a038c20b01a6 0x189c2f58071003a)) (q (w 0xc1c3c08abb0c4a 0x1d9c3e58be100de 0xec16a806300ca 0x760158007017e) (w 0x740038b2901e2 0x219c1dd8bdc803b 0xae00e8007023e 0x1ea01dc3b90f6d))) (q (q (w 0x14ac058811f0772 0x1c08f802b0076 0x2bfc2d7401d803a 0x15e400f402b88c2) (w 0xa2c10a831a8077 0x196513801e80c7 0x1d1a037c443144d 0xb5c01a407b8a52)) (q (w 0x115421c8434806b 0x54c02d408d898a 0x29ac1ab801e80b7 0x18ec1bb83cd07b6) (w 0x34c04e847108de 0x2ae17e86648147 0x32a058c56f13d1 0xc9442540b5892e))))) (q (q (q (q (w 0x192420b83cd0902 0xa0437689a90bde 0x1df402d820d11a2 0x16e08f82fb0212) (w 0x1d2205fc2fd11e5 0x17b43fe86f90c36 0x276419280b9036e 0x2d341a880d30096)) (q (w 0x2d41bf891f0b16 0x16e189805b0462 0x16e02d80ab0169 0x40205ac4970f39) (w 0x261c19285c11312 0x47c05a837f0f2a 0x2ac3ce40b58006 0x16e02d80b5092e))) (q (q (w 0x16c25682fd0495 0x16c1a6891f05f6 0x26c25780be8157 0xbec02d80ab03c6) (w 0x137c275815680b7 0x2ae22b836c8137 0x2d60078adf0ac1 0x3e00780750091)) (q (w 0x1b74189817b039d 0x1e7c4138099018a 0x1fdc3c282510fce 0x1d8c296805b05f6) (w 0x2e617d8ac680eb 0x1ff2016c11f0059 0xedc49d8afd0b4e 0x30a42f6861b0cf2)))) (q (q (q (w 0x17c07183cf10b2 0x2dfc5da405f8142 0x17742b182270a9e 0x2adc2558b970b72) (w 0x28402f85130c9e 0x2e4118802d0ec6 0x31a02fc05b00ea 0xa6c36a86f90022)) (q (w 0x4bc3fd87fd0132 0x194416f80c50fba 0xb408f805f0626 0x204c02d80750172) (w 0x14b403f401180ea 0x3043c1402d8ec6 0xedc479405f8efa 0x1d602d8011005a))) (q (q (w 0x186c2e8822d1451 0x7c2f685ef127a 0x1e5450988410766 0x3040d487dd025e) (w 0xb402f8075095e 0xbec3b181050022 0xca008c2fd00b6 0xc3b186750a5a)) (q (w 0x23202dc2fd0067 0x1cc0c0405f93da 0x1e1c172407386b2 0x131c142882900eb) (w 0xc4c38080a10f9a 0x1e7c04080c50892 0x1d8c296878504a2 0x34402d801105f6)))))) (q (q (q (q (q (w 0x1614425405b85fa 0x1fe29785490b82 0xbec25682fd13f5 0xd415d4099844a) (w 0x6143f685670582 0x153c0ad81f9030e 0x1df41188139168e 0x17bc30d86790ba2)) (q (w 0xab43018bb50bda 0x47c17d83130a5e 0x168c3ca83bb044a 0x1fc3b186010956) (w 0xbec04c82fd076e 0x16c15584dd044a 0x16c433a40358022 0xb402dc2fd14a6))) (q (q (w 0x32a04cc2fd006a 0xbf417d810504d6 0x460088099006a 0x73c35e81330db9) (w 0x1ebc23a87f70772 0x14b43cf88270fce 0xe2c17d813f0066 0xd63b180110002)) (q (w 0xf3c04cc47d0d05 0x2e63f387011052 0x1124296879f0102 0xd40198c610986) (w 0x41c5812b0ec6 0x32019c2fb0022 0xbf4019400d8926 0x1d8c1dd89328067)))) (q (q (q (w 0x186c19540358066 0xbf401a40818c22 0x2fe1dd86aa806b 0xce01a83b70065) (w 0xcc016403580b6 0x26a016c03505fa 0x25fc00f4035895e 0x4bc02dc4af00ce)) (q (w 0xb401988f3006a 0x7f4139409b85f6 0x24f4116809b0102 0x4fc0508a13003e) (w 0x12bc3b180010716 0xb400888f3006a 0x1e5417e82fb0066 0x441db802c8023))) (q (q (w 0xd52012c0250023 0x2d3448f801f0b6a 0xce08d82e6805b 0x4600880ad0fe5) (w 0x92016c3ab0059 0x212008c011076e 0x12a012c29d0142 0x44064403583aa)) (q (w 0x3ec1c28b028103 0x308c02540098012 0x2a0c01a40859506 0x20617f8080806b) (w 0x207a04dc9a30cc1 0x402056c8c70bee 0x30e192837f0006 0xc32063c1bb0ec5))))) (q (q (q (q (w 0x7bc33a40c983de 0x33647487628197 0x1802067c1ef04f1 0x7bc52f40d183de) (w 0x37e58e876281ab 0x2a42070c1ef16f9 0x293c3b140e783de 0x3be0f785b081db)) (q (w 0x3e2078c1ef15c5 0x2cfc3b140f983de 0x4060f78a3a81f7 0x1d8a082cb130ec5) (w 0x25443b141118c62 0x46e0f781a48233 0x27a00dc1ef0035 0x5e43b1409f83de))) (q (q (w 0x47e4d18762823b 0x1d8a021c1ef0085 0x7bc0ab410f821e 0x3a607487628263) (w 0x1d8a099c1ef0331 0x41c5409b8136 0x4de4858afc826b 0x1c6209fc4e7003d)) (q (w 0xec2cf40118022 0xbfc008403b89c6 0x12ac5a384ae8023 0x5260c188c4828b) (w 0x4604083b70021 0x206008801d0e31 0x2020a5c0111651 0x1c74104806980d2)))) (q (q (q (w 0x31b20a6c011003a 0x5320a8c12b0c0a 0xedc023414d97fe 0x27b2034c069029a) (w 0x5c4530801f169a 0x3220a6c4b31362 0x2ffc38741538022 0x216407186ea82af)) (q (w 0x148c02082a10596 0x9a400c8bc917ba 0x106034814d17fe 0x114c08583bf0471) (w 0x1045ff814d82a2 0x1065ee80690022 0x20ac0858523148d 0x2f7403480410ada))) (q (q (w 0xc8c40d4041808e 0x17b400a861b0a56 0x8c402081211376 0x13b200ac2cb01c6) (w 0x27b44d0810707fe 0x23c05080250032 0x9a409282a1002a 0x1a45ee84b30082)) (q (w 0x565ff8bc90296 0x2f74012c0110115 0x17d200acbff002a 0x52083c14104ce) (w 0xb6c3f34015808e 0x1c401641418a5a 0xb616a83190c4e 0xdc0b485b505c9))))))) (q (q (q (q (q (q (w 0xc092802d09d2 0x2ca45e48bdd0772 0x10461d80150022 0x2841cd8018805b) (w 0xde00a8269011e 0x15a42d5853b015d 0x11dc0e585cf0d02 0xac0598a2f08f2)) (q (w 0x6d446686950c4a 0x17ac145828702ba 0x210462b82490bda 0xb416580e3006e) (w 0x2ca40c88c3b05aa 0x162427980111792 0x2f7400a804100d2 0x22a00ac04717fe))) (q (q (w 0x545ee804717fe 0x26c424a40158022 0xb61a780ba8057 0x13fc5138a67003d) (w 0x12cc015837f0b82 0x5946478426806f 0xdfc31083d50a12 0xb43aa40418006)) (q (w 0xa3404940718a22 0x1c45d986e3011f 0x1c600887bb0e4e 0xb6288802d0e81) (w 0x1c643d582010da9 0xac037801f005a 0x5c400f804100e2 0x8c4015801100de)))) (q (q (q (w 0x1a400a83ad0f2a 0x452016c4b30222 0x206c3f68bb3079e 0xc8a020c2310e4e) (w 0x30ca037c859111a 0x8d42cf85a10afa 0x1b4c11a80650da6 0x804315828500de)) (q (w 0x37c38c82310142 0x6401b80410f56 0x9a400883ad005a 0x54259802b09e6) (w 0x1ec2016c79500d2 0xb4299804318ea 0x12cc01580110f2a 0x322c5ff8069002a))) (q (q (w 0xde5ff8652805b 0x8d4058813f0b41 0x315c56a82850daa 0x1eac38c812f0142) (w 0xdc3fe87950fba 0x6424a801117fe 0x5401683ad0066 0xb6645826900d2)) (q (w 0xeec019cbff10cd 0x540168c8b006f 0x2844ee402d8022 0x1ec2020c7110f52) (w 0x2fd4021c533190a 0x541db802c80cb 0xb61668b3a802b 0x1a614680970c55))))) (q (q (q (q (w 0x1c618b88a313d5 0x1c62049c0a1098d 0x4400a802917fe 0x25c0628014812f) (w 0x2dec3018956815f 0x1c9400c849d01ee 0x4dc3458aba8167 0x1c5c1e780b30e4e)) (q (w 0x1c94134801900ae 0x2f7c0cb86e480af 0x1c3c38880570186 0x5401487251252) (w 0x9a405780970022 0x25e192804a80af 0x1c6202bcbff00ad 0x22c00880150052))) (q (q (w 0x15e5ff80570022 0x2be2057c36f1911 0x2ce1b7817d0226 0x15a05dcc951141) (w 0x14b43da40df984a 0x15a089c01100ae 0x14b4413411598a2 0x1cdc5b287e6826f)) (q (w 0x10bc07586dd0b52 0x3ae24e8c89015e 0x1c0403684510b51 0x14b4147826901d6) (w 0x20a405d839480db 0x14b4062801900da 0x15c5a18269051e 0x8c400880150052)))) (q (q (q (w 0x4dc089811501be 0x2bc059406d80ae 0x2bc1dc8c18815f 0x175c0f8886c815f) (w 0x2ce16a862f0c2e 0x1f9c05dc4ab01dd 0x2cc33f85510a9e 0x14b40578829140e)) (q (w 0xa3c08a80df0462 0x5401480571686 0x44c03681350022 0x1eaa036c057026e) (w 0x1b41db80af8022 0x158c01682ba81bf 0x19dc435854f03f2 0x18fc312860f0c32))) (q (q (w 0x3e425587fb0462 0x15c036879501be 0x10bc45087fc805b 0x244a075c28f08aa) (w 0x18ac05984130cfe 0x3ac00c87fd1142 0x8c400a8269051e 0x1e5401687fb00ae)) (q (w 0xb603683b701be 0xb0416681330d31 0xa8c0fa81f9062a 0x20f423387dd0462) (w 0x51433f862f0bae 0x12ac3d584670fba 0x1e5409a805701f2 0x54008806d005a)))))) (q (q (q (q (q (w 0x2ec3ee40df84d2 0x2cc33f8bd90a9e 0x4d414787fd0aca 0x1e5406f87ab0462) (w 0x1fec008802d00ae 0x278a016c06d076e 0x54008802917fe 0x1f400d4057805a)) (q (w 0x6e25780230016 0xccc0bb84f10261 0x12428a83e90486 0x12bc296807901de) (w 0x4401489e30036 0x15c25780f90047 0x15e1348015005a 0x278c134802317fd))) (q (q (w 0x4400a8029005a 0x5dc12182528047 0x49c26f83e701a2 0x2ffc257806700b6) (w 0x16e008802913c6 0x186415d81f904d9 0x24f4312822d0c1e 0x1ff417382d51576)) (q (w 0x12bc057828f0f2a 0x4401489e317fe 0x15c00a802d0046 0x1904423406d8ff6) (w 0x7c1b2834b031e 0x25ec06a80a506f6 0x16c09383e7009a 0x6c03680c100ce)))) (q (q (q (w 0xa44f1805717fe 0x9a400a84af0022 0x21c4577401b805a 0x126257893d0092) (w 0x1b60958a250251 0x3c03680490089 0x4ac25782e7127a 0x2ac008802913c6)) (q (w 0xb4011801b0002 0x29a007c269002a 0x1344bd80d508d2 0x19c02d812707ce) (w 0x15c5ff800f0182 0x12bc00d812b0002 0x44014802d13c6 0x1152007c01504d2))) (q (q (w 0x8cc00c401b888e 0xa611a89308047 0xfd2016c00f1362 0xec2d0404980c6) (w 0x14642dc403b846a 0x1362bd82f10052 0x15e00a837f0109 0x3ec082802d0549)) (q (w 0x23c36a8015001e 0x8c400887ab025e 0x6c00a402d8f2a 0x4bc04786d5001e) (w 0x1e5411880110f56 0x1f7401684ab0046 0x1e5438c823100ae 0x9a400880c909e6))))) (q (q (q (q (w 0x1e407886608037 0x112a004c0090a5a 0x139426984d1034e 0x3c02f80148047) (w 0x6c6288bfe805b 0x144c3af81d28037 0x3c00d805789ba 0x28d4157401b802a)) (q (w 0x4247800d0076 0x39432d400d809a 0x26c42bd8029025a 0x16e4d88022809b) (w 0x16c152852d0209 0x6c00a800f009a 0x30fa026c7f70022 0x2ffa006c59d001a))) (q (q (w 0x54007800d0012 0x134008801b0002 0x2601e87188003 0x1f741e7852d17fe) (w 0x8c402684ab0002 0x4d427987950fee 0x5400780570036 0x1fe41d384d88003)) (q (w 0x138c03b400d897a 0x15ec63e859b0037 0x360858023001a 0x39c49c80fb070d) (w 0x3428c84990732 0x77c00d80d0801b 0x6e0068175020a 0x31f449c85190215)))) (q (q (q (w 0x15e44cd801e8047 0x42c26b898b034e 0xa4079404d89ca 0x8c24c80770216) (w 0x134000402996b2 0x401f8015001e 0x54007801b0052 0x6e000801104d2)) (q (w 0x25bc014c57905c9 0x178c00780010036 0xb5415d40018002 0x1fc00081248037) (w 0xfe00a8001001e 0x12c48f84cb10a9 0xfc1bf85c11506 0xfe00a800f0002))) (q (q (w 0x1362c2816f08d5 0xfc1bd83af0069 0x10740d64035802a 0x30e4080863512ee) (w 0x146c1e08549009a 0xcdc1bd803502d6 0x540078011007e 0x8cc3f640358002)) (q (w 0x1bc3ee403f8e4e 0x1eac01f8719009b 0x8c4134801909e6 0x38c38c40578956) (w 0x12ac004405b9646 0xf3c02d81b50a02 0x2ffc11884f30fba 0x6401a83730f2a))))))))) (q (q (q (q (q (q (q (w 0x175c00d400984d2 0x51401e867f0e22 0x2ffc01f87dd079e 0x12ac0da87950462) (w 0x6400484ff0a0a 0x13cc13480110b06 0x149c01a8015001e 0x15c0e140098002)) (q (w 0x3c00a801100be 0x243ca8379066e 0xcc5ff8001006a 0x260048011075e) (w 0x20a43f382db0e41 0x2200dc52d0f6a 0xa9c035400998a2 0xce11a8a49152a))) (q (q (w 0x1ff43d580690da9 0x14bc3ca80190066 0x413480110b46 0xfe00a800f0012) (w 0xfc29780330089 0x3c00a80110012 0x16bc01c869a8013 0x1ff438c82d50142)) (q (w 0x11d405787950fde 0x160c5ff804b0032 0x141428e8a830a16 0x54279826906fe) (w 0x240638001001e 0x132016c02d0067 0x1c6413480190462 0x2bc01980010ffa)))) (q (q (q (w 0x31445ff802d0f2a 0x19dc5a387dc805b 0x2bc3fe8a2f0c4a 0x81400c84ab0f2a) (w 0x145c63585a3078e 0x3c134802d00fe 0xb60048001002a 0x284097814918b5)) (q (w 0x31c09a810f0e32 0x1ff416a8bff0f2a 0x405787950462 0xce01a802d0012) (w 0x152462586631655 0x156417383bb03ca 0x440198c5118d6 0x240008015001e))) (q (q (w 0x1bba004c02d0256 0x2eac07b8563111e 0x3c142828d0d9a 0x222016c0110f1a) (w 0x22cc090841b01ba 0x5c02886250bd6 0x4c2d984330636 0x3dc35586cd042e)) (q (w 0x28401680830942 0x1e5c39883b1098a 0x43d280110f1a 0x640438793079e) (w 0x5400780090cde 0x4e3cf815704d2 0x11dc23c807302a9 0xf3c0a780ff007a))))) (q (q (q (q (w 0x1eec3d487110082 0x131427980110f5a 0x21c33780190002 0x9a400a800f0012) (w 0x13c12e40178462 0x203c41487ed0e4e 0x42c484f30ea6 0x540078009010e)) (q (w 0x1bda016c013002e 0x1bc04986d301ee 0x3dc04c86e48067 0xcc38b86c7079e) (w 0x6400b802d00d2 0x3c00480870cde 0x4c1188269002a 0x5e612801397fe))) (q (q (w 0x21c00080110035 0x5c00980150012 0x41c29680b88037 0x4c00b82310036) (w 0x21c33780190002 0x9a400a800f0012 0x1c0409e86bc8003 0x2ffc083852d0772)) (q (w 0x440008025005e 0x241db800f0012 0x1114066801e8003 0x2d3c05a800b068e) (w 0x494076811f0222 0x20a2004c4af1432 0x22005c1410a5a 0x5400782c318a2)))) (q (q (q (w 0x302004c00104d2 0x12bc1618009024a 0x41348015001e 0x284c2b781bc8013) (w 0x2426e8021108e 0x540078001095e 0x263e5800184d2 0x3e00080110e09)) (q (w 0x236a009c76f0119 0x24008800717fe 0x12b400940078002 0x19e431280488027) (w 0x184430782cf05a2 0x5611889eb00e2 0x1f4c02783af0d75 0x236c2c485a50fae))) (q (q (w 0x3c62780070026 0x14a43a388010012 0xec36d40178002 0x541428017051a) (w 0x131429488010e8e 0x4c00c85890b4a 0x240078c4f000e 0x5600088db04d2)) (q (w 0x1d200bcbff0fee 0x18400180d9050a 0x12b408f88db002a 0x5c0008009000e) (w 0x5345c8401597fe 0x2ffc00888db003a 0x26a00ac001002a 0x1b6a00bc00300b2)))))) (q (q (q (q (q (w 0x5c294813b01ee 0x24c037817f0fa6 0x7400982010032 0x24256826911b6) (w 0x313c11880150326 0x2ffc00880010e0a 0x440458b908013 0x40048bff0027)) (q (w 0x179a004c0010196 0x9a446380ad04ae 0x313a00ac0090002 0x45c840178002) (w 0x7e1ed82e48037 0x113c085839f02d9 0x542b684b10122 0x6c0048001000e))) (q (q (w 0xa1405882e4802b 0x8600880f70152 0x18ec3218433016d 0x1f4c459809d0146) (w 0x315c31280db00a6 0x1aec1468b8b1076 0x23bc294807b0db6 0x11ba016c19305aa)) (q (w 0x50c41d80d3003e 0xee420a802d0dba 0x840c982d50762 0x1f2c3378019004e) (w 0x5400388db04d2 0x2400b801b001e 0xaa405440178002 0x640138021002e)))) (q (q (q (w 0x4446d87cb0cde 0x3c00d800904d2 0x2ffc0038001002a 0x400980010196) (w 0x1e00080cb17fe 0x2ffc0404009876e 0x1da2007c007076e 0x1c1db800f0002)) (q (w 0xec0b88458801f 0x27c28f8a39034e 0x1374269811b01c2 0x2c041428ba68027) (w 0x134c03581830af6 0x137401884ad01f6 0x5e0008334802b 0x13bc30a8c790da5))) (q (q (w 0x5c400c8795002a 0x10840d18b350a3e 0x10bc1b18285054e 0x15ec1318633174e) (w 0x134408c833f00d6 0x413484ad0026 0x1c00784dd0062 0x1e5413481608027)) (q (w 0x13740098a1b0002 0x240078007002e 0x1c000810c8027 0x14945aa81ec802b) (w 0x474464840d164a 0x1064069842f0c66 0x18542ea864b13b2 0x2c2c0c180a10272))))) (q (q (q (q (w 0x137425684d1067e 0x168c00c87950e32 0x4c00a800f0a92 0x5e1348001000e) (w 0x1b1414282351491 0x1a438c809300e2 0xacc3ca82310ffa 0x4c00883ad002e)) (q (w 0x1c00785a30032 0x5e0578269002a 0x6e0b481631615 0xbdc15881751801) (w 0x4c003826901fa 0x440ac800f002a 0x229c5e08718803f 0xc5c31285eb0c32))) (q (q (w 0xa1400f82b30f2a 0x101c1fd8ba71172 0x24bc2b78403089a 0x2bc00b83ad05ce) (w 0x442d183bb0032 0x1c007801304d2 0xda007cbff002a 0x1da400780070022)) (q (w 0x1e04000c0090002 0x3a408b400797ae 0x263b282a718fa 0x2f5c007c0010ef9) (w 0x240148b508027 0xec43b98bdf00ee 0x44386801d0212 0x30c060877b079e)))) (q (q (q (w 0x1c062831303ae 0x51a004c0010026 0x5cc23e86571112 0x1dec08480090f16) (w 0x1c34061801d0182 0x1bb43b980110eea 0x1c062831303ae 0x2d7c5ff80010026)) (q (w 0x40028bd70002 0x165eb800f076e 0x57c0024007808e 0x7438c8011003a) (w 0x14b400240098022 0x3c18480088027 0x1429683f0802b 0x241848001002a))) (q (q (w 0x560a980048013 0x40a00bc0130f3d 0x1fda00cc0150022 0x2da4141401d8026) (w 0xa7c59b818d146e 0x91c1c188f5001a 0x8c00980950cc2 0xec400a8c3500ee)) (q (w 0x3600e8009000e 0x5461a837f012d 0x2c5a1401f8012 0x140068019002e) (w 0x7c060801d003e 0x72003c01d000e 0x2462003c007004a 0x9d417588c10346))))))) (q (q (q (q (w 0x15b454c86f511c2 0x1400380ca8017 0xac5fa8004800f 0x10c00484b3000e) (w 0x1400880ef017a 0x360028b790966 0x16fa00bc52f0929 0x12f429085590ebe)) (q (w 0x5c2568b0b13ca 0x13740918a310346 0x1402a80be8033 0x6403f8768803b) (w 0x540038005001a 0x1200fc0110012 0x30bc02e402181ae 0x643ca87ab0042))) (q (q (w 0x540038005001a 0x3600f80110012 0x7429881c70fc9 0x2400b80068033) (w 0x12c44e782e6802f 0x240088123002e 0x15dc0044017800e 0x19405e401d800e)) (q (w 0x5c0028011003a 0x2de40024017801a 0xcb40674017802e 0x157c2b782e6803b) (w 0xc00d823f07ce 0xfec4ea4003986a 0x48c0058a1b06ce 0x4400c85a309ba)))) (q (q (w 0x3400e80150006 0x1c0048017000a 0xe00383b70e32 0xc00380111019) (w 0x321a001c003004a 0x600180010026 0xe0018309001d 0x600183b70001)) (q (w 0xc14000400398be 0x161db8af08003 0xc29680f50f9d 0xc02a8004800f) (w 0x40038b27000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  intro h7 h48 h55 h59 h61 h95 h97 h103 h104
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4143,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u95 Z1166 95),(R u98 Z2152 98),Z3521⟩,⟨Z459,(R u95 Z1384 95),(R Z2355 u48 48),Z3849⟩,⟨Z665,(R u127 (R u95 Z1592 95) 127),(R (R Z2748 u119 119) u125 125),Z3957⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1893 103),Z3013,Z4044⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4160,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1215,Z2205,Z3596⟩,⟨Z531,Z1430,Z2375,Z3896⟩,⟨(R (R Z747 u31 31) u47 47),(R u95 Z1638 95),Z2794,Z3977⟩,⟨(R u18 Z982 18),(R u104 (R u98 Z1944 98) 104),(R (R Z3122 u123 123) u128 128),Z4062⟩⟩,⟨⟨(R u65 Z227 65),Z1280,Z2256,Z3671⟩,⟨Z588,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3916⟩,⟨Z807,(R Z1769 u39 39),(R u104 Z2897 104),(R Z4000 u48 48)⟩,⟨Z1064,(R u104 Z2053 104),Z3317,(R Z4085 u48 48)⟩⟩,⟨⟨(R Z400 u71 71),(R u82 Z1331 82),(R (R Z2300 u47 47) u61 61),Z3765⟩,⟨Z633,Z1529,Z2680,Z3938⟩,⟨(R u18 (R u1 Z840 1) 18),(R u104 (R u98 Z1826 98) 104),(R (R Z2964 u123 123) u125 125),Z4024⟩,⟨(R u82 Z1109 82),Z2102,Z3439,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4148,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1190,(R u98 Z2160 98),Z3547⟩,⟨Z492,Z1398,Z2359,Z3860⟩,⟨Z671,(R u127 (R u95 Z1598 95) 127),(R (R Z2752 u119 119) u125 125),Z3962⟩,⟨Z940,Z1905,Z3071,Z4048⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4164,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1229,(R Z2220 u123 123),Z3616⟩,⟨Z545,Z1437,(R (R Z2484 u111 111) u128 128),Z3901⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2808 55) 63),Z3981⟩,⟨(R u82 Z1000 82),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R (R Z3198 u61 61) u64 64),Z4069⟩⟩,⟨⟨Z262,Z1287,Z2261,Z3719⟩,⟨Z612,(R u95 Z1485 95),(R u55 Z2606 55),Z3922⟩,⟨Z814,Z1781,Z2912,Z4008⟩,⟨Z1076,(R u104 Z2057 104),Z3324,Z4114⟩⟩,⟨⟨(R u1 Z414 1),Z1341,Z2320,Z3774⟩,⟨Z646,Z1536,Z2691,Z3942⟩,⟨(R u82 (R u65 Z866 65) 82),(R u104 (R u98 Z1837 98) 104),Z2989,Z4029⟩,⟨(R u82 Z1119 82),(R Z2112 u97 97),Z3458,Z4130⟩⟩⟩,⟨⟨⟨⟨Z88,Z4152,Z88,Z88⟩,Z1197,Z2170,Z3574⟩,⟨Z513,Z1403,Z2364,Z3868⟩,⟨Z700,Z1617,Z2776,Z3966⟩,⟨Z961,(R u34 Z1922 34),(R (R Z3093 u59 59) u64 64),Z4054⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1248,Z2231,Z3620⟩,⟨Z551,Z1441,(R Z2537 u97 97),Z3907⟩,⟨Z780,(R u98 Z1735 98),(R u63 (R u55 Z2821 55) 63),Z3985⟩,⟨(R u82 Z1011 82),(R u104 (R u103 Z2042 103) 104),Z3221,Z4073⟩⟩,⟨⟨(R u7 Z302 7),(R u18 Z1305 18),Z2267,Z3735⟩,⟨Z617,Z1502,(R (R Z2641 u119 119) u123 123),Z3929⟩,⟨Z821,(R u103 Z1791 103),(R (R Z2935 u59 59) u61 61),Z4013⟩,⟨(R u18 Z1083 18),Z2083,Z3333,Z4118⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1366 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3821⟩,⟨Z653,Z1545,Z2699,Z3946⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),Z2995,Z4033⟩,⟨Z1130,Z2117,Z3465,(R Z4134 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4156,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1205,(R (R Z2195 u47 47) u59 59),Z3589⟩,⟨Z524,Z1413,Z2369,Z3876⟩,⟨Z720,(R (R Z1630 u31 31) u64 64),Z2787,(R Z3972 u48 48)⟩,⟨Z967,(R u98 Z1936 98),Z3112,Z4058⟩⟩,⟨⟨(R u1 Z211 1),Z1268,Z2252,Z3644⟩,⟨Z559,Z1447,(R u34 (R u18 Z2560 18) 34),Z3912⟩,⟨Z788,(R u98 Z1740 98),(R u55 Z2860 55),Z3995⟩,⟨Z1046,(R u104 (R u103 Z2046 103) 104),(R (R Z3225 u125 125) u128 128),Z4077⟩⟩,⟨⟨(R u7 Z317 7),(R u82 Z1323 82),Z2271,Z3745⟩,⟨Z628,Z1510,(R (R Z2646 u119 119) u123 123),Z3934⟩,⟨Z828,(R u34 Z1801 34),Z2958,Z4018⟩,⟨(R u18 Z1094 18),Z2094,Z3341,Z4122⟩⟩,⟨⟨(R u65 Z449 65),(R u95 Z1372 95),Z2337,Z3835⟩,⟨Z658,(R u127 (R u95 Z1583 95) 127),(R u55 Z2712 55),(R Z3952 u48 48)⟩,⟨(R u82 Z909 82),(R u103 Z1881 103),Z3003,Z4039⟩,⟨(R u55 Z1142 55),(R u34 Z2137 34),Z3491,(R Z4138 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4144,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1178 u71 71) u119 119),(R u98 Z2154 98),Z3524⟩,⟨(R Z484 u2 2),(R Z1391 u123 123),Z2356,Z3854⟩,⟨Z667,(R u127 (R u95 Z1594 95) 127),(R Z2749 u119 119),Z3958⟩,⟨Z917,(R u103 Z1894 103),Z3015,Z4045⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4161,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1223,Z2211,Z3613⟩,⟨Z539,Z1432,Z2377,Z3897⟩,⟨(R u95 Z753 95),Z1643,Z2802,Z3978⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R Z3123 u128 128),Z4063⟩⟩,⟨⟨(R u65 Z237 65),Z1282,Z2257,Z3706⟩,⟨Z590,(R u95 Z1474 95),(R u98 (R u82 Z2587 82) 98),Z3917⟩,⟨Z810,(R u103 Z1777 103),(R u104 Z2901 104),Z4004⟩,⟨Z1065,(R u104 Z2054 104),Z3318,Z4091⟩⟩,⟨⟨Z406,(R u82 Z1332 82),(R (R Z2302 u47 47) u61 61),Z3769⟩,⟨Z634,Z1532,Z2681,Z3939⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),Z2965,(R Z4025 u48 48)⟩,⟨(R u82 Z1113 82),Z2103,Z3445,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4149,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1191,(R u98 Z2161 98),Z3559⟩,⟨Z498,Z1399,Z2361,Z3861⟩,⟨Z690,(R u127 (R u95 Z1599 95) 127),Z2753,Z3963⟩,⟨Z950,(R u34 Z1910 34),Z3085,Z4049⟩⟩,⟨⟨⟨Z172,Z4165,Z172,Z172⟩,Z1234,(R (R Z2221 u111 111) u123 123),Z3617⟩,⟨Z546,Z1438,Z2488,Z3902⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2811 55) 63),Z3982⟩,⟨(R u82 Z1007 82),(R u104 (R u103 Z2039 103) 104),(R (R Z3199 u61 61) u64 64),(R Z4070 u48 48)⟩⟩,⟨⟨Z275,(R u18 Z1290 18),Z2262,Z3722⟩,⟨Z613,(R u95 Z1487 95),Z2623,Z3923⟩,⟨Z816,Z1782,Z2922,Z4009⟩,⟨(R u18 Z1077 18),(R u104 Z2063 104),Z3325,(R Z4115 u48 48)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1362 u31 31),(R (R Z2323 u111 111) u125 125),Z3813⟩,⟨Z648,Z1539,Z2692,Z3943⟩,⟨(R u18 Z890 18),(R u104 (R u98 Z1838 98) 104),Z2991,Z4030⟩,⟨(R u82 Z1120 82),(R Z2114 u97 97),Z3460,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4153,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1199,Z2174,Z3575⟩,⟨Z518,Z1404,Z2365,Z3873⟩,⟨Z716,(R Z1627 u31 31),Z2781,Z3967⟩,⟨Z962,(R u34 Z1924 34),(R (R Z3094 u59 59) u64 64),Z4055⟩⟩,⟨⟨(R u1 Z200 1),Z1256,Z2232,Z3635⟩,⟨Z554,Z1442,(R Z2538 u97 97),Z3908⟩,⟨Z782,(R u98 Z1736 98),(R u63 (R u55 Z2824 55) 63),Z3987⟩,⟨(R u82 Z1012 82),(R u104 (R u103 Z2043 103) 104),Z3222,Z4074⟩⟩,⟨⟨(R u7 Z305 7),(R u18 Z1306 18),Z2268,Z3737⟩,⟨Z618,Z1503,(R (R Z2642 u119 119) u123 123),Z3930⟩,⟨Z822,Z1792,(R (R Z2938 u59 59) u61 61),Z4015⟩,⟨(R u18 Z1087 18),Z2089,Z3335,Z4119⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3823⟩,⟨Z654,Z1546,Z2700,Z3947⟩,⟨(R u82 Z903 82),Z1852,Z2997,Z4034⟩,⟨(R u55 Z1133 55),(R u34 Z2119 34),Z3467,(R Z4135 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4157,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1210,(R (R Z2196 u47 47) u59 59),Z3591⟩,⟨Z525,Z1424,Z2370,Z3879⟩,⟨Z722,(R (R Z1631 u31 31) u64 64),Z2788,Z3974⟩,⟨Z969,(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),Z4059⟩⟩,⟨⟨(R u1 Z212 1),Z1271,Z2253,Z3651⟩,⟨Z560,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3913⟩,⟨Z789,(R u98 Z1742 98),(R u55 Z2863 55),Z3996⟩,⟨Z1053,(R u104 (R u103 Z2047 103) 104),(R (R Z3226 u125 125) u128 128),Z4078⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R u82 Z1325 82),Z2276,Z3746⟩,⟨Z630,Z1513,Z2647,Z3935⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),Z4019⟩,⟨(R u18 Z1095 18),Z2096,Z3352,Z4123⟩⟩,⟨⟨(R u65 Z450 65),(R u95 Z1373 95),Z2338,Z3837⟩,⟨Z659,(R u127 (R u95 Z1586 95) 127),Z2736,Z3954⟩,⟨(R u82 Z910 82),Z1886,Z3004,Z4040⟩,⟨(R u55 (R u7 Z1145 7) 55),(R u98 Z2145 98),Z3493,(R Z4139 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R u98 Z2157 98),Z3525⟩,⟨Z486,Z1394,Z2357,Z3858⟩,⟨Z668,(R u127 (R u95 Z1595 95) 127),(R (R Z2750 u119 119) u125 125),Z3959⟩,⟨Z922,Z1898,Z3016,Z4046⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4162,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1226,(R (R Z2217 u111 111) u123 123),Z3614⟩,⟨Z542,Z1433,Z2380,Z3899⟩,⟨(R u95 Z756 95),(R Z1658 u128 128),Z2804,Z3979⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),Z3177,Z4064⟩⟩,⟨⟨(R u65 Z238 65),Z1283,Z2258,Z3716⟩,⟨Z597,Z1478,Z2594,Z3918⟩,⟨Z812,(R u103 Z1778 103),(R u104 Z2904 104),Z4006⟩,⟨Z1069,(R u104 Z2055 104),Z3319,Z4093⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1334 82),Z2307,Z3771⟩,⟨Z639,Z1533,Z2682,Z3940⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z2966,Z4027⟩,⟨(R u82 Z1114 82),Z2106,Z3452,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4150,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1192,(R u98 Z2163 98),Z3560⟩,⟨(R Z510 u66 66),Z1400,Z2362,Z3864⟩,⟨Z694,(R u95 Z1600 95),Z2755,Z3964⟩,⟨Z952,(R u34 Z1911 34),Z3087,Z4050⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4166,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1235,(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨Z547,Z1439,Z2511,Z3903⟩,⟨Z778,(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2815 55) 63),Z3983⟩,⟨(R u82 Z1009 82),(R u104 (R u103 Z2040 103) 104),(R (R Z3200 u61 61) u64 64),Z4071⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1293 18),Z2265,Z3724⟩,⟨Z614,Z1500,Z2630,Z3924⟩,⟨Z818,(R u103 Z1789 103),(R (R Z2933 u59 59) u61 61),Z4010⟩,⟨(R u18 Z1081 18),Z2064,Z3327,Z4116⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),(R Z2324 u111 111),Z3816⟩,⟨Z650,Z1541,Z2696,Z3944⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2992,Z4031⟩,⟨(R u82 Z1121 82),(R Z2115 u97 97),Z3462,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4154,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1200,(R (R Z2191 u47 47) u59 59),Z3578⟩,⟨Z519,Z1407,Z2367,Z3874⟩,⟨Z718,(R (R Z1628 u31 31) u64 64),Z2782,Z3970⟩,⟨Z963,(R Z1929 u40 40),(R (R Z3096 u59 59) u64 64),(R Z4056 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1260,Z2233,Z3639⟩,⟨Z556,Z1443,(R Z2539 u97 97),(R Z3909 u48 48)⟩,⟨Z783,(R u98 Z1737 98),(R u55 (R Z2829 u39 39) 55),Z3988⟩,⟨Z1023,(R u104 (R u103 Z2044 103) 104),Z3223,Z4075⟩⟩,⟨⟨(R u7 Z308 7),(R u82 Z1316 82),Z2269,Z3739⟩,⟨Z621,Z1504,(R Z2643 u119 119),(R Z3931 u48 48)⟩,⟨Z824,(R Z1796 u97 97),Z2947,Z4016⟩,⟨(R u18 Z1088 18),Z2091,Z3337,Z4120⟩⟩,⟨⟨(R u65 Z446 65),(R u95 Z1368 95),Z2329,Z3829⟩,⟨Z656,Z1547,(R u55 Z2703 55),Z3950⟩,⟨(R u82 Z906 82),(R Z1875 u39 39),Z2998,Z4035⟩,⟨(R u55 Z1136 55),(R u34 Z2125 34),Z3488,(R Z4136 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4158,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1211,Z2198,Z3593⟩,⟨Z529,Z1427,Z2371,Z3881⟩,⟨Z723,(R u95 Z1634 95),Z2789,Z3975⟩,⟨(R u18 Z974 18),(R u104 (R u98 Z1942 98) 104),(R (R Z3119 u123 123) u128 128),Z4060⟩⟩,⟨⟨(R u1 Z213 1),Z1274,Z2254,Z3666⟩,⟨Z562,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨Z791,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2866 55),Z3998⟩,⟨Z1058,(R u104 Z2051 104),(R (R Z3227 u125 125) u128 128),Z4081⟩⟩,⟨⟨Z353,(R u82 Z1328 82),(R (R Z2297 u47 47) u61 61),Z3756⟩,⟨Z631,Z1514,Z2678,Z3936⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125),Z4020⟩,⟨(R u82 Z1103 82),Z2097,Z3385,(R Z4124 u48 48)⟩⟩,⟨⟨(R u65 Z452 65),(R u95 Z1378 95),Z2339,Z3840⟩,⟨Z663,(R u127 (R u95 Z1588 95) 127),Z2745,Z3955⟩,⟨(R u82 Z912 82),Z1888,Z3007,(R Z4041 u48 48)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R u98 Z2148 98),Z3496,(R Z4140 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1184,(R u98 Z2158 98),Z3546⟩,⟨Z489,Z1395,Z2358,Z3859⟩,⟨Z670,(R u127 (R u95 Z1597 95) 127),(R Z2751 u125 125),Z3960⟩,⟨Z934,(R Z1903 u97 97),Z3017,Z4047⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1228,(R (R Z2219 u111 111) u123 123),Z3615⟩,⟨Z543,Z1436,Z2381,Z3900⟩,⟨(R u95 Z762 95),(R u34 (R u1 Z1663 1) 34),Z2805,Z3980⟩,⟨(R u82 Z998 82),(R u104 (R u103 Z1985 103) 104),Z3196,Z4068⟩⟩,⟨⟨(R u65 Z239 65),Z1286,Z2259,Z3718⟩,⟨Z607,(R u95 Z1484 95),Z2597,Z3919⟩,⟨Z813,Z1780,(R (R Z2907 u119 119) u128 128),Z4007⟩,⟨Z1070,(R u104 Z2056 104),Z3321,Z4095⟩⟩,⟨⟨(R u1 Z411 1),Z1337,Z2309,Z3773⟩,⟨Z645,Z1535,Z2690,Z3941⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 (R u98 Z1836 98) 104),Z2972,Z4028⟩,⟨(R u82 Z1115 82),Z2109,Z3456,Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4151,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1196,Z2166,Z3572⟩,⟨Z512,Z1401,Z2363,Z3866⟩,⟨Z695,Z1606,Z2767,Z3965⟩,⟨Z953,(R u34 Z1912 34),(R (R Z3092 u59 59) u64 64),Z4051⟩⟩,⟨⟨⟨Z194,Z4167,Z194,Z194⟩,Z1236,Z2223,Z3619⟩,⟨Z548,Z1440,Z2525,Z3904⟩,⟨Z779,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2817 55) 63),Z3984⟩,⟨(R u82 Z1010 82),(R u104 (R u103 Z2041 103) 104),(R (R Z3201 u61 61) u64 64),Z4072⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1303 18),Z2266,Z3733⟩,⟨Z616,Z1501,Z2636,Z3925⟩,⟨Z819,(R u103 Z1790 103),(R (R Z2934 u59 59) u61 61),Z4012⟩,⟨(R u18 Z1082 18),Z2076,Z3328,Z4117⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3817⟩,⟨Z651,Z1542,Z2697,Z3945⟩,⟨(R u82 Z901 82),(R u98 Z1840 98),Z2994,Z4032⟩,⟨Z1129,(R Z2116 u97 97),Z3463,(R Z4133 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4155,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1202,(R (R Z2193 u47 47) u59 59),Z3579⟩,⟨Z522,Z1412,Z2368,Z3875⟩,⟨Z719,(R (R Z1629 u31 31) u64 64),Z2783,Z3971⟩,⟨Z964,(R u104 (R u98 Z1932 98) 104),Z3111,Z4057⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1265,Z2250,Z3641⟩,⟨Z558,Z1445,(R u34 (R u18 Z2551 18) 34),Z3911⟩,⟨Z785,(R u98 Z1739 98),Z2859,Z3991⟩,⟨Z1038,(R u104 (R u103 Z2045 103) 104),(R (R Z3224 u125 125) u128 128),Z4076⟩⟩,⟨⟨(R u7 Z314 7),(R u82 Z1319 82),Z2270,Z3741⟩,⟨Z622,Z1509,(R (R Z2645 u119 119) u123 123),Z3933⟩,⟨Z827,Z1799,Z2948,Z4017⟩,⟨(R u18 Z1089 18),Z2093,Z3339,Z4121⟩⟩,⟨⟨(R u65 Z447 65),Z1370,Z2335,Z3833⟩,⟨Z657,Z1548,(R u55 Z2704 55),Z3951⟩,⟨(R u82 Z907 82),(R u103 Z1880 103),Z3001,Z4036⟩,⟨(R u55 (R u7 Z1139 7) 55),(R u34 Z2128 34),Z3489,(R Z4137 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4159,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1212,Z2200,Z3595⟩,⟨Z530,Z1429,Z2374,Z3895⟩,⟨Z724,(R u95 Z1635 95),Z2793,Z3976⟩,⟨(R u18 Z981 18),(R u104 (R u98 Z1943 98) 104),(R (R Z3120 u123 123) u128 128),Z4061⟩⟩,⟨⟨(R u65 Z225 65),Z1277,Z2255,Z3670⟩,⟨Z564,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3915⟩,⟨Z794,Z1746,(R (R Z2885 u40 40) u64 64),(R Z3999 u48 48)⟩,⟨Z1059,(R u104 Z2052 104),(R Z3229 u128 128),Z4083⟩⟩,⟨⟨(R u104 Z399 104),(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3763⟩,⟨Z632,Z1516,Z2679,Z3937⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1815 34),(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨(R u82 Z1107 82),Z2100,Z3417,Z4125⟩⟩,⟨⟨Z455,(R u95 Z1379 95),(R Z2351 u48 48),Z3841⟩,⟨Z664,(R u127 (R u95 Z1589 95) 127),(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨(R u82 Z914 82),(R u103 Z1892 103),Z3010,Z4043⟩,⟨(R u95 Z1157 95),(R u98 Z2151 98),Z3505,Z4142⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
