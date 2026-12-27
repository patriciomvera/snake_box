import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 16107044965) (lf 548875) (lf 548875)) (lf 15637881001) (lf 53331750412305) (lf 3326245)) (node (lf 1204243) (lf 32439284424723) (lf 66526963769431) (lf 3359079)) (node (lf 101715094446217) (lf 9150449853405433594024) (lf 127558852591782) (lf 105563585773596)) (node (lf 88521357598865) (lf 98530627489893313900199942) (lf 133605831098546) (lf 117659958689846))) (node (node (node (lf 13355901063) (lf 136355683172466) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 132506252353737) (lf 3424567)) (node (lf 14161436819) (lf 3557187605) (lf 119311441666201) (lf 3375481)) (node (lf 87421711769739) (lf 68723839311931) (lf 132506789159081) (lf 117658348077086)) (node (lf 319523) (lf 5973352521) (lf 136905574121688) (lf 131953878499386))) (node (node (lf 11476770955) (lf 11879702695) (lf 14430134419) (lf 3293509)) (node (lf 30238650327059) (lf 1396146674501730326) (lf 1843357) (lf 100065222246416)) (node (lf 10537312397) (lf 1581243) (lf 68727060930667) (lf 548899)) (node (lf 1482925) (lf 129206509478091) (lf 3162371) (lf 15033172035))) (node (node (lf 5301854219) (lf 97318524493969) (lf 1761367) (lf 3473751)) (node (lf 6715326495144419672198) (lf 66524279136281) (lf 128658297348258) (lf 105563317338136)) (node (lf 53328528793625) (lf 12953526449) (lf 132507057660081) (lf 105564793733166)) (node (lf 127005338427527) (lf 1941709) (lf 3522841) (lf 13825441870)))) (node (node (node (node (lf 1335431) (lf 128658296356966) (lf 1335431) (lf 1335431)) (lf 58827026571307) (lf 123709085573325) (lf 3309867)) (node (lf 5570224147) (lf 102816485367955) (lf 66526963769429) (lf 3539303)) (node (lf 7969822190145161576596) (lf 3959840811) (lf 62129454243913) (lf 128653330300956)) (node (lf 88521223381137) (lf 127008023060679) (lf 112434676543674628493180980) (lf 131953610063926))) (node (node (lf 84122371432583) (lf 11879686315) (lf 8855446076609906966728) (lf 3277117)) (node (lf 99516071190675) (lf 7852236853) (lf 136903762026649) (lf 3506553)) (node (lf 12550643867) (lf 35738221912093) (lf 1117024664621220008) (lf 128653464518686)) (node (lf 1368227) (lf 15638012103) (lf 136904768684216) (lf 12885450816))) (node (node (lf 909820593553113227) (lf 62125695688749) (lf 5973385299) (lf 3244363)) (node (lf 47832446984199) (lf 12416639143) (lf 15101173917) (lf 113259361976336)) (node (lf 2214846487) (lf 1532087) (lf 132507057873069) (lf 14362632278)) (node (lf 56628003282983) (lf 129206509461643) (lf 3285391) (lf 16107044931))) (node (node (lf 5301985287) (lf 132504104607917) (lf 1540278906820018198) (lf 3375457)) (node (lf 48930482233367) (lf 136901614297269) (lf 893029) (lf 123155503644696)) (node (lf 18143888220177) (lf 614467) (lf 132506722107568) (lf 123156980039726)) (node (lf 8486322021408760414342) (lf 1504246261309063238) (lf 3522845) (lf 128657222615126)))) (node (node (node (node (lf 89070240874630) (lf 15436054630) (lf 89070240874630) (lf 89070240874630)) (lf 102815948431499) (lf 132505178595529) (lf 3506479)) (node (lf 10134659219) (lf 133602945163411) (lf 66526963769369) (lf 3375473)) (node (lf 1269787) (lf 12550824091) (lf 108807751488355205353373736) (lf 10603487262)) (node (lf 123705863938193) (lf 118211393151111) (lf 136355885498580) (lf 105565599039546))) (node (node (lf 110511187435657) (lf 15906250925) (lf 47834460741651) (lf 3440961)) (node (lf 954862087519248530) (lf 12685090997) (lf 136903761928345) (lf 3391869)) (node (lf 12550627475) (lf 106115557187765) (lf 130307900334283) (lf 10604216350)) (node (lf 434217) (lf 14027399305) (lf 942187) (lf 126456722931776))) (node (node (lf 95118293049483) (lf 62126769446959) (lf 14564368595) (lf 3457359)) (node (lf 100615985504407) (lf 1515577) (lf 193520556769312) (lf 131951059927056)) (node (lf 87971601793174) (lf 1499295) (lf 131957301805228) (lf 16107044899)) (node (lf 56628540137479) (lf 7315497035) (lf 3449251) (lf 117661569302606))) (node (node (lf 5436088337) (lf 132503030800529) (lf 118761685926038) (lf 3490145)) (node (lf 84122774184073) (lf 106115288703129) (lf 1612345848116297798) (lf 133051108442136)) (node (lf 53328528777233) (lf 696397) (lf 7718199347) (lf 131953073193006)) (node (lf 7046832169) (lf 13960339658) (lf 3473695) (lf 14362312790)))) (node (node (node (node (lf 319495) (lf 15704490090) (lf 319495) (lf 319495)) (lf 129204361715851) (lf 132505178595473) (lf 3309875)) (node (lf 12013723795) (lf 8929061901273685835922) (lf 123709622509769) (lf 3506545)) (node (lf 32437673615379) (lf 1548349) (lf 136904835915977) (lf 102265185058846)) (node (lf 123708011454617) (lf 1035941177416278150) (lf 1693419988130267192) (lf 123157785346106))) (node (node (lf 106507) (lf 1433647) (lf 118211795902611) (lf 3547567)) (node (lf 30238650343447) (lf 9002857885867424759956) (lf 14161633435) (lf 85771570872336)) (node (lf 10478020867438799962132) (lf 103916399599773) (lf 129758144315562) (lf 12482723875)) (node (lf 1417379) (lf 8560262142083443769480) (lf 8389566525) (lf 136352327729216))) (node (node (lf 3154370577) (lf 62126769446929) (lf 1777877) (lf 3293523)) (node (lf 118208171532435) (lf 35737953558569) (lf 123709555343520) (lf 86871619387416)) (node (lf 35736342749213) (lf 1441187618913452080) (lf 1657386792527921200) (lf 1015843)) (node (lf 127005338443943) (lf 15906480331) (lf 3178761) (lf 128656685744206))) (node (node (lf 936845489248239752) (lf 8855234388183685070992) (lf 53332287348821) (lf 3228003)) (node (lf 101715094462601) (lf 136902151184553) (lf 128108608643271) (lf 10940022812)) (node (lf 53330676293657) (lf 1745101) (lf 134156727894226) (lf 102266795671606)) (node (lf 15637749927) (lf 53331750412365) (lf 3195173) (lf 133055940280416))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279077) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749897) (lf 62127843434513) (lf 3211559)) (node (lf 1812111379) (lf 63225878470707) (lf 53332287348761) (lf 3424615)) (node (lf 119309428007061) (lf 1531963) (lf 127008761233574) (lf 113260167282716)) (node (lf 123705863954585) (lf 118211393167559) (lf 2007157) (lf 123157516910646))) (node (node (node (lf 13356032135) (lf 16241361010) (lf 13356032135) (lf 13356032135)) (lf 4094009387) (lf 123709085524113) (lf 3473719)) (node (lf 7748434236364146507923) (lf 7852171315) (lf 136903762043033) (lf 3424633)) (node (lf 10671595675) (lf 68723570860061) (lf 136904835670185) (lf 123155906297886)) (node (lf 352291) (lf 7047159881) (lf 136905574121656) (lf 133053390143546))) (node (node (lf 11476885643) (lf 96768768688294) (lf 133605092909203) (lf 3342661)) (node (lf 47832446984211) (lf 1396146124410372118) (lf 1745053) (lf 102264245534736)) (node (lf 12684861589) (lf 1581239) (lf 68727060930637) (lf 13825064995)) (node (lf 98967590600866) (lf 15772262603) (lf 3187075) (lf 827459))) (node (node (lf 5301985291) (lf 132503030849705) (lf 1540279456911474758) (lf 3490135)) (node (lf 7896026202252887867526) (lf 35737953542169) (lf 133056343859362) (lf 10201096216)) (node (lf 35736342749201) (lf 12953460897) (lf 132506990739664) (lf 11677491246)) (node (lf 127005875298439) (lf 1679501) (lf 3162395) (lf 123159664394326)))) (node (node (node (node (lf 1204363) (lf 131956831289446) (lf 1204363) (lf 1204363)) (lf 58827026554891) (lf 132505178595533) (lf 3359023)) (node (lf 3422773267) (lf 133603213615283) (lf 53332287332377) (lf 3211625)) (node (lf 7969822186296669536392) (lf 3959840795) (lf 62129454243881) (lf 131951865233436)) (node (lf 106113677893785) (lf 118210990497927) (lf 136905641320661) (lf 133053121708086))) (node (node (lf 110510650499207) (lf 12684992683) (lf 8265082710607389065360) (lf 3350935)) (node (lf 99516339658901) (lf 93091568025198314593337364) (lf 136904298930377) (lf 3539321)) (node (lf 10671579283) (lf 68723839311917) (lf 1925227) (lf 131951999451166)) (node (lf 1400995) (lf 13490512009) (lf 1024115) (lf 113262583201856))) (node (node (lf 1155085) (lf 35737416622121) (lf 7852433491) (lf 3342667)) (node (lf 87421443301523) (lf 12416639127) (lf 123159531061404) (lf 117657408552976)) (node (lf 2080595991) (lf 1532079) (lf 130307900154029) (lf 15033720928)) (node (lf 56628540153895) (lf 15772246155) (lf 3293443) (lf 16241279043))) (node (node (lf 5301985311) (lf 132503030833297) (lf 119311441748167) (lf 3408225)) (node (lf 84626873552489231146975240) (lf 106115288719513) (lf 958565) (lf 126454038577176)) (node (lf 35736342732825) (lf 680003) (lf 1990771) (lf 11677769774)) (node (lf 1384489) (lf 114912858300615) (lf 3359007) (lf 131955757547606)))) (node (node (node (node (lf 1105927) (lf 131957099724906) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 114912858284177) (lf 3522863)) (node (lf 12013707411) (lf 133603213598867) (lf 123709622509781) (lf 3441009)) (node (lf 17044376608787) (lf 12550758555) (lf 136905372803303) (lf 10940039198)) (node (lf 123708011454621) (lf 127007486173319) (lf 136355885252788) (lf 12482797626))) (node (node (lf 110512261243017) (lf 15906349229) (lf 12470512450370236071954) (lf 3473729)) (node (lf 1237015) (lf 12416622741) (lf 9150593986187843240136) (lf 3416479)) (node (lf 12550627467) (lf 106115557187757) (lf 130307900137643) (lf 11677319203)) (node (lf 434221) (lf 15638143177) (lf 942139) (lf 128655746220096))) (node (node (lf 112710479093899) (lf 62125695688721) (lf 1745107) (lf 3490127)) (node (lf 118208171548823) (lf 35737953558581) (lf 193520556703776) (lf 133050571571216)) (node (lf 1318945) (lf 1433759) (lf 1974385) (lf 16107462768)) (node (lf 88858040197222780681601030) (lf 5436448781) (lf 3482023) (lf 123159127523406))) (node (node (lf 114910844559501) (lf 132504104607889) (lf 118761685827734) (lf 3514795)) (node (lf 101715094462613) (lf 136902151184565) (lf 1612345848116297766) (lf 136349643374616)) (node (lf 53330676293661) (lf 11953940565911115726914) (lf 134706483716307) (lf 133052584837166)) (node (lf 11879653543) (lf 13960339654) (lf 3490079) (lf 126458870415456)))) (node (node (node (node (lf 11208302727) (lf 133057014022256) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 132506252353741) (lf 3326259)) (node (lf 14161207443) (lf 1482805) (lf 136904298930391) (lf 3539313)) (node (lf 32437673615371) (lf 35738222026805) (lf 136904835915945) (lf 105563719991326)) (node (lf 123708011454609) (lf 1035945575462789254) (lf 1693419988130136120) (lf 12483076154))) (node (node (lf 221195) (lf 3288719399) (lf 16309199059) (lf 3178821)) (node (lf 47830836387863) (lf 1499191) (lf 14094516378) (lf 86871082516496)) (node (lf 10478020867438799962124) (lf 106115557138589) (lf 1062978719843958954) (lf 12483584058)) (node (lf 1482915) (lf 1663051) (lf 8389500989) (lf 12885917760))) (node (node (lf 5301854225) (lf 106114751783085) (lf 16443449557) (lf 3342675)) (node (lf 118208171532423) (lf 35737953558553) (lf 1859683) (lf 95667712540696)) (node (lf 53328528793629) (lf 1441187618913452064) (lf 1657386792527724592) (lf 1335420)) (node (lf 127005875314855) (lf 1712333) (lf 3293449) (lf 131955220676686))) (node (node (lf 936845490254913676) (lf 1466419) (lf 66526426882133) (lf 3260771)) (node (lf 119307280507017) (lf 136902151184537) (lf 127008828350631) (lf 95667980976156)) (node (lf 53330676293649) (lf 14228750536) (lf 134156727894194) (lf 105565330604086)) (node (lf 12416589993) (lf 62127843434573) (lf 3227941) (lf 136354475212896))))) (node (node (node (node (node (lf 1138823) (lf 16643981413) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 62128917192777) (lf 3227943)) (node (lf 5570207763) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3457383)) (node (lf 6789122479188201341064) (lf 4094124083) (lf 1908841) (lf 117658213859356)) (node (lf 123705863954577) (lf 127007486189767) (lf 68727597867093) (lf 126456051843126))) (node (node (node (lf 891803995751907463) (lf 16644014200) (lf 891803995751907463) (lf 891803995751907463)) (lf 7315234859) (lf 132505178546321) (lf 3506487)) (node (lf 46732801187861) (lf 4094107701) (lf 136904298930389) (lf 3449251)) (node (lf 10537361555) (lf 35738221977629) (lf 1080992019110232232) (lf 10604027934)) (node (lf 417827) (lf 14027399367) (lf 136905573990584) (lf 136351925076026))) (node (node (lf 13624369291) (lf 1450033) (lf 16309182611) (lf 3211591)) (node (lf 30238650327047) (lf 12416639155) (lf 1679517) (lf 105562780467216)) (node (lf 6936696433977169445004) (lf 1581231) (lf 68727060930605) (lf 13825761358)) (node (lf 1368103) (lf 15772278987) (lf 3195139) (lf 15435874371))) (node (node (lf 3154370567) (lf 132503030849681) (lf 1540279456911474710) (lf 3539287)) (node (lf 7896026205551422750854) (lf 66524816023605) (lf 827491) (lf 113259898847256)) (node (lf 53328528793617) (lf 869298094524989600) (lf 132506990739632) (lf 113261375242286)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 3244315) (lf 14362124374)))) (node (node (node (node (lf 1335435) (lf 133056342933606) (lf 1335435) (lf 1335435)) (lf 90068884532266470469812234) (lf 114912858316945) (lf 3440943)) (node (lf 5570256915) (lf 133602810945683) (lf 66526963769417) (lf 3342697)) (node (lf 7969822190145161576584) (lf 12685107371) (lf 108807456308923179341512744) (lf 133051376877596)) (node (lf 123705863938201) (lf 127007083520135) (lf 136905641320629) (lf 136351656640566))) (node (node (lf 110511187370119) (lf 15906218155) (lf 8855446076609772716176) (lf 3375425)) (node (lf 117108525703317) (lf 12416622771) (lf 123709622395033) (lf 3187075)) (node (lf 10671579275) (lf 68723839311901) (lf 7315742763) (lf 133051511095326)) (node (lf 1466531) (lf 14564335817) (lf 1024107) (lf 117660629778496))) (node (node (lf 86321394720907) (lf 62125695688745) (lf 7852466261) (lf 3359055)) (node (lf 118207768879251) (lf 12282388631) (lf 1843297) (lf 123154966773776)) (node (lf 1288047087694594070) (lf 1532063) (lf 132507057627309) (lf 15704342563)) (node (lf 56628540203047) (lf 1053955576194228362) (lf 3326211) (lf 16643981379))) (node (node (lf 9961448981879765155846) (lf 106114751733905) (lf 118211661586583) (lf 3440993)) (node (lf 84628054252200188107210772) (lf 136901614297257) (lf 1892455) (lf 128653061865496)) (node (lf 53328528777241) (lf 811075) (lf 7852679219) (lf 126455514972206)) (node (lf 3288670247) (lf 114363102478534) (lf 3408159) (lf 133055269191766)))) (node (node (node (node (lf 73735) (lf 133056611369066) (lf 73735) (lf 73735)) (lf 129204227498123) (lf 132506252353743) (lf 3162419)) (node (lf 14161191059) (lf 6863008549520194945170) (lf 136903762043093) (lf 3457393)) (node (lf 17044376608779) (lf 102816351084699) (lf 132506789404873) (lf 95668115193886)) (node (lf 106113677861009) (lf 127008023044231) (lf 2039929) (lf 113262180548666))) (node (node (lf 900812294115631238) (lf 15906218125) (lf 14430150867) (lf 3506497)) (node (lf 17044108140563) (lf 16443187381) (lf 1728715) (lf 3383707)) (node (lf 6862900449933387776138) (lf 106115557187741) (lf 129758144512202) (lf 11678277678)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 876603) (lf 131954281152576))) (node (node (lf 95118293082253) (lf 62126769446957) (lf 16443416787) (lf 3162451)) (node (lf 118207768879239) (lf 31339772813337) (lf 1585320401054597152) (lf 9664692240)) (node (lf 18144022470681) (lf 864793395251757214) (lf 62129722695761) (lf 16241279011)) (node (lf 88859811084653856798556166) (lf 14027432139) (lf 3514795) (lf 13825253454))) (node (node (lf 792721505079361672) (lf 7084346957107568115856) (lf 118211594469526) (lf 3539297)) (node (lf 119307280507029) (lf 136901614280857) (lf 1612345848116068390) (lf 10201563160)) (node (lf 35736342700049) (lf 1679561) (lf 134706483716275) (lf 136351119769646)) (node (lf 12416524455) (lf 13893189830) (lf 3522847) (lf 128657893703776)))) (node (node (node (node (lf 13355786375) (lf 136355548954736) (lf 13355786375) (lf 13355786375)) (lf 6862972516324592599178) (lf 123709085556881) (lf 3424565)) (node (lf 12013756563) (lf 3825639475) (lf 123709622509721) (lf 3277173)) (node (lf 10404224881745549475850) (lf 35738222026797) (lf 136905372803273) (lf 10603749406)) (node (lf 7084274890716363292816) (lf 1646665) (lf 1693419987324829752) (lf 126456320278586))) (node (node (lf 352267) (lf 1360113478899417126) (lf 133604958691475) (lf 3227973)) (node (lf 30238247673863) (lf 1396146674501828646) (lf 1843413) (lf 10939924496)) (node (lf 86322065875085) (lf 106115557073053) (lf 129207784521898) (lf 12885426211)) (node (lf 1417385) (lf 12175328511995280900106) (lf 68727329366077) (lf 13825065027))) (node (node (lf 5301985297) (lf 132503030849709) (lf 2007253) (lf 3359063)) (node (lf 118209782210711) (lf 66524816023607) (lf 106994141370980030466244642) (lf 100065759117336)) (node (lf 18144022437905) (lf 1441187618913386528) (lf 1657386792259289136) (lf 100067235512366)) (node (lf 127004935774343) (lf 15906513101) (lf 3293455) (lf 133054732320846))) (node (node (lf 936845490254913672) (lf 32439284441139) (lf 48934106603545) (lf 3309923)) (node (lf 119309428007063) (lf 136901614182553) (lf 127558852821190) (lf 100066027552796)) (node (lf 88521357631641) (lf 1630279) (lf 134156727763122) (lf 12214362166)) (node (lf 11879653513) (lf 53331750412361) (lf 3260709) (lf 15033401440))))) (node (node (node (node (node (lf 1204359) (lf 1015909) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 62128917192721) (lf 3162411)) (node (lf 3422740499) (lf 133602945179827) (lf 66526426882073) (lf 3506535)) (node (lf 7969714099905612644488) (lf 4094124059) (lf 66528037642343) (lf 123155772080156)) (node (lf 123708011454623) (lf 113812943986823) (lf 68727597867061) (lf 128655075131446))) (node (node (lf 9740205152083120300038) (lf 4094042157) (lf 132506252353681) (lf 3522871)) (node (lf 86321931657363) (lf 4094074901) (lf 123709622493337) (lf 3473785)) (node (lf 10537361547) (lf 68723839311925) (lf 1117020816129196200) (lf 126454441230366)) (node (lf 811043) (lf 14564270279) (lf 1121530463204868280) (lf 12483264570))) (node (node (lf 13624500363) (lf 35737416622125) (lf 1089988771796639890) (lf 3162443)) (node (lf 47832447049751) (lf 101717107957911) (lf 15101239453) (lf 9664225296)) (node (lf 1302559) (lf 1581215) (lf 132507057873101) (lf 14362001443)) (node (lf 30239724216359) (lf 13893197963) (lf 3227907) (lf 15704342595))) (node (node (lf 5301854215) (lf 106114751766673) (lf 1540279456911376406) (lf 3318163)) (node (lf 1253401) (lf 66524816023577) (lf 860261) (lf 117657945423896)) (node (lf 53330676293663) (lf 581699) (lf 132506990543024) (lf 117659421818926)) (node (lf 8486285992611741450374) (lf 1695823) (lf 3391773) (lf 126458199326806)))) (node (node (node (node (lf 1335443) (lf 136354877866086) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 123709085573321) (lf 3457327)) (node (lf 5570453523) (lf 133603213631667) (lf 53332287234073) (lf 3285391)) (node (lf 7969822190145161560200) (lf 12550824107) (lf 108807751456828358694338600) (lf 10469998620)) (node (lf 106113677893777) (lf 127008023109831) (lf 134706483601589) (lf 12214829110))) (node (node (lf 92919001391241) (lf 12685025453) (lf 1728595) (lf 3408193)) (node (lf 954862087250813074) (lf 16443154611) (lf 136904298930329) (lf 3219847)) (node (lf 12550660251) (lf 95509714816837451367415836) (lf 7181459499) (lf 136350046027806)) (node (lf 1859747) (lf 15638077641) (lf 1024059) (lf 123158187999296))) (node (node (lf 95117487743115) (lf 35737416622097) (lf 5973385237) (lf 3440975)) (node (lf 87421443301511) (lf 828762948696850582) (lf 193520556769360) (lf 128652524994576)) (node (lf 10671579287) (lf 1499311) (lf 130307833036972) (lf 15704809578)) (node (lf 56628003266567) (lf 1679437) (lf 3350935) (lf 1015875))) (node (node (lf 1187857) (lf 132504104607913) (lf 118761685926086) (lf 3473761)) (node (lf 84628054252200188107210760) (lf 136901614297241) (lf 57731273252903) (lf 131951596797976)) (node (lf 35736342732817) (lf 696393) (lf 64329148424243) (lf 128654538260526)) (node (lf 3288670217) (lf 114363102478534) (lf 3440927) (lf 136353804124246)))) (node (node (node (node (lf 188423) (lf 136355146301546) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 123709085573265) (lf 3277107)) (node (lf 10403111059) (lf 8929043885775664726162) (lf 119311441764505) (lf 3482023)) (node (lf 32437673631771) (lf 846779546229620890) (lf 132506789404841) (lf 100066161770526)) (node (lf 123705863905425) (lf 963883583378350214) (lf 1693419988130267224) (lf 117660227125306))) (node (node (lf 900812294652502150) (lf 8707709976289488486540) (lf 133605092925651) (lf 3522881)) (node (lf 30238247673875) (lf 16443220149) (lf 1728667) (lf 83572547584016)) (node (lf 1286173) (lf 103916399665309) (lf 129758144512170) (lf 12215148598)) (node (lf 1384611) (lf 15638012041) (lf 8389566573) (lf 133053792796736))) (node (node (lf 112710479126669) (lf 62126769446953) (lf 14295916693) (lf 3277139)) (node (lf 118209782161559) (lf 66524279136309) (lf 15101206689) (lf 85772107743256)) (node (lf 18144022470673) (lf 1581121) (lf 1657386792527921232) (lf 16643981347)) (node (lf 96218610196615) (lf 1679563) (lf 3547567) (lf 126457662455886))) (node (node (lf 936836693155217544) (lf 8855301943827497320616) (lf 1777753) (lf 3162467)) (node (lf 101715631349911) (lf 106115288604825) (lf 1612345298024710182) (lf 86871887822876)) (node (lf 53328528744465) (lf 1745097) (lf 133605898215603) (lf 11677958190)) (node (lf 11342766217) (lf 1712209) (lf 3178789) (lf 131956428636256)))) (node (node (node (node (lf 11208417415) (lf 16107143280) (lf 11208417415) (lf 11208417415)) (lf 8633859947400709554314) (lf 132505178579089) (lf 3359031)) (node (lf 14161240211) (lf 4094074931) (lf 136903762043081) (lf 3252619)) (node (lf 87421711769747) (lf 35738222026781) (lf 136905372803241) (lf 113260301500446)) (node (lf 8265006124671624773784) (lf 7047028807) (lf 136905641238745) (lf 128655343566906))) (node (node (lf 614411) (lf 11879702699) (lf 16309215443) (lf 3260741)) (node (lf 47832447000599) (lf 1396146674501828630) (lf 1843405) (lf 95667175669776)) (node (lf 103914386137229) (lf 864795044787683500) (lf 1941613) (lf 12886237248)) (node (lf 1482921) (lf 13893214411) (lf 1711436585663037500) (lf 14362001475))) (node (node (lf 3154370571) (lf 106114751783081) (lf 1745045) (lf 3424599)) (node (lf 118209782145159) (lf 66524279136297) (lf 133606435250403) (lf 102264782405656)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 132507057856689) (lf 102266258800686)) (node (lf 127005875364007) (lf 14027432077) (lf 3424537) (lf 136353267253326))) (node (node (lf 7674638256168252833928) (lf 30240126951443) (lf 53332287348809) (lf 3342691)) (node (lf 119307817394325) (lf 7084382990303170461848) (lf 127558852821158) (lf 102265050841116)) (node (lf 88521357631633) (lf 56630687948871) (lf 1099011914909499570) (lf 113261912113206)) (node (lf 15637815465) (lf 62128917192783) (lf 3309861) (lf 15704342629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d82413c43f08dd 0x1b12414c25304b2 0x20a641486bf04a2 0x13ca415c3ff07d1) (w 0xdea416c1a1034e 0xfdc1f8482f875a 0xfd41d283f09063 0x20d6414855c9067)) (q (w 0x18b441bc6b50d01 0x17ae35a85ea9073 0x1fea41dc14d0c5a 0x18b241ec7f30a0e) (w 0x10341f8483f8d6a 0x16642e986a69083 0x175c31b46a78d0a 0x1a8a421c35f0c6f))) (q (q (w 0x211e31888458d4a 0x1a9434948498b32 0x137c27e484b8d46 0x213e250837a909b) (w 0x19b2428c6b50c15 0x1354351c6a30d4a 0x135242ac59b10a7 0x141c2cb485782ce)) (q (w 0x21662f586688b2f 0x1a8242dc6b50d41 0x165c278885d906e 0x101c35d485f8a0e) (w 0x199c2ff48618e56 0x218e1b981b50c82 0x182a432c5d30d09 0x216c30f460b907e)))) (q (q (q (w 0x216e0fc8528907f 0x20ba433c39107e9 0x21ae1f9886987aa 0xdea436c6b50d21) (w 0x17d2437c40d0826 0x73411e45f58bae 0x21ce1fb83f290e3 0xfca43ac25106bd)) (q (w 0xdf4231487786fa 0x1c5410b871890f3 0x21f606a847290f7 0x20d2435c86b07e9) (w 0x58c36648358a0e 0xa4c008487f82ce 0x1ab430a4881835a 0x220e16e82bc8c2b))) (q (q (w 0x11ca442c2b50b25 0x1a02443c3a5075a 0xdea340c55710da 0x21b61d283990816) (w 0x16a2444c2ad0529 0x12b426c488b8946 0xd1c1a28714911b 0x22463a48010911f)) (q (w 0x18d4449c6730ce1 0xd7444bc4d3112b 0x194634b86509133 0x194a44dc42109b1) (w 0x174431046538ce6 0x188642c84d28ba3 0x4244ec75b0021 0x1d2c008473f8e7e))))) (q (q (q (q (w 0x1cee39d80108e97 0xfb244fc40f06f5 0x12fc44f48a1871e 0x213e24b884e913f) (w 0x183a451c89506b9 0x1ad430f460f8ba6 0x229641f82c08c3f 0xb04453c61f0c59)) (q (w 0x22ae2ea86249153 0x197a456c5f30582 0x22be2f7865f8d4a 0x1ad432e48b188ce) (w 0x17ba459c6a10cbb 0x25c07248b58ba2 0x1cde39b8010916f 0x1fba2ebc5d70c25))) (q (q (w 0x184e3d6878105ba 0x1e0c3c084810f19 0x22ee32e86689173 0x17ca358c6b30d61) (w 0xb743fd45d58baa 0x185a2f9c7830f5e 0x17262fe82850b92 0xdca3a4c7490385)) (q (w 0x1d6c0e148bd8c76 0x6d42e786008eb7 0x180626f85368b9f 0x19a4326c6b50c99) (w 0x2044289881e8d6b 0x23061c183f2917f 0x230e3f585130fcd 0x193a462c8650cc1)))) (q (q (q (w 0xa3c38c48c78d4a 0x1cc42d585af0e5a 0xc8418f870e9193 0x1bec19687769197) (w 0x1c241968818919b 0x234628384f4919f 0x42469c7350021 0x21b42b447458e8a)) (q (w 0x125c21c847090db 0x79e0d481e68873 0x23560f981f90ad1 0x235e1d683b30ad1) (w 0x1dd246cc5d30d29 0xee246dc7670902 0x14e246ec4110a2a 0x154246fc22b0466))) (q (q (w 0xe4c1f948e187ba 0x2396127835e91c7 0xc02473c42f0975 0xdea180c1bd0382) (w 0x8041dc48e9886a 0x36c06c801091d7 0x23be35685c091db 0x23c60da80030bee)) (q (w 0x1662105c2090416 0x12442cd48f38a0a 0x205c16e87b291eb 0x170c2e0800291ef) (w 0x170e1d2839a8b83 0x167247cc12b0e95 0xfc241fc2c1107e 0x132a2e1c3f50b86)))))) (q (q (q (q (q (w 0xb7437948fb88a6 0xb743b048fd85b6 0xefc1fa48ff8eba 0x240e208837a9203) (w 0x23d2482c4db0a69 0x73427b48f585c2 0x138e0d784e2920f 0xfd2484c5d30c45)) (q (w 0xb741af490b878a 0x1a542e98632921b 0x1a5616e871a8ba7 0x243e09884410975) (w 0xd6c488c8a7057d 0x245602c86cc9227 0x242434249178e46 0x246613680749213))) (q (q (w 0x195248dc2450ad1 0x160c2cd46558d5a 0x191e3568646923b 0x12ea48fc4bd113d) (w 0x93c3684921878a 0x8e412889238ee2 0x248e4148922924b 0xfca493c2e10f71)) (q (w 0xe0c2394929870a 0x12ea496c4991257 0x1a94341492f887e 0x24ce1c783f49263) (w 0x1c0249ac4bf06f5 0x22942cc43238646 0x24de22c837a914b 0x24e61ed888708e2)))) (q (q (q (w 0x149a49dc38307d9 0x24f62b1856703fe 0x124e249849906f5 0xdea49fc39108e9) (w 0xe9c1bd49418956 0x251625e89349287 0xb02022c04507e1 0x14924a3c4f51212)) (q (w 0x25262d085a50402 0x18ea4a5c5d1057d 0x23be1b9800311de 0x253613e828111e1) (w 0x5124a7c2b70b25 0x11c24a8c051067a 0x6dc008495388a6 0x2556210837a836f))) (q (q (w 0x15ea4abc3af06f5 0xf6c26c495989b6 0x1d7416d86da92b7 0x228e45184d092bb) (w 0x11c24afc6730d31 0x213c43e4961887e 0x10ec22e857890fb 0x25961e283ec92c7)) (q (w 0x16924b3c48309a1 0x11c24b4c5a10402 0xd7a4b5c475074e 0x164360496d914e) (w 0x6d24b8c75d12df 0xa8c2b685c98b92 0x25d642c84d092e7 0x5324bbc3d70975))))) (q (q (q (q (w 0x13ec27149798176 0x25ee26f857889f7 0x153a4bec32d06b5 0x9bc2b2497f87c2) (w 0x260e35a84ce9303 0x261600e83ab006d 0x13524c3c5130ad1 0xdea4c4c4671176)) (q (w 0x2502253c4ad094e 0x106c4aa4941894a 0x158c118897e8837 0x216426a49558ad2) (w 0x262e08b814c92ff 0x141c24888530b39 0x1adc0ab86d690a7 0x19c64af8670931b))) (q (q (w 0x101628484050aad 0x14262d5843f0ee5 0x257e26a86b507d1 0xafa455c8ab0cc5) (w 0x25fc0a6498f916a 0x22c6458814c92ff 0x145c27f4991818e 0xff61fe84d49327)) (q (w 0x1b6a4cac15b0df5 0x190c1b9499782c2 0x266601481048c87 0x44409489950299) (w 0x15440ee8992932b 0x35c36d41dd8386 0x266e44485a49327 0xfc24cec88f0ec1)))) (q (q (q (w 0x1a04278499f882a 0x1d84190875e8d03 0x198e33986629343 0x1362339c21b1101) (w 0x16c38a49a3832e 0x1d7a4d3c6bf134b 0xf2400849a98b5e 0x11bc23883990132)) (q (w 0x26b61a687149357 0x26be33a863712f9 0x11c2313c6390c4d 0x26824d8c46f0042) (w 0x26ce38a888f069a 0x26861a483431341 0x15f43bb83111351 0x258a4dac4bb08ba))) (q (q (w 0x133a4dac9b50a62 0x11ba4dbc5570ce2 0x16a24dcc9b10732 0xf841bd49bb85da) (w 0x5324dac9b5137b 0x10ec4de49bf818e 0x65c36d49b5936a 0x19dc356863a9383)) (q (w 0x10ec1bd463b86e6 0x271628384f09387 0x271e336865f08c9 0x16a24e4c2c50b49) (w 0x272e28d84ff03ea 0x13fa4e6c2c50af5 0xdca4e7c51b03b6 0x8c1cb463d8c7a))))))) (q (q (q (q (q (q (w 0x274e27e89d189fe 0x140a4eac3930a05 0x168242dc4fd10b6 0xf241f849d78a26) (w 0xb840cc86da93b3 0x1c524edc75d11fe 0x23b40668997932e 0x2672476c7350022)) (q (w 0x14e24eec16502f6 0x25f43b049df8776 0x14e418989a893c3 0x26d44bb83c30eee) (w 0xf041f849e386f6 0x279e1a489a893cb 0x133a4f4c4db09e1 0x27ae23388bb9176))) (q (q (w 0x1b6a320c64106e5 0xabc2c949ed85ce 0xd6a4f7c5790b02 0xd6a4f8c2e702d6) (w 0x102c1f849f391fe 0x26724fbc3c113eb 0x26e24cec16102f2 0x1ad426949f98936)) (q (w 0x1d8413986be8d6b 0x16924fdc16702ca 0x4cc25d49fd8952 0x26ac008899b13ff) (w 0x26c42d280990596 0x266a165c49508e2 0xc3c04e84591392 0x1d7a4cdc5390976)))) (q (q (q (w 0xafc2d780c7135a 0x1d7434286970c46 0x141416882c509e2 0x9ec22c85a10b4a) (w 0x266c1e2876506fe 0x1db439a82cb0ece 0x12ec18a89a88597 0xb2c3bb43158a72)) (q (w 0x15e426d857d136a 0x20aa165c9e30b16 0x141427846859306 0x266e06382be8d2f) (w 0x278a4d4c45d13c5 0x16dc42f49ab88b2 0x1dc428383ff0d02 0x260c1f449c98eda))) (q (q (w 0xeec4e4893d07ee 0x1db43ba837f062a 0x12f43b488db0ece 0xd440e08294862b) (w 0x10c04e8135043a 0x130c29c84bb061e 0xc543bb4983878a 0x26ac4c187651372)) (q (w 0xb2c4f189b50e6a 0x26a42bc84db0afa 0xc564d784d08597 0x1cd63b689c50ee1) (w 0x1d8447f82e71325 0x20ac46386829307 0x1d72341c7710e6a 0xffc34248c7818e))))) (q (q (q (q (w 0xeec1e2876506fe 0xdfc41546858976 0x26a61c7846e9327 0x26ae16584df12c5) (w 0x26ac4d7c3c306f5 0x26d416584df0a6a 0x26ae28985628597 0x13824e4c2db06bd)) (q (w 0x6a40f244e1835e 0xa5e0d6829683cb 0x87a10ec1ab0439 0x6a40f4421f8356) (w 0xa660d6829883d3 0x222214ac1ad0529 0xd5c4914889835a 0x253e22e894e9247))) (q (q (w 0x1622286c4e70a19 0xda41de458989d6 0x8360d1820c877b 0x1442287c4e70a1d) (w 0x694142451189ce 0x74e0d081d2850b 0x752219c36b0865 0xd9c1c041d58342)) (q (w 0x13760d384dc8703 0x237221cc0cd0871 0x13ac4b948dd870a 0x82e0d1820a89d7) (w 0xa0eec00903b9 0x173400145cb8b96 0x17162e280028b9b 0x6d2001c5c70005)))) (q (q (q (w 0x17e40da45c78bee 0x17e62fd81b48bef 0x6d22fdc5fd0369 0x187415541b58bfe) (w 0xdce31f83728557 0x177a2f3c6b30bcd 0x1a9415545df8d4a 0x178631c85e08557)) (q (w 0x19da2f4c6390bd1 0x1ab42f145fd8d5a 0x17fe35686068bc7 0x17da2e2c6af0b89) (w 0x1a7c33c45f78d5e 0x181634f86048c0f 0x17e2001c69f0005 0x1a7c31e45f98d3e))) (q (q (w 0x18e6347867a8c3b 0xdca2fdc68f0bf5 0x199c2ed43738d1e 0x177633385dc8bb7) (w 0x172a31ec6670cb1 0x199c32045cb8cce 0x186e315861a8c7f 0x422e6c62b0b99)) (q (w 0x6ec00841a98352 0x6be0d780108377 0x420d5c1ab0021 0x6e400841ad835a) (w 0x18ae38980108373 0x42320c7530021 0x1d3c00846598df2 0x4635e80108ccf)))))) (q (q (q (q (q (w 0x70a004c0090385 0x3c0e1400d801a 0x13941b684dc801f 0x13760d284ea8387) (w 0xb2a275c8c509e1 0x11ec31f46779386 0x78c14a4679890a 0x6f4293856883c7)) (q (w 0x2222293c54f0462 0x240d642c7858e 0xf5c1f8467b801a 0x1a7e18f835a8d1f) (w 0xd7a352c3e10acd 0xd443ae46ad85ce 0x1abe05d80bf0e2a 0x1862359c19b134d))) (q (q (w 0x102434746bd8b96 0x15ec22a85808813 0x1be627c83f288ab 0x158c2b482310a9d) (w 0x1d3e25e837a8e27 0xd723a9c32b0b9d 0x275a462c829119a 0x173433f49738b16)) (q (w 0x21e62178878934f 0x211e1af88470b39 0x159c2b182450a0a 0x3c00488d293c7) (w 0x9ec4ac4a01801a 0x223c1a188c692b3 0x231e2d6876e911f 0x25ca1b1c3630ad1)))) (q (q (q (w 0xdf41f444a5894a 0x281631b835a9407 0xfd4503c37d08d1 0x280e501846e9413) (w 0x14f4505c22d0aa1 0x155a507c535141b 0x61c3594a118a7e 0x17dc345850c830f)) (q (w 0x1ace43b84668a1b 0x11c44d8809711a5 0x284e1be890a90ef 0x15be15f856f0b35) (w 0x218e2a2854310c5 0x283a50ac5ab0eed 0x1ab436d4a0f878a 0x64c0c687611052))) (q (q (w 0x158a356c19102a6 0x34c2384a178a0a 0x286e28a84fc9433 0xe242394a1d8712) (w 0x287626f8a1c943f 0x28861d483a50ac5 0x15a2511c63d0cf9 0x137c4f74a2584e6)) (q (w 0x28a60698150944f 0x1732515c4df0a69 0x28b61f4803f002e 0x1c4c51388791099) (w 0x21e61ba83770a2a 0x118c23380890865 0x28c60918150945f 0x2242198a2d0cb5))))) (q (q (q (q (w 0x2132044c46308ce 0xdca519c9b50a2a 0x10bc32b82cb073a 0x1d8c3b58463145e) (w 0x4944694a358ee6 0x28de1e18534824b 0xcec0064a398a8e 0xfa401f83bc9477)) (q (w 0x36c06a8996947b 0xf0c33b48ed91da 0x28cc28a8a2b132f 0x1dc35f4a3f909a) (w 0x234c20081530082 0xe941c684cf09a2 0x197c4da866d0756 0x12d42318a2b0a7a))) (q (q (w 0xdf426f842f088a 0x24bc09384ca9483 0x291644a84d09487 0xddc1654a4786b6) (w 0xecc2374a49944e 0x292e1658389109a 0xf2c1ba83771485 0x24ba521c43f0596)) (q (w 0x22ec2314a4d824e 0x285650a87729177 0x1542516ca2d0c95 0x14f44da822d06ea) (w 0x28cc527c4df1456 0x292425a8a411456 0x13fa519c8db0ece 0x2852520c5030752)))) (q (q (q (w 0x271c2684a339466 0x1dbc2d68776938f 0x285c2784a339466 0xddc4f784db0a62) (w 0x1ddc2d6876f0596 0x8b4023821e942f 0x118c22585969493 0x193432e88450112)) (q (w 0xffc26786690cda 0x279c3bb4a5186fe 0x278c1fb895e93cf 0x1d8447f871502ce) (w 0x27bc2988341069a 0xeec16583770eea 0x29443b889e706fe 0x236c2b58a330eda))) (q (q (w 0x1d8c39987750ece 0xddc26581290976 0x16b43b782cb06ea 0x16bc3af84cd142a) (w 0x59c26848ff8eee 0xd041a687610e2a 0x16bc3af865f0cda 0x23fc21784630eee)) (q (w 0x1d9c519876d06fe 0x2cc23a48ff91b6 0x18840a6495f86fa 0x278e2d787768c43) (w 0x158a519c3410ec1 0x288423783ad0766 0x132c094892f0a62 0xb2c1ba837713de)))))))) (q (q (q (q (q (q (q (w 0x13343bb85ad0ede 0xb844294a51887e 0x11d425088ed0db6 0xeec341837d08de) (w 0x132c26d8129125e 0xdd41bb876d13de 0x1dbc1658a4b1486 0x1ddc4f385ad0eba)) (q (w 0xffc21f84cd0eea 0x1d7c50a8a510ee2 0x28a341c8ff13c6 0x61c3b04853814e) (w 0xe3446a81e491ff 0x278e26f8a3f1482 0x27c2462c8c50ec1 0x28cc4f3c6fb119a))) (q (q (w 0x1d840b788c493e3 0xd04462c6bf0df6 0x23144f389c0947f 0x21343b649c18ec2) (w 0x294610985509497 0x27c2356c6ad1381 0x2fc23386650c6e 0x130423b84ad0db6)) (q (w 0x1d744a2842109b2 0x196c21949c18692 0x11a403385cd08f6 0x31c08a811308ce) (w 0x17ac32e89ad137e 0x130437d897d0c5a 0x54c3ae87330ec6 0x1da41a4877513b6)))) (q (q (q (w 0xdfc4e088ff0d06 0x10841a489e30eda 0x16b43b787670eea 0x1dcc4a285af0ebe) (w 0x1a0c3b487770b56 0x293c25a8a2691ff 0x1aac31b89e69383 0x11dc256859d0db6)) (q (w 0x23142e9883493b7 0x276a2e9c3f70846 0x174c26c84ad13da 0x13044e0876d0a0e) (w 0x1dc44a283770eea 0x294429a45d38ec2 0x174c3b748358a7a 0x1ddc2d587730b5a))) (q (q (w 0xd0447f86830ed2 0x174e3bb85af0ebe 0x276e1fd85430aad 0x19e451a85850b2d) (w 0x1cd40e1867d13b6 0x27043b6837f0a0e 0x197441b884511b2 0x1ab431686310c66)) (q (w 0x1d9c3ba87630ed6 0x25141bb85ad0ede 0x1da43bb85ab0ee6 0x174c47f87710d06) (w 0x1a0c3b485d3030e 0xe94284846e8b0b 0x1ddc26c89450932 0x1da42c289450932))))) (q (q (q (q (w 0x4cc43b45098d06 0x16bc497875f0ba7 0x1db43168837142e 0xdf41c4898312fa) (w 0x130423784710df6 0x1d843bb8775087e 0x161450a89450932 0x1da428484d702a6)) (q (w 0x145438944d78d06 0xe2439a467986ea 0x27bc23784db06fa 0x20dc1bb8775087e) (w 0x135c3b886ad0c5a 0x28544a284990a12 0x1a0c3b485850eea 0x135c0c3850889af))) (q (q (w 0x26920c3c6830ed2 0x130c1bd44d7869a 0xf845054509898a 0x22f22c2c5350a7a) (w 0x792323ca3d0c8e 0x1a0e27f84fd0046 0x13fc4e585a90592 0xd7c16885a28593)) (q (w 0x1cd62a385348d5b 0xdea47fc51d06f5 0x274a4c1c49f092a 0xdea4d2c4fd074e) (w 0x20ba4e0c4b10952 0x280a417c45907b6 0x28024f1c3bb096a 0xbec2d449e783f6)))) (q (q (q (w 0xc86190835a93db 0x141428e85570ee1 0x58405d898893e3 0x282e2e6864a9407) (w 0x285e17e802f0219 0x1d3a528c22904e9 0x1d723a7c37706f2 0xbb417e86db017e)) (q (w 0x29560a9807694a7 0xe9c4d2846b0595 0x11ba52bc84d09be 0x1a0a52cc2cb0752) (w 0x10fc52c4a5b9396 0x14644cb8a4e94b3 0x293e2228580932f 0x19e2164c4df0591))) (q (q (w 0xc4414a4679875a 0x2976156809d058a 0xdea52fc0b90299 0xb2c4634a6187b6) (w 0x28540c3843f093e 0x219448284f094c7 0x1db41bf84630cc2 0x19dc21783c31456)) (q (w 0x231c482c2cb136a 0x285423b85050766 0x1a12532ca630ece 0x1b6c5018715025e) (w 0x1a1623b82cb0962 0x1d7c342842f1175 0x11dc3b483ff0b5e 0x299452b876d06fe)))))) (q (q (q (q (q (w 0x1d9c1f38a15030e 0x1abc36d468594c6 0x119c21782cb0962 0x15f2357c47708c6) (w 0x133a45dc58d0516 0x5e43564a0388ee 0x1d8450086db0b1a 0x91451282710962)) (q (w 0x15a435f89b50a92 0x280c1fb84010ac6 0x199432f86370cda 0xdfc34287710d5e) (w 0x61c1f38a570eda 0x298c3b38a150ed2 0xf9e3bb88c714ca 0x2802342c34912b9))) (q (q (w 0xdfc52546ad85ea 0x10c451646af86fa 0x197451a8a3d08c6 0x26dc33485430c9a) (w 0x1ccc3b184cf13d6 0x1b2501c3ff0ede 0x177400c817b02ce 0x224c33e84f509a6)) (q (w 0x1a4434c81c3106e 0x191c2a189db0d02 0x1d8c3b58993007e 0x280c23c847f07fe) (w 0x18ec0e1406d86fe 0x24c434884f113b6 0x28ca2eec64f0c9a 0x11fc23c85dd00da)))) (q (q (q (w 0x265c3b6837f1406 0x15ac3b1876b0aa6 0x29643b385050eee 0x1ab42d2406d8ede) (w 0x14e42b986db0426 0x26d451c83c30906 0x147433b89050596 0x29643b385050a3e)) (q (w 0x15cc03687708ae7 0x16bc3af85ad0ede 0x1ad4415406d8eee 0x14c4510877107fe) (w 0x23b449785810776 0x11c443b888106fa 0x290c4d882cb08de 0xef2298c769087e))) (q (q (w 0x5c1b884311416 0x20ac0448463007e 0x27ac334864d0cba 0x1d21dec3ff099e) (w 0xc40c4857380aa 0x1d844148a01119a 0x16a412282fb05fa 0x16842c1858d0b7e)) (q (w 0x19ac46c86b10ab6 0x26b22eec7770cde 0x1774269463b82ce 0xf3c2a1863b0cee) (w 0x11fc1ff876b0c8e 0x1b6c4f6876108f2 0x15ac35783bd0906 0x14c43b387630e66))))) (q (q (q (q (w 0x16b43b785af0ebe 0xf9c3b4806d0eee 0x134a2eec187142a 0x1774328866f0c76) (w 0x120c36d89ed0ec2 0x1ccc3b183ff077a 0x14c43b386af0ad6 0x16b43b785af0ebe)) (q (w 0x1da41f3806d0eee 0x277a1deca15030e 0x28041f485490426 0x27ac3348a530c9a) (w 0x15244f345dd899e 0x1afa31dc5630ad2 0x159413584d789ae 0x1b6c17e8a010a92))) (q (q (w 0x18ec1fb85dd0906 0x1dc42d085a90b1a 0x14c43b386af077a 0x16bc3af85ad0ede) (w 0x1da41f3806d0eee 0x2802036c187142a 0x14ec2bd8213055a 0xfa427883bb09b6)) (q (w 0x28421dec64d106e 0x18b431983bd11b2 0xb441a0876112fa 0x28544a284ab0b4a) (w 0xef60a9818700da 0x13c41dd84db0a75 0xf9e326883707d2 0x23144be819712b9)))) (q (q (q (w 0x1ddc31683410ec2 0x2312298c6fb02a6 0xd0403c869b0c6e 0x14fc118823513e2) (w 0x84c1a4853107ce 0x1ddc1de858d1402 0x136429183b70a0a 0x1db452c876706fe)) (q (w 0xebc26086fb0a32 0x61c50a89450956 0x11f447743bd80da 0x13d401d81130032) (w 0x197441b897908ce 0x25f21f3c0bb0bd6 0x1b6c1f3862d0d0a 0x6140cb87610e2a))) (q (q (w 0xfec20186bf0336 0x13041bf86fb077a 0x296426c876702a6 0x16b42d7876f0ebe) (w 0x141428c83af0eda 0xe7439987630ed6 0x1b450a89450956 0x24ba1dec777030e)) (q (w 0x18b432689e30ba6 0xd040a9876112fa 0x13041d286fb09b2 0x2514255843f104e) (w 0x9fc155453185a2 0x17e40e985cd014a 0x13c427b850b0032 0x192c30386050386))))))) (q (q (q (q (q (q (w 0x151451e86470c92 0x18c435885bf0a86 0x1d84466897d0c5e 0x54c26086fb0682) (w 0x1ccc3b1876b09b2 0x16842c1839d0ad6 0x20dc164876d05a2 0x1abc32683e9007e)) (q (w 0x16bc3af85310ece 0x1b44a284ab0b52 0x1ddc2d6876f030e 0x135a01fca15077a) (w 0x16bc3af803f0846 0xfe3bb806d128a 0x130437d834113c1 0x29616884d902a6))) (q (q (w 0x29421184c1147d 0xef42d4803f0c5a 0x1d7c0c389450956 0xfe03687770b5e) (w 0x70c01d8113134d 0x13d4278814d0032 0x209c238837d0166 0xf9a052c56b087e)) (q (w 0x155405287670d5e 0x17ac41b86b10b7e 0x23344be862d0c5e 0x1bec38a86db0ec2) (w 0x13040c281970336 0x100c26c86bf02a6 0x1db401f83f707f6 0xb442d6876f0592)))) (q (q (q (w 0xef42d085a90b06 0xe7439987630ed6 0x1b450a89450956 0x1c4a01fc777030e) (w 0x16842d4858d0c76 0xfc3b8841b0a3a 0x251425583750e9e 0xfe0c3806d142a)) (q (w 0x1b60e185fd0b8d 0x872052c3c507e1 0x11741bd4187845a 0x9fe1c283ec83a7) (w 0x1342155c3c10e69 0xe0c16543bd8d46 0x135e21e837a87cf 0x21aa298c3f70149))) (q (q (w 0x10fc2bc4495892a 0x150e1eb89368a77 0xddc52181250995 0xb2c43384bb06ea) (w 0x2822092c43f078a 0x31c4ca84bb085e 0xd241a6875d0e2a 0x1d7c09283c50ece)) (q (w 0x19742d685af0ede 0x1d9433a86690bea 0x1da450a8777007e 0x15164ec88d2824b) (w 0x11ba2aac58b0af1 0xe1c2a243e787ce 0x41a2a2c41307e6 0x103433b45bf8196))))) (q (q (q (q (w 0x174e1e2854507e2 0x177622281310975 0x1afc20389dd09a5 0x1d7c1e285dd0ba6) (w 0x1ddc09287710b5e 0xfc3b28769142a 0x2102092c777118e 0xf642b145d38782)) (q (w 0x102c28988a10bf3 0x181e20589028c0b 0x1dbc1e2845907e2 0xfc3b281250b5a) (w 0x1474389464b8eee 0xdea335c37b0822 0xf9e1f3843713ea 0xb22340c4111275))) (q (q (w 0x163431d42c98a26 0x19da31dc5a10b52 0x18ee4f2863b0a3a 0x18ec20584110ced) (w 0x15e231dc03f0eca 0x18ec46346858876 0x1ddc0928a150c96 0x171c04585c08c77)) (q (w 0x18ee31d87748d33 0xb2a351c1fb0ad1 0x12ca165c37b086e 0xb2a259c37506f2) (w 0x2302165c3e70782 0x231c16583e78822 0x149a165c03f0eca 0xb2c3bb452787b2)))) (q (q (q (w 0x29420586768597 0x1c4a33bc03f0eca 0x19dc46345f98bf2 0x149c49e46778eee) (w 0x26cc1a889f28a4f 0x1aca356c7610e2a 0x26841ae46af911e 0x21b406382450eba)) (q (w 0xdf41d4838708ce 0xfcc1bb803f0eca 0x21e435787610d5a 0xfc3b284110eee) (w 0x19a432e86750c6e 0x236c3b3859509a2 0xb2e16586770b2a 0x1ab61f983a90e25))) (q (q (w 0x280438a80a90b7d 0x21b42a489fb04e2 0x1c1f983a91442 0x54c20883770a8a) (w 0x267436d803111ba 0xdd435689dd0d7e 0x192c33b82cb0822 0x1d940928a150ed2)) (q (w 0xfca054c63b007e 0x102c34741258832 0x102e33884d48597 0x16a22a2c3c5118d) (w 0xdea2dfc51b05fa 0xe1c1f9463b87ba 0x19de338855c8c97 0xfc2357c11f02a1)))))) (q (q (q (q (q (w 0x2a43a7889f0a8a 0xfe3bb803f0eca 0x11ba054c38509c5 0x168a2a2c43f0706) (w 0x189c16046b188b6 0xdec1f085628d67 0x1afe26f857a8d6b 0x6a236dc4df10b5)) (q (w 0x1e1a37dc01f0136 0x832389c5ad078a 0x1cda399c5c70bfe 0xcb4451411f823e) (w 0x1d3e173878c8e6b 0x14f23afc05d0eb9 0x48408f476189be 0x1d96035877e823f))) (q (q (w 0x291a3b4c06b0e2d 0xd6a3b5c49105ce 0x171a172c2e5064e 0xdea3b6c2470496) (w 0x1cda3b7c4c9098e 0x1dc6004800f001a 0x116e22d84510af1 0x14f23bac05b0efd)) (q (w 0x137c22d484189c6 0x1c5c1a3877a90b7 0x13ee2b584fa90d7 0x1c5a436c4591269) (w 0x7f44c24877868e 0x211a43cc07700f6 0x13d2423c2510a0e 0x165a42ec59d10ba)))) (q (q (q (w 0x26dc33685b7108a 0x28322cbc507099e 0xdea447ca2b09be 0x216c4d288a18766) (w 0x220452748c189be 0x16342bd48c58e6e 0x11439b48c78516 0xbdc3b848cd812e)) (q (w 0xe141bd48d385e2 0xfa41e8855691b7 0x1a44343865307f6 0x5c437b43d1906e) (w 0x23761ee89d887f7 0x140c28281c5107d 0x22a41af48ed89fa 0x12ec2298a609153))) (q (q (w 0x240e157829491df 0xe62482c5810af2 0xe6623a8471074e 0x160249ac43f0b01) (w 0xabe21f8579055e 0x160249dc22311e1 0x24f621f82af052a 0x22a24aec977126d)) (q (w 0x7e40f248a985b6 0x5424c2c4fd0a06 0x106436649938242 0x94412787f7132b) (w 0x23e609688f8932f 0x61e29e81870a69 0x2676238896b12b9 0xfd41f883a511dd))))) (q (q (q (q (w 0x269e1c4837a9343 0x171a4d6c3c50a79 0x94445449b38bfe 0x10b61ed842c936b) (w 0x8f24dbc2511391 0x187c15e460b8c16 0xe244ae49c98c5a 0x111a1c4c47508e2)) (q (w 0x2c071444788a6 0x7343f940e3800a 0x1ab620886ac92bb 0x1a0c52d81f50d61) (w 0x131c44f46b189fe 0x129a4efc4d913bb 0x278620b84d90d1e 0xfc234bc6970b41))) (q (q (w 0x129c26c49e3882e 0x27b628e856293cf 0x228644488a10b45 0x6f40fd85690aa1) (w 0x21a41d985a305fe 0x14dc29e89c106f6 0x228418788c70682 0x116c2bd85790142)) (q (w 0x14dc1ec853c90d3 0x22862d787e087b3 0xe5a4f8c5af0f75 0x8644ec898508d6) (w 0xf8451b446b800a 0x1ac35d486990d2 0x16436449f380ba 0x1e44fac9f30e3e)))) (q (q (q (w 0x2806201855c93f7 0x1e0a501c06b0e45 0x31c232495d92ba 0x1c6c0b286c49413) (w 0x45c3814a0b8f5e 0x14da506c7950e3e 0xf644e14a118a92 0xab433d88890426)) (q (w 0x28443489690b4a 0xfa50ac57b0af2 0x283c1a6834b13f6 0x15ec2bc80a11112) (w 0x28ce4fa803e944b 0x28541db83af1449 0xf6429b82350462 0x19ec44482131422))) (q (q (w 0x16844b485a5055a 0x15ec2bc80a110d2 0x25a6023858490d3 0x28563d5806b0e35) (w 0x3c00680090e75 0x24006862a944b 0xf742a74a35801e 0x166a51bc5650ad2)) (q (w 0x29041cb43bd877a 0x290e26f8502947f 0x291e3d8837f0f59 0x13ca525c4df09fd) (w 0xb40834a53906e 0x100420387da805b 0x295e20d85688803 0xf3252cc4430731))))))))) (q (q (q (q (q (q (q (q (w 0x27aa1e6c4bb12ee 0x26c407049eb8906 0x108c1bd4a6188e2 0x8b451a4a63883a) (w 0x299e1ff84d294cb 0x29a615a82ad0af5 0x13fc27e83a511a9 0x9c451a44fd8a42)) (q (w 0xc40834a6b84d6 0x1a8a537c19514db 0x10941bd46a38a3e 0x210e122884294e3) (w 0x273626f89cd10d1 0x1c62539c5af0e61 0xe9c4264a758b5e 0x2c0c34a778766))) (q (q (w 0x29e60ed81d9052a 0x16042c68673146a 0x18aa53dc4df0af2 0x18aa4b4c0a112d2) (w 0x28d40ed844508d6 0x29ec4b4857b0b1a 0x152c1ee84df07b2 0x216c1bd83c11456)) (q (w 0x15e44b4857a83b7 0x167c0ed84fe88d7 0x216c1bd82ab08d6 0x76e1c2839309be) (w 0x1634235c9cb1469 0x2374515496989be 0x18ac1e4888f0792 0x25a42bd89d70142)))) (q (q (q (w 0x76e1c984df03b6 0x28ac31583c109ad 0xe4c0ed822d042a 0x10f431541db870a) (w 0x14f41ec83c906f6 0xe141c984df03b6 0x28d428d84fe83b7 0xf04515854b14f6)) (q (w 0x162c2c6837b07b2 0xe4c26f81db0af2 0x276431541db870a 0x28ac1ee89ef088a) (w 0xf0626f83790782 0x28d428b8a7909fd 0x14f4447822d0ce6 0xdea21ec4df1456))) (q (q (w 0xe140ed83c112c6 0xe5a0edc4df0726 0x76452083898712 0x76c26f8a35043a) (w 0xea41c441d9808e 0x7640de820f0d06 0xa34148809d0132 0x76c26f80070142)) (q (w 0xf061a7821c83b3 0x15e42c788c90529 0xe341e1837b0876 0x11c26f81d90c56) (w 0x110c31541d9861e 0x111431544d7872a 0x160422a89af071a 0x76626f804703b2))))) (q (q (q (q (w 0x232622283cb0c55 0x27ba46ec07913e5 0x137c1bb838d1192 0x27404c838892d3) (w 0x28442944389800e 0xe540ee89d3037a 0x15e42c783890c56 0x14dc0ed83cb0876)) (q (w 0xf644b4837b08aa 0x10f20ecc4df03b2 0x115421b85790b1e 0x135c4f784df06f2) (w 0xe260ec84df072a 0x10ec2bc858f03b9 0x121430e443d86f2 0x28f4231864908f6))) (q (q (w 0x155c348864d0cba 0x10bc03c86bb0806 0x1cac29489ef03fe 0xf3c51c83e507ba) (w 0x141400e843d06f6 0x1c7439089d3072e 0x1c7c1be852b0e4a 0x8b429f872f03b6)) (q (w 0x137c0ec853d1456 0x24bc0218388879f 0x137c0ec853d079e 0xf3e53987188713) (w 0x137c0ec853d0436 0x18ac22289ee83b3 0xe241bb838d03b2 0x8b423541d989be)))) (q (q (q (w 0xe344648a2b0a7a 0x7642c684df074e 0x28ac28d8a648713 0xdec4d789d307b2) (w 0x76c26f84d70712 0xe260ec858d0b16 0x146c27f802314f5 0x137c515822d146a)) (q (w 0xdec1ec83c303b2 0x137c0ec858d0b16 0xe344408a748047 0x137c1c485810046) (w 0xa1c43440238e62 0xf9626f83898af6 0x16940c3885b135d 0x28414a82c5069e))) (q (q (w 0x10f626f85790af6 0xf9421e828f10d1 0x15ec050862b071a 0x76426f80230af2) (w 0x8541e5853c8047 0x273c51a84df0046 0xe3626f81d9050e 0xe9c28c834b14b5)) (q (w 0xa5433983d906f6 0x1426f858b0b1a 0xe340ec80230016 0x76426f838d10d2) (w 0x7cc0fb88dc871b 0x10451a88e10e2a 0x10638f822d0432 0x8c00288c90a79)))))) (q (q (q (q (q (w 0xf9626f838d0b02 0x11c51581db0081 0x85451a851b09fe 0x15ec2c6802307ca) (w 0x10626f81d9071a 0x151c1bd88d71395 0x146c27f81f30082 0x11c10a8a2b146a)) (q (w 0x15ec22a858d07ca 0x137c0ec8023071a 0x151c28a837a8047 0x14a41ba888e8083) (w 0x11542c681d98082 0x261451a82870af6 0x11c10c82151456 0x137c28181f9000a))) (q (q (w 0x18aa0edc023109a 0x15ec10e80a103c2 0x8562c688c70af2 0xa2c31581e10439) (w 0x8662bc857b0142 0x85410c858f03b1 0x7e41168533146a 0x8c42684df0a06)) (q (w 0xd2410e41d983b6 0x1db411e428783be 0xaf404382850c2a 0x1aac2eb86270582) (w 0xd0438d82dd0b32 0x87418187250e22 0x2134282856b0e2a 0x160c14d8207038a)))) (q (q (q (w 0x86414387170e5e 0x140c0ed81c1042a 0x21ea10ac4df0046 0x1cc410a82390b5e) (w 0x78e0f1862a842b 0x14644d742198142 0x15ec22a8593050f 0x76451581db0432)) (q (w 0x7e410a8a350426 0x8c42684df0a06 0x1c148898483b3 0x16020f1c50303c6) (w 0x83c10981e303b2 0x7e40ed8215146a 0x8c42684df0a06 0x77c1a5829483b3))) (q (q (w 0xf244fd41db8382 0x76429e802303c6 0x26ca0efc71509be 0xf410682d705be) (w 0x175c313823d057a 0x1aec12985590d36 0xc0c147871700f2 0x9ec0ed871503be)) (q (w 0xebc1db85930af6 0x1c44397852906ee 0x714282852b0e4a 0x8c426850303f2) (w 0x8840e0872b0a7e 0xf642a882350462 0x76e26f81d90a6e 0x14641bd858b0d09))))) (q (q (q (q (w 0xf64011884d03b6 0x1020edc4df03b2 0x8c42681db12c6 0x76e26f81d90a6e) (w 0x10451a828d08a9 0x213428181f91422 0x137c0ec85370046 0x162c36d41df83b6)) (q (w 0x14641bd41e386ee 0x15e40f189ef03f3 0xf64011884d0142 0x77c0ed84df03b2) (w 0x164c0e0855083b7 0x15ec22a837b0a32 0x14dc1ec81df03b6 0x137c011884d03b2))) (q (q (w 0x7661a781e68047 0x76e3d284870dbd 0x77e3c684870db9 0x78e24084870dd1) (w 0x78c37984830ff5 0x1f8c24886e683c7 0x1f420f1c1e30fde 0x26e20f3c6e50906)) (q (w 0x226a107c46f0752 0x240a10ac375094e 0x11c42bc8099059a 0x86622a845b086e) (w 0x1ab211ac0230e59 0x147c51b425386ea 0xa3e0aa8a5e851b 0xb5e23783a90b51)))) (q (q (q (w 0x21fc35d817b0e45 0xfc41d3854285bf 0x1324253438d87e6 0x1de42d7878e87cb) (w 0x1dc2235c341087b 0x136223dc26704da 0x2ac08744d78926 0x18763ba86c08a67)) (q (w 0x2262324c5b30f15 0x14ca18fc31f02e6 0x512339c9c105ea 0x14cc08382b1029e) (w 0x126443642b18156 0x32c06787368d0b 0x11ae1a1846a8197 0x282a175c2eb11a5))) (q (q (w 0x34406542df85be 0x346007867a8197 0xb5a33dc41113d9 0x5cc39a42d7893e) (w 0xa360de828c8d5b 0x218a158c17d0561 0x5e43b546db89d2 0x1ff40ad870e8e2b)) (q (w 0x11542c9857a8e6b 0x1400381348ed7 0x9961328a568ee3 0x27423bac3c513c5) (w 0x2682431c84d09be 0xdfc27a486d878a 0x1f841bf881090f7 0x226602385c290ff))))))) (q (q (q (q (q (q (w 0x14a244dc16d0e01 0x2092464c4ff1482 0x1ea469c8110a0e 0x100c3e948dd80aa) (w 0xf1441949038d9a 0x14dc1ec855092d3 0x140e51f85028a6f 0xf2600283c90b85)) (q (w 0x24006800f035d 0x6a600781a8935f 0x1e02314c5fb0c51 0x141c2cc41df83be) (w 0x274621f89b0939f 0x274e08a81130b99 0x24da4ecc3cb13fd 0x27ee2388475074e))) (q (q (w 0x1c7a505c50709e5 0xdfc0444a3f86fe 0x1cb401187288113 0x20fa011c5ab0b5a) (w 0x20fe1708487017e 0x26ba141c283057d 0x250a176c2e905da 0x1ac62898a5b0d62)) (q (w 0x250e0218047125d 0x296e00780090355 0x3c00680090e89 0x1f5c0e6877e801f) (w 0x2996289868294bf 0x29ce2d985b10f3d 0x29d606380b90dcd 0x1e5a4a3c1cd128d)))) (q (q (q (w 0x29e636f87190176 0x29d436e80bb0f01 0x5740b086cc94f7 0x1b3c02c872894fb) (w 0x1e340e6880e94ff 0x1b4c02c872c9503 0x2a1620c85689507 0x209a543c43f1339)) (q (w 0x209a544c3a90766 0x83a545c3a5075a 0x13e404c81ad078e 0x258c4e888270afa) (w 0x2a241bd854308ba 0x10fc4bb8a87125e 0x2a3606382c0841f 0x24ee11e803d1275))) (q (q (w 0x220c279858312b1 0x21142e889310b32 0x2a3e03587d292b3 0x1f4a484c90909e5) (w 0x9441ae4a039406 0xb6c0af835a9523 0x249441487b49527 0x24960fd82769053)) (q (w 0x1c9a54ac00b0529 0x3a375c6eb02be 0x26da007c2f505fa 0x11c24dbc2db1222) (w 0x60c4464a978132 0x1b2c02c8720911b 0x1b62c3806c9533 0x8323a9c3270ea5))))) (q (q (q (q (w 0xff254dc23d007a 0x7844ea43fd891a 0x1236035872083c3 0x16f62cc85bd0ab1) (w 0x1f24eaca4106f5 0x2a7634181f303ee 0x268254fc1cd09e5 0x10640524aa1878e)) (q (w 0x2a961e383f09547 0x168a553c3c5133d 0x1be42b44aa98a26 0x10c09a46f9882a) (w 0x2ab62c385989557 0x2abe2a383c30a71 0x1364558c4c714c5 0x2ad626484a71567))) (q (q (w 0x268a55bc6cb0e0a 0x2adc3f14ab994c6 0x54c0b3816302b2 0x280255bc15f0dce) (w 0x129420d4abb84b2 0x129653184d88837 0x134a062c0c50b81 0x23ca203c893080e)) (q (w 0x1afc3f348f38b06 0x2af605380e48d7f 0x53201cc0390275 0x252a55fc5eb0616) (w 0x252e0a685ef060a 0x192e1bd84130c95 0x295a55fcabf057d 0x10b41f84a578a3a)))) (q (q (q (w 0x1ac3e8442d9066 0x213415586b09583 0xe7c28846b189be 0x26f2288c4f309ee) (w 0x1fc246bc56711ae 0x2a124dec7970b5e 0x3040624ac384e6 0x14460e18510818b)) (q (w 0x227c562c94109b1 0x250244fc4c70992 0x172a563c4d90992 0x1c82564c06500be) (w 0x116446b4acb94f6 0x140e26f850291af 0x2b3629e80431341 0x14e2567c3c5030e))) (q (q (w 0x23fa568c2290462 0x15362b385690a9a 0x1534538c41f14e1 0x9c4135874895a7) (w 0x2a8e5518ac095ab 0x162256bc3b30b49 0x11362cc859d089a 0xa122c4c291149d)) (q (w 0x93c48646bd8d7a 0x24e049810a921b 0xe00185e50239 0x1e2085c06b0fc1) (w 0xdac23445e587ee 0x22c35e436b86ce 0x263c4df46bd834a 0x18a4197498f818e)))))) (q (q (q (q (q (w 0x152e2a58538865f 0x18a62d685ab1029 0x241a40ac32d0e05 0x148c2d44a4f86fe) (w 0x152e109854a95b3 0xd256dc0590da1 0xffc3684add876e 0x1fd2200c4010d92)) (q (w 0x1ac3ee4adf8b5a 0x2b8e2d6878e95c3 0xdea572c2710ad1 0x1d9438b4ae780ae) (w 0x23f43a786dc8ecb 0x23f449386e08e9f 0x29ec05f86d8924f 0x84c5084ae988c2))) (q (q (w 0x2bb6035872c95d7 0x1ac2577c06b0e61 0x3452d46b18a26 0x2bc602c86d294b7) (w 0x2bce135827101a1 0x1caa151c2a30d79 0x1ac3a24af580d6 0x19dc53347458c56)) (q (w 0xcb440f467787fe 0x225443a4af78e16 0x16ac3f64af994ce 0x2bee03587188fdb) (w 0x1643614afd8f2a 0x2c064b7871695ff 0x1e5226ec08f09b9 0x2bec01f4b0380d6)))) (q (q (q (w 0x2c1628985a895f7 0x2372583c8a71519 0x15c03b48dd84d6 0x10364e0840d1613) (w 0x2c2e0b38b0706bd 0x2c361ad887515ed 0x2c3e40f85af0f41 0x1da588c0ab0211)) (q (w 0x152411b4b13809a 0x1ae258ac0550426 0x169258bc17302f6 0x22258cc2f50b1a) (w 0x21ea044c64d0cba 0x16b4409487b839a 0x12042ce4813903e 0x17f43b64b1b85ba))) (q (q (w 0xcde19b87488bfb 0x2c763f0805d0da9 0x2c7e3bf82dd0fbd 0x28d2590c0ad021d) (w 0x1c0a591c2f505fa 0x8cc51b4b2582e6 0x7dc08645658aca 0x19fc03185cc964f)) (q (w 0x16342d14b298386 0x2cb60ad87009657 0x1bfa114c22914b5 0x1ac3934b2f82b6) (w 0x16c62d888189663 0x1e92599c0590d9d 0x273e3ce87a1139e 0x2cd639485b50e31))))) (q (q (q (q (w 0x2cde0ad81650d71 0x1e7a57acaf50fb5 0x16b43d3479f8b5e 0x2bec3ca4b398b6a) (w 0x1cd639a873095f7 0x2cee39485ad0e61 0xfee59b83fb0d75 0x289651285af0eb5)) (q (w 0x16cc59bc5af1045 0x1e9c2d587a2967b 0x16c3984b3d967a 0x55c3834b3f8daa) (w 0x2b6e56d872a9683 0x2d0e37781790f69 0x2d160b381610dc1 0x2d1e0b381790db1))) (q (q (w 0x2d260b0815b0dad 0x2d2436c816d0ded 0x2d2e1bf880a9693 0x2d3636f84910f49) (w 0x2d3e0b281770db1 0x2d3c35d81610d6d 0x2d4603587aa969f 0x2be0a2845f015d)) (q (w 0x63e0c7826706c9 0x238a3cfcb390f3d 0x16c44114b5387ee 0x1e7c40c45b18c52) (w 0x1ac50646299672 0x116c4f74a0d829a 0x221622e888488b7 0x63a5aac45d0b25)))) (q (q (q (w 0xcf451d418f867a 0x2d5e2d788249477 0xf142c24b598f4a 0x2d761c7847296b7) (w 0x6a600680090351 0x2d7e0c58a3b06c9 0x111e2d8844713b1 0x1e5a5b0c5ab0fe1)) (q (w 0x2a1a5b1c6df0906 0xec401b4b65825a 0x20a25b3c07500f6 0xaec57448298472) (w 0x2c561358b1495d3 0x295a223c00b088d 0x62455a4a5786ee 0x6960d2894c956b))) (q (q (w 0x2cf24a6c3391629 0x9ac5694447888e 0xc560b9831495a7 0x1c9a116c22d14b5) (w 0xdfc3ca4a3f947e 0x57435c4b158f3a 0x26364c686d896d3 0x2dae39881550e1d)) (q (w 0x2da24c5c1551315 0x1efa5b4c98d02aa 0x12043cc436b86d6 0x2d0439147978f2e) (w 0x1fc21fdc3fb0d9a 0xfa5a0c7fd0902 0x5543834b6d869e 0x126454584d896df)))))))) (q (q (q (q (q (q (q (w 0x12fc24989b896e3 0x2cc43eb4b73887e 0x298c24989529663 0x5a435d441d883a) (w 0x254e5b4898d0dee 0x1e924c6c5b30f41 0x1e5c3d24b698b66 0x14de0d5853696eb)) (q (w 0x1c6a5bbc2e7108d 0x1b125bccb45168e 0xd2459e417782ee 0x1e440bc86de96f7) (w 0x2dfe22e857c96fb 0x1e425c0c04707e1 0xd725c1c7bb0b5e 0x10bc4e3460b8c16))) (q (q (w 0x102c2ae49c78976 0x5de0bb86e08817 0x2e1605381890209 0x512596cb2d0e35) (w 0x59c37b4b878312 0x1c7a596cb2d02e6 0x18aa5c4c7ab02ce 0x1daa5c5c73f02ce)) (q (w 0x2e360d781bb035a 0x1fc2523ca470f55 0xd243144b8f8fda 0xfb630383ec9723) (w 0x2c5643f85af1629 0x19d25c9c353007d 0x27c2c048439086 0x1ac450409f813a)))) (q (q (q (w 0x1ada5cac3cf15fa 0x19625cbc17b02f2 0x5c43624b9982e6 0x4920b8cb170e02) (w 0x1064552412586fa 0x2c5e0af86e4954b 0x1a4435085bd06b1 0x2e6e34488370c6e)) (q (w 0x15625cec457020d 0xd1401f4b9f84a2 0x2b2a5d1c9f51743 0x6c0f24acb95d2) (w 0x14041dc88d50482 0x161200dc5150ad2 0x5bc35b41e587ae 0x5ac0ba86b88483))) (q (q (w 0x90612086d68a03 0x26f229bc1b90a6d 0x6bc29b4ae9869a 0x269e4d388268a6f) (w 0xa325d2c5131349 0x299428984ff03e6 0x43415980b083e7 0x140412040b1820e)) (q (w 0xa36493877a8483 0x14060b181590d71 0x2d3c3748a7d0e45 0x29965c487d28d73) (w 0x29f63fa81670f65 0x1f4c3d5817b0d91 0x1ca653e8728969f 0x1c0437081550e35))))) (q (q (q (q (w 0x2e9e0af86d69713 0x20ea476c2e111d9 0x1b32549ca930172 0x2e5e5cb86e902ea) (w 0x159c28f85491469 0xf6c3524ba98ad2 0x2e860358ba08d4b 0x2eae1eb8ad10d49)) (q (w 0x2db24ddc51f1375 0x108c26c4b6d80d6 0xb1e04c82c6975b 0x13e62d084f90af1) (w 0x2e9a2bcc06b007d 0x108c4d14ba782b2 0x1c7c0b186c89347 0xe2c43e4baf8f56))) (q (q (w 0x2ec61ed856290fb 0x1ebc38381590e45 0x22b40a64b2d965a 0x2ece57c8b92915b) (w 0x2ed638f83ff0e55 0x1eba5dbc25106b1 0x2eb20bbcb9702ee 0x2c943d5419b8336)) (q (w 0x2e5e3a7835e964b 0x1bda5a1c3ff1685 0x2e245d386d902d6 0x205640a87e09713) (w 0x2e9e38781590f75 0x2dfa54bca9714c1 0x224c5334b7f88a6 0x256616e8958975b)))) (q (q (q (w 0x1ac5dcc34d0e61 0x114c22c89b89777 0x2efe22e8948977b 0x108e211818509b1) (w 0x1c5c035834b0eb9 0x1aea5e0c77f069a 0x1cba5e1c6f702de 0x1c5a5e2c7fb02ce)) (q (w 0x158a5e3c78302ce 0x1d44fa4bc98a3e 0x2f0e2808bc29797 0x1dca5e6c5f50299) (w 0x2b2c38b4bcf80d6 0x13ac2314a7b94f6 0x2b2e162888889d7 0x19925e8c1850da9))) (q (q (w 0xd2c01f46b38d66 0x122c247864297a7 0xad615a82fe8917 0x1352247c05d1725) (w 0xd243c54895912a 0x2f5e05287dc97ab 0x261e4d58231130d 0x2d407680830299)) (q (w 0x26ae1a68b3c8107 0x2f6e0b38bd98e5a 0x2cf25eec82f021d 0x2f6c3db8bdf8682) (w 0x41c417807e97b7 0x2f8e018850897c3 0x5bc5f2c4c10e19 0x2f7c3db8bdb0ff2)))))) (q (q (q (q (q (w 0x5645ec4be78da6 0x2f6c3fc8ab50e1a 0x2f9e5f38bdf0f6e 0x2f9c378816b17c9) (w 0x2f6c3fc8bdf0f6e 0x2f7e1a6872c97b7 0x2a4244ac3ff1129 0x12442684be5865a)) (q (w 0xeb41d3896497cf 0xeb64558466874f 0x22622bcc2170af1 0x296a44cc21f000a) (w 0x16a252dc2fd05ea 0x1d3c14646a38d46 0x43400f8abc851b 0xbc4458205021e))) (q (q (w 0x147c4dd827105fa 0x2e40af88a88e9f 0x17c062814c9377 0x57c5494abd82b2) (w 0x2c7e58f87aa9527 0x2fa624380bb08c9 0x159a5f5c15f12f1 0xd342464bed8832)) (q (w 0x2fbe1a58767091b 0x1eb25f8c34d1531 0xd343904bf38682 0x26f255bcab7137a) (w 0x2adc3d68bf58682 0x29560148a54956f 0x26f25fbc2150edd 0xce419b4bf98252)))) (q (q (q (w 0x2b9e1dc8ae6866f 0x107e02b841f00fd 0x2ad43f18ab709a1 0x184c20687d097f7) (w 0x19d431b887500d6 0xbc0c48ab717f6 0x1c844de83410f5a 0x184a206c2610ece)) (q (w 0x1eb455b88750b52 0xfdc573807697f7 0x2fec31a889309aa 0x2b405380e50042) (w 0x1d9c206810f021a 0x2adc13081fb03fe 0xbc55a87e30312 0x2fea206c9bd0682))) (q (q (w 0x21d42ae82d10a0a 0x2b9e3d68ab704a2 0x75c01280f30409 0xdec0db83af074a) (w 0x1af20ebc0ad014e 0xec00c82a90ada 0x25fc42a82bf0582 0xbf4059835b0fde)) (q (w 0x75c087810705a2 0x2adc3df8ae7007e 0x189c31b83030f02 0x215c33788d90cea) (w 0x26f41a087ad07ee 0x1d40268057105e 0x1f8c0c4840d00fa 0x75e390802f156a))))) (q (q (q (q (w 0x1f44206c06b17a5 0x1fac56a807d0832 0xbc0df818903ae 0x1a620ebc721137a) (w 0xb0400c803b053e 0x188433a8627057e 0xd7c1ad822709a6 0xec0458002853f)) (q (w 0x53415f82c10032 0xa7c31685eb0c3e 0x7ec059807d07ee 0x1f94087810705a2) (w 0x1e0455b87bf0e8e 0x1f8c0c481370606 0x1eb401781eb156a 0x11dc39089bd0682))) (q (q (w 0xe94012456d83ae 0x13402b81b706f6 0x3cc0fd81f500ea 0x29c056802f0312) (w 0x81402b8956804b 0x21bc560420580ea 0x8141308767074b 0x9408680e5003e)) (q (w 0x11dc390802f0312 0x15b405380ad03ae 0xdec01083b8804b 0x13402b810d036e) (w 0x1f403b81fb03fe 0x15b405680a7004a 0xbc0c481d708ee 0xd2c4de402595d2)))) (q (q (q (w 0x8161688af883af 0x20bc3f587d1021a 0xc403b8a7110de 0x1243d683d706f6) (w 0x224407282110682 0x1540a280ad014e 0xcdc57487e3156e 0x2fe43b389bd004a)) (q (w 0x1260c48ab503ae 0x20bc268884300f9 0xc0a6426188ee 0x18b402f80650bd6) (w 0x2fbc3e843b986be 0x94403e87eb0832 0x41c05983b9048a 0x1d1c339861304c2))) (q (q (w 0x4dc1818ab70f7e 0x1d9c57487210fc6 0xd043d6808107c6 0x2ac0a2804d1122) (w 0x62455a8bf90e92 0x1244de8025066e 0x3e405143b983ae 0xdec22e84530572)) (q (w 0x224414483b90062 0x2ac0a283e3009a 0x9419b80490e92 0x1260c48bf9137a) (w 0x18dc1af824b053d 0x2b02051c4d30cea 0x1eb405183f707e6 0x1d1c3f282d105e2))))))) (q (q (q (q (q (q (w 0x1c843c08ab70f7e 0x84059876715d2 0x51402480550e92 0xcdc0c481d717f2) (w 0x2ad43f189bd004a 0x1eb430982608147 0x19cc05185330682 0x5141f180550e92)) (q (w 0x9419b87e3156e 0x62455a8bf9137a 0x1da051c0490052 0x2ac3a48055074a) (w 0x2ba439080a3015a 0x6240eb8767004a 0x1eb2051c0490052 0x4343f587d1040a))) (q (q (w 0x20bc538886f04ce 0x1d2402a807700ea 0x62455b80ad0156 0xbc413087ac8513) (w 0x41c02a82d10e92 0x28c1448145020a 0x1f8c55b80490052 0x1d9c4de8025066e)) (q (w 0x62455a81d717f2 0x9da024c705004b 0x2caa051c1bf0382 0xccc3a4426185e6) (w 0xad42d442778662 0x9444dd42898b42 0xaf40d98284853f 0x18b4428861f1536)))) (q (q (q (w 0xe020d9c25110ea 0x14b415ac4f7080a 0x15ac42043318a5e 0xcc43f481b3078a) (w 0x171430486190c8a 0xb0410380c11592 0x187c41b88d9047a 0x21d4316863310a2)) (q (w 0x13b455b87bf0e8e 0x1f44032805f039a 0xad20d9c25100d6 0x89441b88d90386) (w 0x182c31686330412 0x6d432283291522 0x1ac56485c50cfa 0xad6128806500be))) (q (q (w 0x17ac3168be50fe1 0xad408980c1029a 0x6cc16c82d316c2 0xa7c37380250e0a) (w 0x1efc3a387e50f5a 0x1e040e68303156e 0x1d9c57487211532 0x3064de8341137a)) (q (w 0x12bc3f78613108d 0x105c0cb84d908ee 0x1ac14f87d10dce 0x1eb45f8834d0e42) (w 0x26f406087e30682 0x1d9c3c081cd156e 0x1f442e98a0e8183 0x16b43f484df00d6))))) (q (q (q (q (w 0x3043f385530fda 0x3063b38ae90e42 0xfc41f983bf11b5 0x3043f841b390de) (w 0xa5e05082968183 0x1d9c57480c11531 0xad625689a28183 0x1662198c4131251)) (q (w 0x219435084f300da 0x1352036c6230c3e 0xd2c060433387fe 0x7c428640c1937a) (w 0x184c424897c83e3 0xe062ca8ab70f5a 0x235a1d2c18d17ed 0x270c2bf43b9905e))) (q (q (w 0x1fa413d84db1472 0x20dc2d682bd09e6 0xd6c0e6862d0c3e 0x145c29086130fce) (w 0x2e3c3c08ab70a3e 0x141406087eb0fe2 0x18e430b44058f5a 0x13cc04382850386)) (q (w 0x114e0e682bd0582 0x15ac2d687e90d7e 0x270a256c8370c3e 0x145426f897b1472) (w 0x1d241158a108a1b 0x114c279829b09b6 0x15ac28687e7039a 0x1fa441b861f0a0a)))) (q (q (q (w 0x2adc4be862d0b5a 0x1c143d687f10606 0x2abc3f4422b866e 0x1b9c4e085ad061a) (w 0xb4430982db0b4a 0x1e043d684050456 0x3043f587f1171e 0x114a115c319137a)) (q (w 0x174449885990b0e 0xd041154405908a 0x8ae4de8bd3137a 0x9dc19b83810e09) (w 0x1f9c46185170fde 0x1fc406087eb137a 0x9de11585830a0a 0x184c1ad84050c61))) (q (q (w 0xc0c3c08ab70f5a 0x26f43f88b8f0ad6 0x14145fa83378fde 0x153213bc2770632) (w 0xdec11788df07aa 0x147c28e858b0e92 0x3043f587e904ee 0x16b411582b7171e)) (q (w 0x26f43f8834b0ece 0x161c256862c8457 0x1e0455b838112fa 0x26f43f88b8f0606) (w 0x2ab213bc7ad0a0a 0x18b431884ad108a 0x1c1401286cb121a 0xc0c3c08ab704ee)))))) (q (q (q (q (q (w 0x14144de87f1171e 0x243436542778f5a 0x1aac3828637004a 0x1e0455b85990702) (w 0x963d685050fe2 0x1fa43f384df1421 0x15ac31885ad080a 0x25f402486ca856f)) (q (w 0xa2c3a482b7121a 0x942c18277061e 0x2e3c1818781156e 0x141406087eb0fe2) (w 0x26f41a587670f5a 0xec045811c804b 0x17d4313814d057e 0x178c2dc85990d56))) (q (q (w 0xb945cb897d0eda 0x161c35e404986b6 0xb042cc803b0032 0x187c422814d057e) (w 0x12431686310bd6 0x1c843b3802514f6 0x1d1c3f2834d0696 0xc0c3c08ab70f7e)) (q (w 0x26f43f88b8f0ad6 0x184c3d687ef0a0a 0x1a9c229402597ea 0xcac19385b900da) (w 0xd2c3b381cd066e 0xd043d686130b5a 0x940f585170fce 0x1e043a387e50fde)))) (q (q (q (w 0x1fc45c7856b0606 0x14144de80c10fd6 0x18dc3b6835e804b 0x114c14286890c2a) (w 0x73416082bd010e 0x18b426d8a528093 0x1d241ad82131422 0x1b655b829b064e)) (q (w 0x13cc1af85fd0385 0x188c30f88650c5a 0x1d1c3f2806d0092 0x14ac0e68303156e) (w 0x169435289c08093 0xb6c37380c10fd6 0x147c461804905a2 0x15ac3f88505004a))) (q (q (w 0x1e0406087eb171e 0xf7c11b4049937a 0xdec10985490a9a 0x1b62c6858b0e92) (w 0x2e3c036804917e5 0x147428f822b137a 0x12606080250fd6 0x1fc402485ad0fd1)) (q (w 0xc5a024c9bd17a6 0x8f410385390972 0x138427986890bae 0xa2c46388bb09b6) (w 0x47656a8bf080db 0xd2c3b381cd00da 0x2e3c3c085131186 0x9141158505137a))))) (q (q (q (q (w 0x3043f580490abe 0x16b43f84025804a 0x2a8c39040498fd2 0x6fc0e08275069a) (w 0x1240eb8767137a 0x1265fa80c10fd6 0x304024811d0fd5 0x1260eb8767137a)) (q (w 0x2fc4542848d0fa1 0x944de80c10fd6 0xd2c3b340258092 0x28f2012c9bd004a) (w 0x118c1b88431145a 0x16d4326865d0112 0x1261bf84d50cd2 0x5411382a711e1))) (q (q (w 0xd7c04180ed03de 0x10844a2401581de 0x5600a835a80db 0x1e42044c83b06b5) (w 0x1eba060c7a505ba 0x19c2e540ed968a 0x476128823c81df 0x75e14188a70641)) (q (w 0x119c23484490865 0x7be59b87a283d7 0x8ae01f89ab15d9 0x2b3211bc0610189) (w 0x25943ee4277878a 0xa6e0c48a6c8507 0x1e52153c4c70851 0xdd443e42b792d2)))) (q (q (q (w 0xcde16d8bd48643 0xdc616e896d1105 0x41408483b5126d 0x2e416d82c08213) (w 0xae01580768703 0x12ea1eac19500fd 0x974068440591f6 0x1c8c0af80ec8843)) (q (w 0x1bc2076cb790dd2 0xd72214c6f50b56 0x1eaa218c7b515ee 0x1f6c38187e117ca) (w 0x207c12887ba88a7 0x100448187f6891b 0x140278b668803 0x12b62d787fc809f))) (q (q (w 0x14363ce85af1021 0x123412885410f65 0xbfa296c55d0aae 0x162c4b98aa90952) (w 0x12a60de81c115a6 0x119a20dc41b130d 0x1506241852f817e 0x1c7a2a6c09d0355)) (q (w 0x272443a4557962e 0x15b624084d08abf 0x1f622bfc48109a9 0xd2c52445c58366) (w 0xbdc1b245e3862e 0x55c36245fd84da 0x184e5e187010e36 0x227230ac3410c51)))))))))) (q (q (w 0x1eca31cc6670b5a 0x59c3fe46458b5a 0x19be53e85ad0f76 0x17f2339c34103dd) (w 0x65c4f04195832a 0x13e0de804e832f 0x2ef22fec1471419 0x139c0f8469986ee)) (w 0x1a9e0c4874e83e3 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,98967590600839),(6,98967590600843),(7,9187406391946964574286),(8,657604719695413264),(10,239478555724302879372056982676053456799775627191435274),(13,72846304000435343800713398),(17,127004197232670),(18,14362787926),(21,7674750846158937096327),(22,65289410570967669760229511),(28,10478020867438799962123),(31,1425454),(32,8892398125847945208020),(34,114363102093451),(36,1271282688770091462077457424766480533688680471),(39,6494033124652429222027),(54,16175079633),(65,708186330525489717430808944659),(68,19647258430245742634549270),(73,65288783467237556555505800),(79,133605830647955),(81,1080969475833340078),(82,15772287183),(84,1089995918286594247),(87,465519862336850895076083253388),(88,534854175943384603354314457224),(96,9150449853946866901047),(98,117570471175457090184601610),(101,716156463526002742),(104,98968060395688),(113,963870386017198219),(118,1008911880251703329),(119,122406654118801119232802826),(132,7527100332376132337812),(133,113258019545119),(142,11142342363015744405542),(143,6715331001493094449206),(146,132505043869767),(184,864776900026572833),(187,1008911879848984609),(195,8670987639222433071242),(199,869295894763380881),(202,869298093518168209),(203,123708950913169),(205,1013428676904624273),(210,2028404386284037923462673126735878),(212,98967590600871),(213,94018043199622),(214,98416089710726),(215,124804368777350),(217,127007821783185),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(225,194621209395299),(233,16443343048),(234,10847144907794660253702),(235,309519768837001462063827255318),(236,1035928530884812934),(237,9150422813659485626426),(238,71637378225854510466957447),(239,9150548930945954291766),(240,1040455772629491847),(241,1117015867252736089),(242,131957167767757),(243,7896134288640320413774),(244,1035927981128999046),(245,103375628089502813068115986),(247,16241868914),(248,277330306866150144393750085666),(249,75264524655623515695136942),(252,1121524415823773900),(258,55916988558229856615522336),(261,2170465435547780508135207559380998),(262,10994736881380184383498),(263,133606300901530),(266,1085491218744606873),(268,1094498968695120058),(270,837765199746654346),(271,1053937981860438154),(276,98967926169768),(277,133052584837199),(278,130304208887976),(282,1058472916629209118),(283,117570950840354147607502871),(288,702645114417717281),(297,132506856317129),(304,1121529913448865973),(306,8892375602350840471697),(315,129207784562827),(319,1040445877025063113),(321,8929282591950352826446),(322,11289920815357093109778),(323,9187537022728397291723),(324,75264192533143952200892568),(326,1116998272919207993),(327,10551785325185745502233),(330,837769598330101906),(331,1089987120515678387),(332,1089973376620322962),(333,65289410557456870878118033),(335,34154552728566677006180377),(337,289712426013869455805281026054),(339,72543408431218736261300381),(341,1085496717980852429),(343,133605831139509),(344,65288672696703320975310984),(346,123708548259985),(347,1058456425833545786),(355,102266997989527),(356,75264598474127207284015278),(357,16174932173),(363,1121514518809747640),(367,1008911880251637793),(370,11806479223652350337056),(373,869296444452053046),(374,1121521114201645228),(384,1116998273120780461),(394,4612122915974116999197),(399,3579028674007930372125),(400,118210990121095),(401,7084252354570109820987),(407,2515266397298923014271456770277404),(408,127007486189713),(409,12987016787981637378080),(411,8929066367482266591257),(433,1085495067505336481),(437,188030850195478),(440,36572404367797585294180384),(441,14794739153262386675778),(448,11437274089914821238809),(452,9187577560622870315189),(454,14564327631),(460,8486470663288824971398),(466,132506251927705),(467,129207180583113),(470,1400667868462891030),(476,16175014064),(478,4464634536726706454560),(480,837770147548979338),(484,1058472370632253579),(486,1053957775351300234),(487,12483543070),(488,13245271208861257801798),(490,62871263855890825760309384),(492,129207784546474),(498,123709622034585),(499,132505581248713),(502,1085484072322023622),(509,1008893188419747873),(510,12987052816778052313120),(512,1080987069696835665),(514,1008918480274292890),(515,1932106369058734097),(516,15101190349),(517,34155991763778153507848224),(518,12550004767),(525,9187573055923462873261),(526,1013428127685329041),(527,72845344589573134576918664),(528,8892141389879100956840),(529,1013428676904345745),(532,16241590296),(534,1080987069764419728),(536,96722920871102612439957536),(537,1522279351851835410),(540,118211795427475),(542,12483739702),(547,16242098315),(550,931043344219167655751412285492),(553,792354168292743588949854117920),(554,133605831123122),(557,1117026313419038930),(565,1581110),(573,7121262966551994310710),(581,123314123386405014953541657),(582,1080969472007086127),(583,10670956561),(585,123709622509772),(586,1121515618656968902),(594,1013428677642551441),(595,123709622419609),(596,616567590700032046229385224337),(598,15033172027),(601,1117015867454570701),(619,1013428127618662560),(622,4316911943906366947368),(624,15705358563),(625,16242229475),(629,31435871780660690543067206),(636,75264635376620353927921863),(637,124807925784691),(638,1085494518957547689),(640,702640711069343775),(641,73450914551752541345202310),(644,1638557),(646,15436562534),(647,13282196222757367775272),(648,59822521789457141373682874577469112358),(659,74962293200719307437859016),(662,911196413097157739830150037551),(663,12617969311017995788313),(664,15772278865),(665,65288783476248604570755208),(667,1080993112984207494),(669,134156727894231),(672,12618009843414642122777),(673,14564286664),(674,1094493471136932041),(677,1058458625931436205),(678,806238351946498182),(682,1121529913046376658),(683,7600770210677578539041),(687,279794095989347741577211330592),(690,1085496168627544240),(694,1585333595798167584),(695,7626953570371634206016490371997718),(697,6494033124652764766344),(700,1058448728245526559),(703,12987052816778589241376),(706,131957167767754),(708,133605830877331),(715,37783396483986388673036368),(728,1982698),(734,7627097172625338603273428251639856),(735,1121523315305160857),(736,14351864145614343323654),(737,1035945575932575878),(738,8634116674567956938830),(739,14315123789751604543522),(740,2312442300355490579888528234397714),(741,14942159955973048975366),(742,15089733908562725388294),(743,15089887040847405711394),(744,3449143),(745,129206509478033),(746,3514655),(747,3547439),(749,3318025),(750,133604220297363),(751,3449113),(752,3547417),(753,71637488802727365671534746),(754,792713258406576209),(755,3416349),(756,3547421),(757,3383583),(761,9150593972441799458873),(762,3547423),(763,14499591230488700059682),(764,1085496168627699915),(765,14794739135668052885538),(766,708163969013839053447290413078),(767,3186987),(768,1094504467595583658),(770,9187564043225576104141),(771,132505379938511),(773,19647258394225192691089440),(775,3481903),(777,864778000343892001),(778,1917121),(781,3350835),(782,927841588460568607),(783,3383607),(784,3579028655864109285398),(787,3547447),(788,1917114),(789,711649014735487006),(795,3547457),(796,128652659474566),(797,130306356682952),(798,3318099),(799,14942313105852063088706),(800,1080944184179867760),(801,15052993570294320398402),(802,128655746375744),(803,55497419007051623021921723318199173186),(804,133053121257526),(805,954876934147416199),(806,3383631),(808,3481935),(809,3514703),(810,3187027),(812,702641815480746012),(814,3383639),(815,3449175),(817,3514711),(819,1053922586415644778),(821,9187564044874642219212),(823,1053965470992179231),(824,3023201),(825,16241926258),(827,4169432588351221137440),(828,1085496168560664777),(829,1121528814205788361),(832,1085485721589465289),(833,8560329705972183711912),(834,15101272279),(839,13960339661),(842,7084261359569871495198),(843,108208048433055081740124230),(844,126458267345102),(847,11806208973589243494429),(849,9187564043775399035049),(850,16174915760),(851,616566985314505793359047762065),(854,4612122915974116933661),(855,720663362091008147),(856,616567590700050082070049243310),(857,1544765462204956694),(858,1085495067773894856),(860,1008893188151312417),(862,282270278373146871828672757766),(877,2535581007851665260734022372622370),(885,8486213926217247629345),(892,8892371099851597406384),(893,116009685147786),(905,932356735510749238),(906,544988885588344857),(916,8634085138376321482785),(921,2150183023526277184971203076702218),(922,1008893188419584033),(923,819735405792378934),(925,837749804301860922),(927,864771402066083904),(930,7600770207383070752815),(933,1008886590141939808),(937,123617277192009961460531234),(941,98967590600828),(943,819750794995089425),(944,1094503917571096746),(946,927841589400092719),(948,819741998902067247),(949,1117026313418735794),(950,117269494144196338226946082),(951,15101132957),(952,837756402579759239),(954,129207717453969),(971,8265105217604838694970),(975,15704998013),(1033,16108044400),(1034,927827290380312637),(1043,133605160050886),(1044,1080969473349263407),(1045,12322934001327489499206),(1046,196819561537571),(1047,1777873),(1048,13893189713),(1049,13893189833),(1050,8855495625551522644155),(1051,3383655),(1052,2941249),(1053,1445673074652561430),(1054,9150621011627119288416),(1055,4464580488031405129753),(1058,3449209),(1059,299615645461891771489036132384),(1061,3088753),(1062,1094503917638443206),(1063,119311441690777),(1064,3383599),(1065,63475173277808086433841299),(1068,2892063),(1069,1094503917571219669),(1070,36573843430029008950460454),(1071,36574286196931022469922886),(1072,8855148803293056737310),(1073,73450914556265487358607560),(1074,3481959),(1075,118211393175687),(1076,9187577560622870315190),(1077,100059853537310),(1078,15772278938),(1079,116562259992721),(1080,11142297321521979711530),(1081,13893156945),(1082,11806425149669892284448),(1083,106115086336030),(1084,7674741838960152158348),(1085,108202698242195238399959087),(1087,1035941172315086919),(1088,1094477525801844870),(1089,11437526296992653131814),(1090,16645005497),(1091,118211527385238),(1092,837771247731761298),(1093,1121523864993988761),(1094,1013424278857834649),(1095,8966198612941531087050),(1097,3514721),(1098,11843318655411645177888),(1099,176478126473248),(1100,70730646913613844503167147),(1101,7084252339176946802713),(1102,80273610948732),(1103,1121520016166224029),(1104,13825065019),(1105,3579064702805016444960),(1106,36574286156372784414244886),(1107,2629943),(1108,19647073926779507122053142),(1109,2810167),(1110,16926990787607296603275286),(1111,2810143),(1112,26599578080260235488083990),(1113,3088727),(1114,2547999),(1115,7896026205551691227270),(1116,9150593984536427307062),(1118,14315123807345938333762),(1119,1121524408642306150),(1120,73450914551754191149842636),(1122,73450582312183234219262006),(1124,9150666051479267508390),(1125,85766269542459),(1126,62871780391747587306209334),(1127,1053928081825734717),(1128,13208413754460270542886),(1129,1117019159747502185),(1130,132505111175335),(1132,3481969),(1134,8892267487368991449233),(1135,129206173802669),(1136,131957301846188),(1137,127007553347719),(1138,11806208971939372072977),(1139,13557252179),(1140,118211661627592),(1141,65289669010057027776749704),(1142,571996609764109550677863374870),(1143,114912522731674),(1145,1693488165703065656),(1146,13872496542762679066649),(1147,9150639008432972570679),(1148,1008893738108371040),(1150,1116976274834137143),(1151,1121528814004502732),(1152,13893214406),(1154,8966135548799832473746),(1155,13208332681418425950255),(1156,1400676665629884454),(1157,15772278982),(1159,118211057508499),(1160,1445686270402904086),(1161,19647258430258388293386262),(1162,1008885487811026975),(1163,1008893187614048303),(1164,7121204408759574691976),(1165,132506722107441),(1166,1693488158186602552),(1167,15101206735),(1168,129206710821018),(1169,1080959577744744497),(1170,8855301948225745174700),(1171,1116998270905163831),(1173,972895730905194646),(1174,1013428127551529110),(1175,133605092835482),(1176,3449191),(1177,127008023109834),(1178,133605831139506),(1180,118211594559638),(1181,3367548648892260790728930442054176270729756678),(1182,8966135551548611543186),(1183,968389382498336903),(1184,136904298930380),(1185,133605092581515),(1186,1843400),(1187,31435871654542306642878486),(1188,9187577558973267247304),(1189,151046518514938761147261861910),(1190,8892389092256384262289),(1191,16645005501),(1192,58337054090517623562469515),(1193,711654513233231905),(1194,132506856521936),(1196,1042418959786412277015595376678),(1197,123709555318944),(1198,8486511180284925698087),(1199,118211593429015),(1200,133605160050838),(1201,16309305557),(1202,129206576603334),(1203,1585320400987095065),(1204,15772278985),(1205,118211594494102),(1207,819734300642893855),(1208,819750799357165599),(1210,157786428866592),(1211,14094540954),(1212,10551929440923711389721),(1213,1099011915513651410),(1214,11806479192865420607517),(1216,1085497268139204777),(1217,136903762043084),(1218,8523413684433464967302),(1220,29319698144468883111936022),(1221,10551803339584254976022),(1222,131953878524016),(1223,26296202859679909463449626),(1224,26599578080272879938953242),(1225,720663362091008139),(1226,8892339564757392293904),(1227,67707557569739948162424879),(1228,55616491349509745386070151),(1229,11437373169657520209951),(1230,118211594109078),(1231,132506252337354),(1232,13893189786),(1234,8560329705974532849870),(1235,8966158070098450612428),(1236,1040450275608510671),(1237,1982623),(1238,129207784562858),(1239,124806650757288),(1240,118761685926023),(1241,11031603344631304355874),(1242,279794095952418218034696757270),(1243,279794095952431733781381193750),(1244,8486475169637500305608),(1245,2398324453952576544793),(1246,14362820694),(1247,10551929453568162258970),(1248,136903761952921),(1250,13208413754460270772294),(1251,61056435924611024069853206),(1253,1121523315976634537),(1254,9187577560622870356153),(1255,931005871798895159290219675704),(1256,133605160050823),(1257,123615100178952994481725446),(1258,1040455772965273766),(1259,1121530463808970968),(1260,129206710657163),(1261,13577366650333038239821),(1262,123709085573277),(1263,1013428677307007133),(1265,123708951314577),(1266,129206576603341),(1267,1013424279059169433),(1268,1612413468148555846),(1269,3579060207452397182998),(1270,1121528814205796553),(1271,1117026313418997970),(1272,12885426235),(1273,86871082917935),(1274,113260302041135),(1275,132506923425997),(1276,75264118786712700272099528),(1277,118211594518678),(1278,1121530461929537689),(1279,115462278439051),(1280,13577312602188029493265),(1281,1008919576832639023),(1282,1950094376806318112),(1283,1540340479806816278),(1284,12617969311018801094687),(1285,13208413754460270772262),(1288,1085496717980573866),(1289,15772278855),(1290,927847086958313519),(1291,75263602025646816876478609),(1292,972895731106177177),(1293,1085494518957547718),(1294,8966203116541158547657),(1295,1040450275608436886),(1296,132506990485703),(1297,2908499),(1298,102266662387880),(1299,9150679564477508780242),(1300,968361891486449817),(1301,1094504467595583690),(1303,103375628089503363965288518),(1304,87971601817750),(1305,113261375897744),(1306,810742502202261534),(1307,1085496168627437740),(1308,132506923581645),(1309,869298643206905995),(1311,8486430102296889712670),(1312,127008761258150),(1313,1094503917571063974),(1314,176478126538784),(1315,8486466157489234174016),(1317,1094503917638443174),(1318,1094492920508293259),(1319,108202661326189092844003375),(1320,7084346957107501006992),(1322,7674534665130150518817),(1323,1121528813467541680),(1324,73450730012249808406995078),(1325,1121498023584948377),(1326,12416606363),(1327,8486430115490425069607),(1328,65289927304997658451706002),(1329,123709286916241),(1330,8265069192108837552161),(1331,1585329197751590944),(1332,133605830893749),(1333,8892141388778314014750),(1335,65289410719586457463455889),(1336,132505379938449),(1337,15704998003),(1338,963853886832238615),(1339,1094503917571219657),(1340,7896044219949998620695),(1341,963870386419859479),(1343,1053929183887835183),(1344,9150620988537844391975),(1345,1089957980906864687),(1347,133605092442262),(1348,133606300901577),(1349,133605092892873),(1350,11437373169657520111647),(1351,1008919572671488031),(1352,11806425149670160719904),(1353,2398346975798534291481),(1354,837769598330101899),(1355,65289927304997659861041304),(1357,747805852612901954708832616486),(1358,4706091024657320857554778139656337),(1359,13208337187768711438383),(1360,13892796555),(1362,132505043869835),(1363,132506923573455),(1365,6862958997828122402962),(1367,132506923409578),(1368,123709085163665),(1369,1013428674152865937),(1370,123705595469969),(1371,14362001441),(1372,1013428677642494097),(1373,13577312602188029632529),(1374,64639512227615910957281337215088304154),(1375,1022632166377712273343293677590),(1377,1085495067438227601),(1378,1121520016233693344),(1379,1121520016233332893),(1381,102266997989522),(1383,1058470171139063982),(1384,129206173704365),(1385,1121528812594897041),(1387,1121530463271854264),(1388,1121515067961442473),(1389,1080950781652107311),(1390,1049431081818857606),(1391,128657893859424),(1392,1089984367172116511),(1393,12214689846),(1394,1085495067505139857),(1397,1085496717980688557),(1399,86869740740655),(1400,1089950282311655455),(1401,1085466478256726161),(1402,1080977170870698031),(1404,34155733428283682287116320),(1405,927843789497942074),(1406,927843788423381039),(1407,837748699420811295),(1408,819742003264143407),(1409,927843781712404511),(1410,1121528813870317752),(1411,11843201539279130247199),(1412,7674768860558251925640),(1413,240186664156269352916145717279),(1414,96722920708922994317451296),(1415,16107651184),(1416,65288783476248604570755222),(1417,7674566196924947456136),(1418,1035941176475836487),(1420,1121529912375025817),(1421,113643491624268673533354039),(1422,113259362353199),(1423,9150512907648506642489),(1424,65289853400915678606860424),(1425,9187311809207024689182),(1426,7600923335265207566369),(1427,65288783422209257534333078),(1428,2312457168028447847237399655628806),(1430,1008911880251736097),(1431,6862891410292029530143),(1432,1035941174596911151),(1433,1053921484755820575),(1434,128655343992862),(1436,1523819),(1437,15704768542),(1438,1982650),(1439,86871083286607),(1440,1008923972597653593),(1441,72542633411202530060918817),(1443,711652310518341665),(1444,711654513232846881),(1445,8855473044873370263623),(1446,9150422813660022513722),(1447,8265069192107898028065),(1448,927847080649941023),(1449,127007485648977),(1450,16645005492),(1451,16643981371),(1452,16644522104),(1453,131957167767759),(1454,1040450275608486038),(1455,58337459990950886725853323),(1456,14362239062),(1457,7896044216647773003834),(1458,1094492917622554763),(1459,53198934889711963091337350),(1460,136351925076083),(1461,711654511353274393),(1462,12281569311),(1463,8264843959342521901081),(1464,1094498418939207840),(1465,8966153571446625517768),(1466,9150593984536695742522),(1467,299615645461891771488432029721),(1469,1982647),(1470,7084387477404552478753),(1471,16309199026),(1472,114363102224523),(1473,12886425664),(1474,55616380669045303061651592),(1475,56825306493165181198278796),(1476,864778000343957537),(1477,58034269170230913495998497),(1478,1117026308049682566),(1480,1917111),(1481,1302574),(1482,113262181204015),(1483,96723215973969593341706272),(1484,47153494035810483368894497),(1485,888878731603387024313852297264),(1486,65289853522512868277403784),(1487,13577312604388730609711),(1488,12952657951),(1489,113262650966160),(1490,75264524642109967430238414),(1491,864776898683871263),(1492,616566986015657720641381187614),(1493,132506923409581),(1494,1932106369059119136),(1495,7600923336367873310753),(1496,132506990739661),(1497,48058970730734766980005920),(1498,8855364983771751915550),(1499,11806425149670160793647),(1500,12550373406),(1501,102812659343407),(1503,9187559539076260077768),(1504,113262248509494),(1506,9150593953745940783137),(1507,8264961087019841667105),(1508,1121528814205796521),(1509,62266173684730159453765679),(1510,1950076232918056982),(1511,1089966774986334239),(1512,1013398437515722768),(1513,1531950),(1515,1090000316399501390),(1516,16241279006),(1517,16241279009),(1518,7711567773113227837576),(1519,133053457252382),(1520,435803256506617749804300730504),(1521,86321931624585),(1522,96718677764131256539545629),(1523,1585333595797717017),(1524,12618117929806504124441),(1525,10551929459065653248025),(1526,1085497266461343889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9e1bc8377054d 0x1404322c6450f75 0x13044a28b89056a 0x18a41a68b3b0cde) (w 0xad459945018c2a 0x1e1c54986ed128a 0x26fc01246bf8222 0x18b423b85eb13a2)) (q (w 0x1792365c35d1146 0x224c09d84d30096 0x12e31786350bce 0x113c1d083d30c7d) (w 0x4e409d84d109a6 0x17b42f585e70cd2 0xb4c0da876d157a 0x91c125804b06b6))) (q (q (w 0x1b3c01486cb048a 0xfc35f87f500b2 0x1f1c3ff874d0696 0x1c241968a930dda) (w 0x12e08887870252 0x24d423a839509c1 0x53401280b3087e 0x14045c885b1137e)) (q (w 0xe8625189d08277 0x16c43d9804b1031 0x4c431c85011722 0x1602025c6290266) (w 0xf4e2d884e1096e 0x22fc36a84a9146d 0xfc128824f091a 0x9141e984ed0696)))) (q (q (q (w 0x16b43dd86291722 0x1f82127c5b10096 0x15741fb806b11c6 0x113e2f888d90b5a) (w 0xdbc1cf83a3145d 0xd2c3bb436f8a1e 0x2c14409836f089e 0x18e42d8856b09da)) (q (w 0x17bc32f81330262 0x17ec32b82d10b2a 0xca419285f70d16 0x18a4094870f06ba) (w 0xd7c16c8759100e 0x16b43dd85eb0c5a 0x12bc26887fc8653 0x93c1e9832908ee))) (q (q (w 0x19a428083a1004a 0x16b43c7813b0bd6 0x4c431c8b910096 0x16c408886290266) (w 0xb6c127835e8653 0x1eec28083290dea 0x1e3c09d85eb0c5a 0x18e45c8804b0b5a)) (q (w 0x44431481330262 0x15f423b891c849f 0x752194c43f13a2 0x121427781f104a2) (w 0x11340478a0908d2 0x185c34e8603050a 0x263c0f685fb0bee 0xca401280c7151a))))) (q (q (q (q (w 0xd7c1ad8227064a 0x18b4127882505ba 0x17ac42285d10cbe 0x1d64403813b0bde) (w 0x16b43dd870f0f1e 0x16c42b58b910096 0x4a408883030a02 0x4cc09886390026)) (q (w 0x13742cd404b8c52 0xd04025413b88ca 0x2b8c3c341d58c52 0x164c0e0821e83db) (w 0xd2c25d845d008e 0x16c42be894f062e 0x2ae436a40478c52 0x7c61a5803f00b2))) (q (q (w 0x2d040f88be90de9 0x87e2308a0908ee 0x2d0424381f10de9 0xa8a0f8c46108ee) (w 0x2a344cd859b0032 0xd043dd42278076 0x26fc0f8822705ba 0x19742fa86270d42)) (q (w 0x10bc21d821f0cca 0x16c42b58825008e 0x75431483030a02 0x11e3e78b9103da) (w 0x1f820f8c3bb1055 0x16436a806b0662 0x25dc270858b06f6 0x11c0ea85810afa)))) (q (q (q (w 0x18a41a5803f0b62 0x89e50383f2843f 0x204c548862d0cba 0x42c437868f0cd6) (w 0xfc06380590daa 0x18a41a087bb0696 0x1b541df864a849f 0x8440dc80591342)) (q (w 0x1f840d9834b1132 0xc5c02c86d500d6 0x111421d824f0632 0xd2c01f821f085e) (w 0x18a428085b1008e 0x2e440f681d508c2 0x18e41c3837a808f 0x21bc5c083f30d1e))) (q (q (w 0x10ec222806b0fb2 0x21bc11342118b62 0x1ac31687d90cba 0x84418b831906ba) (w 0x14042d8842f0876 0x7b406381d50c52 0x84602385ad1722 0x1174270806b0b89)) (q (w 0x16c4108857d0b02 0x153a108c0470b5a 0xfc41df85e30466 0x1ac3ec841917da) (w 0x84412282511026 0x16b40ea86290f66 0x2ccc3148341008e 0x18a45e980470b5a)))))) (q (q (q (q (q (w 0x249c1de87f4808f 0x213c4c18493102e 0x25dc22e89a708ee 0x7b428086150096) (w 0x15f42c1893509c2 0x2e440238025087e 0xef43fe41d58b62 0x260c2498825124e)) (q (w 0x11744d38477109e 0x7b4280804b12ee 0x15f42c1893509c2 0x2e440238025087e) (w 0x18540ea85ad0b62 0x12e56f87fc808f 0x75640b85ad1049 0x18a4023834d1675))) (q (q (w 0x8462408a44808f 0x1c5a10fc4810779 0x8441ad42278d2a 0x1af2119c71b0e46) (w 0x266c192803b0032 0x189c1ad89bf151a 0xef200cc6370bea 0x18ec1f8424f85c2)) (q (w 0x28fc46842a39066 0x1c84397872b0e4e 0x1ff42d787988633 0x20dc58a84f08653) (w 0xe1e5be879886df 0x1ba21cfc58b09f1 0x1cba1d1cb4916de 0x8721e9c72317ce)))) (q (q (q (w 0xa4c2c0444d952a 0xa7435e444f8886 0x12165e287b888c3 0x1cba249c0811209) (w 0x3043bc4227844e 0x1ed416e881c8183 0x97c51944a98f12 0x13760668b8484bf)) (q (w 0x9641ae84070c69 0x1bfc19687a684b3 0x98c210432d9196 0x14d4116853c84c7) (w 0x4b4095873e845b 0xb0c4558468880f 0x13b65a587da8843 0x13be3c280c70e4d))) (q (q (w 0x27aa27cc6490ef1 0x15245124501817e 0x295c2d489ed03f6 0x14741ba894100da) (w 0xfa43d5450f8c52 0x19a431b864d06be 0x10f229ac4d30cea 0xfa43278931149e)) (q (w 0x14d416f8b4f06a2 0x2a2c4de8b150652 0xfc1dd850d07ee 0x180426d867b0ac6) (w 0x2844118825d15a2 0x7ec512822904d6 0x18a428e8b3d05a2 0xd4c1e741fb848a))))) (q (q (q (q (w 0x17402d803f0463 0x9ae36a87e104bb 0x181c2b481fb0b51 0x18a428e8377074e) (w 0x10945728a2483f7 0x14d628e837715a6 0x16bc361825d0f29 0x14d40fd826b84d6)) (q (w 0x15a41b085a883f7 0x14741bb83a70c0e 0x143c29a81fb04d6 0x293c3c741fb8c52) (w 0xd4c2d7803f0fc2 0x19a426880ed070e 0x118c330865d10ca 0x15f426d8b15085e))) (q (q (w 0x29a42868329137a 0x127c1d382e9055a 0x273423b84b10956 0x163413085a10b46) (w 0x2cf428e862903f6 0x116441786b483f7 0x132c1f08bb084c3 0x16844a285090b16)) (q (w 0x2892135cb3d04c2 0x162c2c6837b1756 0x9ac28f8629167a 0xd7c4b386e085d3) (w 0xdbc0a9862d0cd2 0x38c02189bd02a2 0x9d41aa8aa51286 0xbb411f821d14b6)))) (q (q (q (w 0x2abc122836109b6 0x14143528bab1472 0xca4289850d0a3e 0x2cf4314826b128a) (w 0x1b0a071c2d103f6 0x16bc0a9879111ca 0xbfc01a8b1d020e 0xb1c168836115e6)) (q (w 0x2b2c00382c5055a 0x79c17d8b2484eb 0xbb626984cf07d2 0x159c1318275007d) (w 0x1a1c32982ed07ee 0xeec278862d0cd2 0x24842028b1506de 0x11c404e8549004a))) (q (q (w 0xab41628acb01a2 0x15542be84db058e 0x38c1bd843b08be 0x142428f85050b4a) (w 0x251419485130a1a 0x2cf431482e904d6 0x2c5427540e383f6 0x25dc21789bd0a1a)) (q (w 0x8745c089430086 0x28e455784db047e 0x150c417837b15a2 0x38c23b84590772) (w 0x18a413585050a26 0x133a071c1fb167a 0x1b320fdc4d11686 0x5c438387af02de))))))) (q (q (q (q (q (q (w 0x1bd42d786de82e3 0x63c0fd87aa843b 0x259c26781790802 0x1dfa11fc483099a) (w 0xd441dd87891056 0x10bc1e781230976 0x150423384630176 0x8fc334864d0cba)) (q (w 0x38c26684830996 0x259458a837706ea 0x26f41d48629075e 0x163451285191512) (w 0x8742918b3d15ae 0x7ac2178492847f 0x98e59e856b08d2 0x18fc13183d113d1))) (q (q (w 0x26fc1e742638c7a 0x1b0c0f58423011a 0x191c45e84030caa 0x1a1c1e885f50ca6) (w 0x19f40e184f10d12 0x1e6c3d0879504c6 0xe7459c8b3d0ad6 0xf3a135c469087a)) (q (w 0x191c4c5840317a2 0x1a1c1e885f50ca6 0x19f40e184f10d12 0x207c3f0870f04c6) (w 0x11f413585af100e 0x2cf42b5836b08ce 0x2fc0a9839d1672 0x1602135c9bd087a)))) (q (q (q (w 0xafc2c2827b096a 0x72c33f85cf05aa 0x13d426d84e50386 0x189c432882d09e2) (w 0x2fc13586650cc2 0x38c59e856b087a 0x13044de8b390c52 0x9d61a883ce84d7)) (q (w 0x259433285f50bfa 0xd3c01f83a9075e 0x4e438042ad8c52 0x177c07582e3054a) (w 0x17b42f780270bce 0xf3c0ce85fd00de 0x7ac046808506a2 0x19fc2e785db0c7a))) (q (q (w 0x70c0e481cf0cfa 0x20b427884f509ca 0xe7459c8b3d0ad6 0x11a41a18153043a) (w 0x1b542d786c280df 0x20a42188a01010b 0x114c2fe83cf030a 0x20dc31b85f50d22)) (q (w 0x1414156806f0d12 0xea44b28b150a1a 0x88428c8a89137a 0x54c291858d144a) (w 0xd0c1d783b309b2 0x2cf4314834f007e 0x23605d827480df 0x130426c826b00de))))) (q (q (q (q (w 0x38c10e823f0652 0x2c5428683b30a0a 0xea431483af12ca 0x88428c8a89137a) (w 0x2cf456b858d144a 0xd445ca406f8a46 0xebc4b2834f007e 0x11a205dc3a90c52)) (q (w 0x6e433183cb11ce 0x24405980cf0d0e 0x734087810d09ea 0x132c01f817d0246) (w 0xddc1ba888d06a6 0x1f841e883728123 0xa142d78807103e 0x7ac32b865b0c36))) (q (q (w 0x2a34161829d011e 0x119c22486890c4e 0x31c343866308d2 0xb4c13e82be811f) (w 0x1f843dd8263036a 0x112421e85af103e 0xca209cc46908ce 0x191c36183ff056a)) (q (w 0x1e543c889db1576 0x2ce409c87a70f42 0x11a42338449073a 0x201c2d7879a8273) (w 0x194c0e5813882fb 0x1a1c04786910c4e 0x70c278836f0d12 0x1f84047c2630cfa)))) (q (q (q (w 0x2cf42b58759103e 0x14341ce817d1672 0x2c5423484670892 0x1e5209cc43d018e) (w 0x16bc39c87a1011e 0xdac23384490272 0x2ce459e856b08d2 0x2c54286839d02fa)) (q (w 0x23e4de843d018e 0x24142c080990125 0x13c426d822d096a 0xd14047866110ca) (w 0x2441e78b95007e 0x88403780bb087a 0x2c5456b858d144a 0x2a242868965137a))) (q (q (w 0xebc1d483b70a46 0x2cf428283b30a32 0x27c2037c62901c6 0x23e10e838702f2) (w 0x2c544de849f104d 0x18a459e837d109a 0x24e1e58a4c8123 0x16a205dc8a10f29)) (q (w 0xffc587413980de 0x87419489bd0a02 0x4e425884ab093e 0x2ec037809101c6) (w 0x197404684668273 0x7ec10e89bd0cd2 0xd0c23b84b1093e 0x24407183290b52)))))) (q (q (q (q (q (w 0x4e421e80bb00de 0x2464a085a8811b 0x1bc04889690119 0x14e2037c62906ea) (w 0xa542a883511556 0x149404e81bf037a 0x10ec22e85a70afa 0x142426f837b080a)) (q (w 0x2792046c3c50b0a 0xe32046c08d07b6 0x2cf40468091905e 0x236037862901c6) (w 0xc7a09cc459177d 0x2e520c2c7bb091a 0x2c3c1ff8185068e 0x16bc38780bb0652))) (q (q (w 0x10fc2518470830b 0x2cc063821d137a 0x45c19686211526 0x10f41e78b2d0f76) (w 0xfc1a78353068a 0x2c3c1ff8b3d030a 0x16bc38780bb0652 0x234071806f0a12)) (q (w 0x142c1268676830b 0x6f61a38790833b 0x1e9c1a9803f17ca 0x299c33a86370dfe) (w 0x25f40de41c9961e 0x73e1a28afa837b 0x3be08a811301dd 0x171c07782370c41)))) (q (q (q (w 0xd3c21e82d3036a 0xd6c12b8255007e 0x1e44196835d00d6 0x1ce41ff817d039e) (w 0x19d431b86ff0f26 0xf3c05d832914ce 0xca458781c901df 0xd1c1e741158176)) (q (w 0x5cc0ad87910393 0x61428486ff022a 0x1bc0718329011a 0x11744bd8948811b) (w 0x2cf4265843b08b2 0x251428480e30c52 0xc1401c81a4822b 0xb0415e80bd0616))) (q (q (w 0x1d6c0e6819d0442 0xbe421e803f043a 0xd0c1a282f305f6 0x17a4313869f0f76) (w 0x5f453386750c6e 0xe616885af0f9e 0x1eec0c2c2fb0439 0x2ec01c817302da)) (q (w 0xf6c515850d014a 0x23408a83c307c2 0x14244a2870f0652 0x38c5878629167a) (w 0x5840e440398b5e 0x54208ac2fb043a 0x15ca0cec12301e6 0x1540ce8145045e))))) (q (q (q (q (w 0x1d6c091819d8062 0xbf417a83cf0daa 0x1eec047816702f6 0x4561948153022a) (w 0x10f405a82ef0439 0x18403380c50b96 0x6d42e382310c42 0xc1c18d831d04ae)) (q (w 0x2be41ad835f007e 0x16bc3ac87cf02fa 0x19d431b83ff05a2 0x1ac0e440b594ce) (w 0x2d43dd8345007e 0xca42d78b0f022a 0xddc1ba80e30996 0x2d605d803900de))) (q (q (w 0x316211825d0da9 0x2d425580bb0b5e 0xcb454941158072 0x66c15a87bb043a) (w 0xf3c08b805b0daa 0x130438780bb022a 0xe405a84ab0b5e 0x1ac06283ce822b)) (q (w 0x45421e834f007e 0x16bc05d80b50956 0x18a401c89690072 0xd1c5d987908073) (w 0x2c3c3148509056e 0xb44194803901c6 0x137c09c40b5811a 0x10b4419858510de)))) (q (q (q (w 0x38c59e83c5014a 0x18dc0de40c58c52 0x31405d8a670cea 0x38c58780b50dfe) (w 0xb4419480390f4e 0x6143c840b5811a 0x4e60b9816d022b 0xbd4361819d1449)) (q (w 0x1e44047817b05fa 0x1bfc2848123068e 0xe405a81530272 0x452047c08d0652) (w 0x73a05ac16702c2 0x188209cc62912d2 0x18403380810006 0x2ec39d80b307fe))) (q (q (w 0x151404989fb1362 0x18a459e849f087e 0x1e4c39c80e3161e 0x23404783cf016a) (w 0x142426281370652 0xec00a416d8072 0x18dc2fa85e112f2 0x29e45b189670cea)) (q (w 0x5f410e816d137a 0x2d416887930e72 0x4e43c88329079e 0xe4046808f0a12) (w 0x95c04585c8830b 0xd6c1af82bf064e 0x1e52045c6370c4e 0x67653384d30a62)))))))) (q (q (q (q (q (q (q (w 0x19d42fa808b0299 0x5b44de80c7033a 0x5f43148b3d0ad6 0x2d416887a70e72) (w 0x4e43c88329079e 0x38c587808f0a12 0x884177843d0072 0x61417a82fd144a)) (q (w 0x314077408b811a 0x23c1e780b50116 0x38c5878329011a 0x2bfc01f408b8072) (w 0x3aa046c3450336 0x6c415085d9004e 0xafc08986bd0b82 0x10f410e80b9051e))) (q (q (w 0xfc361834f056a 0x2e5402d806100ce 0x187c2ef89690176 0x25f431686310bd6) (w 0x2cf42b5808d0f22 0x1e9c3c987390c52 0x12fc4a083cf073a 0x1bc16884c10dfe)) (q (w 0x9e01c808b128a 0x1b0c4b4825d0175 0x250431480270846 0xe40458945097e) (w 0x5bc0b48114804f 0x9c0a984a50d86 0x25144a086ff00de 0x22c26084bf097a)))) (q (q (q (w 0x16341c440278072 0x69c1b68b288073 0x1c3a037ca4f00c3 0x41a045c6ff0b5e) (w 0x8b2046c0290302 0x2ac456340398072 0x2d615a8944811f 0xa9a062c0290ae5)) (q (w 0x132426b8a63084e 0x132420b84d681c7 0x16cc38c40e381c6 0x434159810681d7) (w 0x45613d804681df 0x1b0209cc4ed1321 0x1c2a0b6c77b02c6 0x1eaa0acc72b02b2))) (q (q (w 0x1c52c41818aae 0x16c41458046830b 0x15f452e85a4833b 0x23bc2c5843b08b2) (w 0x6c61e284110c0e 0x1c1a0dac4df013d 0xe9c1bd41bd82d6 0x80c56e41c988b2)) (q (w 0x1b440b1872a839f 0x5b438b41fb8f6a 0x216c53b837a82db 0x8c60678150845b) (w 0x21b411bc5090ee1 0x16438e423f86ee 0x976228810684ab 0x98e379815f0e5d))))) (q (q (q (q (w 0x52135c349004d 0x115c12e427580be 0x9f6128840a84bb 0xfc1a88059079d) (w 0x2944378085069e 0x8fa150cb910692 0x2e441a482a106a2 0x2d540e083c08543)) (q (w 0xd2401384450afa 0xa840d58b7b0522 0x16d44d68666854b 0xb3a153c1af0e76) (w 0x2d5444281bf03b2 0x11142c4857d09be 0xa9c1488047004e 0x2cf41508349054a))) (q (q (w 0x12dc49c41d98692 0x137c43683f10792 0x7641e38b9104ee 0x25c49041d996f6) (w 0xd3c0c342918136 0xf141a482a1035e 0xf220c3c1d90522 0xca2150c27709be)) (q (w 0xfdc48f82a58c42 0xf3c5c48111008a 0x37406b892f0126 0x2cc1a483430542) (w 0x2cf40c383c503b2 0xb340ec40d78692 0x184a06bc0d7008e 0x3765c48b2d032e)))) (q (q (q (w 0x23220c3c45b1361 0x14a20cbc4ff0402 0x21d20ecc3b70406 0x11b44824201912a) (w 0x147c35142a1930a 0xace0bf8992855b 0x260c1bd839f08dd 0x38e0c880e2856f)) (q (w 0x16c20f7c34b03dd 0x8544a242c59242 0x1c542dc8822842b 0x5e41738491077a) (w 0xb1e33987b70de2 0xd3439680b904e9 0x1f2c3aa826b0f16 0x9c0bc87731006))) (q (q (w 0x1edc19b86730f6e 0x17d42f080270ce6 0x5e426886750c6e 0xd7a135c6730f6e) (w 0x1cb416d83810476 0x189c1a489ab0f16 0x1edc0bc87730c6e 0xa0a11dc0270ce6)) (q (w 0x20344a3806b06fa 0xb6c28285130172 0x26ac3c582890e5a 0x1edc3b98349055a) (w 0x2f5a13ac6f10ce6 0xfdc13a881b14ce 0x11dc11d867509a6 0x5e42d8802704d6)))))) (q (q (q (q (q (w 0x208433987b70de2 0x26ac541423b858e 0x1dd43ee426b8ee6 0x9ac11d87f90456) (w 0x1645ef422b8b62 0x8ac4a282b50da6 0x2f92115cb3d0ee6 0x134c33a88230c6e)) (q (w 0x2f6c3fc877307ee 0xfc433987b70456 0x2f3c3ee85b1078a 0x259405488348457) (w 0xf1428483750826 0x1c345708b3d0b62 0x2a63b985530456 0x16c2115c141021d))) (q (q (w 0x1204233423b814a 0x8ec570426b86fe 0x1064570423b8ee6 0x2a440d87730476) (w 0x7bc5ec877315e2 0x7be17082c08153 0xae211dc4870a5d 0x6644f3427585ea)) (q (w 0x1bd42d686ec8507 0xab61a6821c8513 0x1b9215aca8b1289 0x209c4a28383081a) (w 0x1a1410e82ad0db2 0x28e446042c78852 0x290c05442cd89be 0x1ba41568b46859f)))) (q (q (q (w 0xb561a0821c855b 0x1b82173c9350151 0xb1a16ac2ad05aa 0xbb653d82e98172) (w 0x2512177c5810151 0xba453a42f39512 0x11c44085b085d3 0x2a217cc00b000e)) (q (w 0x2d45c44185830a 0x1f6217dcb2d0c26 0x1ac17ec7e10b5a 0xc6e2d6880885ff) (w 0x1ada18ec2ad0dc1 0x1b6218fc6bb02be 0x5d618f817502c6 0xc7e3d089c50f39))) (q (q (w 0xcde513858f12f5 0x2a21aac6010151 0xa2c0544361887e 0xdbe2bd80a88517) (w 0x2a21b9c57d0151 0x15ac2c8437589be 0xe2644080a88703 0x2a21c6c5750151)) (q (w 0x10dc054439d8aee 0xe9e21d80a8873f 0x2a21d4c4450151 0x15ac14c43af8886) (w 0xece2c580a88533 0x2a2149c2930151 0x15ac27143b7925e 0xeee4b180a88773))))) (q (q (q (q (w 0x2a21e0c9ef0151 0x287405443d1944e 0x100e22a80a88803 0x2a2164c2c90151) (w 0x17740544405904e 0x108e2a280a88817 0x2a2213c93d0151 0x21a405442af855e)) (q (w 0x10b644780a88853 0x2a2218c8c50151 0x218c05444378ed6 0x10fe4e880a88877) (w 0x2a2221c53b0151 0x250c05442198432 0x83e10780a8888b 0x2a2224ca8b0151))) (q (q (w 0x1ac40544451950e 0x11563b080a888a7 0x2cf222dc97b0151 0x2dcc054447d8ad6) (w 0x12465b880a8891b 0x2a2223c56b088d 0x2e34054449396ca 0x27e04f80a8893f)) (q (w 0x2a2252c9a70151 0x292c05444ab92b2 0x106e20d80a8896f 0x2a226fc56b0b61) (w 0x155405443a18742 0x13962b584f889c7 0x2a2049c0930151 0x113c05441b18362)))) (q (q (q (w 0xe601c80a8889f 0x2a20dac1b50151 0xadc054422d845a 0xa8615080a8856f) (w 0xa5a275c9610151 0x61c05442978ad6 0xb162b582c4830f 0x2a2276c5030151)) (q (w 0xad405444f196fe 0xb3616680a8856b 0x2a2179c2f30151 0xcdc05444f59632) (w 0x1c8c430855a8153 0x66417443378e56 0x13fe0ad887689f3 0x1d2247c48f0efd))) (q (q (w 0x4c439b4501827e 0x22e421f83b70266 0x7b421687850b2e 0x13341fb87890f1e) (w 0x10643c683db105e 0x10f43b4877f0e26 0x8e44b8878f0b56 0x10644b7442d8e2e)) (q (w 0x1e245f286fc8a07 0x18dc43784190986 0x134c02c86750d82 0x1e3c1a0877b178e) (w 0x247c3c1842d004e 0x10b63b2871707ee 0x130e0b0817910d5 0x54403b804d0195))))))) (q (q (q (q (q (q (w 0x1bf427f87828a17 0x55c05a86c089ff 0xd1c38b81550dba 0x1b720aac4ff0dfa) (w 0x5bc360816b016a 0x5543bd81730f06 0x117c08441558dfa 0x129c115410986f2)) (q (w 0x2f1c235877a82df 0x8ae0a981050196 0x11ec2858bc70ef5 0x5bc11580ab027a) (w 0x1dc03e8057009a 0x2f1a0b7c15502a6 0xd9439b877b0462 0x54c09f813d014e))) (q (q (w 0x54c5ee8155009a 0x2c84531407380e6 0x54c1ef8073094e 0x54c5ee407382aa) (w 0x2f1c1a6843c8457 0x2ac23d877b06f3 0x1cc03a8ab50456 0x1ce0aa815302de)) (q (w 0x54c178847b17c1 0x2492081c10301fa 0x5be03a807714e2 0x1da04ec09d06e5) (w 0xde2115c153105e 0x1dec1158057094e 0x154081422b82aa 0x1cc0aa822b05d6)))) (q (q (q (w 0x4f411887368207 0x54c0658107014e 0x8ae0aa804d0206 0x1dec1158ab5178d) (w 0x1cc0aa805505d6 0xbae26381548457 0x2e1c1bcc22f067d 0x48403a834d0562)) (q (w 0xd5c1758bc70196 0x8ac081815502a6 0x1d2065c07301e6 0x54c17882b188f6) (w 0x2e1c117816e85d7 0x2f1c067811f06a6 0x32c03a807714c6 0x54c07982eb0ef6))) (q (q (w 0x1ce115807302aa 0x1dc5318a31178d 0x1cc08380ad0456 0x1d60aa810302a6) (w 0x3bc03a82b10ef5 0x54c081822b00e6 0xc4284815480e7 0x103c247407380e6)) (q (w 0x5ec3c1876f111a 0x1b040aa877b02da 0xd143af407580e6 0x1dfc03986c100ea) (w 0x1e0c0b288768197 0x32c4ee86c10207 0x32e03a807302aa 0x32c08184c90505))))) (q (q (q (q (w 0x1cc360815500ea 0x1d6260815480e7 0x1e0c03984c30db9 0x644559407380ea) (w 0x132420784d680eb 0x277a065c1930ede 0x286a081c18d07ca 0xbdc006411f9442)) (q (w 0xed4237415585e2 0x6f20b6c07710f2 0x226c3d7418d82f2 0x1c8a0c6c31d031a) (w 0x23642ac41919692 0x64e54882510c66 0xb9c04f809908a1 0x7b204fc4270133))) (q (q (w 0x260c21f873713b2 0xb9c149836112ee 0x11ec0cf41bd813e 0x7430e807700f2) (w 0x5340598475127e 0x4bc2f5871700e6 0xe8423b84d10cd2 0x10c41ed83e3087e)) (q (w 0x44409481330996 0xd8403983c1037a 0xeec266809f055e 0x10c421f86850f06) (w 0xf0203cc09f0266 0x1e41b083bb037a 0x2445e0843c80f3 0xfdc3108716833f)))) (q (q (q (w 0x44439b88cd025a 0x13843c189210522 0x1cc21189a9128a 0x2cc21f807906c2) (w 0x10f20dec19f09d6 0x10fc04b873713b2 0x8ae1b0819f09d6 0x1ac3ae834b0879)) (q (w 0x36438b81bd0efe 0xedc1e58079035e 0x67c21f84eb0456 0x136c34b407983da) (w 0x6f60e484de833f 0x1f4a115cb990e7d 0xb741ad41e783ce 0x4ac096873a845f))) (q (q (w 0xcb419187ba8527 0x846108822e8563 0x2862175c2250419 0x2e2c3a54323893a) (w 0xed6491835c86af 0xfd21efcb411049 0x394010c021096a 0x1e421f2c0d70136)) (q (w 0x242a158c2b1065a 0xd82196c3e508da 0xcb619683e509be 0x26821f2c1cd1369) (w 0x920a7c32d029e 0x2cc1be846d08d2 0xd34153440f885e 0x84196809b0356)))))) (q (q (q (q (q (w 0x841e3814e8043 0xf1c09384ba8043 0x53e010846e8137 0xf5204dc0210135) (w 0xcf40068ba304da 0x49c0a28bdd0676 0x3f407d884f00a6 0x3840c580e501ea)) (q (w 0x3d604d8343000a 0xbc07dc09b1745 0x3f61a1800501c2 0x101414c83810571) (w 0x1341a282788533 0x2d7c51d814500a2 0x3840c580f901fa 0x55207ec343000a))) (q (q (w 0x62c07e810f12a2 0x3d41a1800501c2 0x96c0c78a3281eb 0x97a07ec18b06ca) (w 0xd9407e800d032a 0x2ac079809b0316 0xd0c00280e101ea 0x4fc48c80fa81e7)) (q (w 0x3d407880f31476 0xd0c00280e10316 0xbc21540f1824e 0x50c08740338066) (w 0x15a42a3884f0066 0xd941d289810aca 0xce0c582f704de 0xdec4dc8457021d)))) (q (q (q (w 0x107c4fa40f3909e 0x145c290820301e6 0x62c17b826f0066 0x512019c345007e) (w 0x213c02980f3824e 0x2ac00281cf0a66 0xd4130853280a7 0xeac14c4035800a)) (q (w 0xd41bb84a1021e 0x3405580531116 0x2d7c1a0827304d2 0x3651d818b0686) (w 0x55413480511795 0xfc019800d01f2 0x62c04d80f1068a 0xd0c00280e501c2))) (q (q (w 0xce4c18a60801b 0xd6a01ac0bf03dd 0x31c1b540518ea6 0x845ae40538f7e) (w 0xd3438e40219352 0x1f3a05fc06b0137 0x260c01040e58b5a 0x2cc31040f18c0a)) (q (w 0xd2c2d7879281eb 0xaac11640f98f9e 0x11641f640fb86ea 0x43e03587bc81fb) (w 0x110a09fc5af0f9d 0xdd42008a3903a6 0x841c780fc8287 0x3e43b1810f078a))))) (q (q (q (q (w 0x1f3a07ec0e50f8e 0x100c4ea41558b56 0x266c546827b038a 0x1ea415587cd05ba) (w 0x5541a0837508a6 0x1994313806b0f7a 0x3f43df80c706d6 0x3e43b1813f0f26)) (q (w 0x3f607287c70576 0x28e41bd418b8136 0xdd42008219031f 0x73e0c580e50f8e) (w 0x47c51c83bb06f5 0x47e07287c706ea 0xe5c25b83eb11a9 0x261422a851709fa))) (q (q (w 0x10dc0ee844d01a2 0x74e2a4854706ea 0x2a434183a70081 0x8b416481d3037e) (w 0xaec1a9811f0a8e 0x1f1c1ba80fd0e3a 0x16cc0e7818b01ca 0x1041a687928083)) (q (w 0x1422020c0fd0e3a 0x1e4a07ec3c50d02 0x3d449c411f827e 0x4d404b89fa81eb) (w 0x3f4490804513ee 0x4bc12a404586c2 0x1ef420c886d0d8e 0xda41b383f707d2)))) (q (q (q (w 0x29405f87bc812f 0x47c3438653012e 0x7341b3836d09ee 0x1043e280f90ec6) (w 0x10407287c68083 0xdb41b389068083 0xb040a4809a812f 0x23c3e040bf85ba)) (q (w 0xbec0b181670d8e 0x3f60a987a90e3a 0x1ac02980210f79 0x20dc04b87c50cba) (w 0x21b408740538136 0xbbc25c84548137 0x26c1ba83110626 0x1d8c07287c70e3a))) (q (q (w 0x1cca04dc34d02aa 0xd7416982d90446 0x175c43880fd06be 0x1f1404b86890c6e) (w 0x1d043e1834d0136 0x1ea412883030002 0x1d8c07280410f92 0x189c05f8874812f)) (q (w 0x7344e286890c6e 0x1043e4836d06ce 0x212c2cc409b85ba 0x171c28282a90ab2) (w 0x1f0c0e281c7096e 0x3f602087c90e82 0x14143638a9d096d 0x156c2ac83f700e2))))))))) (q (q (q (q (q (q (q (q (w 0xaec05f862311b2 0xdd402087c904a2 0x1f141aa853f02a6 0x17fc07e87630136) (w 0x88c1aa820d0a7e 0x9441818001040e 0x1f1416e80410f92 0x63b187c70136)) (q (w 0x1a0c37181f5164d 0x141423b80e9096e 0xdbc2c185990b36 0xb0415e80b304f6) (w 0x21140a983750576 0x16f43e740bf8ba2 0x2fc0e284b70a0a 0x183442888450d22))) (q (q (w 0x1b8a07ec0410f92 0x9ec08682bf01d2 0x11dc22d836f081e 0x197c2cc859d0b06) (w 0xdd415d88450ba2 0x1f436340e982a6 0x1a4c2ae83f700e2 0x14140ec81ff01d2)) (q (w 0xb3c25b88c9032e 0x407e823d038a 0xb7402087c904a2 0x1f3404d87c506ea) (w 0x60a987c70ec6 0x65c28281d901d1 0x2fc0e282cf096e 0x94400083590c62)))) (q (q (q (w 0xdd416e80410f92 0x1d8c3e6809b0f8a 0x16dc3e740018f8e 0x1043e485990ab2) (w 0x8b4029407d8f9a 0x71408e820707b2 0x236403e8505096e 0x18c43198851108a)) (q (w 0xdd4000835f0c5a 0x1f3416e809b0f8a 0x1f243d48251012e 0x1d8c07287c70082) (w 0x608f834102aa 0x1252020c375159d 0x2029c021071e 0xea4490400181f2))) (q (q (w 0xd2c04f407d836a 0xd4438e409786ea 0x1df406b87bd00d6 0x607c87630002) (w 0x3d204dc3a709c5 0x6c405240bf87ee 0xb2407d82cc81cb 0x3d6538856681d3)) (q (w 0x3e63728beb0fa1 0x70446f8297062d 0xf8423e83490aa2 0xfa07ec4df0a72) (w 0x47e1a5810f9776 0x4be3f085ab08fa 0x11f209fc24b0b9d 0xf1408541498696))))) (q (q (q (q (w 0xd3439885ab09be 0x52401f85ab08fa 0x526220899c8217 0xdec07e83e7025d) (w 0x137c09989d9086a 0x3f623e810b0b56 0xd2c06d8aef007d 0xe2c4b484730fc2)) (q (w 0x22744d8843506f6 0x243c26f85ab01fa 0x1f8207ec47d0216 0x16ac07e81bd023e) (w 0xf8429c40fd88fa 0x3f607e810b09be 0x43a085c57908f9 0x137c23e80fd042e))) (q (q (w 0x219c3f0410f8b56 0x16ac48781ab021e 0x137c23e80fd0436 0x1f8408580fc821f) (w 0x16ac26f810f078a 0x36c06c889c81fb 0x11f407e8bb88217 0xf141db40fd8b56)) (q (w 0x47e47489fa821f 0xb0c546803b08c1 0x42fa8627137e 0x1b140ae871a825f) (w 0x10da0aac1750dc2 0x13043fe416386ea 0x5e40c5c70f02eb 0x5840ba41b182d6)))) (q (q (q (w 0x6c43dd83470e62 0x5d41a38b6a82eb 0x1b520bac1b10f76 0x5840ae87fd01c6) (w 0xdba0aec73116d6 0x11c1ba84b711e6 0xafc160827b038a 0x18a20d8c5d1108a)) (q (w 0x8b450f41b58266 0xd8423a41bd86f6 0xe7c23841c7872a 0xb9a0dec22d037a) (w 0xf6422284510a9a 0x6f61ba81c7037a 0x13520e7c17f0d5d 0x22d40a641d38906))) (q (q (w 0xd3457a41dd857e 0x7fe1a581ef807e 0x71c00f8395059d 0x71e1a6872a803f) (w 0x80e09881330c81 0x7ba103c131161d 0xea4587834b1242 0x6cc56d420d840e)) (q (w 0x1174270834b007e 0xbbc10683cd06e6 0x2c58783890752 0x2c3c1a68207000e) (w 0x11a10bc98d041b 0x286103886d0142 0xb1210cc0cd13f5 0x7bc10682070142)))))) (q (q (q (q (q (w 0x6f2050c2170696 0x73401a41ef81b2 0x8360668470840f 0x172a105c0010415) (w 0x42e642178002 0x9560008642847b 0x274a12dc0010db5 0x449d425f8002)) (q (w 0x69600081a484c3 0x1af2001c0010005 0x424542698002 0x56000801484df) (w 0x62024c0010091 0x10343ed40018002 0x5401d814c8033 0x19d431b85f50bc2))) (q (q (w 0x1e2437784d111fa 0x2cc06f80d50066 0x1d44400845112ee 0x10fc23b80a106c2) (w 0xa3a019c167028e 0x207a06fc16712ea 0x1bbc1d084a9062a 0x444094870b01be)) (q (w 0x1fdc1a087b50066 0xd243c4843f08ee 0xf1c0ff4033838e 0x37e10186410976) (w 0xce05083610066 0x1a144a284230031 0x36c06f40198066 0x2841b080190e56)))) (q (q (q (w 0x6434284ea8033 0x51c1d140198066 0x36005800c8067 0xbb2019c0330321) (w 0x154c29640a1828e 0x646496894481bf 0xd2c1dc827714e5 0x90a0e3c3c71266)) (q (w 0x7040f485510ac2 0x14e42788295037e 0x25141ed84e10996 0x10c09381c7013e) (w 0xfc4419800b000a 0x35c1e389330696 0x1cba0e3c3c71342 0x15420f4c2270466))) (q (q (w 0xf74121856115a2 0x9dc29c845509f6 0x170c1f883f5036a 0x71c0028043078e) (w 0x1bda0e3c3c71342 0x7fe38d873117ca 0x2141e781650651 0x184c14189528407)) (q (w 0x8ce260891f097e 0xfec1e780bf1229 0xa540e088e1154a 0xa8c1b084bd09e2) (w 0x14e405283c90772 0x35c1e3800b04ee 0x10c08881c7007e 0x2a840968133024e))))) (q (q (q (q (w 0x170c539809e8383 0x4cc06b83c7000a 0x7060e084e11542 0x71e550813308f9) (w 0x1174084888906e5 0xfec01981b3074e 0x22dc09981270016 0x1409680d71266)) (q (w 0x70455083c702a6 0x42420b82328213 0xf1c55083f1025a 0x4b40754109838e) (w 0x2cd2075caa10266 0x4cc02180eb08aa 0xf1c55081c1025a 0x10c22a862881d7))) (q (q (w 0x2a841e381c10266 0x6d60da8aa08367 0x44406384bd0549 0x4241f883f70266) (w 0x35c499802501d6 0x6d402185390546 0x13940e08aa1078e 0x35c55081330366)) (q (w 0x3ae29f855a8087 0x1cd2084c44f013d 0x13ac4b5849d0a12 0x6ce0ae86f506c2) (w 0x57437a849d12b5 0xd043d341b582a6 0x59c0d987bb0b66 0x6ce39881b50ffa)))) (q (q (q (w 0x2541bd838b1139 0x10e444e4095815a 0xa6c083837b003a 0x1cd42398471012a) (w 0x760d9884f02a6 0x6cc00e841d0505 0x59c03a87fc803b 0x1cc400e87bb174e)) (q (w 0x6cc0ae86f5109e 0x55c0b2818a803b 0x76398801d0daa 0x15ba04ac91f09b1) (w 0x60c10a415d85ba 0x1fdc55a86ee8307 0x5640fd816702be 0x1c620acc7b50e56))) (q (q (w 0x1eea0afc79102ce 0x1b7a0c5c73102ce 0x6ce3d28b4d049e 0x6d606a802901dd) (w 0xf3a0e0cb2f0e31 0xb541a381610682 0x5a43874161899a 0xd043cc41c78daa)) (q (w 0x5860718161095a 0x25120fdc3750d05 0xcc34282338336 0x66a019c34702c2) (w 0x32c4fa41618932 0xfc01986b912a6 0x1c3a019c347068a 0x16ac36a419b8b56))))))) (q (q (q (q (q (q (w 0x16ac398415782ae 0x55e260819b02ae 0x55c24e82b509b1 0xcc05a81530066) (w 0x35400681b682af 0x66c28081048337 0x65401782f709ba 0xbe0a9803304da)) (q (w 0x26bc082c47d013d 0x3140dc41958686 0xcec19e8a24818b 0xbc0ca419b805e) (w 0x54c0cd836505e2 0x221c03f41b78066 0x49c0a285090202 0x6dc02a80c5001a))) (q (q (w 0x54c0cd83650066 0x14242508a6e801b 0xcc00680cd014e 0x3544cc400d8682) (w 0x29e5f184dc80ff 0x29c0dd804d01e5 0x65417880ab00fe 0xbc0a980330682)) (q (w 0x652019c00d04ce 0x99c01983350676 0x11c2006c02f001a 0x1cd2017c0b1173a) (w 0xd043cc80338b5e 0x1fe0ab800d02b6 0x341a085af0dfd 0x1fc006870f00fe)))) (q (q (q (w 0xd0401981c080ff 0x55c03f8723001a 0x128406a802c801b 0x341a08202805b) (w 0xebc04e400d82ae 0x6bc0d684368067 0x361a3800c80ff 0x36c0a8812302e1)) (q (w 0x251204ec00d02a6 0x9c18040a78642 0xbc12e813d02de 0x3450c808d021a) (w 0x2740148151000e 0xd441a68353014e 0x1da046c15301b6 0x23442783db07c6))) (q (q (w 0x54c053809d0052 0x27634284d8811b 0x5a438040a7883a 0xb1c09182410d8a) (w 0x544046800d02ee 0x632055c15301b6 0x54405580a70246 0x23406d800d02a6)) (q (w 0x241c588ea811b 0x15602b805506f6 0x54c52a84d905bd 0x1dba02bc08d001a) (w 0x15c07681550056 0xae046800d02a6 0x340a984d901d9 0x5040164057811a))))) (q (q (q (q (w 0x2b402a402d8ede 0xa40da810d020e 0x15c06a802d05be 0x23400681530056) (w 0xac26c8b2c8057 0xae046800d02a6 0x2c22016c15f0f31 0x213c59682df0052)) (q (w 0x2340068153093a 0x38c0aa402b8056 0x15e07680559712 0xae046800d0056) (w 0x3416f876f0c25 0x29e01583b1011a 0xa407680e31711 0x29e046800d014e))) (q (q (w 0x156046800d00a9 0x35424e84c1005d 0x29c003815300aa 0xc84262837a800f) (w 0x54c06a8107015a 0x1c59680ed014e 0xac417800d011a 0x2c066801c800f)) (q (w 0x1ff200ec00d01da 0x4ac0a4402b8316 0x16ac0e3402f81b2 0x136425e82b514c6) (w 0x130434282c702a6 0xb1a02ac99d01a6 0x101c32c816b0646 0x3402a812d0246)))) (q (q (q (w 0xa4a02ac02f000e 0x1541b080070b66 0x276531809c811b 0x29e0a98a290482) (w 0xb1c0b4809d0d89 0x3405387011452 0x10d404684c102a6 0x8ac47c405580aa)) (q (w 0x7f401b408d8246 0xdea01bc07700f6 0x98c3dc407b92d6 0x15e0068056813b) (w 0x15a053c0cd0309 0x16bc0ba405780aa 0x3402b831d070e 0x1144249808c80af))) (q (q (w 0x34c003800d005e 0xbe02a847d00ae 0x3402ac4c105f5 0xd5a046c02f00af) (w 0x16d400e87290126 0xbec046802d0b5e 0x1c006802f08fa 0xc42248b12803b)) (q (w 0x25dc10c850906ae 0x1c0a9812906c2 0x3416f8b2d01da 0xd3402b80fd003a) (w 0x6bc0824007803a 0x761a68351001b 0x5fc00e80db1461 0x7406c81ce803b)))))) (q (q (q (q (q (w 0xbe0b68036803b 0xde1b0834d08f9 0xbc02bc4250a11 0x134002817f006e) (w 0xbe00e82b301a6 0x2c0908379015d 0x1340bf82b301a6 0xdc027833e806f)) (q (w 0x2c090804d015e 0x2e15980d302fe 0x2c0df80a316cd 0xacc02680d3005e) (w 0xd1c1a9801d000a 0x1292002c17f069a 0x2e4c182b706ee 0x87a00ec0491311))) (q (q (w 0x6c4336402f8b72 0x1263138abe806f 0x2622026c6ab0d42 0x19a2027ca3f176a) (w 0x8ea024c6750092 0x574232408d915e 0x28e42285d10cbe 0x15b2055c2f51621)) (q (w 0x31c21e40ad8cda 0x70c11e867e815f 0x31c0de89bc8163 0x26541f840c58166) (w 0x34e5b68794819b 0x134a06cc23b0dc1 0x9bc26840db87f2 0x36c17185cf01c7)))) (q (q (q (w 0x62402b88dc81e7 0x2bc0d880ac80af 0x26f406987790182 0x1e643d2847d0286) (w 0x31401b857e815b 0x25c3bc80c1137a 0xffc581803f069e 0x1e943cc80ad0f42)) (q (w 0xc1c4df403788fa 0x25e31885ef045e 0x2d5c21e82dd0362 0x50c4de8b6d015e) (w 0xcca056c03708fa 0x10f458782dd0092 0x26f40578b570902 0xdd40568b6d013e))) (q (q (w 0x26f2024c03708fa 0x27c06281b1012e 0x1fec5b687830be6 0x11f41ba80370092) (w 0x44443640378176 0x25e06b80368093 0x19b427280c70145 0x24cc4de84810ada)) (q (w 0x75c3fe40a3878a 0x17cc49989bd018e 0x2da405187990f06 0x25e01b83c5012e) (w 0x2b3c0f0807d0355 0x10c04b837508aa 0xde5c18037078a 0xfc03ec06b0175))))) (q (q (q (q (w 0xf42051c34f012f 0xdd425e8585096a 0x3161ba83ba815b 0x8bc080c1b10c61) (w 0x41426082b0820b 0x41e3d287790182 0xac421e82dd0209 0x2bc08384c116ae)) (q (w 0x28c1ba809f137a 0x9fa082c03708fa 0x4141e28945123e 0xaa01bcb83006e) (w 0xdc0a3802d0b5e 0xb601b814700aa 0xde3d2856d0f31 0xff412a848909a1))) (q (q (w 0x6bc173410581b6 0x11444de4107835a 0x68408e87508243 0xe14208801a824f) (w 0x12fc34284a48037 0x2d44fa412b897a 0x4f60168628825b 0x34a03ac47700e9)) (q (w 0x35c05140d381ae 0x2cc06381208147 0x10f416e891301af 0xc2c18380a3104a) (w 0x48623e81110f4e 0x50643a84ab0c61 0x222026c04d0b39 0x2d436a41459296)))) (q (q (q (w 0x9ac199880a8293 0x14c42bf41518902 0x19d431b869e82af 0x1ff426284d10116) (w 0x13ac23b849d109e 0x31c05c89bd0dea 0x1e3c16e81450166 0x48405187a7104a)) (q (w 0x149c4cf40a388fa 0x34a090c41504a6 0x32069c0a30b5e 0x1c52006c0d5014e) (w 0x3410e81b30b72 0x363bc87a50f32 0x16c18f82650d85 0x18b40358837007e))) (q (q (w 0xac4202822f06fa 0x1a6400684c10d0a 0x13841e5810f0f2a 0x114410783b709b6) (w 0x11f4051813d013e 0x44406987790f4a 0xef42dc8210801b 0x1e943cc8b75028b)) (q (w 0x97c32d415b937a 0x2a3458a81d103d6 0x18b4332861f10da 0x1bfc11781130002) (w 0x56c3cf84c10562 0x44400689bd018e 0x1e9439c847d0146 0x3043bc813d0f3a)))))))) (q (q (q (q (q (q (w 0x10fc24f400181a6 0x17242cd808108ee 0x16e40e588450126 0x17bc15883270656) (w 0x53404488ad03ba 0x1e9439c879b0146 0x406087790f3a 0x34c23e809f09c2)) (q (w 0x131437f400d827a 0x12744278799062a 0x2e427586df08ee 0x28c23e800d0166) (w 0x3606980c10ef2 0x4ec4e783a503b5 0x16e40e588450cbe 0x22b42f782b10656))) (q (q (w 0x31c4df898f0112 0x400689bd02b6 0x1e943ce87790182 0x16bc09e80d30146) (w 0x24ac1bd40018146 0x4444e3400d909e 0x1244df4081829a 0x60008b828113)) (q (w 0x24e1b0896b0919 0x130400081670651 0x2e0c000814705f6 0xb6412b835e8003) (w 0x34e01380008147 0x2a09dc345012d 0x1e52005c361097e 0x2164040413d9742)))) (q (q (q (w 0x56e0cc80948103 0x18520aec3b313f9 0xd1423e813b0082 0x24604880208083) (w 0xf140ab84810101 0x57e0cc82148103 0x5a628a84fd03f5 0x2520b6c4b30459)) (q (w 0x14220b7c4bf0392 0xdd40b441718662 0xdd4062818e82d3 0x5de0358a5e82eb) (w 0x21c412682490349 0x2c60d380b082ff 0x6160a3810f1729 0x2c416185071211))) (q (q (w 0x2bd43eb8a5f0fbe 0x62e0a3806b00ca 0x62c0c6c08116b1 0x4440138185137a) (w 0x46c08c814b0616 0x280a08cc52b0b66 0x51c088811910da 0xcc2c1885e8233)) (q (w 0x4d42868b0f16b2 0x14243b883990086 0x11d44b5847706fa 0x27c1b084eb09b6) (w 0x1040a3834301ae 0x31c4de80b3004e 0x5fa06bc5b30067 0x2bd418487d70faa))))) (q (q (q (q (w 0xb0c035806500be 0x2c3c4698a9e8237 0x16cc04f84db0a1a 0x17bc49885af004e) (w 0x54452f414b829a 0x17440a3811b1502 0x17c430785ef0cbe 0x46e0a685eb0cd2)) (q (w 0x203c5408a1309ed 0x46c567808109b6 0x9c01f814b137a 0x46e0a685ef1262) (w 0x19402f82810161 0x257441e82c309e6 0x46c2d987f30fee 0x5342f785d11262))) (q (q (w 0x14ac1a1811901ae 0x1041a2803f0c2a 0x35e1a1843d004e 0x80a038c0710ab9) (w 0xe6a08cc0d7028e 0x25a4485837b047e 0x4645ca85d30237 0xfc0038041028e)) (q (w 0x35e30a80d7068a 0x51c1b080bf0089 0x2fe0888450808b 0x2fc08cc0af1379) (w 0x43a05fc0b30686 0x9c0c6414b8222 0x25c0a58151937a 0x8da04bc5b3017e)))) (q (q (q (w 0x11441b0839912d6 0x16cc0598041028e 0x46205fc3430232 0x16cc1a180bf008a) (w 0x4ec0228150817f 0x16cc1a28097017e 0x46a04bc0d70c2a 0x1c09d89f7028e)) (q (w 0x35c30a8329012e 0xa7413440978082 0x2b0c36140bf8582 0xb0a06bc0590a0a) (w 0xec0e68065017e 0x31c07e89bc8077 0x2fe1a180970ef2 0x2fc1a180330ef1))) (q (q (w 0xee45674033812e 0x1a240888bcc817f 0x136c4de84f3021e 0x3208ccacf0102) (w 0xdec1c1884f029e 0x189c01d814c801b 0x2fc08c411b8bea 0x73401387a50f32)) (q (w 0x2bf408cc79d007e 0x1e8428381470066 0xd1401f80270f4a 0x25c3ce83430ef2) (w 0x19d401b40338082 0x27c4de80c70236 0xfc01984e109be 0x1de4020879d068a)))))) (q (q (q (q (w 0xce0138343012e 0x1a1c3318a1308cd 0xde56784db09e6 0x141c1a2803f039a) (w 0x1e94020879d0f42 0x2adc063802716ea 0xcc1a18779000e 0x18a404b813d012e)) (q (w 0x26f40a580448067 0x1e641a18779018e 0xd1405f8033012e 0x35c08c40458082) (w 0x1041a2803f008a 0xcc04b83430ef2 0xda022c097027a 0xfc0e68ac30a0a))) (q (q (w 0xfc57e83430ef2 0xd145ba80c70d86 0x1140038ab702ca 0x1de4020879d028e) (w 0x25c01387990686 0x252019c6290066 0xba427c89bd093a 0xad201bc033018e)) (q (w 0x26f424e84d908fa 0xcc06382e909f2 0x2b3a022c3430ef2 0x46c34484f309b6) (w 0x11f41a2803f039a 0x1e9428383430ef2 0x1e84022879d004e 0xa0a022c13d0082)))) (q (q (q (w 0x1e42048a7b123e 0x51c0198343006e 0x2bc04989bc806f 0x1041a180370166) (w 0xa440c840378066 0xcc08780cb026a 0x13204ac043028e 0x874243843d05c2)) (q (w 0x2d6446981c902b6 0x2544de8409161e 0x16bc01380410686 0xcc02285b3006e) (w 0xfc02c8084809b 0x104246834502c2 0x13401980450b66 0x25e2608032812b))) (w 0x25e04b81170115 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136352328269855),(1,17530678889124769464139782),(2,118208171581585),(3,1761313),(4,98967590600839),(5,1121523315909517426),(6,968390482010407065),(7,9187406391946964574286),(8,657604719695413264),(10,29233222134314316329594321042099601097795785900042),(12,1080982120619196528),(13,8892371093803075444918),(14,155185875094005305429377127048888541528096),(15,1058472920454586482),(16,127008090284239),(17,127004197232670),(18,14362787926),(19,2039994),(21,1008911880251473953),(22,9150643533478849101855),(23,37783396411919996125904928),(25,123158255845407),(26,11437526309087280939033),(27,869296990314553367),(28,9187537018878160076914),(29,6287829258592954823239396564885526),(31,1425454),(32,127006546542623),(33,1695883),(34,72544220015889380528095263),(35,1917106),(36,15772278811),(37,15705309280),(38,72544220078943632191914015),(39,39881505337835368405827885684811350038),(40,8296297847301297351307029624668192),(41,136904701567183),(42,123707944321057),(43,1085462628489437329),(48,34458297014660354877308934),(54,16175079633),(55,59485265268544222981318674349803323398),(56,13577312602185948995601),(57,12214255649),(58,123705595404377),(60,118209714733110),(61,968390482211733654),(62,113262180294687),(63,9150395788766475239538),(64,581894384839842749094849404950),(65,708186330525489717430808944659),(66,12483428368),(68,86446867004453584793501727),(69,12483526684),(70,10588976081697648336921),(71,1121520013012082833),(72,15503909071),(73,8486515702033877745778),(74,72544220114972429210877983),(75,869296986623565851),(76,124259243548786),(77,136904366006386),(78,9150449838560012861473),(79,1017931725769457778),(80,8301854571868054609943),(81,11806425149669825126432),(82,15772287183),(83,8486470661086244921458),(84,9150643533480057020530),(85,75263602079690012673384598),(86,9150666053678626775154),(88,4206335084793312657414),(90,15100747921),(93,13825949774),(96,9150449853955188408377),(98,129208120156274),(102,8892339563657545121808),(104,98968060395688),(105,12886425631),(108,846809020918896792027456340023),(109,1585320400450592800),(110,932350686586437665),(111,111229809345525637985206319),(113,123323420558933361495900185),(114,1121528814138679410),(116,75264524660127114517135474),(117,1657454962584191024),(118,1008911880251703329),(119,7969808679346279465096),(120,1121528813870309583),(121,479134189942218013732409561801003679088665),(122,1085497266796888209),(124,708166387603330048300157231130),(125,8892389116448593272946),(126,1761395),(128,97024819964834275916177430),(129,123708950945945),(130,123323420653510604347793440),(131,968354193495605362),(132,1017931725500735602),(133,968361341193633916),(135,1058464123824849010),(138,1916979),(141,8782565639842110285384908540207126),(142,11142342363015744405542),(143,118211191832726),(144,9150670556728431222991),(146,132505043869767),(147,11142914320168420458531),(149,127008694263922),(150,1013423176460476463),(151,71946777681972486200700469567958466566),(156,39881505337821465426856402930716893210),(158,927847638593126431),(159,1012665177679242374300905603106),(160,164715609380843959240510490288905569746976),(161,1085496718316462194),(162,2535600811265664009480567834206240),(164,123705326796816),(170,864778000075456545),(171,106394143028113660692848672),(172,1080969474289303585),(174,1121513417552896114),(175,132506252222617),(177,9150643533478043730034),(180,72846451641938078321721458),(182,74962071826276326110314610),(183,129207717453984),(184,127007485829265),(186,1085496718316339314),(187,8486430115488344629279),(190,1523813),(192,7600923336368410181665),(193,132506251944089),(195,9150602992287317287026),(200,123709488226454),(201,34156139369243294849949728),(203,9150666051479267647654),(206,15705006261),(207,108208048433061136637419590),(212,98967590600871),(213,94018043199622),(216,127247965455200005283831830),(222,1058472920454709362),(225,194621209395299),(233,12986944724889504055321),(234,16644915320),(236,136355549880457),(239,9150548930945954291766),(241,1117015867252736089),(242,131957167767757),(243,8265105228602035347534),(244,5030592236878368783463677696409630),(246,15704965174),(247,8671010164365583343730),(248,12323339334091253866566),(249,75264524655623515695136942),(252,1121524415823773900),(253,71032952232041246404968562),(255,792339659411858629095474855966),(256,279803768576604373966018437152),(258,55916988558229856615522336),(259,93696215596118192817561625),(261,264949393471234821048244518918),(262,972895731106128019),(264,36573585103541737923993632),(267,1823976541990764550),(270,12483493912),(271,4464634536726639345696),(275,9150449851754554531870),(276,98967926169768),(279,11806461178467179749408),(280,720663361889706119),(281,123709555220625),(282,1058472916629209118),(285,12618117929805699014681),(286,1841990940500246534),(300,4169401045560368300049),(301,309519165997517732022256468002),(304,411077715827796721407849408258558233034758),(308,34456525915544701768908806),(314,75264635128894884081246356),(318,279805884528870633537433624608),(322,11289920815357093109778),(323,9187537022728397291723),(324,15704719384),(325,102816485367922),(326,1116998272919207993),(329,837756952268292154),(330,837769598330101906),(335,34154552728566677006180377),(336,38386042735230309766337391595998986354),(342,1008889883777048600),(343,124259243827314),(344,105565599793213),(345,716158662482206859),(346,123709488242802),(356,75264524660127114651353202),(357,16174932173),(363,1121514518809747640),(367,1008911880251637793),(370,11806479223652350337056),(371,124259243802738),(373,10994750418568285085706),(377,128108205891698),(380,15705006227),(381,105563720744993),(382,15705161806),(383,128656685260831),(384,1116998273120780461),(394,4612122915974116999197),(396,7261716728910819203424703360581662),(397,128658296512614),(398,1008911879848075288),(404,15033909344),(407,2515266397298923014271456770277404),(411,911196412728069753011326812190),(432,14430134386),(433,1085495067505336481),(440,36572404367797585294180384),(442,129208120270962),(452,842271545871089778),(454,134705409581170),(462,124808731189362),(464,1121514514984001650),(466,132506251927705),(468,14161174642),(470,1400667868462891030),(473,136905641074802),(474,96722920790031218923503648),(477,15168348274),(480,1117016966630621298),(487,12483543070),(488,9150643533480191475826),(489,106394622720041107409059865),(495,1117015867252506713),(498,279805581116675472230868787222),(513,124259109585010),(517,111063224967282),(518,12550004767),(525,9187564043226246914162),(528,26297162157928486757777430),(532,9187577556224219463794),(534,941352388282204207),(537,1522279351851835410),(541,71032952232058840738758770),(542,12483739702),(543,118761685311602),(545,134155586953330),(547,14362435699),(552,118207835979890),(574,1523827),(578,9150593972440189042721),(582,8486515702033878155378),(584,1013428127148540018),(591,1116972981198831730),(594,8523368657785053610098),(603,1058473471284396146),(623,1917043),(624,15705358563),(630,71032915262005098922950770),(631,8486322015906839584791),(632,14295646322),(634,1121515066619011186),(641,72845492303149400416706591),(644,1638557),(646,15436562534),(648,59822521789457141373682874577469112358),(664,15772278865),(665,65288783476248604570755208),(667,1080993112984207494),(673,14564286664),(677,1058458625931436205),(687,279794095989347741577211330592),(703,12987052816778589241376),(706,131957167767754),(735,1121523315305160857),(744,3449143),(746,3514655),(747,3547439),(751,3449113),(752,3547417),(757,3383583),(761,9150593972441799458873),(762,3547423),(764,1085496168627699915),(773,19647258394225192691089440),(775,3481903),(783,3383607),(787,3547447),(788,1917114),(789,711649014735487006),(795,3547457),(796,128652659474566),(802,15705047104),(808,3481935),(815,3449175),(817,3514711),(821,9187564044874642219212),(823,1053965470992179231),(824,3023201),(828,1085496168560664777),(832,1085485721589465289),(833,8560329705972183711912),(847,11806208973589243494429),(851,616566985314505793359047762065),(854,4612122915974116933661),(857,1544765462204956694),(885,8486213926217247629345),(892,8892371099851597406384),(893,116009685147786),(925,837749804301860922),(930,7600770207383070752815),(933,1008886590141939808),(937,123617277192009961460531234),(946,927841589400092719),(971,8265105217604838694970),(1033,16108044400),(1034,927827290380312637),(1044,1080969473349263407),(1047,1777873),(1048,13893189713),(1051,3383655),(1052,2941249),(1053,1445673074652561430),(1054,9150621011627119288416),(1055,4464580488031405129753),(1059,299615645461891771489036132384),(1064,3383599),(1065,63475173277808086433841299),(1070,36573843430029008950460454),(1074,3481959),(1075,118211393175687),(1078,15772278938),(1079,116562259992721),(1080,11142297321521979711530),(1081,13893156945),(1082,11806425149669892284448),(1085,108202698242195238399959087),(1087,1035941172315086919),(1089,11437526296992653131814),(1097,3514721),(1099,176478126473248),(1102,80273610948732),(1103,1121520016166224029),(1106,36574286156372784414244886),(1107,2629943),(1108,19647073926779507122053142),(1110,16926990787607296603275286),(1112,26599578080260235488083990),(1113,3088727),(1116,9150593984536427307062),(1127,1053928081825734717),(1132,3481969),(1137,127007553347719),(1138,11806208971939372072977),(1142,571996609764109550677863374870),(1143,114912522731674),(1146,13872496542762679066649),(1147,9150639008432972570679),(1151,1121528814004502732),(1152,13893214406),(1155,13208332681418425950255),(1157,15772278982),(1159,118211057508499),(1160,1445686270402904086),(1163,1008893187614048303),(1165,132506722107441),(1167,15101206735),(1183,968389382498336903),(1186,1843400),(1188,9187577558973267247304),(1190,8892389092256384262289),(1194,132506856521936),(1198,8486511180284925698087),(1199,118211593429015),(1203,1585320400987095065),(1204,15772278985),(1211,14094540954),(1214,11806479192865420607517),(1217,136903762043084),(1218,8523413684433464967302),(1227,67707557569739948162424879),(1229,11437373169657520209951),(1231,132506252337354),(1234,8560329705974532849870),(1239,124806650757288),(1241,11031603344631304355874),(1243,279794095952431733781381193750),(1245,2398324453952576544793),(1246,14362820694),(1247,10551929453568162258970),(1248,136903761952921),(1251,61056435924611024069853206),(1253,1121523315976634537),(1259,1121530463808970968),(1260,129206710657163),(1265,123708951314577),(1273,86871082917935),(1274,113260302041135),(1275,132506923425997),(1276,75264118786712700272099528),(1279,115462278439051),(1281,1008919576832639023),(1282,1950094376806318112),(1285,13208413754460270772262),(1289,15772278855),(1290,927847086958313519),(1291,75263602025646816876478609),(1297,2908499),(1306,810742502202261534),(1308,132506923581645),(1311,8486430102296889712670),(1312,127008761258150),(1315,8486466157489234174016),(1319,108202661326189092844003375),(1320,7084346957107501006992),(1327,8486430115490425069607),(1328,65289927304997658451706002),(1330,8265069192108837552161),(1331,1585329197751590944),(1333,8892141388778314014750),(1336,132505379938449),(1341,963870386419859479),(1343,1053929183887835183),(1344,9150620988537844391975),(1350,11437373169657520111647),(1351,1008919572671488031),(1352,11806425149670160719904),(1355,65289927304997659861041304),(1357,747805852612901954708832616486),(1363,132506923573455),(1367,132506923409578),(1370,123705595469969),(1371,14362001441),(1378,1121520016233693344),(1383,1058470171139063982),(1388,1121515067961442473),(1389,1080950781652107311),(1397,1085496717980688557),(1402,1080977170870698031),(1408,819742003264143407),(1411,11843201539279130247199),(1413,240186664156269352916145717279),(1414,96722920708922994317451296),(1415,16107651184),(1418,1035941176475836487),(1421,113643491624268673533354039),(1423,9150512907648506642489),(1425,9187311809207024689182),(1430,1008911880251736097),(1432,1035941174596911151),(1437,15704768542),(1439,86871083286607),(1448,927847080649941023),(1449,127007485648977),(1452,16644522104),(1453,131957167767759),(1456,14362239062),(1467,299615645461891771488432029721),(1473,12886425664),(1481,1302574),(1483,96723215973969593341706272),(1485,888878731603387024313852297264),(1487,13577312604388730609711),(1490,75264524642109967430238414),(1492,616566986015657720641381187614),(1494,1932106369059119136),(1495,7600923336367873310753),(1498,8855364983771751915550),(1499,11806425149670160793647),(1508,1121528814205796521),(1513,1531950),(1522,96718677764131256539545629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x16bc05a8b3f0175 0x11402681470066 0x2c5411d821c815f 0x17bc32f80af16b2) (w 0x2544de8097029a 0x16cc01b80270082 0x1b0204ac04d008a 0x22c402d84770466)) (q (w 0x1bf44de811706fe 0x1e14260877f00f2 0x1041a1804d012a 0x1142d980370066) (w 0x1145538032808b 0xbcc1b18490809b 0x53202dc48d00da 0x26f409e8097011a))) (q (q (w 0x2d6458a821d087a 0xdc0af805b137a 0x11401980410686 0xde026847d004e) (w 0xdc0a9816f00f9 0x18a41a2803f0066 0xde1fb81d28067 0x81a01fc4410419)) (q (w 0x72020c6650c4e 0x14744aa401d86fe 0xb22022c415128a 0x8e4341404d8472) (w 0x1b611c898480b7 0x7ca03cc239159d 0x8e4528407d8472 0x25611c82a0811b)))) (q (q (q (w 0x3a204bc2390769 0x8e40fd40af8472 0x32e11c8168817f 0x241a06bc007156d) (w 0x19e400d40e99426 0x120c01080248037 0xcc1e7411788ee 0x224c2674033868e)) (q (w 0x466283859d0d52 0x60198001079d 0xaec06081410f21 0x7343d285070066) (w 0x21c4184855e8183 0x214412881cd0182 0x220a060c8750c5a 0x189c3ca8bb7060a))) (q (q (w 0x2174355837f0c6e 0xb7428381cd1636 0xcc5c141358902 0x4f644981568277) (w 0x2c3c28680c11725 0x409d82dd08fa 0x506091886c8183 0x419481730116)) (q (w 0x2e4a0a3c0c10276 0xca4587850d026a 0x30406b813b028e 0x18d2060cb590002) (w 0xb74387869f027a 0x43c4338292826b 0x1e5c0a2410f878a 0x1e9c087813d804a))))) (q (q (q (q (w 0x43e23e82dd0576 0x42c4fb8681023d 0x4d2085c043078a 0x16bc08580250282) (w 0x30400082bb021e 0xaec09e410b8276 0x257c483410f85ba 0x73430f88370582)) (q (w 0x414195813e823f 0x19a4117835f05ca 0x136c5c9811f0c5a 0x1e9c087809f06c2) (w 0xb7400082bb0e72 0x2ec0be847d0276 0x212082c50d0216 0x8bc47282b1000a))) (q (q (w 0xd8426d811f0c5a 0xb7415d8033013e 0x246c1b8400588fa 0xfdc2828211060a) (w 0xf7c43f801d10ba 0x2e4c0e68005004a 0x143408285af0eb2 0xaec085847d0176)) (q (w 0x4ec16e80c10002 0xea442940058652 0x2cc159889d003b 0xb7444182c104f6) (w 0x288c219409f8246 0x166c0e180c30896 0x1a84527846708c6 0x189430f88650cc6)))) (q (q (q (w 0x7439d40c18c46 0x9ec05985af0566 0x30444182c1013e 0x8c443680bb162a) (w 0x22c04281cd0246 0xab45c9847d0a1a 0xb740b9817b02f2 0x429584810276)) (q (w 0xca400280d702a6 0x2e4c000400596b2 0x27e52380d8803b 0x21c3d080b11415) (w 0xb041848017007a 0x21440e6887106e2 0xd7c31688370c3e 0x11f4587825105ba))) (q (q (w 0x64404940178276 0xd416080250166 0xac4117862d0c3e 0x5c0c184c1043a) (w 0x4ec16e8b93039a 0xaec019847d0a1a 0x5e00080050a56 0x21441b869100e1)) (q (w 0xf1426d89e309e6 0xd609d825100f2 0x2ec02e80b50109 0x141c41f821d006a) (w 0x142868b0f039a 0x7600e801701ae 0x130410e816b0115 0x5c00e813b0306)))))) (q (q (q (q (q (w 0x65ac80050002 0x160558a171469 0x1ec200bc153113d 0x67c214401d81d2) (w 0x57447f85a8806b 0x229c4cd403d9382 0x151c07a405d86b6 0x1b94364803d02ba)) (q (w 0x6013800080e3 0x7c0de81ef0129 0xdf4036408586ea 0x22e05980cf08ce) (w 0x120458782010175 0xb7419482bb004a 0x2141ba813b00f2 0x11f411a82bb1726))) (q (q (w 0x2d640198001005a 0x6fc14a816280f3 0xf4428a83a900b6 0x2e4c1ba80c502ea) (w 0x216019802d046a 0xaec000847d00f2 0x25604280ac80f3 0x11f415d800100f2)) (q (w 0x12dc0fb805a80f3 0x6a202dc37503b2 0x434077830103ea 0x2cc359808a8157) (w 0x2b615d81c50156 0x43458d88b30115 0x2b425b81970a0a 0xdd40bc8481063a)))) (q (q (q (w 0xaec02d80d702a6 0x1c0b6832905ba 0x8d45c9813b00f2 0x423e8033005a) (w 0x423e808516b2 0xaec23e80950576 0x26944e540018002 0x9c000402d8a36)) (q (w 0x5e00b80dc8003 0x82013c4a3007d 0xb2c33540218946 0x267a03cc09b007f) (w 0x18a2042c4150bf2 0x1e2000c43d0002 0x3ec026407989c2 0xcc06983ce8117))) (q (q (w 0xcc1a880008067 0xce06d80e28003 0x204ac3030001 0x84c00040ad8516) (w 0x31610d80008177 0x2067c3890001 0x4c400040d38266 0x36e094800081b3)) (q (w 0xa1206ec3170001 0xd2400040e3812a 0x3be5e9800081d3 0x207ac34d0001) (w 0xc4400040fb861e 0x42e1898000820b 0x2086c3410001 0xce4000410f861a))))) (q (q (q (q (w 0x4a620580008247 0x2098c9ff0001 0x25454d413393b2 0x4ee04a832e826b) (w 0xa09ec54b0001 0x2541344003812a 0x5064a68000827f 0x20a2caeb0001)) (q (w 0xbe40004147833a 0x53e04a82ea8297 0x4ba0a8c90f0001 0x64000412f812a) (w 0x620680008033 0x46a01dc0950075 0xb743dd4095812a 0x61c03f411b8b5a))) (q (q (w 0x1fe1b08109055e 0x2ed411384810231 0x42639587270e5e 0xabc22183bb0b25) (w 0x4bc0338b1e8233 0x19e0638627151a 0x27e208dc11b11ed 0x2a5a097c36105ae)) (q (w 0x4bc15a8ac501ee 0x12fc1b0845105ce 0xecc4a440f78936 0x27e04f87b8825f) (w 0x3ba0abcb0706b5 0x1ac58f415b942a 0x88c4d9813482bb 0x8944d9814e82bf)))) (q (q (q (w 0x1ac43687e0829f 0x1cc42d584df01de 0x242c43f41618b56 0xb0c2b8846906fa) (w 0x26fc2f785d10cbe 0x1cc43c780c7039a 0x16ac07e8b611022 0x58e0b0811101de)) (q (w 0x28c08e815f1521 0x49c39e411d84a2 0x58c26f41278346 0x1ac2d587e082bf) (w 0x8c398416381de 0x2272011c15f02c6 0x21b448580d90726 0x16ac26f80fd088e))) (q (q (w 0x134a011c15f0046 0x36400840fd8a62 0x29443683930832 0x8a008c0431216) (w 0x3cc028402381d2 0x19a401982470496 0x2e7c40040518c5a 0x1bd206cc4e709d2)) (q (w 0x36c0b040f38292 0x8a0a4c023165a 0x4340a484c105f6 0x2ec09180dc8047) (w 0x25745d68a5e8177 0x944548860b0c6a 0x1bbc5f286d681bb 0x48e58682db0dea))))))) (q (q (q (q (q (q (w 0x54203ec07d01dd 0x3d40114149878a 0x6f404c80e08047 0x19c3b240e186ea) (w 0x7141be84670cca 0xdd411a84ed00da 0x19e012802301de 0xa7a036c01f01c1)) (q (w 0xa070c06b14be 0x1f8407c8083062a 0x177c3a186e503ce 0x1940358a030bd6) (w 0x21d4316863100be 0xb6c3bf400395ea 0xc041c0010dca 0x1b411a80ef16a2))) (q (q (w 0x13207cc0ed0046 0xdd407780f9174a 0x2d42026c02300da 0x10ea001c0ed0006) (w 0x2a41bb80090a2e 0x261ba81450782 0x1f543a180150dc9 0x1ac31b85f50bc2)) (q (w 0x10bc232866500be 0x19c001815b0012 0x3b4026828d03c6 0x29ec012823501de) (w 0xe2001c02300da 0x2601680bf050e 0x8c1ba80ef0136 0x1f7c0808874802b)))) (q (q (q (w 0x56c00087db0efe 0xb6011823501de 0x145c20180ad01a1 0x28e4065843b06f6) (w 0xa3402a802d028a 0x1b453d8003002a 0xe01180ef06ea 0x1ac37280e10efd)) (q (w 0x1c7c5338722802b 0x21d431a8893002a 0x3b40778003142a 0x1c5a00ac0230032) (w 0x20c00cc6d905b6 0x5600a815b0073 0x19fc34688f50a21 0x18b41ad87530b72))) (q (q (w 0x187c12586890d56 0x2e416089bb012a 0x1dfc52f87d70fc2 0x1f543a187d30dca) (w 0x3bc29580230002 0x187c028404d8aa6 0xb9a033c8a90582 0xd8413d811f09b6)) (q (w 0x8c028861f057a 0x73439887250e22 0x18c11e405181de 0xd7c31a88930066) (w 0x19c05b80bd00a2 0x1c5c3938731039a 0x1c9436c871f0e46 0xce077804d0e22))))) (q (q (q (q (w 0x114403d810b155d 0xe4019404d86c2 0xc50a80ed002a 0x19d44b3401581de) (w 0x1b943bf87d7012a 0x3bc011806b0fa6 0x1cc40e680668067 0x1c7c39187170e4e)) (q (w 0xcc38887250db2 0x9453d803901de 0x3bc0768a15002a 0x130440a40158006) (w 0xb0430f862d06b6 0x43bf8a5f0142 0xc00a815b01de 0x25f426086f68067))) (q (q (w 0x1cc4160861f0c5a 0x2cc0498a7a8073 0x1c5c39381cd0072 0x56c07780230066) (w 0x20c019c003002a 0x56c019801902b6 0x1ec4020809e8033 0x1d423340338dc2)) (q (w 0xdfc16086250cc6 0x27401986eb039a 0x60453d808f051a 0x35c17d807302aa) (w 0x5400c8153000e 0xe07480ef0006 0xbf200ac115136d 0x2cec00180198002)))) (q (q (q (w 0xafa001c0f50006 0x8c0954033875a 0x14604880028083 0x2d6a029c0530005) (w 0x54409406786ea 0x19c00ac28901de 0xecc0fc406d8046 0x1d601185a50b52)) (q (w 0x19c074806d03d9 0x14c53d86450046 0x8c001806701d2 0x271c2a189d680a7) (w 0x12c082838d022e 0x3c4012807d008e 0x3a4077808b0036 0x3bc04582890046))) (q (q (w 0x144c042401b8046 0x6c01180ef0116 0x3a402980f114f6 0x254344401b8006) (w 0x1c6c3bd87b1003a 0x7601180e901de 0x23bc09181111075 0xf1405280ef0a12)) (q (w 0x3ba029c00312d2 0x740528053085a 0x4a429b886714f6 0x8c07483c50086) (w 0xc00d8b5b09b6 0x1cac1f2872680db 0x7403686d90e2e 0x136c29b886714f6)))))) (q (q (q (q (q (w 0x3a41e28b5b0252 0x3bc00180430046 0x20bc1f7401d8036 0x33c4c18391077e) (w 0xd8404c82e714c2 0x1b6021802301d2 0x29ec322801503d9 0x3a400e84e100da)) (q (w 0x39200ec01b0006 0x7403c806d8046 0x6e00d80030046 0x16b42f780890f65) (w 0x8c074877b0362 0x1ee41468051004a 0x1dec05c87bb0036 0x1c6c370800301d2))) (q (q (w 0x191402488ac803b 0x2e400e87b1039a 0x3bc38d86e10ef6 0xc074801b051a) (w 0x8c0088066803b 0xfdc2bf89968023 0x23b412288e30df2 0x18c43368393172e)) (q (w 0x11c24381b1019e 0x3bc00a81d50512 0x440f6802301d2 0x1440128a7b00b2) (w 0x6c14680ef0086 0x4600e800301d2 0x8c00882351675 0x524433849e8023)))) (q (q (q (w 0x1260118043078a 0x462028c01b0006 0x6c008805109c2 0x78c45840518046) (w 0x242c4cf811106fa 0xf14074802510da 0x1e22029c00300a6 0x2045bb8783133e)) (q (w 0x1b743c2878d03be 0x3a401283c500a6 0x29ec00880ef0006 0x74074801b00a2) (w 0x224c01b83f280a7 0x484312837d0096 0x121c13d899b0066 0x540ea8289008e))) (q (q (w 0x9453d805303da 0x4400e828d00a2 0x5600180e90036 0xb04312889307a5) (w 0x24fc31540378072 0x2cec02183610292 0x73401b80b314f6 0x5436c87170e4e)) (q (w 0x6c146801d0022 0x8c00180e901de 0xc02a80ec8007 0x2cc4077400381ea) (w 0x562688a028023 0x14da00dc31b1021 0x10c1e2814910ce 0x2a04040895c803b))))) (q (q (q (q (w 0x17ac33480fc806f 0xe08680028073 0x128c0a181e50949 0x8c1ba809b0006) (w 0x2bc033800880a3 0x3a4077809b00a2 0x33a004c02306ea 0xd84173801f0266)) (q (w 0xb200fc02306ea 0x8c11a80ef02ba 0x1e2412886ac805b 0x1bf43c1878f1172) (w 0x19c01680c70ef6 0x94011823501de 0x32c1bd402d803e 0xdd41dd80ef1472))) (q (q (w 0x6244fa40518046 0xdec52086fb0156 0xf442c283cb0786 0x14402d802d00ce) (w 0x2400f816d0776 0x8c07780e906ea 0x4cc3a240098006 0xe841b08027003a)) (q (w 0x7e011800301de 0x241a016c377025d 0x28fc39581ff1072 0x2c2a028c0c709de) (w 0x1ab43f0405382ee 0x2d4403582510e06 0x205412d819280b7 0x141403587430fc2)))) (q (q (q (w 0xb4416c82d30b52 0x94423f847900a6 0x225a033cb5100b6 0x2bd403381ff176a) (w 0x1c7a033c0ef1406 0x30c064805100c2 0x14601180ef018e 0x444027805b0271)) (q (w 0x11dc4e083c3138e 0x3bc0288a0300ce 0x7c012852b0006 0x13e07787650012) (w 0x15642dd814f01b9 0x1f8404a805f0d36 0x43eb87d50e86 0xb6416985a90a0a))) (q (q (w 0x56c128805305a2 0x94011852b01de 0x2eb434340518012 0x141410285a880b7) (w 0x1c9c38f805b10f6 0x3bc50180510e36 0x146004801f004a 0x1c8c38f805b00dd)) (q (w 0x31c27780c30192 0x3bc295802300a2 0x14600f80250012 0x14402dcaf501dd) (w 0xc02784c51382 0x3aa027c0ef0eca 0x42c2f8853911b2 0x1461e2886d0112)))))))) (q (q (q (q (q (q (w 0x16ec2698671066d 0x1c6c39886bb04b2 0x21bc414891700a2 0x7c01280ef005a) (w 0x8c1f883f70012 0x14e200fc04f078a 0x12c41ee88ef0216 0x2b6a028c0031382)) (q (w 0x144016886f003e 0xf1401183f10012 0x21bc58080ef009e 0xf141f88051005a) (w 0x240778023009e 0x9c0998106803f 0x8c00183a106c2 0x9c41148aae804f))) (q (q (w 0x1b241688071007a 0x297c40a805902ae 0xc07380230002 0x9c01280ef00da) (w 0x3c02b86c8805b 0x131401e805900d6 0x1b4001802301de 0x3e036815b005a)) (q (w 0xecc33488370069 0x2ea41fb8a7109a6 0x13d407789f514d6 0x1c8c39380230006) (w 0x8c27a800f147e 0x9400f806d0006 0x3e00480e9004e 0xa413a80ff00ed)))) (q (q (q (w 0x26bc046859f07c6 0x6ac5e485670ac6 0x14406280fb021e 0xf0c557813d0252) (w 0xc4e08a390a8e 0x1d92013c0ef0046 0x7c0368027001e 0x1d12007c0ef01d2)) (q (w 0xd8409980ef087e 0x224c00a401f8046 0x11d41be89070d0e 0x1fc24f84db01aa) (w 0x4cc008801f08ee 0xc0118361014e 0x4600480ef001e 0x56c128815d00a5))) (q (q (w 0x5601280ef1406 0x16c00a81090e45 0x3c0048011004a 0x472008c0ef0eca) (w 0x22b4307862d05a6 0x207408885f10bd6 0x2243dc88050eae 0x14ac077808110da)) (q (w 0x17c09f4015818e 0x22b445280130552 0x20f43a581570abe 0x1ebc2f987fb0fee) (w 0x3bc0638037002a 0x8c1e281290086 0x211a00ac01d004a 0x1c9c395872f0902))))) (q (q (q (q (w 0x7e38d82270e46 0x1e14283883104f9 0x1e0c3c688b90f12 0x9400f80150ef6) (w 0x3bc00883c5003a 0x132008c00f0012 0x127c21f80d5092e 0x8c1b080a70266)) (q (w 0x16e443f40158006 0x1994355859b08ce 0x1f7c0ab80950902 0x458f8a5f0fae) (w 0x31c01180ef16a2 0x3c0088015004a 0x760778a8f0012 0x1cbc398802f03d1))) (q (q (w 0x7400fc2270e46 0x3c0088015004a 0x16e450240098012 0x56268821f0cea) (w 0x2607780090ec9 0x33200ec0390111 0xf14077801d00b2 0x5200ec049004a)) (q (w 0x7400f40158902 0x440048049004a 0x140c1f8400f801e 0x241e2800f0e2e) (w 0x2607480ef0022 0x187c007c03b137d 0x31c01180ef0bd6 0x7644b8be48023)))) (q (q (q (w 0x3a00fc0db10d9 0x183430885d10baa 0x3e063802301de 0xa013c91f0149) (w 0x2401380ef025a 0xbec00f815a8013 0x280c07740278012 0x2400f82fa8053)) (q (w 0x9c0b38029003f 0x2b6451a40278012 0x2ec1bd80310a66 0x13144e080db09e2) (w 0x12ea014c0230006 0x188c217865103e2 0xa2016c2c30842 0xb413d80bb1646))) (q (q (w 0x3bc39381cd0006 0x8c11a8a3f01b6 0x1a242eb81348053 0x85c1108a4f0c12) (w 0x2cc06180050162 0x94403180690052 0x35c0a9852b02b2 0x1c9c0e6871b0e22)) (q (w 0x27040778073046a 0x8c00482fb098a 0x13d451a40058006 0x299400281410d4e) (w 0xc262801f1382 0x2416f802305f6 0x166a002c0270e46 0x20dc07186a10b0e)))))) (q (q (q (q (q (w 0x2c410b8a4f0c32 0x324031802301de 0x30444182c1010e 0x14ac00f8a65147e) (w 0x73438d87110056 0x1cc01182350e4e 0x1214240822701de 0x1c8c00480d7000a)) (q (w 0x27cc5d74005804e 0x54c0778017011e 0x2417d80e9000a 0x1ac55a8bae802f) (w 0x3a4002800301de 0xa00fc00905f6 0x3a4002801f0206 0xc6200fc00905f6))) (q (q (w 0x9442838b9b0206 0x89c395872f039a 0x1c6c11a87270e62 0x141d28017003e) (w 0x1c17d80e900e6 0xc01180ef0012 0x92003c645000b 0x2605980c708a2)) (q (w 0x5e00180210031 0x20643848b530039 0x7e488835e803b 0x1414269867101bd) (w 0xecc00f82d10b4e 0xfdc20989c106f6 0x16447189010daa 0x33c1c9801d0b5a)))) (q (q (q (w 0x9ec12882ff0086 0x8c00180471026 0x5c01280c701de 0x25dc4e040178096) (w 0xe341ce810513ae 0x1f402380230006 0x5c436a4017802e 0x1b3a00ec0ef00b2)) (q (w 0x742d6805902e2 0x5c077806b05fa 0x4c41eb84ca802f 0xc1d083610c72) (w 0x760a580230136 0x16b44df81130275 0x175454882610412 0x18b40938871023a))) (q (q (w 0x44007862501b2 0x254161869b00ca 0xb4c00e8025018e 0x734128855f05b2) (w 0x11c00d881304f6 0x5c07784e10046 0x25dc00682fe803b 0x26c077800306c2)) (q (w 0x4ea010c02309c2 0x47454882090b5a 0x364316812710e2 0xb641698011001e) (w 0x254128855f0d36 0x6c409827b039a 0x3e0778023008e 0x36c0048021004a))))) (q (q (q (q (w 0x5c011801d026e 0x2401f80188013 0x1c00b84e10136 0x7b2003c0050046) (w 0x1459d8007000a 0x260028b3a800f 0xb7413d8251003d 0x460ea80471026)) (q (w 0x5e077809105fd 0x15fa00cc11b03a9 0x19b41be82fd10e6 0x640d8803300d6) (w 0x5c01280c70902 0x754023804b04f6 0x1c002802301de 0x1b5200bc00503da))) (q (q (w 0x16401987e1024a 0x120413d806b002a 0x11c02580190022 0x3bc32280c703aa) (w 0x8c08c802503da 0x1c00b800509c2 0x19ba003c0e90012 0x1459d8007000a)) (q (w 0xb4425f8074800f 0x31c20d8829003e 0x16fc05a802501a2 0xc07784af0016) (w 0x233a004c02304f6 0x1641d280f30b5a 0x94063805d0022 0x3bc00480190082)))) (q (q (q (w 0x51c003800301ce 0x19140f6804704f6 0x34c07b4009800a 0x12fc1d0800d0c72) (w 0x138404d814b0006 0x4c105400b8046 0x25c05183250226 0x18e4438814d14fe)) (q (w 0x18b4409800f1052 0x10c06c860f0baa 0x188c312861f008a 0x25416182fd0d36) (w 0x2c01280c70002 0x1c0018023016a 0x1914023827b0296 0x7b4004801b039a))) (q (q (w 0xbf2000c0ef000a 0x157c409806b0242 0x6c0e680010032 0x3bc0f686450012) (w 0x14023827b000e 0x1c02a80051676 0x8680f501d2 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h59 h61 h95 h97 h109 h110 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4145,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1011 82),Z2020,Z3496⟩,⟨Z406,Z1247,Z2229,Z3784⟩,⟨Z605,Z1442,(R (R Z2645 u119 119) u123 123),Z3946⟩,⟨Z808,Z1768,(R (R Z2964 u123 123) u125 125),Z4039⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4165,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,Z2054,Z3575⟩,⟨(R u65 Z452 65),(R u18 Z1296 18),Z2258,Z3858⟩,⟨Z646,Z1504,Z2692,Z3970⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),(R (R Z3118 u123 123) u128 128),Z4061⟩⟩,⟨⟨(R u65 Z226 65),(R u95 Z1160 95),(R u109 Z2103 109),Z3639⟩,⟨Z524,(R (R Z1366 u31 31) u59 59),(R u110 (R u109 Z2359 109) 110),Z3901⟩,⟨(R u110 Z715 110),(R u127 (R u95 Z1583 95) 127),Z2755,Z3989⟩,⟨(R u82 Z910 82),Z1881,Z3317,Z4085⟩⟩,⟨⟨(R u7 Z315 7),Z1214,Z2170,Z3721⟩,⟨Z559,Z1404,(R (R Z2537 u97 97) u114 114),Z3925⟩,⟨Z784,(R u95 Z1637 95),Z2901,Z4019⟩,⟨Z962,(R u110 (R u98 Z1948 98) 110),Z3439,(R Z4113 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,Z2039,Z3524⟩,⟨(R u1 Z421 1),Z1267,Z2235,Z3792⟩,⟨Z614,(R u61 Z1465 61),Z2653,Z3956⟩,⟨Z814,Z1780,Z2990,Z4046⟩⟩,⟨⟨Z172,(R u82 Z1103 82),Z2058,Z3602⟩,⟨Z488,(R u18 Z1306 18),Z2265,Z3863⟩,⟨(R u109 Z654 109),Z1514,(R Z2699 u114 114),Z3976⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),(R (R Z3122 u123 123) u128 128),Z4065⟩⟩,⟨⟨(R Z244 u71 71),Z1186,(R u34 Z2119 34),Z3665⟩,⟨Z532,(R u95 Z1372 95),(R u110 Z2370 110),Z3906⟩,⟨(R u7 Z729 7),(R u127 (R u95 Z1592 95) 127),Z2783,Z3996⟩,⟨Z924,Z1894,Z3324,Z4095⟩⟩,⟨⟨(R u7 Z319 7),Z1223,(R (R Z2196 u47 47) u59 59),Z3758⟩,⟨Z572,Z1424,(R u34 (R u18 Z2560 18) 34),Z3931⟩,⟨Z788,(R u34 (R u1 Z1666 1) 34),(R (R Z2910 u119 119) u128 128),Z4025⟩,⟨Z967,(R (R Z1979 u47 47) u55 55),Z3458,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4157 u126 126),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1057,Z2043,Z3542⟩,⟨(R u65 Z434 65),Z1277,Z2242,Z3826⟩,⟨Z618,(R u95 Z1485 95),Z2673,Z3961⟩,⟨Z818,Z1790,(R (R Z3012 u114 114) u126 126),Z4050⟩⟩,⟨⟨Z185,(R u82 Z1115 82),Z2068,Z3616⟩,⟨(R Z510 u66 66),(R u82 Z1325 82),Z2269,Z3874⟩,⟨(R u109 Z663 109),Z1527,Z2732,(R Z3980 u126 126)⟩,⟨(R u18 Z891 18),(R u98 Z1838 98),(R u63 (R u61 Z3135 61) 63),Z4073⟩⟩,⟨⟨Z281,Z1191,(R u98 Z2145 98),Z3684⟩,⟨Z544,Z1394,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3914⟩,⟨(R (R Z772 u71 71) u111 111),(R u127 (R u95 Z1598 95) 127),(R (R Z2805 u114 114) u126 126),Z4009⟩,⟨Z937,(R u34 Z1911 34),Z3333,Z4103⟩⟩,⟨⟨(R u7 Z362 7),Z1227,(R (R Z2219 u111 111) u123 123),Z3762⟩,⟨Z593,Z1432,(R (R Z2615 u55 55) u59 59),Z3937⟩,⟨Z792,(R u34 Z1723 34),(R u61 Z2931 61),Z4030⟩,⟨(R u18 Z983 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3464,(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4161 u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1065,Z2047,Z3560⟩,⟨(R u65 Z446 65),Z1287,Z2254,Z3831⟩,⟨Z630,Z1500,Z2681,Z3965⟩,⟨Z822,(R Z1795 u97 97),(R (R Z3093 u59 59) u64 64),Z4056⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1129,Z2094,Z3620⟩,⟨Z518,Z1337,(R u109 Z2320 109),Z3896⟩,⟨(R Z694 u46 46),Z1534,(R (R Z2750 u119 119) u125 125),Z3985⟩,⟨(R u82 Z902 82),Z1850,(R u61 Z3184 61),Z4077⟩⟩,⟨⟨(R u7 Z308 7),Z1202,(R u110 (R u98 Z2154 98) 110),Z3704⟩,⟨Z551,Z1399,(R (R Z2486 u111 111) u128 128),Z3919⟩,⟨Z780,(R (R Z1628 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),(R Z4015 u126 126)⟩,⟨Z950,(R u98 Z1937 98),Z3351,Z4109⟩⟩,⟨⟨(R Z402 u71 71),Z1231,Z2224,Z3769⟩,⟨Z599,Z1438,Z2623,Z3942⟩,⟨Z796,(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨(R u82 Z1000 82),Z2013,Z3489,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4147,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1012 82),Z2021,Z3500⟩,⟨(R u1 Z411 1),Z1248,Z2230,Z3787⟩,⟨Z607,Z1447,(R (R Z2646 u119 119) u123 123),Z3949⟩,⟨Z810,Z1777,Z2965,Z4041⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4166 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1081 18),Z2055,Z3577⟩,⟨Z455,(R u18 Z1297 18),Z2259,Z3860⟩,⟨(R u109 Z648 109),Z1510,Z2693,Z3972⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R (R Z3119 u123 123) u128 128),Z4062⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1178 u71 71) u119 119),Z2106,Z3641⟩,⟨Z528,(R (R Z1367 u31 31) u59 59),(R u110 (R u109 Z2362 109) 110),Z3902⟩,⟨(R u110 Z716 110),(R u127 (R u95 Z1586 95) 127),Z2767,Z3993⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u109 Z1886 109),Z3318,Z4087⟩⟩,⟨⟨(R u7 Z316 7),Z1215,(R (R Z2191 u47 47) u59 59),Z3722⟩,⟨Z562,Z1406,(R (R Z2538 u97 97) u114 114),Z3926⟩,⟨Z785,(R u95 Z1640 95),(R (R Z2906 u119 119) u128 128),Z4020⟩,⟨Z963,(R u110 (R u98 Z1949 98) 110),Z3441,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1039,Z2040,Z3536⟩,⟨(R u1 Z423 1),Z1268,Z2236,Z3794⟩,⟨Z615,(R u61 Z1466 61),Z2654,Z3957⟩,⟨Z815,Z1781,Z2994,Z4047⟩⟩,⟨⟨Z174,(R u82 Z1107 82),Z2059,Z3613⟩,⟨Z497,Z1311,Z2266,Z3864⟩,⟨(R u109 Z657 109),Z1515,Z2700,Z3977⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),(R u63 (R u61 Z3125 61) 63),Z4067⟩⟩,⟨⟨Z247,Z1187,(R u34 Z2125 34),Z3670⟩,⟨Z539,(R u95 Z1373 95),(R (R u110 Z2381 110) u126 126),Z3907⟩,⟨(R u7 Z735 7),(R u127 (R u95 Z1594 95) 127),Z2789,Z4000⟩,⟨Z926,(R u109 Z1898 109),Z3325,Z4097⟩⟩,⟨⟨(R u7 Z320 7),Z1224,Z2198,Z3759⟩,⟨Z586,Z1426,(R u34 (R u18 Z2561 18) 34),Z3934⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),Z2912,Z4026⟩,⟨Z970,Z1985,Z3460,Z4120⟩⟩⟩,⟨⟨⟨⟨Z88,Z4158,Z88,Z88⟩,Z1058,Z2044,Z3543⟩,⟨(R u65 Z440 65),Z1280,Z2250,Z3828⟩,⟨Z619,(R u95 Z1487 95),Z2678,Z3962⟩,⟨Z819,Z1791,(R (R Z3017 u114 114) u126 126),Z4051⟩⟩,⟨⟨Z187,(R u82 Z1120 82),(R Z2089 u45 45),Z3617⟩,⟨Z512,(R u82 Z1328 82),Z2270,Z3875⟩,⟨(R u109 Z664 109),Z1528,Z2736,Z3981⟩,⟨(R u18 Z894 18),(R u98 Z1839 98),(R u63 (R u61 Z3137 61) 63),Z4074⟩⟩,⟨⟨Z282,Z1192,(R u110 (R u98 Z2148 98) 110),Z3686⟩,⟨Z545,Z1395,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3915⟩,⟨Z777,(R u127 (R u95 Z1599 95) 127),Z2859,Z4010⟩,⟨Z938,(R u34 Z1918 34),Z3335,Z4105⟩⟩,⟨⟨Z395,Z1228,(R (R Z2221 u111 111) u123 123),Z3763⟩,⟨Z594,Z1433,(R (R Z2616 u55 55) u59 59),Z3938⟩,⟨Z793,(R u34 (R Z1729 u2 2) 34),Z2946,Z4031⟩,⟨(R u82 Z997 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3465,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4162,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,Z2051,Z3561⟩,⟨(R u65 Z447 65),Z1288,Z2255,Z3832⟩,⟨Z632,Z1501,Z2682,Z3966⟩,⟨Z823,(R Z1796 u97 97),(R (R Z3094 u59 59) u64 64),Z4057⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u7 Z1135 7),(R u109 Z2096 109),Z3632⟩,⟨Z519,Z1341,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3897⟩,⟨(R Z695 u46 46),Z1538,(R Z2751 u125 125),Z3986⟩,⟨(R u82 Z903 82),Z1852,(R u61 Z3186 61),(R Z4078 u126 126)⟩⟩,⟨⟨(R u7 Z309 7),Z1210,(R u98 Z2157 98),Z3706⟩,⟨Z556,Z1400,Z2488,Z3922⟩,⟨Z781,(R (R Z1629 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),(R Z4016 u126 126)⟩,⟨Z952,(R u110 (R u98 Z1942 98) 110),Z3357,Z4110⟩⟩,⟨⟨(R Z403 u71 71),Z1235,Z2226,Z3771⟩,⟨Z600,Z1439,Z2636,Z3943⟩,⟨Z797,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2960 u123 123) u125 125),Z4035⟩,⟨(R u82 Z1007 82),Z2014,Z3491,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4149,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,Z2028,Z3501⟩,⟨(R u1 Z415 1),Z1260,Z2231,Z3789⟩,⟨Z612,(R u61 Z1454 61),Z2647,Z3950⟩,⟨Z812,Z1778,Z2977,Z4044⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4167 u126 126),(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z1083 18),Z2056,Z3578⟩,⟨Z478,(R u18 Z1299 18),Z2261,Z3861⟩,⟨(R u109 Z651 109),Z1512,(R Z2696 u114 114),Z3973⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),(R (R Z3120 u123 123) u128 128),Z4063⟩⟩,⟨⟨(R u65 Z238 65),Z1182,(R u109 Z2109 109),Z3644⟩,⟨Z529,(R u95 Z1368 95),(R u110 (R u109 Z2364 109) 110),Z3903⟩,⟨Z718,(R u127 (R u95 Z1588 95) 127),Z2768,Z3994⟩,⟨Z917,(R u109 Z1892 109),Z3319,Z4091⟩⟩,⟨⟨(R u7 Z317 7),Z1218,(R (R Z2193 u47 47) u59 59),Z3724⟩,⟨Z564,Z1407,(R u34 (R u18 Z2551 18) 34),Z3928⟩,⟨Z786,(R Z1658 u128 128),(R (R Z2907 u119 119) u128 128),Z4022⟩,⟨Z964,(R u98 Z1950 98),Z3445,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4155,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1048,Z2041,Z3539⟩,⟨(R u1 Z424 1),Z1271,Z2240,Z3800⟩,⟨Z616,(R u95 Z1475 95),Z2670,Z3958⟩,⟨Z816,Z1782,Z2995,Z4048⟩⟩,⟨⟨Z176,(R u82 Z1109 82),Z2063,Z3614⟩,⟨Z498,(R u82 Z1316 82),Z2267,Z3866⟩,⟨(R u109 Z659 109),Z1516,(R u61 Z2709 61),Z3978⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R u63 (R u61 Z3126 61) 63),Z4068⟩⟩,⟨⟨Z275,Z1189,(R u34 Z2131 34),Z3680⟩,⟨Z542,(R u95 Z1379 95),Z2435,Z3909⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1595 95) 127),Z2795,Z4007⟩,⟨Z935,(R Z1901 u97 97),Z3327,Z4099⟩⟩,⟨⟨(R u7 Z321 7),Z1225,Z2211,Z3760⟩,⟨Z588,Z1429,Z2594,Z3935⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),(R u61 Z2919 61),Z4028⟩,⟨(R u18 Z971 18),(R (R Z2005 u111 111) u119 119),Z3462,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4159,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1059,Z2045,Z3553⟩,⟨(R u65 Z441 65),Z1282,Z2252,Z3829⟩,⟨Z620,Z1490,Z2679,Z3963⟩,⟨Z820,Z1792,Z3071,Z4053⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1121 82),(R u109 Z2091 109),Z3618⟩,⟨Z513,(R u82 Z1329 82),(R u110 (R u109 Z2307 109) 110),Z3881⟩,⟨Z665,Z1529,(R (R Z2747 u119 119) u125 125),Z3982⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R u63 (R u61 Z3139 61) 63),Z4075⟩⟩,⟨⟨Z287,Z1197,(R u98 Z2151 98),Z3697⟩,⟨Z547,Z1397,(R (R Z2460 u47 47) u64 64),(R Z3917 u126 126)⟩,⟨Z778,(R u95 Z1600 95),Z2871,Z4011⟩,⟨Z940,(R u98 Z1932 98),Z3337,Z4106⟩⟩,⟨⟨(R Z400 u71 71),Z1229,(R (R Z2222 u111 111) u123 123),Z3764⟩,⟨Z595,Z1436,(R (R Z2619 u55 55) u59 59),(R Z3939 u126 126)⟩,⟨Z794,(R u98 Z1735 98),Z2947,Z4032⟩,⟨(R u82 Z998 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3467,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4163,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1070,Z2052,Z3566⟩,⟨(R u65 Z449 65),(R u18 Z1290 18),Z2256,Z3847⟩,⟨(R Z643 u45 45),Z1502,Z2690,Z3967⟩,⟨Z824,Z1799,(R (R Z3096 u59 59) u64 64),Z4059⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1151 u31 31) u55 55),Z2100,Z3635⟩,⟨Z520,(R (R Z1363 u31 31) u59 59),(R u110 (R u109 Z2356 109) 110),Z3899⟩,⟨Z702,Z1540,(R (R Z2752 u119 119) u125 125),Z3987⟩,⟨(R u82 Z906 82),(R Z1877 u45 45),Z3195,Z4079⟩⟩,⟨⟨(R u7 Z310 7),Z1212,(R u110 (R u98 Z2160 98) 110),Z3716⟩,⟨Z557,Z1401,Z2513,Z3923⟩,⟨Z782,(R (R Z1630 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z4017⟩,⟨Z953,(R u98 Z1943 98),Z3388,Z4111⟩⟩,⟨⟨(R Z404 u71 71),Z1236,Z2227,Z3773⟩,⟨Z601,Z1440,(R (R Z2641 u119 119) u123 123),Z3944⟩,⟨Z804,Z1746,(R (R Z2961 u123 123) u125 125),Z4036⟩,⟨(R u82 Z1008 82),Z2016,Z3493,(R Z4140 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4151 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2031,Z3517⟩,⟨(R u1 Z420 1),Z1265,Z2233,Z3791⟩,⟨Z613,(R u61 Z1457 61),Z2652,Z3952⟩,⟨Z813,Z1779,Z2978,Z4045⟩⟩,⟨⟨(R Z164 u2 2),(R u18 Z1087 18),Z2057,Z3579⟩,⟨Z486,(R u18 Z1305 18),Z2262,Z3862⟩,⟨(R u109 Z653 109),Z1513,(R Z2697 u114 114),Z3975⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R Z3121 u123 123),(R Z4064 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z1184,(R Z2114 u97 97),Z3661⟩,⟨Z531,Z1370,(R u110 Z2368 110),Z3904⟩,⟨Z724,(R u127 (R u95 Z1589 95) 127),Z2782,Z3995⟩,⟨Z922,(R u109 Z1893 109),Z3321,Z4093⟩⟩,⟨⟨(R u7 Z318 7),Z1222,(R (R Z2195 u47 47) u59 59),Z3756⟩,⟨Z565,Z1413,(R u34 (R u18 Z2557 18) 34),Z3929⟩,⟨Z787,(R u34 (R u1 Z1663 1) 34),(R (R Z2909 u119 119) u128 128),Z4023⟩,⟨Z966,Z1958,Z3452,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4156,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,Z2042,Z3540⟩,⟨(R u1 Z426 1),Z1274,Z2241,Z3823⟩,⟨Z617,(R u95 Z1484 95),Z2671,(R Z3960 u126 126)⟩,⟨Z817,Z1789,Z3001,(R Z4049 u126 126)⟩⟩,⟨⟨Z184,(R u82 Z1113 82),Z2064,Z3615⟩,⟨(R Z509 u66 66),(R u82 Z1323 82),Z2268,Z3868⟩,⟨(R u109 Z660 109),Z1525,(R u61 Z2718 61),Z3979⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),(R u63 (R u61 Z3128 61) 63),Z4070⟩⟩,⟨⟨Z276,Z1190,(R u34 Z2132 34),Z3683⟩,⟨Z543,(R Z1391 u123 123),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3913⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1597 95) 127),(R (R Z2804 u114 114) u126 126),Z4008⟩,⟨Z936,Z1905,Z3328,(R Z4101 u126 126)⟩⟩,⟨⟨Z353,Z1226,(R (R Z2217 u111 111) u123 123),Z3761⟩,⟨Z590,Z1430,Z2604,Z3936⟩,⟨Z791,(R u34 Z1720 34),Z2922,Z4029⟩,⟨(R u18 Z982 18),(R (R Z2006 u71 71) u111 111),Z3463,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4160,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1064,Z2046,Z3559⟩,⟨(R u65 Z443 65),Z1285,Z2253,Z3830⟩,⟨Z621,(R Z1498 u125 125),Z2680,Z3964⟩,⟨Z821,(R Z1794 u97 97),(R (R Z3092 u59 59) u64 64),Z4054⟩⟩,⟨⟨(R Z191 u66 66),Z1126,Z2093,Z3619⟩,⟨Z515,(R u82 Z1332 82),(R u110 (R u109 Z2309 109) 110),Z3895⟩,⟨Z671,Z1532,(R (R Z2748 u119 119) u125 125),Z3984⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),(R u61 Z3182 61),Z4076⟩⟩,⟨⟨Z288,Z1200,(R u98 Z2152 98),Z3703⟩,⟨Z548,Z1398,(R u110 Z2476 110),Z3918⟩,⟨Z779,Z1606,(R (R Z2880 u55 55) u64 64),Z4013⟩,⟨Z949,(R u110 (R u98 Z1936 98) 110),Z3339,Z4108⟩⟩,⟨⟨(R Z401 u71 71),Z1230,Z2223,Z3765⟩,⟨Z597,Z1437,(R (R Z2620 u55 55) u59 59),Z3940⟩,⟨Z795,(R u98 Z1736 98),Z2958,(R Z4033 u126 126)⟩,⟨(R u82 Z999 82),Z2011,Z3488,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R Z4164 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1072,Z2053,Z3572⟩,⟨(R u65 Z450 65),(R u18 Z1293 18),Z2257,Z3854⟩,⟨Z645,Z1503,Z2691,Z3969⟩,⟨Z826,(R u34 Z1802 34),Z3111,Z4060⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u95 Z1157 95),(R u109 Z2102 109),Z3637⟩,⟨Z522,(R (R Z1364 u31 31) u59 59),(R u110 (R u109 Z2357 109) 110),Z3900⟩,⟨Z714,(R Z1548 u126 126),Z2753,Z3988⟩,⟨(R u82 Z907 82),(R u109 Z1880 109),(R (R Z3203 u46 46) u64 64),Z4081⟩⟩,⟨⟨(R u7 Z314 7),Z1213,(R u110 (R u98 Z2161 98) 110),Z3719⟩,⟨Z558,Z1403,Z2525,Z3924⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),Z2898,Z4018⟩,⟨Z961,(R u98 Z1944 98),Z3434,Z4112⟩⟩,⟨⟨Z405,Z1238,Z2228,Z3774⟩,⟨Z604,Z1441,(R (R Z2642 u119 119) u123 123),Z3945⟩,⟨Z805,Z1763,(R Z2963 u125 125),Z4038⟩,⟨(R u82 Z1009 82),Z2019,Z3495,Z4143⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
