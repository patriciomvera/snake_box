import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1106479 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 516127) (lf 16175177937) (lf 13087653934)) (node (lf 118209782161559) (lf 14832738507) (lf 3187075) (lf 126458467762266)) (node (lf 100617059377319) (lf 1761433) (lf 3408215) (lf 100617059377319)) (node (lf 102816619585683) (lf 1612345848116297798) (lf 117657408552976) (lf 102816619585683))) (node (node (lf 11208302727) (lf 811075) (lf 2007157) (lf 126456051843126)) (node (lf 120407060603027) (lf 1712209) (lf 3522847) (lf 133056611369066)) (node (lf 15637881001) (lf 120410684874907) (lf 3424615) (lf 15637881001)) (node (lf 11437260579666835849238) (lf 136904835915945) (lf 128653061865496) (lf 11437260579666835849238))) (node (node (lf 918828892453732493) (lf 56630687948871) (lf 1693423836756607032) (lf 14362001475)) (node (lf 10551960982613777367054) (lf 50033618214931) (lf 3309875) (lf 10551960982613777367054)) (node (lf 7315234859) (lf 16980353229) (lf 3391859) (lf 7315234859)) (node (lf 3825541145) (lf 1062978719843958954) (lf 548894) (lf 3825541145))) (node (node (lf 14161207443) (lf 58829979639883) (lf 139104597410012) (lf 126457662455886)) (node (lf 1417385) (lf 1810645) (lf 3506497) (lf 1417385)) (node (lf 792729753094504590) (lf 106994141370980030466244642) (lf 3416479) (lf 792729753094504590)) (node (lf 11584834533905444192282) (lf 1974503) (lf 1597603) (lf 11584834533905444192282)))) (node (node (node (lf 1597575) (lf 4228309039) (lf 1990771) (lf 11677769774)) (node (lf 963853893275631750) (lf 15906480269) (lf 3350935) (lf 138553095848026)) (node (lf 100617059360903) (lf 2040009) (lf 3539287) (lf 100617059360903)) (node (lf 8929061900174174208146) (lf 15638257891) (lf 136349106503696) (lf 8929061900174174208146))) (node (node (lf 11208417415) (lf 1859779) (lf 68727329415221) (lf 136351656640566)) (node (lf 120409073868947) (lf 14027448521) (lf 3326245) (lf 136355548954736)) (node (lf 58827026571307) (lf 120410617757850) (lf 3391851) (lf 58827026571307)) (node (lf 100617327796375) (lf 9150634525732254580904) (lf 138548666662936) (lf 100617327796375))) (node (node (lf 43433863553039) (lf 113812943986823) (lf 16712114361) (lf 15436636262)) (node (lf 88521156264080) (lf 133605361361107) (lf 3473719) (lf 88521156264080)) (node (lf 11879686285) (lf 6376087631) (lf 3539315) (lf 11879686285)) (node (lf 101717107974297) (lf 68726792478765) (lf 14630469662) (lf 101717107974297))) (node (node (lf 954862087250813074) (lf 120410416455883) (lf 1139544861982818492) (lf 136353267253326)) (node (lf 1876141) (lf 52232641470535) (lf 3195205) (lf 1876141)) (node (lf 132503030849705) (lf 8929278099347788546210) (lf 3359103) (lf 132503030849705)) (node (lf 103366643826858) (lf 1925327) (lf 14631067738) (lf 103366643826858)))) (node (node (node (lf 1335443) (lf 175930450886712) (lf 1666395090623021106) (lf 131953073193006)) (node (lf 32437673631771) (lf 52232104534087) (lf 3547567) (lf 16242221170)) (node (lf 1384489) (lf 1794139) (lf 3490139) (lf 1384489)) (node (lf 12685058227) (lf 1908841) (lf 100065759117336) (lf 12685058227))) (node (node (lf 1138699) (lf 1679561) (lf 139104933028053) (lf 117660227125306)) (node (lf 1279072873654419468) (lf 14027432081) (lf 3309867) (lf 138555109113976)) (node (lf 90067113590792198824411146) (lf 14832853197) (lf 3342701) (lf 90067113590792198824411146)) (node (lf 100617260679318) (lf 1630362445917470794) (lf 131951865233436) (lf 100617260679318))) (node (node (lf 96216999387271) (lf 8486466154191170060422) (lf 14020102025498824900700) (lf 16241942642)) (node (lf 811043) (lf 8043744303020015894674) (lf 3391803) (lf 811043)) (node (lf 25841409253391) (lf 6375989279) (lf 3424633) (lf 25841409253391)) (node (lf 136901614297241) (lf 132507057873101) (lf 15704342558) (lf 136901614297241))) (node (node (lf 47830836387863) (lf 120410416439435) (lf 210015311609918) (lf 15369683030)) (node (lf 30239724216359) (lf 12617996332616565440534) (lf 3211591) (lf 30239724216359)) (node (lf 1466419) (lf 958565) (lf 3473791) (lf 1466419)) (node (lf 139100906021045) (lf 1695919) (lf 16107462768) (lf 139100906021045)))) (node (node (node (lf 1543626759) (lf 21475885112) (lf 134156727894226) (lf 102266795671606)) (node (lf 50031738724379) (lf 12322848423588720623630) (lf 3408159) (lf 133056342933606)) (node (lf 11342766217) (lf 12765570287955624935450) (lf 3309923) (lf 11342766217)) (node (lf 16443220149) (lf 66527500754985) (lf 117657945423896) (lf 16443220149))) (node (node (lf 11476885643) (lf 1026937276964864194) (lf 9298276040562678857908) (lf 131953878499386)) (node (lf 52228882915343) (lf 16174948497) (lf 3457327) (lf 52228882915343)) (node (lf 129205167055019) (lf 139103053766861) (lf 3457393) (lf 129205167055019)) (node (lf 8120639543) (lf 15906726115) (lf 1335326) (lf 8120639543))) (node (node (lf 7674638247921714299016) (lf 1712329) (lf 139104664527069) (lf 117661569302606)) (node (lf 1859747) (lf 7852499029) (lf 3375425) (lf 1859747)) (node (lf 11879702699) (lf 14765654176) (lf 3187075) (lf 11879702699)) (node (lf 32439015923739) (lf 132507057627309) (lf 16912449566) (lf 32439015923739))) (node (node (lf 47830836371463) (lf 5436448843) (lf 8658034801) (lf 133055269191766)) (node (lf 56628540203047) (lf 1761493) (lf 3359055) (lf 56628540203047)) (node (lf 63225878470707) (lf 2007269) (lf 10939924496) (lf 63225878470707)) (node (lf 851282596235411612) (lf 1657395039200706664) (lf 16912769148) (lf 851282596235411612))))) (node (node (node (node (lf 1138823) (lf 4228341815) (lf 16175177905) (lf 113261375242286)) (node (lf 118209782145171) (lf 15906480331) (lf 3227907) (lf 128657491050586)) (node (lf 100616656707719) (lf 16711868617) (lf 3424599) (lf 100616656707719)) (node (lf 133603213631667) (lf 1612345848116297766) (lf 119856431841296) (lf 133603213631667))) (node (node (lf 10134610055) (lf 1630403) (lf 68727597867123) (lf 128655075131446)) (node (lf 102814874558603) (lf 62127843434569) (lf 3178789) (lf 136355146301546)) (node (lf 8560118009301034123400) (lf 120960977617098) (lf 3457383) (lf 8560118009301034123400)) (node (lf 11437260579116744491030) (lf 136905372803273) (lf 131951596797976) (lf 11437260579116744491030))) (node (node (lf 1171471) (lf 56630151012359) (lf 1693419988130267192) (lf 14362894422)) (node (lf 10805813401) (lf 120410953392339) (lf 3359031) (lf 10805813401)) (node (lf 12684992683) (lf 14832738461) (lf 3424627) (lf 12684992683)) (node (lf 8120639529) (lf 1941613) (lf 1597470) (lf 8120639529))) (node (node (lf 12013756563) (lf 50033081278475) (lf 139104597409980) (lf 128656685744206)) (node (lf 1482921) (lf 2007253) (lf 3522881) (lf 1482921)) (node (lf 97318524526737) (lf 133606435250403) (lf 3441021) (lf 97318524526737)) (node (lf 103916399648939) (lf 1974479) (lf 13825761358) (lf 103916399648939)))) (node (node (node (lf 1204363) (lf 4228309023) (lf 1666395641519816786) (lf 15369355310)) (node (lf 10805780631) (lf 8707854109071898132620) (lf 3449251) (lf 15436914790)) (node (lf 127005875364007) (lf 1646745) (lf 3359067) (lf 127005875364007)) (node (lf 3825639475) (lf 15504007367) (lf 10200793112) (lf 3825639475))) (node (node (lf 13355901063) (lf 11953940565911115726914) (lf 68727597867093) (lf 138550679928886)) (node (lf 120409073868939) (lf 16174948559) (lf 3211559) (lf 138554572243056)) (node (lf 32438747488267) (lf 1810525) (lf 3441003) (lf 32438747488267)) (node (lf 101167352135846) (lf 9150666052578913616040) (lf 10469228572) (lf 101167352135846))) (node (node (lf 43433863667727) (lf 118211393151111) (lf 16712016057) (lf 15705071722)) (node (lf 319523) (lf 133605361377491) (lf 3506487) (lf 319523)) (node (lf 15906250925) (lf 6376087583) (lf 3252619) (lf 15906250925)) (node (lf 136901614297269) (lf 59930564993069) (lf 827422) (lf 136901614297269))) (node (node (lf 1237015) (lf 129207314784459) (lf 1056863) (lf 138552290541646)) (node (lf 1876149) (lf 1540282755446358086) (lf 3227973) (lf 1876149)) (node (lf 132503030833297) (lf 827491) (lf 3383707) (lf 132503030833297)) (node (lf 103366643826842) (lf 1925295) (lf 15436374118) (lf 103366643826842)))) (node (node (node (lf 1597587) (lf 175930450886712) (lf 134706483716307) (lf 133052584837166)) (node (lf 50029859676187) (lf 52232104534031) (lf 3383707) (lf 16644874360)) (node (lf 3825541159) (lf 51133398278219) (lf 3244383) (lf 3825541159)) (node (lf 16443154611) (lf 66528037642343) (lf 102264782405656) (lf 16443154611))) (node (node (lf 1812062219) (lf 1745101) (lf 139104933028021) (lf 119859250413626)) (node (lf 103914654638235) (lf 132505178579089) (lf 3359023) (lf 103914654638235)) (node (lf 102816082665643) (lf 16980353243) (lf 3375473) (lf 102816082665643)) (node (lf 1515577) (lf 1630362445917470762) (lf 136349911810076) (lf 1515577))) (node (node (lf 113809185431687) (lf 5436416071) (lf 1711438235534524524) (lf 16643981379)) (node (lf 1368227) (lf 8929188018558074372242) (lf 3506491) (lf 1368227)) (node (lf 1360121175480811558) (lf 12913148743045081579550) (lf 3449251) (lf 1360121175480811558)) (node (lf 833265998702641304) (lf 139104127639757) (lf 16107044894) (lf 833265998702641304))) (node (node (lf 30238247673863) (lf 129207314768011) (lf 8658067577) (lf 126458199326806)) (node (lf 56628003282983) (lf 14430134471) (lf 3342663) (lf 56628003282983)) (node (lf 32439284441139) (lf 1876195) (lf 3506559) (lf 32439284441139)) (node (lf 103916399599773) (lf 1080992568866095278) (lf 16241680498) (lf 103916399599773)))) (node (node (node (lf 2617368583) (lf 581699) (lf 134156727894194) (lf 113261912113206)) (node (lf 50029859659787) (lf 12322848423588720590862) (lf 3440927) (lf 136354877866086)) (node (lf 15637749927) (lf 12765570287405265141786) (lf 3342691) (lf 15637749927)) (node (lf 1499191) (lf 57731273269289) (lf 119856968712216) (lf 1499191))) (node (node (lf 13624369291) (lf 1630279) (lf 2039929) (lf 136351925076026)) (node (lf 10551816850382935736334) (lf 1728595) (lf 3506479) (lf 10551816850382935736334)) (node (lf 6862972516324592599178) (lf 139103053766813) (lf 3482023) (lf 6862972516324592599178)) (node (lf 66524279136281) (lf 15906726091) (lf 11677319198) (lf 66524279136281))) (node (node (lf 3422773267) (lf 1908937) (lf 139104664527037) (lf 119860592590926)) (node (lf 10773348927599370633250) (lf 1745107) (lf 3408193) (lf 10773348927599370633250)) (node (lf 11879702695) (lf 1859683) (lf 3219847) (lf 11879702695)) (node (lf 1414164371814629418) (lf 139104127393965) (lf 11677319203) (lf 1414164371814629418))) (node (node (lf 47832447049751) (lf 5167996941) (lf 1056889) (lf 136353804124246)) (node (lf 56628540137479) (lf 16711868629) (lf 3440975) (lf 56628540137479)) (node (lf 63225610002451) (lf 1892455) (lf 95667175669776) (lf 63225610002451)) (node (lf 516155) (lf 1657386792527921232) (lf 100067235512366) (lf 516155))))) (node (node (node (node (lf 1204359) (lf 4228341807) (lf 16175145137) (lf 117659421818926)) (node (lf 118209782145159) (lf 15906513101) (lf 3293443) (lf 131956025983066)) (node (lf 127005875314855) (lf 2040021) (lf 3473751) (lf 127005875314855)) (node (lf 133602945163411) (lf 1612345848116068390) (lf 126453501706256) (lf 133602945163411))) (node (node (lf 11208351879) (lf 1663171) (lf 66528306159701) (lf 131953610063926)) (node (lf 120407060603019) (lf 62127843434513) (lf 3195173) (lf 138554169589866)) (node (lf 1400875) (lf 120960977617050) (lf 3506535) (lf 1400875)) (node (lf 101717107957927) (lf 136905372803241) (lf 133051108442136) (lf 101717107957927))) (node (node (lf 25840603766799) (lf 98530627489893313900199942) (lf 1693423836756508728) (lf 14631329882)) (node (lf 10805813393) (lf 133605092925651) (lf 3408183) (lf 10805813393)) (node (lf 15906218155) (lf 16980353181) (lf 3473779) (lf 15906218155)) (node (lf 8120639513) (lf 68727060930667) (lf 13825064990) (lf 8120639513))) (node (node (lf 14161240211) (lf 58829979607051) (lf 139104597278908) (lf 131955220676686)) (node (lf 1876137) (lf 16443482325) (lf 3547567) (lf 1876137)) (node (lf 132503030849709) (lf 8634112179769926238370) (lf 3473789) (lf 132503030849709)) (node (lf 103916399648923) (lf 1974447) (lf 14362001443) (lf 103916399648923)))) (node (node (node (lf 1335435) (lf 4228243487) (lf 1666395641519816754) (lf 126455514972206)) (node (lf 12416458905) (lf 1695823) (lf 3482023) (lf 15705350250)) (node (lf 127005875298439) (lf 2039961) (lf 3391835) (lf 127005875298439)) (node (lf 3557187605) (lf 15504007335) (lf 10939990040) (lf 3557187605))) (node (node (lf 13356032135) (lf 1679555) (lf 139104933028083) (lf 13087752250)) (node (lf 837755303000948874) (lf 14027448465) (lf 3326247) (lf 136355683172466)) (node (lf 58827831894059) (lf 68725718605853) (lf 3457387) (lf 58827831894059)) (node (lf 101167352135830) (lf 1925227) (lf 95667980976156) (lf 101167352135830))) (node (node (lf 96216999387275) (lf 127008023044231) (lf 136905574121656) (lf 16107044931)) (node (lf 352291) (lf 120410953375891) (lf 3522871) (lf 352291)) (node (lf 15906349229) (lf 6376054863) (lf 3375481) (lf 15906349229)) (node (lf 101717107875993) (lf 110016824881924623227781164) (lf 1875998) (lf 101717107875993))) (node (node (lf 17044108140563) (lf 120410282221707) (lf 1056831) (lf 119861129461846)) (node (lf 1026919682631073954) (lf 1540282755446358038) (lf 3293509) (lf 1026919682631073954)) (node (lf 132503030800529) (lf 860261) (lf 3408255) (lf 132503030800529)) (node (lf 103366643761306) (lf 1892559) (lf 15704809578) (lf 103366643761306)))) (node (node (node (lf 873787397950750854) (lf 21475885118) (lf 134706483585203) (lf 136351119769646)) (node (lf 32437539397651) (lf 52232104501263) (lf 3522845) (lf 16913309820)) (node (lf 11879653543) (lf 52232909840411) (lf 3318163) (lf 11879653543)) (node (lf 12685090997) (lf 62129454243913) (lf 13087473688) (lf 12685090997))) (node (node (lf 11476770955) (lf 1876173) (lf 9150688575524852891828) (lf 126456320278586)) (node (lf 8117414155484147122316) (lf 16174948553) (lf 3408175) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 14832853149) (lf 3408241) (lf 129205167038635)) (node (lf 31339772813337) (lf 1630362445917274154) (lf 138548935098396) (lf 31339772813337))) (node (node (lf 113811198713999) (lf 7047094345) (lf 1711438235534524508) (lf 16644595832)) (node (lf 1400995) (lf 8929206032956583854226) (lf 3522875) (lf 1400995)) (node (lf 1360121175480811534) (lf 1810641) (lf 3473785) (lf 1360121175480811534)) (node (lf 1116994424494424216) (lf 130307900154029) (lf 16241279006) (lf 1116994424494424216))) (node (node (lf 47832447000599) (lf 8634004080183119200394) (lf 8658067569) (lf 128657222615126)) (node (lf 56628540153895) (lf 14430134423) (lf 3244363) (lf 56628540153895)) (node (lf 63225610018867) (lf 1908965) (lf 3539327) (lf 63225610018867)) (node (lf 139100906021037) (lf 1974385) (lf 16643981347) (lf 139100906021037)))) (node (node (node (lf 4765048839) (lf 614467) (lf 134156727763122) (lf 117659958689846)) (node (lf 50031738740763) (lf 12322848423038629232654) (lf 3473695) (lf 138553901154406)) (node (lf 12416589993) (lf 121510733439179) (lf 3359079) (lf 12416589993)) (node (lf 11437260579666835947558) (lf 66528037642313) (lf 15369175064) (lf 11437260579666835947558))) (node (node (lf 13624500363) (lf 56630151028807) (lf 1693423836756607080) (lf 138550948364346)) (node (lf 10551960982613777399830) (lf 50033618231379) (lf 3522863) (lf 10551960982613777399830)) (node (lf 8633859947400709554314) (lf 16980353237) (lf 3539313) (lf 8633859947400709554314)) (node (lf 3825639449) (lf 15906726059) (lf 12214255646) (lf 3825639449))) (node (node (lf 10403111059) (lf 1663051) (lf 139104664395965) (lf 13825253454)) (node (lf 1384611) (lf 14832804051) (lf 3440961) (lf 1384611)) (node (lf 11745452199) (lf 63229100089443) (lf 3375485) (lf 11745452199)) (node (lf 1414164371814629402) (lf 8855504637150434525356) (lf 11678277678) (lf 1414164371814629402))) (node (node (lf 100615582834835) (lf 6241787981) (lf 1056881) (lf 138552827412566)) (node (lf 88858040197222780681601030) (lf 1761481) (lf 3457359) (lf 88858040197222780681601030)) (node (lf 92487031301390908245950482) (lf 57731273482279) (lf 13087408144) (lf 92487031301390908245950482)) (node (lf 516151) (lf 1657395039200706640) (lf 102266258800686) (lf 516151))))) (node (node (node (node (lf 1335431) (lf 4228341791) (lf 1085497268139327664) (lf 119858445107246)) (node (lf 819738705199775878) (lf 15906611405) (lf 3326211) (lf 136354072559706)) (node (lf 127004935774343) (lf 1745049) (lf 3490135) (lf 127004935774343)) (node (lf 6863008549520194945170) (lf 1612345298024710182) (lf 133050571571216) (lf 6863008549520194945170))) (node (node (lf 13355835527) (lf 1728707) (lf 68727329415253) (lf 133053121708086)) (node (lf 120409073885339) (lf 14027448525) (lf 3309861) (lf 133057014022256)) (node (lf 32438747504683) (lf 120960977551514) (lf 3359083) (lf 32438747504683)) (node (lf 101717107957911) (lf 8855486620552901755048) (lf 136349643374616) (lf 101717107957911))) (node (node (lf 43432789811215) (lf 118211393167559) (lf 16712114409) (lf 1876163)) (node (lf 10805780625) (lf 118211795902611) (lf 3424567) (lf 10805780625)) (node (lf 12685025453) (lf 6376087639) (lf 3506547) (lf 12685025453)) (node (lf 66524279021593) (lf 62129722712109) (lf 14362001438) (lf 66524279021593))) (node (node (lf 14161436819) (lf 99739700883462732043010058) (lf 139104060407996) (lf 133054732320846)) (node (lf 1482925) (lf 1761367) (lf 3178821) (lf 1482925)) (node (lf 97318524493969) (lf 8929260084949279064226) (lf 3539325) (lf 97318524493969)) (node (lf 102816351084699) (lf 1925351) (lf 14362632278) (lf 102816351084699)))) (node (node (node (lf 1597579) (lf 21475344440) (lf 1666395641519685682) (lf 128654538260526)) (node (lf 1269787) (lf 44535523139655) (lf 3514795) (lf 16108003440)) (node (lf 8486285992611741450374) (lf 1117010369560772760) (lf 3440987) (lf 8486285992611741450374)) (node (lf 12416622771) (lf 1044962122311188646) (lf 95667712540696) (lf 12416622771))) (node (node (lf 900812294652502150) (lf 1745091) (lf 139104664576213) (lf 113262180548666)) (node (lf 981870491076804746) (lf 16174948557) (lf 3162411) (lf 138554706460786)) (node (lf 58827026554891) (lf 14832853205) (lf 3539307) (lf 58827026554891)) (node (lf 101167352037526) (lf 59930565173291) (lf 117658213859356) (lf 101167352037526))) (node (node (lf 113809185431691) (lf 8486430125394151096454) (lf 2072701) (lf 16107724912)) (node (lf 417827) (lf 133605361344659) (lf 3359035) (lf 417827)) (node (lf 1433647) (lf 6376054815) (lf 3408249) (lf 1433647)) (node (lf 136901614297257) (lf 139104396091627) (lf 15435874334) (lf 136901614297257))) (node (node (lf 30238650343447) (lf 129207314800843) (lf 778303) (lf 14362124374)) (node (lf 1368103) (lf 1540282755446259734) (lf 3342661) (lf 1368103)) (node (lf 1080961229026328744) (lf 893029) (lf 3441023) (lf 1080961229026328744)) (node (lf 102816283967642) (lf 1892527) (lf 16107044899) (lf 102816283967642)))) (node (node (node (lf 1105927) (lf 175930450886712) (lf 133605898215603) (lf 138550143057966)) (node (lf 32437539397643) (lf 12322848423588720623686) (lf 3359007) (lf 131956831289446)) (node (lf 12416524455) (lf 12765570287955625001034) (lf 3514795) (lf 12416524455)) (node (lf 16443187381) (lf 62129454243881) (lf 113259898847256) (lf 16443187381))) (node (node (lf 10403045515) (lf 1876181) (lf 9298262528114529304756) (lf 128655343566906)) (node (lf 52228882915351) (lf 14027399313) (lf 3440943) (lf 52228882915351)) (node (lf 102816082649227) (lf 139103053766869) (lf 3441009) (lf 102816082649227)) (node (lf 3825655833) (lf 1630361895557480490) (lf 286750) (lf 3825655833))) (node (node (lf 113811198697607) (lf 1646791) (lf 1711438235534458972) (lf 16913031292)) (node (lf 1466531) (lf 6241820755) (lf 3350935) (lf 1466531)) (node (lf 1360121175480778766) (lf 1810593) (lf 3539321) (lf 1360121175480778766)) (node (lf 1531963) (lf 139104396091597) (lf 16643981342) (lf 1531963))) (node (node (lf 47830836371475) (lf 1679437) (lf 1056893) (lf 131955757547606)) (node (lf 30239724199943) (lf 118211594469526) (lf 3342667) (lf 30239724199943)) (node (lf 32439284424723) (lf 1941733) (lf 9663922192) (lf 32439284424723)) (node (lf 139100906021021) (lf 13577380161132188991568) (lf 16644333688) (lf 139100906021021)))) (node (node (node (lf 10134560903) (lf 680003) (lf 133605831098546) (lf 119858981978166)) (node (lf 102814874558611) (lf 936862535504150670) (lf 3490079) (lf 131957099724906)) (node (lf 15637815465) (lf 121510733439131) (lf 3408231) (lf 15637815465)) (node (lf 11437260579666835947542) (lf 66528037642281) (lf 126454038577176) (lf 11437260579666835947542))) (node (node (lf 7453250302387237781643) (lf 56630687899719) (lf 13872528070710125199416) (lf 13826023502)) (node (lf 10551960982613777399822) (lf 63228026216531) (lf 3162419) (lf 10551960982613777399822)) (node (lf 1417261) (lf 14832803997) (lf 3359091) (lf 1417261)) (node (lf 8120639541) (lf 15772442795) (lf 12482723870) (lf 8120639541))) (node (node (lf 12013723795) (lf 50033081294923) (lf 139104127525053) (lf 15369617486)) (node (lf 1482915) (lf 16443416787) (lf 3473729) (lf 1482915)) (node (lf 11745452175) (lf 106994141352965631956762658) (lf 3391869) (lf 11745452175)) (node (lf 1414164371814563866) (lf 1974507) (lf 12483584058) (lf 1414164371814563866))) (node (node (lf 100615582834823) (lf 14027432139) (lf 3162371) (lf 15369715802)) (node (lf 88859811120682653817520134) (lf 2040023) (lf 3359063) (lf 88859811120682653817520134)) (node (lf 102816619602099) (lf 56631493189671) (lf 113259361976336) (lf 102816619602099)) (node (lf 516143) (lf 1657395039200673872) (lf 11677491246) (lf 516143))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1472359c2590471 0x15ac24b46b58ad6 0x1ade2b584d8892f 0x1542271c49109c5) (w 0x1aee26e86b98aa6 0x154435ec5530a6d 0x110424885568d7f 0x15ac25946c18942)) (q (w 0x17ea362c54d0d87 0xffa363c1ff03fa 0xe4c21e46c98726 0x1b362b984708d97) (w 0x124c367c56908e1 0x15a2369c54d0da3 0x1ad42a646d58ad6 0xe4c36583810daf))) (q (q (w 0x1b6e2b584ce8db3 0x110436ec6bb042d 0x1b8624685228dbf 0x1b2a36ac6d50a99) (w 0x1adc25946e38da6 0xc8a372c2170d6f 0x1b4c21f46e784de 0x1ace13f86b28da7)) (q (w 0x1b3a374c56b0a65 0x1282367c49303f6 0x136410a44a18922 0x15a4376c4930dd7) (w 0x1bc60fd86ef88e2 0x554375c6c30dd5 0x1fc08481ae8de7 0x1bde36185328deb)))) (q (q (q (w 0x127237cc18303d1 0x54a24ec4b90a76 0x27405f46fb8dca 0x1bfe09681548dfb) (w 0x1c060ff81fb0bf9 0x5f42518559097d 0x65c21c44bf81b6 0xbe010802e8e07)) (q (w 0xfdc28ec6e90a39 0x111435f83f88e0b 0x11cc1e283930e0f 0x1c2e26c82128e13) (w 0x63c0c3470d8926 0x50c0a284628e1f 0x1c4636d84d8828b 0x83a389c21303b6))) (q (q (w 0x55c259849309b2 0xd6416d86b28e2b 0x5238bc327064a 0x157238cc6430bce) (w 0x12cc0ab471b8926 0x1c760fd82148967 0x12ca38fc53b09f9 0x131a259c4d90926)) (q (w 0x158426d47218916 0x1c9610a87238abe 0x52393c3470b91 0x142a050c0a1014a) (w 0x123c269450b8ad6 0x1ca62b084d089a7 0x134c288472b8932 0x177c050863289a7))))) (q (q (q (q (w 0x17a400a40a18c5a 0x27c05185df8c8a 0x157204fc0a1014e 0x195c00a40a18a16) (w 0x1224277450b8bf2 0xcc415482388bd3 0x122c2b784708bf3 0xd0415383588c5b)) (q (w 0x18ce18583070472 0x1cb61a0833d0471 0x1cbe19c8269064d 0x8e225cc48d0971) (w 0xd3c33e4731854e 0xd3c32c47338bb2 0x4c05647358b8a 0xd342e34737801e))) (q (q (w 0xc8a39ac73506a2 0x130a39cc225044e 0x1cf626c873b8ad6 0x132a360c6c10175) (w 0xde423044cb891e 0xc8c359873f86ee 0x140a3a0c33306b2 0x1d1624d87438aa6)) (q (w 0x15ac27f474785de 0x126a3a5c54d0e93 0x1b4426c474d8e42 0x1d4629d85708e9f) (w 0x55c25ec4910979 0x1d0c27d47538a12 0x18740dc867a89f7 0x1d5e19c82388eab)))) (q (q (q (w 0x127a2afc5610abd 0x133c0ee4759891e 0x1c74267c4d90926 0x55c24784ba8eb7) (w 0x179c076448f893e 0x1224254449f8ce2 0x7f42de448981b6 0xbbc37684fe8953)) (q (w 0x34c06b81b08bcf 0x88c11382f68ddb 0x1d7e216841a8ebb 0x14323b0c56b09f1) (w 0x1d9628087638ac2 0x175a3b3c74d0175 0x11ec33d476988f6 0x123e24780ba8ed7))) (q (q (w 0x1db62dd834f0c09 0x19c2128c22304a1 0x3023b7c5cd069e 0x16ec30287718e8e) (w 0x180c1a885ba8ee7 0x1c9e39385c68eeb 0x1c9c1a7834b0cd9 0x1dde13883228e4f)) (q (w 0x1de62e1834f0c85 0x1dee10081ff0b75 0x1df62eb834b0d0d 0x19a23bfc3930709) (w 0x19ea3c0c5d706a2 0x523c1c5d7069e 0x523c2c5dd0c02 0x52376c75d0dda)))))) (q (q (q (q (q (w 0x17422f1c63f0bc6 0x10623c3c5d506ba 0x3023c4c37306f2 0x12761068157093a) (w 0x15ca3c5c0d3021d 0xde4226478d8a2e 0x6040d6478f86ea 0x123429c479180fa)) (q (w 0x149e2b585268f27 0x4b40ef47958a9a 0x12ce25982168f2f 0xfe23ccc46f08d6) (w 0x154c2a146f78dee 0x11bc23582108f37 0x1e7e2b5853e8f3b 0x115622a87230425))) (q (q (w 0x1312391c79f0a65 0x14fa262c5410ac2 0x1534222471b8e36 0x63c0ca81ea8f43) (w 0x153e2af854e8f47 0x11fa3d2c4cf0425 0x425187a78ab2 0x4a409787a981b6)) (q (w 0x1eb621185d68f57 0x15322a0c5610a81 0x1ec620687af8f3e 0x14fc249854d0881) (w 0x1eb63d685d88a7f 0x11fe240847f0001 0x103a240c42108a5 0x12e40a947b38846)))) (q (q (q (w 0x1ed638684c28973 0x134626885610969 0x169a3dac7b5033d 0x77a3dbc1b70372) (w 0x4b430a47118e22 0x6e42fd47b98c76 0x11bc0bc81e08f77 0x124624884d48f7b)) (q (w 0xd9e06c837306cd 0x11123dfc6db0ab9 0x1ba427c47c18726 0x1ba624684de89f3) (w 0x1e96237846b0f49 0x85c29cc6e90a71 0x1b1636284448dd3 0x1d5a372c6e502a9))) (q (q (w 0x10d219bc323066e 0x1cf40cf475785c6 0x1bc3b3819e8e7b 0xc7c0f647678376) (w 0x1f1621084648f87 0x14b23e3c0a90649 0x664230452d8a76 0x158429447c988ce)) (q (w 0x1f2e16f82d28a53 0x14aa3e6c35d076d 0xec42a1c5430aa6 0x3e40ce47cf8816) (w 0x1f4e211866a8fa3 0x1f022fcc32f0bf1 0xf1422b47c188d6 0x91c17c82388fab))))) (q (q (q (q (w 0xb2c194424785ee 0x1f661e283fc8faf 0x8e237bc6f702ad 0xb8411c47db8662) (w 0x94016829e8fbb 0xe0c1d783f8805b 0xbf411c47df82a6 0x92c17b47e185f2)) (q (w 0x1f9618482388fc7 0x103a3f3c0e103a9 0x1fa621184410f5e 0x1f6a3f5c19103f1) (w 0x148c3ef47db865e 0x122c2468533096e 0x130c26384c90926 0x11ac0dd83930342))) (q (q (w 0xfe2245c0f908de 0xaa4398437d86fa 0x6b408b878a891b 0x5225bc1b10927) (w 0x139a261c5950b1a 0x139e11580010f4e 0x16361f783eb06c9 0x1cc60b981770f51)) (q (w 0x1e9e33483490d0d 0x8e206ec0dd0029 0xd242cd47a9856a 0x60c0d847df8b2e) (w 0x1fbe0c181ee8fdb 0x8e43f8c2e308c1 0x1812200c2af0802 0x7723f9c603069a)))) (q (q (q (w 0xd1c30347f58922 0xd1c2cd47f78c0a 0xdcc1b247f98b32 0x1fee172841886cb) (w 0xc923fec33308c9 0x2f23ffc3290502 0x107a400c34f00e2 0x158424c48038306)) (q (w 0x97c13184e68933 0xc8c01d8274900b 0x1d340604807864a 0x105421a474d833e) (w 0x11ec36f48098326 0x1b1c23e84708dbf 0xedc0ec84109017 0x20361e283b083b3))) (q (q (w 0x139a24cc4990a19 0xbac03b84e7857a 0xb04273407785de 0xd4403c807689cf) (w 0xbc412f82630482 0xa6c00d839509ce 0x148427e83870702 0x15c42a9853b0a06)) (q (w 0x98c12083510ade 0xc1c11c425f84be 0x71410b42638616 0x1f9618287e4901f) (w 0xc623d4c2af0f51 0x7a2408c2610126 0x11c2409c1930332 0x1c342b448158ada))))))) (q (q (q (q (q (q (w 0x714222470d88e2 0x20660c1841a902f 0x131e0cf862d098d 0x132e0cf84cb0a0d) (w 0x185a40dc57108e1 0x11e42398611079e 0xbb43a280c0903b 0x1d1e3a380bc903f)) (q (w 0x15a42b5855d08a5 0x1e34283482188e2 0x13bc115478d88e2 0x1ec10585e689df) (w 0x11c43a885228bcf 0x1d4630883930702 0xe4c1c086d70889 0x208e30686110daf))) (q (q (w 0xe023a8c7510c19 0x145c28347058e0a 0x1fd63fa8574904b 0xb8c413c3b90831) (w 0x78424885749053 0x1efc22b482b88e2 0x20be1718418905b 0x20c636586bf07ed)) (q (w 0x107a266c4e50999 0x90430148338772 0x1b7636e8444906b 0x141c28b85731015) (w 0x20de2fd807505de 0xbbc41cc0710b75 0x11c42b785530a06 0x163c41b81830e02)))) (q (q (q (w 0xbfc302830d0482 0x11d430581930872 0x184441383490c2e 0xf441f486030c1a) (w 0x182c300823907a6 0xa43c548279052 0x20ca41dc1ab035a 0xc8c3034827904e)) (q (w 0x8e41438283104e 0xf9c30586011052 0x7ec41681da904f 0x20b60c187009053) (w 0x1c040c184810835 0x15cc23a883708e2 0x141c2b585170aba 0xc34175858f09fe))) (q (q (w 0xaec1e183d30c2e 0xfa43f983b90c0a 0x120630283e9106a 0x1f92419c78d05d5) (w 0x209c17f86110902 0x1206306860b0c02 0x182c24083d10fc9 0x1c0431643d18c02)) (q (w 0x10e436588130aa2 0x120630a860b0842 0x15442a9856f1015 0x18b62fd81bb088a) (w 0x15a42b5854d102d 0x60c380880b88e2 0xd24240841b0c5a 0xb2c18086070b1e))))) (q (q (q (q (w 0x120611986150726 0x140c15286bd07f5 0x90406382eb0af6 0x120430287f3061e) (w 0xfa41de83590c06 0x209c15d83c30772 0x8cc30a8393103a 0x1844142828707a6)) (q (w 0x8e21dcc60d07a2 0x180430583b905b6 0xe021dcc3df104e 0x13ac11543d18726) (w 0xee61f383b887f7 0x16ea240c42d08c1 0x2740f044eb8416 0x185c396848083c3))) (q (q (w 0x18b6300860b08ea 0x9042f3c5e70b75 0x180c2fd86050c1a 0x18b417f83e90fe6) (w 0xc8a35ec3b90c22 0x181c409c26b0662 0x185c1a08480902f 0x209e08d83a6903b)) (q (w 0x1dc402809b0631 0xbbc16082bd00f2 0x15b42b0850d05d6 0xa8c2b785530a06) (w 0x9dc30485db0bfe 0x1de30682410c22 0x5c42fe812503c1 0xd6c20f88030782)))) (q (q (q (w 0x1dc14b825d04be 0x90430485db0bfe 0x13f42ba84e509aa 0x183423885710a76) (w 0x16ec1dc86110c5a 0xd64062857a80ef 0xbaa03cc2a1054a 0x16b403c82970626)) (q (w 0x13f403b832b065a 0x15c42a9853b0a06 0x184431684710ade 0x1dec30682410772) (w 0x180c3f986bd0472 0x1814305860107d2 0x180411c881705fe 0x180411c881d0c16))) (q (q (w 0x8aa03bc3b90c16 0xd2c238407989da 0x26c36a84448137 0x10620f0c20b0376) (w 0x1b2c1c0842106b6 0x15ac2a9854d0a42 0xe4c23c85690ade 0x107c0c9843884bf)) (q (w 0x71441142a38832 0xd6c308861508f2 0xb06305844f0546 0xc4e11585e90959) (w 0xe0c21581c701fa 0x153429086cb088a 0x15a42b7856b0aa6 0x16ec3bd81e10136)))))) (q (q (q (q (q (w 0x11e430485db0bfe 0xa8c1ad86150726 0x8f4121860b089e 0x205c30686110582) (w 0xfa430183010b1e 0x182c300823904ee 0x1dec238409b80ee 0x148c29d8571038f)) (q (w 0xfa430182410702 0x18541c98479068e 0xa8c1ad860d0c22 0x18143058077089e) (w 0x180411c88170136 0x15bc0e3409b8c16 0xd2421e85510aa6 0x118421083e90c06))) (q (q (w 0x182c30083b90e5a 0x1dc30a839308f2 0x26c30b860d0c22 0x786135833680ef) (w 0x185c0f080770c0d 0x182c30082390136 0x145c288407787be 0x78641686c68137)) (q (w 0x8cc300860b0fc9 0x2ac194423d80ee 0xb063fa84708487 0xcde30686e30c21) (w 0x1da256c1c50dbd 0xbe403b44d585c6 0x6ec41685fa89db 0x97c18384710b1e)))) (q (q (q (w 0x180c30882411046 0x107430683e907be 0x13b4302841906b6 0x135411e861500ee) (w 0x135619e846084bf 0x97c1f482f90fe5 0xf44308425f80ee 0x71438644ed8c1a)) (q (w 0x185c21784d489fb 0x8f430a825f08e6 0x118203bc3b900ee 0x90414b423d8e5a) (w 0x1de1f3807684bf 0x7bc380429785b6 0xb4412080650ea2 0xf7c30686010c0a))) (q (q (w 0xfa430186070692 0x6ec0d685fa885f 0x15ac2a684450366 0x163c3bd84710ad2) (w 0xd2421782f50602 0xd6c1f486030c0e 0x185c23a83bf082e 0xee403b8413047a)) (q (w 0x18341ef86110726 0xefe3058601052e 0x148c29d850505d5 0x18143f9824109da) (w 0x183415d83bf0596 0x1dc1ad83e90c06 0x15cc0e343bf87be 0x90417585070a2e))))) (q (q (q (q (w 0x185417f86050fe6 0x8f430b8475077e 0xee4300860b0826 0x180c30680770576) (w 0x71e1ef861107d2 0x6b40d88117021d 0x43c2f385fa821f 0xb44002806100ce)) (q (w 0x1dc30085dd052e 0x181412086070692 0x43e30683e90c06 0x202a14bc047017d) (w 0xe4c180858f03c2 0x184430682ff0c2a 0x85a1dfc6070692 0x1dec19b4413836e))) (q (q (w 0x106c21082ff0c2a 0x181c1a4810f077e 0x71c1f4860307be 0x17f40f0882a821f) (w 0x23c092817103ce 0x6b401481aa877f 0x153436586150892 0x17ec17584ff0ad6)) (q (w 0x20cc210824109d6 0xe400a83bf0836 0x9ac19883c1064e 0x18143f982390482) (w 0x43c16582c9059e 0xee4300860b0bba 0x180c30680770576 0x71c1ef861107d2)))) (q (q (q (w 0x18b423c861480ef 0xee41ef861100ee 0x43e114836680ef 0xd92017c119005d) (w 0x35c0c4411981b2 0x71e11382d08313 0x10da168c3790869 0x3641b4436586f2)) (q (w 0xb5611382d486cf 0x4f209dc0d50275 0x89c16940d581aa 0x88e111824e827b) (w 0x1c0a0c3c0d7030d 0xde421c424f86f2 0xda61bb83dc85a7 0x1aca13ac22504e9))) (q (q (w 0xdd41d343b9844a 0xeae1ba83aa874f 0x1c3a1d4c3750751 0x89c3e543bf81ae) (w 0x105e1bc875687bb 0x2022217c0d90b19 0x11e4365443586f2 0x87610e8266886f)) (q (w 0x3f20bec0cf02f9 0xdbc1e640fd8196 0x4c6066813084cf 0x912065c0cb01fd) (w 0x3441af40ff8436 0x3460688360848b 0x1b621afc1fb0421 0x33c25f436188f2)))))))) (q (q (q (q (q (q (q (w 0x91e3ae8246819f 0x1eaa1e6c20b0ecd 0x82c3a64439819a 0x10061aa8400897f) (w 0x1bba273c21f09cd 0x1db43b944eb88ee 0x1216242800089db 0x2243c4870001)) (q (w 0x128c06d40018906 0x128e25280da8907 0x8aa06dc4a701b5 0x144c1a9422b89d2) (w 0x11c62ba847086a7 0x12ba24ac4e50929 0x156c25144a58ab2 0x8ae2ad822a8947))) (q (q (w 0xfea000c54b0001 0x145424243fb8a96 0x1e628a8078890b 0x52243c4d7090d) (w 0x37c00a40d381a6 0x36606c801481bf 0x5206bc0d70029 0x17ac00a44a78b72)) (q (w 0x135e2f98014895f 0x52272c5f10029 0x17b400a44e98bee 0x562bc801489ff) (w 0x3b2003c00701d9 0x44076400d801a 0x3b62f080ec8023 0x342122c2210489)))) (q (q (q (w 0xdac12240d18442 0x3461b580d0848b 0xd9a1b5c2290231 0xdcc217436786e6) (w 0x10be16f843486e7 0x3b206cc22901b1 0x170c25340ed8c8e 0x129e32484ae886b)) (q (w 0x1392257c65109ad 0x195427444d78c9e 0x13a632584fe89cb 0xd7a00ac57d0029) (w 0x8143cb435f88ee 0x140e23c86c889ff 0x185a15ac2b50801 0x11ec30a440188ee))) (q (q (w 0x1de1f380768a0f 0x97e301826104bd 0x1dc3008119105d 0xf1411e86168a1b) (w 0x18041c983f70786 0x144603b860f0c16 0x182c11c82db0a19 0x2640ee450d8c02)) (q (w 0x180408c84188a27 0x1e4c1fc451580ee 0x4640f0841a8a2f 0x35a290c0770c02) (w 0x2002291c00d000e 0x30c2c785bb013a 0xabc28886108a77 0xd2c2dd45118542))))) (q (q (q (q (w 0x180a2a8c6070a97 0x10c12e8261053e 0x154e04e80bf0636 0xc042c7854b09f9) (w 0x46420d8067038e 0x143411980770c02 0x13f628a85210c0e 0xbac11d85530b75)) (q (w 0x13f430a454b8c0a 0xa84153825e89fb 0x16b41a1853b06b2 0x1c7c3ac87290a26) (w 0x97e40d86cd102a 0xd24289c3e30c05 0x1d425b85fa8a77 0x19c366882505da))) (q (q (w 0x71c2c7800500c2 0xbfc18686050fee 0x8cc27e85150576 0x8f227ec5210a1a) (w 0x185c308823d87ae 0x180423984790a2b 0x19c20d44738c16 0x185417f8521838e)) (q (w 0x46427e841908e6 0x1dc28682330c02 0xabc15383f288e7 0xcdc1a4860289fb) (w 0x163a2a9c2af054e 0x155c18084e3101e 0x184419b84370fee 0xd2437745598c1a)))) (q (q (q (w 0x7842ac83e30c06 0x1dc3008119083e 0x181c23986150842 0x15862af84528ab7) (w 0x36c13283c90761 0xdfc11f807909ce 0xaf408981b501f6 0xbb426381a305de)) (q (w 0x13340c185fb00ea 0x11c42fe8529104a 0x163c12f88150d9a 0xbfc18686050fee) (w 0x182420f817103c2 0x180408c85db0bfe 0x181c28682770c1a 0x10b430b80770c1e))) (q (q (w 0x35203cc4730ab6 0x18425b40db8072 0x50c06a40fb800a 0x50e0f7811383d6) (w 0x1eea0d1c00b00ca 0x153422081b3035a 0x71c1a482f50da2 0x181c1f181a30c06)) (q (w 0x1e420a82330ab2 0x11cc210877b0c2a 0x6b20dac50d00ee 0x152c0d987bb05ea) (w 0x1d8c3ac88250882 0x1b4440a86cd0a9a 0x156429d86150576 0x18542a981b50bfa)))))) (q (q (q (q (q (w 0x1dc30786070a1a 0x11cc03c84150842 0x3ec2fd41b58ef6 0x1b3441282ed00ea) (w 0x18143fb81c70b1e 0x1dec0da82ff061a 0x8cc03c82bb082a 0x100203cc4730a1a)) (q (w 0x1e428381b5885a 0x2cc056407988e6 0x182c151846703ca 0x16ea0e3c41f00c6) (w 0x163c36687591002 0xbfc18686050fe6 0xa0c13f8359038e 0x23c0f0826d04d2))) (q (q (w 0x4643ff841f0646 0x71e19882330c02 0x16ec03d84cb05d9 0x5c40c185fb0f76) (w 0x1e416586050576 0xbb211fc6150ef6 0x1eec03d84410e96 0x22c2dd81ad0bf6)) (q (w 0x13f41ac830f011a 0x46411f841b0842 0xaec19882330c02 0x14340e382cb0c0a) (w 0x1db430a807900ee 0x1dc28681c70596 0x2440ee423f80f2 0xc3c06185bb0b5a)))) (q (q (q (w 0x106c288817106b2 0xcc411986010232 0x1ca436885330c2a 0x8fc2fe877b102a) (w 0x1dc28681c70596 0x144a08cc60d00f2 0x108417583370482 0xaec36688250232)) (q (w 0x1dec30682cb0c0a 0x18542868079038e 0x71c165876d00ee 0x46603c80770a1a) (w 0x1db43c6883905d9 0x1dec08c830d0b1e 0x71c15d82cb0c0a 0x1e6286807900ee))) (q (q (w 0x11dc28a41198a0e 0x6d4305860108fa 0x1e628680790232 0x1fea08cc4fb0539) (w 0xb7c20f41b585ba 0xfb430141c78836 0x97e1f08610847f 0xb8c20e4265901a)) (q (w 0x1804305823903c2 0x1354132861683c3 0x206c29683b10786 0x784171826106b6) (w 0x183c14688070c0e 0x1804305823905c2 0x1e411f807700f2 0x18043058239105e))))) (q (q (q (q (w 0x11940a6836883c3 0x8e416d81e084cb 0x181a0f0c6010c16 0x1fcc1a482c5100e) (w 0x7841f686010c06 0x8e403c807705c2 0x14d203bc6010c16 0x28418c41e18ac2)) (q (w 0xaf629c82188143 0xd62162c72508ad 0xcde1a182b1018a 0x3400880070f09) (w 0x10063bd86ee86ff 0x13b2162c3c50589 0x108436f441580e2 0x11c608a81aa88af))) (q (q (w 0x44e0c181130fdd 0x8fa239c27f0645 0x1fca11fc6070692 0x93417b44c787da) (w 0xc8c13487748997 0x8fc19884c70596 0x11f403c80770802 0x149203bc07904be)) (q (w 0x9041c083170136 0x138c10c407984c2 0x1504205423f8ace 0x100621186de84bf) (w 0xbac1d8852d0a09 0xafc130824106ba 0x10dc3ca880c898f 0x2082273c42306ba)))) (q (q (q (w 0x99423044ed878a 0xc9a27ec43104cb 0xe02286c25d011e 0x19c07d45118482) (w 0x119c0cc82d081f7 0x182c1bf419988c2 0x144e244853086ff 0x14560cc82e10fe1)) (q (w 0x132a228c3c508a1 0x108c2284531810a 0x2ac139832688a3 0xc9c032813c8a6b) (w 0xcc413588130a77 0x1ea41ac454b8466 0x156612082ea8aa7 0x68e09e80670345))) (q (q (w 0x2c0328275064d 0xffa2adc807027a 0x60c0d54561854a 0x15ae1eb84608ad3) (w 0x6c40d7818f0311 0xc0c17d82388adb 0x14ee29d832285f7 0x15be21981f108c9)) (q (w 0x13da2b8c3e7021d 0x12940984573890e 0x6040d844a58906 0x156615f85588aeb) (w 0x101a167c2cf083d 0xc8a2bcc3d902d6 0x10622bec2870506 0x60c41d45218a42))))))) (q (q (q (q (q (q (w 0x1b9c16d853a8b1b 0x16e608f83a68b5b 0x14ea2edc28308c1 0x13c3c245dd84d2) (w 0x13f411c404f80a6 0x27e04f832489fb 0x13c22f0c2bb05ed 0x3d41c1422b8456)) (q (w 0x1ec06040f58732 0x33e0c580ce8733 0x151a0c5c2810fb9 0xf5c0cc44f1904a) (w 0x8cc1b445e78466 0x17ae15f82ec8bd3 0x207a2f6c2bf05d5 0x77a2f8c071057e))) (q (q (w 0xcc429d44d389a6 0x6aa2f9c7e505fe 0xc2439645f782e2 0x18422ffc3590bf7) (w 0x97c280460988fa 0x11842ac835d0842 0xf7c1eb860d0c1e 0xafc23e861107c2)) (q (w 0xd5c03b86050c26 0x17fc18487e505fe 0x185c377860b0c02 0x180c377850709d6) (w 0x11f4377425f8c0e 0x180415a86088c0f 0x13ac30b86ef0c16 0x111c230425f84be)))) (q (q (q (w 0x18261f1861089d7 0x97e12f86ef08fa 0xf3c11c82db100d 0x11c20a462d87ae) (w 0x5b42bd86050b76 0x18340a3824106fe 0x11f430883e1080e 0x119c2308433088e)) (q (w 0x181429d858f0506 0xbfc186830500ee 0x182c30083090fca 0x180c23b86170666) (w 0x1452023c6ef04be 0x182c30080770c5a 0x11c283437f8666 0x9fc29d40478dde))) (q (q (w 0x9fe3f282ff060a 0x18541bf84790c21 0x11c12c807704fe 0x180423b86170666) (w 0x11e12f86ef0c16 0x177213fc4750c11 0xbfc182833300ee 0x9fc30b83090fca)) (q (w 0x97c377860b0c02 0xa9c3f24047808e 0x1bbc023850684bf 0x9fe1718364808f) (w 0xd7a1bfc1c50c51 0x1c4438e44158e9e 0xd0c19f82388a0f 0xd0e05381ec867f))))) (q (q (q (q (w 0x15ee17182db0831 0xc8a2c7c26f0b59 0x1dc2300c32700ca 0x1d243d0460380e2) (w 0x90408c85588c13 0x182e1c986dc8233 0x18b60f6806303d1 0x2fe049834b017d)) (q (w 0x13fe27f87bf0fa9 0x14e1258053053d 0x1e72262c4c50341 0x11ac28b464789c6) (w 0x1ed22b2c5650a2f 0x17c06b46b3836e 0x88e12b82228d7b 0x1b2616686c785ee))) (q (q (w 0x107a365c2cb083d 0x1b3616584190326 0x1f8a36ac12d02a5 0x4b425c46d985b6) (w 0x45c0c481ac8973 0x1b762b6878b01c6 0x102a36fc1c50c15 0x7841fc46e386ba)) (q (w 0x1c0e3c786928dcf 0x86e10d822b01fd 0x54a115c1c50e11 0x5e40ce470f897a) (w 0x1ade35b81528e23 0x872392c12d0df5 0x1cec0ce45738ae6 0x9c111474989b2)))) (q (q (q (w 0x942b6422385ee 0x11ac36f474b8dba 0xb7419346df88de 0x17da09ec243027a) (w 0x12440a981db01de 0x153c22945f7897a 0x1d360e285988a9f 0x80e101817303b5)) (q (w 0xa7a3a7c25f06b1 0x1354290475184a2 0x191c29e44d5885a 0x94612b82508c8f) (w 0x95e10b86bb0f81 0x61a35dc35d0819 0xa040c883c103c6 0x1d5e1e9846108c6))) (q (q (w 0x118c18e81e30781 0x117c3e1476788c2 0x11940f283268ee3 0x1d9c1dd83bd0ee2) (w 0x96c290844d077e 0x1d5c113823905f6 0x10b420d841900ce 0xc040e943bb8af6)) (q (w 0x1c0c0c387670a42 0xeec07580e506ee 0x1064033843b0af6 0x15da0c3c42d0836) (w 0x15fa0e9c0490096 0x1160e985c5008a 0xc9a0e9c2ff0e69 0x11a1ddc26b0662)))))) (q (q (q (q (q (w 0x1ec25f43bd8fa2 0x11dc23e86aa877f 0x1a5c120829c8877 0x121425844bf8cca) (w 0x1c25741318262 0x12a2258c691001a 0xb7416a44a98402 0x3421a457f863e)) (q (w 0xa62381c5cd000e 0x44381429989f2 0xb9416844f98b9a 0x1f52172c46708c6) (w 0x11bc23682610142 0x1c0e3d8843e8143 0x60c2ea87870f5a 0x1d5e2eb846d02e2))) (q (q (w 0x1d9e236854f087d 0x10843d6841b0ba9 0x17641e287570ece 0x1d9e2eb83930ba2) (w 0x14438282a50aed 0xdc2e384350482 0x52c2bf81610446 0x11b423184650786)) (q (w 0x1c0a382c5cf0b8a 0x17543c387050842 0x5c40c181a7034a 0x7d40f4862d03da) (w 0x173c2e983930ece 0xfc41f783e506e6 0x175c27c813307d6 0x6cc23685bf0b86)))) (q (q (q (w 0x7440e4877b03f6 0x93a0e4c4a9039a 0x7220e6c41b038e 0x6540f441c98402) (w 0xa1c1f2836883a3 0x514232846301aa 0x63e0c781d0828b 0x106a0e8c5310445)) (q (w 0x96c1d4424f86e6 0xca43ff82748e0b 0x1dc608481b084eb 0x199a163c2c70471) (w 0x1e6c20747738fa6 0xf841b5450f8a1e 0x118a3c5c3df0f0b 0xa1c1b4478d885a))) (q (q (w 0x8423cac46308ca 0xadc11c47498e92 0x59427c42b18562 0x96c413416582d2) (w 0x11d41fc4169889a 0x1e5e1c983f8856f 0x1e6e0b5816d09f1 0x1cd21a1c1f70685)) (q (w 0xec05647a185ee 0x10cc0f884628f57 0x63c06d87a28f63 0x1cb206dc3e5089a) (w 0x17342e180db0746 0x1ec41e7856f0866 0x17342e185fa81b7 0x156c26385c8879f))))) (q (q (q (q (w 0xf841f185cf0b8a 0x171c2e185d10baa 0x7dc06485fe8f47 0xf5c20384670f36) (w 0x170c3f2830d055e 0x13e41e783a50b9a 0x8f43f240db81b6 0xe8c22385cd0b86)) (q (w 0xe8e0ca844c847b 0x11841d2c3d70fc9 0x1e8a3d8c5cd0b86 0x101c1e183d705f6) (w 0x74c1ef85cd0b86 0x6ac2de47a387c6 0x1ca40ed817102f2 0x4540228155096a))) (q (q (w 0x1c0409687a30f36 0x17441f283e30b76 0x112421885bf07be 0xad43d8842d0baa) (w 0x36c2e685c309f2 0x11a225ac3cf047a 0x1192234c4330746 0xf3c25a84330746)) (q (w 0x1cb427e423d847a 0x48412d83aa8747 0xcc0ef43ab8896 0x4b436186db02aa) (w 0x10ce09683b2879f 0x1c62225c70f0aad 0x20c21a44b58dda 0x170e38d84528b77)))) (q (q (q (w 0x17142e880a10ba5 0x1bb61f883eb07ca 0x6bc0d5805f0311 0x17ac27884108313) (w 0x4dc35e4701857e 0x1c5a35ec1eb03da 0xbf43ed470f866a 0xd9e11483668e2f)) (q (w 0x15fa1b9c22906e5 0x154027406580ca 0x156112818a809f 0x15e20c5c4770e39) (w 0x11d43ec42b38566 0x148e00885228af3 0x17aa2bfc4750fa9 0x2143b845eb868e))) (q (q (w 0x1ca61a488108e37 0x1bf214bc351052d 0xd242ac46fd8696 0xe661a783988ab3) (w 0x201a3b8c4790f2d 0x1e24151479b8e72 0x141e0fd85068547 0x4c227fc47509fd)) (q (w 0x7f420940cd819a 0x5a63c781688263 0x11520e8c02303a1 0xd2c2f841fd88ee) (w 0x11560ff86f28827 0x156a2f8c34f0c05 0xc142f9455b8e72 0x180e0ff860a8be7))))))))) (q (q (q (q (q (q (q (q (w 0x17da03cc34d00f1 0x3b42914205840a 0x81e10386fc81db 0xe62291c3470bd9) (w 0x11e4228420b8416 0x114623b85068733 0x462098c47d0261 0x11dc3784119869a)) (q (w 0x131e1a684c688f3 0x15b2283c47d0c05 0x1405645ed8212 0x9041c245f78006) (w 0x146e28d80d0870b 0x180e33582410d39 0x5a2305c1910359 0x1824177410b8216))) (q (q (w 0x11bc23682410726 0x3f625580fc8c13 0x6b2255c3930bad 0x13920c9c44d0326) (w 0x1a4c003800d0022 0x19e4211867c8de7 0x1e3e13083b68dfb 0x16362c681150ad1)) (q (w 0x1a4c34884230d29 0x5840d281e88f47 0x3b23dac0370f63 0x108c35347bb82fe) (w 0x1c8c1fc46ab8d56 0x11b41ae8393081a 0x1efe13487e48e47 0x189e31384230c51)))) (q (q (q (w 0x14423e1c3ef06d5 0x14462e385cf0f0e 0x1dea3e5c2cb0831 0x1f4e21a87d18212) (w 0x1bd63c886f50869 0xf023c8c7930af1 0xa40d645718ae2 0x6b23eac1830ad2)) (q (w 0x1f6601481030f76 0x98421a82430b91 0xec404282f504ba 0x16fc35a85270a22) (w 0x6aa121c3ad03f6 0x173427c87bb0396 0x1f7615e85788397 0x1dea3f7c2a508da))) (q (q (w 0xdc21a416582ca 0x6c40f7802300ba 0xfbc12d83a68fe3 0x16fa3f9c0e10ef6) (w 0x17623f8c1fb0fe2 0x15dc0fa82a50fba 0x11b401b804d03da 0x1f760fd85bf0266)) (q (w 0x1e7c28885e10821 0xa941ff85330d6a 0x10d401380510aee 0x5c40c081a70fba) (w 0x6cc2ea87870fe2 0xdcc22685d11032 0x173c236816107d6 0x16fc1f885c50266))))) (q (q (q (q (w 0xbfc288402783f6 0x14cc1f585e18d6a 0x58c37c85770ac2 0x174c2368027028e) (w 0xfc42e281330fe6 0xaf2013c1fb0b7e 0x112423142bd88da 0x75415e85790bb2)) (q (w 0x38407381b30392 0x3c05742bd854a 0xccc1a283410746 0xe4c23385d70612) (w 0x17342bc83ff0bb2 0xe8e2e885d308da 0x118c3d687f30899 0x14cc3cf840d0842))) (q (q (w 0xd7415282bd0746 0x17442e785c502e2 0xfc40f481ed0c5a 0x174c0a583eb07de) (w 0x58c2bb80e702ca 0x4cc25486f90baa 0x58e0fd85bf028e 0x7442e342bd8ef6)) (q (w 0xdc14d84350482 0x746146846f0086 0x3bc0b484ab0705 0xaec0e881610f62) (w 0x5c420684110842 0x7a40f6862d0f0e 0x17541bd83f507d6 0xaf40fd85bf0df2)))) (q (q (q (w 0xa943b086b50f3e 0x16fc3bd81330952 0x18b41d1416983f6 0xf0c1fa815f03da) (w 0xa943bd83eb07fa 0x57e0fd85bf08da 0xecc2938533056d 0x17441e287870726)) (q (w 0x73c0e541d18bae 0x1c0a0e5c1fb0b7e 0x19423242b788da 0x7340e84065885e) (w 0x4cc0ae87bb0396 0x7ec2df85cd024a 0x174c1b983eb089e 0x1dec1f785cf07ca))) (q (q (w 0x74611f84528397 0x74211fc7f102c1 0x174c1e281b308da 0x1dec1f585d107ca) (w 0x1443f7857683a3 0x58c0b087b5086a 0x7a40f6862d034a 0x174c0d981fb0b7e)) (q (w 0x17141f585d107ca 0x1f9215ec77b07e2 0x122400484ef04ee 0x1f741ca8397086a) (w 0x6040d28161004e 0x172c2db85c10b9a 0x1dec0d981fb0b7e 0x9e09f85d30b9e)))))) (q (q (q (q (q (w 0x10d2050c32d0141 0x2842e480ab0152 0x7bc11f808f0212 0x7cc0a385ab004e) (w 0x17542138429057a 0x13e40e884211032 0x17140e5818f0ece 0xfc42e985d10b9e)) (q (w 0xf941f5837307de 0x1dec0d981fb0b7e 0x7d427c4027889e 0x14ca09fc1950143) (w 0x1442bb815f02d2 0x174c3d887b5086a 0x7b42e783e502c6 0xfc409983ef0b8a))) (q (q (w 0x1dec2e681810f76 0x16fc01385d9027e 0x65c0a2405183f6 0x4cc09b813909f2) (w 0x176409f805103d2 0x7ec2df877b004e 0x14630485c6804f 0x17403584350e36)) (q (w 0x7ec2df81eb0362 0x73c2eb81170366 0xfbc2e783e50ba6 0x9c3bd83f10b8a) (w 0x51421082b6827f 0x60c3ab85d50f0e 0x16fc09b813f02e2 0xe4c1f581b303f6)))) (q (q (q (w 0x73c2eb83ef0b9e 0x9c3bd83e50ba6 0xadc14387c4827f 0x17543c3817106d2) (w 0x1d9c37c81e905ca 0x6cc0fd85bf027e 0xdcc1f580e101c6 0x175c1f785cf0726)) (q (w 0x1dec1f285d3039e 0x88c18740e3804e 0x8cc141832705aa 0x4fe1b4845f0462) (w 0x51623682410dad 0x88c16e833305a9 0x4fc23081450b8e 0x17543c382b70842))) (q (q (w 0x60c0c081a703ca 0x1d9c11f816102e2 0x7240d981fb0b7e 0xfac08e811701c2) (w 0xe4c1f885c506e6 0x73c2eb83ef0b9e 0x9c3bd83e50ba6 0x1c6c2dd413f81c6)) (q (w 0x78c0d8806b00a2 0x1714071813f026e 0xfbc1f885d30b9e 0x73c3bd85d707ca) (w 0x7ec2df8027022e 0x17a416840278366 0x12a2028c79505ca 0x3c21a4027804e))))) (q (q (q (q (w 0xfbc3bd40e38012 0x38c2e685fa822f 0x4de0fd85bf0c5a 0xc01b87510b89) (w 0x17442e480af098e 0xf4c14285c70be6 0x1f9417f83090506 0x1be42ea81ed0b9a)) (q (w 0xf0c31680e30952 0x7ec2df813708ce 0x90417840af8b9e 0xa7c41282bf0b8a) (w 0x21401585470b8e 0x6bc206806b0046 0xf4c14287d90f0e 0x11bc2e6828307b6))) (q (q (w 0x12a401381fb0b7e 0x8c0d7413f8baa 0x92414f415f804a 0x1564278840e82c7) (w 0x173417d85c7057e 0x10d409f80e30baa 0x172431681ed0146 0x10842e780af0686)) (q (w 0x5c409b846708ca 0x7ec2df86f903d2 0x143c18d41698952 0x58c2e3825d057e) (w 0x9640b485c50606 0x10d409f823902be 0x2bc1a180a30b92 0x9c23785cd0b9e)))) (q (q (q (w 0x5c425486f90baa 0x38c0f6808f03d2 0x10c421084670c5a 0x7ec2df813708ca) (w 0x178429940af822e 0x10d402685770ac2 0xfc41f580230b8a 0x11b41c8811f02c2)) (q (w 0x17c2b480db0ba6 0x1dec08081ab035e 0x2bc0f881f509f2 0x9c25481fb0b7e) (w 0xc3404440db822e 0x6ac0d7805f05fe 0x7d427c877b0202 0x9c0fd85bf03e2))) (q (q (w 0x172209bc0af0952 0xf743c38701064a 0x11bc04283eb0b8e 0x7ec2df85690baa) (w 0x5c40d7805f00d6 0x4dc01384a90356 0x173c06d844d08ba 0x4040d581e5022e)) (q (w 0x7c40fa877b09f2 0x9c0fd85bf015e 0x60c13f405f8952 0x113404481ad0326) (w 0xd92057c2ff061a 0x16fa06dc18302fe 0x12a401381fb015e 0x1f640d540af80be))))))) (q (q (q (q (q (q (w 0xb8c13f80db01ce 0x173405787d5089a 0x12a401381fb0b7e 0x5942dc40af80be) (w 0x5fc3bd83ef02c2 0x16fc0af87d10356 0x96c254802703f6 0x90c29940db815e)) (q (w 0x15dc1e282a507ee 0xfac02685d10f0e 0x173c1d3811f02c2 0x15a412d839108da) (w 0x7ec2df84a9004e 0xe8427c411f8ba6 0x17141f287f3023e 0x2bc02f85d907e2))) (q (q (w 0x5fc0d780db086a 0x16fc25480270356 0x42a02fc77b03f6 0x1dec223802707ca) (w 0x17e02f84a9015e 0x2be0d6805d03dd 0x7ec2df805f0302 0x28202fc4a9004e)) (q (w 0x2ba050c5d903e2 0x16fc2548181004e 0x28c3e940af83f6 0x28e25481fb0b7e) (w 0x16ac047832d0dd9 0x10d405585c90146 0x7bc05781ad0052 0x6ac3bd81fb0b7e)))) (q (q (q (w 0x40405080270952 0x7ec2df81ab0ef6 0xa62050c4a9004e 0x1342bb8561054a) (w 0x28e237846d0086 0xec40df83c70949 0x138c2938219076e 0x15dc2b0853d0a66)) (q (w 0x16dc051816102ce 0x17c2eb846d0b96 0x17140188111029e 0x12a408081fb07e2) (w 0x10419c83268063 0xfe0b0803f02ce 0x14440e280810b15 0x14cc27186b50432))) (q (q (w 0x1342bb85610a7a 0x97413085c9007e 0xfac2e887870062 0x40423683f10b8a) (w 0x175c2e783930952 0x1e1c0a2403180be 0xfac2e381c50b8a 0x1bd4042858b07e2)) (q (w 0x175c2e78031086a 0x7ec2df80af00be 0x12a40808027035e 0x1eec1f285d307de) (w 0x60c2e681f703ea 0x16fc05081e50952 0x57c21a403183f6 0x17441e28722807f))))) (q (q (q (q (w 0x174c1f783eb0b9e 0x17640b885d707ca 0x60c2ea80310f5a 0x7ec2df84a90142) (w 0x1dea018c77b00be 0x1504206404187ca 0x28602085d2809b 0x28e02f85d70726)) (q (w 0x7ec2df803103d1 0x1440a582e481b7 0x4061f5877a80a3 0xf1c00e84a301f9) (w 0x1b84391838307a2 0xadc2a281bf0386 0x4042e88787081a 0x174c06d817103fe))) (q (q (w 0x172c2db80a30082 0x175402f85d70336 0x16fc25480310df2 0xdc01f404183f6) (w 0x173a01fc4a9004e 0x1e2020c041022e 0x2ac2e385c9057e 0x4240d484350d8e)) (q (w 0x1942e281610656 0xfc401f805108ca 0xfd40bf8421015e 0x1e1c2e885d70726) (w 0xfbc2e781e90202 0x1043d681ed0ef6 0x17c25486f90baa 0x28401881fb0b7e)))) (q (q (q (w 0xa402e84348063 0xe40f381ab035a 0x12a401381fb0b7e 0x5743bd40298062) (w 0x12a401381ab0073 0xca42e4403f8062 0xedc15d82bf04ba 0x147c412852905e2)) (q (w 0x9041c883810a4a 0x7c3c385c70246 0x17442e785c5010a 0xfbc1f886bd0f76) (w 0x1dec099813902b2 0x38c01c81af00d6 0x60c0c081e30baa 0x11bc2e68029007e))) (q (q (w 0x12a401381fb0b7e 0x6b200fc031024a 0xe4c1c140278106 0xfa42e840298f0e) (w 0xe4c2b284528063 0xe61e284750846 0x103201fc179033d 0xb142d040418b86)) (q (w 0xcac1f183e90b46 0x16a4028c46f08d6 0xbf43fc405f8666 0x17c02885a90e5a) (w 0x1662028c5950b3a 0x1f7c1a683310fc2 0x16542ce80510b2e 0x3400884c280a3)))))) (q (q (q (q (q (w 0x17e2ce80070b3a 0x4400680070bc5 0x150c20640798cbe 0x2860bc835d0866) (w 0x5e40ce84b90991 0x199a051c20901f2 0x1bc2cc40af8092 0x7ec38840db80f6)) (q (w 0xd241a585c481c7 0x1644038861c81fb 0x1c25340db81b6 0x406345800d0022) (w 0x1a6a008c0110961 0x152085c62901f2 0xb2c19287d704b6 0x904025829c80ab))) (q (q (w 0x47e0fd82c0822f 0x1272091c6e90ee1 0x12c06041338096 0x7e100801e826f) (w 0x1aa209fc4770829 0x10ca0a2c47d08f6 0x6e4386414b878a 0x89c11782a282b3)) (q (w 0x90414d415d8452 0x59607387e682c3 0x32a0b3c4d30631 0x32e0a981550036) (w 0xeda0b4c04b0b8d 0x1b6c29381df0a1a 0x65e1f586748327 0x13b20d2c0910b5d)))) (q (q (q (w 0xf941f886770e6a 0x6fe1f887348353 0x1b4401f80b703b9 0x11dc0fd873b0db6) (w 0x7ec385867902f2 0x9bc393403f88ee 0xfc2e340b78e6a 0x6fc386403f8c3a)) (q (w 0xf9433b41c383f6 0x106c21081a88393 0xeb423b81fb06d6 0x6dc18685988353) (w 0x6a20e7c7550397 0xfa0cbc19707de 0x18c430e8197039e 0x8cc19885dc807f))) (q (q (w 0x166406d86b2832f 0x7ec3ad41a98c3a 0x1c3c33641d188ee 0x19c40e8808f013a) (w 0x30c0d441d18c86 0x1b6c0ee80910b5e 0x5c40fd821509b2 0x18c42e38477007e)) (q (w 0x11dc0fd81a883c7 0x7a6048875a8353 0x1d520e8c1d10b8d 0x1b6c26c8213061a) (w 0x7442d7809103ba 0x11dc01f817103f6 0x6a40f186310b8e 0x171c01f81710c62))))) (q (q (q (q (w 0x5660ac867a807f 0x1c7426c86cf0c61 0xfbc33941a98c62 0x137435c843f0726) (w 0x74633d87550426 0x7ec23084810842 0x11f401f867d0c62 0x77422d824e83bb)) (q (w 0x19dc01f867d0c86 0xfc33e834507ca 0x78e1c986d283bb 0x1194210842d03a1) (w 0xfc33e863103f6 0x5620e8c67708fa 0x11f430e81fb0f1a 0x56422c824e82b3))) (q (q (w 0x19dc0e8833b0e4e 0x18c432181dd07ca 0x1ca20acc03f0cfa 0xfc432c41d18932) (w 0x1c7426c8497052e 0x16041f2867708fa 0x16bc04881fb018e 0x56631885c702b2)) (q (w 0x108433d875503c5 0xfbc127875f0ce6 0xf9433b847d06e6 0x19c40ac86330e6a) (w 0x19f431881fb0c86 0x6dc0e14159807e 0x7220e1c61d0b32 0x18c40e181c988fa)))) (q (q (q (w 0xc3433d415982b2 0x1cd437881c388f6 0x190c33880c30c66 0x30e318803f0cfa) (w 0x5e40fd81e90b8d 0x70c0eec61d0cf2 0x18c40ac80c30b5e 0x1d543d2811e83c7)) (q (w 0x5343f5411f8122 0x47c216848108ca 0x19f406185af03ba 0xfc0f181710b8e) (w 0x19e2061c1c30c62 0x18c40b8817902b2 0x1cf4107411f8c3a 0x6dc2e380db03f6))) (q (q (w 0x18c4061861d0b32 0x7ec26740c3823e 0xccc39340918122 0x2440e4871c82b3) (w 0x30c2e383450b5e 0xfc33e8631023e 0xd6418382b0807f 0x137435c84448123)) (q (w 0x47e21684648187 0x70e31884790cf9 0x3d20e4c6d50ce9 0x1214241851901a2) (w 0x4ac093801908fe 0x1cec35a81530342 0x5e40b981770d86 0xd7c3a484b309b2)))))))) (q (q (q (q (q (q (q (w 0x77607c847703f6 0x7740f1c3e70ce5 0xeb4320866f0bca 0x181433e867b0eaa) (w 0x776318861d007e 0x7a60fd86b706bd 0x19d4096867d01f2 0xf24122843283d7)) (q (w 0x11fc24284830a32 0x76c101817902ee 0x3c436d8527079e 0xd7c0f484d901ee) (w 0x7ac0f6c12d03f6 0x19043aa81dd0cea 0x181430e85e50cde 0x776318803f0cfa))) (q (q (w 0xe6c07fc29501fd 0x13cc0688383070e 0x121424384830a32 0x1ad40d0801908fe) (w 0x5e40b981770e76 0x12cc26c812b024e 0x4fc1af81e90e92 0x72c07c847703f6)) (q (w 0x19f42f2866f0c82 0x34630e81e3075a 0x7b209fc1cb03d1 0x4b409f80f90396) (w 0x19040ee80d10cea 0x181430e85e50cde 0x346318867d007e 0x1cc209fc3310fc9)))) (q (q (q (w 0x49c09580f701e2 0x121c28d80f482e7 0x55a0eec1770e62 0xd8c0e440198032) (w 0xd8c0c341c983f6 0x77400c81a0830f 0x49c361873b0d6a 0x84437d84d90256)) (q (w 0x7ec2f2866f0c82 0x7ec39280f908f6 0x1d2200cc0f908f6 0x5e400c41dd83f6) (w 0x6607c847b03ba 0x7ec1f387250ce9 0x1d5400c867308f6 0x187401f86050cf6))) (q (q (w 0xa4c10e41dd8c62 0x10cc1db83cb062a 0x121c28c84f7048a 0x1b440ef8731090a) (w 0x136436d8527079e 0x5e40fd82110dca 0xf9c33a81e382ee 0x77407b80f102e6)) (q (w 0x11ec2f2866f0c82 0x19ec3aa80190ce6 0x18c430e803f0c0a 0x19cc1f3867483bb) (w 0x1c4a00cc01903d3 0x7ec0ee8019025a 0x181433d875508f6 0x66318861d007e))))) (q (q (q (q (w 0x18720eec0db0b8d 0x61c33a41cf839e 0x3c433981e3030f 0x190437d80f901ee) (w 0x18740fd85e50cde 0xe6c27980fe81e3 0x1cc42438383070e 0x6840e480730ce6)) (q (w 0x4ac09381730966 0x5dc3af835b01e2 0x1794337864102e2 0x1ad439d86c30c3a) (w 0x7ec10884d90da2 0x4b40c3867280e7 0x1d240ed80f181f2 0x136436d861d00e6))) (q (q (w 0x1d7a039c1fb0422 0x3de33b81710f16 0x3dc0ed80f10339 0x83c26c873b0db6) (w 0xc342cc807308fa 0x187431881fb039e 0xfc302801901a2 0x3e409681e880e7)) (q (w 0x1cec36d80e303b6 0x18140fd820f09b2 0x19e40e5861d02f2 0xfc30e863100e6) (w 0x4b40ed40198032 0x5b40b5849e807f 0x76c02d80ce80e7 0x54a067c1fb03be)))) (q (q (q (w 0x144c13340d18dd6 0x6440ca81aa81c7 0x3de025820681e3 0x136407fc47b0e39) (w 0x18c433d847b0d9e 0x190c33883a4824f 0xf7c3c284d48257 0x1e5c29c80fe82d7)) (q (w 0x5ce0cb87e481ff 0xccc32186710902 0x61e1f1873482ef 0x64623b816908a9) (w 0x19d40cec3e90e69 0x2e41fd83528393 0x95413e819108a2 0x1bfc22983f905b2))) (q (q (w 0xf142bf8579025a 0x1e4c0df86050392 0x136c26f86c30abe 0x19bc320818b09b2) (w 0x1c9c188847703f6 0x19f40e181870cee 0x181c33b40b98c62 0x1bfa0c5c1fb07ca)) (q (w 0xedc29784bd02d2 0x984096867906ba 0x1964339867502d6 0xf8c1f083df0256) (w 0x18c433680b903f6 0x19dc23e86f082d3 0x49c0c5860502d2 0x31c04841698c62)))))) (q (q (q (q (q (w 0x81429783b68123 0xd7429d844904ba 0x118409686790862 0x181433986750902) (w 0xf941f083df0256 0x4ae19980190c62 0x4ac33b847d0351 0x49e05c8169024e)) (q (w 0xd7421f80f3019d 0x1b6c0c986b902a6 0x1c7426c84dd0d86 0xf0c1e384610842) (w 0xfb4339839301fe 0x640cd81fb0cde 0x6fc302812d08d6 0x61c33b87270666))) (q (q (w 0x2e4093819d0cea 0x6609387350c62 0x64c3c9837d02a5 0x1c7426c84df0d86) (w 0x19d41e1812d03f6 0xfa40bb86050ce6 0x1cd419983f107da 0x19dc39380190cf6)) (q (w 0x11ac05c8631030e 0xdfc2c84019824e 0x1d42c540b98f6e 0x4da067c2e701b6) (w 0x10b429040f380e2 0x46348801081ff 0x10f2069c0d30355 0x13aa093c37106da)))) (q (q (q (w 0x35c069412b87ae 0x4de3dc86a281a7 0x129a0b4c0f90709 0x16fa0b5c00f0026) (w 0x18c20bbc62f0096 0x12c05f418b834a 0x160a05fc5b50cd6 0x6220c8c65b0092)) (q (w 0x21406c40f181e2 0x4b435240d98106 0x1c25b41938c7a 0xb7c3cd400781da) (w 0x119423382d107b6 0x1a7c35586ba834b 0x9c406941a98d4e 0xe340e641ab844a))) (q (q (w 0x12433441bf8362 0x2bc2c341c38b12 0x1561ba8054815f 0x77a067c19b019d) (w 0x7ec37f41c983f6 0x5861a681608397 0x4ca08bc34d022d 0x11f410b413386a2)) (q (w 0x6560ca860a839b 0xefa0b3c1fb02cd 0xd3407941cf869e 0x38e1b780e281e7) (w 0x732091c47d0245 0x7ec01f41cd83fe 0x3ce10680f2807f 0x48a0edc3470e01))))) (q (q (q (q (w 0x6a434b412383fe 0x6143d541a98d52 0x77e20f83250646 0x1a020f1c2270831) (w 0x7a617785eb0482 0x32c13c82210625 0x4b42bc814b076a 0x10da065c1fb078a)) (q (w 0x1b9a0a5c7710d7e 0x183c1c983c50846 0x185430b860d0c26 0x1ae421e41eb8c22) (w 0xe4c2b0853703db 0x108c1ae804083e3 0x174c01485ce8083 0x7ce212821a8053))) (q (q (w 0xa8a0fac8130fc1 0x6d616581df036a 0x20ea0efc33303bd 0xb2c0ef41fb88e2) (w 0x15dc0f885c483bf 0x7c62e985d70b9e 0xbda0ffc3c30295 0xc8c1c5803b01b2)) (q (w 0xb2c19981df064a 0x3de39580f681b3 0x141a013c185004d 0x135c2618201838a) (w 0x124c3f64203894e 0x19c2b642058306 0x124c2ba40678362 0x61416741818302)))) (q (q (q (w 0x1a641208666840f 0x107a104c5eb05de 0x1a920c2c18501f6 0x1a7435781930f9a) (w 0x83607d86dc8327 0xbfc108c3ed0e69 0x8663b781728427 0x1ccc228812d0061)) (q (w 0x2419a8219023e 0xc4059874e8063 0x16fc2fb876d066a 0xc604780090ede) (w 0x71c190848d0059 0xdac004841f0362 0x106c1bc821307d2 0x86610983e906d6))) (q (q (w 0xfc4018834f0031 0x123414f40318e6a 0x71c19080230056 0x240c188030432) (w 0x1cd41f4836b0ede 0x1cd40b982130062 0xc617f80090ede 0x6c422485db0059)) (q (w 0xc43934213835a 0x5c401f403185fe 0x3bc26c81b10db6 0x11bc23580d1042a) (w 0xd3c33a40d1825a 0x1efc19342158ba2 0x18c427f86768433 0x2c20c5c34f0316))))))) (q (q (q (q (q (w 0x5f410e818d04f6 0x130427a803f076a 0x424a84910a4e 0x25c2b3855d090a) (w 0x4b41e2857f012a 0x16ac2df85d309fe 0x1ccc0c585c10b6e 0x8641958333066a)) (q (w 0xc4400b80090812 0x5cc39a828d0ede 0x66c1f483e3042a 0x1db43b780310012) (w 0x1f92000c73507e2 0x44c0b940958ede 0x1dbc39a83f107d2 0xc400480030002))) (q (q (w 0x196a000c72705fe 0xc607e85c906a2 0x1232000c2ff0001 0x162a04bc3590af6) (w 0xd3c06886df00fe 0x43c183e9042a 0xf8c2e985bf0eda 0x641a785cf0e6a)) (q (w 0x7fa03fc73507da 0x2c623284670842 0x1fe39a83f100fd 0x25c0b1808d061d) (w 0x71c18f8321091a 0x1f540c188030226 0x1dbc00080090006 0x162a046c07f0e6a)))) (q (q (q (w 0x173c00486df04c6 0x1e0c3b7834f0ba6 0x1cd41f181970002 0x3f61e2814a81a3) (w 0x65c131874d0a0d 0x1cd400087830eda 0x19cc33b80090ede 0xf8c04680d181a2)) (q (w 0xfb41f8836b0e6a 0xf8c068408d8e6a 0x1fc01280230fda 0xfb439a808d00ae) (w 0x8e39a83e90e6a 0x119c3a080b30bed 0x1f6c16982750afa 0x1e2417c82fd0fc2))) (q (q (w 0x1b343e587e31006 0x400480030596 0xa7a02bc023010a 0x8e403fc2690e96) (w 0x92c36c83f1091a 0x214004800505fa 0x236199873f0046 0x1992068c0090fc1)) (q (w 0x7c41a886610296 0x1ff4210878108d6 0xc9c2fb80c50166 0xf0c142828306b2) (w 0x23406882330332 0x8c00083330e7e 0x1552046c36b00ae 0xe4c21b83c50a2e))))) (q (q (q (w 0x1a3434786950f46 0x44e3f086930d16 0x1408982a700fd 0xdac02b80010012) (w 0xfc401180850496 0x17341a8865e80ff 0x174c100858a8297 0x1dcc07e866a82c7)) (q (w 0x58c1a886630cca 0x173c1a8866082e7 0x1dd4180817282fb 0x17b40be80010f02) (w 0x214002808d00fe 0x1fe1b580570046 0x192046c0530191 0x2341f9871b03ca))) (q (q (w 0xc041ac8327014e 0x6642be82850506 0xccc39f80d10466 0xdac02b80230002) (w 0xebc208406580fe 0x1c2438381550d5e 0x12f41c9846f08d6 0x1f042a6879f0aae)) (q (w 0x1a843d986a480ff 0x1f042a6879f00fe 0x1aac29f81a880ff 0x11ac0f5408d88d6) (w 0x307 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136901479686239),(3,569521333595312034896233693334),(6,1026919682631073931),(8,1089970077414260850),(10,657604719695413264),(12,14362820694),(15,63),(17,986405978420338783),(19,1094492919300546707),(20,886438216995910086038189817886),(22,936862535503896711),(23,109962371203209),(24,14631419999),(28,37783396492999086157127775),(31,1414189110826254383),(32,316950433453550346711553859634),(34,113259361722383),(35,95663820357678),(38,1878064824006230066),(39,932325396946477102),(40,121506236194840),(41,7933036814230610911367),(42,1094502817254269082),(43,73450877635749143024558175),(47,810742502202212376),(50,626470204061691471668609867871),(51,8929174493463661822102),(57,8892294512816187121750),(59,133604085973038),(60,927840490828922958),(63,2810223327228411312342546407133060424379260942),(70,343045836833112709596349342164124491513906),(72,1026941674339901585),(74,1121513968651223135),(75,73450656274820809876848800),(77,3514715),(79,66499000698551131796357178),(80,287236849716500806075570118703),(81,34760565381055563587575855),(87,8929151952371149299727),(88,9335043396577268736103),(91,129206979223647),(92,136351656902713),(95,5801393130689613225708248638021663),(97,1445725857251131448),(101,275403362341466700853890314273558226395305259729018920),(102,163425616307353245215308726278),(103,83568722632727),(104,125358755643527),(105,7158165463545855164550),(106,1053937981860438154),(107,873796743799586950),(108,626471110645326176403510976668),(109,963870386016215063),(110,873791246241448070),(111,873797843311214726),(113,307042983687456028022492430370),(118,1026919683100868776),(120,8929075414271926919334),(121,10551929466763308425241),(122,13208413748962376736809),(123,11621858637437777338399),(125,1035943925054292115),(126,4612231017761558323303),(127,76473745663672971553325268),(128,1035926881885814886),(133,9150620988537844391975),(135,16242229475),(137,41875712504042078808148164740365434975),(139,100949106358957323512569887),(140,34760417753075173089165326),(143,1139547611231649980),(145,4464621031976144928815),(147,206716776947813),(149,9335174030111037685965),(152,175929444196377),(153,355810211635912726),(155,9150639005139001606187),(157,837765199746654346),(158,599229175598864247485581377675),(159,1121521666373673154),(161,8633918497494601515146),(162,16644964481),(165,15369617503),(172,139103053725791),(174,138555110088899),(175,101167351849095),(176,12322888959833724805134),(177,8855121769051311169566),(178,136351858401432),(179,28413151371721600143802394),(180,108202698242195238399959087),(181,126456924520550),(185,41875590804630882318885677431004061743),(187,927843781712404495),(190,126457662455903),(192,69520134534379144305860742),(193,5111781311528574073260271263801390),(194,8966153571994233585811),(195,16174989407),(196,8929061902373466046630),(197,39881180769763504977879325140966563871),(199,102816753819818),(200,8043708236831480209423),(201,7342856271450350723969192462729263),(202,103916131229846),(203,1089991520709894349),(204,9335169527061367455956),(206,15772336223),(209,73148646126798443791212718),(210,42041866003513379386973340070493716653),(213,66196326490279354777616518),(218,5111781311830288951767624748294300),(223,623996742166805818611863011478),(225,9150512881256066572303),(228,172627285327898),(229,1360145915297783822),(230,175929444204591),(231,3209985700644520189966),(232,86744375574962615928217629),(233,16711794783),(236,7505387856700126030729720984199195),(237,4243192539750297124886),(238,963870386016665623),(239,626471110460858735666415460508),(240,1661898639633449068),(241,134156727894211),(244,846820508149126330985944309782),(246,1896085819988279400),(249,20106946762926915177428815806558953478),(250,8670996655769483100354),(253,8486331036855090684078),(254,563013731270246456),(256,544997684231397401),(257,594280737700078172957720911919),(258,73450729886136376067539078),(259,1094498968963309715),(260,846824135369716860208856883222),(261,1288077325875011598),(262,599232500034115663481835536518),(264,15503900767),(265,42041886231445762812581127876261363847),(266,128657222615135),(269,247614002861602096447494873094),(277,4612231016111888195609),(286,1139547611097038878),(291,8412683686994054316182),(296,126458200121478),(299,38690090848697360419635256),(303,1121521665568268482),(305,125358017364121),(306,9335151511563212128460),(337,9298276039463033012434),(344,1026937277300359313),(345,1085495067303846033),(346,1139543212178415810),(355,68916704768357243050016915),(362,1089990970819895442),(411,13758603409),(415,1026942224498704541),(432,4464634545523806453830),(435,16242262243),(436,1080994218401956012),(437,15705358563),(460,114852565094406983399596124),(466,9335174030111306186946),(468,1117020816129196200),(469,16108036281),(476,125358554357963),(477,129207314784410),(478,767575416430541658444316205106),(486,36572035410387666129330190),(488,13208413754460270772294),(494,1103514963975757970),(512,563016481592819768),(521,34759975013189258433470478),(523,136355885498548),(538,80273610948638),(539,1693419988130340967),(540,2170465435547780508135207559380998),(541,16913399937),(549,1697891147533598758),(555,134698295083064),(564,9335174027362191507637),(569,990912328639324365),(576,1139547611231781084),(581,2454451368833296749082463522988054),(582,1026937277300465858),(583,18740084369123510921117710),(591,963869287847886934),(592,3547423),(595,1035908187906162790),(598,66528238616601),(599,1089951383434608754),(602,6752183951195412414550),(603,8486326530506415587462),(606,3547439),(607,6774919088359350094984720541106190),(610,13687763356659401146390),(611,34760602292582301121044559),(613,1040449725516660871),(614,3547447),(616,2580783),(619,1080944184179867760),(625,3547457),(626,1116972981198831736),(627,37783396492999086157127754),(628,1053922586415644778),(637,2810191),(638,5132066196407620016681475903127746),(641,1657391190909968464),(643,544997684231471151),(645,1134987379708313724),(650,1139547061408858332),(654,3023207),(656,9003105606939157643476),(657,1540294300586926150),(659,3383659),(662,3481963),(664,1040449725516931207),(666,1058466873409495179),(669,8929215044004330766538),(672,3416435),(677,1090000317138518221),(679,1697927436652413036),(680,119858445148206),(681,8892357585203552075936),(684,12618090917005437362255),(685,599233709292125307270466224332),(692,1094477526137757862),(693,1139544862318362829),(694,8929061901822569136274),(695,1139547609687875765),(696,1090000867967975594),(697,1825610005947136739023415943446534),(700,1657393389933256784),(701,16309305557),(702,130306826453197),(710,73450729886136926427553966),(711,8929282598548832698575),(726,73148683047312037466726602),(751,981864992377716826),(753,927821796849270862),(755,9335169527061703000269),(760,3210048754886318956558),(763,102265051635847),(764,8412710713539755106498),(767,9335174022962534170784),(768,120960977551507),(769,9298194954321929101383),(787,9150675031733708955702),(803,24763949112),(853,9298249016208954138736),(858,3383655),(860,3449209),(861,13651113095330943262770),(864,2596448045818057293599783111540750),(865,3383599),(866,1364661063958462520),(867,8486470663288824971398),(868,69521315270132641979064454),(869,1094498968963571890),(876,968391031765778567),(877,3383611),(878,599232499111764944048062873734),(879,544997684231790617),(880,3481959),(881,13651113095330943262802),(887,8590704702),(889,1116991675178483832),(891,316946806196426592018885820430),(894,9298249001915302977622),(898,136355080093864),(899,4722911480554212622392),(900,4612231016111888195640),(906,279253966376976398),(907,1026942225773945026),(908,963850593868234838),(909,968374537145409671),(911,3481935),(912,3449143),(915,14631485535),(918,1139536064882999490),(919,1139531116141191322),(921,138552827412575),(922,14362984543),(923,107214867234971),(924,14765744323),(925,3383607),(927,16980418780),(929,3449175),(930,2810143),(931,28412966809698671924559894),(937,1544768760202969102),(940,3514655),(942,14430003350),(945,3416411),(946,2842967),(948,16644055070),(949,136353804197974),(950,117659421892654),(951,15369683039),(952,1657391190910009447),(953,9298248997517256466510),(954,113261375381550),(955,990912328639307915),(956,14362894431),(958,136354072559711),(959,13208413754460270542886),(960,136353267253343),(961,136353804124255),(963,1089999759597133854),(964,16309330130),(965,1974499),(967,13355924648408021327914),(968,1914098568693375056),(969,3481969),(972,427872754080202766),(973,8634067138824709456076),(974,21475614776),(975,3383667),(976,945869184734249055),(977,1135043461781430389),(979,1117012568180719711),(980,1085492868750647490),(982,1135043453391888414),(983,3088755),(990,94904920018759747295854618),(991,9187505489832813617346),(992,13872496541113814605880),(993,15705333935),(995,990912328639144083),(996,139104060407989),(999,35063092006408789468790858),(1003,1094495120404332698),(1004,68915671629080378624761991),(1005,1026942225773822146),(1007,981897978665754648),(1008,125358755643586),(1009,968389382498336903),(1010,136904500150466),(1012,38690238458685343312314418),(1022,139104597270716),(1023,120410617782426),(1024,10551929457416385806361),(1025,1094498968359362743),(1027,70730278001252019864174786),(1030,13356005721448725102666),(1033,129207314825421),(1044,38690238400125902229225514),(1048,316949224343254284145827569744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1106479,get4 s1106479 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1106479 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1fc34c87e90d39 0x15ca03fc46b011a 0x2ec406812f00da 0x12f4250852d02aa) (w 0xd7420885490a8a 0x1a8c35685a70bae 0x194c34d86b10d52 0x5c40c1807f0bea)) (q (w 0x10c0af81b10366 0xc9c14f802d011e 0x9dc19882a704d2 0x5c004846f0226) (w 0xdac02b83110002 0xaec180828d00ca 0x8c042824b0fc6 0x5cc3ba402d87e2))) (q (q (w 0x1aea036c17d0f02 0x1fe2ea85d10f5a 0x198c33387730d75 0x15343cf807f06a2) (w 0x5c40d9808d0f82 0x1b4084871b035e 0x43c080850602 0xd44332406d82fa)) (q (w 0xb4036407f8ba6 0xdac02b802300ca 0x108c09686a0805b 0x55c0c9844102ee) (w 0x1b0c29386b902a6 0x97410b84d909ba 0x1e62032c46f08d6 0xc9c2fb80c5008a)))) (q (q (q (w 0x24198855300ca 0x165a032c14b0466 0x192036c58b06a2 0x1b42f38781038a) (w 0x52c06883310602 0x15b4077802d07c6 0x214002836b00ae 0xf8c3ba80230002)) (q (w 0x10042ec4065805a 0x104335408d8baa 0x2341a886630cce 0x48408e84070786) (w 0x6bc0b8817f03aa 0xabc237846b0362 0x1b40e283310bce 0x29c05a40418f02))) (q (q (w 0x101c06481470292 0x5fc1ec82b300d2 0x21400281ad0fb2 0x3540c740698466) (w 0x1c14034816503aa 0xc03280410206 0x5f41b580570002 0xcc42a98301055e)) (q (w 0x21406882330012 0xb41f1814b0046 0x6ba016c02d07ca 0xd9c1c783e10756) (w 0x434298824d0596 0xb60118085005a 0xb2c409878901a1 0x4ec13783c08083))))) (q (q (q (q (w 0x15e07483770296 0x1b40e286c502ad 0x3bc1808393008a 0x5f403f87810eea) (w 0x17dc1f4856d066e 0x11ac02b80d10776 0x4002800308de 0x2140168041021e)) (q (w 0xfa40a540038046 0xf542b8405781a2 0x6b43ec81e700cb 0x192034c235010a) (w 0xf0c3834065826a 0x6bc0f381b30ae2 0x1112046c46b0362 0x6cc0c781250896))) (q (q (w 0x3bc0818069000e 0x1dd41c98065011a 0xfa40be807f0f02 0x15c11a83bb04d6) (w 0x4237846b0006 0x8c042802d0082 0xb41ef802d07d6 0x1e72001c02d07ce)) (q (w 0x1e23583930186 0x173a011c0030e4d 0x1762016c6810696 0x166a020c6890696) (w 0x58c1a586850402 0xb4000877d00ee 0xc0406882310006 0x1f8c16a83f10046)))) (q (q (q (w 0xc01886d9000a 0x19fa000c023010a 0x4002c5cd0696 0xd2433040018006) (w 0xd2433240238d02 0xfa401840578d0a 0xc1f1803080cb 0xfb401840018002)) (q (w 0x6000800300d3 0xc2c3ed808b012d 0x1de400081850112 0xe1b583f10ede) (w 0xdc2468251053d 0x1de43bb83270592 0x20a2042c2710ede 0x174c2df83c5025a))) (q (q (w 0xccc19a87330316 0x5c406b80850656 0x1db41028185096e 0xfc43bc800108d6) (w 0x1cd4001836b042a 0x8e2001c73507d2 0xa8c39b80858606 0xccc198832f066a)) (q (w 0x69c0d587d70646 0x107c10387890002 0x1dda044c2cb1006 0x1d7412380d70662) (w 0x81c3c480010112 0x178a044c2cb083e 0x1f82046c43506a2 0x25e16587890ffe)))))) (q (q (q (q (q (w 0xcc419780850369 0xec052832303be 0x224046800f012e 0x1e2400082071006) (w 0xd4433540858596 0x7d41b540898bb2 0xb2c3c480850452 0xd2c2ef40038006)) (q (w 0xd2c2e94097886a 0xd2c2c540b58d0a 0x8042a840c38b36 0xc043be80c307e2) (w 0x1c9c01680b505fe 0x80406140d18006 0x1e9c36f87de81ab 0x15c01182ff0602))) (q (q (w 0xe00180d10e4e 0x173c2ea84e70ba5 0x15e27386788047 0x34638c834f0869) (w 0x35e339834f0b9d 0x174a081c3c50245 0x40a084c677069e 0x42406b8783038a)) (q (w 0xccc399807d00a2 0x34402e8061064a 0x25400082150e4e 0xc3bc8735032e) (w 0x1cd41f8876d0e4e 0x62c011878280a3 0xcd412e8733012a 0xc94194832b0666)))) (q (q (q (w 0x12dc07d818100c6 0x65c3bc80010eda 0x85439380030e6a 0xba43cf86e280bb) (w 0x1eb421b83610a9a 0x1e0c1a785d50f0e 0x1cd41f8805c80c3 0xfa400080d100a2)) (q (w 0xf7413240518e6a 0x1cd40cb81590eee 0x4f202ec00b0e4e 0x9c400c800b0156) (w 0xc39380510e6a 0x186030821480fb 0x182068c3f10db9 0x1de402e807d012a))) (q (q (w 0x1c9c08480d7032e 0xfa439a80510006 0x75406940518e6a 0x406e80df0102) (w 0x1ce402882e7096a 0x14417f80010666 0x1b1c134824680bb 0x17404182cd0c02)) (q (w 0x14400083330e7e 0xf0c0e2812280bb 0x154418085150186 0xbf4396802d07e2) (w 0x1df400280130062 0x4c1638246800b 0xc002407d85fa 0x25c17f8051016a))))) (q (q (q (q (w 0x16028800100ba 0x158a02ec2f50645 0x2061c9846b03da 0x13a426b80390a15) (w 0xbfc27240398002 0x425784a70072 0xe600280510006 0x1a3434a84e70d25)) (q (w 0x1f4345868f0d22 0x44a03ec25d04d2 0xbfc03e86010662 0x4c04182cd0d8e) (w 0x14400180010072 0x8ac0614039800a 0x10405a802d0602 0xd2c2e8404180a2))) (q (q (w 0xe400280410d06 0x1417f877c800b 0x232002c0510072 0xfa4363403987d2) (w 0x401c8083059a 0x14032800500a2 0xc9c05580d0800b 0x4138803980ba)) (q (w 0x1452020c3330016 0x1cfc17a87e10afa 0x5340d2405d8666 0xb0c0cc836901ce) (w 0x172032c333100e 0x14020800f03a6 0x32203ec00300a2 0x19c0ad802f00b2)))) (q (q (q (w 0xccc1ac8001041a 0xc040558037014a 0x9b41448285064e 0x3c03281990462) (w 0x1f436382c30666 0xc00280410002 0xc02081d300a2 0xe2017c00500a2)) (q (w 0x2c02880030002 0x1f82005c00504e2 0xe60288005001e 0x1a4c020c0810731) (w 0x1a4434686950f46 0xe4032c68b0d1e 0xbc17f832b0006 0x2e028800b0662))) (q (q (w 0xbd43f0826d0645 0xd443334039801e 0x20343c3835d00fb 0xf141fb85330a4e) (w 0xd44331408188d6 0x1f42ea40958ba2 0x1e7c15d86e280fb 0xfdc12e85330646)) (q (w 0x11ac1c984230102 0x20603e8095078a 0x52c002803900a1 0x1ebc21b40978016) (w 0xbfc3c084230dc6 0x25c36382bb014b 0x22403f80510002 0x254001807d005e))))))) (q (q (q (q (q (q (w 0x102017c00b02fa 0x3c38b40418846 0x144017814b000a 0xe4106400b8016) (w 0x429a832307d6 0xfa4001814b04e6 0xe02880050016 0xa017c16f00b1)) (q (w 0x2c1f4814b0e2e 0xe002800f00a2 0x2d4016830101a9 0x14401883f10aa2) (w 0x1dc2001c0030efa 0xa002c77f0a3a 0x20c2001c05105fe 0x1a3434a87a3078a))) (q (q (w 0x1ff2005c39308d6 0x1454073814d082e 0x163c1b440518666 0x65c199851500a2) (w 0x25e1f1800280b3 0x20c36440d18e6a 0x9b4055832681a7 0xe43f086dd0157)) (q (w 0x34c046800f0296 0x1e2c04283e50002 0x34404b80310006 0x234007814b0e2e) (w 0x25c068803101a6 0xe610880038002 0xa042c2250f7d 0x3640df409787da)))) (q (q (q (w 0x20c0548063004e 0xc94191803b011a 0xe400180010596 0xb343e34027812e) (w 0x32041c0ab011a 0x19c0468195020a 0xf6c30082f50596 0x11843fe82830afa)) (q (w 0x1ce43f080830006 0x401c80970296 0xb2c04f8026801b 0x108c215807d0196) (w 0xe7c1ce800d0112 0x110422281270842 0x1b0c29386b90f26 0x85c26c84dd09be))) (q (q (w 0x11ac180806d038a 0xdec000819b08de 0x1e0403f83110072 0xf9c04a83ef0eea) (w 0x232006c0970006 0x16fa013c00f0026 0x32033c62f06a2 0x40a580270e2e)) (q (w 0xe417f80970072 0xa000c0970062 0x12b2000c00107c2 0x108c180806d08de) (w 0x1f8414285148007 0xd4430d400d85fe 0x1e0201cc0010b7a 0x22439a82ff0006))))) (q (q (q (q (w 0x9e00480268007 0x1f8403e85e70005 0x1cd417f814b004e 0x6ec2a784408007) (w 0xe439a830100da 0x11ac03f8095078a 0x25e04487810846 0x1ef436d84d90261)) (q (w 0x27e03f8039025a 0x41c0128021005d 0x3243838391071e 0x27c0338083014e) (w 0xbcc04783ef0eea 0xa0c2be8289064e 0x25c02881990786 0x2541b3800300fe))) (q (q (w 0xbe41ac807d08d6 0x6ec0a580270fc2 0xbfc3c0830100da 0xe1f380390e6a) (w 0xf941b784390ee9 0x97400b83b1076e 0x87c03383230106 0x5d40bc817b0576)) (q (w 0x1e7c07a86bb0dc6 0x11042a686b50a4e 0x11ac2f380890846 0x6ec0a580270fc2) (w 0xbfc3c0830100da 0x2541ae80390e6a 0x86a00bc17d00fa 0x94c14782d70cba)))) (q (q (q (w 0x20402080a509ce 0x9c3f0827705ce 0xe0c1e8801d0296 0x6ec3e0854d0d6a) (w 0xe439a830100da 0x1f404a835d0726 0x94c1b881f28043 0xec41fb86e30522)) (q (w 0x6643d083c30576 0x74010808900ba 0x1e4c1e883830476 0x155435a85270f3e) (w 0x1fc1c987c10a9a 0x11ac04a835d002e 0x9dc17c82e700fa 0x6ec0a580270fc2))) (q (q (w 0xbfc3c0830100da 0xc0be80390e6a 0xfac2838774802f 0x5f400b83df00fe) (w 0xc0403681bb0006 0x1cd417f87810072 0xaec3f480888007 0xa140dd83230a2a)) (q (w 0x1f843c0806d0772 0x11ac17f830105f2 0xe403e814b0e6a 0x11cc4034017804e) (w 0x11043c88554803b 0x1e0403684230376 0x1cd423582ff0602 0xa8403e807f0072)))))) (q (q (q (q (q (w 0x7416187a9012a 0x9c001814b0e6a 0x860068088803b 0xc0a58735003a) (w 0x1140aa401d804e 0x4e42ab8775097a 0x15c40338441024a 0xa140bc84230376)) (q (w 0xee43c0806d0562 0xc0417c87e1002e 0x1cd4237846b05fe 0x9c01c807d0296) (w 0xe200bc01d0006 0x5c010401d8372 0x9c0a587350006 0x89413487e08007))) (q (q (w 0x173c1e6859e802f 0x9603785a08043 0x1a3a017c06f0d81 0x44a005c68b0016) (w 0x122a020c3ed04d2 0x164c31c805180de 0x16fc31a86370c76 0x131202ec0010c32)) (q (w 0x3e420581bb00de 0x1aac2e985a306ba 0x1a5c34f86a70c4a 0x1882033c00108de) (w 0x1f6311862701fa 0x167c21181bb005d 0x11bc23585cf0d32 0x1b8c01280ba805f)))) (q (q (q (w 0x128435a879f0052 0x108c21b85570a9a 0x1a82012c02f08de 0x942d285d500a2) (w 0x19c03e802f01f2 0x9602183ed0002 0x169c085806f091d 0x423786290bae)) (q (w 0x1a7402885a88053 0x942ec86a50c56 0x10c0c1802900ce 0xbcc047829f07e2) (w 0x10419183270576 0xfb418087390002 0x9600183e305fe 0x1a9c30880a10c49))) (q (q (w 0x82017c6970d3e 0x2c4310869902f2 0xa430a40218002 0x1084010802e8053) (w 0x75c05680b30ffa 0x322010c08f0002 0x1742fe402f814e 0x13c02982028083)) (q (w 0xa40108041005e 0xa7c1f88043006e 0xc8c19382f3011e 0xd6400b83c30c02) (w 0xfb4012873f0a2a 0xc1f1830105fe 0x1872010c00307d2 0x9600085bd069e))))) (q (q (q (q (w 0x15a014c34f0ba9 0x4241f680d700c2 0x1ce43f2878307c6 0x854399876f032e) (w 0xc8c12e80030042 0x4241a78056805f 0xfb406b83e30046 0xbc16d853b04ba)) (q (w 0x65c39c87e50f06 0x854399876f0006 0x2dc2d640238042 0xf8c02c402f8006) (w 0x1ce43f2802f0046 0xc010876f032e 0xfa41f6800a8043 0xa9c17f87e10d26))) (q (q (w 0x1ce401082a10556 0x1cfc006400b8006 0x2e01087390016 0x422006c46b03c1) (w 0x108c01440238af2 0x8a014c7330dfa 0xa8408483c5001a 0x1ccc00180210556)) (q (w 0x2c10a87830052 0x1dbc12f800307d2 0xc010800b0e72 0x8e1f68002801b) (w 0x35c28181b90c8d 0x42401282a10046 0x2c01082ab0f06 0xfa427e40238006)))) (q (q (q (w 0x2c3b7800d0046 0x8415582a9054e 0x187a001c0030e72 0x2e00085bd0696) (w 0x95c05a400d8372 0x341f6802d07c6 0x1df4018846f08d6 0x1c9c17f8003001b)) (q (w 0x1ac26540038006 0x5c4031819f011a 0x1ae42208421083a 0x11ac297852b099a) (w 0xc0403681bb08de 0xf8403f40218072 0xec12e8021101a 0xc16583250646))) (q (q (w 0x8cc151835b06d6 0x2543c080890f36 0x1e2400b80030596 0x8600182cb0646) (w 0x8e2c5834f0b31 0x842017c1b90049 0x1c2408440378042 0xbc01b80d707c6)) (q (w 0x1ccc3c182150e6a 0x7422b40218042 0x1e043cd857d08c2 0xc165802108de) (w 0x1cfc1658323002e 0x61c00bc0210006 0x35c283876c803b 0xbc39a83ed07e2)))))))) (q (q (q (q (q (q (q (w 0x33c0ee40218212 0x1e0c00e8020806f 0x6dc0124017802e 0x13640e6401d8046) (w 0x11bc00e81a10e76 0xdc3b680f90212 0xfc406b8001004a 0x1cd418683e307da)) (q (w 0x7d200bc01705fe 0xc39c82cb0f12 0xe00b819d002e 0x6ec003401780d2) (w 0xbfc3be83010186 0xb4001800b0e4e 0xc41f180b5002e 0x52c3f040038006))) (q (q (w 0x1e0018331004e 0x2400980870eb9 0x195411c400b8fc2 0x5e17f82fd0d26) (w 0xcac00080650015 0xbfc00183310666 0xf8c1f683e90602 0x1e243f04001800e)) (q (w 0xbfc0ae40078596 0xcc41998001000e 0xbc0fe40018006 0xa4399832b08de) (w 0x1e00080030666 0xcc400387e50f05 0x43bc80030ede 0x2e0008186800f)))) (q (q (q (w 0x1200ec0010421 0x8ec1f8876d01f2 0x42406b8735004a 0x3e437b40058002) (w 0xa7c1f880430eda 0xe4c151831d000a 0xf1400e80d706d6 0xcbc237846b042a)) (q (w 0x17e41998733004a 0x1cd43bc80030ede 0x2c0848783000e 0x439a83e90002) (w 0xc3b783310fca 0x1cb2000c0010ef2 0x4006400385fa 0x6000872705fe))) (q (q (w 0x16347864f0471 0x59a003c4770d11 0x11ec334400b84c2 0x4dc04c800a801b) (w 0x75c23d85b30d46 0x11ec343400b8002 0x8600086ee803b 0x8e23b847b0d61)) (q (w 0x1a942ec81d1017d 0x2f2012c66b0b6a 0x406040278002 0xb600082ea8053) (w 0xbba017c001062d 0x417640318002 0xee000831a8073 0x11a020c0010539))))) (q (q (q (q (w 0x425f40478002 0x14600083bc809f 0x822029c00103d1 0x43a340578002) (w 0x17fa000c46d00e2 0x11dc3578357056a 0x175202cc6910ca2 0x440b680af0be2)) (q (w 0x19e40a385a50482 0xbfc2348467061a 0x199c23684050806 0x184c1f0869907c6) (w 0x16423b86af07ca 0x1ea41d284068023 0x17409587e480bb 0x1abc02c8011060a))) (q (q (w 0x46348865108ee 0xf5c11c822903c5 0x16639f8481085a 0xde06d80370b79) (w 0x16a2030c4770cf9 0x11dc34a406388ee 0x19e23b865680cb 0x1d407c87530061)) (q (w 0x134401f406988da 0x12c2f8403f8396 0x19ac30185d900db 0x18c23b806f88da) (w 0xf8c1f2807700c2 0x16418682ff07c2 0x16600883050612 0x11c00384770049)))) (q (q (q (w 0xf8c1ef83e508da 0x1641958309067e 0x19409f806500ce 0x1482003c05900ce) (w 0x10b419e83330f16 0x73c310402585fe 0x1a032c6730b9e 0x1e0088059004a)) (q (w 0x1c7c01480410b89 0xc428485050942 0x5a42de402588da 0x141425086e10052) (w 0x11b412080310a12 0x58427d85588053 0x642b7849e8083 0x19e1f1843a80b3))) (q (q (w 0xf941f0806f008d 0xbfc030843b08da 0x19c011830d00c6 0xf8c0a2402388ee) (w 0x18ea031c2ff00c3 0x11ec356406788f6 0x1623e800480df 0x51203bc47d0d4d)) (q (w 0x1fe1f1807d8612 0x1bca040c47b0d45 0x1cfc3f2408388f6 0x9a41f181450666) (w 0x322043c023044a 0x14ec1ac811f0166 0xc9c39c873f091a 0x5141868333060a)))))) (q (q (q (q (q (w 0xf8c043802300c6 0x2261538004810f 0x3e40b882130c49 0x1b842a083870822) (w 0x148c01585050a02 0xafc34b823b04a2 0x104c2e9402b8cee 0xd74015829f0086)) (q (w 0x1a7c02380ff00ee 0xfa434b83f106d6 0x19dc34285a307da 0x224002834108fa) (w 0xf8c0a28305061a 0x1fc031802308da 0x4a4071402b810e 0x83c1db81c1037a))) (q (q (w 0x15242a284e30a5a 0xafc1ae87cf0816 0x1a142d186970d3e 0x11b423e86770bde) (w 0xa0c14084610842 0x3fc002807704ee 0x5141b58305061a 0xfc41f183e9008e)) (q (w 0x18c011844f08da 0xac12e808700fe 0x10e04e87688057 0x1a12031c47d0b61) (w 0x11f42e9407f88fa 0xae1f6802a810f 0x1fa044c47d0b45 0x8c04780930e5e)))) (q (q (q (w 0x24e23e8676811b 0x1fc07f82bf00ed 0xc8a04ac0930046 0xe415d8095010a) (w 0x20041b5849b0e86 0x24c1f4808d00e2 0x1403180870112 0xbfc184830507c6)) (q (w 0x31406383ed00c2 0x1cfc015846d06b2 0xab401540618046 0xf8c03e80048057) (w 0x8c030833d0682 0x1f94040402b8056 0x1f9400640618c96 0x1ba031c02b0c7e))) (q (q (w 0x19243f240118022 0x1952037c47b0d36 0x8bc15a408588f6 0x1912046c023046e) (w 0xf8403780410e72 0x4c32180150092 0x18c3d48009001e 0xf9402382b90542)) (q (w 0x11ec157801708da 0x1cfc011400f86aa 0x44046800e8027 0xad2007c3550026) (w 0x3c2048007010a 0x3e01183550026 0x18a2009c78b0af5 0x5623d85a700ea))))) (q (q (q (q (w 0x131c00bc3e100dd 0x18403185150786 0xbe43b580130022 0x8dc1ef879b003a) (w 0xac170823305b6 0x156a009c3050046 0xcac01740418666 0x14041e187630a2a)) (q (w 0x9842ac84c7057e 0x1bc3b58041003a 0xac00680230fc2 0x20a037c081010a) (w 0x23607580e501d2 0x18a204ac3410bcd 0xf84037409788f6 0x8c046809507be))) (q (q (w 0x1e3a037c0110026 0x14b4023838702a2 0xd7428283e50dc2 0x9842ac81190482) (w 0x190c1f0864502d6 0x18c3f280610012 0x1bc17f801108da 0xbc3b285588013)) (q (w 0xcac13082bf0d16 0x19c4346867f07c2 0x104004865f0e7e 0x44009802b0046) (w 0x83a004c06f05fe 0x167c310802f836e 0x168401786228083 0x5c40fd804106ba)))) (q (q (q (w 0x138c2a0840b081e 0xbe23685090a02 0x45403a81af0c35 0x10603580790b2e) (w 0x45403a81af0c41 0x1042ac81010b3e 0xafc017805700d6 0x1c52017c3e50056)) (q (w 0x10623681b701f2 0xec40de814101c5 0x12f4296820f02aa 0x10342a4854509c6) (w 0x10430e81fb02e2 0x984088835d0092 0x1cc2c086750bca 0x196402c85990ce6))) (q (q (w 0xac011844f005e 0x11b41f2804707ea 0xd740268500805f 0x196c336868300a6) (w 0x68c0f2806b0ffe 0x3b408a80f1035e 0x51c11a81fb02e2 0x644034861e809b)) (q (w 0x7dc06440538b36 0xdc01240578046 0x14c29d825d008a 0xbc026846d008e) (w 0x1741868277028e 0x112411a822d088e 0x119c1f2856b0842 0xf841eb83410f92))))))) (q (q (q (q (q (q (w 0x1bc17f80090046 0x9601580130022 0x5b411e806d00bd 0x1f241868241004a) (w 0x51c23683e5008e 0x8b42b5844700ba 0x119c009806f046a 0x8c00483d70682)) (q (w 0x15c051862e804b 0x165c30d816d036e 0x11c015866300f2 0x15a01bc14708da) (w 0xda00cc01900e6 0x64015804d004a 0x10842248147005e 0x174008827707c2))) (q (q (w 0x119c1f2856b088e 0x8b42ff83d70f92 0x241a0800f046a 0x1bc17f830d0046) (w 0x6dc03240198026 0x62431a862102f2 0x4542c280570092 0x1984080859f02da)) (q (w 0x11c02e81470032 0x119c1f284470892 0xf5c2b585ff0f92 0x8d411683e10682) (w 0xac011846d0012 0xbfc0088013001e 0x261ef806f061a 0x4b40e480f70ed1)))) (q (q (q (w 0xac00680670086 0x110c02886288023 0x83a00cc6b90e42 0x1184210801909ba) (w 0x1c05c846d0046 0xa2a00cc0090812 0x50c0f78035007a 0x107c15d803b011e)) (q (w 0xe4404d801902e2 0x34130836b0472 0x46c09085690056 0x4c1f280470022) (w 0xea4236808d010a 0x1c040825b06f6 0x66004800f0812 0x2e400c84e1041d))) (q (q (w 0x48404080110ad2 0xf9402383a90236 0x1024003825b06f6 0x7e2008c46d0012) (w 0x1b2c02a81e50166 0x4c1878011003a 0x119c3e4800f06b2 0xea4070836b0046)) (q (w 0x24204800706f6 0x1ec014401184b6 0x1da402281af012e 0xc04048808b0ed6) (w 0x48408d80470022 0x11b41bd83a907ca 0x234042802b001a 0xd640048409000e))))) (q (q (q (q (w 0x4612d8391001e 0xf84009c47b0d35 0x2420480070022 0x5c401f80668023) (w 0x11b402381fb0b1a 0x1dac10587688033 0x169c25d83010eb2 0x25c085804102ae)) (q (w 0x47423d81c30032 0x4c023808302da 0x101c1f083e5028e 0x11b43e484670022) (w 0x20400780230056 0x3e0048409000e 0xac006804b0ed1 0x17c412080168023))) (q (q (w 0x1f843b5802b001a 0x23413185a708da 0x242048007010a 0x3c1eb80110ed2) (w 0x2420480070046 0xf9423d846d008e 0x45c3b4400f87be 0x3413085050e3e)) (q (w 0x2c03340118056 0xc415d80151006 0xf940238011005a 0xf841b580130482) (w 0xf7c00e80610ed6 0xd041a280030616 0x3c195872d0666 0x1c0068085011a)))) (q (q (q (w 0x8c23680090812 0xfbc34b40038056 0x1f0c07f400788fa 0xc0a2830505fe) (w 0x2618883ad0046 0x332005c47d0d2d 0x7640a0801b00b6 0xe1c01981db076e)) (q (w 0x13c1ae8241098e 0x1b8438f864d0d2e 0xec2a085050a5a 0xafc01c85010ec6) (w 0xac1f7847d04c2 0x24c0048077029e 0x26001814505fe 0x24006c071010d))) (q (q (w 0xc3404482ff0126 0x222004c003028a 0xbfc049830d001a 0x21a006c003028a) (w 0xe428484a101e6 0xbfc04982bf001a 0xc0a2830d0112 0x362368009008e)) (q (w 0x83c0d983890899 0x514011842d08da 0xec429784e30006 0x120407f83c306b6) (w 0xd0417f800d00ee 0x1f40a28305000a 0x98418880230006 0x21c236806c801b)))))) (q (q (q (w 0x11c006800b0482 0xbfc049846d0012 0xc0a2830d0112 0xe43a280268013) (w 0x15f419382bb011e 0xd74003400d8506 0x1504079840b008e 0xe428485010942)) (q (w 0x108424080770576 0x224038800d08c2 0xbfc0498087061a 0xd04004807f08da) (w 0x8c03e8305000a 0x11a003c003028a 0xe3c1f780ef0266 0x411d82410016))) (q (q (w 0x111c00387ff011e 0x34240846106ce 0x24c236808700e2 0xd04186808905fe) (w 0x1f40a28305000a 0xc004807f075a 0x11f433240018046 0xfac02340078056)) (q (w 0x1fc04384130096 0xf4c24080770a96 0x24c236847d0d3e 0xd04186808905fe) (w 0x1f40a28305000a 0xc00380010046 0x1f0042 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h79 h95 h108 h111 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1106479 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u63 (R u32 Z1563 32) 63),(R u119 Z2888 119),Z4021⟩,⟨Z548,(R u98 Z1936 98),Z3318,Z4127⟩,⟨Z948,(R u112 (R u108 Z2256 108) 112),Z3718,Z948⟩,⟨Z1273,(R (R Z2615 u55 55) u59 59),Z3907,Z1273⟩⟩,⟨⟨(R u65 Z117 65),(R u34 (R u1 Z1669 1) 34),Z2965,Z4044⟩,⟨Z651,Z2011,Z3467,Z4159⟩,⟨(R u82 Z1011 82),Z2320,Z3787,(R u82 Z1011 82)⟩,⟨(R Z1366 u59 59),Z2682,Z3935,(R Z1366 u59 59)⟩⟩,⟨⟨(R Z299 u66 66),Z1763,(R (R Z3094 u44 44) u59 59),Z4081⟩,⟨(R Z749 u16 16),Z2077,Z3560,(R Z749 u16 16)⟩,⟨(R u18 Z1083 18),(R u112 Z2369 112),Z3835,(R u18 Z1083 18)⟩,⟨(R u32 Z1411 32),(R Z2751 u125 125),(R Z3967 u79 79),(R u32 Z1411 32)⟩⟩,⟨⟨(R u65 Z447 65),Z1866,(R (R Z3224 u125 125) u128 128),Z4108⟩,⟨(R u82 Z906 82),(R u108 (R u98 Z2154 98) 108),Z3618,(R u82 Z906 82)⟩,⟨(R Z1176 u95 95),Z2513,Z3875,(R Z1176 u95 95)⟩,⟨(R Z1473 u61 61),(R u127 (R u119 Z2837 119) 127),Z3992,(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z1571 63),Z2912,Z4026⟩,⟨(R Z560 u79 79),(R u98 Z1950 98),Z3328,Z4132⟩,⟨Z960,(R u112 (R u108 Z2266 108) 112),Z3724,Z960⟩,⟨Z1286,(R u119 Z2621 119),Z3916,Z1286⟩⟩,⟨⟨(R u65 Z128 65),(R u98 (R u65 Z1695 65) 98),Z2972,Z4048⟩,⟨Z663,(R u112 Z2042 112),Z3496,Z4163⟩,⟨Z1027,(R (R Z2328 u111 111) u125 125),Z3803,Z1027⟩,⟨Z1381,Z2697,Z3939,Z1381⟩⟩,⟨⟨Z310,Z1779,(R u108 Z3113 108),Z4092⟩,⟨(R (R Z824 u79 79) u96 96),Z2096,Z3577,(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1114 82),(R u63 Z2396 63),Z3841,(R u82 Z1114 82)⟩,⟨Z1423,Z2762,(R Z3971 u79 79),Z1423⟩⟩,⟨⟨(R Z509 u66 66),Z1880,(R Z3229 u128 128),Z4112⟩,⟨(R u82 Z912 82),Z2181,Z3633,(R u82 Z912 82)⟩,⟨Z1215,Z2539,Z3880,Z1215⟩,⟨(R (R Z1495 u95 95) u125 125),(R u127 (R u119 Z2846 119) 127),Z3998,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 (R (R Z1628 u24 24) u30 30) 32),(R (R Z2938 u59 59) u61 61),Z4030⟩,⟨Z621,Z1969,Z3339,Z4148⟩,⟨Z970,Z2276,Z3739,Z970⟩,⟨(R u82 Z1319 82),Z2647,Z3923,(R u82 Z1319 82)⟩⟩,⟨⟨Z194,(R u98 Z1735 98),Z3003,Z4054⟩,⟨(R (R Z697 u16 16) u30 30),(R u112 Z2052 112),Z3524,Z4167⟩,⟨Z1044,(R u112 Z2357 112),Z3817,Z1044⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),Z3957,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z332,Z1796,(R Z3198 u61 61),Z4098⟩,⟨(R u18 (R u1 Z840 1) 18),Z2112,Z3591,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1141,(R u63 Z2402 63),Z3860,Z1141⟩,⟨Z1430,Z2782,(R Z3976 u79 79),Z1430⟩⟩,⟨⟨Z519,Z1893,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4117⟩,⟨Z922,(R Z2196 u59 59),Z3644,Z922⟩,⟨Z1235,(R u34 (R u18 Z2561 18) 34),Z3884,Z1235⟩,⟨Z1533,(R u127 (R u119 Z2852 119) 127),Z4010,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨Z628,(R Z1982 u55 55),Z3462,Z4155⟩,⟨(R u82 Z999 82),(R Z2300 u61 61),Z3773,(R u82 Z999 82)⟩,⟨(R u82 Z1332 82),Z2656,Z3929,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R Z1745 u66 66) 98),Z3017,Z4061⟩,⟨Z739,(R u112 Z2057 112),Z3540,Z739⟩,⟨Z1064,Z2363,Z3829,Z1064⟩,⟨(R u32 Z1401 32),(R u119 Z2727 119),(R Z3962 u79 79),(R u32 Z1401 32)⟩⟩,⟨⟨Z402,(R u108 (R u98 Z1836 98) 108),Z3220,Z4103⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2134 34),Z3614,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u119 Z1159 119),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3866,(R u119 Z1159 119)⟩,⟨Z1464,Z2795,(R Z3980 u79 79),Z1464⟩⟩,⟨⟨Z530,(R u34 Z1906 34),(R u63 Z3269 63),Z4121⟩,⟨Z935,(R u112 (R u108 Z2250 108) 112),Z3680,Z935⟩,⟨Z1248,(R u98 (R u82 Z2587 82) 98),Z3899,Z1248⟩,⟨(R Z1547 u96 96),(R (R Z2881 u24 24) u55 55),Z4016,(R Z1547 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z1566 63),(R u119 Z2889 119),Z4022⟩,⟨Z554,(R u98 Z1937 98),Z3321,Z4128⟩,⟨Z951,(R u108 Z2257 108),Z3719,Z951⟩,⟨Z1274,(R (R Z2616 u55 55) u59 59),Z3908,Z1274⟩⟩,⟨⟨(R u65 Z125 65),(R u98 (R u65 Z1689 65) 98),Z2966,Z4045⟩,⟨Z652,Z2017,Z3488,Z4160⟩,⟨Z1021,(R (R Z2323 u111 111) u125 125),Z3789,Z1021⟩,⟨(R Z1367 u59 59),Z2690,Z3936,(R Z1367 u59 59)⟩⟩,⟨⟨Z300,Z1765,(R (R Z3095 u44 44) u59 59),Z4082⟩,⟨(R u112 Z816 112),Z2091,Z3572,(R u112 Z816 112)⟩,⟨(R u82 Z1107 82),(R u112 Z2370 112),Z3837,(R u82 Z1107 82)⟩,⟨(R u32 Z1412 32),Z2753,(R Z3968 u79 79),(R u32 Z1412 32)⟩⟩,⟨⟨(R u65 Z449 65),Z1867,(R (R Z3225 u125 125) u128 128),Z4109⟩,⟨(R u82 Z907 82),(R u108 (R u98 Z2157 98) 108),Z3619,(R u82 Z907 82)⟩,⟨Z1211,Z2525,Z3876,Z1211⟩,⟨Z1478,(R u127 (R u119 Z2840 119) 127),Z3994,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z1572 63),(R (R Z2933 u59 59) u61 61),Z4027⟩,⟨(R u108 Z598 108),Z1955,Z3333,Z4142⟩,⟨Z961,(R u112 (R u108 Z2267 108) 112),Z3733,Z961⟩,⟨(R u18 Z1290 18),(R u119 Z2632 119),(R Z3919 u79 79),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R Z1729 u2 2) 34),Z2977,Z4049⟩,⟨Z664,(R u112 Z2045 112),Z3500,Z4164⟩,⟨Z1037,Z2329,Z3805,Z1037⟩,⟨(R (R Z1389 u95 95) u123 123),Z2699,(R Z3940 u79 79),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z320,Z1790,(R u108 Z3117 108),Z4094⟩,⟨(R u18 (R u1 Z833 1) 18),Z2102,Z3578,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1115 82),(R u63 Z2398 63),Z3854,(R u82 Z1115 82)⟩,⟨Z1424,Z2763,(R Z3973 u79 79),Z1424⟩⟩,⟨⟨Z512,Z1886,(R u63 Z3235 63),Z4113⟩,⟨(R u82 Z914 82),(R (R Z2191 u44 44) u59 59),Z3635,(R u82 Z914 82)⟩,⟨Z1224,(R u34 (R u18 Z2551 18) 34),Z3881,Z1224⟩,⟨(R (R Z1496 u95 95) u125 125),(R u127 (R u119 Z2847 119) 127),Z4006,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 (R (R Z1629 u16 16) u30 30) 32),Z2946,Z4031⟩,⟨Z622,Z1973,Z3341,Z4150⟩,⟨(R u18 Z972 18),Z2281,Z3753,(R u18 Z972 18)⟩,⟨(R u82 Z1323 82),Z2652,Z3924,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1739 98),Z3004,Z4055⟩,⟨Z700,Z2053,Z3536,Z700⟩,⟨Z1051,(R u112 Z2358 112),Z3826,Z1051⟩,⟨Z1394,(R (R Z2722 u55 55) u61 61),Z3959,Z1394⟩⟩,⟨⟨Z333,(R u34 Z1800 34),(R (R Z3199 u30 30) u61 61),Z4099⟩,⟨(R u82 (R u65 Z859 65) 82),Z2114,Z3595,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1151 u24 24) u55 55),(R Z2404 u48 48),Z3861,(R (R Z1151 u24 24) u55 55)⟩,⟨(R Z1441 u96 96),Z2787,(R Z3977 u79 79),(R Z1441 u96 96)⟩⟩,⟨⟨Z520,Z1898,(R u63 Z3265 63),Z4118⟩,⟨Z924,(R u108 Z2198 108),Z3651,Z924⟩,⟨Z1236,(R u98 (R u82 Z2577 82) 98),Z3885,Z1236⟩,⟨Z1534,(R u119 Z2855 119),Z4012,Z1534⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),Z4038⟩,⟨Z633,(R Z1983 u55 55),Z3463,Z4156⟩,⟨(R u82 Z1000 82),(R Z2302 u61 61),Z3774,(R u82 Z1000 82)⟩,⟨Z1341,Z2657,Z3930,Z1341⟩⟩,⟨⟨(R u65 Z238 65),Z1746,Z3071,Z4063⟩,⟨(R Z745 u16 16),Z2064,Z3542,(R Z745 u16 16)⟩,⟨Z1070,Z2365,Z3830,Z1070⟩,⟨Z1404,(R u119 Z2729 119),(R Z3963 u79 79),Z1404⟩⟩,⟨⟨(R u1 Z423 1),(R u108 (R u98 Z1839 98) 108),Z3221,Z4104⟩,⟨(R u18 (R Z900 u2 2) 18),(R u108 (R u98 Z2145 98) 108),Z3615,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u119 Z1162 119),Z2488,Z3868,(R u119 Z1162 119)⟩,⟨(R (R Z1469 u30 30) u61 61),Z2799,Z3981,(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨Z531,(R u34 Z1912 34),(R u63 (R u32 Z3271 32) 63),Z4122⟩,⟨Z937,(R u108 Z2252 108),Z3683,Z937⟩,⟨Z1251,Z2594,Z3900,Z1251⟩,⟨(R u63 (R u32 Z1557 32) 63),(R (R Z2882 u24 24) u55 55),Z4017,(R u63 (R u32 Z1557 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z1568 63),(R u119 Z2892 119),Z4023⟩,⟨Z558,(R u98 Z1943 98),Z3325,Z4129⟩,⟨Z952,(R u112 (R u108 Z2261 108) 112),Z3721,Z952⟩,⟨Z1277,(R (R Z2619 u55 55) u59 59),Z3912,Z1277⟩⟩,⟨⟨(R u65 Z126 65),(R u98 (R u65 Z1692 65) 98),Z2968,Z4046⟩,⟨Z653,Z2021,Z3489,Z4161⟩,⟨Z1023,(R (R Z2325 u111 111) u125 125),Z3791,Z1023⟩,⟨Z1369,Z2691,Z3937,Z1369⟩⟩,⟨⟨Z308,Z1768,(R (R Z3096 u44 44) u59 59),Z4084⟩,⟨(R u112 Z818 112),Z2093,Z3574,(R u112 Z818 112)⟩,⟨(R u82 Z1109 82),(R u112 Z2371 112),Z3839,(R u82 Z1109 82)⟩,⟨(R u32 Z1413 32),Z2755,(R Z3969 u79 79),(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z450 65),Z1872,(R (R Z3226 u125 125) u128 128),Z4110⟩,⟨(R u82 Z909 82),(R u98 Z2160 98),Z3620,(R u82 Z909 82)⟩,⟨Z1212,Z2537,Z3877,Z1212⟩,⟨Z1479,(R u127 (R u119 Z2841 119) 127),Z3995,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z1573 63),(R (R Z2934 u59 59) u61 61),Z4028⟩,⟨(R u108 Z610 108),Z1958,Z3335,Z4144⟩,⟨Z963,(R u112 (R u108 Z2268 108) 112),Z3735,Z963⟩,⟨(R u18 Z1296 18),(R u119 Z2633 119),Z3921,(R u18 Z1296 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1731 98),Z2992,Z4052⟩,⟨(R Z665 u79 79),(R u112 Z2046 112),Z3506,Z4165⟩,⟨Z1038,Z2339,Z3806,Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),Z2700,Z3943,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z329,Z1792,(R (R Z3119 u123 123) u128 128),Z4095⟩,⟨(R u18 (R u1 Z836 1) 18),Z2103,Z3579,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),(R u63 Z2399 63),Z3858,(R u82 Z1120 82)⟩,⟨Z1428,Z2779,(R Z3974 u79 79),Z1428⟩⟩,⟨⟨Z513,Z1887,(R u63 Z3236 63),Z4114⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2193 u44 44) u59 59),Z3639,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1227,(R u34 (R u18 Z2557 18) 34),Z3882,Z1227⟩,⟨(R (R Z1497 u95 95) u125 125),(R u127 (R u119 Z2849 119) 127),Z4008,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),Z2948,Z4032⟩,⟨Z624,Z1976,Z3458,Z4152⟩,⟨(R u82 Z997 82),Z2291,Z3756,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),Z2653,Z3927,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1740 98),Z3015,Z4059⟩,⟨Z722,(R u112 Z2054 112),Z3538,Z722⟩,⟨Z1058,(R u112 Z2359 112),Z3827,Z1058⟩,⟨Z1397,(R (R Z2724 u55 55) u61 61),Z3960,Z1397⟩⟩,⟨⟨Z336,(R u34 Z1811 34),(R (R Z3200 u30 30) u61 61),Z4100⟩,⟨(R u82 (R u65 Z862 65) 82),Z2115,Z3596,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1153 u24 24) u55 55),(R u112 (R u108 Z2472 108) 112),Z3862,(R (R Z1153 u24 24) u55 55)⟩,⟨(R Z1446 u96 96),Z2789,(R Z3978 u79 79),(R Z1446 u96 96)⟩⟩,⟨⟨Z522,Z1901,(R u63 Z3266 63),Z4119⟩,⟨Z926,(R u108 Z2200 108),Z3665,Z926⟩,⟨Z1239,(R u98 (R u82 Z2583 82) 98),Z3886,Z1239⟩,⟨Z1535,Z2859,Z4013,Z1535⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),Z4039⟩,⟨Z634,(R Z1984 u55 55),Z3464,Z4157⟩,⟨(R u82 Z1007 82),Z2307,Z3784,(R u82 Z1007 82)⟩,⟨(R Z1363 u59 59),Z2664,Z3933,(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z239 65),Z1752,(R (R Z3092 u44 44) u59 59),Z4064⟩,⟨(R Z747 u16 16),Z2065,Z3543,(R Z747 u16 16)⟩,⟨Z1072,(R u112 Z2367 112),Z3832,Z1072⟩,⟨(R u32 Z1406 32),(R u119 Z2730 119),(R Z3964 u79 79),(R u32 Z1406 32)⟩⟩,⟨⟨(R u65 Z443 65),Z1852,Z3222,Z4106⟩,⟨(R u82 Z901 82),(R u98 Z2148 98),Z3616,(R u82 Z901 82)⟩,⟨(R u119 Z1168 119),Z2499,Z3873,(R u119 Z1168 119)⟩,⟨(R (R Z1470 u30 30) u61 61),Z2802,Z3982,(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨Z541,(R u34 Z1916 34),(R u63 (R u32 Z3273 32) 63),Z4123⟩,⟨Z938,(R u112 (R u108 Z2254 108) 112),Z3684,Z938⟩,⟨Z1259,Z2598,Z3905,Z1259⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R Z2883 u24 24) u55 55),Z4018,(R u63 (R u32 Z1560 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z1569 63),(R Z2911 u128 128),Z4024⟩,⟨(R Z559 u79 79),(R u98 Z1948 98),Z3327,Z4131⟩,⟨Z953,(R u112 (R u108 Z2262 108) 112),Z3722,Z953⟩,⟨Z1282,(R (R Z2620 u55 55) u59 59),Z3915,Z1282⟩⟩,⟨⟨(R u65 Z127 65),(R u98 (R u65 Z1694 65) 98),Z2971,Z4047⟩,⟨Z654,(R u112 Z2039 112),Z3495,Z4162⟩,⟨Z1025,(R (R Z2326 u111 111) u125 125),Z3801,Z1025⟩,⟨Z1370,Z2696,Z3938,Z1370⟩⟩,⟨⟨Z309,Z1777,(R u108 Z3111 108),Z4090⟩,⟨(R u112 Z821 112),Z2094,Z3575,(R u112 Z821 112)⟩,⟨(R u82 Z1113 82),(R u63 Z2394 63),Z3840,(R u82 Z1113 82)⟩,⟨Z1414,Z2757,(R Z3970 u79 79),Z1414⟩⟩,⟨⟨(R u65 Z452 65),Z1874,(R (R Z3227 u125 125) u128 128),Z4111⟩,⟨(R u82 Z910 82),Z2170,Z3632,(R u82 Z910 82)⟩,⟨Z1214,Z2538,Z3879,Z1214⟩,⟨Z1490,(R u127 (R u119 Z2843 119) 127),Z3996,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),(R (R Z2935 u59 59) u61 61),Z4029⟩,⟨Z618,Z1959,Z3337,Z4146⟩,⟨Z966,(R u108 Z2273 108),Z3737,Z966⟩,⟨(R u82 Z1316 82),(R Z2644 u123 123),Z3922,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1732 98),Z2997,Z4053⟩,⟨(R Z666 u79 79),(R u112 Z2051 112),Z3517,Z4166⟩,⟨Z1039,(R u112 Z2356 112),Z3809,Z1039⟩,⟨(R (R Z1392 u95 95) u123 123),Z2707,Z3950,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z330,Z1795,Z3177,Z4096⟩,⟨(R u18 (R u1 Z838 1) 18),Z2109,Z3589,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1129,(R u63 Z2401 63),Z3859,Z1129⟩,⟨Z1429,Z2781,(R Z3975 u79 79),Z1429⟩⟩,⟨⟨Z518,Z1892,(R u63 Z3246 63),Z4116⟩,⟨Z917,(R (R Z2195 u44 44) u59 59),Z3641,Z917⟩,⟨(R Z1230 u96 96),(R u34 (R u18 Z2560 18) 34),Z3883,(R Z1230 u96 96)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u127 (R u119 Z2850 119) 127),Z4009,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z88,(R u32 (R (R Z1631 u16 16) u24 24) 32),Z2958,Z4033⟩,⟨Z626,(R Z1979 u55 55),Z3460,Z4154⟩,⟨(R u82 Z998 82),(R Z2297 u61 61),Z3763,(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),Z2654,Z3928,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1742 98),Z3016,Z4060⟩,⟨Z737,(R u112 Z2055 112),Z3539,Z737⟩,⟨Z1063,Z2361,Z3828,Z1063⟩,⟨(R u32 Z1400 32),(R (R Z2726 u55 55) u61 61),(R Z3961 u79 79),(R u32 Z1400 32)⟩⟩,⟨⟨Z345,(R u108 (R u98 Z1827 98) 108),(R (R Z3201 u30 30) u61 61),Z4102⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2122 34),Z3613,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1154 u24 24) u55 55),(R u112 (R u108 Z2474 108) 112),Z3864,(R (R Z1154 u24 24) u55 55)⟩,⟨Z1447,Z2793,(R Z3979 u79 79),Z1447⟩⟩,⟨⟨Z525,Z1905,(R u63 (R u32 Z3268 32) 63),Z4120⟩,⟨Z934,(R (R Z2222 u111 111) u123 123),Z3670,Z934⟩,⟨Z1247,(R u98 (R u82 Z2586 82) 98),(R Z3897 u79 79),Z1247⟩,⟨Z1536,(R Z2880 u55 55),Z4014,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z4040⟩,⟨Z650,(R Z2006 u111 111),Z3465,Z4158⟩,⟨(R u82 Z1009 82),Z2309,Z3786,(R u82 Z1009 82)⟩,⟨(R Z1364 u59 59),Z2665,Z3934,(R Z1364 u59 59)⟩⟩,⟨⟨Z244,Z1754,(R Z3093 u59 59),Z4080⟩,⟨(R Z748 u16 16),Z2076,Z3553,(R Z748 u16 16)⟩,⟨Z1076,(R u112 Z2368 112),Z3833,Z1076⟩,⟨(R u32 Z1407 32),(R u119 Z2739 119),(R Z3965 u79 79),(R u32 Z1407 32)⟩⟩,⟨⟨(R u65 Z446 65),Z1854,Z3223,Z4107⟩,⟨(R u82 Z903 82),(R u98 Z2151 98),Z3617,(R u82 Z903 82)⟩,⟨(R u119 Z1171 119),Z2512,Z3874,(R u119 Z1171 119)⟩,⟨(R (R Z1471 u30 30) u61 61),(R u127 (R u119 Z2834 119) 127),Z3986,(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨Z546,(R u98 Z1932 98),Z3317,Z4126⟩,⟨Z941,(R u112 (R u108 Z2255 108) 112),Z3716,Z941⟩,⟨Z1262,Z2610,Z3906,Z1262⟩,⟨(R u63 (R u32 Z1562 32) 63),(R (R Z2884 u24 24) u55 55),Z4020,(R u63 (R u32 Z1562 32) 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
