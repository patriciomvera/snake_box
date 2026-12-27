import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2531749 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1071952929991475342) (lf 119311441764505) (lf 3473761)) (node (lf 7600842263877932630150) (lf 1414163272303001626) (lf 15637995687) (lf 102265050841116)) (node (lf 14698373275) (lf 963883583378350214) (lf 132507057856721) (lf 14362001475)) (node (lf 1368103) (lf 132505178595533) (lf 3244303) (lf 1368103))) (node (node (lf 13355901063) (lf 132504104607919) (lf 1558296054712582170) (lf 3375473)) (node (lf 12013723795) (lf 106115557187757) (lf 16175145129) (lf 1335363)) (node (lf 14966595739) (lf 58829979639883) (lf 134156727894194) (lf 14362083414)) (node (lf 11342766217) (lf 133605361361107) (lf 3408175) (lf 11342766217))) (node (node (lf 13624270987) (lf 11289920812058490978322) (lf 14832803997) (lf 85771570872336)) (node (lf 14429659287) (lf 1441187618913452080) (lf 1071986469458690218) (lf 113261375242286)) (node (lf 53328528744465) (lf 7315628109) (lf 2039929) (lf 16643981408)) (node (lf 102816082649227) (lf 14832836821) (lf 3522881) (lf 102816082649227))) (node (node (lf 43433863536651) (lf 16443154581) (lf 1585320401054597152) (lf 95667712540696)) (node (lf 972865490711134356) (lf 1745097) (lf 8855504637150434525356) (lf 15369453626)) (node (lf 417827) (lf 122609439694991) (lf 15839494332) (lf 417827)) (node (lf 15906218155) (lf 119311441649815) (lf 3457359) (lf 15906218155)))) (node (node (node (lf 1204363) (lf 62125695688745) (lf 136903762026649) (lf 3309923)) (node (lf 82209907429036952849055752) (lf 103916399648923) (lf 16040648871) (lf 117658213859356)) (node (lf 1286173) (lf 7047028745) (lf 1085498367919587504) (lf 16107044931)) (node (lf 1384615) (lf 132505178546321) (lf 3375385) (lf 1384615))) (node (node (lf 92919001391241) (lf 132503030833297) (lf 999920078253867210) (lf 3539313)) (node (lf 14161436819) (lf 103916399599773) (lf 136905372803273) (lf 14631067738)) (node (lf 999887088542466190) (lf 113813212455051) (lf 136905641320661) (lf 131955757547606)) (node (lf 15637749897) (lf 133605092909203) (lf 3162419) (lf 15637749897))) (node (node (lf 1155085) (lf 12550824083) (lf 14967070927) (lf 105562780467216)) (node (lf 14429642899) (lf 12953551024) (lf 62129722712141) (lf 11677769774)) (node (lf 10805813393) (lf 14832771277) (lf 66527500640313) (lf 16241279077)) (node (lf 6862972516324592599178) (lf 16443416725) (lf 3227973) (lf 6862972516324592599178))) (node (node (lf 96216999387275) (lf 11946737814) (lf 1089999767986790562) (lf 113259898847256)) (node (lf 50031738724379) (lf 1876181) (lf 16175194287) (lf 136351925076026)) (node (lf 1466531) (lf 8781650092566125297806) (lf 3162371) (lf 1466531)) (node (lf 8707709976289488486540) (lf 999917878962077846) (lf 3342675) (lf 8707709976289488486540)))) (node (node (node (lf 2617368583) (lf 62126769446929) (lf 1117012018962530456) (lf 3391851)) (node (lf 6493974569610265067656) (lf 103366643761306) (lf 130857454583974) (lf 128653330300956)) (node (lf 6936696433977169445004) (lf 13490512009) (lf 7718330451) (lf 119860592590926)) (node (lf 1368199) (lf 1728595) (lf 3309861) (lf 1368199))) (node (node (lf 1138699) (lf 132504104607889) (lf 1810525) (lf 3309943)) (node (lf 117108525703317) (lf 12953559221) (lf 59930564976683) (lf 16107462768)) (node (lf 122056126677134) (lf 120410416439435) (lf 16712114389) (lf 15369715802)) (node (lf 58827831861259) (lf 1089990970819895442) (lf 3391803) (lf 58827831861259))) (node (node (lf 95118293049483) (lf 8929061900174174208146) (lf 1827023) (lf 119856431841296)) (node (lf 1761431) (lf 581699) (lf 16175177963) (lf 133052584837166)) (node (lf 12953329809) (lf 15906480269) (lf 16712106200) (lf 131957099724906)) (node (lf 4094009387) (lf 5839151175) (lf 3211591) (lf 4094009387))) (node (node (lf 11745239183) (lf 66524816023605) (lf 1876195) (lf 10201374744)) (node (lf 10537361547) (lf 47834057990151) (lf 1958095) (lf 119859653066816)) (node (lf 1417379) (lf 53331750412365) (lf 3260675) (lf 1417379)) (node (lf 1360113478899417102) (lf 53332287348761) (lf 3391835) (lf 1360113478899417102)))) (node (node (node (lf 10134610055) (lf 106114751783081) (lf 51133398278171) (lf 3244397)) (node (lf 3422773267) (lf 35738222026797) (lf 66528037642281) (lf 11677319203)) (node (lf 8117414155484147122316) (lf 15638143177) (lf 134706483716275) (lf 131955220676686)) (node (lf 3825606697) (lf 63228026183699) (lf 3309863) (lf 3825606697))) (node (node (lf 10403029131) (lf 8855301943827497320592) (lf 53332555702301) (lf 3219847)) (node (lf 10268893331) (lf 12684992669) (lf 1630361895557480490) (lf 16644333688)) (node (lf 35736342732817) (lf 1053955576194228362) (lf 991347) (lf 1876064)) (node (lf 129204361732267) (lf 14564368595) (lf 3350935) (lf 129204361732267))) (node (node (lf 112711552966797) (lf 12685058227) (lf 1585320401323098192) (lf 136349106503696)) (node (lf 84628054252200188107210772) (lf 630857) (lf 16175177933) (lf 113262180548666)) (node (lf 106113677861009) (lf 1504246261309063238) (lf 16443482301) (lf 136355548954736)) (node (lf 7315234829) (lf 122610110882003) (lf 3195211) (lf 7315234829))) (node (node (lf 113811198697611) (lf 11511308765289616048152) (lf 16040927459) (lf 133051108442136)) (node (lf 12550627475) (lf 14430101703) (lf 1657386792527921232) (lf 131954281152576)) (node (lf 1482925) (lf 62127843434513) (lf 3482023) (lf 1482925)) (node (lf 131403519221927) (lf 66526963769417) (lf 3539291) (lf 131403519221927))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 136903762043081) (lf 3490145)) (node (lf 1187857) (lf 1414163272302936090) (lf 16040878279) (lf 105563585773596)) (node (lf 120409073868947) (lf 1646665) (lf 132507057856689) (lf 14630469699)) (node (lf 1324080283297005574) (lf 132505178595529) (lf 3293455) (lf 1324080283297005574))) (node (node (lf 13356032135) (lf 132503030849681) (lf 1558295504352788506) (lf 3457393)) (node (lf 14161207443) (lf 12953559227) (lf 16712016073) (lf 13825761358)) (node (lf 14966595735) (lf 50033081278475) (lf 134156727763122) (lf 14362124374)) (node (lf 15637749927) (lf 133604958691475) (lf 3457327) (lf 15637749927))) (node (node (lf 11476885643) (lf 12550840499) (lf 14832738461) (lf 10939924496)) (node (lf 10268893319) (lf 1441187618913452064) (lf 1071986469458493610) (lf 117659421818926)) (node (lf 53330676293657) (lf 14027432139) (lf 8121032793) (lf 15705350250)) (node (lf 129205167055019) (lf 16443449557) (lf 3547567) (lf 129205167055019))) (node (node (lf 43433863536647) (lf 12013854871) (lf 1859683) (lf 102264782405656)) (node (lf 972865490711134344) (lf 1876169) (lf 16175194347) (lf 128655343566906)) (node (lf 811043) (lf 8781650092566125297862) (lf 134156258083004) (lf 811043)) (node (lf 12685025453) (lf 999917878962176198) (lf 3490127) (lf 12685025453)))) (node (node (node (lf 1335435) (lf 35737416622097) (lf 136903761928345) (lf 3342691)) (node (lf 97316511015049) (lf 102816351084699) (lf 130857454813382) (lf 119857237147676)) (node (lf 51131384569869) (lf 14027399367) (lf 1085498367919390896) (lf 16241279043)) (node (lf 11745419399) (lf 1080978823360118984) (lf 3178789) (lf 11745419399))) (node (node (lf 110511187435657) (lf 106114751733905) (lf 999920078253867162) (lf 3162487)) (node (lf 7748434236364146507923) (lf 12685107373) (lf 136905372803241) (lf 1335392)) (node (lf 122056529363094) (lf 129207314784459) (lf 136905641320629) (lf 133055269191766)) (node (lf 1044931881915957384) (lf 133605361344659) (lf 3309875) (lf 1044931881915957384))) (node (node (lf 9887797121271134789642) (lf 16308986035) (lf 1827035) (lf 9664225296)) (node (lf 14429642899) (lf 12953551008) (lf 62129722712109) (lf 15369355310)) (node (lf 12953329821) (lf 15906513101) (lf 136905641238745) (lf 16242221170)) (node (lf 8633859947400709554314) (lf 1761367) (lf 3260741) (lf 8633859947400709554314))) (node (node (lf 9731956871) (lf 1360022) (lf 827491) (lf 117657945423896)) (node (lf 50031738707987) (lf 125358554317000) (lf 1958123) (lf 12885450816)) (node (lf 1859747) (lf 8781650092566125265038) (lf 3187075) (lf 1859747)) (node (lf 1433647) (lf 999917328870719638) (lf 3359063) (lf 1433647)))) (node (node (node (lf 4764852231) (lf 106114751783085) (lf 1117012018962432152) (lf 3457387)) (node (lf 7674638247921714299016) (lf 102816283967642) (lf 130857051930790) (lf 131951865233436)) (node (lf 8117288054694580748428) (lf 14564335817) (lf 7718330419) (lf 13825212494)) (node (lf 1384489) (lf 63228026200147) (lf 3326245) (lf 1384489))) (node (node (lf 1812062219) (lf 7084346957107568115856) (lf 53332555817045) (lf 3342711)) (node (lf 954862087250813074) (lf 12953559213) (lf 1630362445917470794) (lf 16241279011)) (node (lf 1318945) (lf 129206509461643) (lf 16712114357) (lf 131956025983066)) (node (lf 90068884532266470469812234) (lf 1744981) (lf 3473723) (lf 90068884532266470469812234))) (node (node (lf 95118293082253) (lf 1482805) (lf 53332555800657) (lf 9664462864)) (node (lf 14429642887) (lf 614467) (lf 132507057873069) (lf 136351119769646)) (node (lf 88521223381137) (lf 8707854109071898132620) (lf 136905574121688) (lf 133056611369066)) (node (lf 7315234859) (lf 5839151127) (lf 3260743) (lf 7315234859))) (node (node (lf 13892722831) (lf 35737953443865) (lf 1908965) (lf 15369175064)) (node (lf 12550643867) (lf 12027664485213765386246) (lf 1958063) (lf 12885688384)) (node (lf 1417385) (lf 53331750412361) (lf 3293443) (lf 1417385)) (node (lf 1360113478899384334) (lf 66526426882073) (lf 3440987) (lf 1360113478899384334)))) (node (node (node (lf 11208351879) (lf 97318524493969) (lf 50033349713947) (lf 3309933)) (node (lf 5570256915) (lf 35738222026781) (lf 13282196222757233557544) (lf 11678277678)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 134706483585203) (lf 133054732320846)) (node (lf 3825541129) (lf 102158438002440724053245970) (lf 3326247) (lf 3825541129))) (node (node (lf 11476770955) (lf 8855301943827497287824) (lf 14832853205) (lf 3416479)) (node (lf 10268893331) (lf 7084401006900703232156) (lf 131407546245291) (lf 102266258800686)) (node (lf 53328528777233) (lf 1053962173263995018) (lf 991319) (lf 15704342624)) (node (lf 102815948431499) (lf 14832804051) (lf 3375425) (lf 102815948431499))) (node (node (lf 1171471) (lf 16443154611) (lf 12986944727638820388896) (lf 85772107743256)) (node (lf 119307817394327) (lf 696393) (lf 16175177901) (lf 117660227125306)) (node (lf 864779649611399312) (lf 1504246261309063182) (lf 16376496348) (lf 136355683172466)) (node (lf 11879686315) (lf 119311441748167) (lf 3244363) (lf 11879686315))) (node (node (lf 11745222791) (lf 1531963) (lf 15638225063) (lf 136349643374616)) (node (lf 14698111123) (lf 118211393151111) (lf 1657386792527921200) (lf 133053792796736)) (node (lf 1876141) (lf 62128917192781) (lf 3514795) (lf 1876141)) (node (lf 1071953480082866342) (lf 53332287234073) (lf 3318163) (lf 1071953480082866342))))) (node (node (node (node (lf 1204359) (lf 35737416622125) (lf 119311441666201) (lf 3514795)) (node (lf 82209907429036952849072140) (lf 1414162721943142426) (lf 16040878247) (lf 10469531676)) (node (lf 120409073868939) (lf 5973286983) (lf 132506789224625) (lf 786499)) (node (lf 11745435815) (lf 132505178595473) (lf 3490065) (lf 11745435815))) (node (node (lf 40133852274697) (lf 106114751766673) (lf 122610379350227) (lf 3482023)) (node (lf 12013756563) (lf 103916399665309) (lf 16712016041) (lf 14362001443)) (node (lf 14966546583) (lf 99739700883462732043010058) (lf 133605831098546) (lf 15369683030)) (node (lf 11879653513) (lf 133605361377491) (lf 3506479) (lf 11879653513))) (node (node (lf 13624369291) (lf 12148170899) (lf 995415378645057692) (lf 95667175669776)) (node (lf 14429659287) (lf 1441187618913386528) (lf 1071985919098699946) (lf 119858445107246)) (node (lf 53330676293649) (lf 14832738507) (lf 8121032761) (lf 16107044965)) (node (lf 129204361715851) (lf 16443482325) (lf 3178821) (lf 129204361715851))) (node (node (lf 9961593089371192508422) (lf 1458342) (lf 13060808269526108487714) (lf 105563317338136)) (node (lf 1269787) (lf 1745101) (lf 1974511) (lf 131953878499386)) (node (lf 1368227) (lf 8191291231262545068174) (lf 1958111) (lf 1368227)) (node (lf 15906250925) (lf 999917878962176150) (lf 3539279) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 62126769446959) (lf 1117012018962530504) (lf 3342697)) (node (lf 114910844559501) (lf 103366643826858) (lf 130857454813350) (lf 10469769244)) (node (lf 121506840682651) (lf 14564270279) (lf 1085498367650955440) (lf 16643981379)) (node (lf 1433767) (lf 941365585509941392) (lf 3195173) (lf 1433767))) (node (node (lf 900812294115631238) (lf 132504104607913) (lf 999920078253801626) (lf 3252619)) (node (lf 86321931657363) (lf 12685107357) (lf 9150666052578913616040) (lf 15704809578)) (node (lf 122056529363086) (lf 120410282221707) (lf 16443662549) (lf 136353804124246)) (node (lf 1400875) (lf 981902380739747986) (lf 3211577) (lf 1400875))) (node (node (lf 86321394720907) (lf 16308920467) (lf 14967038159) (lf 113259361976336)) (node (lf 1237127) (lf 106115489988768) (lf 13429720636300764741676) (lf 128654538260526)) (node (lf 10805780625) (lf 15906611405) (lf 136905574121688) (lf 16643981413)) (node (lf 8633913990596238000266) (lf 5973401683) (lf 3293509) (lf 8633913990596238000266))) (node (node (lf 96216999387271) (lf 11946737814) (lf 860261) (lf 119856968712216)) (node (lf 50031738707979) (lf 1630279) (lf 16040943823) (lf 113262583201856)) (node (lf 434217) (lf 8781650092016033906830) (lf 3195139) (lf 434217)) (node (lf 1360113478899417126) (lf 1777753) (lf 3424599) (lf 1360113478899417126)))) (node (node (node (lf 9597689991) (lf 97318524526737) (lf 1117012018828214424) (lf 3506539)) (node (lf 7674638256168252850316) (lf 1548349) (lf 1908841) (lf 133051376877596)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 7718199347) (lf 15369617486)) (node (lf 3825541159) (lf 63228026216531) (lf 3162407) (lf 3825541159))) (node (node (lf 2885902347) (lf 8855301943827497320616) (lf 53332555817037) (lf 3449251)) (node (lf 954862087519248530) (lf 12953559197) (lf 1630362445917470762) (lf 16241680498)) (node (lf 35736342732825) (lf 129207314768011) (lf 136905641074869) (lf 133055537627226)) (node (lf 102816082665643) (lf 6241853525) (lf 3506491) (lf 102816082665643))) (node (node (lf 112710479126669) (lf 3825639475) (lf 53332555800609) (lf 131951059927056)) (node (lf 1253401) (lf 680003) (lf 15906726093) (lf 105565599039546)) (node (lf 106113677893785) (lf 1695823) (lf 16712007896) (lf 136355146301546)) (node (lf 4094009357) (lf 5839052823) (lf 3293511) (lf 4094009357))) (node (node (lf 11745222795) (lf 66524816023593) (lf 1941733) (lf 128653061865496)) (node (lf 14698127515) (lf 13893181639) (lf 16040714415) (lf 15369502784)) (node (lf 1482921) (lf 62128917192783) (lf 3326211) (lf 1482921)) (node (lf 97318524510375) (lf 66526963769429) (lf 3473755) (lf 97318524510375)))) (node (node (node (lf 13355835527) (lf 132503030849705) (lf 1558296054712647754) (lf 3342701)) (node (lf 10403094675) (lf 35738221912093) (lf 16712081641) (lf 12483584058)) (node (lf 10805797015) (lf 1663051) (lf 133605898215603) (lf 136353267253326)) (node (lf 7046897705) (lf 133605092925651) (lf 3162411) (lf 7046897705))) (node (node (lf 10403045515) (lf 8855301943827363070096) (lf 14832853197) (lf 3383707)) (node (lf 10268893319) (lf 1581121) (lf 130307900334251) (lf 105564793733166)) (node (lf 53330676293661) (lf 5436448843) (lf 942167) (lf 16107044960)) (node (lf 129205167038635) (lf 16443416787) (lf 3473729) (lf 129205167038635))) (node (node (lf 25839664226311) (lf 12685058197) (lf 1585320401323098144) (lf 10200834072)) (node (lf 720660063086346376) (lf 11953940565911115726914) (lf 132507057627309) (lf 119859250413626)) (node (lf 319523) (lf 1504246261309030414) (lf 16376496316) (lf 319523)) (node (lf 12684992683) (lf 119311441748119) (lf 3359055) (lf 12684992683))) (node (node (lf 113811198697607) (lf 33539064422427) (lf 16040927431) (lf 10940022812)) (node (lf 12550627467) (lf 13893165191) (lf 1657386792527724592) (lf 136352327729216)) (node (lf 1876149) (lf 62128917192777) (lf 3547567) (lf 1876149)) (node (lf 1071953480082866318) (lf 66526963769369) (lf 3375457) (lf 1071953480082866318))))) (node (node (node (node (lf 1335431) (lf 35737416622121) (lf 136903762043033) (lf 3539297)) (node (lf 82209907429036952849072136) (lf 103916399648939) (lf 15235342503) (lf 113260167282716)) (node (lf 8043618171440365453450) (lf 7047159881) (lf 1085498367919587536) (lf 15704342595)) (node (lf 11745435815) (lf 132505178579089) (lf 3522833) (lf 11745435815))) (node (node (lf 92918464454791) (lf 132504104607917) (lf 122610379350219) (lf 3506545)) (node (lf 14161240211) (lf 12685107381) (lf 15638012073) (lf 14362632278)) (node (lf 87971266216078) (lf 129206509478091) (lf 16712114419) (lf 128657222615126)) (node (lf 15637815465) (lf 120410953375891) (lf 3522863) (lf 15637815465))) (node (node (lf 13624500363) (lf 16308936883) (lf 14967070935) (lf 102264245534736)) (node (lf 1237139) (lf 1441187618644951072) (lf 1941613) (lf 11677728814)) (node (lf 10805813401) (lf 15906480331) (lf 8120901689) (lf 16108003440)) (node (lf 129205167022219) (lf 14832803989) (lf 3195205) (lf 129205167022219))) (node (node (lf 9731956875) (lf 1458326) (lf 16309379299) (lf 10201096216)) (node (lf 32437539397651) (lf 1876173) (lf 16175194319) (lf 133053390143546)) (node (lf 1400995) (lf 8781587041621250719886) (lf 1949918) (lf 1400995)) (node (lf 15906349229) (lf 972895731106496662) (lf 3277139) (lf 15906349229)))) (node (node (node (lf 89070240874630) (lf 62125695688721) (lf 977398781112287384) (lf 3359083)) (node (lf 114910844690577) (lf 103366643826842) (lf 127558517047462) (lf 15369207836)) (node (lf 103914386186389) (lf 15638012103) (lf 1990771) (lf 117661569302606)) (node (lf 11745419399) (lf 1080978823225868432) (lf 3227941) (lf 11745419399))) (node (node (lf 900812294652502150) (lf 132503030800529) (lf 999919527894007962) (lf 3277175)) (node (lf 99516339658901) (lf 106115557138589) (lf 1925227) (lf 16107044899)) (node (lf 122056529330318) (lf 129206375243915) (lf 16443662517) (lf 14630518874)) (node (lf 58827831894059) (lf 1089988771796639890) (lf 3359035) (lf 58827831894059))) (node (node (lf 95117487743115) (lf 133603213598867) (lf 1827031) (lf 117657408552976)) (node (lf 14429642887) (lf 12953452704) (lf 13429734148748914294828) (lf 131953073193006)) (node (lf 12953329817) (lf 14832738445) (lf 16712106216) (lf 16644874360)) (node (lf 1417261) (lf 5973401671) (lf 3342661) (lf 1417261))) (node (node (lf 113809185431687) (lf 35737953542169) (lf 893029) (lf 10201333784)) (node (lf 10537361555) (lf 47834058006599) (lf 16040943791) (lf 117660629778496)) (node (lf 10773348927599370633250) (lf 1712209) (lf 3227907) (lf 10773348927599370633250)) (node (lf 11142049619144025096206) (lf 66526963769431) (lf 3359067) (lf 11142049619144025096206)))) (node (node (node (lf 11208302727) (lf 132503030849709) (lf 1794139) (lf 3539307)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 66528037642313) (lf 136349911810076)) (node (lf 8117414157133615939724) (lf 14027399305) (lf 134706483716307) (lf 128656685744206)) (node (lf 7046766631) (lf 50033618214931) (lf 3211559) (lf 7046766631))) (node (node (lf 9597722763) (lf 8855234388183685070992) (lf 53332555816989) (lf 3187075)) (node (lf 1237015) (lf 12685058205) (lf 1630362445917274154) (lf 16643981347)) (node (lf 53328528777241) (lf 981897982156300426) (lf 9150688575524852891828) (lf 136354072559706)) (node (lf 96218878664843) (lf 6241820693) (lf 3522875) (lf 96218878664843))) (node (node (lf 112711552868493) (lf 4094107701) (lf 53332287299617) (lf 133050571571216)) (node (lf 48932092846089) (lf 811075) (lf 15906726061) (lf 12482797626)) (node (lf 106113677893777) (lf 44535523139599) (lf 16443613373) (lf 133057014022256)) (node (lf 7315365933) (lf 12617969311018801217558) (lf 3342663) (lf 7315365933))) (node (node (lf 13892706443) (lf 66524816023577) (lf 2007269) (lf 131951596797976)) (node (lf 102814874558603) (lf 14430052551) (lf 1974385) (lf 128655746220096)) (node (lf 1876137) (lf 53331750412305) (lf 3350935) (lf 1876137)) (node (lf 97318524510351) (lf 53332287332377) (lf 3490139) (lf 97318524510351)))) (node (node (node (lf 11208417415) (lf 106114751783057) (lf 1558296054712647706) (lf 3285391)) (node (lf 10403111059) (lf 106115557187765) (lf 16175145161) (lf 12886237248)) (node (lf 10805797007) (lf 50033081294923) (lf 134156727894226) (lf 119861129461846)) (node (lf 11879653543) (lf 118211795902611) (lf 3359023) (lf 11879653543))) (node (node (lf 11476787339) (lf 1466419) (lf 14832853149) (lf 83572547584016)) (node (lf 1253527) (lf 35738221944865) (lf 1071986469458690250) (lf 11677491246)) (node (lf 35736342700049) (lf 7315497035) (lf 205616728391766) (lf 16241279072)) (node (lf 129204227498123) (lf 14295916693) (lf 3506497) (lf 129204227498123))) (node (node (lf 43433863553039) (lf 16443220149) (lf 1585320401323032608) (lf 10939990040)) (node (lf 7969714099905612644488) (lf 1679561) (lf 15906480301) (lf 12483035194)) (node (lf 352291) (lf 1504245711217672206) (lf 16376365244) (lf 352291)) (node (lf 11611234445) (lf 122610110881991) (lf 3408207) (lf 11611234445))) (node (node (lf 13892968591) (lf 1414163272303001642) (lf 16040927399) (lf 95667980976156)) (node (lf 14698111115) (lf 14430036103) (lf 1657386792259289136) (lf 13825065027)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 3293453) (lf 1026919682631073954)) (node (lf 1071953480082833550) (lf 136903762043093) (lf 3408225) (lf 1071953480082833550))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1a3aec3a507c5 0x13323afc653041e 0x84435e476188de 0x8343244763841e) (w 0xd623b1c7630c8a 0x1d0438e876586ea 0xc4c17547678eb2 0x1dae31e85ba8ed3)) (q (w 0x1d6439e83fd0ced 0x1dbe04f828e8edb 0xb1c2e0c57d0b81 0x1dce233848a8ee3) (w 0x167a3bac40505d5 0x18f42d747778c7a 0x1de60a284608b5f 0x12b22cfc76b0b3d))) (q (q (w 0xd0c3b4477b8346 0x1dfe31e86208efb 0x18623c0c53b0ea9 0x5bc266858f0c5a) (w 0x16163028584899b 0xa323c1c1c30401 0x83416347858496 0x1ccc21b86928f0f)) (q (w 0x1e2e14d86928f13 0x1d023c6c53b0eb1 0x14ec37e478f8a76 0x1b4c29d86c28f23) (w 0x1e560d781f08f27 0x19ac21b81470d11 0x117c1f783fd0e3e 0x13fa3cbc13308c2)))) (q (q (q (w 0x188416384610a92 0x3a2a4c5bb0bfa 0x16a2127c169049e 0x5bc120858b0c6e) (w 0x1e6606881308b53 0x826104849909f5 0x130a3cdc017005d 0xfa23cec1fd0082)) (q (w 0x16ea3cfc5670912 0x134428347a18b5e 0x1e961dc877c8f47 0x12743d3c18d0919) (w 0x1bf437c86bd09ca 0x1eae20385548f53 0x4aa3d6c5270a45 0x4aa3d7c6c30182))) (q (q (w 0x1a9c00747b1817e 0x180a3dac0750f67 0x1ee62df87b78c0a 0x17823ddc2c508be) (w 0x18142f145e18c4a 0x17ba3dec5a50bc7 0x1f062fe87bf8c7a 0x1f0e2fb857b0b69)) (q (w 0x3a354c6a9001d 0x1aac007469f8d3e 0x1a7634e800e8d57 0xb323e2c2f906c5) (w 0x1f1e159856103ca 0xb12200c4010ee9 0x15e42d147758f72 0x1f262de81f30b47))))) (q (q (q (q (w 0x1f2e23a84770ab5 0x17aa2f6c6350bd9 0x15f431445eb8c7a 0x2fc06e463589fe) (w 0x1f3e2be85a68f9b 0xbaa3e8c18d04d9 0x1e3c39047d3887a 0x15ec301845e8f1f)) (q (w 0x1f56109817e8af7 0x1a9e39286a702fd 0x15723ebc5c505b9 0x1ba23ecc47508ee) (w 0x164a3edc6db0a76 0x8022bbc16f0aee 0x2e40954593807a 0x15423efc0f90fbb))) (q (q (w 0x8643ea47e18a4e 0xb240ed828c8fab 0x53c3e647e38542 0xa3c021828c8f9b) (w 0x1f9e3bb85fc8fcb 0x1b023f4c45f03e6 0x9b23f5c07700ea 0x141a3f6c16502d2)) (q (w 0x70c26147ef89b2 0x1fc22881308fe3 0x1bf429c86fa8fe7 0x1bbc29e86fa8feb) (w 0x1fe629385208fef 0xb123fdc4670981 0x3ec09547fd8f92 0x200631e85dc8fff)))) (q (q (q (w 0x18ec2f848038bfa 0x201624e87288be3 0x992403c4d90a15 0x992404c16502d2) (w 0x6343ea880b84b2 0x14ec39247d59012 0x13cc24848098e9e 0x634100480d831a)) (q (w 0x1a5414d86e6901f 0x7042c982909023 0x1a6c00745938aca 0x1fb63f6800e9027) (w 0x147a351c6a3001d 0xa3240ac47108ee 0x153a40bc29f0486 0x99a40cc47308ee))) (q (q (w 0x143205dc0bb0492 0x188a40dc3130632 0xfbc369481d8af2 0x18f4307481f8d86) (w 0x208617e836a8c7b 0xb1a411c20b058d 0xfc04847c98f92 0x51c09548258076)) (q (w 0x183a414c0c1104f 0xce2307c2c30ed6 0x20ae215842f068a 0x20b606780c9001d) (w 0xb12417c6370ad1 0x2418c1f10b3e 0x1aaa2b4c56b0ad2 0x76c0e6456b81f6)))))) (q (q (q (q (q (w 0x16c431d85a09067 0x20d63d082c28b63 0x1b4a3d0c7a10505 0xbaa41bc6e9035e) (w 0x15f42db48398706 0x142c18a838c8afb 0x134426045b78a12 0x17763bf85dc9077)) (q (w 0x15e631185790b79 0x1f4a311c4d10ab5 0x1894309477f8876 0x7f241ec5b30fa7) (w 0x7f241fc1dd03c6 0x6bc25b4841833e 0x12dc41e82829087 0x184631d8610907b))) (q (q (w 0x141a31dc3bd075d 0x4041494845893e 0x21262638506908f 0x157a425c3c50ac1) (w 0xc3c0d5484d8a62 0x82c32a43118622 0x7ac106884f8d9e 0x213e3b1884e90a3)) (q (w 0xdb2429c3a5085d 0x1f1242ac4f105f2 0x8c1f547c589e2 0xf041754857803e) (w 0x1fc27a836890b3 0x1e963d283e880ff 0x9b242dc2fb07d5 0x6bc36a485d847e)))) (q (q (q (w 0x21861dd82ea90bf 0x8e611d81730471 0x80211dc4950aa9 0x18d42d34863838a) (w 0x18d632f800e8b4f 0xb74000882f0b89 0x197e033812c8b8b 0x153a417c24b04d9)) (q (w 0xa841484865892a 0x21a61e1855a90cf 0x1a22435c57d0501 0xc02436c71f01d2) (w 0x1dd422e486f861a 0x21c61bf84608eeb 0xf92439c6050c4d 0x13ac3fd4875874a))) (q (q (w 0x21de12585248ff7 0x21e618f83230b89 0x21ee18a830b0921 0x10ac21480450671) (w 0x21fe116850890fb 0xdd41ad880308b1 0x220e24e850c9103 0x17d2442c1550595)) (q (w 0x12e420e86130c4a 0xbe41f546138642 0x21041004625889a 0x117227ac4f51083) (w 0x4ba443c41f0f82 0x180a444c073029a 0x92c290460390e6 0x222e29682ea90e7))))) (q (q (q (q (w 0x2236033814d024d 0x1184447c80306b1 0x224e15a82ca9123 0x2256233852d0a3d) (w 0x1b3a44bc22b059d 0xab433f489986ea 0x173c16e489b886e 0x13e430184588b9f)) (q (w 0x227e2ee84f8913b 0xb22450c3750eca 0xfb42aa48a3845a 0x229e1ba84fc914b) (w 0x2254454c4d505d5 0x1f0422f48ab8d96 0x22be2528554915b 0x22c625281890919))) (q (q (w 0x22ce29582470a41 0x149c17583b90aa1 0x22d636588ab09aa 0x22a22e4c5c905b9) (w 0x8c18048a98d96 0x124a45bc48b091a 0xe743c948b985fa 0x22a645a88ab1152)) (q (w 0x1dee245877b0925 0x156a455c49509f1 0xc7426148b58a4e 0x51432248bb835a) (w 0x14ac1238522917b 0xfac0628414917f 0x173416e48c187c6 0x3bc035800e8b9b)))) (q (q (q (w 0x1914078882d025e 0x4f40a287af0cfe 0x1ebe1e5869b0266 0x17da416c80308bd) (w 0x41421745f78c0a 0x17be3b585ee8c0b 0xcda21dc43b0ab5 0x1dae26084bf008e)) (q (w 0x722461c4310ab5 0xf8a462c28703ba 0x23142b048c785f2 0x1a6c3fd8525008e) (w 0x1b2c44a82eb068a 0x13ac4548467097e 0x225624e85068d37 0x4ac462c03d025d))) (q (q (w 0xbb41ae48c98aca 0x99c00f82649197 0x6860d0879a919b 0x14da128c16904a1) (w 0x5ac234453788ee 0x7260b381c888d3 0x72a0e6c1670399 0x11d427041cb82ce)) (q (w 0x12b623984ac89c3 0x1fa3cdc44710a5 0x11343e2407f88a2 0x213e15e884e8f8b) (w 0xbca419c1671065 0xb4c19242f385a2 0x6ce0af81b2864b 0x90224dc46d0935))))))) (q (q (q (q (q (q (w 0x11bc267424182c2 0xe6e16a839a88df 0x11920c1c15d0305 0x113442d416382c6) (w 0x133e03a886288cb 0x21e20b0c1610b51 0x15cc00045a985a6 0x15d62ba80008ae7)) (q (w 0x22b6c56d0001 0x15c4000456f8ade 0x15c62c5816e8003 0x5ba2c5c58d02dd) (w 0x16440b7458d8b1e 0x163e2e382dc82df 0x14fa16ec5cb05b9 0x18c429f45918c5e))) (q (q (w 0x172e319853e8b8f 0x161a29fc62b0a7d 0x18dc2ca45878b86 0x167631b859c8b2b) (w 0x176229fc6370a7d 0x18e42b645c38c72 0x162e31c858a8adb 0x15ba2c7c6390b1d)) (q (w 0x18b42c6456f8c5a 0x172631685c88b1b 0x22e9c61f0ba5 0x187c16e40018c3e) (w 0x15fe2fd857e85bb 0x17522c1c5fb0b05 0x17ec2b945d58bf6 0x17362fd85cc8ae7)))) (q (q (q (w 0x15d22cdc5b90b35 0x59400745758b72 0x5ae0b5800e82cb 0x3a0b3c167001d) (w 0x5c4007416982d2 0x16e6350800e82e3 0x3a2ecc6b5001d 0x19f400745fb8d62)) (q (w 0x18ae35c800e8c3f 0x3a316c6ad001d 0x1c0bf400f8c86 0x2e005817e800f) (w 0x58a006c00d02fd 0x11a20b1c46b05ae 0x13bc267417f88e2 0x5a417f83ac88d3))) (q (q (w 0x1c0b4446b8152 0xa6c16144cf8016 0x18c602181ca8c5f 0xa4c14781dd0395) (w 0x18de00480a70c67 0x10b231cc18104d5 0xef4292432d865a 0x13942b346438a42)) (q (w 0xd8c020833a8cfb 0x79c27046a186d6 0xa3a358c55f0d5b 0x6440b246b581e6) (w 0x214e05183ac8d73 0x149242dc0a90759 0x15d42f4486388c6 0x34003881290f3))))) (q (q (q (q (w 0xe4429148cf8016 0x218a469c23f11a3 0x99a431c23f0722 0x99246ac24d018e) (w 0x99a46bc54f08f6 0x184425948d9847e 0x23761d483ea91b7 0x16a246fc2ff07d5)) (q (w 0xbb41ac45a98732 0x236e46d85de91c3 0x238e27c85dd06b1 0x13e2472c0b10229) (w 0x592473c55b098e 0x1ac09748e98036 0xb2c0f1823691d7 0x3ec40948ed859e))) (q (q (w 0x1ac42ad48ef81fe 0xf92478c5310d63 0x15e427f48f38722 0x97c2b048f5858e) (w 0x157c45486ac91ef 0xbac29684311186 0x4c43c46ad8d96 0xd6c0d8809b0736)) (q (w 0xd6435d841d0842 0x118c12583210972 0x1a6c28f85230d9a 0x18f43c9853b073a) (w 0x11642fe88010f7e 0xbac1d9852d0d5a 0x1b4c34c86bf0d96 0x6c636783750da2)))) (q (q (q (w 0x9b235dc0d107c9 0x23243cf83e908d6 0x1aec235c56701a2 0xe6a43cc2e5089e) (w 0x175c2f482f305b6 0x4c019809b0aea 0x17a63b2841d0842 0x1e4c36288790361)) (q (w 0x22f416248798d82 0x14242838203070e 0xae40e484c0917b 0x158433f85171136) (w 0x226e21884371186 0x12e425981d308dd 0x19143db877891f3 0x141c45e83870b7e))) (q (q (w 0x22f636588ce8ef3 0x1284283836f0ef1 0xad415c86bd117a 0x230c2b0852f052a) (w 0x19fc21884e509b2 0x4f43ba4779886e 0x22f415886bd119f 0x19fc250820303c6)) (q (w 0x110c14a85070a16 0x13942ad855d0692 0x113c2b348fb89b2 0x12fa47fc4e511fb) (w 0x230c44d8517065e 0x226e47f87928a2f 0x4c179487990f2 0xdd41ad876505e7)))))) (q (q (q (q (q (w 0x1b1c29c88789203 0x14e436948798da6 0x4c2ba85d69207 0xd6c48083990066) (w 0xdd420e84210eca 0x113c06083e48733 0x110422182ea920b 0x2412484c561120f)) (q (w 0x1072485c41d0722 0xbb43df83e70722 0x13e447180c50c42 0x22a436683210a86) (w 0xdd41fe8661098e 0x12fc18e841c91c7 0x1a6c23384eb0722 0x1b34190890a921b))) (q (q (w 0xe74235490b921a 0xff4330844f120a 0xbac1ce890488d7 0x207a487c6cb09b2) (w 0x240c36886d308d6 0x150c44f890088d7 0x131c45486cd0642 0x145a44fc3ef07f2)) (q (w 0x1b44356869b09d6 0x24462e085e48a2f 0xc842a389010586 0xad435e85170d9a) (w 0x1b3c44f8561052a 0x115421886d107de 0x174421b867f08a6 0x1afc36484350b1e)))) (q (q (q (w 0xd6228bc3f907ea 0x21e244fc35b05e6 0x15d2235c6c708d6 0xd400985d70136) (w 0x1d9420e8421006b 0xc8425b88811202 0x22a444e86cd092e 0xdd434c86bf098e)) (q (w 0x21e622783ea8baf 0x1d9420e82ed0722 0x175c48686cd0642 0x6c41728415018a) (w 0x1efc40087930a76 0x14e436885fd0c7a 0x1b1c1f6837508b2 0x236a0d8c6d30d9e))) (q (q (w 0x1744304890102c6 0x4ba46dc58f0b9a 0x16c231877b0aca 0x200431e835b0966) (w 0x13e4450862105da 0xc8406288db092e 0x1b2c26388a90d9a 0xdd436986bf0d92)) (q (w 0x244e36883cb0d9e 0x31448ac18904d5 0x158429782b9117a 0x105420689131186) (w 0x240c36886ad05ca 0x10d421984370cfe 0x1b0436381b10862 0x1ab61e088688363))))) (q (q (q (q (w 0x62424883df0cf9 0x96427288bd0942 0xee42af87930a46 0x136c175852d0782) (w 0x159a1efc6cb09b2 0xbb443c486987b2 0x11642fe880106b2 0x8bc11488bc9227)) (q (w 0xdbc1bb850b0c8a 0x1a6c36683211226 0x23ec062852f10d2 0x1ab417583ed09ca) (w 0x105420686cb07be 0x240c36883df0d5a 0x11ac0d886c10d8e 0x183c25943df8d8a))) (q (q (w 0x1984231814304ee 0x1e4c36584010a3e 0x157c14a82b50d7a 0xbac190852d0772) (w 0x131c45484d90d9a 0x1b1436086d30d96 0x1de4175460f8da2 0x240c368860f0d5a)) (q (w 0xf7c21884370cfe 0x1b2c23583ed0362 0xbca0d8c6c50d8e 0x163c1ad83590ba2) (w 0xb0a179c3f908a6 0x1ebc33043df8286 0xbb41c883e288a7 0xec2235c765083a)))) (q (q (q (w 0x183e1f483e30146 0xbdc272849f0915 0x114e0a184528ef3 0x3143d7c44f07d1) (w 0x19841f688e305ee 0x4cc456486987fa 0x105c1aa81b11216 0xff4330881f07da)) (q (w 0x22b648186d10da6 0x22b4471c2f70f5d 0x207c1f68869018a 0xff433089030da2) (w 0x21a636783750da6 0x1de247dc2df0ed5 0xc2c283491388ce 0xc542844917861e))) (q (q (w 0x244c45449198a16 0xf9c28e82669237 0x243c3bc82f7123b 0x124a487c0c50da2) (w 0xea440982ff0322 0x12fc3b5869b065e 0x244e27284671226 0x80c11882c70d79)) (q (w 0x17e428586450b82 0x242c1b7845706ee 0x13942a386d1115a 0xff43308869121e) (w 0x240c1f6881f0da6 0x245c48e87788463 0x1394062890f0462 0x240c368881f07da)))))))) (q (q (q (q (q (q (q (w 0x21a436983fd0cc2 0x1dce27587728463 0x10843b28035113d 0xc8425b8881083a) (w 0xbdc24a87730d9a 0x131c2eb889d0606 0xd61ba86990d7e 0x13ac23388fb1219)) (q (w 0x17a444045d7882e 0xd42eb86cd0642 0x17f440087bf0c7a 0xdd422c87930a76) (w 0x1b4c1aa86990d7e 0xd611889030da2 0x6c2118c91b1225 0x226c36745d78266))) (q (q (w 0xb6c44f4035806a 0x15b42f385d10736 0xcc009809b0002 0xd641ad8421083a) (w 0x11642fe88010f7e 0x4e23384be8003 0x238c28b409b89d6 0x184447c42db87da)) (q (w 0x1b3419082f30bbe 0x31416d84f70462 0x198430c860902c6 0xfbc1fe85c90b9a) (w 0x1afc364881f07f2 0x1b4420b86d306aa 0xd421984351206 0x14b41ce851e8463)))) (q (q (q (w 0xbce06283e885b7 0x20043b986211155 0x1b4446d889f0d9a 0x1b242c785d106ea) (w 0x14bc290439b8d7e 0x129c45e83f9848e 0x1b34233877309ae 0xc0c17b839b0642)) (q (w 0x11821cdc4c70da2 0x13e431387b70bae 0x1b3419088db092e 0x1b24263839b1152) (w 0x1b4420b83550d7e 0xd421984351206 0x1b4c29d87930462 0xe6e44d86cf06ea))) (q (q (w 0xc842308803113d 0x1dcc2b286cd08a6 0x22f40c484a70922 0xae415a82b70d7a) (w 0x17442b082f70606 0x1afc36483030b1e 0x1982229c6cf06ea 0xb0c3b1827702a6)) (q (w 0x1af430385c1058a 0x4cc14a82b508c2 0x105c36981b10ac2 0x114c21b867f0862) (w 0x226c36783750736 0x19fc11887930a76 0x10c421a8433086e 0xd5448186d1006a))))) (q (q (q (q (w 0x8ac45e40358da6 0x1f1c16582cf0562 0x4f409d86bd0c8a 0x138c3d141b18266) (w 0xe6e06988de8463 0x14941f5848704d1 0xe6c40980a50196 0xe94214842b008a)) (q (w 0x10c436985390da2 0xd43628793088e 0x114e2bb860c808b 0x129e16187b908b9) (w 0xf8a28bc4470cf9 0x1a6c17b87730632 0xc7447088c08b93 0x21f421482df05ca))) (q (q (w 0xfaa214c44706aa 0x1dfc17b85d781a2 0x17f440085c90852 0x145c367837508b2) (w 0x111c29c86d1074a 0x1b1436986cb0f26 0x21d2022c045006a 0x198429c86d1018a)) (q (w 0xfb440f83fd088e 0x1b4c01a86c5008a 0x1162758566806b 0xc3e249830f0919) (w 0x233a214c2a30521 0xd143b545c98536 0x1572009c4670026 0xbfc1f445e78a32)))) (q (q (q (w 0xc4c18c82308bd3 0x191605282668c1b 0x183a31bc0a90c6d 0x10b2369c2e105ee) (w 0x92c13243398672 0xd601a86c68ef3 0x1b3a3c9c0cf0bd1 0x1e8e22583750cfa)) (q (w 0x3343e3c19104d5 0x18041f68460903f 0xd6c40985e10bd2 0xe9c18e805b0082) (w 0x112c215842d0262 0x21a640f88ee8bd3 0x14f436180d10bd2 0x1b143d186c50da2))) (q (q (w 0x344434812a8bd3 0x112c368853d0d86 0x1b1436385e90266 0xbdc20183e88bd3) (w 0x14f436180d10f47 0x1b2c2f4877f006a 0x17a6362844b0da2 0x4c41f4805b1195)) (q (w 0x21f625482ea90d3 0x226e20183ff05d5 0x22da455c4a30915 0xbaa456c48b061a) (w 0x1da2465c40b0812 0x15523b4c3c10692 0x152c47348db893a 0x14cc2a748df892a)))))) (q (q (q (q (q (w 0x135c155856091c7 0x14cc153855e91cf 0xf8c176876491df 0x9b247cc3910836) (w 0x12041f348fb8492 0x154413583bd07cf 0xa3a1dec0c50aaa 0x1582481c2a50486)) (q (w 0x1b42485c4d70572 0x113c022490f8a7a 0x38a487c90f0d86 0xdbc2bd49138052) (w 0xadc15c88bc8af7 0x46402884e09237 0xefc1cf82e51026 0x113c1f1860f0f26))) (q (q (w 0x12cc288842301ca 0xbb431087bf0c7a 0x105c26388a109f2 0x14f436186cd0642) (w 0x158436783750da2 0x10c421b867f1236 0x466252849d092a 0xc1440087bf0731)) (q (w 0x228427c889d0c42 0x1aea1ccc3750642 0x17c420e8391089e 0x113c47c439f8bbe) (w 0x183a1dfc421083a 0x17442c783b3089e 0x17fc22c8305113e 0x1d9417683bf0be2)))) (q (q (q (w 0x4641cc84c9073e 0x1b0c24e86cf06ea 0x1afc36484950a7a 0xc8436884170d32) (w 0x1b1c2f4890f0d9a 0xdbc4704119806a 0xc1627285070916 0xd21ccc4df0ac1)) (q (w 0x16a208cc1190aaa 0x11ec13543938726 0xbb41c885d6873f 0x20043df8359083a) (w 0x14f436184590bfa 0x246c2af43b386ea 0xefe21884370cfe 0x127425286cf0766))) (q (q (w 0x1b1c1f685e90a96 0xf8e08c80350da2 0x50c24782ed1121 0xad448d86bd0312) (w 0x123c1f0826a8a23 0x158426f88bd0312 0x10c421b867f0a22 0x1984365889b07da)) (q (w 0xc12288c8e3080e 0x17f4367880109b2 0xfb428884590766 0x1b2c29e86c31136) (w 0x1b3c27287ee860b 0x5fc182836f06ea 0x1b1c2f483e3008a 0x1b4429e86c31136))))) (q (q (q (q (w 0x113c36580350232 0x466368853d0d86 0x46419080450d99 0x14f4361844f0bd2) (w 0x17fc22c41198da2 0x243436785f106ea 0x1a6a182c8a9093a 0x13ac18688ad07b6)) (q (w 0x14921d9c77308ce 0x230c18243e38756 0xecc1f683191152 0x22d2182c52706aa) (w 0x13ac25188a90026 0xd5420b83050a9a 0x22d2182c5270d8e 0xece36588a90efe))) (q (q (w 0x144618683190ee5 0x14442c7c4a30a99 0x149c18286c50766 0x2262182c0350232) (w 0x1a6435f8001093a 0x425283be8003 0xece3dc84608003 0x143c1e580010a9d)) (q (w 0x149c1f686cd0642 0x1072000c119006a 0x20043df876507a2 0xefc1ba84590bfa) (w 0xefe24e84a50d9e 0x153a2d4c1e70abd 0x149c00086c3077e 0x1b1c01a811907da)))) (q (q (q (w 0x618286cd0642 0xc1640087bf08d5 0xd408c80010fc1 0xdd4263889c8003) (w 0x12743bf86cf116a 0xfb436584950632 0x1b1c01a85270a9e 0x608c80010d8a)) (q (w 0x189c0d887b708c1 0x246c1ba88df0cfe 0xfb424e84a50d9e 0x10c4293855f0a9e) (w 0x46436380350002 0x6c61a482ea8003 0x1f821dfc24b051d 0x601a81190002))) (q (q (w 0x24201ac36f1091 0x136c2ae411980a6 0x147c42d852088d7 0x175e15082c88ba3) (w 0x1ce03981490259 0x17a627882f90915 0x15722ffc1e10391 0x23c4175460f89ae)) (q (w 0x19fe27885668c4f 0x13f234cc0010d82 0xfc1b4469b8c06 0x1b1617084448d77) (w 0xf9212ac25502c1 0x147a363c3a90196 0xc9c1b146c98a52 0xe061c0883886c7))))))) (q (q (q (q (q (q (w 0x134430686ad05d5 0x1b2e3b886068c1b 0x1a62366c4a110fd 0x600086c108a2) (w 0x22e234cc3ef08c1 0xbf424846c18322 0xee41d846cf8322 0x29c04f86248ee3)) (q (w 0xcce19981c8813f 0x1fbe24583190ef5 0x20e627882f51155 0x153a424c4490cfd) (w 0x11342b3485b894a 0x226617284e090ff 0x21c444ec60309fd 0x31c09548a186fe))) (q (q (w 0x1f0e3e182829153 0x1542455c23f04c9 0x1da42a648b98a66 0x7942ae47698ab6) (w 0xdfc34d8870917b 0x230e44e84608d37 0x23b246fc0bf025d 0x38c09781a50116)) (q (w 0x38e074841e8117 0x69600f80a302c9 0x1b2e13b86cb08c1 0x129e1fe8277094d) (w 0xb0a470c4370b91 0x201a478c29704de 0x81c0b74807870e 0x9d42bb48f9840a)))) (q (q (q (w 0x243e21b8886921b 0x246e1e183b90a3d 0xa42036c06d03fd 0x119c48d491d8386) (w 0x11ec28281fe923f 0x24861dc83ac8a0b 0x20ce0ff88330401 0x7fa491c2b70abd)) (q (w 0x10c422e49258446 0x24a61dc8852924f 0x24ae22e87c10839 0x13142608347066d) (w 0x200e401835a925b 0x104620882e10825 0x27608b809d0235 0x247c456831905d5))) (q (q (w 0xa3208dc46709d6 0x10aa209c291014a 0x6040f9492f8efe 0x7ca499c7cf1263) (w 0xc3449745a78b4e 0xb1249ac3eb07ca 0x1dc41f447a18f42 0x24e60508168926f)) (q (w 0x1ffa1b5c7a506d5 0x63413547a58192 0x24ee0a1866c8fff 0xbec23283b907d1) (w 0x15ae07f856a85f7 0x1a32410c4f11041 0x17fc25f493d887e 0x32409545ff898a))))) (q (q (q (q (w 0x250618c8490927f 0x32633580c90c69 0x4b24a1c2f90925 0xd34222494581fe) (w 0x25262af855d128f 0x7b24a5c8190e9d 0x11cc2f4494d8f9e 0xdac312494f88e2)) (q (w 0x7b21b5c2f910aa 0x74249459f8b3e 0xbdc1f448558036 0x254e14a883092a3) (w 0x255607a843f0859 0x255e06680c70f65 0x18141d783bb0859 0x25664ab81308c0b))) (q (q (w 0x7b413f81811155 0x99406689389157 0x5fc249495b84d6 0xbac1d0892e92bb) (w 0x258624e848c92bf 0x250627882f51281 0x21ca4b1c1e90015 0x12a428349658a4e)) (q (w 0x13041a384c48a0f 0x259e1bc84fe868f 0x1bb24b4c37506b5 0x13e427d8375041a) (w 0x195c10f86fa92d7 0x2c00385d8843f 0x84c267496d8e96 0x1c34e496f8432)))) (q (q (q (w 0x4ba4b8c6e10016 0x23a24b9c0bd00f6 0x23a60fe81fb007a 0x15824b8c00d12e1) (w 0x3f414849758862 0x14da4bcc1bb12ef 0x15844bdc55d078a 0x2c006869e92fb)) (q (w 0x1a7a4bfc6f5000e 0x1a7a4c0c07500f6 0xa3a4c1c0f901fa 0xc024c2c29303ba) (w 0x119c2494987861e 0x262e233848c9313 0xaac26b897b11cd 0x25ee0a688ea91cf))) (q (q (w 0x156a425c84b0a6d 0x29413645a98b52 0x11d4222855a931b 0x263e23b82e705d2) (w 0x26460da883f0521 0x264e1bb837f0e31 0x1b7c07e80f90d55 0x1a5c1fe865a932b)) (q (w 0x1cdc1fe866c932f 0x266e27985669333 0x25d240dc4e51035 0x20041ad4975898e) (w 0x267e2688508933b 0x24fa4d0c32106b1 0x3e449f49a381de 0x8c49b493f889e)))))) (q (q (q (q (q (w 0x3443f6493790ae 0x19c03587ec934b 0x13ac24849a781a2 0x26ae04081309353) (w 0x6ec14849ad9272 0x4b401f8290935f 0x149c2ae49b181fa 0x26d614f82ca9367)) (q (w 0x1e0a4dbc34d09c1 0x11cc45b478389de 0x26dc2af49b985c6 0x14041c549b78aba) (w 0x7fa1c5c34b062a 0x1594280c019003e 0x26ee13582651272 0xe320d8c3c50361))) (q (q (w 0x7940fd43c585ca 0x117a4dec56503c2 0xac06f49bf86ea 0x37e15182c88057) (w 0x23de26888f70c45 0x1112422c4e51089 0x6c42b049c18692 0x139428441b18aba)) (q (w 0x139428649c3893a 0x271e268855c938b 0xbaa4e4c3210841 0x5b412049cb8712) (w 0x15cc2cc85ab0306 0x9fc14180110132 0x1ddc2d781ed03e2 0x5b60d782c10b76)))) (q (q (q (w 0x16bc0f880330505 0x5b42dd80338eee 0xca0b6c1af0582 0x6bc25a4033835e) (w 0xb06252848c8483 0x9aa25ac4471269 0xd9a2d5c0210046 0x14321b2c3650aca)) (q (w 0xae42b1436789ce 0xc542564563920e 0xfbc1f9866e939b 0x19ec1f8874087e7) (w 0xff433543f387e6 0x263445449cf8e42 0x2a4128498d818e 0x1cb24e8c25b0a36))) (q (q (w 0x9924e7c3f3139e 0x13cc40749d384b6 0x1cec1f88674901f 0x19e41f8873e93ab) (w 0x84c15982c893af 0x276e01f81fa93b3 0x9ac13280a104a1 0x277e277856693bb)) (q (w 0x7fa3cec1c50f39 0x3e43f649db93b6 0x2786068879901fa 0x278e1f68555139d) (w 0xba4239840f0a99 0x24e24f2c2e308ee 0x279e14782910382 0x1eee14d813d0f75))))) (q (q (q (q (w 0xd4402a82bb0ac1 0xb7c172840e80ab 0xf761ee892886a3 0x1fc23aec4470eb9) (w 0x139444a47f189de 0x24a60688956912b 0x25523ccc44f0f31 0x139436649558896)) (q (w 0x231e22688c68d9b 0xd8a21dc52d0875 0x1144039436389da 0x13b622787a480e7) (w 0xbea267c00d099d 0x2f44bd42fb889a 0x255e271899e8f4b 0x25624a1c4f11285))) (q (q (w 0x5e447349598f32 0x1e76277879c91cf 0xdaa282c4e50a09 0x5ec2b1436b889a) (w 0xef61ff83bc8ac7 0x21a202ac05700a9 0x13c41b54057889e 0xffe22789e086d7)) (q (w 0x129a009c4eb0025 0xd3c02a44a78286 0xd3e0f084e080ab 0xb2a270c6e112e1) (w 0xd2c1c648698562 0x11721a5c50d0a12 0xac4164438d8f6e 0x19041bb868692e3)))) (q (q (q (w 0xd0e1a1833692f7 0x1daa4cfc44b0acd 0x27a617389e188ea 0x9aa4f5c25904cd) (w 0x149c2a749ed8032 0x27c607788a893df 0x27ce063824d04d9 0x1ab420749f59302)) (q (w 0x27e609b868293ef 0x12b6246830f0959 0x27ee06386451151 0x19424fec2b30d4d) (w 0x1dfc19649ff886e 0x11c0e4432d92be 0x7224afc4c1097e 0x1fec04d804703b6))) (q (q (w 0x224e0a588928393 0x1482229c4530935 0x67c4ee449b890a 0x256c0c581648a43) (w 0x194c1bc87128317 0x153c12d82669403 0x28160c682649407 0x343154a07848e)) (q (w 0x28263a780070016 0x19124c3c9870925 0x14f43904645818e 0x12e2506c73f1417) (w 0xc6c0174a0f8642 0x205c318828e8637 0x99a318c29f02f2 0x12f42844817818a))))))))) (q (q (q (q (q (q (q (q (w 0x142c29689c08a13 0x284626d85609383 0x284e26d884b08d5 0x1c005800d02d5) (w 0x90c2674a1588e2 0x28660068164942f 0x1c6a50dc2130bad 0x108250ec65706f2)) (q (w 0x8641644a1f863a 0x288e1d2851e9443 0x130a512c22303f9 0x7c1334a2789d6) (w 0x216200fc24b0ef2 0x21661f283eb061a 0xa840de878511cd 0x25f444c853691cf))) (q (q (w 0xf042a84537936e 0x6c4f648998a62 0xc54189855493db 0x14dc0f2897c862b) (w 0x28ae0d384ac9453 0x285a516c0cb04cd 0x28be133826b0312 0x1ffa518c189130d)) (q (w 0xa9c1474a3381a2 0xf2c06780c8946b 0x31c06686348193 0x2c0068634946f) (w 0x28e633980070ce6 0x3400580070c59 0x614135462d8e86 0x3400381669477)))) (q (q (q (w 0x2c00386a2947b 0xbaa51fc715001a 0x200c22d48999132 0x153a22dc05f0642) (w 0x140e164855d0a06 0x1c0b2c16504c9 0x133c00688038016 0x140c23b85331483)) (q (w 0x140e16482271146 0x228e2a0894b1481 0x290e28182b10566 0x12ac2a785570d99) (w 0x20f2255ca430a06 0x10dc22d4503835e 0x1b7c36e86470db2 0x1cba22dc6e30d02))) (q (q (w 0x1572366c7130642 0x17c38d483d8546 0x3400386aa9487 0x4dc31f4a458016) (w 0x1ce45224a478276 0x29263f381f0948b 0xd6a525c00d12d9 0x116a3dec1f10f7a)) (q (w 0x191c09d86d906ee 0xe141b3445b8d02 0x111c1d2893486cf 0x29360a882cc926b) (w 0x194a527c20d0589 0x11cc2a64a5180be 0xdc4b14a5388ee 0x1d8c37c4037807e))))) (q (q (q (q (w 0x92c291476390a2 0x28960388a2492c7 0x108252ac2250599 0x6344de47c38f86) (w 0xa5c138816c937b 0x273c36542718a72 0x1b2e33587210e5a 0x4b452bc0f10f65)) (q (w 0x85410d86a694b3 0x644061826a94b7 0x297628789dc8187 0x28aa52fc19d08a5) (w 0x60a515c7a7031a 0x60e0f681f10022 0xdf427c830708c1 0x74e0e9876089f3))) (q (q (w 0x1e1c14c82971219 0xbaa486c20d058a 0x3bc3ee4a61861e 0x15c42ca81828fbb) (w 0x186c0e981828b2b 0xd042e785cd0b36 0x117c24c849707ea 0x1edc27f84fd08c2)) (q (w 0x74e2de85bf103a 0x1cb429c84670e55 0x13fc2a18460892f 0x16f42df881d0f6e) (w 0x1f603e88328933 0x69230dc0f10cbd 0x12742a741a58662 0xb060c382c094c7)))) (q (q (q (w 0x299635384ef08ce 0x299e10e82170d4d 0x49a534c21112cd 0xeb2535c0b901de) (w 0x22121d6c5250c86 0x55416742af855e 0x86410986a682ab 0x1a9a0aac155055e)) (q (w 0x255a109c2b70572 0x246448342af8942 0x117a321c4db0ac2 0x20743db84fd12ea) (w 0x173a4bac5bd0b7e 0x12744f743f587ea 0x29be21b80e294db 0x27ba538c5330d4d))) (q (q (w 0x2e43da4a73894a 0x1c823dac12b025a 0x25cc52c4a75828a 0x2dc0934a7794d6) (w 0x1d407787b294f3 0x51c4b98a770f6a 0x25ce21b87ba8f6b 0x157a53bc13d0e41)) (q (w 0xdd43874a7b8a4e 0x29fe0a782ce94fb 0x1cc3d280ef14ad 0x514344866b0c9e) (w 0x295e228813d0286 0xe0253cc05b14f1 0xe3430a4a818a62 0x1c9c33582410286)))))) (q (q (q (q (q (w 0x118c23383ed1196 0x10fc25185d10a9a 0x10c422089070886 0x149c4d98a7b098e) (w 0x27f21c6c7210e4a 0x14b42af454d8562 0x1344271850a93fb 0x119c2968a609507)) (q (w 0xc843e14a6189d6 0x223403587b2950b 0x119c4c34a87824e 0xb7616e85909513) (w 0x2a2e0ed81e50985 0x142c28684dd10f9 0x21f61c389ca89bb 0x9fa4e5c93104d5))) (q (q (w 0x8a43534a8d835e 0x20c402f864f045e 0x26412a4a8f8406 0x62a12ac28304fe) (w 0x140449c4a9181e2 0x6343ff826513b6 0x29ac54881269527 0x1caa548c0bf00e2)) (q (w 0xeec4294a958a72 0x14bc2918267084a 0x276c4dd4425848e 0x281c5338a9290a7) (w 0x26ee394872d152a 0x238a54bc9190361 0x2a4c3948a67100a 0x125c51549bb9376)))) (q (q (q (w 0x299e27b86c31526 0xb1c2a285471141 0x296c327837f0932 0x80c515817f140e) (w 0x299c39684f71526 0x1b0c4dd87210dde 0x1e741b083368933 0x78c41f8427068a)) (q (w 0x6e426189b3116a 0xc6448341b989ae 0xd863f089ef14f6 0x159c50381b914c9) (w 0x157c26a88988373 0x14cc12c84a30aba 0x28140dc89dd11c6 0x8ea0dcc725031a))) (q (q (w 0x2284327442787da 0x27bc52d83ed092a 0x1e761018a070fc2 0x5e42998259136d) (w 0x2a4c132879d13ba 0x13dc24c81b9031a 0x6e639086c31376 0x126635381e31425)) (q (w 0x10823cec46707f1 0x16bc3df82831176 0x1a2414d82c50b76 0x1dfc483871f10da) (w 0x211241fc4310e4a 0x1e7454a48998712 0x1a9c0ee81b09177 0x1fec54182af1232))))) (q (q (q (q (w 0x26ee26887250392 0x26ec24c81eb0a42 0x11ec4ee449983d6 0x1a9c0d881dd1076) (w 0x2a0c4ab82af1232 0x134445d89bb0932 0x6e439681eb0e4a 0x1fec199809a855f)) (q (w 0x13ec1ba84c70e1e 0x16f43bb881d03a6 0x7ac39187010b76 0x135453041d3895e) (w 0x1a2448385610abe 0x74c16282950536 0x624246830f092a 0x83436d87250d4e))) (q (q (w 0xfd20e9c79d08ce 0x1174486837b06fa 0x10c43db85bb0a92 0x7b42b085a50eee) (w 0x1fec0c081ad03ba 0x74c0b984d7095a 0x1a94391870108ce 0x1ca4106872d0db6)) (q (w 0x1bbc39082af152a 0x4ba0e9c72d0372 0x1c3c22880bf028e 0xc92157c05b00be) (w 0x165c19e83570b86 0x60c23088e10972 0x1ddc31e80330f6e 0x16ec2df82750a8e)))) (q (q (q (w 0xb14418816d0d12 0x1a9438082950426 0x1172199c6db035e 0x17043db82c70a8e) (w 0x10c412086170c2a 0xccc2ae855f098e 0x5d429783f908c6 0x902199c50f0db6)) (q (w 0x18f43db8461006a 0x5b42dd85bf0a8e 0xcfc2374035858a 0x184419ec2410972) (w 0x18742cb81830b42 0xd414c85770b16 0x12840c4848d08c6 0x9c419986a70326))) (q (q (w 0x1c8435287230e02 0x13dc36d81af0e5a 0x16bc12a40358a1e 0xb140b685bb04ea) (w 0xc843de4271835e 0x193c365870f055e 0x1c7c114836f0706 0x241c21f8643108a)) (q (w 0xa5414d85610d12 0xd40e784db04e2 0x1c9439187010a1e 0x1b6c0d7872d0d4a) (w 0x58201ac72d152a 0x39e13f828301ce 0x39c2d987d30679 0x15dc23186890c3a))))))) (q (q (q (q (q (q (w 0x1c8c12983f9056e 0x143c36d81af0d4a 0xc0401381aa81cf 0x14341b3849110f6) (w 0x1432013c4a10312 0x21820b0c49f0712 0x148c2ae855f09b2 0x1a9c123852f01ce)) (q (w 0x58427b8725004e 0x157c26c888a81cf 0xa6c34489070ac2 0x2a12129c725052a) (w 0x156c38f886d0862 0x1c3c175852d0876 0x6c41c283870572 0x94c07384db0a16))) (q (q (w 0x58436d81af0e4a 0x81c102864f152a 0x1cb401a82030416 0x151427d40358e4e) (w 0x2074138816d0996 0x83416285bd0a72 0x151c493856081cf 0x16ec12082c7098e)) (q (w 0x16943bb86110f6e 0x165c0b181830b42 0x6bc2bb858b0c16 0xc741b2416d8a1e) (w 0x118c48384b905ea 0x60426384ad0ac2 0x7b4104870f00b6 0x20741b783750f2a)))) (q (q (q (w 0x16f44ba87770c7a 0x64c13a82c70b76 0x8340d7872502da 0x1a2414b8299052a) (w 0x1cb439480e70536 0x1c0439186a50db6 0x74c3938035152a 0x6e439086ef0e5a)) (q (w 0x15543be84c2806b 0x1c3c14a8a8f035a 0x6c20b6c7250702 0x1da4298816d062a) (w 0x1c94268823112ae 0x172a0b6c49d11c6 0x12342ba817f0a1e 0x9fc0c080110132))) (q (q (w 0x16bc01981ed0506 0xb1441885bb0eee 0x9c3534193835e 0x82c4e1864f09b6) (w 0x1a9438081930406 0x127447185410db6 0x2a042b140278e4e 0x136c44a8917116e)) (q (w 0x5fc458848b0d4e 0xa5414d8689071a 0x1274471816d004e 0x22d2013c6db0e4a) (w 0x1dd427d8431098e 0x1f844f783ed092a 0xa5416285bd103a 0xd4c193870e82db))))) (q (q (q (q (w 0xbac1b7837500aa 0x1ab42ac830d08c2 0x22bc2a7849107da 0x8d40ba84a50312) (w 0x1edc0f587250472 0x83414a82c50b7e 0x1c840dc80270e52 0x193a02ac0350dde)) (q (w 0xc44438840f0052 0x12440d583ed0d5a 0x1c842528189115e 0x128c41f855a8357) (w 0x6ac35388e30a66 0xb142df87b700aa 0x9c394820d052a 0xd436d86ef0372))) (q (q (w 0x155c43284fa80ab 0x16f440e8055098e 0x1ca41068295058a 0x1bbc0dc8035004e) (w 0x1b6c4cf886c80ab 0x29bc4cf871e8357 0x1a240d582810a2a 0x5b439580550572)) (q (w 0xb142dd85af0f7e 0x83439086db052a 0x1bbc01a80270e52 0xfb445740558372) (w 0x14cc21886a708ba 0x103a0b6c55d0ac2 0x14c446581891282 0x238c2a785550d4e)))) (q (q (q (w 0x131c26a84fb092a 0x1edc1ba870f02da 0x16f42df8975103a 0x12420b6c7210e4a) (w 0x62445781ab861a 0x14cc41f86a70946 0x6c636d855d0ac2 0x232c0c481ab081d)) (q (w 0x153c2aa86a70a62 0x21320d5c72511c6 0x6ac25182eb120e 0xa6c34481b109aa) (w 0x1b6c392816d058a 0x834452877482db 0x287c26141ab8946 0x1efc0f681ad04fa))) (q (q (w 0x181c2fe81810f9e 0xfb4186845d0922 0x1a2421f871f0aaa 0x20fc25181ab0536) (w 0x5b426b85610862 0x83439086db00aa 0x1bbc01a80270e52 0x3a419240558372)) (q (w 0x12e426483750d12 0x144c27d84ff0426 0x64c2e38495094a 0x2642b9856f0bb6) (w 0x7b4141827f0022 0x16bc31e8033103a 0x20c42dd85bd0eee 0x1a943808295058a)))))) (q (q (q (q (q (w 0x1c9c0d7820d0a82 0x16bc455416d8db6 0x83416285bb0eee 0x1b6c39381ab835e) (w 0x1a9c29989b68363 0x1a241c6817f1162 0x1ca40b681b10536 0x6c636d8721004e)) (q (w 0xdfc2b7858100c9 0x13fc008809906ea 0x20740f6828304fe 0x12543bb85af0066) (w 0x20c40c985bb0b7a 0xce0d7820d058a 0x54c194809d0f65 0x164327836f06a6))) (q (q (w 0xbac4388461120e 0xfb418688ad081e 0x1edc2a785550a62 0x6040c881ed0b4a) (w 0x1c84392848d0916 0x1660138729041a 0x1c9402c84a31211 0x13ec27c8a5e80b3)) (q (w 0x1edc2dd8621058e 0x27720c9c5a50eee 0x64c0e9c1ed0302 0x5fc02c84c70327) (w 0xa6c14b8689071a 0x6c40bc81cf0066 0x15439381af02da 0x15040138729041a)))) (q (q (q (w 0x1c8c38081b9006a 0x1bbc39086db0d4a 0x2b40878a86804f 0x2fc109802901ba) (w 0xce24b895e8053 0xfe408d89130d4d 0x135429c84970e56 0xce39687250066)) (q (w 0x242c2ae80131095 0x112c019817909ae 0x2a4401480bf0ace 0x39442e82848067) (w 0x16c0c08127006b 0x1560d7879503da 0x4bc3d2803d0f65 0x16605f89f10f62))) (q (q (w 0x15208dc8991211 0x240202ac7cf0afa 0x175448387290606 0x131c30485610236) (w 0x12e425b853902c6 0x5b639285e50c2e 0x136448388e505d5 0xa0c08d816101ca)) (q (w 0x80c10682bf0e52 0xc840b6857d00aa 0x1cb40198727035e 0xa405f86db0e4a) (w 0x295c3878a910d86 0x193c02c844b0e3e 0x1a240a1866b028a 0xce3908133027a))))) (q (q (q (q (w 0x5b6251840b0aa9 0x241c4858a710abd 0x6c6392818902da 0x25ac10680550c51) (w 0x158424a8805098e 0x5fc0b68907116e 0xd8413581b10e4e 0xa454886c30066)) (q (w 0x19ac3278a57017e 0x4f40a181450d12 0x1b6c39280270266 0x1b0a013c6ef0e42) (w 0x39c394402989e6 0x1c8c380802909ca 0xce39686db0d4a 0x19ac327815300b1))) (q (q (w 0xb1c3ca827700be 0x15244ba87770db6 0x1ca4387820d06ea 0x1a2401484e509e2) (w 0x1cb401982950536 0x13ac39385650db6 0x13cc01340298e42 0x13241da85c48067)) (q (w 0x26fc2308099060e 0x9fc14184ff09fa 0x18c2d7881d0f6e 0x16ec2de85bf00c2) (w 0x8341ba82c51062 0x139427887290e1e 0x1a943918701052a 0x1b6c01986c3035e)))) (q (q (q (w 0x1c8401384eb0e4e 0x14cc0c940618dde 0x15042b0855f098e 0x1f3c0e94099841a) (w 0x26fc251860711c6 0xd8404c8431120e 0xa6414d82970d12 0x8341ba8975058a)) (q (w 0x139427887290e1e 0xcc36181af00c2 0x1c8c27587270052 0x1c8436d86a50e4a) (w 0x193a014c0270dde 0x514344866b00b2 0xa4099813d0286 0x1bbc39080270aca))) (q (q (w 0xa612683e2804f 0x2772019c3211085 0x8ac2a64059830a 0x18601382cb059e) (w 0x1d6a04cc05f03e1 0x1c72073c53b0a7a 0x117422f83ef06ee 0x64e250836682a7)) (q (w 0x6c60f381e10521 0x270a0dcc07909e9 0x1cfa0e9c1e703c6 0x1952102c24b0a7a) (w 0x81e4c9864d06ea 0x8262eb81db10cd 0x103a109c4a50921 0x15442a783c10632)))))))) (q (q (q (q (q (q (q (w 0x86c0c281fe8457 0x9060058a3c8463 0x94e53d89471365 0x241c17584d90ac1) (w 0xe543d686fa84e3 0x15e427d42758722 0x1d642688754850b 0xabe12580e6852f)) (q (w 0x292a15fc53b0e6d 0x90426042f58e96 0x181a188c565142a 0x2a5c26e4315929a) (w 0xa4423581db0a62 0xc962b282ab0362 0x229a193c53d0e35 0x109c2304329841a))) (q (q (w 0x16fc40e87b709fe 0x8341ba82c50b7a 0x1d8c18a84608667 0xfb4205834b040e) (w 0x15940cf81a30aaa 0x117a19ec1810002 0xc941038763062a 0x285c0d885610862)) (q (w 0x414881ad067a 0x19220d8c1811032 0x7cc18ac6ed00be 0x181c2e087cf058a) (w 0xd2c103876308c2 0x68c2aa83ed0816 0xa5415584cf033e 0x206400085650362)))) (q (q (q (w 0x9ac10281810486 0x484091814d04ce 0x99a0d8c4510266 0x14e439f4205855e) (w 0x48c10242af8e82 0x14ec38e41b18362 0xca430189be840b 0xcf63dc8786864b)) (q (w 0x8ec534434b937e 0x8ee11d84fa86a7 0xd5e228844f0e1d 0x10c422f43658362) (w 0x10dc0c087e886fb 0x48c38f838384d6 0x82c0a386890896 0x1bbc327837700be))) (q (q (w 0xf9a1c6c1330e42 0x92c13583bd0762 0x205c20380c50f56 0x41b2838d088e) (w 0xd960a680bb0362 0x181c1c6c93304d5 0x82c22581230f2e 0x1c84327837700be)) (q (w 0x1c3c1b2872d0dde 0x5340d8800108a2 0x92c13341b1889e 0x1a1c4b9871086cb) (w 0x10241cf85d0876b 0x149c3f089ef01b6 0x9c224853d0dce 0x1a041c186dc81b7))))) (q (q (q (q (w 0x4cc0a3844b0246 0x1b641c1c37700be 0x4323820b01b6 0x195a06dc14d0362) (w 0x29b432b43e38a7a 0x20641b043f58a7a 0x102e29e869487f3 0x2282213ca6d1021)) (q (w 0x27bc1f6843b892a 0xae4508446f8fc2 0x1904237840a892f 0x1a4a237c3330536) (w 0xed4237873312e6 0x14f421343b5840e 0x1c440748686884f 0x1904074865088df))) (q (q (w 0x7cc140846f00be 0xb142dd87770b5e 0xfd2213c3b5084e 0x8fc213884f0416) (w 0x48c13582670302 0x114409981470896 0x6c4000802701b6 0x16c414040db829a)) (q (w 0x82c02f83f583e6 0xa6c0748181047e 0x1cbc13582670ca6 0x48c0a687130d1a) (w 0x1b7c22881470896 0x36e0d8800101b6 0x238224cc18913b9 0x14ec32c449f87de)))) (q (q (q (w 0x193410588e0896f 0x112c0a686870e22 0x1c7436c83ef028e 0x191c10583828987) (w 0x19421c1c4c3029a 0x127e32c8641093e 0x132639b89730d2d 0x112c24f83770a76)) (q (w 0x11441c184c3028e 0x6c4000802701b6 0x53425b4383829a 0x9c00083830416) (w 0x36c3c780db0362 0xd741e88a6e81b7 0x117c2fe88010f7e 0x192421b837700be))) (q (q (w 0x53437686830de2 0x4cc22881470896 0x1b5437980270002 0xc4206dc1b101b6) (w 0x242c47b88b50932 0x27441f341b189a2 0x205c3d5855104d6 0x36a1c1c407018a)) (q (w 0x6243bc40db889e 0x127e25b864e87cf 0x149c3f0892112c5 0x1f8420482528987) (w 0x1cd421b869484a7 0x39c54a872c8997 0x1376029811681cf 0x13d60cf81a70921)))))) (q (q (q (q (q (w 0x13e60058a171469 0xaa154c2a9135d 0x27422189071196 0x14c15c817b015a) (w 0x14e15c84dc8057 0x232c17584a90aa9 0x14c40b682ea813b 0x12a640c88cb0aa2)) (q (w 0xe6615c84430731 0x15543f081a313b9 0x13ee539849889bb 0x452289c4cf1005) (w 0x59208ac0af056e 0x20dc3aa416582d2 0x148629c871a8a2b 0x14ce26b82b91365))) (q (q (w 0x201a2abc247102d 0x8bc0c9456f8aca 0x15942338a308327 0x16062b2892c8aeb) (w 0x168609e81450c81 0x28bc061897902e1 0x5c640c80bb017e 0x3e41d6819102d5)) (q (w 0x92c417828f0fca 0x2fc0b880e70896 0x1b9c1fc825282e3 0x112c01387db0a7a) (w 0xe4c20f417182e2 0x113c0b842538842 0x15441e480e082e3 0x160204ec8cb013a)))) (q (q (q (w 0x1144120800b142a 0x3430f43938896 0x1a221e4c00b000e 0x263c51743f98816) (w 0xab4155844b017e 0x3c4446440b82e2 0x51434086470b63 0x74c3728333027a)) (q (w 0x1a744f58189099e 0x2354061826b04ce 0x1f6c36c853d0dce 0x113c22880bf004e) (w 0x5c414a840b0dc2 0x342fd41718002 0x1a1a205c00b000e 0x7744af45c3827a))) (q (q (w 0x147a0eec5650982 0x1f8446a839f1242 0xe7e05f852713de 0x12a2260c44b0eae) (w 0x14f426089c309b2 0x171e07486968b8b 0x175621884410f86 0x2c411f83a30155)) (q (w 0x1a5c13f806b0c56 0x3a42be8127111a 0xcc281861701ca 0x14b42ea855b098e) (w 0x114438e8321035e 0x157c22086968157 0x188a058c2950536 0x2ac3aa82970026))))) (q (q (q (q (w 0xbac29680b10e6e 0x196405f81610ade 0x171440480e70eb2 0x14ec2b284510896) (w 0x2ae105820d0406 0x127446d886f0915 0x11442b2817f103e 0x36c05580008163)) (q (w 0x2ae0b8827b004e 0x195a058ca6d0161 0x17140e48895070e 0x27426884f70a7a) (w 0x72605f88190162 0x51421389070361 0x27416f81c90106 0x99c0c0823f0162))) (q (q (w 0x9ec05f881904d6 0x13fa04ec44b08a2 0x122c02a84950c52 0x1562b2817f0ea6) (w 0xc4409e802b07f1 0xa544f5833304a2 0x12a426a82671032 0xfe2015c26b0312)) (q (w 0x158421889070f76 0x9ec25484d50056 0x1541ba816d1032 0x207c0b683750602) (w 0x2fc228871b0cae 0x248423d851e8057 0x149c46a89ef0fc2 0x2b412840558896)))) (q (q (q (w 0xb41da80dd015e 0x5b40c48083028a 0x99c02a881f0056 0x27426080bf04d6) (w 0x112c228853d04f6 0x102423d85d08057 0x252016c5510a9e 0x16c411484c906de)) (q (w 0x54a027c067009e 0x169408b87b70862 0x7cc02880f10572 0x5141bb805f0992) (w 0x18ac289804f0cb2 0x23540c08189048e 0x112c13582670186 0x13e05f84510e3a))) (q (q (w 0x15621884c70649 0x49c08b8145006e 0x3c415c86590472 0x18ac28985b100a2) (w 0x30c46a8189048e 0x114438e826b04ce 0xdd42648759017e 0x2024225804f0eb2)) (q (w 0x14ec228871d01ce 0x9ec01380ab0056 0x113c06d800102e2 0xde07685728057) (w 0x1e3c29e839f0e7d 0xac22787210896 0x131c2f3828c8057 0x5fc25c84b3035a))))))) (q (q (q (q (q (q (w 0x3ac01b404f88c6 0x142c1148648806f 0x1462b2836f06ee 0x1fda04ec5190a9d) (w 0xe6405a40ab8056 0x22e40708a2f0176 0x101c062838305d6 0x2ac056c16d077a)) (q (w 0x2ae06d802b0dea 0x9ac05585270059 0x1bd406d80ad017e 0x1a0a016c44b0056) (w 0x14ec37740ab886e 0xac01686fd015b 0x1be426d80508057 0x113c015402d86ea))) (q (q (w 0x6bc07482828057 0x146270862d0792 0x902057c4450ac1 0x8b426740b183b6) (w 0x2d615187d90a6e 0x36e267800d0759 0x14614a82b300a1 0x37615982b11429)) (q (w 0x38637481af0ea9 0x54e15982b11411 0x5c60bc82b1136d 0x36a0d8c4cf0759) (w 0x1d4206dc44b089e 0x36a0e4c6e5035e 0x2fc13340db942a 0x9fe13f823f052f)))) (q (q (q (w 0x604180c0bf04d5 0x9fc2d985a303da 0x21a431684e1035e 0x80c16582b3052a) (w 0x67c180427f859e 0x9fe167827f0603 0x39c29784250abd 0xcce4048a408623)) (q (w 0x53c13f43118622 0x8da13fc02b0002 0x15821c1c17502f2 0x67c135437d86fa) (w 0x2fc16788ed073f 0x53c16543a3829e 0x9fe13f802b0546 0xe4c50a847503b9))) (q (q (w 0xe4c50a89e883bb 0x15940a7844b136a 0xe4c15082ca8727 0x56444b4393829e) (w 0xed6524846082b3 0x99c0f1825903b9 0x53c05f82cf0596 0x9fc1c9802b04fe)) (q (w 0x8b41d141dd8056 0xac0ee815914fe 0x5661508a548057 0x77615982b11481) (w 0xb22015c4510055 0x50c37c422d844e 0x8ac53d427f8cee 0xadc4bf43938a4e))))) (q (q (q (q (w 0x19ac29e86788747 0x3450a81b0877b 0x2c00386a88363 0x14ec33d43c9801a) (w 0x772212c66b07f3 0x14ec2a64427922a 0x1d1c205415382a6 0x19a41fe871c8817)) (q (w 0x1c7429d870e88f7 0x55e0ab8a548953 0x16da1e4c7310791 0xe640ab84db044e) (w 0x1ba20abc2b50aca 0x81c1be439987fa 0xad40ab837d83ca 0x19641fe863e82af))) (q (q (w 0x117422f847b06ee 0x132629d864e8983 0x89c50989c10ac1 0xacc2b284db08d6) (w 0x11ae15f871e844f 0x272a281c2251499 0xb2c16481230406 0x144e30387cf0566)) (q (w 0x36c006853d12d9 0xf8a006c44f0d4e 0x17c32784b70726 0x3415985130a06) (w 0x7ac0158893131e 0xb32006c44f0896 0x140c228814b02ae 0x81c23041578566)))) (q (q (q (w 0xb22113c9cf044e 0x55c11384ab06fa 0x113c22582b30a06 0x36c073415788a2) (w 0x10c420587cb0956 0xfc4230845d06ea 0x340ab8a390d4e 0x3622781eb0056)) (q (w 0xacc1028393064d 0xac0068a3f0e1e 0x36228844f03d6 0x5441c184ab0621) (w 0x5e415882c90596 0x3622781eb001a 0xb2c1648123073d 0x1b6c436828082af))) (q (q (w 0xa0429d85c6840b 0x116a113c6070afa 0x1144227844b0aea 0xc4411382be8623) (w 0x9944ee823f040a 0x48c06682cf033e 0x5dc0ba844b084e 0x55c15182951126)) (q (w 0x181c2be844f001a 0x89e0a88896840b 0x12a2102c00d040a 0x25ea15fc451089e) (w 0x1304230837713fe 0x224c22582bf040a 0xac228800d044e 0xa8c0ba84fb03d6)))))) (q (q (q (q (w 0x273a102c00d02ae 0xa8c10283ed09ba 0x113c006817502ae 0x193a006c1eb0056) (w 0x1902102c66b0282 0xafe523865b0282 0x772188c2b30a05 0x112c44982cb131e)) (q (w 0xafa0eec00d0266 0x340ee8893044e 0xe8a006c1eb0056 0x8fc13a41dd8572) (w 0x1fdc1c98790844f 0x1bf213ac44f0dde 0x14ec20f8281044e 0x10dc074857d0f7e))) (q (q (w 0x1a0c36a86070bfa 0xb415c82ab08c2 0x23443fb402d852a 0x1b5421b80e9110e) (w 0xa9c12c825f0d06 0x1bbc016897f056e 0x4dc0ee8682805b 0x11443768275005a)) (q (w 0x19941f8844b0de2 0x3437781eb0056 0x130c27d402d889e 0x1fdc46a853b0dfa) (w 0x5d422786ef0896 0x198a006c00d005a 0xdd43b6402d8732 0x77622e845f08f6)))) (q (q (w 0x89e388805f0ca1 0x1944113820f03e5 0x4dc34342278e66 0x1e3439442758cd2) (w 0x19dc09b8692864f 0xe4e079890286fb 0x44408b83c70165 0xe6629a840e8167)) (w 0x3741d1c4cf0ff1 0x149c53d85a90562 0x78f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,122602056581167),(7,657604719695413264),(9,8966180598542350631118),(15,16308985991),(19,117660630597718),(20,133605831172243),(21,14966702233),(22,9150422813660022513722),(25,109411771653779054783848495),(26,11585302961049959882794),(27,122407096840672632358789126),(34,1925342),(39,109416420773770918437412938),(40,427433537396442710515633933063849260048431),(41,8117346603139205382289),(42,586850375942205011821372760096),(43,100953275899619970961244239),(44,1089973376486072489),(48,963872585577275478),(54,8781442908838572466311),(57,113809990828177),(62,589330188498078278923557355655),(63,114363102478511),(69,4868328015542959110224625135722646),(76,11142189231282564972561),(77,133606502392010),(78,1121529913449144499),(79,118211392790675),(85,7084252339178893434944),(86,117660630065216),(87,8707845104071599423644),(88,1026919682966642856),(89,465519862336850895076083253388),(90,5030636815413910122132326481010860),(93,12550611091),(97,1253511),(100,968357492902936600),(109,8966144563145510060200),(110,124807523311784),(111,12953542832),(112,9150639005135377129515),(113,12765561280206010277917),(115,16644980950),(138,8117382631936224346265),(140,53199119357155448965939336),(141,8892393618397006635153),(169,1117010368285614248),(170,7896075754493575372886),(171,122608500048041),(172,869297544030847121),(176,1085498365570318481),(177,23757471843),(178,9799024774),(179,94018043199622),(180,98416089710726),(181,124804368777350),(182,16711753881),(183,14905419600110310195234),(184,1099010266178789557),(191,16242262243),(193,11143157505202449629224),(197,11745247370),(201,132505044066449),(208,109962371203209),(210,8080624277619236724887),(213,34156102300112013117218848),(216,73450656238788712510881960),(217,10994736881380184383498),(220,932341341543014539),(228,8855491099955487432747),(229,1053937981860438154),(230,1053944578930204810),(233,136905372442797),(238,871584749913088801011032358944),(258,7895891089862395871265),(259,1080977169931051089),(260,106115422855322),(265,1121527162387898534),(271,8929021365024385925136),(275,747788327321254800621033611302),(277,1121530462466654360),(278,132504104698029),(280,1071952929924194446),(284,1080969475564880016),(285,13577925153312285229104),(288,1026919682631098536),(295,1094477525801844870),(296,1089973376486105234),(297,57491443542417847953778846112267059206),(298,6368958896100940945220405467365416),(312,8892357580804700209309),(314,7600761203479598972961),(319,8855301930079440609313),(322,1445717610041507888),(331,1458329),(340,842268248611438731),(343,16644980832),(351,702645114417979425),(352,1121527164266995881),(365,133605831139541),(366,297140067504086453401722355778),(377,999917878962077849),(378,1089970077414260850),(381,968391031765778567),(384,11879653529),(386,68625898512183373512982781257176440906),(391,130857051955366),(392,12953428113),(394,7600923328665922953231),(397,1049431082355728518),(402,279807093454708262015361998880),(403,136355549724784),(404,111225344855148633803726895),(406,73450656256805861141463179),(409,1117010367413059752),(412,579423041886100374585972310154),(414,13023910258534722691104),(417,981899631557959818),(419,1071985919098724522),(421,279803768724178326555694850080),(423,1080994218401956011),(424,119311374590104),(425,111230362855934238650802193),(427,14965981262),(432,1121529913180389533),(433,8670969628123868012742),(434,16308986006),(435,1085495067438088337),(437,1026938926433222798),(446,8855139800492855271457),(448,1085492868750647503),(449,1080963428250927248),(453,130307765969102),(454,1950141105245118478),(457,12550840477),(460,75264672153005564112576664),(461,122060220809351),(463,11879653526),(465,75264598415575460902961320),(470,8966135553199758000274),(473,1445708812606111776),(474,240186966941090545589257764878),(478,133055269503000),(479,133603280773274),(482,959381633421082768),(483,9187573048775898833064),(484,981883686357368922),(494,119861331779735),(495,11806353092076122865689),(499,16308986025),(505,136349643120727),(506,148570638214975554762364370958),(508,136349643104280),(511,118210050506886),(512,1026940026482163865),(517,1080962878159519856),(520,136354006220952),(521,103366643761299),(530,136353804386328),(532,106115422830746),(541,70424098393610353373347857),(553,297137347420929252496962289698),(562,968389382498336903),(564,129204361674891),(565,136354073329754),(567,8043708243427744768027),(587,132505916514461),(588,133053390684329),(589,1099011915781652647),(591,136353804320784),(595,4464548965583463874585),(596,136353804828750),(597,16712081601),(598,9150666055327558205606),(602,8412701704141543784598),(608,871584748658467005220858331168),(612,117657408839696),(613,8929206002163747922013),(614,269902968788123804504984715298),(615,1026919683100868776),(624,837768498281513018),(630,120410952958099),(634,130855172710569),(636,8412557565311149359243),(637,136901681381545),(640,1071953480082710663),(642,8892380107049778143374),(643,9187564047075276095689),(644,72846562340433964538658987),(648,133606435135689),(650,9150639005139001606187),(651,16175030487),(656,133054732378190),(665,1121529913650028701),(671,213863065600086),(676,1020099166546597742856454406176),(683,133605092663449),(689,1099008064873668765),(692,14351864145614343323654),(693,120406926213216),(694,14499438098204019736582),(696,14315123789751604543522),(698,73450914515723744326262918),(699,15089887040847405711394),(700,3023169),(701,1932159145617358880),(702,3547451),(703,3318029),(704,71032730835103358228185226),(705,3318031),(706,3514641),(707,3547409),(709,14499591230488700059682),(710,14647165183078376472610),(711,136905573990601),(712,219910379552854),(713,8228094636420488282251),(714,6125535304028468298201679662481442),(717,3350823),(718,3186987),(719,1445681871819456550),(720,702640713217089569),(723,34155991687194967395319822),(725,1630343),(727,3383611),(728,707149264204210315),(732,80273610948675),(736,3547457),(737,7600761173241754034209),(740,29319845722916825340444701),(741,224308426063958),(742,14942313105852063088706),(743,15052993570294320398402),(744,9003105606939157643476),(745,3285319),(748,1089951383434608754),(750,3023183),(752,3481935),(753,3514703),(756,127558517186767),(757,3383639),(758,3449175),(759,2842945),(760,3416411),(763,3514715),(765,1080944184179867760),(767,71939757254709658328088714),(770,4908892835657731691631724427624587),(774,1085496718115152076),(775,134156190711981),(776,3416427),(777,32342381650910976496230442),(781,999887088743751819),(783,702641815480746012),(786,118211594543254),(787,75264487762133718606119112),(789,1116972981198831736),(791,11806208973589243494429),(792,8633945524040638021806),(793,8633918497494601515146),(794,684627416971264024),(795,1053958323832209555),(796,1228839),(797,1103514963975757970),(798,3383659),(802,1269907),(815,999887088542425227),(830,1974494),(831,1818831),(844,12987052816778589241376),(845,34156139337730741036646417),(847,864771402066083904),(848,589330189051624734467613622470),(849,927821796849270862),(851,963869287847886934),(853,80273610948704),(856,1099010266179010764),(858,103366643826845),(860,11208376458),(861,71939277558301698439864459),(864,130857052004487),(866,995415378108162204),(867,1094496769738989715),(868,1121529913046376658),(870,981897975645864011),(871,130857454657671),(873,8929224050653963935945),(942,1094495120471548102),(943,783705507583754289),(944,1639370194860736556),(945,8855301942176215605295),(946,12322934001327489499206),(947,100954456603859264345817158),(949,71939794188743398680805580),(951,846779546229465235),(952,1089990971155439762),(953,133606435258566),(954,29319845722916825407553568),(955,3383599),(956,16308986022),(957,74962256325244460224544966),(959,125359158419656),(960,136355146186839),(961,1058448728514674830),(962,133603280773290),(963,11806425149669892284448),(964,8855419025868775497821),(965,8855139778499468304443),(967,16644751456),(968,136352327458880),(969,122060287959175),(970,11142315338119512449038),(972,14429667470),(973,1094495120404332698),(974,16309379253),(975,999917878961823894),(976,19647258443765338347929626),(977,1121518367435989142),(978,122056059527303),(979,130857454813359),(980,8338793078423386849326),(981,136904768675993),(982,136905506832562),(983,118761685827734),(984,122056529363097),(985,963850593868234838),(986,8191318235265102979158),(987,3514721),(988,2892097),(989,29319845686888028321480733),(990,24181431311148993462222862),(991,3383643),(992,2892123),(993,27808651491857247890653210),(994,118211460325578),(995,1228935),(996,19647110820272602746191886),(997,1876188),(998,106113140949128),(999,3547439),(1000,11946811542),(1001,3481963),(1002,1026926830597578927),(1003,14315123807345938333762),(1004,1876156),(1005,136353804664890),(1006,999887088743817363),(1007,999901932352118931),(1008,16712098008),(1009,106115422896301),(1010,103366643826827),(1011,2892079),(1013,78624410157102),(1014,82473171107974),(1015,74962256325244460224684230),(1016,1062978718233223343),(1017,113811198787734),(1018,136355683762240),(1019,133055269830720),(1021,133606502391978),(1022,19647258394225192422604814),(1023,1433750),(1024,3383631),(1029,12685058214),(1030,15570878639),(1031,11745443982),(1032,8929061886975671803965),(1033,783706608773414958),(1034,16309330130),(1035,14429864089),(1036,2040037),(1037,132505715417264),(1038,3481969),(1039,135),(1040,999913480378237063),(1041,11806208971939372072977),(1042,6494024117452704669832),(1043,999885439275049110),(1044,999917325313589401),(1045,70730351788228314701971594),(1046,1508759207657734176),(1047,133603213492374),(1049,71939720181062681064751242),(1050,1418669620776599584),(1052,136904365957321),(1054,134156257861819),(1056,1071952929991499918),(1059,120409074057386),(1060,1794255),(1063,1080959577744744497),(1064,1080943079768596527),(1065,1071979318673268902),(1066,130857051480199),(1067,999917328870465671),(1068,68916963067816319242567830),(1069,16712106153),(1071,7084387452663326171179),(1073,133597307232307),(1076,12953493664),(1077,1950091627960090650),(1079,977398780709625990),(1080,12987016787981636993041),(1081,134156727894203),(1082,8966117539351138853014),(1083,133605831098555),(1084,118211594469526),(1086,1085492868750647441),(1087,15973671119),(1088,34155733486843123370377230),(1089,1121528814340014256),(1090,106115489833113),(1091,29319845736440270149648410),(1092,999912926998610065),(1095,1589814654229102662),(1096,29319698112943136233275424),(1097,1581213),(1098,136905372827856),(1099,106114214789265),(1101,1121521666105204940),(1102,1589832797848731696),(1103,100957333602311148436799560),(1104,34155991763778151360233489),(1105,136901278662824),(1108,122056529363091),(1110,8781695138458674839758),(1111,16711876777),(1112,136905171419305),(1113,136905506963637),(1114,136905507045596),(1115,8781695138458473447624),(1116,16711876789),(1118,134153036505261),(1119,136905506832565),(1120,74961592138866218084401350),(1121,34155991763778153507848224),(1122,999887088609575051),(1123,118761685926095),(1124,131402378166411),(1125,1121521666105114777),(1126,1458311),(1127,29319845722916825407553565),(1129,134156726722611),(1130,1990803),(1131,136905574080690),(1132,1228851),(1133,16712081624),(1134,8966117537150907105427),(1135,122056529354894),(1136,29319808829428677921341469),(1137,16712007861),(1139,1117021913157689517),(1140,8781442908838840983698),(1141,999887088273989767),(1142,8855306445777454497936),(1143,136903963140277),(1144,11806208973589042167833),(1145,999917878961684563),(1146,34155991687204313848217632),(1148,122105197422654854925770786),(1149,102815478497427),(1150,1949911),(1151,1974487),(1154,118761685926041),(1155,125359158263965),(1159,29319808829438021958082586),(1160,2744641),(1165,133605831155925),(1166,1058449279075868826),(1167,133606435135701),(1169,134155184021661),(1170,8892402596457726746766),(1172,10134569046),(1173,29319845736440270149992480),(1175,8412715217139449528474),(1176,1360178899908419598),(1178,8966144560948835467414),(1179,599230082440861446846909923463),(1180,98416425255046),(1181,8043465016613079097377),(1182,121510732496924),(1183,118210050654355),(1184,119310904795302),(1185,124259244040358),(1186,999919524538073227),(1188,1098998170074448028),(1189,1876088),(1191,15369691343),(1192,999917878962102422),(1193,57124143269719434202447886),(1194,14698496157),(1196,999883789202178134),(1197,1360010),(1198,1090001967412461734),(1199,71939794188743396533059756),(1200,1121528814340161702),(1201,134156727763131),(1202,136905506963643),(1203,13577312602188029493265),(1204,12322934001327489499150),(1207,68915892971992665942253714),(1208,12953493680),(1211,103366643761291),(1214,1117025764334076084),(1215,864790096045736000),(1216,864787345521631296),(1217,864793943195304000),(1218,102816283992218),(1219,8781668110263102259334),(1220,1094505567106941094),(1221,1094505567107219622),(1222,122056932065427),(1223,15369715868),(1224,8781492448434943377550),(1226,85221144526906),(1227,9150287705671201398812),(1228,9150566928848098377817),(1229,1818799),(1230,1860030631871332366),(1231,1949915),(1232,12322906976431257542726),(1233,999917325514940563),(1234,118207299010694),(1235,118207299068047),(1236,129208187142310),(1237,549707643542579569924284432518),(1238,549707643727137084852950614150),(1240,999902483919929483),(1241,136905507045564),(1242,106115422920864),(1243,1099010266178748588),(1244,1071982620563914958),(1246,130307094601901),(1247,12987016787981905813536),(1249,136905372827824),(1250,132506722107568),(1251,134156593750204),(1252,12765628834750780792858),(1254,1117024664621293736),(1255,136353804386393),(1256,134704335896755),(1257,16443154598),(1258,1053925882802675799),(1259,1089954680358510679),(1260,12953444525),(1261,1071953480082833547),(1262,133053390684326),(1263,15772401839),(1264,71939757268233653497479372),(1265,127557711364185),(1266,136904567341208),(1267,6936818041062713122950),(1269,12685058198),(1270,1171591),(1271,16712098024),(1272,122056529387667),(1273,16308813971),(1274,8965982407169705893952),(1275,1062968823433986200),(1276,7084252339176946802713),(1277,14899478675),(1278,133605428469948),(1280,927820695659610193),(1281,136904768397462),(1282,1458351),(1283,16308936879),(1284,1116991675178483832),(1285,14362239072),(1286,16242098272),(1287,13355924648408021327914),(1290,124806650757288),(1291,1026923531391565992),(1292,68915413320611904489603206),(1293,106115422871725),(1294,8929151952371149840465),(1296,106115489980585),(1297,1099011914909573335),(1298,1085498363825438865),(1299,129758144315562),(1300,74962330121231250302075057),(1302,14429864083),(1303,125356876333206),(1304,8781668110263102283910),(1305,1761455),(1306,102816485359770),(1307,83573018279960),(1308,810742502202212376),(1309,11745435798),(1311,927840490828922958),(1312,125356406571176),(1313,8929151935873978343439),(1314,98967590600800),(1316,1589797059895312398),(1319,11806425149670160719904),(1320,648571128201469967),(1321,16711983320),(1324,549710060877723473718491005014),(1326,102266662338675),(1329,16712106225),(1332,13577312602188029632529),(1333,720662262310920334),(1335,12765583798204147130397),(1337,16712097961),(1338,963817603619627025),(1339,963817603619627037),(1340,87971265175567),(1341,136905506914492),(1342,7896134267199843647569),(1348,73451025250231382111993990),(1349,1071985917487882413),(1350,11585037196439035723823),(1353,15973351599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2531749,get4 s2531749 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2531749 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246a1f1c1750931 0xc6453d840f01ba 0x149c4f787e10456 0x994242852481bb) (w 0x27623c809c884f 0x116e2aa847d0eb9 0x11ee135848907d5 0x152c13183e1091d)) (q (w 0x109c04e8a2308b6 0x1fbc1f4409d874a 0x32c069816a884f 0x195c29c865888b7) (w 0x1c6c1bb865688fb 0xbe44a784268933 0x1b4c0d287c4884f 0x1fbc3bd89cd118e))) (q (q (w 0x12b417c894f0bd2 0x12b60c887ec834b 0x122a25bc2430c61 0x14e43ac44c388e6) (w 0x1c72281c75709bb 0xddc4ce45138a42 0xbe41f445218bfa 0x8b6159822c8a6b)) (q (w 0x14de15e800d0cf9 0x1e00580071431 0x9ac28f809d07b9 0x129423f847901ba) (w 0x27629389ef0fc2 0xc3424182db0829 0x26da06ec3e507d6 0xacc307451f917a)))) (q (q (q (w 0xfac18684148a9b 0x147c164455f87ca 0x9ac0cf8a168adf 0xa8c3ec80df04ce) (w 0x168e04e85668ae7 0x8601083e110dd 0x8da1f0c3750cd1 0x624267423783ca)) (q (w 0x31440b855704d6 0x17443bf83c68aaf 0x128c23c8409080e 0x27bc3f08527094a) (w 0x102610788a0878f 0x15ba23cc3c70acd 0x155c23d89d10566 0x139402280c5102e))) (q (q (w 0x69c246447b8ace 0x11425b45578312 0x19dc1f887288adf 0x16ce4ea87268b53) (w 0x16de33183f10db5 0x256a2e2c0671289 0x23aa2e3c1650322 0x34409745d5819a)) (q (w 0x1dc1b545d7934e 0x20404f87ec8bb7 0xc5c017409f807a 0x4ba017c091012a) (w 0x246068812b013e 0x27e32c805f0e39 0x4c218bca430cad 0xc6a03bc0fd00ee))))) (q (q (q (q (w 0x7ac3b141a98352 0x32606080c88637 0xaa22f3c0bf146d 0x13cc3d340f781ee) (w 0x13a62748a248553 0x29aa0b0c4e502c1 0x52430d4603828e 0x171622585c48c17)) (q (w 0x2a4a050c0a10edd 0x1594429460f89e6 0x175e22785d68c2f 0x109a229c46d08a5) (w 0x12bc0274427889a 0x69622681a4809f 0xd6a257c17509f5 0xb841e244fb86ee))) (q (q (w 0x334063816685c3 0xeec1728338878b 0xffa19cc82b075e 0x34408f8101126e) (w 0x25f425d8566823f 0xa3c0ed8243016a 0xa8c15e800d0852 0x72c05a828c875f)) (q (w 0xa8c25b897d03ca 0x2d44738572816b 0x7ac1d7811d01fa 0x10bc05740b581be) (w 0x256c0e38047069e 0x18ec298840f05be 0x67c0d3854f0aaa 0xa3c10482410492)))) (q (q (q (w 0x52c15187d90852 0x2be25580df029e 0x2bc07e80f90b8d 0x37c05a84ab0706) (w 0x54415e800d03d6 0x2d60f08240815f 0x2be15180af0595 0x243a0f0c3831451)) (q (w 0x1a6c323434f81d2 0x2fc04543af8dca 0x22e16783ed139e 0x17c1ad84b103dd) (w 0x14c420788390db2 0x1f3c400854f0aaa 0x102430385fd092a 0x191c1d7887106fe))) (q (q (w 0x1c9a0f7c6e30dca 0x7cc0d783170a7a 0x118430387cf03da 0x14c420743af840e) (w 0x19fc1d743bb8aaa 0x5fc0a7815103de 0x80c4ee81810956 0xf8c52082b30592)) (q (w 0x206415e800d015e 0x14f432741ef81ce 0x188427f837f0cae 0x16cc0d781ed0eee) (w 0x16dc2d489e3092a 0xacc164820303de 0x20644ee81811482 0xf8c255814f02a2)))))) (q (q (q (q (q (w 0xb220f7c0af01ce 0x7ba1c1c2b10706 0x7ac0a88383008a 0x39c25582bd001a) (w 0x27740cf8a4083df 0xb2c16782b10566 0x4cc0f743af9032 0x2be05780e7075e)) (q (w 0x3e413684850759 0x92c147811d0202 0x17c264411d8546 0x1e5204fc4a9013e) (w 0x1c9c39481ef841e 0x1d640f78754875f 0x27c24f83af0a76 0x118430387cf0fb6))) (q (q (w 0x4cc04fc67f040e 0x342b3811d02a2 0x53c4e780af057a 0xaf400680450a6e) (w 0x2bc2b3814f013a 0x72a08ec2bd001a 0x1e1416689b103b6 0x2bc08e809f0546)) (q (w 0x27e0f582bd001a 0xb3c4768301057d 0x474045809f1126 0x19f40f582bd001a) (w 0xcca045c2bd001a 0x21a40458311112e 0xaf40068045023a 0x20641e3809c8117)))) (q (q (q (w 0x3405785670116 0x784164408b857a 0x3e4256409d8546 0x20bc3c2828f0086) (w 0x344151809d0496 0x18944d6409d82a2 0x27e00480a50152 0x17c28940af84a2)) (q (w 0x12543e785e903e6 0x83c43884090c0e 0x9b40c0850308fa 0x4cc068881f015e) (w 0x2740bf81510706 0x7ac15e800d0116 0x2bc3cf826c823b 0x34408e83ed103e))) (q (q (w 0x22c04e81510706 0x2be0f582bd001a 0x89c20a82e300a1 0x6040c4879f1292) (w 0xe0c133826b0a36 0xe741d2867f03d6 0x1f3c2be856701ba 0x19fc10384610c0e)) (q (w 0x5440a5813301a2 0x2bc0f5809d029e 0x14604582bd001a 0x1efc2fe867f0981) (w 0xe944cc8a6f086e 0x265c01683e50722 0x274057805107da 0x34415e800d03d6))))) (q (q (q (q (w 0x5440a581330116 0xaf40068045029e 0xb615e800d0cfa 0x15cc124811f0411) (w 0x146068826b04ce 0x1441288005013d 0x12ac1c180d104ce 0x53c01685a302a2)) (q (w 0x22c15e800d03d6 0x27ec4f687ec805b 0x344095812f007a 0x34045802d00a3) (w 0x11439d402d857a 0x27e016878e8117 0x14f439f84790b45 0x27c40c802d0e42))) (q (q (w 0x4764fd85c6815f 0x5a208fc60b0d55 0xfbc36f41cb8492 0x1d7c39e41e18db6) (w 0x234c07141ef82a2 0x38e2d787bf0502 0x69202cc17500b1 0x17a44a184270346)) (q (w 0x864307417589e2 0x6961f688f28347 0x1d6439483ef0e79 0x26fc3e089c8844f) (w 0x2136c0e9086e 0x276022809d015e 0xaba15fc05f0f29 0x1ef2157c001005a)))) (q (q (q (w 0xe94166c05f0d9a 0x7bc06e86531402 0x1c4c39e80d102a2 0xabc2b3847b09e2) (w 0x22c39c86df035e 0x274000802d015e 0x402880ae8117 0x14633e899b0116)) (q (w 0xa32045c2491459 0x27650b826503ea 0x183c124824312dd 0x157a057c18d04ca) (w 0x93406585230786 0xba06ec3a90d8e 0x19220efc1fd03be 0x50c33141418282))) (q (q (w 0x52445441ef8daa 0xa360a687de83fb 0x13e2157c3751341 0x13e2167c2910556) (w 0x254a0ddc2cf0376 0xa4e149828f035a 0xa44147824902cd 0x3e4079861e851f)) (q (w 0xb3e2cf82c48523 0x181c2a285c10f0d 0xc0610684611186 0x151c27f85790f0d) (w 0x19921cec20d0a86 0x24a43f641418282 0x32c47d43af81f6 0x2ae05586f0878f))))))) (q (q (q (q (q (q (w 0x293a1f7c0750f31 0x51c3d844278b82 0x11e602386ba885f 0x18ca23dc2490c65) (w 0xa6c141416982d2 0xf2c07f83ae88fb 0x5140a1863e875f 0x3f409e8290893f)) (q (w 0x4f430f42919306 0x1a0c09d8648895b 0x32c49a44b78b42 0x16d446c82808977) (w 0xbec1d884648983 0x147413442fb800a 0xea429242699286 0x41430243b1849a))) (q (q (w 0x130c3f741058012 0x5ac22d88dc8987 0x175c04844c982fe 0x41619881048123) (w 0x22b227cc0cf11d5 0x1d1c175451b893a 0x7400c83e88a3b 0x7649d86f08033)) (q (w 0x107229bc47113c1 0x6bc54684b910c6 0x18f43df85af0642 0x6600c80808a87) (w 0xddc02f852108bd 0x19bc09f86528a43 0x3c400c413f893e 0x51c060812b025e)))) (q (q (q (w 0x113c3c94019889e 0x1e64086812e893f 0x20d4141410d81a2 0xa6c09a8277035e) (w 0x11bc34386690e2e 0x29ba2a2c6ed0e3a 0xa0c1c885b50bee 0x151414d81af120a)) (q (w 0x1bb423786870e2e 0x622a2c7130e22 0x203a00cc1470bae 0x43f583ef0086) (w 0xfbe24f85450d46 0x1bcc346829b0981 0x1efc2fb85fd03ba 0x19c3cc80e5083e))) (q (q (w 0x2440b2839102b6 0x1b1c06883e51336 0xa6c3e1415b893e 0x1b340d781dd81d2) (w 0xc0220fc73b0d1a 0x1a5c3498545873a 0x151e20f82070f76 0x1bdc341826d0df1)) (q (w 0x53418d85470de6 0x56c4cd80010122 0x56e36383ef093e 0x8342a3c99b0001) (w 0x1cbc39983750f76 0xfbc0ad86f10d16 0x266c048415b8d8e 0xfbe099849f0d8e))))) (q (q (q (q (w 0x56e33e843102b6 0x241c17b80d107d1 0x64339455f8e2a 0x1d3c37a834b04ee) (w 0xbdc483851d0e72 0x3444cd83e90002 0x110c22086c70862 0x56c33e855f07de)) (q (w 0x56e06287fe8033 0x80c1f7c60f0001 0x11422780188abf 0xd3416d84448033) (w 0x1b122b9c01308ce 0x113c00c42df85be 0x50437940198fc2 0x6bc3094141827e))) (q (q (w 0x113c02880188b3f 0x107c37940198fc2 0x16862e186ec883f 0x138e27185370c19) (w 0x10540adc15b0001 0xf0421882df083e 0x1edc260441f8032 0x1a1c2d0829b08ba)) (q (w 0x269a2d1c6ed08de 0x118c3cc86410762 0x12e429080e501d2 0x12e619089c9035e) (w 0x1a443a8820d11c1 0x18f425c45b38dee 0x12e622e85fd0f7e 0x1f0c2dac78b0df1)))) (q (q (q (w 0x1ec402d80e51102 0x31425c8133025e 0x42d981af0642 0x107c06285a31336) (w 0x105433e83ed0862 0x15cc00c83c105be 0x1724106815a818b 0x1bc4397868b0e66)) (q (w 0x10c416f8415018a 0x19f400c83c107da 0x269c50087bc818b 0x6bc389810d00b6) (w 0x3744068001041a 0xc34288873b0d9a 0x1cf448384010632 0x19f400c87390de6))) (q (q (w 0x20adc0c50886 0x9dc406845d067a 0x1c7438c86690286 0x9f4524433d8dda) (w 0x4fc44384590eea 0x269c1c8831b040e 0x344086885900b6 0x16c086427d8862)) (q (w 0x1bdc37c83211102 0xcf4406800104fa 0xb8c18c830d01ba 0xf041f68431082a) (w 0x4cc46486b881bb 0xc8449584c3091e 0xe441ee83a907b6 0x11cc38a88150e86)))))) (q (q (q (q (q (w 0x10c406e840108e2 0x110c33e801907da 0x105206ec15b018a 0x4a086c3c10a22) (w 0x374086840108ea 0x4e06284430032 0x9dc1a5880d0001 0xc64186801d0cda)) (q (w 0x1cbc39989070802 0x1cc438887370de2 0x19f406284430026 0x4e22780190862) (w 0x4c062c44f00a1 0x148c1ec899a8027 0x15f40008281047e 0x27243e185f9035e))) (q (q (w 0x1cec34686cd01d2 0x225206ec5270e26 0xf04222834d0692 0xa0a086c0190026) (w 0x17f42be854308de 0x9fa0adc1af0c0e 0x11642d0827d86ea 0x56c2d9427f88ba)) (q (w 0xfb4086827f0a8e 0x252414a80dd080e 0x6400985270782 0x117213fc44f0862) (w 0x9d638b827502b6 0x56c34880e901c5 0xdd41be40e38bfa 0x38c13a845d08b2)))) (q (q (q (w 0x1eb442d84ce81c7 0x38c000899b07b2 0x9fc25581710566 0x101c1f6843101ba) (w 0x252414a844505ce 0x6400985270782 0x1ccc10683ee81bb 0x1bc43ba8203021a)) (q (w 0x252414a83ed0862 0x1a2c09b85270782 0x37439784070cda 0xf22071c0190026) (w 0x12ac0b882b314e6 0xf044a480dd01c6 0x37600985270032 0x100c06e8819120d))) (q (q (w 0x1dd206ec0190026 0x372071c20d0286 0x38c37a410d8ae6 0x13bc14a82b50002) (w 0x14dc33987d90a3a 0x110c48384e30e72 0x101c20180dd021a 0x641f683c10026)) (q (w 0x63c03640138862 0x1b612786328033 0x3760c880d3105d 0x3cc071c44f1051) (w 0x4de3058634821b 0x56e27981870425 0x2a0b8c4f30581 0x226c2c740f781ee))))) (q (q (q (q (w 0x13a0c7c443120e 0xe8a027c5fd0c7a 0xe444604213942a 0x1d9420e83c105da) (w 0x17f440087bf060a 0x10c433e86e5137e 0x1b7c09e86d90642 0x1a0416f844f0daa)) (q (w 0x93e00986e30dba 0x117c17b82f303dd 0x9d61ba83050bfa 0x7bc13b834b0a8d) (w 0x1b9413a84050cc6 0x1b7c36a86e90cfa 0x241c3718321089e 0x1b8436e86d9049e))) (q (q (w 0x1e12127c0130862 0x1de213ac3bf0086 0x59413a85590936 0x93c2b3824b01ba) (w 0xec424184c8849f 0x159c12780050012 0x3142278045089e 0x181c14a8426849f)) (q (w 0x19f422e89490dca 0x43f083ed0782 0x93c29384311336 0x1b5436f8681027a) (w 0x93c293818f0026 0x63e22780130dc2 0xa9c15583e71429 0x259406e816b04ea)))) (q (q (q (w 0x37629389630752 0xacc00081a309c1 0xd344d9802d0562 0x63c2a8889b0dbe) (w 0x93c29380dd0dc2 0x14a42a840138026 0x5ae07487c281bb 0x13fc27e81d708a5)) (q (w 0x12c44d48752831f 0x29c01e85d88347 0x1ef2127c12f0256 0x270a13fc321035e) (w 0x293c2af428189b2 0x274c2a84283858a 0x1b4418b85a68583 0x84413587ff0302))) (q (q (w 0x7ca16fca1d0cae 0x6040c686d1062e 0xd6c17681a283e7 0x1c6c18b81f106ba) (w 0x29a427e849503e6 0x16f43bb8801103a 0x84450e871b0b76 0x21bc24741a38cae)) (q (w 0x1bea171c4a5115e 0xbce39f802d041a 0x176217bc8db01cd 0x13c41b488210662) (w 0xb044ee43058892 0xc6645c82f48583 0x188422f834109f9 0x8ea19ec37b0bfa)))))))) (q (q (q (q (q (q (q (w 0x9bc139816f03ae 0xcf43c38a4f0b9a 0x1c2c3a485bb0c42 0x1cfc01686fb0d66) (w 0xdc421a845e8477 0x63405782c0867b 0x4cc21d854e8583 0x1f544ee82cb04b6)) (q (w 0x2bc1328203043e 0x43a5818d0c1e 0xfb437d873f005a 0x43a582c0815f) (w 0x2bc37d873f005a 0x39c06286fa815f 0x88430740af815e 0xb400080af0eae))) (q (q (w 0x4b2057c6fb0e7e 0x1274228823d011e 0xaa40b8898700fe 0x5fc0ed8043008e) (w 0x63403a84690402 0x31c06685d909e6 0x2bc15e87ff01a2 0x28cc073407f8c1e)) (q (w 0x71c0bf407f80fe 0x298a062c3e30aae 0x31417a823513a6 0xaf41e280d101ce) (w 0x3160ed807f015e 0x654137829d0b29 0xbcc3c38a4f03da 0x1cc1c286950eae)))) (q (q (q (w 0x1b4405786b30e92 0x41439a407380fe 0xa642b686e7072e 0x9bc0c185950b2e) (w 0x17416281ed032a 0x1cc32b820b1046 0x17043e785eb07ae 0xbb423086070bfa)) (q (w 0x114423c836d06de 0x1cfc359870b0e92 0x6b403f86d1015e 0x11c021803f0062) (w 0x48c022405d8e56 0x5fc0e383e3005e 0x1b4402e8317130e 0x33406280b700fe))) (q (q (w 0x19e41e2803b007e 0x34439580bf13ae 0xbcc1ba83b4807f 0x5fc25e89c30eae) (w 0x1b4439f871b130e 0x17607381ad00fe 0x1cc05bc20b0cad 0x181c2e087cf03e2)) (q (w 0x114423c836f08c2 0x19e44eb803f00ba 0x34405f80430e56 0x1cfc06280cd078a) (w 0x6b403f86d1015e 0x1cc05b81ec807f 0x118430385c10f9e 0x1cfc228847906de))))) (q (q (q (q (w 0x6b403f86d1015e 0xe6405a405d8086 0x270c53188db02c2 0x82c17986570eae) (w 0x1b44057874b0406 0x2d2039c0e700fe 0x1d5c24e889511c6 0x1edc230836f06ea)) (q (w 0x1c6c03981ed0b4a 0x19e44eb818900ba 0x34405f872b01ce 0x1b4439f874b078a) (w 0xfc0c081ad00fe 0x50c05f8678807f 0x165202ec0af0e7e 0x1ce12b827303ae))) (q (q (w 0x207416382c50652 0x181c30085c10f9e 0x1d5c179837508c2 0x275c27884e50e36) (w 0x2fc33c80d10e56 0x1acc3a481ad007e 0x1fc36880af0e7e 0x1cc162403f80ba)) (q (w 0x1ce2e087cf058e 0x1144182860b0995 0xdbc1ba80670e36 0x21c4230845d0cae) (w 0x160c2cc40b78e7e 0xca4008818300ca 0x1cc0f681f10d36 0x170416382730f9e)))) (q (q (q (w 0x2bc4bb88108023 0x12c0444065852a 0xdfc22982d9004a 0x98411540258812) (w 0x12e05981170222 0x9432b8149009a 0x15fc032810901e2 0xa5400881d102de)) (q (w 0xb1c162825704e6 0x18042e08587103a 0x1d2417980b70c0e 0x1b44057873f0d66) (w 0x39c01f805d00fe 0x3342ec80310cf2 0x1cac4eb853b018e 0xbd2008c0bf01a2))) (q (q (w 0x44c12e82ad095e 0xa540e987750862 0x3c40a4804d0096 0x1cac4eb80af0e7e) (w 0x267c39a402581ce 0x1a540328775086e 0xfc02e80af0e7e 0x275c06380cd0bb2)) (q (w 0x1d5c27280bf0e56 0x8ca018c0d10022 0x141c24881e50312 0x103c40d8313061a) (w 0x9453188db0786 0x1fc05782bd0062 0x31c06685d900ba 0x1d5c24e84e5017e)))))) (q (q (q (q (q (w 0x9606880e70022 0xe1445b84d102fd 0x270c28686570712 0x127401282030416) (w 0x39c008875709ca 0x1fc36880af01a2 0x960ca81ec8023 0xc61fe83f705b9)) (q (w 0xbd201fc4e51105 0x136c471817f1162 0x17644a849d09a2 0xbda032c44d0a69) (w 0xbda039c8ff07da 0x79401f40b391fe 0xecc41140b7912a 0x1f3c0f9826a818b))) (q (q (w 0x1cfc24c84610c0e 0x195c10580730022 0x1ce057807f0da2 0xbd411484d31385) (w 0x21bc0bf84910312 0x39c24e84e50a36 0xd9c11482f4820b 0x39c24e81050326)) (q (w 0xe041e18a62820b 0x207c082807300ba 0x23fc073849d1406 0x443a580b309ca) (w 0xb640d7876080bb 0x114c2ca86e70c32 0x6740eb8a2f0b1a 0x1f3c16382c504ae)))) (q (q (q (w 0x102434d86070b82 0x1acc3a4874b10e2 0xbcc00880af0e7e 0x1fc368805d0eae) (w 0x9ac0c4831880e7 0x1caa059c3ed0022 0x2cc039410580ca 0x16c3fe40b38a82)) (q (w 0x19140a381311022 0xbcc057825113f6 0x1fc368805d0eae 0x44135818104ce) (w 0x2ec03b85d88227 0x114413581910226 0x22203bc01113ae 0x6b418481e90092))) (q (q (w 0x67414a8595031e 0x207416382c504ae 0x131c2e087cf0b0e 0x102434d86070c02) (w 0x1260e7837f10e2 0x1241f680770209 0x1d242a080b302f2 0xbcc008873f0d66)) (q (w 0x8e432b86d10eae 0x1fc02e80af057a 0x1ddc310818e80ef 0xb7c0f98307033a) (w 0x95c00886b304d6 0x1dc0d182c5058e 0x195c1bf85450eb6 0x1743ab82f30e7e))))) (q (q (q (q (w 0x1de057807f0da2 0x151403b804900e5 0x1d2432b823906fe 0x2bc15e873f0d66) (w 0x1b4402e875705e6 0xeec2ae404980fe 0xf2c13c80d5098e 0x162c181853f0b5a)) (q (w 0xa540eb818f0ae2 0xb1427e8257033a 0x18042e0881d058e 0x230c23084950c0e) (w 0x2bc39f86b30e92 0x1b4402e875705e6 0x114a039c75b00fe 0x942ca4077833a))) (q (q (w 0x2ce31c82ce8113 0x1c6c05dc4510cfd 0x1d5c39f807306ea 0x6043e4407380ba) (w 0xbac33c894104ee 0x16c1b184010772 0x189417c806502fe 0x1c6c0ba844d06d6)) (q (w 0xc04073836f06ea 0x1cfc3a580730a82 0x1d5c1798011015e 0x1ce03f86d100ba) (w 0x39c1ba80650e35 0x2bc39f8541073a 0x1d5c008807f0da2 0x35603983ed00ba)))) (q (q (q (w 0x2004192833f113d 0xfdc018823b0872 0x53434a867907f6 0xf942e9824f0292) (w 0xf2c227849f0b22 0x44057870b0e92 0x3543ad83ed0092 0x1cc03f86d105e6)) (q (w 0x1743ab873f06ea 0x47446287b08063 0x1cac4eb802b029a 0x12403f80110062) (w 0x1144444403180e6 0x1c6c032872b13ae 0x12403983ed0062 0x1e942ec40318022))) (q (q (w 0xac2d8842f01de 0x51433c86950cae 0x440188143027a 0x4639f80af00fe) (w 0x1a7a018c14f0255 0x2104005404981a6 0x124a02ec1c11322 0x343794073831a)) (q (w 0x9c47786a6801b 0x2be1a2833680ff 0x185a06ac0fd0375 0x83447a4105830a) (w 0x22dc185848a8227 0x288404e82c8822f 0x2760be829f1436 0x7940f180af0ac1))))))) (q (q (q (q (q (q (w 0x23a4420823d1516 0x105c1aa84ef0386 0x3e407e87b300f6 0x42c210407b804e) (w 0x161c2f882c5010a 0xd6c2f285df0b82 0x39403d87270642 0x29d439483790106)) (q (w 0x9c07986890dde 0x6cc0f88001123a 0x7540cd85710b3a 0x214043829504ae) (w 0x1f3c2c382c5058e 0x1bbc35287230b82 0x9c1bc84f704f6 0x1ee19087270646))) (q (q (w 0x76416382570999 0x7c40d68a268107 0x6740418084815f 0x16ec16282c70b0a) (w 0x1b0c05785a50eee 0x259c27e84c70fe2 0x1a94391807b0c52 0xc7401383790dde)) (q (w 0x29d41908727063e 0x4cc030407b8dde 0x182c14687b280c3 0x1bba041c02b0f4a) (w 0x4cc4da408594ee 0x225c35340af80c2 0x4cc0308159015e 0x172042c08500c3)))) (q (q (q (w 0x2f43d989e7054a 0x1c42b281270c06 0x19ac04180f30f6a 0x21434487210286) (w 0x1c9403080270dde 0x180c52c405d8266 0x1a240aa802b0266 0x193c0a286ef0276)) (q (w 0x18602e8721040a 0x1843d9803d085d 0x1a240aa802b0fba 0x193c0a286ef0276) (w 0x4cc02e8721040a 0x1f34087888480c3 0x2f4018812f002a 0x1a240aa802b00c2))) (q (q (w 0x51409d82050dde 0x17432781330e42 0x17625089c4802b 0x8aa030c02b081d) (w 0x1f82041c7e11196 0xdd423040859196 0x3a421b8420815f 0x3e62338580817b)) (q (w 0x42e2798855101d 0x276c10080690479 0x28141258502821f 0x4ee0c68778825b) (w 0x53e06580d30bf5 0x53c0aac53d0e51 0x4ee09d87570ffe 0x6e4457802102b5))))) (q (q (q (q (w 0x4b409d81c10ffe 0x4ec3a382890376 0x164c4cd412d84ca 0x4b60c6813b025a) (w 0xca209dc20d03d9 0x1ad20acca4f0af2 0x71c4bb415b855a 0x5be10b84ce82c3)) (q (w 0x420b8c0cd0395 0x8343fb41758a7a 0x278c2d4849509fe 0xb4506418f88c2) (w 0x5fc27289608327 0x236a0cac2630496 0x1344513832f0c1a 0x20640b88195038e))) (q (q (w 0x66e2d4873c832b 0x1234458847301a9 0x5fc0b8826309e2 0xb94313419d8496) (w 0x1862a580610456 0x34400182e301a9 0x98c0b8819d02fe 0x2fc06889e50496)) (q (w 0x114453e818e833b 0x16fc022881d0f6e 0x543908a4f0b7a 0x68e0a183e0831f) (w 0xa540008175031d 0x1ca20c7c7f702c2 0x11a4214818f02ea 0x98c125819d038e)))) (q (q (q (w 0x3f405f80d1032a 0x280439e417182e2 0x484104418f840e 0x133a090c2a10596) (w 0x90c15187d902ae 0x61452041218242 0xb4409409d813a 0x1f9405081578d56)) (q (w 0x99c466809d0546 0x27609082650fc6 0x27423b84751079 0x157412d8a04813b) (w 0x4844ec8a408243 0x412090c7d91442 0x111c0a941058432 0xac40828a41131e))) (q (q (w 0x48609082b3056a 0xac4082c1051481 0x9aa0a9c4750566 0x6160c688690246) (w 0x54c51084751482 0x48609089bd0242 0x4120a9c3cf06b9 0x276409085411296)) (q (w 0x12bc5204105830a 0x4862a0894b013a 0x9ac074818107e9 0x52c091805f0d1a) (w 0xc4447686530ebe 0x112c39784510e26 0x439e86df02e6 0x11120c2c09d020a)))))) (q (q (q (q (q (w 0x15342b083450a62 0x17c13f873b1516 0x52c39787131402 0xa542b2844b08a2) (w 0x89432981e50406 0x414a82cb0592 0x41404e86df0242 0x48c476414b8e7a)) (q (w 0x61411f82670622 0x4840b981050296 0x40168121045a 0x113c04f4121820a) (w 0x27e09081050002 0x113c13382470325 0x41400088690246 0xde41ae409f813e))) (q (q (w 0x52e2958a628247 0x1c4a0c2c5270a3d 0x266c000802d0cfe 0x2742b74193813e) (w 0x9940b8826a832b 0xea406583ea833b 0x2840b341b385f2 0x126c40540a18f0a)) (q (w 0xf9c51f41b984be 0x159c0dc82ab09e2 0x7c05041b98496 0x6e61b281b904ea) (w 0x40e004810308f5 0x2d2050c2750141 0x13ac4c540b588ea 0x70607781fc8377)))) (q (q (q (w 0x24200cc4f30031 0x5cc0ef4091889e 0x71e13486248387 0x9ac24780210aa9) (w 0x12940c4848d09e2 0x70e10a81c283a3 0x209a0eac3ed015d 0x4a20ebc44b01ea)) (q (w 0x28520ecc9550082 0x1a320efc2ab054e 0x27c02841e381d2 0xe0c0a8886880a3) (w 0x1d2c009855a813f 0x1420a8c47708ea 0x228c02841e9895e 0x20f8c1e903db))) (q (q (w 0x64c4ec831114a2 0x7f602f865483e7 0x277416482371365 0x5cc15989d90622) (w 0x7c4028819d02f2 0x2572102c051033a 0x22e4123802109e6 0x9ac132819306aa)) (q (w 0xacc0f8420780a2 0x37e06f89710592 0x4144ef820703d9 0x4160f489d9031a) (w 0x10f444d409f813e 0x125439085550ac2 0x9fc2d3872f02ea 0x1cec0c08a0103e6))))) (q (q (q (q (w 0xacc18881e5030a 0x4840f68045040a 0xb439e86df013e 0xd540f481050002) (w 0x1442a0894b0326 0x352016c0df0406 0x6740cf85411296 0x55c016805101be)) (q (w 0x65405884130322 0x252c04e856703f2 0x1440ce819f0a82 0x12ac01682a301be) (w 0x7bc36f402d80a2 0x198c13b86e880a3 0x20cc0db8200813b 0x79c45a409f8aca))) (q (q (w 0x25a450040df94f6 0x14bc491410586b6 0x55e10e816e8243 0x13120b7c1490ba9) (w 0x1a7a05ac4bf016a 0x9a07dc0ff01f6 0x9f422c4027805a 0x4e4329418588ba)) (q (w 0x4e625b868d0de6 0x64e37c83750dd9 0x43a0cac8b30169 0x113c0d9410f838a) (w 0x1a1c14d86ec8367 0x79e0d78716836f 0x9a0f4c1890339 0x7b60ba80e7033a)))) (q (q (q (w 0x19620f7c02b085d 0x27f20f8c6970292 0x4f433241f38882 0x1a320fcc65b0cde) (w 0x14e437e4205826a 0x826020869e840f 0x1bca10bc4eb1311 0x149c04140ab8156)) (q (w 0x247c28882ea8107 0x87627886ce8433 0x5fa10fc4f10d81 0x39a110c21f003e) (w 0x8840c882fd042e 0x442110c191033a 0x872046c08f011a 0x71c17d408f893a))) (q (q (w 0x87c0c8800308b6 0xe3c037836c8223 0x103c172833b0d42 0xbf427880030186) (w 0x2124088821d0946 0xbf40c88217011e 0x30c03e806080df 0x11cc25184f100de)) (q (w 0x21240888221043a 0x64410b8003011e 0x9c0ba87e105fa 0x18642481110442) (w 0x1192037c20d1185 0x28c1b2407d81a6 0x23e1258877075a 0x1a22051c4d3144d))))))))) (q (q (q (q (q (q (q (q (w 0x1ee405740c38a7a 0x3bc31540d38f0e 0x1f84008411181e2 0x1ce2798072838f) (w 0x268a10ec3f11255 0x17744b3421f889e 0x89644e845e8443 0x50c13b83fd0189)) (q (w 0x2dc24e8116818b 0x8b605f87fe822f 0x6343c182491301 0x1fda11aca05005a) (w 0x271c0874237805a 0x25fc0f287fa821f 0x91c30781a70162 0x63401686f50376))) (q (q (w 0x43c49c41bb940a 0x96c12c826b13da 0x13cc0c686f5099e 0x2772087c02d140a) (w 0x634407810f02f2 0x43e11a81bb00b2 0x2c4122804904d5 0x1bd402c810f038a)) (q (w 0x281411a818d005a 0x6ec11b860f0376 0x183a024c02d0d7a 0x16601686bd03ee) (w 0x43e03980211171 0x5fc08789430fed 0xb435e818d0092 0x7fc058826b0fea)))) (q (q (q (w 0x63437a83e300b2 0x16601686bd09e6 0x9ac4f385570a01 0x6d4143828b142e) (w 0x13cc0c686f500b2 0xb435e804902fe 0x2c601687f480b3 0xb435e80591409)) (q (w 0xb406587f680b3 0x19241108122821f 0x1a7c03c80690dda 0x2c42a087a9021e) (w 0x1cc17682a9092a 0x16c024817f0216 0x1640fd8203101e 0xb435e84f3031a))) (q (q (w 0x16601686bd0ffe 0x55a034c02d13e9 0x1ce502860f048e 0x63403440798dea) (w 0x1a601680590d7a 0x14ec378879b0ddd 0x154c30886fd141e 0xd5409180210bbe)) (q (w 0x27bc37e402185da 0x1bbc058c02d0a76 0x11c01086ed05f2 0x16ac49c85190086) (w 0x69c231880d140a 0x1be411e8557073e 0x192402c80490dee 0x7fc40781db035a))))) (q (q (q (q (w 0x1af4279818d00d2 0x1af402c8079005a 0xb40564021805a 0x25fc0a5823c8087) (w 0x69c0584047805a 0x1bbc02186fd008e 0x7fc40781db00b2 0x13cc0c6802100b6)) (q (w 0xe7a021c02d0d7a 0x63402d81ff01a2 0x3443e8404789e6 0x10c023897f048e) (w 0x16c40781ff03b6 0x1af4279818d0042 0x25fa010c059005a 0x1af410a821b140e))) (q (q (w 0x183c0108059005a 0x2a22010c02d0d7a 0x3a4341404389d6 0x1262638032808f) (w 0x1661c585050ed5 0x16602c8509116d 0x1640e682a513cd 0x18d451c80ef024e)) (q (w 0x113c2258019030e 0x209408c838708a2 0x1c449283890342 0x7e427482230aca) (w 0x6609f82bd0266 0x143404b80170351 0x4cc11189250032 0x6609f80710aca)))) (q (q (q (w 0x18d407780c7024d 0x25c04a8017009a 0x159409981f903fe 0x5e09f8071057a) (w 0x4fc0fa8071101d 0xc0c54059802e 0x85c0084069800a 0x3c4077816680f3)) (q (w 0xec02583f8812b 0x49c2f380c71016 0x1641008069012a 0x5c10a821b1472) (w 0x159409982bd03f2 0x4fc038844f0cd6 0x23413089b6802f 0x28e40c684691016))) (q (q (w 0x18d40268231005e 0x5c00c82bd03f2 0x4fc03881330386 0x5e06381250aca) (w 0x49c07880ef0c69 0xaf40fc8133002e 0x5e034813f00e2 0x15d4459853301b5)) (q (w 0x11440fc867308ce 0x207c29d867b02ea 0x66227866b057a 0xa543e980490ab9) (w 0xc844e487c30bea 0x48406d402f835e 0x12bc017843101be 0x7e433980510a4e)))))) (q (q (q (q (q (w 0x19ec0ba80170cc2 0x19d4227866b0a76 0x7422886690032 0xbe15e866f0896) (w 0xf9c1c980f700d9 0x5d400c802f01e6 0x113c33581f90ce6 0x6615e881f002e)) (q (w 0x92c1f3898501b5 0x5d407286730726 0xaf4227866b03f2 0x10d43eb402f8032) (w 0x6541fc403b8866 0x127433d4049863a 0x1efc2fe81850a76 0x1dcc5188049083a))) (q (q (w 0x19ac2cf867508ce 0xf4417686610cd2 0x15a430481630076 0x197417782f1006e) (w 0x19a433586710cce 0xde28780ed01d6 0x36a01dc88f08b1 0x22fc05b803f045e)) (q (w 0x68c33b853b0cf6 0x106c20c803b06de 0x112c00e86730722 0x19a4227866b057a) (w 0x29e41eb403b88a2 0x17cc2f085ed06be 0x49a024c41d0bea 0x2403383ad04c6)))) (q (q (q (w 0x19d402184670bfe 0x12e334831d0642 0x14ec06d84af0cf5 0x12421880530242) (w 0x19ac33980370076 0x3941de804b0cd2 0x113c22882bd003a 0xde09985650896)) (q (w 0x177c2f883cd0839 0xec1e783588077 0x12c01b845708aa 0x3940178051077a) (w 0x4cc09f81f90032 0x113c335801d0aca 0x207c00b84510cd2 0x5e15e866f0896))) (q (q (w 0x4cc2ea89f1026d 0x4fc15e81f9002e 0x226c06e82ea802f 0x762f2835c8033) (w 0x1cf4389875f0599 0x40c7873b0ca6 0xde2928010805f 0x4201dc52f0021)) (q (w 0x3401040498f5a 0x8600b8664801b 0x39a025c08f004d 0x7f438c404d88ce) (w 0x1663fd801080a3 0x42034c3a50021 0x14ac008406d848e 0x236291801080e3))))) (q (q (q (q (w 0x5fa04ac4670021 0x149c00840978a1e 0x2c62968010815b 0x4206dc3a10021) (w 0x92c00840dd8756 0x3b6126801081d7 0x4207bc79b0021 0xb6c008410b916a)) (q (w 0x46646a8010821f 0x4204dc09b0021 0x1b1c00841238ba2 0x4fe5118010826f) (w 0x420a5c32d0021 0x21cc008401f803e 0x58e3bc801082af 0x420bac9b30021))) (q (q (w 0x27bc008417992c6 0x61e49a801082ff 0x420c5ca7b0021 0x1e74008419586c2) (w 0x69e45980108347 0x39a0d4c3ad0021 0x15d400840e78a1e 0x6ee2878512836b)) (q (w 0x420e1c3b10021 0x12ec00840298052 0x4e0098010838b 0x420e6c50f0671) (w 0x21400841b18362 0x3e607c8010810b 0x420dcc1b90021 0x28400841db86ca)))) (q (q (q (w 0x79628787708143 0x7b20fac6c90021 0x37c00841ed8a1e 0x7de109801081bf) (w 0x42090c1210021 0x7cc00841b38366 0x20e041801083e7 0x420fcc2190021)) (q (w 0x23c00841fb90ea 0x7f64f98010811f 0x42039c0730021 0x6400840438086) (w 0x7fe53980108033 0x1b92008c04b0021 0x11fc2aa404b8b6a 0x63401585670427))) (q (q (w 0x85e26f8562842b 0x47a00bc143002d 0xdd4448411f89f2 0x86e273887e8433) (w 0x1bc2110c0f10255 0x78c3974047808e 0x88e29e801483c7 0x87c30584f90d3d)) (q (w 0x50c1024231889e 0x8144fc86f2840b 0x83414242058042 0x13944cf4235949e) (w 0x8ee29e8026846f 0x5840de83430145 0x2dc08b81d3012e 0x1144227844b0aca))))))) (q (q (q (q (q (q (w 0x28e29e866a812f 0x1a7a05bc22d0055 0x51434f4117895a 0x1a4a007c00f0d56) (w 0x26e20a2c6e5069e 0xa04175416188e2 0x49451a41bd881a 0x236c1a98728824b)) (q (w 0x1b0a0e9c70f0c9e 0x74c307872d018a 0xddc22f8601103a 0x19ac327870f086e) (w 0x14f4344871f0e42 0x1144227844b001a 0x74e01680b70282 0x1ca42f2807b0209))) (q (q (w 0x1cb40b888db071a 0x17c10580c50526 0x3cc1bb860f0d86 0x19ac013864f0e1e) (w 0x113c225871f0e42 0x74c05b814108a2 0x31629e802d001a 0x4161b7803f031d)) (q (w 0x206c01f82e10379 0x17c03d84fa807f 0x1b0c38f864f0e1e 0x17f4400853d0e52) (w 0xfb40a0844b08c2 0xfc307884f020a 0x58406280b70822 0x3422784510aca)))) (q (q (q (w 0xfe2278a0b005a 0x25c119819f03d9 0x8e4227802701ce 0x14f401f802d03d6) (w 0x113c0c681ec807f 0xfe01f800100f7 0x524079805300fd 0x9c21884370186)) (q (w 0x98c092800680a7 0x5840f68a2f0312 0x113c013856508a2 0x155418189f680ff) (w 0x9bc263849500ee 0xd2c1ba8325044a 0x25c0298729041a 0x1c3c03f8173039e))) (q (q (w 0x1c7c3908015004e 0x3407385410d4a 0x114401680b7007e 0x28c29e844b089e) (w 0x1ec05b844f0002 0xfe29c894a802b 0x542029c2950fb1 0xaec21f81230436)) (q (w 0x9ec01f855b0fb2 0x5ec23b847102fa 0x55a03dc47505d2 0x1c9203fc47708e2) (w 0x111403f853d0a2e 0x1b843ec82ad0f96 0x1ee17482e700f6 0x4fc38a82af0e61))))) (q (q (q (q (w 0x169419985e30bd2 0x604176813b02fe 0x11dc238848d0916 0x5dc4bf873908e6) (w 0x1ec3a3817b02fa 0x11c44af8743035e 0x5ec00086e108ea 0x48c278815080ff)) (q (w 0x156c3ec82bb087e 0x11dc238817d00fe 0xaa423a82e902f6 0x26fa03fc47308e2) (w 0x11c415440978862 0xfc03f40a388e6 0x19cc086868e807f 0x5dc4bf8143027a))) (q (q (w 0xfc39c817b02fa 0x17040298a4e80ff 0x294c1f680af0c0e 0x1c942f4871500fe) (w 0x55c29c853d0e9e 0x1ce4239847708e2 0x5f40bb897f007e 0x403d874702f6)) (q (w 0x1e8201fc02d0146 0x98c0d4405381ca 0x1fe1f681c680f7 0x1dfa051c03f05d5) (w 0xfc00540c3807e 0x31601f892e8017 0x52a079c03f0969 0xfc0c34105807e)))) (q (q (q (w 0x49601f81948247 0x90208dc03f0235 0xfc520413f807e 0x54601f85da8297) (w 0x21f20abc03f0389 0xfc0d84161807e 0x35601f80d482e3 0x1a042c03f0109)) (q (w 0xfc0fb4007807e 0x5de01f827082e7 0x7e2041c03f0105 0xfc00c417b807e) (w 0xfe01f80728033 0x5fc25180190105 0x660c58175069a 0x1d941ba813d1059))) (q (q (w 0x10c421f87050d0a 0x1e82039c2d305a2 0x212437f417d8536 0x131c039810a830f) (w 0xb437582d70966 0x1c143b285df0c22 0x7d20cac2d105a6 0x64418780a301b6)) (q (w 0x2d419583350b72 0x25401481d1034e 0x61c0ca870709d6 0x1c24380853b0e1a) (w 0x1cc1d7842a8053 0x1c241cd802d0dd6 0x1ce0148069089e 0x16e419883af01ed)))))) (q (q (q (q (q (w 0x1cc37f81b300fa 0xa611b802900d2 0x23fc039c53b0e01 0x12740bf407d8e1a) (w 0x1fc448407d80fa 0x205c3828375002e 0xb437582d305a2 0x6e4075807d0e12)) (q (w 0xfc4448407f8aca 0xb443828375002e 0x1c2401686eb05a6 0x58a06dc66700fa) (w 0xa403f808f090a 0xa5c06d407f91fa 0x1fe03f870101d6 0x1fc07bc0bb0dfd))) (q (q (w 0x1c34068807280ff 0x49a039c1db00fe 0x1c0406d8147017e 0x29bc07286850f32) (w 0x1d942ef85f10846 0xb5416982d10e0a 0xa438180730dae 0x1fe03e870901ee)) (q (w 0x1c3451d80df02e1 0x51c05f811503de 0x10c438080db0a76 0x3a434280e5083a) (w 0x1cc36b82d50846 0x177c2f880290e06 0x3dc03f805b06be 0x1c3206dc2d305a2)))) (q (q (q (w 0x8641f683fd038e 0x36c0718667002e 0x39407486850e0a 0xd7c2ef85f10846) (w 0x1b5c07b807f00b6 0x1c0c03e870900e6 0xb5416982d10052 0xb1a00bc02d0dd6)) (q (w 0x1bac108808701ae 0x17942c385c1005a 0xa616982d106be 0xa4039c67d0e11) (w 0x192c1bb8891089e 0x16c33381330292 0xb443cc80e30256 0xa6068844f05a6))) (q (q (w 0x215c01181e507d1 0x3c4077826b0b72 0x344227801701ea 0x1c02011c0f70052) (w 0x1c1400b80230a7a 0xa629e80168047 0xe343c9805b07fd 0x86410685e507da)) (q (w 0x1bac16982d10eca 0x1afc068844f005a 0x1ce22780731466 0x1c243b289110505) (w 0x1cc36b829b11fe 0x1c0416982d10dfe 0x8c342813d0052 0x8e382802d0dd6))))) (q (q (q (q (w 0x18940a880a90b71 0x14e4386802300c2 0xa438080d1002e 0xa438080d104ce) (w 0x5bc305869e802f 0x58428540238382 0xa5405587c28053 0x6bc19080470ac2)) (q (w 0x5d437e4047882e 0x5ac37782950a76 0x105c02384310026 0xd540d786830642) (w 0x17dc05e86f2808f 0x11c26380330c2a 0x1b92023c6830642 0x1ac0984061825a))) (q (q (w 0x1ce08080cf00d7 0x1f60a4821f0bad 0x2400281c11355 0x18ba03fc0c701de) (w 0x5ec4a84087826a 0x1e2051c44f0146 0x59a03cc2ff0322 0x135404d832f0386)) (q (w 0x25408780a3068e 0x283a03cc07909d6 0x54c230409b8c7a 0xfc423040a38bca) (w 0x23405683268153 0x191406e80ed02ae 0xe9c0a780f2811b 0x24046853d0e52)))) (q (q (q (w 0x66412a408d8c8a 0x17042be82c50586 0x12606e80488157 0x35e39e819b0309) (w 0xfb4467808b0095 0x2343c486930df2 0x2972032c73d00ca 0x3b40e58245042a)) (q (w 0x36e004800504ce 0x233c14a828f0095 0x1be40048005044e 0x23439e87890d26) (w 0xfb41ca814481bb 0x99c06d80ed0396 0x213c032872901ba 0x1ccc00480050fe6))) (q (q (w 0x4cc05c80310df2 0x1cf421788a9029a 0x8fc4354065811a 0x1f44303804b01d2) (w 0x20422f812d00c2 0x1a4c3c48065031e 0x4cc0a681310e7a 0x1401888a9085e)) (q (w 0x2e404687330012 0x29405c8266800b 0x113c0aa4005800a 0x240c681fc8013) (w 0x1172002c0050056 0x87a004c78906fa 0x66c004402b8266 0x28cc03f40318e7a)))))))) (q (q (q (q (q (q (w 0x462030c0bb089e 0x184032c7290a7a 0x29bc22781a480c3 0x1ccc39e80310012) (w 0x13042fb87b70d26 0x1401680c70096 0x18434980e904f6 0x1b92002c08d0e66)) (q (w 0x1603280050116 0x1732004c0ed04cd 0x5c2e74031802e 0x12e2278136802f) (w 0x32030c44703f5 0x113c27c4065805a 0x8e01680228103 0x262045c44f0369))) (q (q (w 0x284133408d8416 0x1bda00fc0eb003e 0xc1c03b409990be 0xb1416380af04ae) (w 0x12ba03bc5bb0bfa 0x23e41f740a183d2 0x113c08f40b98406 0x197c35540db843e)) (q (w 0x113c13d893f132a 0x6c13540818102 0x7941f5401b819e 0x4ba06ec44f0f5e) (w 0x33c099844f0036 0x8406481d68037 0xb4355869f0286 0x32609984ed0036)))) (q (q (q (w 0x113c09980c103b1 0x4cc2e28140819f 0x32601680c9019e 0x4a403381170d55) (w 0x32410281390182 0x13b400d802d089e 0x45c2b540c98266 0x13b406480ff01ea)) (q (w 0x32600d802d0266 0x14e4103813d0d2d 0x41c0538905080e 0x33e01682050192) (w 0xfac4c68487006d 0x113c09980cf006f 0x29c05282050182 0x33e064802d020e))) (q (q (w 0x29c052844f006d 0x241420387410a72 0x4cc08380a7019e 0xb410280c10192) (w 0x30422781330256 0x4ba01bc02d040a 0x4e4060803700ce 0xb4099844f040a)) (q (w 0x3a052c07d006f 0x884016801b0056 0x5040608133089e 0x3e01b80a5005a) (w 0x2e15c82b70015 0x30404082910255 0x4cc22782050272 0x6e007801b005a))))) (q (q (q (q (w 0x50406d81430461 0x3c00d810d0042 0x5c2007c133005a 0x6e2278229045e) (w 0x273a012c1990049 0x5422783ed038e 0xde22780e68057 0x129c22e8295009d)) (q (w 0xc840ad8689086e 0x1cb4015804d0e4e 0x9c075802d0dde 0x4438f8357089e) (w 0x162008c037089e 0x22c00384d7037e 0xc22781a30086 0x20614c82c4809f))) (q (q (w 0x5c018857711f2 0x117419e83730866 0x9cc2dd85fd0152 0x98c4c3401784de) (w 0x118c03381270352 0x234507865903e2 0x145400b87770c7a 0x114422785650002)) (q (w 0x4443aa86b70e9a 0x4642e380030d2e 0x86417684f48117 0x1d64036809f027e) (w 0x183c50280750402 0x171c2b2818d007e 0x1efc05e403f8232 0xfc000808b002e)))) (q (q (q (w 0x1adc3a687550642 0x11ac08c85c7009e 0x113c3ed84510952 0x2431540178a76) (w 0x13c07c83c50f8e 0xac01f400988a2 0x2e41db8030807f 0xb1c06c845d067a)) (q (w 0x16ec2c485fd11e2 0x1964263811a8063 0x1ddc31e808d0066 0x7cc0bb83030062) (w 0x26a018c6b70e9a 0xf7c51885bb08c6 0x113c2b282950016 0x46401885c70006))) (q (q (w 0x1454069875908a2 0xc84015803f0002 0x17bc04340038eaa 0x6c02e400b817a) (w 0x48424b86591412 0x1d64218836f06ee 0xf54069821d1122 0xfc001800107a6)) (q (w 0x1d54190800b0d2e 0x12a4235853b0012 0x5c22787db08a2 0xdc008802d001a) (w 0x6c01440038056 0x12cc01d80b1098e 0x200431e81790ece 0x17f432c839107a2)))))) (q (q (q (q (q (w 0x10dc22e85211256 0x4190815b0d2e 0x12a40268a050eaa 0xac2b2853b08d6) (w 0x23c23180eb08a2 0xdc0088003089e 0x113c3c740038896 0x22001c0030013)) (q (w 0x109400180650286 0x8ac06f4003889e 0x26001844f015a 0x1c40d3806d11ad) (w 0xc0ff80090296 0x19f4001c0b7002a 0x2e001899a8013 0x1dc27f400d8002))) (q (q (w 0xc022401186ea 0x6b426b8058802b 0x6040c4813b000e 0x188400840078346) (w 0x159a008c5bb0102 0x1e4401340178006 0x57409d86ae8037 0xae21b81dc8053)) (q (w 0x37c09081ff02e5 0xce15b81728063 0x2d4195817b038d 0x13ac04a81d1034e) (w 0xee30380a2806f 0x10c421f81b70ee9 0x238c24a8234807f 0x42c51f8295098e)))) (q (q (q (w 0x83401f80df0316 0x216c00583ed0002 0x88a000c0ad038e 0xc216400b801e) (w 0xfe001812e801f 0xe6a022c0030261 0xc4ac404d8006 0x17600180c4809f)) (q (w 0x27ea032c0030209 0xc08e406d8006 0x1d6001860a80e3 0x1ec203bc0030ba9) (w 0xc0e040818006 0x22e001842e810f 0x5ba04dc0030399 0xc46f409f8006))) (q (q (w 0x29600187a28147 0x1ca011c0030045 0xc03f40738006 0xe001806a80ff) (w 0x242035c1eb0c6d 0x7ac0b4409183d6 0x2c60f58102814f 0x1fa017c1eb005d)) (q (w 0x34c36c407f83d6 0x57c01440b58dca 0x1edc04b810a8053 0x293c0ac85bf098e) (w 0x62c02a8174812f 0xafa02ac097052a 0xb404c4097841e 0x1aac03a868c8133))))) (q (q (w 0x2ac30340b78282 0x12607680488157 0x5b442d82170065 0xce0568125010a) (w 0x5407086390275 0x1adc10680110eee 0x6ec29c82070dd2 0x34405d800d005a)) (q (w 0x3c1d38208810b 0x3ec061879900ba 0xc6c18a87bc8173 0x9b419086830046) (w 0x1bdc04c80b90de2 0x64c37686d5002a 0x344052802d0176 0x2e6042800d103e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,338957629248291103467426804148650350436384),(1,84672462856327),(2,16107331696),(3,91282570102782963697066031),(4,241),(5,942113),(6,46),(7,120960977551514),(8,68457675951879373899496864219983527968),(9,995415378846400626),(10,235),(11,238),(12,16711647346),(13,1117010368218480704),(14,1945599024791339022),(15,12617998450),(16,105563317084184),(17,10537279552),(18,1360118426701742121),(19,14362820694),(20,1360219033223684131),(21,29319808766378283138105373),(22,193),(23,594281949061138224590182801450),(24,136903962894450),(25,136899735003250),(26,11585302961049959882794),(27,136904970035314),(29,130567567578587403869487118),(31,10738647182),(33,8670933598224585375858),(34,10335993998),(35,3894608915651711632163347192307759),(36,136903895703666),(37,118761685409906),(38,14430126215),(39,84671925928022),(40,8855364976076176875535),(41,46848273857044879218393120),(42,616528598119379447088528351264),(43,100953275899619970961244239),(44,129758144053362),(46,120410617741466),(48,986407080079573106),(50,986398279892820082),(52,120410953375858),(53,1053958323831988271),(54,1310867),(55,279805884528870633537433624608),(56,1310858),(57,986406528444670087),(58,10537279627),(59,10738606215),(60,129207045898354),(61,68312352552504825348243570),(62,14429692049),(63,113260234956847),(64,10738679961),(65,1121517817613090930),(66,74961333753791464132583456),(67,10537296017),(68,6125535305539773151177804836323362),(69,10537353369),(70,11142189240628413808657),(71,1017933376915988594),(72,968361890613870639),(74,15772442738),(75,91278068826993755846729745),(76,1053944571681431595),(77,579422134970316159343226077299),(78,9150422813657874776121),(79,10537279623),(80,2039977),(81,10738671758),(82,136903627710614),(83,70729060223373990318620719),(84,12986944724889504055321),(85,7159972870643540563699784502034464),(86,16712114290),(87,12987016787981637378080),(88,1053962721878499375),(89,45337116582520545368948768),(90,39881018510468842743428384800391946272),(91,58034047809299827407462428),(92,594276205482493589775737946144),(93,207),(97,14832853192),(105,279803768576604373966018437152),(106,12550733963),(107,871582331102155829526009708623),(110,8043748798918967836787),(112,9150639005135377129515),(115,16644751475),(117,12550824050),(125,986393881913376832),(137,34155991687204313848209440),(145,986406526230118514),(156,105563586428961),(157,11142342363015744405542),(160,105563317993505),(177,12550717554),(178,9799024774),(190,19647221500734295821754394),(193,11143157505202449629224),(197,136903963148402),(199,131955220938833),(201,8855365002463449587776),(206,16711639206),(208,109962371203209),(213,34156102300112013117218848),(219,7600923335263932358715),(221,136353267212366),(227,16711876722),(228,8855491099955487432747),(234,12987485171139580911648),(237,12550586482),(239,124807254859944),(240,963872582959571002),(241,981870487116668955),(243,8634004010904221769771),(248,1116981226327212048),(258,105563586494497),(259,136352327688256),(265,136905238446247),(277,1121530462466654360),(285,14362820723),(297,57491443542417847953778846112267059206),(319,264946674421302480245042307086),(394,7600923328665922953231),(397,1080969473349263407),(403,136355549724784),(404,111225344855148633803726895),(424,119311374590104),(454,1950141105245118478),(471,120410952917126),(482,11476852874),(483,118210050703507),(505,136349643120727),(517,1080962878159519856),(567,8043708243427744768027),(574,11584848044703789326362),(591,14497276039),(596,136353804828750),(608,1927623107913670682),(622,136355548913776),(674,36574175444396339576037408),(676,1020099166546597742856454406176),(693,120406926213216),(701,1932159145617358880),(702,3547451),(717,3350823),(727,3383611),(730,8855301932278463569979),(736,3547457),(739,1196170),(741,224308426063958),(763,3514715),(765,1080944184179867760),(802,1269907),(844,12987052816778589241376),(847,864771402066083904),(856,1099010266179010764),(955,3383599),(960,136355146186839),(964,8855419025868775497821),(967,16644751456),(970,11142315338119512449038),(972,14429667470),(976,19647258443765338347929626),(981,136904768675993),(995,1228935),(999,3547439),(1011,2892079),(1022,19647258394225192422604814),(1038,3481969),(1039,135),(1059,120409074057386),(1064,1080943079768596527),(1069,16712106153),(1084,118211594469526),(1136,29319808829428677921341469),(1137,16712007861),(1172,10134569046),(1176,1360178899908419598),(1182,121510732496924),(1234,118207299010694),(1235,118207299068047),(1269,12685058198),(1314,98967590600800),(1319,11806425149670160719904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2531749 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x3c1d380411349 0x3e3cc80c300ba 0x29440f8041875e 0x1b6202ec0d1010a) (w 0x5a042c0bb03ce 0x34413580dd0912 0x2140db87a0817b 0x2ec01686d908de)) (q (w 0x15e0ea80568183 0x16c1c685e50c0e 0x3041ba86450f32 0x2ec00a80bd00fe) (w 0x7205ec20d01a2 0x17405e401d871a 0x17611d800d0172 0x16c4d3831b0719))) (q (q (w 0x17426e40b981a2 0x13042bd8092817b 0x16d43c480e50072 0x21444d3807d0f32) (w 0x34400286f90406 0x63c028801c8073 0xfec12940938e32 0x130447080630bee)) (q (w 0x1a4c3c480e50ffa 0x269c03e87990b6a 0x19dc0d080390126 0x37417684810f56) (w 0x2942fd80410e66 0x3441358181103e 0x1be43a286af001a 0x1c6400286e5005a)))) (q (q (q (w 0x8ec05e805d0176 0x3e2b5800e8073 0x63c329805f0039 0x7639e820d0e26) (w 0x1e840d780150e75 0x10634681e30536 0x1f406e82ed0039 0x294007804100fe)) (q (w 0x34429c8741103e 0x1bcc10680bb0dbe 0x3401c873d005a 0x51c023400f8476) (w 0x127c33286f10122 0xfb41fe804b00c2 0x7606880790dee 0x1a4091804d075d))) (q (q (w 0x8c02386f10073 0x181c3e780970c92 0x1e437b801d015e 0x1b5437686fd01a2) (w 0x48a00ec0bb005a 0x1f406081b700a6 0x1c740428545031e 0x83405d802d0db2)) (q (w 0x3400e80d100f2 0x65c0894041801e 0x1ddc0c1813b004a 0x172c07080110b36) (w 0xdd42a286e90d6e 0x83406880790082 0xf2c006800f003a 0x960688038803b))))) (q (q (q (q (w 0x8c18d831504fd 0x943788039808e 0x64c06880790dee 0x2ec01686d50dda) (w 0x83401880c08083 0x1e400980550063 0x7402080d1004a 0x4e00780bb001a)) (q (w 0x11200dc02d0036 0x1a7c07d801d80ce 0x64401a80028083 0x15f404b86490082) (w 0xfb405786070f9e 0xdc37b8049038e 0x3400780370132 0xb405d86ed0daa))) (q (q (w 0xe436a40038036 0xd601680bb0dda 0x3c01a80150ded 0xb405d8193001a) (w 0xd4404186b0806b 0xc05f80ad038e 0x6c01a86f1006e 0xe009800f005a)) (q (w 0x191a00dc0bb0951 0x16c02f803f029a 0x27434c8607071a 0x2ec37481e1016a) (w 0x6c1ba820d004e 0xd600680130006 0x1140f880e508f9 0x1e54046805b007e)))) (q (q (q (w 0x1d5400887770b5e 0x83429d86b701c2 0x152435b80108073 0x1c021401186ea) (w 0x1ddc01c80bb0f8e 0x9c00780350022 0x4c001801b041a 0x1643c04007801a)) (q (w 0x131c04481ad035e 0xa419482570532 0x17043e7881d149e 0x274303860108da) (w 0xfcc06980af00de 0x6c1ba8007017e 0x8340098027001e 0x8aa003c00d0006))) (q (q (w 0x406080310066 0xb436c8015015a 0x834009800f0176 0x154003800d0006) (w 0x3c0068003000e 0xc6c028827e8003 0xac349807d031e 0x1ccc3a881c90642)) (q (w 0x1be4068802500f2 0x2ec38c86e5005a 0x400783270007 0x3fc00e4007801a) (w 0x1441c6803a8023 0x1c64016818f0636 0x3400180270176 0x171a009c00f0002)))))) (q (q (q (q (q (w 0x4c00080050022 0x27c03a85fa8023 0x724190802b0d26 0x4439980150ea2) (w 0x1b9401686f90026 0x405d8719000a 0x1ec0214011801a 0x2aa009c095006e)) (q (w 0x10c420580d7039e 0xd4425186b111c6 0x2b40e3806510b6 0x1b9401686f90e8a) (w 0x4c0e480bf0e32 0x3405d80070006 0x3342fd80ff001e 0x16d400080050022))) (q (q (w 0x6e00086e5005a 0x195405487e70119 0xaa00ec719031e 0x1a4c00d87330642) (w 0x1d440e4801d00ea 0x2fc2fd86770026 0xc0138011019a 0x1438c800d000e)) (q (w 0xb400086f90dca 0x5f2000c00f0176 0xbc03e868d03c6 0x9403c873b035e) (w 0xe39e820d01a2 0xb4379800d0f1e 0x2ec00780010dbe 0xa6c49e818a800f)))) (q (q (q (w 0x1cec0d780b3052a 0xae40f14011806e 0xa544f58a450f42 0x1bcc056801910b6) (w 0x1b7c39d81af005a 0x1b7c0078011002a 0x1bcc39e800d041a 0x46003802d0002)) (q (w 0x1cec0d582950031 0x4406680c70026 0x1cf40068003000e 0x3c00086df0de6) (w 0x592000c0bb005a 0x204051806d007a 0x8c0a180b68007 0x841028109010e))) (q (q (w 0xe09980770006 0x50404580f100e1 0x4cc01680030272 0x404000c0090002) (w 0x1e07e80008007 0x2007c0eb0001 0x58c000401180d6 0x6605380008027)) (q (w 0x200dc3c70001 0x77c000401d81aa 0x8e0ce80008043 0x2012c1db0001) (w 0x23c00040278162 0xae42380008053 0x2017c0730001 0x84c0114001803e))))) (q (q (q (q (w 0x21e200fc0af07da 0x32c008801b0912 0x1f3c49880228023 0x6e106801f0c0e) (w 0x9c04d802f0031 0x37200cc00d0006 0x444d2801f85fe 0x13c32285c68047)) (q (w 0x1bbc390801b00b6 0x64011870f0e52 0x34050801d1252 0x6a00cc017002a) (w 0x1bbc390864f00be 0x171a00dc70f0e52 0x28400e801b0022 0x640068015002e))) (q (q (w 0x83400240118a7a 0x16c068838d0172 0x2c05d8010800b 0x15a00ac2070023) (w 0x1794303874106ea 0x1e6400285390376 0x4400680e701a2 0x2ec00884dd002a)) (q (w 0xc322801e800b 0x19140b280e7019a 0x2c0088005000e 0x92001c02d0012) (w 0xf14012400581a2 0x1e001800f0056 0xc00e81890025 0xc0024007800e)))) (q (w 0x40c48020800b 0xc00280290026 0xe 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h79 h91 h92 h95 h97 h112 h115 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2531749 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1181 u95 95),Z2253,Z3761⟩,⟨Z349,(R (R Z1470 u31 31) u61 61),(R u115 Z2630 115),Z3945⟩,⟨(R u79 Z660 79),(R Z1794 u97 97),Z2897,Z4081⟩,⟨Z917,Z2040,Z3385,Z917⟩⟩,⟨⟨(R u65 Z129 65),Z1217,(R (R Z2300 u47 47) u61 61),Z3826⟩,⟨(R u65 Z446 65),Z1528,(R u115 Z2680 115),Z3991⟩,⟨(R u79 Z754 79),Z1866,(R (R Z2960 u123 123) u125 125),(R Z4115 u112 112)⟩,⟨(R u82 Z999 82),Z2096,Z3538,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1259 u27 27),(R u126 Z2374 126),Z3896⟩,⟨(R u79 Z545 79),(R (R Z1628 u31 31) u64 64),(R Z2748 u125 125),Z4022⟩,⟨Z795,(R u34 Z1922 34),Z3071,(R Z4139 u112 112)⟩,⟨Z1063,(R u98 Z2154 98),Z3619,Z1063⟩⟩,⟨⟨Z316,(R u82 Z1334 82),(R (R Z2460 u47 47) u64 64),Z3922⟩,⟨(R Z614 u92 92),(R u98 Z1736 98),Z2802,Z4058⟩,⟨(R u18 (R u1 Z838 1) 18),Z1999,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),Z2205,Z3684,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1189,Z2265,Z3773⟩,⟨Z379,Z1479,(R u115 Z2639 115),Z3950⟩,⟨Z671,(R u34 Z1815 34),(R Z2907 u128 128),Z4095⟩,⟨(R u115 (R u91 Z952 91) 115),Z2056,Z3432,(R u115 (R u91 Z952 91) 115)⟩⟩,⟨⟨Z184,Z1224,(R Z2323 u125 125),Z3832⟩,⟨(R u65 Z452 65),Z1534,Z2690,Z3998⟩,⟨(R u79 Z772 79),Z1882,Z2994,Z4120⟩,⟨(R u82 Z1012 82),Z2106,Z3553,(R u82 Z1012 82)⟩⟩,⟨⟨Z247,(R u91 Z1273 91),(R u127 Z2422 127),Z3903⟩,⟨(R u79 Z551 79),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2756,Z4026⟩,⟨(R u79 Z805 79),(R u98 Z1942 98),Z3091,Z4147⟩,⟨Z1070,(R u98 Z2163 98),Z3635,Z1070⟩⟩,⟨⟨Z329,(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z2539 u97 97),Z3928⟩,⟨Z628,(R u98 Z1742 98),(R u127 Z2841 127),Z4063⟩,⟨(R u82 (R u65 Z864 65) 82),Z2008,Z3317,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1126,(R Z2221 u123 123),Z3706,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1202,(R Z2272 u112 112),Z3803⟩,⟨Z400,(R (R Z1497 u95 95) u125 125),(R (R u115 Z2645 115) u123 123),Z3956⟩,⟨Z718,(R u98 Z1829 98),(R u59 Z2926 59),Z4104⟩,⟨(R u115 (R u91 Z963 91) 115),Z2064,Z3495,(R u115 (R u91 Z963 91) 115)⟩⟩,⟨⟨Z194,Z1228,Z2329,Z3856⟩,⟨Z498,(R u126 Z1539 126),Z2710,Z4010⟩,⟨(R (R u79 Z776 79) u95 95),Z1893,(R u126 Z3003 126),Z4126⟩,⟨Z1043,(R Z2115 u97 97),Z3591,Z1043⟩⟩,⟨⟨Z281,Z1286,(R u127 (R u79 Z2428 79) 127),Z3908⟩,⟨(R u91 (R u79 Z557 79) 91),(R u34 (R u1 Z1663 1) 34),(R u126 Z2781 126),Z4031⟩,⟨(R u79 Z811 79),(R u98 Z1950 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4158⟩,⟨(R u18 Z1081 18),(R u59 Z2184 59),Z3644,(R u18 Z1081 18)⟩⟩,⟨⟨(R u79 Z334 79),Z1407,(R u98 (R u82 Z2577 82) 98),Z3932⟩,⟨(R u79 Z646 79),Z1764,(R u127 (R u115 Z2849 115) 127),Z4069⟩,⟨(R u82 Z902 82),Z2013,Z3323,(R u82 Z902 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2230,Z3735,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1213,Z2283,Z3813⟩,⟨(R u1 Z423 1),Z1502,Z2665,Z3981⟩,⟨Z722,(R u98 Z1839 98),Z2947,Z4110⟩,⟨(R u18 Z981 18),Z2083,Z3505,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1232,Z2344,Z3868⟩,⟨(R u79 Z539 79),(R u126 Z1546 126),(R (R Z2726 u55 55) u61 61),Z4014⟩,⟨Z791,(R Z1901 u97 97),(R u63 (R u59 Z3019 59) 63),(R Z4134 u112 112)⟩,⟨Z1053,(R u98 Z2145 98),Z3613,Z1053⟩⟩,⟨⟨Z293,(R u82 Z1319 82),(R (R Z2456 u47 47) u64 64),Z3916⟩,⟨Z588,(R u34 Z1719 34),(R u126 Z2793 126),Z4053⟩,⟨Z820,(R (R Z1979 u47 47) u55 55),(R u126 Z3222 126),Z4163⟩,⟨(R u18 Z1095 18),Z2197,Z3663,(R u18 Z1095 18)⟩⟩,⟨⟨Z342,(R Z1418 u27 27),(R u115 Z2621 115),Z3937⟩,⟨(R u79 Z656 79),(R u115 Z1789 115),(R (R Z2880 u55 55) u64 64),Z4075⟩,⟨(R u82 Z910 82),Z2021,Z3335,(R u82 Z910 82)⟩,⟨Z1162,Z2240,Z3741,Z1162⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,Z2257,Z3762⟩,⟨Z353,(R (R Z1471 u31 31) u61 61),(R u115 Z2632 115),Z3946⟩,⟨Z663,Z1799,Z2898,Z4083⟩,⟨(R (R Z941 u27 27) u51 51),Z2043,Z3388,(R (R Z941 u27 27) u51 51)⟩⟩,⟨⟨(R u65 Z130 65),Z1218,(R (R Z2302 u47 47) u61 61),Z3829⟩,⟨(R u65 Z447 65),(R u126 Z1530 126),(R u115 Z2681 115),Z3994⟩,⟨(R u79 Z757 79),Z1867,(R (R Z2961 u123 123) u125 125),Z4116⟩,⟨(R u82 Z1000 82),Z2100,Z3540,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u91 Z1262 91),(R u126 Z2375 126),Z3899⟩,⟨(R u91 Z546 91),(R (R Z1629 u31 31) u64 64),(R Z2750 u125 125),Z4023⟩,⟨Z796,(R u98 Z1932 98),(R u59 Z3079 59),Z4144⟩,⟨Z1064,(R u98 Z2157 98),Z3620,Z1064⟩⟩,⟨⟨Z319,(R u91 Z1381 91),Z2488,Z3924⟩,⟨(R Z616 u92 92),(R u98 Z1737 98),(R u127 Z2834 127),Z4060⟩,⟨(R u18 (R u1 Z840 1) 18),Z2005,(R (R u126 Z3229 126) u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1113 82),(R Z2217 u123 123),Z3686,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1190,Z2269,Z3774⟩,⟨Z385,Z1490,(R (R u115 Z2641 115) u123 123),Z3951⟩,⟨Z691,(R u98 Z1826 98),(R Z2909 u128 128),Z4097⟩,⟨(R u91 Z960 91),(R Z2058 u112 112),Z3488,(R u91 Z960 91)⟩⟩,⟨⟨Z185,Z1225,(R Z2325 u125 125),Z3850⟩,⟨Z455,(R u126 Z1535 126),Z2691,(R Z4000 u112 112)⟩,⟨(R (R u79 Z773 79) u95 95),Z1886,Z2995,Z4121⟩,⟨(R Z1021 u92 92),Z2109,Z3560,(R Z1021 u92 92)⟩⟩,⟨⟨(R Z272 u2 2),(R u91 Z1274 91),(R u127 (R u79 Z2424 79) 127),Z3904⟩,⟨(R u91 Z554 91),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2757,Z4027⟩,⟨(R u79 Z806 79),(R u98 Z1943 98),Z3111,Z4148⟩,⟨Z1072,Z2170,Z3637,Z1072⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨Z637,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 (R u115 Z2843 115) 127),Z4065⟩,⟨(R u82 (R u65 Z866 65) 82),Z2009,Z3318,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1129,(R Z2222 u123 123),Z3716,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1210,(R Z2274 u112 112),Z3806⟩,⟨Z402,(R (R Z1499 u95 95) u125 125),(R (R u115 Z2646 115) u123 123),Z3957⟩,⟨Z719,(R u98 Z1836 98),(R u59 Z2927 59),(R Z4105 u112 112)⟩,⟨Z970,Z2070,Z3496,Z970⟩⟩,⟨⟨(R u1 Z205 1),Z1229,Z2330,Z3857⟩,⟨(R Z509 u66 66),(R u126 Z1541 126),(R (R Z2721 u55 55) u61 61),Z4011⟩,⟨Z777,Z1894,(R u126 Z3004 126),Z4129⟩,⟨Z1048,Z2117,Z3594,Z1048⟩⟩,⟨⟨Z287,Z1288,Z2446,(R Z3909 u112 112)⟩,⟨(R u91 Z558 91),(R u34 (R u1 Z1666 1) 34),Z2783,Z4032⟩,⟨Z814,Z1955,(R (R Z3121 u92 92) u123 123),Z4159⟩,⟨(R u18 Z1083 18),(R u59 Z2186 59),Z3647,(R u18 Z1083 18)⟩⟩,⟨⟨(R u79 Z335 79),Z1411,(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨(R u79 Z647 79),(R Z1770 u51 51),(R u127 (R u115 Z2850 115) 127),(R Z4070 u112 112)⟩,⟨(R u82 Z906 82),Z2016,Z3325,(R u82 Z906 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2233,Z3737,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1214,Z2294,Z3816⟩,⟨(R u1 Z424 1),Z1503,(R Z2671 u51 51),Z3982⟩,⟨Z723,(R u98 Z1841 98),Z2948,Z4111⟩,⟨(R u18 Z984 18),Z2088,Z3506,(R u18 Z984 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1233,(R u126 Z2361 126),Z3875⟩,⟨(R u91 Z541 91),Z1547,Z2730,Z4018⟩,⟨Z792,(R Z1903 u97 97),(R u63 (R u59 Z3024 59) 63),(R Z4136 u112 112)⟩,⟨Z1057,(R u98 Z2148 98),Z3614,Z1057⟩⟩,⟨⟨Z300,(R u82 Z1323 82),(R Z2457 u47 47),Z3918⟩,⟨Z598,(R u34 Z1720 34),(R u126 Z2794 126),Z4054⟩,⟨(R Z829 u112 112),(R (R Z1982 u47 47) u55 55),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4165⟩,⟨(R u82 Z1103 82),Z2198,Z3665,(R u82 Z1103 82)⟩⟩,⟨⟨(R u79 Z343 79),Z1447,(R u115 Z2624 115),Z3938⟩,⟨(R u79 Z657 79),Z1790,(R (R Z2881 u55 55) u64 64),Z4076⟩,⟨(R u82 Z912 82),Z2025,Z3337,(R u82 Z912 82)⟩,⟨(R Z1177 u95 95),Z2241,Z3756,(R Z1177 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1184,Z2258,Z3763⟩,⟨Z377,(R (R Z1473 u31 31) u61 61),(R u115 Z2633 115),Z3947⟩,⟨Z664,(R u34 Z1801 34),Z2904,(R Z4085 u112 112)⟩,⟨(R u91 Z948 91),Z2047,Z3397,(R u91 Z948 91)⟩⟩,⟨⟨Z159,Z1222,Z2303,Z3830⟩,⟨(R u65 Z449 65),Z1532,(R u115 Z2682 115),Z3995⟩,⟨(R u79 Z763 79),Z1874,(R (R Z2964 u123 123) u125 125),Z4117⟩,⟨(R u82 Z1008 82),Z2102,Z3542,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u91 Z1264 91),(R Z2377 u112 112),Z3900⟩,⟨(R u91 Z548 91),(R (R Z1630 u31 31) u64 64),(R Z2752 u125 125),Z4024⟩,⟨Z797,(R u98 Z1936 98),(R u59 Z3080 59),Z4145⟩,⟨Z1065,(R u98 Z2160 98),Z3632,Z1065⟩⟩,⟨⟨(R Z322 u15 15),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R Z2512 u51 51),Z3925⟩,⟨Z618,(R u98 Z1739 98),(R u127 (R u115 Z2837 115) 127),Z4061⟩,⟨(R u82 (R u65 Z859 65) 82),Z2006,(R u127 Z3260 127),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1115 82),(R Z2219 u123 123),Z3688,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1191,(R Z2270 u112 112),Z3800⟩,⟨Z395,(R (R Z1495 u95 95) u125 125),(R (R u115 Z2642 115) u123 123),(R Z3952 u112 112)⟩,⟨Z701,(R u98 Z1827 98),(R Z2910 u128 128),Z4099⟩,⟨(R u115 (R u91 Z961 91) 115),(R Z2059 u112 112),Z3489,(R u115 (R u91 Z961 91) 115)⟩⟩,⟨⟨(R Z190 u66 66),Z1226,(R Z2326 u125 125),Z3854⟩,⟨Z486,(R u126 Z1536 126),Z2699,Z4008⟩,⟨(R (R u79 Z774 79) u95 95),Z1887,(R u126 Z2997 126),Z4122⟩,⟨Z1023,(R Z2112 u97 97),Z3582,Z1023⟩⟩,⟨⟨Z275,(R u91 Z1277 91),(R u127 Z2425 127),Z3906⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R Z1656 u95 95) u128 128),(R Z2778 u62 62),Z4029⟩,⟨(R u79 Z808 79),(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),Z4149⟩,⟨Z1074,(R u59 Z2173 59),Z3639,Z1074⟩⟩,⟨⟨Z332,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3930⟩,⟨Z638,Z1746,(R u127 Z2846 127),Z4067⟩,⟨(R u18 Z891 18),Z2010,Z3319,(R u18 Z891 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2223,Z3719,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1211,(R Z2275 u112 112),Z3808⟩,⟨Z403,Z1500,Z2647,Z3958⟩,⟨Z720,(R u98 Z1837 98),(R u59 Z2928 59),Z4107⟩,⟨(R u18 Z972 18),Z2076,Z3498,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1230,Z2331,Z3861⟩,⟨(R Z510 u66 66),(R u126 Z1542 126),(R (R Z2722 u55 55) u61 61),Z4012⟩,⟨Z789,Z1898,Z3007,Z4130⟩,⟨Z1051,(R u34 Z2128 34),Z3595,Z1051⟩⟩,⟨⟨Z288,(R u18 Z1290 18),Z2448,Z3914⟩,⟨Z565,(R u34 (R u1 Z1668 1) 34),(R u126 Z2787 126),Z4050⟩,⟨Z815,Z1958,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4160⟩,⟨(R u18 Z1093 18),(R u59 Z2190 59),Z3649,(R u18 Z1093 18)⟩⟩,⟨⟨(R u79 Z340 79),Z1412,(R u98 (R u82 Z2586 82) 98),Z3935⟩,⟨(R u79 Z648 79),(R u115 Z1778 115),(R u127 Z2852 127),Z4072⟩,⟨(R u82 Z907 82),Z2019,Z3327,(R u82 Z907 82)⟩,⟨Z1156,Z2235,Z3738,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1215,(R (R Z2297 u47 47) u61 61),Z3817⟩,⟨(R u65 Z437 65),Z1514,(R u115 Z2678 115),Z3986⟩,⟨(R u79 Z751 79),Z1852,Z2958,Z4112⟩,⟨(R u18 Z985 18),Z2093,Z3517,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1234,(R u126 Z2363 126),Z3881⟩,⟨(R u79 Z543 79),Z1606,Z2733,Z4019⟩,⟨Z793,(R u34 Z1906 34),(R u63 (R u59 Z3030 59) 63),(R Z4137 u112 112)⟩,⟨Z1058,(R u98 Z2151 98),Z3617,Z1058⟩⟩,⟨⟨Z306,(R u82 Z1331 82),(R (R Z2458 u47 47) u64 64),Z3920⟩,⟨(R Z612 u92 92),(R u34 (R Z1729 u2 2) 34),Z2795,Z4055⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1983 u47 47) u55 55),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1107 82),Z2200,Z3680,(R u82 Z1107 82)⟩⟩,⟨⟨Z345,Z1455,(R u115 Z2626 115),Z3942⟩,⟨(R u79 Z658 79),(R u115 Z1791 115),(R (R Z2883 u55 55) u64 64),Z4077⟩,⟨(R u82 Z914 82),Z2028,Z3339,(R u82 Z914 82)⟩,⟨(R Z1179 u95 95),Z2242,Z3758,(R Z1179 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1187,Z2259,Z3764⟩,⟨Z378,Z1478,(R u115 Z2636 115),Z3949⟩,⟨Z669,(R u34 Z1813 34),(R Z2906 u128 128),Z4093⟩,⟨(R u115 Z950 115),Z2053,Z3399,(R u115 Z950 115)⟩⟩,⟨⟨Z173,Z1223,Z2304,Z3831⟩,⟨(R u65 Z450 65),(R u126 Z1533 126),(R u115 Z2683 115),Z3996⟩,⟨(R (R u79 Z771 79) u95 95),Z1881,(R u126 Z2992 126),Z4119⟩,⟨(R u82 Z1009 82),Z2103,Z3543,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u91 Z1265 91),(R u127 Z2420 127),Z3902⟩,⟨(R u91 (R u79 Z550 79) 91),(R (R Z1631 u31 31) u64 64),Z2753,(R Z4025 u112 112)⟩,⟨(R u79 Z804 79),(R u98 Z1937 98),(R u59 Z3081 59),Z4146⟩,⟨Z1069,(R u98 Z2161 98),Z3633,Z1069⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u115 Z2525 115),Z3926⟩,⟨Z624,(R u98 Z1740 98),(R u127 Z2840 127),Z4062⟩,⟨(R u82 (R u65 Z862 65) 82),Z2007,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1120 82),(R Z2220 u123 123),Z3703,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1192,(R Z2271 u112 112),Z3801⟩,⟨Z399,(R (R Z1496 u95 95) u125 125),(R (R u115 Z2644 115) u123 123),Z3954⟩,⟨Z703,(R u98 Z1828 98),Z2912,Z4103⟩,⟨(R u115 Z962 115),(R Z2063 u112 112),Z3491,(R u115 Z962 115)⟩⟩,⟨⟨(R Z191 u66 66),Z1227,(R Z2328 u125 125),Z3855⟩,⟨Z497,Z1538,Z2700,Z4009⟩,⟨(R (R u79 Z775 79) u95 95),Z1888,(R u126 Z2998 126),(R Z4124 u112 112)⟩,⟨Z1038,(R Z2114 u97 97),Z3589,Z1038⟩⟩,⟨⟨Z276,Z1280,(R u127 (R u79 Z2427 79) 127),Z3907⟩,⟨(R u79 Z556 79),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2779 u62 62),Z4030⟩,⟨(R u79 Z809 79),(R u98 Z1949 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4150⟩,⟨Z1076,(R u59 Z2178 59),Z3641,Z1076⟩⟩,⟨⟨Z333,Z1406,(R u34 (R u18 Z2560 18) 34),(R Z3931 u112 112)⟩,⟨(R u79 Z645 79),Z1751,(R u127 Z2847 127),Z4068⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z3321,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1152 u55 55),Z2229,Z3733,(R Z1152 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1212,Z2276,Z3809⟩,⟨Z404,Z1501,Z2664,Z3959⟩,⟨Z721,(R u98 Z1838 98),Z2946,Z4109⟩,⟨(R u18 Z974 18),Z2077,Z3500,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1231,Z2333,Z3866⟩,⟨Z512,(R u126 Z1545 126),(R (R Z2724 u55 55) u61 61),Z4013⟩,⟨Z790,(R Z1900 u97 97),Z3015,Z4131⟩,⟨Z1052,(R u34 Z2135 34),Z3596,Z1052⟩⟩,⟨⟨Z289,(R u18 Z1299 18),Z2453,Z3915⟩,⟨Z585,(R u34 (R u1 Z1669 1) 34),(R u126 Z2788 126),Z4051⟩,⟨Z817,Z1962,(R u126 Z3221 126),Z4162⟩,⟨(R u18 Z1094 18),(R Z2192 u47 47),Z3651,(R u18 Z1094 18)⟩⟩,⟨⟨(R u79 Z341 79),Z1413,(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨Z652,(R u115 Z1780 115),Z2859,Z4074⟩,⟨(R u82 Z909 82),Z2020,Z3328,(R u82 Z909 82)⟩,⟨Z1158,Z2236,Z3739,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1216,(R (R Z2299 u47 47) u61 61),Z3823⟩,⟨(R u65 Z443 65),Z1527,(R u115 Z2679 115),Z3988⟩,⟨(R u79 Z752 79),Z1854,(R (R Z2959 u123 123) u125 125),Z4114⟩,⟨(R u82 Z997 82),Z2094,Z3536,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1235,(R u126 Z2365 126),Z3895⟩,⟨(R u91 (R u79 Z544 79) 91),Z1620,(R Z2747 u125 125),Z4020⟩,⟨Z794,(R u34 Z1911 34),(R u59 (R (R Z3042 u27 27) u51 51) 59),(R Z4138 u112 112)⟩,⟨Z1059,(R u98 Z2152 98),Z3618,Z1059⟩⟩,⟨⟨Z310,(R u82 Z1332 82),(R (R Z2459 u47 47) u64 64),Z3921⟩,⟨Z613,(R u98 Z1735 98),(R u126 Z2799 126),(R Z4056 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1984 u47 47) u55 55),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1108 82),Z2201,Z3682,(R u82 Z1108 82)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1469 u31 31) u61 61),(R u115 Z2627 115),Z3943⟩,⟨(R u79 Z659 79),(R u115 Z1792 115),(R (R Z2884 u55 55) u64 64),Z4079⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,Z3378,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1180 u95 95),Z2252,Z3759,(R Z1180 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
