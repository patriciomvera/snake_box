import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1779042 : Store4 := (node (node (node (node (node (lf 1138823) (lf 66528306077753) (lf 1138823) (lf 1138823)) (node (lf 127005875298439) (lf 3457359) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 117661569302606) (lf 1630279) (lf 1630279)) (lf 1810651)) (node (node (lf 13624369291) (lf 1794235) (lf 13624369291) (lf 13624369291)) (node (lf 96768768655502) (lf 3408241) (lf 96768768655502) (lf 96768768655502)) (node (lf 1695823) (lf 128657491050586) (lf 1695823) (lf 1695823)) (lf 1892518)) (node (node (lf 1237015) (lf 778303) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 3359103) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 133605092909203) (lf 136355146301546) (lf 133605092909203) (lf 133605092909203)) (lf 7449960527)) (node (node (lf 12550627467) (lf 3506479) (lf 12550627467) (lf 12550627467)) (node (lf 11584834533905444192282) (lf 119858981978166) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 118761685926038) (lf 13651122102529593851954))) (node (node (node (lf 2617368583) (lf 113643749955258445145505848) (lf 2617368583) (lf 2617368583)) (node (lf 7046832169) (lf 3490135) (lf 7046832169) (lf 7046832169)) (node (lf 127007486173319) (lf 136353267253326) (lf 127007486173319) (lf 127007486173319)) (lf 6376054863)) (node (node (lf 11745222795) (lf 14020102025498824769596) (lf 11745222795) (lf 11745222795)) (node (lf 16174686383) (lf 3539313) (lf 16174686383) (lf 16174686383)) (node (lf 100949364644900102929432590) (lf 1917034) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 66528037642313)) (node (node (lf 12282159239) (lf 8658034801) (lf 12282159239) (lf 12282159239)) (node (lf 101167352135846) (lf 3473791) (lf 101167352135846) (lf 101167352135846)) (node (lf 7852433491) (lf 136355683172466) (lf 7852433491) (lf 7852433491)) (lf 7449731119)) (node (node (lf 103364428988556) (lf 3424567) (lf 103364428988556) (lf 103364428988556)) (node (lf 846779546229620890) (lf 131953610063926) (lf 846779546229620890) (lf 846779546229620890)) (lf 8120901719) (lf 68727597867093))) (node (node (node (lf 11208417415) (lf 2072811) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 3514795) (lf 25841409253391) (lf 25841409253391)) (node (lf 126458200121478) (lf 126458199326806) (lf 126458200121478) (lf 126458200121478)) (lf 1769680)) (node (node (lf 13892968591) (lf 1056887) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 3408249) (lf 133602945163411) (lf 133602945163411)) (node (lf 114363102445710) (lf 2064508) (lf 114363102445710) (lf 114363102445710)) (lf 13355938164705535279146)) (node (node (lf 963870385950048390) (lf 3482023) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 1425454) (lf 1515577) (lf 1515577)) (lf 103367511432038939215151174) (lf 111225898279995991998988336)) (node (node (lf 1228942) (lf 3440955) (lf 1228942) (lf 1228942)) (node (lf 4228341815) (lf 113262180548666) (lf 4228341815) (lf 4228341815)) (lf 12765570287955625001034) (lf 8121147447))) (node (node (node (lf 10403045515) (lf 1990875) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 3309929) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410416439435) (lf 136353804124246) (lf 120410416439435) (lf 120410416439435)) (lf 108203214782563847118798886)) (node (node (lf 14161207443) (lf 974943) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 3375485) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 136354877866086) (lf 16174948559) (lf 16174948559)) (lf 7584211047)) (node (node (lf 1532059) (lf 3326247) (lf 1532059) (lf 1532059)) (node (lf 1531963) (lf 136351119769646) (lf 1531963) (lf 1531963)) (lf 119311441748119) (lf 64329148555347)) (node (node (lf 10847144912192706764806) (lf 3293509) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1540280) (lf 131953878499386) (lf 1540280) (lf 1540280)) (lf 14832853147) (lf 7986798679)))) (node (node (node (node (lf 1204359) (lf 113643749955258445950943320) (lf 1204359) (lf 1204359)) (node (lf 100067236438150) (lf 3490127) (lf 100067236438150) (lf 100067236438150)) (node (lf 56630687948871) (lf 119860592590926) (lf 56630687948871) (lf 56630687948871)) (lf 2072797)) (node (node (lf 13624500363) (lf 70926889558125) (lf 13624500363) (lf 13624500363)) (node (lf 96218677297294) (lf 3441009) (lf 96218677297294) (lf 96218677297294)) (node (lf 44535523106831) (lf 133055537627226) (lf 44535523106831) (lf 44535523106831)) (lf 15503769766)) (node (node (lf 5838921751) (lf 14093888997944969642046) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 3383707) (lf 101717107957911) (lf 101717107957911)) (node (lf 119861130453138) (lf 133057014022256) (lf 119861130453138) (lf 119861130453138)) (lf 7449960495)) (node (node (lf 14698111115) (lf 3522863) (lf 14698111115) (lf 14698111115)) (node (lf 12685107379) (lf 1490998) (lf 12685107379) (lf 12685107379)) (lf 118761685827734) (lf 16309182643))) (node (node (node (lf 10134610055) (lf 2040024) (lf 10134610055) (lf 10134610055)) (node (lf 58827831894059) (lf 3359067) (lf 58827831894059) (lf 58827831894059)) (node (lf 127008023044231) (lf 138552290541646) (lf 127008023044231) (lf 127008023044231)) (lf 14832836817)) (node (node (lf 13892706443) (lf 14020102025498287898684) (lf 13892706443) (lf 13892706443)) (node (lf 16107577518) (lf 3359091) (lf 16107577518) (lf 16107577518)) (node (lf 114912858267791) (lf 1966192) (lf 114912858267791) (lf 114912858267791)) (lf 66528037642281)) (node (node (lf 14429642887) (lf 3350935) (lf 14429642887) (lf 14429642887)) (node (lf 101167352135830) (lf 3506559) (lf 101167352135830) (lf 101167352135830)) (node (lf 52232775721043) (lf 138554706460786) (lf 52232775721043) (lf 52232775721043)) (lf 1974385)) (node (node (lf 10403111055) (lf 3473719) (lf 10403111055) (lf 10403111055)) (node (lf 1548349) (lf 133053121708086) (lf 1548349) (lf 1548349)) (lf 16711885015) (lf 8121147507))) (node (node (node (lf 13355901063) (lf 2072795) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 3359079) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7047028807) (lf 128657222615126) (lf 7047028807) (lf 7047028807)) (lf 63229100089443)) (node (node (lf 927837190347636870) (lf 1056879) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 102266796662930) (lf 3424633) (lf 102266796662930) (lf 102266796662930)) (node (lf 113813011087502) (lf 128658296356966) (lf 113813011087502) (lf 113813011087502)) (lf 13355938164155175485482)) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 8120639543) (lf 126455514972206) (lf 8120639543) (lf 8120639543)) (lf 103367511432038939215151126) (lf 111225898279995991730552880)) (node (node (lf 10335993998) (lf 3473723) (lf 10335993998) (lf 10335993998)) (node (lf 4228341807) (lf 119859250413626) (lf 4228341807) (lf 4228341807)) (lf 12765570287955624935450) (lf 7986896999))) (node (node (node (lf 11476787339) (lf 1990843) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 3391851) (lf 97318524510351) (lf 97318524510351)) (node (lf 128657491845258) (lf 138552827412566) (lf 128657491845258) (lf 128657491845258)) (lf 108203214782563847118569510)) (node (node (lf 12013756563) (lf 974911) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 3391869) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16107839694) (lf 138553901154406) (lf 16107839694) (lf 16107839694)) (lf 7584211023)) (node (node (lf 1794203) (lf 3408175) (lf 1794203) (lf 1794203)) (node (lf 11584834534455804051498) (lf 102266795671606) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 119311441649815) (lf 13651122103080490647634)) (node (node (lf 100617059360903) (lf 3342661) (lf 100617059360903) (lf 100617059360903)) (node (lf 1540272) (lf 133053390143546) (lf 1540272) (lf 1540272)) (lf 990912328639266970) (lf 7986798647)))) (node (node (node (node (lf 1204363) (lf 113643749955258445950943288) (lf 1204363) (lf 1204363)) (node (lf 126455515504774) (lf 3359063) (lf 126455515504774) (lf 126455515504774)) (node (lf 127008023109831) (lf 1687630) (lf 127008023109831) (lf 127008023109831)) (lf 6376087639)) (node (node (lf 1171471) (lf 14020102025498824900700) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 3457393) (lf 1450033) (lf 1450033)) (node (lf 52232104534087) (lf 136354072559706) (lf 52232104534087) (lf 52232104534087)) (lf 15503769766)) (node (node (lf 12282159251) (lf 8658067577) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 3408255) (lf 101717107859607) (lf 101717107859607)) (node (lf 133055269986450) (lf 136355548954736) (lf 133055269986450) (lf 133055269986450)) (lf 7449927759)) (node (node (lf 14698373275) (lf 3359031) (lf 14698373275) (lf 14698373275)) (node (lf 12685107371) (lf 126456051843126) (lf 12685107371) (lf 12685107371)) (lf 118211594469526) (lf 16309174450))) (node (node (node (lf 11208351879) (lf 2039992) (lf 11208351879) (lf 11208351879)) (node (lf 128655344099466) (lf 3391835) (lf 128655344099466) (lf 128655344099466)) (node (lf 117661570228358) (lf 119861129461846) (lf 117661570228358) (lf 117661570228358)) (lf 1802456)) (node (node (lf 11745222791) (lf 16980353213) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 3391859) (lf 1466419) (lf 1466419)) (node (lf 114363102478534) (lf 1982578) (lf 114363102478534) (lf 114363102478534)) (lf 13282196226605859799080)) (node (node (lf 14429905047) (lf 3416479) (lf 14429905047) (lf 14429905047)) (node (lf 101167352037526) (lf 3539327) (lf 101167352037526) (lf 101167352037526)) (node (lf 52232775720983) (lf 138555109113976) (lf 52232775720983) (lf 52232775720983)) (lf 111225898279995991999184976)) (node (node (lf 1261718) (lf 3506487) (lf 1261718) (lf 1261718)) (node (lf 1548475) (lf 136351656640566) (lf 1548475) (lf 1548475)) (lf 16644776150) (lf 8121147495))) (node (node (node (lf 13356032135) (lf 2072763) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 3424615) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 131955757547606) (lf 1663051) (lf 1663051)) (lf 1892455)) (node (node (lf 10403111059) (lf 1056863) (lf 10403111059) (lf 10403111059)) (node (lf 133053122240658) (lf 3449251) (lf 133053122240658) (lf 133053122240658)) (node (lf 1712209) (lf 131956831289446) (lf 1712209) (lf 1712209)) (lf 68727060930667)) (node (node (lf 1269907) (lf 3547567) (lf 1269907) (lf 1269907)) (node (lf 16711622839) (lf 128654538260526) (lf 16711622839) (lf 16711622839)) (lf 103367511432038939215052822) (lf 1974480)) (node (node (lf 1368103) (lf 3522875) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 1523770) (lf 4228309039) (lf 4228309039)) (lf 14832853195) (lf 7986896983))) (node (node (node (lf 13624270987) (lf 1925339) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 3457387) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448843) (lf 1785946) (lf 5436448843) (lf 5436448843)) (lf 108203214782563297027211302)) (node (node (lf 14161240211) (lf 909407) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 3416479) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 131957099724906) (lf 1728595) (lf 1728595)) (lf 7584210991)) (node (node (lf 12550627475) (lf 3440943) (lf 12550627475) (lf 12550627475)) (node (lf 11584834534455804051482) (lf 113261912113206) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 118211661586583) (lf 13651122103080490647602)) (node (node (lf 127005875364007) (lf 3359055) (lf 127005875364007) (lf 127005875364007)) (node (lf 1507504) (lf 136351925076026) (lf 1507504) (lf 1507504)) (lf 1810525) (lf 7986667575)))) (node (node (node (node (lf 9799024774) (lf 113643749955258445950812216) (lf 9799024774) (lf 9799024774)) (node (lf 126456052375686) (lf 3424599) (lf 126456052375686) (lf 126456052375686)) (node (lf 118211393151111) (lf 133054732320846) (lf 118211393151111) (lf 118211393151111)) (lf 6376087631)) (node (node (lf 5301985295) (lf 14020102025498824900668) (lf 5301985295) (lf 5301985295)) (node (lf 7583703087) (lf 3482023) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 1884262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 66528037642343)) (node (node (lf 14429642899) (lf 8658067569) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 3441023) (lf 100617327796375) (lf 100617327796375)) (node (lf 133055538421906) (lf 138554572243056) (lf 133055538421906) (lf 133055538421906)) (lf 7449927727)) (node (node (lf 14832607387) (lf 3408183) (lf 14832607387) (lf 14832607387)) (node (lf 12550758555) (lf 128655075131446) (lf 12550758555) (lf 12550758555)) (lf 1777753) (lf 68727597867123))) (node (node (node (lf 13355835527) (lf 2072819) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 3318163) (lf 1433647) (lf 1433647)) (node (lf 126457663250566) (lf 1753174) (lf 126457663250566) (lf 126457663250566)) (lf 1802448)) (node (node (lf 13892706439) (lf 16980345020) (lf 13892706439) (lf 13892706439)) (node (lf 63225878470707) (lf 3375481) (lf 63225878470707) (lf 63225878470707)) (node (lf 114363102478478) (lf 2031736) (lf 114363102478478) (lf 114363102478478)) (lf 13355938164705535475754)) (node (node (lf 118209782145159) (lf 3449251) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617260679318) (lf 100067235512366) (lf 100617260679318) (lf 100617260679318)) (lf 52232641470487) (lf 111225898279995991999184944)) (node (node (lf 1261710) (lf 3522871) (lf 1261710) (lf 1261710)) (node (lf 2072765) (lf 138550679928886) (lf 2072765) (lf 2072765)) (lf 51133398278171) (lf 8121147479))) (node (node (node (lf 9597722763) (lf 1990891) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 3457383) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 58829979639883) (lf 133055269191766) (lf 58829979639883) (lf 58829979639883)) (lf 108203214782563847118798918)) (node (node (lf 12013723795) (lf 1056831) (lf 12013723795) (lf 12013723795)) (node (lf 133053390676114) (lf 3473785) (lf 133053390676114) (lf 133053390676114)) (node (lf 7583965263) (lf 133056342933606) (lf 7583965263) (lf 7583965263)) (lf 7584211051)) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 16644513974) (lf 131953073193006) (lf 16644513974) (lf 16644513974)) (lf 103367511432038389123694614) (lf 1974448)) (node (node (lf 56628540203047) (lf 3547567) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685090993) (lf 128655343566906) (lf 12685090993) (lf 12685090993)) (lf 121510733373595) (lf 7986896951))) (node (node (node (lf 11476885643) (lf 1925307) (lf 11476885643) (lf 11476885643)) (node (lf 96768768688294) (lf 3375473) (lf 96768768688294) (lf 96768768688294)) (node (lf 7315497035) (lf 126458467762266) (lf 7315497035) (lf 7315497035)) (lf 1892550)) (node (node (lf 1220754) (lf 909375) (lf 1220754) (lf 1220754)) (node (lf 93696104730989123407757334) (lf 3441021) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 63228026216531) (lf 133056611369066) (lf 63228026216531) (lf 63228026216531)) (lf 7449960551)) (node (node (lf 14698111123) (lf 3457327) (lf 14698111123) (lf 14698111123)) (node (lf 11584834534455803985946) (lf 117659958689846) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 118761685926086) (lf 13651122103080490516530)) (node (node (lf 127005338427527) (lf 3440975) (lf 127005338427527) (lf 127005338427527)) (node (lf 178126521466952) (lf 138550948364346) (lf 178126521466952) (lf 178126521466952)) (lf 16980353243) (lf 2039929)))))
set_option maxRecDepth 65536 in
private def p1779042 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4a0cbc1ed032d 0xb5a169c335037a 0xb4e16981b9038e 0xaca1a7c2c30525) (w 0xad41514351856a 0x7b410142b38566 0xb041214353834e 0xb0c157435584ae)) (q (w 0xd6616182c086af 0xaba14bc251052d 0xd5c132435986b2 0xd6e161829e86af) (w 0x1dc04942c18582 0xb2e165824286bb 0xc460f681ef0621 0xcd60db81bf0669))) (q (q (w 0xc4419c81f90631 0x7b40f882e48623 0xbb40fd833885cb 0x22c04a42e585ca) (w 0xd86026807286bf 0x73a149c35b0525 0x6d40d382090566 0xd8e0f681bf048a)) (q (w 0x6421b2c13903a9 0xc403743678272 0xb3c014800686d3 0xa06153828086d7) (w 0x98613082910505 0xa2a134c24f04d1 0x92c13d42838586 0x9ee16382428497)))) (q (q (q (w 0xa2e0c381890619 0xc72163c25104bd 0xdb6187830d830a 0x9b2132c2c304c9) (w 0xad4143425384a6 0xa16161828484db 0x90c12f82a70591 0x98a04bc09704bf)) (q (w 0xaf415d426384aa 0xdbe014806e850f 0x1ce030802900e5 0xd1a146c2bd0519) (w 0x28a1a3c30b0272 0x69c0cd437180fa 0xa4e14981d28337 0xdce0df81b90679))) (q (q (w 0xb5a128c2510549 0xb52152c33d0386 0xa9615281bd036e 0x734159c2b30411) (w 0xb0e16182aa85ab 0xb5216bc2af0411 0x8f411a81b5034e 0xcf615e82ac85ab)) (q (w 0x99c103814d0179 0xab412b824d055e 0x53612082350556 0x52c05e8357040d) (w 0x8d40a681df029e 0x114036414b8482 0x1ba0a7c05f029b 0xa1c150425780b6))))) (q (q (q (q (w 0xaae08881328543 0xb621abc2bd04b5 0x9d216cc2fd0116 0x1dc0ce425584aa) (w 0xdd6017807084eb 0x8220a5c1e70295 0xd6c13e4377834e 0xace15981d284fb)) (q (w 0xa72156c3570559 0x2bc06e429d854e 0xd5e15e829a854f 0x11c036435b84ce) (w 0x8e411a837686f3 0x8ae0da822a86ef 0xa540d981250339 0x974126824f0536))) (q (q (w 0x64c045809904b6 0x496120823d0472 0xa520e8c1b503a1 0xc4097424d856a) (w 0xa5601d806c849f 0x5a4103429b819e 0x4cc010806e856b 0xdf6018813286f7)) (q (w 0x33a1bfc1390259 0x1b401d8381810a 0x29407e4383808a 0xc140c3831c870b) (w 0x1dc1498198870f 0x8f411c8235034e 0xe2606b80f88527 0xa2c18181850601)))) (q (q (q (w 0xc0601a80708517 0x624182430380de 0xac038438b861e 0x90c1ac8206871b) (w 0xe3e0f581e706b3 0xa221c8c10502c9 0x3bc07c425384a6 0xe5616282428727)) (q (w 0x90c15d82bd0589 0xa2614882888577 0x384148c2550599 0x9dc13740e18486) (w 0x57c009816084df 0x4bc007812c8027 0xaf606880fc84ef 0x57a162c26f0181))) (q (q (w 0x57a009c013021e 0x9dc088439782ce 0x440424277825a 0x90a008c0c90196) (w 0x69c0cb42c18582 0x7341508224832f 0x68400a810c8733 0x4240d2410d833e)) (q (w 0xe6e0be818c834b 0x3fa1cec1670319 0x92c12c427984f2 0xa4412140ff81fe) (w 0x6403840dd81ba 0x96612483528497 0xb520a5c1ef0295 0xb3412142918472)))))) (q (q (q (q (q (w 0x90e1648242859b 0x4b213cc28f04f1 0x4d40c7412d8202 0xb2601c8142851f) (w 0x54a150c2a1044d 0x42c0b242d5827a 0xe7e07580fa86a7 0x34407c43a1814a)) (q (w 0xaf605282bc8747 0x1c213cc2790531 0x2940e942998092 0x34410083a581fa) (w 0xea605580fc874f 0xa7c15783a70411 0x7321d3c2af0406 0x3c0b242c18582))) (q (q (w 0xeb60f582ca8757 0x3ea112c1b50449 0xe40a343af81de 0xd4a01cc16302be) (w 0x79c112415f809e 0xd4e0258162844b 0x6840cf80150105 0xec605b80ce8107)) (q (w 0x4b21d9c0490102 0xa0c0a88171022a 0x4140cf412d850a 0x5460f38228820b) (w 0xb52096c13f0259 0x5040b041718082 0xf401a839082c3 0xa0e09f81528453)))) (q (q (q (w 0x32216ac043017d 0x95406f43b5815a 0xede02a800681bf 0x6dc0e843b98032) (w 0xede02b83b683a3 0x28a1ddc0870145 0xd44101408d811a 0x4c60188130877b)) (q (w 0xa0a1dfc00f02c5 0xdc003428383ea 0x7c043808c8783 0x46c1be408d8776) (w 0xf0e087816486fb 0x1a1bdc02b06f5 0x1c21e2c04b008e 0xbc14c43c78096))) (q (q (w 0xa6604283b0805f 0x76a1e4c14702c9 0x83419741db8326 0x77e19e81de8797) (w 0x24a149c0a70525 0x2bc05d43cd84c6 0xf460828326879f 0x5960b2800f021d)) (q (w 0xa6614c800d0761 0xf4e0248045000d 0x16000800500a1 0xed20a5c0af0295) (w 0x95404980db00ea 0x1241e043b584c6 0x32a1e0c0cd0192 0x76a14ac045052a))))) (q (q (q (q (w 0x15c03741db8472 0x4421ebc02b07ab 0xdec00f800506e2 0xdc603780710002) (w 0xf6617180f505a1 0x2d6074821b0169 0x45c0e8827d024d 0x90411f8237026e)) (q (w 0x34018808481d3 0x57e0af816484fb 0xca1edc04d00e1 0x9f21eec16500fa) (w 0x33c1ed83dd0722 0x134003803d0076 0x134036804d0496 0x1c40f1815e8077))) (q (q (w 0xc06783b106ea 0x1c2125c04d0076 0xec026824b001a 0x92e07882e28077) (w 0xeda13ec3b900d9 0xe46038806f0096 0xb41b5804704f9 0xec07982cf0722)) (q (w 0xde2078c2f501e2 0x39407d427d80ba 0xb4003409b8136 0xf22167c02901cb) (w 0x1b400780650436 0x3c413e804b00e2 0x2d407680f086d7 0x1b4037804d0036)))) (q (q (q (w 0x9f41b5800700c2 0xb3c03740b581e2 0x642078c3d900b2 0x43404342cf82ce) (w 0x174037436b8006 0xdac04f405d81e2 0xc14074832886d7 0x2a4198832b063a)) (q (w 0x9f41b58025014a 0x87c1ec805d0062 0x26c07882150442 0xb3a02ec3d900ba) (w 0x7b41aa409b826a 0x3c60d381ce81d3 0x43a0b9c11702e5 0x43e0a380390006))) (q (q (w 0x73e12381b50581 0xa3a160c08b035d 0x19c037428f82fa 0x532167c167031a) (w 0xde6003836b80aa 0xb3e167802d0052 0xdc41d8c3d300e1 0x3ec054813b0062)) (q (w 0x92c06c803b059e 0xa6a01dc1670322 0x18c00340d9808a 0x4640bd405f80be) (w 0x6e00d809e8233 0x3340648037016d 0x27e0148070806f 0xee079803b05a1))))))) (q (q (q (q (q (q (w 0x32200dc01b0141 0xaba01bc03701c6 0x32612c81b901d2 0xb22071c1c306bd) (w 0x91c0e840e982b2 0x546122815082b3 0xa0a0e8c2470455 0xc1d9422b830a)) (q (w 0x57e005815e8507 0xe3a064c2490191 0x91c1cc429b848a 0x73e0db81ce8593) (w 0xed2167c249074d 0x70c160435f81e6 0x89612482248583 0x46a096c1850259))) (q (q (w 0xeaa0bbc02102ee 0x64c0cc41858016 0x2dc001808486e3 0x3cc1684037806e) (w 0xe3e00580cc810b 0x28412580d901c9 0x64003401b8036 0x1b2072c06d00e2)) (q (w 0x31403d80e500aa 0x6e125801b01fa 0x7c09983610221 0x6c168401f8046) (w 0x1ec003401b81e6 0x36400340238782 0xec4016809d00f7 0x366042801b0496)))) (q (q (q (w 0x8412781370609 0x364014813500de 0xef415140d9810a 0xcdc0d3834881cb) (w 0x8dc07281d281e7 0x29401d823f0476 0xaca072c0d90036 0xec11f823b046e)) (q (w 0x44606c801b014a 0x1c2127c0d5065d 0x93c125409d813a 0x27604e80cc8547) (w 0x682066c2a30795 0x69c19382a380fa 0x33412580d10222 0x214125809d010a))) (q (q (w 0xdec183409d8036 0x66400381d903ca 0x124022823f0206 0xd3c12580c700ea) (w 0x5540808153027a 0x10411d829f050a 0x39401d8241013a 0x21403e8327019a)) (q (w 0x69c19340c78496 0x1f406680c701cb 0x74a063c24b010a 0x8fc11b80c701ca) (w 0x1f406680d9014a 0xc3c12580850036 0x31e125809d009a 0x40c051801f0609))))) (q (q (q (q (w 0x8c19381550052 0xec120823b061e 0x13402480450082 0xa7c1428085013a) (w 0x36400d80a503a6 0x4440688237047e 0x684063824b019a 0x68406680e5018e)) (q (w 0x45c0d9401f818e 0x214054832a8047 0xcc200dc01f0036 0x7e197832d03ce) (w 0xee17581e705d9 0xe3a022c1690455 0x5a40644085801a 0x91415d8150813b))) (q (q (w 0x2bc05e40c783d6 0x71c0e18332819b 0x774156809281b3 0x5460ff83ca8223) (w 0x54e00d80f505b5 0x1dc160835b0175 0x2bc07a81f70326 0x47c0a4827883b3)) (q (w 0x7740898089035a 0x6640ce81b303c2 0x64c04581d90126 0xa7414b82c7038e) (w 0x2ec133833d04d6 0x3d40fd8077015e 0x22410883288113 0x7fc0e5820f065a)))) (q (q (q (w 0x54406a82e301a2 0x22410a82f48113 0x3540478083064e 0x2a40eb408982a2) (w 0x224089c2d10177 0x47e00d83ce8113 0x8ba0a4c0f703ad 0x5260a481518306)) (q (w 0xc120d6c26904fd 0x7860c381d986ca 0x77408f82010331 0x97419e8269049a) (w 0x64c03b809304b6 0xc9418f808b015e 0xc8419182f305c2 0x66606c815305ca))) (q (q (w 0x49e04a8261024d 0x4e41828117004e 0xbd40ea808b026a 0x29405482d101b2) (w 0xca4108821503ae 0xb440a9819903c2 0x84c10a80890106 0x2a4052820f0422)) (q (w 0xdc07c408983ae 0x75c054820f0022 0x432008c2150292 0x634065813902b6) (w 0xa5411680b703aa 0x67c0a4821501f2 0x460448011041e 0x90a01bc3cd0599)))))) (q (q (q (q (q (w 0x372044c01b048e 0x71409440b78036 0x1fc0d240cb8206 0x254004807881bb) (w 0x37c16640098126 0x256128808880f3 0x1a06fc01b054d 0x16c02a828b06ea)) (q (w 0x52603680710032 0x3ea0ccc0a5075d 0x3441c941a58156 0x7860f5831683bb) (w 0x6c071802500e1 0xdcc19941ff84c6 0x7d41a44201866a 0x40c13a422b83de))) (q (q (w 0x4340e28326845b 0x1dc04b422f860a 0xd0204bc1fb038e 0x2bc05b423b85b2) (w 0x78418c40b783ee 0x7f411641e18456 0x8b60da82c88457 0xc3a11fc2b903a1)) (q (w 0xa6c196424b83de 0xfe01f806884c3 0x1a61988261065d 0x9860f581ed066d) (w 0x98419c81f30691 0x9861aa82d683e7 0x7b41934263834e 0xcc114800684cf)))) (q (q (q (w 0xc1c142298032 0x31606281a084eb 0x134036822900e1 0x9d414c807084f3) (w 0x6c06d4275809a 0x38e00d80e281b7 0x32a08fc1f7023d 0x7bc15a40cb8312)) (q (w 0x3360fb80cc83df 0x8aa078c24901e1 0x3d404b422b838a 0x38600d80e0812f) (w 0x1e2093c1c9024d 0x35410640798036 0x4b60fa812c81ab 0x3320cbc1b9032d))) (q (q (w 0x6e407840cd8036 0x5ce0c3817281e3 0x6120c3c0ed0349 0x92c19741a5828e) (w 0xa54042800683eb 0x13403680710032 0x9fe04783a88497 0x64214ac08f030d)) (q (w 0xa6c198429982da 0xbd4197801b02d2 0x23c1698295061e 0xd6214dc27f01a2) (w 0x982153c01b02d2 0xd0c0b4801b01e6 0xa6c18b834905f6 0x784169827f01a2))))) (q (q (q (q (w 0x1b2079c295011e 0x15c00340c5818a 0xea414180c506d6 0x31614a80f3011e) (w 0x7c19782a7061d 0x1b2079c1e105ea 0xa14022804100b2 0xc7418781ef055e)) (q (w 0x344196801f065e 0x9fe07680f883c3 0x4b20f0c22103c2 0xc1409c818f02fa) (w 0x5a40f781c9055e 0xcbc18e830f01e6 0x3e4068832d003e 0xca096c0c503c2))) (q (q (w 0x1c403680850032 0x1140c780410272 0xeb4063828902fa 0x4e414c404581d6) (w 0x114042c1c9060a 0xc7418782f50036 0x4b40478331065e 0x11619680c503c2)) (q (w 0x784068808501e5 0x632022c045018a 0x5ea042c18102da 0x11200ec06f003a) (w 0x542022c0d5010a 0x116022808581de 0x6c4004811d01fd 0x6c0da808b02b2)))) (q (q (q (w 0x2410b83288013 0x6ac0d381a903d2 0xd6412882c7053a 0x5a400d808904c2) (w 0xcbc187832b05ea 0x34402280b90662 0x2260da80f08013 0xa92062c1370195)) (q (w 0x5c406740cb842e 0x30c03840f383ca 0x1d4071802501e6 0x90c01b826d058e) (w 0x6c0e1808b04f6 0xc3c17a832902d2 0x3ec052832f03ea 0x11410b821b01f2))) (q (q (w 0x23c07b83a8806f 0x86c17a4075806e 0x22079c0450187 0x1d407e80450436) (w 0x24053832a8013 0x11404780cb03ea 0xd7c04583288013 0x29400d80eb059a)) (q (w 0x85c01b81f501fa 0x2203ac0f3008a 0xdc03a80f703ae 0xde0b483128013) (w 0x85c00481c30651 0x26022820f008a 0xc9a022c089064d 0x89c15f835104b2)))))))) (q (q (q (q (q (q (q (w 0xcc419581b502d2 0x3ac194830f003e 0x32e0dc832680eb 0xcac187816906c5) (w 0x93c19383290662 0x29407c821f01a2 0x2407682d10546 0xa8c10f807481e7)) (q (w 0x3cc07d82d1065e 0x6c04e40758012 0xc9c195832f003e 0xb44151830f05ea) (w 0x24089800900ea 0x2760dc826280eb 0x732079c2170401 0x94407581d1051e))) (q (q (w 0xac415b80fb050e 0x6d41b18209014a 0x6c17a40f7834e 0x47603a821b01ff) (w 0x3f405280450651 0x64409a81ce808b 0x69c04e8167006e 0xa7c02280d1064e)) (q (w 0x474198831106aa 0xcac03a8217065e 0x2416882a301e6 0x24089403780ea) (w 0x1940a34037806e 0x1c4036827d02ca 0x1c40188037009a 0x1160c38037009a)))) (q (q (q (w 0xc9c19480890655 0x3941024075814a 0x2260f9832b003e 0x1d2022c21b0089) (w 0xbd4198832b012a 0xabc04440758402 0x1d407e409586aa 0xbd203ac267008a)) (q (w 0x26c0e740e5808a 0x344072801b013a 0xcc419481a700ea 0xcbc1958267064e) (w 0x59c1cd80c680eb 0xc9c00d80c90372 0x3ac17a832d003e 0x25204dc04501f2))) (q (q (w 0x1140f982f50036 0xcac065809b01a2 0xcbc03a82170662 0x8a40a3815e808b) (w 0x9f4036807100ca 0xa0c13c4075809a 0x1e61cf8078812b 0x68a03ac10500e9)) (q (w 0x15c00380810216 0x206026836b00da 0x252022c037008a 0x59c1df407580ea) (w 0x2d40308069000e 0x9f4036807101a2 0x44c06c804d0496 0x9d40228037043e))))) (q (q (q (q (w 0x18601b8075006e 0x7fc02980a500f1 0xb34045804d00da 0xca419381ed0036) (w 0xb4406c82f5065e 0xdc03082170436 0x11405d80370102 0x22022c215006f)) (q (w 0x83c02282d104ea 0x77404e4061806e 0xc9c0b482f50036 0xc44195830f065e) (w 0x92a034c045006e 0x7b400d809d01a2 0x59c0c1818c80eb 0xc9c17a832f00ea))) (q (q (w 0xcac01b8069008a 0x11405d8060808b 0xb4404a8008808b 0x83c01b8215008a) (w 0x2602282a3006e 0xf0a01bc05f00dd 0x641554045828e 0xbc14540218042)) (q (w 0x12402d806c805f 0x33a017c02f0093 0x1c4006818503c6 0x692006c02f009e) (w 0x12400680710006 0x1ba001c02f009e 0xf4c015800d8042 0x860a4828b0006)))) (q (q (q (w 0x792017c219009a 0x1a024c0b10282 0xbc0018049071a 0xe02024c2190042) (w 0x50400381e3013e 0x8401780490786 0xe5a010c0030432 0x76c1018101027a)) (q (w 0xd3c1618351032e 0x8e411a82b9057e 0xcbc11281a70326 0xcb41948331003e) (w 0x82a017c3270656 0x624184404982d6 0x17c036404f8632 0x51400e405b809a))) (q (q (w 0x84001800700c6 0xc02d814f0302 0xac001800c803b 0x16e0018378801b) (w 0xc03880310705 0x36006805a80bf 0x1c006804d00bd 0x34026838d0006)) (q (w 0x11401e814c801b 0x34145804d0786 0x360018021003a 0x9e400c807d00f5) (w 0x134001806d00e2 0x761c58019801a 0x1c0a280630231 0x53c00e80190006)))))) (q (q (q (q (q (w 0x1bc01580068043 0xc010814f02f2 0x86400c836d003a 0x741e8836c8007) (w 0xe0068003032a 0x52a006c0d10199 0x5ac197401981a6 0xca40d3822c803b)) (q (w 0xcc4197801f064e 0xba00fc23d0656 0x1b40ad819f03aa 0x5fc0be821902f2) (w 0x6440c78387043a 0x62418540218716 0xbe02381608057 0x1160378177025d))) (q (q (w 0xc4098815b00e1 0x6440ea80d70752 0x8614c80210006 0xc1a015c02b0635) (w 0xb72023c3170312 0x16e00182df0312 0xdb202fc10706a5 0x186010819102d6)) (q (w 0x840c8816b0715 0xc4041827680c7 0x63c001804502ea 0x18c010819102d6) (w 0x874030402180c2 0xf5c00340218042 0x840c5805f005e 0x41400f402f870e)))) (q (q (q (w 0x5f409c8135005e 0xb4200fc3870042 0x74c05280a70142 0x4ac0cb834f053e) (w 0xcb401c81930202 0x4140d38087041e 0xcbc1e883290656 0x8d40c5805f003e)) (q (w 0x4e409a8003047a 0xa4200fc3870042 0xcc419580d3073a 0xcbc17183d10652) (w 0xe1c09c81350006 0xdb4042801f0042 0x8409a8292803f 0x7e024801e805f))) (q (q (w 0x116181805100e1 0x49200fc01f06d9 0x88419382f500ee 0x9c00182e30106) (w 0xcb40eb80a905a2 0x86418283290656 0xe840ac4051803e 0xadc1438251044e)) (q (w 0x8409a82350562 0xa840ac4061836a 0x3f407c80a501d6 0x6d4030820701a2) (w 0x8409a8239046a 0x1440e5813a80c3 0x12c04640518042 0xc4037807100ca))))) (q (q (q (q (w 0xc9c0c9802f05a2 0xcac10c832d020a 0x4e419782e30652 0x7c010800300a2) (w 0x60400f402f8092 0x6240a582f08097 0xac0698221061e 0x864023804f00b6)) (q (w 0x7c109802f003e 0xd0c00c82f88057 0x4e417482190442 0x7c1a380030042) (w 0xd1401783150242 0x84c010802b0272 0x4240224019803e 0xa4419b819f0256))) (q (q (w 0x8409a8003067e 0x11e00c802b005e 0x79c0a5806105ed 0xbc1878019008e) (w 0x7c110821901a6 0x11e025818d02ce 0x11c173803b00c1 0x7c10c80190006)) (q (w 0xee025818d02ce 0x11e05280d701f9 0x36c02983690475 0x34407c80eb01be) (w 0xaa41378255017a 0x2bc021804702b2 0xbb41a0834905fa 0x4d411c82410076)))) (q (q (q (w 0x86400c80210056 0xbc00f8221061e 0x42401b403b8006 0xddc19d819f0256) (w 0x10c0668265055e 0xbbc1a582ff01a6 0x6340b3803b069a 0xc10c8221061e)) (q (w 0xac025802f003e 0x7c10980190042 0x8409c832a8033 0xb4401882568057) (w 0x341964037814e 0xaa41378219041a 0xbd4021803702b2 0xac17183290662))) (q (q (w 0x4d4001830f00a2 0x64017801f0042 0x7c109801f0442 0xe1a00cc217001b) (w 0x1a00fc00d043a 0x1bc03883d5006a 0x62c02f80390256 0xc3418780190042)) (q (w 0x9441d2402b803e 0x41406b8089056e 0xb8c1e880d3034e 0xac0c6801d0656) (w 0x4e409a823d046a 0xc3c00c8021003e 0xc3c0248003061a 0x844006821d061a))))))) (q (q (q (q (q (q (w 0x3c0034003801a 0x1c40268388801b 0x1ac0068162801f 0x15c02a8067001e) (w 0xf14036400d8416 0x22c093400f801a 0xca417a80a5022e 0x4d40eb831d060a)) (q (w 0xb440a9813b0006 0x1b41b78025009a 0x3400783d50322 0xd12006c21b042e) (w 0xc0048245048e 0x660c581d4801f 0x3ac11f401f801a 0x35c0f880f906aa))) (q (q (w 0x91c0dd800f05c6 0x7418283290662 0x6c0be816b0656 0x85c107801f0006) (w 0x262006c0c3001a 0xc03b81fb04be 0x7e133832e801f 0x36006810f0025)) (q (w 0x55a009c00302a9 0xc09440218006 0xbe00183548057 0x9ea01ac0030599) (w 0xc1ca40378006 0xee00182ca8073 0x382025c0030485 0xc0e7404d8006)))) (q (q (q (w 0x1460018126809f 0x25a02ac003018d 0xc05b40578006 0xe001800880b7) (w 0xaa004c2890025 0x40c02180bd035a 0xc3c18282e3004e 0x8cc1188135064e)) (q (w 0xf40364013846e 0x8640f2814301d2 0x4c089403d82d6 0x5ac068818f0272) (w 0x35401e820d015a 0x63c09c810c8027 0xcb40c6816b0026 0x4c00c820a8027))) (q (q (w 0xcac12383308027 0x45c04580508033 0x14608d8132807b 0x8c403b80af0221) (w 0x5ca02fc2370466 0x944025406182fa 0xe60ef803880c7 0xb6a032c1c706b9)) (q (w 0xea033c01b00ba 0x260e281030012 0x13201dc2c50069 0xaa026c1f7015e) (w 0x2e402e402b826e 0xc4180836880bb 0x17602e80fe80d3 0x19a035c0d50005))))) (q (q (q (q (w 0x924197405d80ba 0x1ae03580678656 0x914198407581aa 0xd9403a4079865e) (w 0x3d40324075860a 0xae0dd802a80cb 0x3a03dc1b90335 0x6c01e400f838e)) (q (w 0x260fc80088037 0x1ea01ec1bf01ed 0x704011407b83da 0x3e07a800e8047) (w 0x84c03ec0790005 0x1d401381128103 0x182033c00300ce 0x4d412d818f051a))) (q (q (w 0x1e200dc01b01c6 0x1d4001801b0332 0x20418e811300ce 0x186108807c8037) (w 0xcc0778017007d 0x1b4001800b00f2 0x6c029836b00de 0x48417a80610652)) (q (w 0xe089808f00ea 0x1ac001821500f9 0x94c010400381aa 0x4028400b8182) (w 0xc405183bb002a 0x5610c832c8003 0xcb200bc2170659 0x7c4197401b841e)))) (q (q (q (w 0x7f40b5830e8043 0x86010820b0042 0xe8a019c00301ad 0x5bc01c403f81d6) (w 0x79c057805500b6 0x22c17a403983e2 0x1e2028c2150652 0x20a02ac05102d6)) (q (w 0x762030c003011e 0x2fc13582970456 0x10c19380770326 0x8c400982e30106) (w 0x640478003046e 0xc3c19480d100f2 0x15613f805100aa 0x154028820b00f1))) (q (q (w 0x146194808b05ea 0x47a02ac21b0659 0xb1c1348065057a 0x2bc06d827304e2) (w 0xcc00982e300ee 0xbd407580510006 0xc9a019c0ed01fa 0x19e00180658106)) (q (w 0xce07d808f0066 0xb8a033c08f00cd 0x1ae001806700ee 0xc72036c00305c5) (w 0x8e11083050046 0xcc417a822300bd 0x454080837f0046 0x64c0d981af033a)))))) (q (q (q (q (q (w 0x96c1ab80130462 0x8dc049825d049a 0x1b419480670466 0x14401980a500d6) (w 0x2ac009c01100f2 0x6407780fb011e 0x4fc00540138026 0x8dc11880430206)) (q (w 0xcb410e8077063a 0xc141878013042e 0x85c19680af064e 0xbd400182e30026) (w 0x20a005c013043e 0xd9400540238006 0x340c6400b80c2 0x184005816b06ce))) (q (q (w 0x84400c8013043a 0x844009400b8026 0x62005c00b00f2 0x2c089400d810a) (w 0x18c0e9400b801a 0xea006c00b0376 0x1340fb80af0122 0x14c020800b01ea)) (q (w 0x4e012806f00e2 0xba00cc1e50659 0x2c01a402f8016 0xd600580368067) (w 0x15a01bc00b0095 0x2c02d403b8016 0xf6005803c8097 0x22007c00b001d)))) (q (q (q (w 0x2c01c40098016 0xb601683c68017 0x1bc014827d000d 0xdc2014c059005a) (w 0xea016c1eb034e 0x140394027804e 0xc06e8069000e 0xcbc00e820a800b)) (q (w 0x7e4024830e800f 0xcaa00ec327003e 0x7e0dc81c503b2 0xe600f81a1064d) (w 0x6600c80550165 0xca400881b70655 0x41418740118422 0xc171801d03fa))) (q (q (w 0x12c01f80cc803b 0x1c40298041007f 0x6c171803106d2 0xcc137821505ea) (w 0xc02e801d0022 0x4c00783268097 0x12c16880230116 0x84400d82f50652)) (q (w 0xc17182150022 0x47c15e803a801f 0x6f4019826f0026 0x17400e83650656) (w 0x23c011832700ee 0xb52008c00305c6 0xf2c187801381a2 0x87c194802d000e))))) (q (q (q (q (w 0x93403b801105ea 0xcc01a832704de 0xb8c04781bd0046 0xd94195800300ba) (w 0x140004007803a 0x87c014822101ce 0xc00382d106d2 0xcc137803e8003)) (q (w 0xda4029801d05c6 0xb4401880710082 0xbd4001805d000e 0x1fc02240018002) (w 0x7c01c832707a2 0x1c16880310002 0xdec1be40018006 0x1c400c814302ba))) (q (q (w 0xc0188069002a 0x3c2002c001002e 0x6d4024832f008e 0xbc14f800f0662) (w 0x400b8329036e 0x17400e83650656 0x1401183270006 0x6440b3803c800f)) (q (w 0x13c1c2813501a2 0xcc40da81a701e2 0x6dc017829f001e 0xcac00080170652) (w 0xc02e801d06ca 0x3e0028023064e 0xc3c00780130795 0x8c1938077000e)))) (q (q (q (w 0xcc137800505a2 0x400b8329036e 0xb8c1b2832b003a 0xc3a000c00300ba) (w 0x35c05f80490086 0xc02e82e301a2 0x34091803a800b 0xf2c1c281a700f6)) (q (w 0x7ec01a824d00ee 0xc1416881c905c6 0x14001805d0002 0xc140e4803304de) (w 0xb8c03b81fb0002 0x16001805d05a2 0xb8c0eb80a5004d 0xcac00083050006))) (q (q (w 0xc03282d1000a 0xc01082e2800b 0x404140802a800f 0x2ec0cf80370656) (w 0x4182800300ba 0xb3a006c007000a 0x4dc0c88167005e 0x1c001805d0276)) (q (w 0xc140e08049065e 0xcbc0d381cb0002 0x70400683270092 0x12006c001060a) (w 0x3419540058176 0x3ac1c4400d800a 0xbd418e80170016 0x84410f821d0662))))))))) (q (q (w 0x174171800d0652 0x6ec024832f0006 0x418280050656 0x2c01283908017) (w 0x2c000810c8017 0x14062832a801b 0xc14187800d064e 0xc02e80370502)) (q (w 0x4005822f000e 0x1040b38008800f 0x17409d80710322 0xc3c00083050006) (w 0x1400683270016 0x7004a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1779042 : (runProg 5 (evenMask 217) (s1779042,get4 s1779042 0) p1779042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h12 h16 h95 h97 h111 h112 h114 h123 h125 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u78 := (R u114 (R Z3954 u14 14) 114)
  have u79 := (R u114 (R Z3974 u15 15) 114)
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u96 := (R u114 (R Z4072 u32 32) 114)
  have u33 := (R u114 Z4088 114)
  have good : Claims4 f s1779042 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z3086,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z963,Z3684,Z963,Z963⟩,⟨Z1746,Z4103,Z1746,Z1746⟩,(R u112 (R u78 Z2359 78) 112)⟩,⟨⟨(R u65 Z238 65),(R u127 (R u125 Z3166 125) 127),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3827,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1958,Z4128,Z1958,Z1958⟩,(R (R (R (R Z2642 u113 113) u116 116) u119 119) u123 123)⟩,⟨⟨Z512,(R u63 Z3246 63),Z512,Z512⟩,⟨Z1367,Z3880,Z1367,Z1367⟩,⟨Z2106,Z4160,Z2106,Z2106⟩,(R u63 Z2820 63)⟩,⟨⟨(R u79 Z658 79),Z3542,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1473 u61 61),Z4040,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R Z2219 u111 111) u123 123),(R Z2938 u61 61)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3096,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z983 18),Z3722,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1791,Z4112,Z1791,Z1791⟩,(R u63 Z2399 63)⟩,⟨⟨(R u79 Z340 79),(R Z3200 u61 61),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 Z1217 96),Z3832,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1983,(R u114 Z4144 114),Z1983,Z1983⟩,Z2664⟩,⟨⟨(R u79 Z555 79),(R u63 Z3269 63),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3884,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u34 Z2125 34),Z4165,(R u34 Z2125 34),(R u34 Z2125 34)⟩,(R u63 Z2826 63)⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z3575,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R Z1494 u95 95),Z4046,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u12 Z2233 12),Z2977⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 (R u125 Z3152 125) 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,Z3763,Z1141,Z1141⟩,⟨(R (R Z1796 u97 97) u100 100),Z4118,(R (R Z1796 u97 97) u100 100),(R (R Z1796 u97 97) u100 100)⟩,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩,⟨⟨(R u79 Z346 79),(R u63 Z3233 63),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,Z3859,Z1277,Z1277⟩,⟨(R (R Z2009 u111 111) u119 119),(R u114 Z4152 114),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,(R Z2724 u61 61)⟩,⟨⟨(R Z562 u76 76),Z3335,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1394,(R u114 Z4027 114),Z1394,Z1394⟩,Z2191,Z2883⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z3593,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u63 Z1566 63),Z4053,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2297 u61 61),(R u63 Z3025 63)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u127 (R u125 Z3162 125) 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1155,Z3799,Z1155,Z1155⟩,⟨Z1893,Z4122,Z1893,Z1893⟩,Z2616⟩,⟨⟨(R u65 Z447 65),(R u63 Z3242 63),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z3873,Z1341,Z1341⟩,⟨(R u112 Z2045 112),Z4156,(R u112 Z2045 112),(R u112 Z2045 112)⟩,(R u63 Z2811 63)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z3506,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1447,Z4032,Z1447,Z1447⟩,Z2200,Z2920⟩,⟨⟨(R Z941 u17 17),Z3639,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z4061,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,(R u125 Z2312 125),(R u63 Z3035 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3092,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z3686,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1763,Z4104,Z1763,Z1763⟩,(R u112 (R u78 Z2371 78) 112)⟩,⟨⟨(R u65 Z239 65),Z3188,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3828,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1965,Z4130,Z1965,Z1965⟩,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u12 Z522 12),(R u63 (R Z3247 u61 61) 63),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1370,Z3881,Z1370,Z1370⟩,⟨(R (R Z2112 u97 97) u106 106),Z4162,(R (R Z2112 u97 97) u106 106),(R (R Z2112 u97 97) u106 106)⟩,(R u63 Z2821 63)⟩,⟨⟨(R u79 Z659 79),Z3543,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u125 Z1480 125),(R u114 Z4043 114),(R u125 Z1480 125),(R u125 Z1480 125)⟩,(R (R Z2221 u111 111) u123 123),(R u125 Z2957 125)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1038,Z3733,Z1038,Z1038⟩,⟨Z1792,Z4113,Z1792,Z1792⟩,(R u112 Z2472 112)⟩,⟨⟨(R u79 Z341 79),(R Z3201 u61 61),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u86 86),Z3833,(R (R (R Z1231 u72 72) u84 84) u86 86),(R (R (R Z1231 u72 72) u84 84) u86 86)⟩,⟨Z1991,(R u114 Z4146 114),Z1991,Z1991⟩,Z2665⟩,⟨⟨(R u79 Z556 79),Z3328,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3885,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2171,Z4166,Z2171,Z2171⟩,Z2859⟩,⟨⟨(R u79 Z761 79),Z3577,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨Z1500,Z4047,Z1500,Z1500⟩,(R u112 Z2255 112),(R u63 Z3019 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 (R u125 Z3153 125) 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1151,Z3784,Z1151,Z1151⟩,⟨(R u34 Z1802 34),Z4119,(R u34 Z1802 34),(R u34 Z1802 34)⟩,Z2499⟩,⟨⟨(R Z349 u72 72),(R u63 Z3234 63),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1282 u81 81) u90 90),Z3860,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2010 u111 111) u119 119),Z4153,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩,(R Z2726 u61 61)⟩,⟨⟨Z618,Z3337,Z618,Z618⟩,⟨(R u12 Z1404 12),Z4028,(R u12 Z1404 12),(R u12 Z1404 12)⟩,Z2193,Z2884⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z3594,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u63 Z1568 63),Z4055,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R Z2300 u61 61),(R u63 Z3029 63)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u127 (R u125 Z3163 125) 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1158,Z3803,Z1158,Z1158⟩,⟨(R (R Z1903 u97 97) u102 102),Z4123,(R (R Z1903 u97 97) u102 102),(R (R Z1903 u97 97) u102 102)⟩,Z2619⟩,⟨⟨(R u65 Z449 65),(R u63 Z3243 63),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1363,Z3874,Z1363,Z1363⟩,⟨(R (R (R Z2060 u72 72) u100 100) u102 102),Z4157,(R (R (R Z2060 u72 72) u100 100) u102 102),(R (R (R Z2060 u72 72) u100 100) u102 102)⟩,(R u63 Z2814 63)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z3538,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1469 u61 61),Z4034,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2205,(R Z2933 u61 61)⟩,⟨⟨Z960,Z3641,Z960,Z960⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z4062,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,(R Z2324 u111 111),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3093,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z3716,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1789,(R u114 Z4107 114),Z1789,Z1789⟩,(R u63 Z2394 63)⟩,⟨⟨Z300,(R Z3198 u61 61),Z300,Z300⟩,⟨Z1182,Z3829,Z1182,Z1182⟩,⟨Z1969,Z4131,Z1969,Z1969⟩,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨(R u79 Z550 79),(R u63 Z3265 63),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1375,Z3882,Z1375,Z1375⟩,⟨(R (R Z2114 u97 97) u106 106),Z4163,(R (R Z2114 u97 97) u106 106),(R (R Z2114 u97 97) u106 106)⟩,(R u63 Z2823 63)⟩,⟨⟨(R u79 Z660 79),Z3572,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u125 Z1482 125),Z4044,(R u125 Z1482 125),(R u125 Z1482 125)⟩,(R (R Z2222 u111 111) u123 123),(R (R (R Z2962 u113 113) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z3735,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1794 u97 97) u100 100),Z4114,(R (R Z1794 u97 97) u100 100),(R (R Z1794 u97 97) u100 100)⟩,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩,⟨⟨(R u79 Z343 79),(R u125 Z3213 125),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,Z3835,Z1235,Z1235⟩,⟨(R (R Z2005 u111 111) u119 119),(R u114 Z4148 114),(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩,(R Z2673 u50 50)⟩,⟨⟨(R u79 Z557 79),Z3331,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3886,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2177,Z4167,Z2177,Z2177⟩,Z2880⟩,⟨⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z3578,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z4048,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,(R (R (R Z2273 u76 76) u100 100) u106 106),(R u63 Z3023 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 (R u125 Z3154 125) 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1153,Z3787,Z1153,Z1153⟩,⟨Z1852,Z4120,Z1852,Z1852⟩,Z2594⟩,⟨⟨(R u65 Z443 65),(R u63 Z3235 63),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z3861,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2011,Z4154,Z2011,Z2011⟩,Z2755⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z3339,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u96 Z1427 96),Z4029,(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2195,(R (R (R (R Z2906 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨Z917,Z3596,Z917,Z917⟩,⟨(R u63 Z1571 63),(R u114 Z4058 114),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u125 Z2310 125),(R u63 Z3030 63)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u127 (R u125 Z3164 125) 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,Z3806,Z1161,Z1161⟩,⟨(R u34 Z1906 34),(R u114 Z4126 114),(R u34 Z1906 34),(R u34 Z1906 34)⟩,Z2620⟩,⟨⟨(R u65 Z450 65),(R u63 Z3244 63),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,Z3875,Z1364,Z1364⟩,⟨Z2064,Z4158,Z2064,Z2064⟩,(R u63 Z2815 63)⟩,⟨⟨(R u79 Z656 79),Z3539,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1470 u61 61),Z4038,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2211,(R Z2934 u61 61)⟩,⟨⟨Z961,Z3680,Z961,Z961⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z4063,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,Z2329,(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3094,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z967 u81 81) u84 84),Z3719,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1790,Z4111,Z1790,Z1790⟩,(R u63 Z2396 63)⟩,⟨⟨(R u8 Z310 8),(R Z3199 u61 61),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u8 Z1192 8),Z3830,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨Z1982,(R u114 Z4142 114),Z1982,Z1982⟩,Z2652⟩,⟨⟨(R u79 Z551 79),(R u63 Z3266 63),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1381,Z3883,Z1381,Z1381⟩,⟨(R (R Z2115 u97 97) u106 106),Z4164,(R (R Z2115 u97 97) u106 106),(R (R Z2115 u97 97) u106 106)⟩,(R u63 Z2824 63)⟩,⟨⟨(R u78 Z707 78),Z3574,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u125 Z1493 125),Z4045,(R u125 Z1493 125),(R u125 Z1493 125)⟩,Z2223,Z2966⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 (R u125 Z3151 125) 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,Z3756,Z1129,Z1129⟩,⟨(R (R Z1795 u97 97) u100 100),(R u114 Z4117 114),(R (R Z1795 u97 97) u100 100),(R (R Z1795 u97 97) u100 100)⟩,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z3229 u118 118) u122 122) u128 128),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1248,Z3858,Z1248,Z1248⟩,⟨(R (R Z2008 u111 111) u119 119),(R u114 Z4150 114),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩,(R Z2722 u61 61)⟩,⟨⟨Z558,Z3333,Z558,Z558⟩,⟨(R (R Z1393 u95 95) u123 123),Z4017,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2183,Z2881⟩,⟨⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z3579,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z4049,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,Z2283,(R u63 Z3024 63)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u127 (R u125 Z3161 125) 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,Z3789,Z1154,Z1154⟩,⟨Z1866,Z4121,Z1866,Z1866⟩,Z2615⟩,⟨⟨(R u65 Z446 65),(R u63 Z3236 63),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z3862,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u8 Z2021 8),Z4155,(R u8 Z2021 8),(R u8 Z2021 8)⟩,(R u63 Z2808 63)⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z3341,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z4030,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2196,(R (R (R (R Z2907 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨Z935,Z3620,Z935,Z935⟩,⟨(R u96 Z1643 96),Z4060,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2311,(R u63 Z3031 63)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u127 (R u125 Z3165 125) 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3826,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 Z1911 34),Z4127,(R u34 Z1911 34),(R u34 Z1911 34)⟩,(R (R (R (R Z2641 u113 113) u116 116) u119 119) u123 123)⟩,⟨⟨(R (R (R (R Z509 u66 66) u76 76) u90 90) u106 106),(R u63 Z3245 63),(R (R (R (R Z509 u66 66) u76 76) u90 90) u106 106),(R (R (R (R Z509 u66 66) u76 76) u90 90) u106 106)⟩,⟨Z1366,Z3876,Z1366,Z1366⟩,⟨Z2076,Z4159,Z2076,Z2076⟩,(R u63 Z2817 63)⟩,⟨⟨(R u79 Z657 79),Z3540,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1471 u61 61),Z4039,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R (R Z2217 u111 111) u123 123),(R Z2935 u61 61)⟩,⟨⟨Z962,Z3683,Z962,Z962⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4064,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R u112 Z2358 112),Z3071⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1779042 ok1779042)
