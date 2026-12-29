import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1597603) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 62128917192721) (lf 2040051)) (node (node (lf 3422740499) (lf 128655343566906) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 123709622509769) (lf 3440927)) (node (node (lf 32437673615379) (lf 131956025983066) (lf 32437673615379) (lf 32437673615379)) (lf 103366643826858) (lf 193520556769360) (lf 3408225)) (node (lf 417827) (lf 1026937276964864194) (lf 110016382146554406048989228) (lf 10939990040))) (node (node (node (lf 581639) (lf 16241680498) (lf 581639) (lf 581639)) (lf 3288719399) (lf 102158438020455122562727954) (lf 1693419987324829752)) (node (node (lf 29139004497941) (lf 136352327729216) (lf 29139004497941) (lf 29139004497941)) (lf 16443187381) (lf 121510733439179) (lf 3277107)) (node (node (lf 120407194820747) (lf 16107044965) (lf 120407194820747) (lf 120407194820747)) (lf 68723839311901) (lf 958565) (lf 3342701)) (node (lf 1876149) (lf 7047028745) (lf 876623) (lf 136349643374616))) (node (node (node (lf 2885787659) (lf 126455514972206) (lf 2885787659) (lf 2885787659)) (lf 62126769446953) (lf 14564368595) (lf 139104597409980)) (node (node (lf 30238650327047) (lf 16241279043) (lf 30238650327047) (lf 30238650327047)) (lf 1515577) (lf 68725987057749) (lf 3440961)) (node (node (lf 8117414155484147122316) (lf 138554169589866) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7084401006900703232156) (lf 128108608413863) (lf 3539321)) (node (lf 8486322021408760414342) (lf 129207314768011) (lf 132506990543024) (lf 128653330300956))) (node (node (node (lf 5301739527) (lf 126456051843126) (lf 5301739527) (lf 5301739527)) (lf 7084346957107568115856) (lf 14564384967) (lf 3383707)) (node (node (lf 7896026202252887867526) (lf 16912449614) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288703129) (lf 121510733389981) (lf 3293523)) (node (lf 10537345169) (lf 811075) (lf 9150666052578913616040) (lf 102264245534736)) (node (lf 1400875) (lf 15906513101) (lf 66528306159701) (lf 123155906297886)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 3288702989) (lf 132506252353737) (lf 1990887)) (node (node (lf 5570453523) (lf 138550948364346) (lf 5570453523) (lf 5570453523)) (lf 8929061901273685835922) (lf 123709622493337) (lf 3195173)) (node (node (lf 85232590957988797898440714) (lf 15033213024) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 102816283967642) (lf 15101272273) (lf 3539297)) (node (lf 1466531) (lf 56630687948871) (lf 139104127639757) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 11208302727) (lf 11208302727)) (lf 385063) (lf 120410953375891) (lf 136905641238745)) (node (node (lf 99516339658901) (lf 14362001475) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 120960977617050) (lf 3408183)) (node (node (lf 6862900449933387776138) (lf 16643981413) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 103916399665309) (lf 2007269) (lf 3359091)) (node (lf 56628540153895) (lf 14564335817) (lf 647215) (lf 10940022812))) (node (node (node (lf 2885902347) (lf 136351119769646) (lf 2885902347) (lf 2885902347)) (lf 132503030849709) (lf 16443449557) (lf 1139544861982818492)) (node (node (lf 84022336846697872777953286) (lf 16912449603) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953558569) (lf 68725987057693) (lf 3178821)) (node (node (lf 10671579287) (lf 136355683172466) (lf 10671579287) (lf 10671579287)) (lf 1441187618913452080) (lf 1908841) (lf 3391869)) (node (lf 7046766631) (lf 5436448843) (lf 1666395641519816786) (lf 138548935098396))) (node (node (node (lf 5301854219) (lf 136351656640566) (lf 5301854219) (lf 5301854219)) (lf 32439284441139) (lf 53332287348809) (lf 3277077)) (node (node (lf 10330573028832560988180) (lf 15369683030) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 136902151184537) (lf 139103322218701) (lf 3424599)) (node (lf 15100780689) (lf 1859779) (lf 59930565173323) (lf 9664315408)) (node (lf 129204361732267) (lf 5436465227) (lf 68727597867061) (lf 131951999451166)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 1728595) (lf 1892535)) (node (node (lf 12013723795) (lf 117660629778496) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 136903761928345) (lf 3162407)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026781) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 10773348927599370633250) (lf 1035945575462789314) (lf 8855504637150434525356) (lf 117657945423896))) (node (node (node (lf 891803995751907463) (lf 11677491246) (lf 891803995751907463) (lf 891803995751907463)) (lf 11812593834) (lf 1744981) (lf 1711436585663037500)) (node (node (lf 17044108140563) (lf 15033983072) (lf 17044108140563) (lf 17044108140563)) (lf 1396146674501828630) (lf 1810525) (lf 3359035)) (node (node (lf 51129237069845) (lf 128658296356966) (lf 51129237069845) (lf 51129237069845)) (lf 139100906021021) (lf 7047274535) (lf 3539315)) (node (lf 96218610196615) (lf 14564270217) (lf 7584161873) (lf 105563585773596))) (node (node (node (lf 13624369291) (lf 12214362166) (lf 13624369291) (lf 13624369291)) (lf 132504104607919) (lf 9003002018649834406036) (lf 3227907)) (node (node (lf 100615985504407) (lf 15033172046) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136281) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 12953313437) (lf 175926222979120) (lf 108807456308923179341512744) (lf 3539325)) (node (lf 89464347826477860678582280) (lf 7315529805) (lf 16443662563) (lf 100066161770526))) (node (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 66526426882073) (lf 3490073)) (node (node (lf 17044376608779) (lf 133055269191766) (lf 17044376608779) (lf 17044376608779)) (lf 1414163272303001642) (lf 139103053652125) (lf 3359067)) (node (lf 15101075609) (lf 1679555) (lf 129207851638955) (lf 126453501706256)) (node (lf 129204361715851) (lf 647243) (lf 139104664576181) (lf 11677319203)))) (node (node (node (node (lf 73735) (lf 15704809578) (lf 73735) (lf 73735)) (lf 15906250925) (lf 63227757748243) (lf 66528305946681)) (node (node (lf 14161436819) (lf 126456722931776) (lf 14161436819) (lf 14161436819)) (lf 12685058227) (lf 1558296054712647754) (lf 3244331)) (node (node (lf 120409073885339) (lf 15435874405) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 8929278099347788546210) (lf 3309929)) (node (lf 1482921) (lf 5973352521) (lf 925799) (lf 126454038577176))) (node (node (node (lf 900812294115631238) (lf 119858445107246) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622097) (lf 6241853525) (lf 139104664527037)) (node (node (lf 47832447000599) (lf 15704342595) (lf 47832447000599) (lf 47832447000599)) (lf 12282388647) (lf 53332555816989) (lf 3522875)) (node (node (lf 12684861595) (lf 138553901154406) (lf 12684861595) (lf 12684861595)) (lf 139101174472877) (lf 15638257891) (lf 3408249)) (node (lf 127005338427527) (lf 58829979639883) (lf 132507057660081) (lf 119857237147676))) (node (node (node (lf 918828891648401546) (lf 119858981978166) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751733905) (lf 1540279456911474710) (lf 3350935)) (node (node (lf 100615985488007) (lf 15704342606) (lf 100615985488007) (lf 100615985488007)) (lf 66524816023577) (lf 123709890977949) (lf 3342667)) (node (lf 15100797081) (lf 106115490054320) (lf 136905372803273) (lf 86871082516496)) (node (lf 12416589993) (lf 14027432139) (lf 16309313715) (lf 13087522846))) (node (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (lf 102816485367955) (lf 66526426767385) (lf 3490077)) (node (node (lf 50029725442067) (lf 14630559834) (lf 50029725442067) (lf 50029725442067)) (lf 103916399648939) (lf 1843297) (lf 3539291)) (node (lf 1008911880251736208) (lf 1876169) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 8633859947400709554314) (lf 53331750412361) (lf 9298276040563618513108) (lf 12482723875))))) (node (node (node (node (node (lf 1138823) (lf 639011) (lf 1138823) (lf 1138823)) (lf 3020251149) (lf 101553901283135817486237712) (lf 2040039)) (node (node (lf 5570224147) (lf 131953878499386) (lf 5570224147) (lf 5570224147)) (lf 8929061901273753084066) (lf 136904298930391) (lf 3490079)) (node (node (lf 32437673615371) (lf 133055537627226) (lf 32437673615371) (lf 32437673615371)) (lf 103366643826842) (lf 1585320401323098192) (lf 3440993)) (node (lf 811043) (lf 1630279) (lf 139104396091627) (lf 95667712540696))) (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 120410953392339) (lf 16712114361)) (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (lf 12685058197) (lf 121510733439131) (lf 3309875)) (node (node (lf 120409073901723) (lf 16108003440) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187765) (lf 1876195) (lf 3211631)) (node (lf 1026919682631073954) (lf 14027399367) (lf 876591) (lf 138548666662936))) (node (node (node (lf 221195) (lf 128654538260526) (lf 221195) (lf 221195)) (lf 62126769446929) (lf 14832804051) (lf 139104597278908)) (node (node (lf 47830836371463) (lf 16241942642) (lf 47830836371463) (lf 47830836371463)) (lf 35737953558581) (lf 53332555767837) (lf 3506497)) (node (node (lf 1302559) (lf 133057014022256) (lf 1302559) (lf 1302559)) (lf 9298010295745849426076) (lf 15504007335) (lf 3187075)) (node (lf 1384489) (lf 981896882577490058) (lf 132506722107568) (lf 131951865233436))) (node (node (node (lf 3154370577) (lf 128655075131446) (lf 3154370577) (lf 3154370577)) (lf 8855234388183685070992) (lf 1777753) (lf 3211535)) (node (node (lf 7896026205551422750854) (lf 119861129461846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184565) (lf 139103053766813) (lf 3342675)) (node (lf 12953297049) (lf 1630403) (lf 1925227) (lf 105562780467216)) (node (lf 58827831894059) (lf 15906611405) (lf 66528306159669) (lf 15369224222)))) (node (node (node (node (lf 1204363) (lf 14630469667) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 132505178546321) (lf 1990871)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 136903762026649) (lf 3227941)) (node (node (lf 87421711769747) (lf 15369764960) (lf 87421711769747) (lf 87421711769747)) (lf 1548349) (lf 123709823844560) (lf 3162467)) (node (lf 1859747) (lf 47834057990151) (lf 139104127639725) (lf 10201096216))) (node (node (node (lf 11208417415) (lf 100067235512366) (lf 11208417415) (lf 11208417415)) (lf 97318524510375) (lf 133605361344659) (lf 1121530463204868280)) (node (node (lf 954848893111279762) (lf 14362894422) (lf 954848893111279762) (lf 954848893111279762)) (lf 31339772796951) (lf 120960977551514) (lf 3424567)) (node (node (lf 8043492070650799079562) (lf 16644874360) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 139100906021045) (lf 1892455) (lf 3391859)) (node (lf 56628540137479) (lf 15638077641) (lf 13503521123394619293742) (lf 95667980976156))) (node (node (node (lf 5033385995) (lf 138550143057966) (lf 5033385995) (lf 5033385995)) (lf 106114751783081) (lf 16443482325) (lf 3162371)) (node (node (lf 84023517546404981246148614) (lf 16913031292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 35737953558553) (lf 68725718556701) (lf 3195205)) (node (node (lf 10671571094) (lf 138554706460786) (lf 10671571094) (lf 10671571094)) (lf 1441187618913452080) (lf 66528037642343) (lf 3416479)) (node (lf 3825606697) (lf 7315497035) (lf 1666395641519816754) (lf 10603487262))) (node (node (node (lf 5301854215) (lf 138550679928886) (lf 5301854215) (lf 5301854215)) (lf 63225878454323) (lf 66526963769431) (lf 3211543)) (node (node (lf 10330573028832560988168) (lf 126458199326806) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 9150449853405433594024) (lf 123709890863261) (lf 3490135)) (node (lf 15101075613) (lf 630857) (lf 130307900334283) (lf 117657408552976)) (node (lf 129205167038635) (lf 5436465223) (lf 112434676557187076642734132) (lf 133051511095326)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 63227757764691) (lf 1761463)) (node (node (lf 14161207443) (lf 119859653066816) (lf 14161207443) (lf 14161207443)) (lf 7852204085) (lf 9150593986187843240136) (lf 3211559)) (node (node (lf 120407060603027) (lf 133055940280416) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311931) (lf 133606435250403) (lf 3178857)) (node (lf 1417379) (lf 963880284776317062) (lf 9298226494919463764140) (lf 119856968712216))) (node (node (node (lf 22541129293831) (lf 13087653934) (lf 22541129293831) (lf 22541129293831)) (lf 11812593830) (lf 5973385299) (lf 1711436585662906428)) (node (node (lf 47830433718291) (lf 1876163) (lf 47830433718291) (lf 47830433718291)) (lf 1396146674501730326) (lf 53332555817045) (lf 3391803)) (node (node (lf 10478164980977407000588) (lf 131956831289446) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 106115557138589) (lf 6913024071) (lf 3342709)) (node (lf 127005338443943) (lf 15638012041) (lf 7584161841) (lf 13087506460))) (node (node (node (lf 13624500363) (lf 13087719478) (lf 13624500363) (lf 13624500363)) (lf 132503030849681) (lf 1761367) (lf 3260675)) (node (node (lf 100615582834823) (lf 827470) (lf 100615582834823) (lf 100615582834823)) (lf 35737953542169) (lf 123709890978005) (lf 3342661)) (node (lf 15100797085) (lf 106115557171377) (lf 136905372803303) (lf 3383707)) (node (lf 11879653543) (lf 5436448781) (lf 16443662547) (lf 102265185058846))) (node (node (node (lf 5436219409) (lf 12482887738) (lf 5436219409) (lf 5436219409)) (lf 92487031301390908245950482) (lf 66526963769429) (lf 3522841)) (node (node (lf 32437673631771) (lf 136353804124246) (lf 32437673631771) (lf 32437673631771)) (lf 1414163272303001626) (lf 8265136760400524181660) (lf 3391835)) (node (lf 15101075601) (lf 1745091) (lf 129758144512202) (lf 128652524994576)) (node (lf 129205167022219) (lf 647239) (lf 139104933028053) (lf 11678277678)))) (node (node (node (node (lf 2617319431) (lf 16107044899) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 63228026183699) (lf 1693419988130267224)) (node (node (lf 7748434236364146507923) (lf 128655746220096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170901) (lf 1558296054712647706) (lf 3309867)) (node (node (lf 102815008776339) (lf 15436914790) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311925) (lf 827491) (lf 3342697)) (node (lf 1876137) (lf 7047094345) (lf 925775) (lf 128653061865496))) (node (node (node (lf 900812294652559497) (lf 123156980039726) (lf 900812294652559497) (lf 900812294652559497)) (lf 35737416605713) (lf 7852466261) (lf 139104664395965)) (node (node (lf 30238650327059) (lf 15705071722) (lf 30238650327059) (lf 30238650327059)) (lf 12282388631) (lf 68725718605909) (lf 3350935)) (node (node (lf 14832345243) (lf 131957099724906) (lf 14832345243) (lf 14832345243)) (lf 139101174472861) (lf 128108608643239) (lf 3424633)) (node (lf 6715398561535624495238) (lf 50033081278475) (lf 132506789224625) (lf 123155772080156))) (node (node (node (lf 2080514059) (lf 123157516910646) (lf 2080514059) (lf 2080514059)) (lf 132504104607913) (lf 1540279456911376406) (lf 3449251)) (node (node (lf 118208171532423) (lf 16107044942) (lf 118208171532423) (lf 118208171532423)) (lf 106115288719541) (lf 139103053766869) (lf 3211601)) (node (lf 12953313425) (lf 581699) (lf 136905372803241) (lf 10939924496)) (node (lf 15637815465) (lf 14832738507) (lf 1099011914909499570) (lf 10603839518))) (node (node (node (lf 1812111379) (lf 12483076154) (lf 1812111379) (lf 1812111379)) (lf 133603213615283) (lf 103972048106303450790821912) (lf 3522845)) (node (node (lf 32437539397643) (lf 15369715802) (lf 32437539397643) (lf 32437539397643)) (lf 103916399583387) (lf 1585320401323098192) (lf 3244381)) (node (lf 1008911880117485712) (lf 1745101) (lf 129207784521898) (lf 138548129792016)) (node (lf 8633913990596238000266) (lf 62128917192783) (lf 9298276040563618513076) (lf 12483584058))))) (node (node (node (node (node (lf 1204359) (lf 1335374) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 132506252353741) (lf 2040023)) (node (node (lf 3422773267) (lf 133053390143546) (lf 3422773267) (lf 3422773267)) (lf 8929043885775664726162) (lf 136903762043081) (lf 3522847)) (node (node (lf 50029859659787) (lf 136354072559706) (lf 50029859659787) (lf 50029859659787)) (lf 103366643761306) (lf 123709890961617) (lf 3490145)) (node (lf 1368227) (lf 47834058006599) (lf 132507057873101) (lf 100065759117336))) (node (node (node (lf 4764917767) (lf 16644333688) (lf 4764917767) (lf 4764917767)) (lf 401455) (lf 120410819158163) (lf 16712016089)) (node (node (lf 10182981059645284720658) (lf 639043) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443220149) (lf 121510733373595) (lf 3391797)) (node (node (lf 120409073868947) (lf 16241279077) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187757) (lf 1908965) (lf 3285391)) (node (lf 1368103) (lf 14564270279) (lf 843855) (lf 86871887822876))) (node (node (node (lf 352267) (lf 131953073193006) (lf 352267) (lf 352267)) (lf 91882494582086001678942224) (lf 16443416787) (lf 139104060407996)) (node (node (lf 47832447049751) (lf 16643981379) (lf 47832447049751) (lf 47832447049751)) (lf 31339772813337) (lf 68725987057741) (lf 3522881)) (node (node (lf 2080595991) (lf 136355548954736) (lf 2080595991) (lf 2080595991)) (lf 9298023808193998979228) (lf 15503777959) (lf 3219847)) (node (lf 3288670247) (lf 1053954476615417994) (lf 1990771) (lf 133051376877596))) (node (node (node (lf 5301854225) (lf 131953610063926) (lf 5301854225) (lf 5301854225)) (lf 8855301943827363070096) (lf 53332287348821) (lf 3244303)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 106115288604825) (lf 139103322218709) (lf 3359063)) (node (lf 15100780697) (lf 1663171) (lf 7315742819) (lf 9664225296)) (node (lf 90068884478223274941366282) (lf 15906480269) (lf 68727329415253) (lf 126454441230366)))) (node (node (node (node (lf 1335435) (lf 14631067738) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 132506252353681) (lf 1990839)) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (lf 3825639475) (lf 136904298930377) (lf 3309861)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026805) (lf 1859683) (lf 3228003)) (node (lf 368681) (lf 98531217785703672605851654) (lf 139104396091597) (lf 13087473688))) (node (node (node (lf 13355901063) (lf 102266258800686) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 8043744303020015894674) (lf 2072701)) (node (node (lf 954862087519248530) (lf 14631329882) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437233557518980268054) (lf 990912328639266970) (lf 3506487)) (node (node (lf 8043618171440365453450) (lf 16912449637) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 103916399599773) (lf 57731273482279) (lf 3424627)) (node (lf 88859811084653856798556166) (lf 14027399305) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 5033517067) (lf 102266795671606) (lf 5033517067) (lf 5033517067)) (lf 132503030849705) (lf 14832803989) (lf 3187075)) (node (node (lf 87421443301523) (lf 14362001486) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023607) (lf 68725718491165) (lf 3227973)) (node (node (lf 10671595673) (lf 138555109113976) (lf 10671595673) (lf 10671595673)) (lf 175926223011896) (lf 66527500755017) (lf 3441021)) (node (lf 7046832169) (lf 5167996941) (lf 1666395641519685682) (lf 10940039198))) (node (node (node (lf 5301985311) (lf 105565599039546) (lf 5301985311) (lf 5301985311)) (lf 32439284424723) (lf 53332287348761) (lf 3277079)) (node (node (lf 7969822186296669536392) (lf 128657222615126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150418326558640242840) (lf 139103322218653) (lf 3539287)) (node (lf 12953264273) (lf 11953940565911115726914) (lf 130307900334251) (lf 119856431841296)) (node (lf 102816082649227) (lf 663631) (lf 139104933028083) (lf 136350046027806)))) (node (node (node (node (lf 873787397950750854) (lf 15436374118) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906218155) (lf 63228026200147) (lf 1117025763931635894)) (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (lf 93091568025198314593337364) (lf 1794139) (lf 3309863)) (node (node (lf 102814874558603) (lf 136354475212896) (lf 102814874558603) (lf 102814874558603)) (lf 33539064504349) (lf 8634112179769926238370) (lf 3211625)) (node (lf 1482915) (lf 1646665) (lf 9298240007367613317292) (lf 123155503644696))) (node (node (node (lf 110511187370119) (lf 11677581358) (lf 110511187370119) (lf 110511187370119)) (lf 11745444006) (lf 6241820755) (lf 1711436585126035516)) (node (node (lf 30238650343447) (lf 15435874371) (lf 30238650343447) (lf 30238650343447)) (lf 1396146124410372118) (lf 53332555817037) (lf 3440955)) (node (node (lf 10478164998020038606868) (lf 133056342933606) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 139101174472885) (lf 6913024039) (lf 3252619)) (node (lf 100617059360903) (lf 1663051) (lf 7583965233) (lf 10469621788))) (node (node (node (lf 15944059559947) (lf 12214452278) (lf 15944059559947) (lf 15944059559947)) (lf 132504104607917) (lf 48934106587159) (lf 3293443)) (node (node (lf 100615985488019) (lf 1876046) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023605) (lf 123709890977997) (lf 3342663)) (node (lf 10671562897) (lf 12953559225) (lf 132506789404873) (lf 83572547584016)) (node (lf 12416524455) (lf 7315628109) (lf 16443662515) (lf 105563719991326))) (node (node (node (lf 14027202705) (lf 117660227125306) (lf 14027202705) (lf 14027202705)) (lf 92487031319405306755432466) (lf 66526963769417) (lf 3244315)) (node (node (lf 50029859676187) (lf 138552827412566) (lf 50029859676187) (lf 50029859676187)) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3440987)) (node (lf 864778000343957648) (lf 1679561) (lf 129758144512170) (lf 131951059927056)) (node (lf 6862972516324592599178) (lf 1712209) (lf 139104933028021) (lf 12214255651)))) (node (node (node (node (lf 188423) (lf 16107462768) (lf 188423) (lf 188423)) (lf 1433647) (lf 102157552558725185994768402) (lf 1693419988130267192)) (node (node (lf 1220629) (lf 131954281152576) (lf 1220629) (lf 1220629)) (lf 16443154611) (lf 1558296054712582170) (lf 3211569)) (node (node (lf 120407194820755) (lf 15704342629) (lf 120407194820755) (lf 120407194820755)) (lf 35738221912093) (lf 860261) (lf 3244397)) (node (lf 1482925) (lf 5436416009) (lf 925743) (lf 131951596797976))) (node (node (node (lf 1138699) (lf 11677769774) (lf 1138699) (lf 1138699)) (lf 62126769446957) (lf 6241820693) (lf 139104127525053)) (node (node (lf 47830836371475) (lf 16107044931) (lf 47830836371475) (lf 47830836371475)) (lf 12282290327) (lf 68725718605901) (lf 3375425)) (node (node (lf 14832607389) (lf 133056611369066) (lf 14832607389) (lf 14832607389)) (lf 139100905971869) (lf 15638257863) (lf 3449251)) (node (lf 8486322024707362447522) (lf 99740291179273090748661770) (lf 132506990739664) (lf 15369207836))) (node (node (node (lf 5301739531) (lf 12214640694) (lf 5301739531) (lf 5301739531)) (lf 132503030800529) (lf 1540278906820018198) (lf 3514795)) (node (node (lf 118209782210711) (lf 16241279054) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974297) (lf 121510733455517) (lf 3162451)) (node (lf 15100797073) (lf 614467) (lf 132506789159081) (lf 95667175669776)) (node (lf 15637881001) (lf 15906480331) (lf 2007157) (lf 117658348077086))) (node (node (node (lf 3422724115) (lf 15369453626) (lf 3422724115) (lf 3422724115)) (lf 102816619585683) (lf 123709622509781) (lf 3359007)) (node (node (lf 50029725442059) (lf 126458467762266) (lf 50029725442059) (lf 50029725442059)) (lf 102816351084699) (lf 193520556802136) (lf 3318163)) (node (lf 319523) (lf 1876173) (lf 1941613) (lf 85772107743256)) (node (lf 8633913991695749628042) (lf 53331750412305) (lf 9150688575524852891828) (lf 12885426211))))) (node (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 132505178579089) (lf 2039991)) (node (node (lf 5570256915) (lf 136351925076026) (lf 5570256915) (lf 5570256915)) (lf 8929061900174174208146) (lf 136904298930389) (lf 3178789)) (node (node (lf 50031738740763) (lf 138553095848026) (lf 50031738740763) (lf 50031738740763)) (lf 846779546229620890) (lf 15101305041) (lf 3514795)) (node (lf 1400995) (lf 56630687899719) (lf 132507057873069) (lf 102264782405656))) (node (node (node (lf 4765048839) (lf 16912449571) (lf 4765048839) (lf 4765048839)) (lf 3154468903) (lf 133605361377491) (lf 16712016057)) (node (node (lf 10182981059645553156114) (lf 1597518) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 9002857885867424759956) (lf 120960977617098) (lf 3359031)) (node (node (lf 120409073868939) (lf 16242221170) (lf 120409073868939) (lf 120409073868939)) (lf 139101174472891) (lf 1941733) (lf 3309935)) (node (lf 30239724216359) (lf 15638012103) (lf 843823) (lf 10469269532))) (node (node (node (lf 614411) (lf 133052584837166) (lf 614411) (lf 614411)) (lf 106114751783085) (lf 14832836821) (lf 1139544861982818492)) (node (node (lf 47832446984199) (lf 16644595832) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136309) (lf 53332555702301) (lf 3547567)) (node (node (lf 157232243359766) (lf 138554572243056) (lf 157232243359766) (lf 157232243359766)) (lf 35738222010417) (lf 1044962122311188646) (lf 3375485)) (node (lf 3825541159) (lf 1679437) (lf 64329148424243) (lf 136349911810076))) (node (node (node (lf 5301985297) (lf 133053121708086) (lf 5301985297) (lf 5301985297)) (lf 1466419) (lf 66526426882133) (lf 3178773)) (node (node (lf 48932092846103) (lf 14362124374) (lf 48932092846103) (lf 48932092846103)) (lf 136902151184553) (lf 123709890928797) (lf 3408215)) (node (lf 12953297041) (lf 1728707) (lf 7315742763) (lf 13087408144)) (node (lf 102816082665643) (lf 5436465227) (lf 68727329415221) (lf 128653464518686)))) (node (node (node (node (lf 1597579) (lf 15033172003) (lf 1597579) (lf 1597579)) (lf 7315234829) (lf 1008921229187940496) (lf 1892567)) (node (node (lf 10403111059) (lf 12885540928) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 123709622395033) (lf 3326245)) (node (node (lf 120407194837147) (lf 128657893703776) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026797) (lf 63229100089443) (lf 3309923)) (node (lf 434221) (lf 127007083520135) (lf 139104396091565) (lf 10201186328))) (node (node (node (lf 13356032135) (lf 105564793733166) (lf 13356032135) (lf 13356032135)) (lf 96768768688294) (lf 8929188018558074372242) (lf 1711436585663037532)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 1396146674501828646) (lf 120410617757850) (lf 3522871)) (node (node (lf 1286173) (lf 16913309820) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 7047274567) (lf 3506547)) (node (lf 100617059377319) (lf 15638143177) (lf 7584194665) (lf 102265050841116))) (node (node (node (lf 11476885643) (lf 105565330604086) (lf 11476885643) (lf 11476885643)) (lf 106114751783057) (lf 16443416725) (lf 3195139)) (node (node (lf 87421443301511) (lf 14630469710) (lf 87421443301511) (lf 87421443301511)) (lf 66524279136297) (lf 105180088500219139439820828) (lf 3260741)) (node (lf 10671595665) (lf 175926223011888) (lf 66527500754985) (lf 3506557)) (node (lf 7046897705) (lf 6241787981) (lf 1666395090623021106) (lf 95668115193886))) (node (node (node (lf 9961593105863934033926) (lf 12482797626) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 63225878470707) (lf 66526426882121) (lf 3375385)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 139103053717661) (lf 3293529)) (node (lf 15100747921) (lf 1646787) (lf 130307900137643) (lf 123154966773776)) (node (lf 129205167055019) (lf 5302214727) (lf 139104664576213) (lf 138549069316126)))) (node (node (node (node (lf 1105927) (lf 15704342563) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 63228026216531) (lf 2039929)) (node (node (lf 14161240211) (lf 15369502784) (lf 14161240211) (lf 14161240211)) (lf 12416622771) (lf 51133398212635) (lf 3424553)) (node (node (lf 120407060603019) (lf 138553498501216) (lf 120407060603019) (lf 120407060603019)) (lf 33539064438813) (lf 8929260084949279064226) (lf 3228009)) (node (lf 1417385) (lf 5436416071) (lf 925803) (lf 15369175064))) (node (node (node (lf 110511187435657) (lf 117659421818926) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 7852433491) (lf 139104664527069)) (node (node (lf 47830836387863) (lf 15436636262) (lf 47830836387863) (lf 47830836387863)) (lf 100617327796375) (lf 68725987057755) (lf 3506491)) (node (node (lf 10478164998020038606860) (lf 136354877866086) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 106115557073053) (lf 6912794663) (lf 3375481)) (node (lf 127005875364007) (lf 50033081294923) (lf 132507057856689) (lf 117658213859356))) (node (node (node (lf 24740957921293) (lf 117659958689846) (lf 24740957921293) (lf 24740957921293)) (lf 132503030833297) (lf 1540279456911474758) (lf 3326211)) (node (node (lf 118208171532435) (lf 15435874382) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023593) (lf 139103322218715) (lf 3162443)) (node (lf 12953313433) (lf 12953559217) (lf 132506789404841) (lf 85771570872336)) (node (lf 15637749927) (lf 7315496973) (lf 134706483716275) (lf 10603749406))) (node (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (lf 102816619602099) (lf 66526963769369) (lf 3391773)) (node (node (lf 32437539397651) (lf 123159932829786) (lf 32437539397651) (lf 32437539397651)) (lf 1414162721943142426) (lf 9298167940976408625308) (lf 3490139)) (node (lf 1008893188419813520) (lf 1745097) (lf 129758144315562) (lf 133050571571216)) (node (lf 8633913991695816810658) (lf 53331750412365) (lf 139104664330421) (lf 12215148598)))) (node (node (node (node (lf 319495) (lf 16241279011) (lf 319495) (lf 319495)) (lf 26941189349415) (lf 102158438002440724053245970) (lf 1693419988130136120)) (node (node (lf 15944596496403) (lf 133053792796736) (lf 15944596496403) (lf 15944596496403)) (lf 12685090997) (lf 1558295504352788506) (lf 3162419)) (node (node (lf 102815008776331) (lf 15705350250) (lf 102815008776331) (lf 102815008776331)) (lf 68723839311917) (lf 893029) (lf 3309933)) (node (lf 1876141) (lf 7047159881) (lf 876647) (lf 133051108442136))) (node (node (node (lf 106507) (lf 15369355310) (lf 106507) (lf 106507)) (lf 35737416572945) (lf 7852433429) (lf 139104597410012)) (node (node (lf 47832446984211) (lf 16107724912) (lf 47832446984211) (lf 47832446984211)) (lf 828762948696850582) (lf 68725718605853) (lf 3408193)) (node (node (lf 121508719730837) (lf 136355146301546) (lf 121508719730837) (lf 121508719730837)) (lf 139100905906333) (lf 15638257831) (lf 3506553)) (node (lf 8486285992611741450374) (lf 129207314784459) (lf 132506990739632) (lf 126454307012636))) (node (node (node (lf 2080514055) (lf 15369420854) (lf 2080514055) (lf 2080514055)) (lf 132504104607889) (lf 14564384979) (lf 3547567)) (node (node (lf 118209782145159) (lf 16643981390) (lf 118209782145159) (lf 118209782145159)) (lf 106115288719529) (lf 139103053766861) (lf 3277139)) (node (lf 15101075615) (lf 680003) (lf 9150634525732254580904) (lf 100065222246416)) (node (lf 15637749897) (lf 14832771277) (lf 68727597867123) (lf 119857371365406))) (node (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 136903762043093) (lf 3408159)) (node (node (lf 50031738724379) (lf 128657491050586) (lf 50031738724379) (lf 50031738724379)) (lf 846779546229620890) (lf 193520556802128) (lf 3375457)) (node (lf 352291) (lf 1876181) (lf 68726792478765) (lf 86871619387416)) (node (lf 1417261) (lf 62127843434513) (lf 9298262528114529304756) (lf 12886237248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x253e2cc859b11ad 0x21024a8c3a90701 0x21124a9c9330b3a 0x254e4a985990b4e) (w 0x1af433ec7530cf9 0x255e23b879892ab 0x251448884770f39 0x256e083814692b3)) (q (w 0xd44362c65f0d89 0x24dc4ab890c92bb 0x257e39e873a92af 0xd4430e89618d82) (w 0x187c32f874092c7 0x1cf438149658d0a 0x140439dc73b12cf 0x1bfa4b5c61f12d3))) (q (q (w 0x1d4c39b496d8cfa 0x25c63a986fe92df 0x1bfc358c7530d61 0x1fa4200875892e7) (w 0x1b4437e868c92eb 0xd424bbc36d0322 0x1a9a4bcc61f12c2 0xda42b9496f92de)) (q (w 0x197c342497b86ca 0x25f60f782348d0b 0x25fe48084b90f85 0x1f0a4c0c0c512b5) (w 0x100428049838622 0x165c2cf8932930b 0x6241408014930f 0x1a7e3a1869e9313)))) (q (q (q (w 0x262e0c882730d0e 0xd2a4c6c2cd055d 0x924118498f8626 0x19024c9c1e91323) (w 0x1af24cac213042a 0x266617889978d62 0x228a4cdc313069a 0x2676449889509ae)) (q (w 0x1b324cfc5830b79 0x133c1b686fb0e6a 0x26862c18572899f 0x1b3a4d1c2e10345) (w 0x1c024d2c6690e4a 0x524d3c7490e96 0x1c124d4c8ab1012 0x26b636189ab8e0e))) (q (q (w 0x196c35549af89fe 0x1aae4b684fe8cb7 0x26c63a4874b0d7d 0x45c00a49b3869e) (w 0x1d4c37849b58226 0x1ada4dbc6ff0de3 0x1d2c35949b98cba 0x1bda4ddc67f0d67)) (q (w 0x26d443b49b99372 0x524dac8710ff6 0x454406c8ad101a 0x26d64da81190222) (w 0xd3a4dec6f10e8d 0x232c00a49bf935e 0x1ffc00a48cb9052 0x22c400a47ff911a))))) (q (q (q (q (w 0x1fec00a48119022 0x269405247fb90e2 0x13941c040a586da 0xb944d148b189d2) (w 0x26964d6834e9347 0x270600780130251 0x270e1b28367094d 0xaca4e2c7530d4d)) (q (w 0x258430f49c792de 0x272e4e286bc9393 0x197435649cd8566 0x274634182b3139f) (w 0x274e29385290c7d 0x1a044eac73d0dd1 0x1b924ecc45b13af 0x276e39b86e58ea6))) (q (q (w 0x524eec65b0d01 0x23ca3fbc8530fee 0x277e4488857059a 0x21a24f0c4df0701) (w 0x278e42d885708d6 0x1d224f2c6e50dfd 0x197434147498e96 0x225416689148d07)) (q (w 0x1c1427f49e790b6 0x20a44d1465d8cba 0x27a61928327125e 0x202647488090345) (w 0xc024f5c6c906d9 0x19024f6c1870312 0x268c4f7c5270a52 0x20a40d149a393da)))) (q (q (q (w 0xb944d18829925e 0x166c3ed49a385c2 0x169c2a849ed8fd2 0x166c44749f18b3a) (w 0x196434749f3913a 0x24c25446598322 0xd6410883008d1f 0x48c0a549f5864a)) (q (w 0x20ec0f6881093ef 0x27ee08f814a93f3 0xd624fec1ef0aed 0x1acc35449ff84a2) (w 0x280e28985749403 0x944502c1b70465 0x282620488b0940f 0x1fa2505c74b0de5))) (q (q (w 0x28263f187ef1412 0x22c2506c4170935 0x283e20488a711aa 0xa8c226813f0159) (w 0x22dc2cc88be815b 0x1f942d287da827f 0x1f6c2d087e6889b 0xc4c18887c89423)) (q (w 0x21fc18887be9427 0x1f141888884942b 0x1eac190884a942f 0x1f0419089409433) (w 0x28762d4888e9437 0x1fce3f988330029 0x287e46685a511d5 0x201645388050029)))))) (q (q (q (q (q (w 0x143e3f5850f0fcd 0x28863dd80f511ed 0x6fa511c1ed0461 0xeac2af41bf830a) (w 0x24ea512c5c10b7e 0x8ca513c59f0b32 0x1efa514c1af0496 0x28ae43f87e501e6)) (q (w 0x28b61d483af0b85 0x28be49d85a31089 0x28bc2ce85971085 0x20dc2358848945f) (w 0x20ec2d1890e9463 0x245c25f88f69467 0x6741764a358f76 0x8e41a84a37832e))) (q (q (w 0x28ee11b82329473 0x1ca2396c73d0e59 0x67417547538ea6 0x7540de42eb832e) (w 0x28f64d8834c837b 0x26c43194a3f8c66 0x1cac3a586a89483 0x140e39d85029487)) (q (w 0x24d22c9c5270b25 0x23c2522c60f0c16 0x291652288eb0c12 0x291e14b829f0605) (w 0x8c2524c7490e71 0x265c1794a4b83ce 0x293e3a1864a949b 0x29460c880010d0e)))) (q (q (q (w 0x187a529c5490c39 0x11dc30f45e18bc2 0x295e2ef87ec94ab 0x1cda395c74b0e55) (w 0x8dc2e04a598ea6 0x177c30188f294b7 0x297652288f511d6 0x198633087290b95)) (q (w 0x23ca394c6bd04ce 0x23aa52fc9370c1e 0x297e52f86030c0a 0x298649f82cd1135) (w 0x23c252bca570fdd 0x23ca531c6010c0a 0x299653189490c16 0x192e326864b0001))) (q (q (w 0x193608e868f0295 0xad2347c5df0b99 0x1882500c2f11402 0x7ea533c2b312de) (w 0x29a611a82330422 0xd3227bc44309ed 0x61c11a4a6b8616 0x29a65348a6d830a)) (q (w 0x29be16582cd0f41 0xd62538c99705e9 0x65c0cc825b0686 0x221c0f1884894e7) (w 0x20ac166882e83c7 0x29de09184a894eb 0x18ca32fc65f0d71 0x181446f46b98bbe))))) (q (q (q (q (w 0xb4452a4a79919a 0x35e06b814a94ab 0x140e23b850314a9 0x52a53dc0af0295) (w 0x148c28b4a7d81aa 0x1ac43a34a7f8316 0x13c028857a9503 0x2a162be85749507)) (q (w 0x279c16881570f29 0x103a543c9150552 0x2a262df85c10756 0x1882545c2cd06a1) (w 0x160c2ba4a8d8e76 0x2a460f78230951f 0x2a4e2ee830b0c85 0x52a54ac5830c7d))) (q (q (w 0xb343ea4a978126 0x223416688c69533 0x2a7613785ce9537 0x2a7e30186010a2d) (w 0x2a8630686110a2d 0x26524f0c4db13c1 0xac2551c19d0bfa 0x2a9e1a68aa59396)) (q (w 0x1dba551caa303f1 0x12a2554c7e100c6 0xa9431f4aab824a 0x8641184aad8c8a) (w 0x85c1184aaf842a 0x2abc3228ab18426 0x2ace0e98230955f 0x8d40e9802b0381)))) (q (q (q (w 0x13c11a4ab58462 0x9bc1794ab794d2 0xb440ab87909573 0xd6255dc2a913be) (w 0x15542de42df85be 0x2afe2be85bc957b 0x12ba560c44b0c89 0x1b72561c36506ce)) (q (w 0x2b1636486dd8e86 0x1b5a563c36d083a 0x177c47046d78e86 0x2b2e2a485469593) (w 0x2282566c3270c85 0x13541c04acf85a2 0x2b4e18c87b095a3 0x8c24e3c9c70c39))) (q (q (w 0x19c4474ad5809e 0x17040ed855e95af 0x12041c04ad98b7a 0x85c1a04adb88fa) (w 0x1236246838095bb 0x187a56fc4d315a1 0x7c411a4ae188e2 0x1e343c0801495c7)) (q (w 0x452786c88f03 0x10241c046c986da 0x9fe13f8308949f 0x18fa572c3250609) (w 0x3fc3db4ae78892 0x148c28a4ae991c6 0x26964d284fc8a2b 0x2bae26f83bf0955))))))) (q (q (q (q (q (q (w 0x1d7a576c4d70c85 0x13f2577c82b00c6 0xf6c2544af192da 0x2dc0a34af3895e) (w 0x2bde3a5867e95eb 0x145e305860f0a2d 0xede1db83bb0d91 0x2bd41ddc9bb05e9)) (q (w 0x86c31f4af981e6 0x129c02883c495f7 0xc841a64afd8952 0x2c064e4834c95ff) (w 0x16fa581c1230605 0x154c2e14b0584b6 0x2c264f28500960f 0x2bdc3794b0b88b6))) (q (q (w 0x41c24e895b0de7 0x123c244838095ef 0x2c3e2a485c2961b 0x2c4e3108b11846e) (w 0x123258ac2d906a2 0x10145274487890e 0xa741528300891b 0x2c5e4b68500949f)) (q (w 0x188258cc0f3028d 0x2c6e2a5847712d2 0x2bd405b846d13b1 0x2ace5598234963b) (w 0x2c7e24d89b709f9 0xef432b86bb0db1 0x16242b946d98002 0x2c8e2cd88449643)))) (q (q (q (w 0x1d724e7c9cf0dd5 0x16944204b2580ca 0x27764ee82b0964f 0x169441a4b29828e) (w 0x1ba44b384fc9657 0x259e58b81468dd3 0x3144ecc9d9028d 0x2cae5958840962f)) (q (w 0x6fa596c3f90a01 0x1b4c1b64b2f83a6 0x1a9e4b886a68da7 0x1baa4b8c9b10c69) (w 0x56407046eb8e0e 0x1943e749b18296 0x564599c75d1663 0x1b1457f4b3582de))) (q (q (w 0x1b1c3574b378e12 0x2ce618c82f28d5f 0x1c14383874f0c69 0x2cee12d83588e0b) (w 0x116259ec0c5028d 0x2d063818b3f93aa 0x20d2366c6cd06d9 0x1e0a5a1c8450b36)) (q (w 0x29d41688b4582e2 0x18245954b479056 0xefc26a84a69693 0x2d360a98b329697) (w 0xdb25a7c1070939 0x1cec30d46d18da2 0x2b16562836c96a3 0x12ba37bc7070ded))))) (q (q (q (q (w 0x3141584b53824e 0x2d5e26d863e96ab 0xf0a59bcb3709f9 0x2d662ba857300a6) (w 0x18fa5adc9610699 0x2c925aec5ef09ca 0xc2c1ac4b25881a 0x2d862a485be96bf)) (q (w 0x14025b1c8b10c7d 0x154c2de4b6587ea 0x2da616c8b0096cf 0x145253fc36914fd) (w 0x62414345158316 0x6ee0c281ba850f 0x10b22fcc5290bf1 0x14a42fe442d86ce))) (q (q (w 0x17fe29485fe8bfb 0xe4228cc18b0a31 0xd8c1c9439186c6 0xa160c482848727) (w 0x7da0fac18703e9 0x61c0fd41f7830e 0x7e60c381f883f7 0x10ba1e1c3650785)) (q (w 0x6140e0442f86ce 0xa260c482888383 0xa0a2fdc5290bf5 0x61c0fe42838312) (w 0x1646293859083fb 0x15821e2c3650789 0x149c2ca45618a4a 0x157e292855e8b2b)))) (q (q (q (w 0x2a7a0dec1850379 0x62c5504a9f8316 0x145e0c585169543 0x15420f2c17f03c9) (w 0xd741de45518a3a 0x17ae29085ea877b 0x9ca13ac18104e9 0x147c2c042738302)) (q (w 0x10861af84208b03 0x107a20ec35f0839 0x5f40d6441f86be 0xe361ad838c835b) (w 0x27c2288c1830a21 0x27a44d149f18a3a 0x27a63ec8a089347 0x2ad2504cabb11e5))) (q (q (w 0x6044c54a6d94da 0x1b661ae86d89317 0x2a8a1dbc35d076d 0x19540004aa3830e) (w 0x195e32b80008cab 0x2327c64f0001 0x194c00046518ca2 0x194e34381908003)) (q (w 0x642343c6890321 0x1a340c846898d16 0x74634b81d08323 0xdb214ac6a50529) (w 0x1b3c1b6468b8d96 0x1a3639185aa86db 0x19da2d5c7270b55 0x1d2c14a46778e96)))))) (q (q (q (q (q (w 0x74639e81d0852b 0x19e2338c7070ce1 0x1b1c33946798e0e 0x19ee363867a8ce7) (w 0x1a4234bc7430e15 0x1d1432746918e86 0x1a1e3a286868c9f 0x1c32345c7450d15)) (q (w 0x1cd438b46a58e6a 0x194639a86508d8f 0x1b32344c7350d11 0x1c9400046cb8e6a) (w 0xdb6392836c8003 0x1bba366c6fd0dc1 0x1bf432a46cf8dfa 0x1b4637e86d08cab))) (q (q (w 0x5232bc6bb0cad 0x65400a4185830a 0x62e0c58014832b 0x520c3c1870029) (w 0x64c00a41898312 0x1aee3e680148327 0x52370c8150029 0x207400a46ef9042)) (q (w 0x1c1e3d480148dfb 0x52385c8250029 0x1d6c00a470d9032 0x1e00381a2802b) (w 0x68a006c00d0345 0x20040d140118022 0x146c1b085108347 0x1c5e1b485148a23)))) (q (q (q (w 0x2a7a28cc5230a31 0xda4550472386d2 0x145e1b485168e4b 0x68a0c5c3690315) (w 0x1f6435d41a39166 0x1b8645b86e08d77 0x1bf2377c8c30ddd 0x1ecc38346fd917e)) (q (w 0x1c2e463870a8e0f 0x52386c8bb0e19 0x119c36840158ece 0x1acc179446788de) (w 0x1cd607f8b388e4f 0x1cf600680070311 0x17023a1c3110699 0x153c4bb474587c6))) (q (q (w 0x13c0fc454d8a9a 0xc0c027812a8e97 0x1d9e0b98b328eb7 0x1162351c6550d45) (w 0x3143d4c61f13b6 0x19fa3d9c82b168e 0x3d459e47278e4e 0x20062c68ad88f9b)) (q (w 0x164a40ac5a11085 0x20662de85c30432 0x2076321821b0b21 0x208631a89bd0939) (w 0x20961a889610c41 0x17042de82370a92 0x4400387f29167 0x1409647f3801a))))) (q (q (q (q (w 0x1eac07a8af4917f 0x2a7e0b8816b0f06 0x2a863408471167d 0x2d7a55ac3270c89) (w 0x4644164abb8582 0x2bfc1a687ab0626 0x26f424d4b3385b2 0x1e0c23887b29673)) (q (w 0x1ece0af81710f9e 0x20bc50c8a4115fd 0x20dc5a384170f66 0x1eac258860f0c22) (w 0x177c269883909ce 0x211c42484e51096 0x20cc41f83811692 0x2e43d444e79656))) (q (q (w 0x1ece3018b2a8f53 0xb9c3f944e789ce 0x126a520c83f05c6 0x2ce43194b2b8de6) (w 0x18ba59cc31901fe 0x1d2424c85c90ad2 0x2cfe1f8849c8ad3 0x190a5afc9550699)) (q (w 0x9bc5944b6b888a 0xc844d9863296db 0x2a824d9c5df097e 0x105c54f8aa1816e) (w 0x5c43c1815f0f9e 0x2dbe05c8458953f 0x20523d4c2d10f51 0x2dc6425863f0b06)))) (q (q (q (w 0x2dce41586111081 0x2dd62ef87a90b4a 0x57c3b34b7196e2 0x11c459a87828ecf) (w 0x2de605b845896ef 0x1cdc1a68a930c3d 0x2a4e37686e50d8a 0x115c05c838916e5)) (q (w 0x2dd44258a9308b2 0x2ddc59a878305b2 0x20d420b8a9f105e 0x2dce0ac8b30966b) (w 0x2dde2c086d10e3d 0x2c9a598c15f1661 0x2df641b8b7b8c1e 0x211c2738835166a))) (q (q (w 0x2dcc41a4b359692 0x1a1c38a855096e7 0x2cd659a884896ff 0x2e0615885c70c3d) (w 0x2e0e3c1847116d1 0x1f3c0a981591432 0x286631685df00ca 0x2c943e781591705)) (q (w 0x191431f830b0bba 0x20bc50c884b0b06 0x211c4198afd1662 0x10343ae88351692) (w 0x1d7250cc4e70a16 0x2dc2592c40d16e6 0x1114592878308e2 0x20fc1c08a190822)))))))) (q (q (q (q (q (q (q (w 0x20d45a488471066 0x20d45be84e70a16 0x2cd441c88491686 0xb644e48b329433) (w 0x212c2ef8767105e 0x20cc41a8afd152a 0x1af458a47678952 0x2726340867d12be)) (q (w 0x11243c187671685 0x286423184410912 0x20fc1c08b351072 0x211c42484e71066) (w 0x5a45a644899692 0x28661e586d889cf 0x18c2592c4bf1671 0x180c5934b318e92))) (q (q (w 0x207640e863e9667 0x12a259ac60312a5 0x17cc31f4b3981de 0x12263d984888be7) (w 0x126a3d9c5870b7d 0x19125a1c0f5097e 0x10145914b4d854a 0xa942fe4b738912)) (q (w 0x20dc54f882e96fb 0x1eac11b860f1366 0xf8c27585c115b2 0x166c42284050a16) (w 0x211c2448849107e 0x2dcc28544eb9692 0x1224275884b09d2 0x16f2275c839106a)))) (q (q (q (w 0x1bd44af861b0a92 0x1c3c25d86d0953f 0xfbc1c285110932 0x1b943a984570b92) (w 0x1524295861b0e6e 0x161454f85bd15b2 0x105c2ef83c70ac6 0x18fc5be8644878f)) (q (w 0x2a7e1ed85728977 0x1fca5b9cb49108d 0x2b1420f47f3907e 0x16f412e840e958b) (w 0x13ea5bec5570b7e 0x2754380845707d6 0x115a5c1c6f51416 0xf9c1f784fb13ca))) (q (q (w 0x1fca1f3cb830932 0x17dc1bd833f16fa 0x2e0e0e7855096fb 0xf9a5c2cb050fe5) (w 0x183c41b83e7882e 0xe025c3c5a51082 0x2b9a277c4ef09e2 0x95c3f94ae7888e)) (q (w 0xd325c5c25d1713 0x8342c04b8d85b2 0x16025c7c62f0c66 0x183c56c4b918e3a) (w 0x18bc2a48abe9727 0x183c5184abf8c36 0x2e1c5cac5a51082 0x15441b58b8e970f))))) (q (q (q (q (w 0xa4432c871b0e42 0x186c30f820d039e 0x1d244af862f0c66 0x73e27d87010e06) (w 0x18fc322837716f9 0x210442185830976 0x212c3d585a50b42 0x2e1c25884b70972)) (q (w 0x13e42e2859b108a 0xe9c1d185bc8523 0x17041d585be8747 0x1c8612f85c2874f) (w 0x2dca5bec609164d 0x2dc3e742918522 0x2dce0b181510f06 0x16f42df8b8b081d))) (q (q (w 0x152425d837706f6 0x18fc2ee82a50c36 0x6425c3c8490c8a 0xd44145831d05ae) (w 0x97441787f3069e 0x1fc441e823704be 0x116c0418420863b 0xf741e2442188ae)) (q (w 0x2e5e1f685009717 0x17043ae82570639 0x134428083f507fa 0x20f436586d10df6) (w 0xf3c280431d9062 0x1b144d58b2d063a 0x160c5c387410e7e 0x12c427c88491096)))) (q (q (q (w 0x2e0c30f431d9462 0x184441544d18c36 0x464416826f0df7 0x172c2e484110952) (w 0x144426887370ea6 0x1a2c36887150e1e 0x16b42588831107a 0x1eac2ef84c51082)) (q (w 0x29d2416c5a10992 0x257c30f8b730c22 0x28c441b88490e06 0x20dc22d8a310a02) (w 0xfe41c28b091462 0x177c5188837105a 0x13243d58849108e 0x210c41c8609063a))) (q (q (w 0xa442d288410b42 0x1c544b484d0863b 0x1c54268482d8d16 0x182425d47158d16) (w 0x10c4260884b0b06 0x21042d08843063a 0x1bea18ec4b10b4a 0x2c8a155c5cd0556)) (q (w 0x22420e431d863a 0x15ca044c5cb0b92 0xc72218c585077e 0x1d245c7431d96f6) (w 0x1b2c38a871d0e72 0x1b1c38e46cb8bbe 0x1d2439b8b8f09a2 0x104c22b86e70dca)))))) (q (q (q (q (q (w 0xfac1fc83f70d96 0x73c2ef85a10b4a 0x73e2d085a50bbe 0x17043ae85571711) (w 0x13ec1fa83fd133e 0x12ec2fb873f1356 0x212c2c18a95170e 0x16844208843039e)) (q (w 0x1fc4418883d0b4a 0x171442284f91092 0x104e18e859b106e 0x269441783351709) (w 0x1b1e11b830b042e 0x195a155c2ab08b1 0xaac20c806100ba 0x177430f84d10e36))) (q (q (w 0x1d4c4af86c70c82 0x1d7437f87030dca 0x267c1fa840b09f6 0x27841ca8555074e) (w 0x2104421884b0b06 0x20cc2d285a1039e 0x1fc4418883d107e 0x20dc14888391092)) (q (w 0x104c18e859b108a 0x1745be884680bb 0x269c27e405d96f6 0x13f20e7c63300c3) (w 0x172148c34d135a 0xc9c182405d972a 0xc765a084fc8557 0x2692209c5d10ae9)))) (q (q (q (w 0x15742de46c78622 0xa1237dcad90d97 0x1c6e18287158532 0x1aac0a3475d8612) (w 0xea41d7899e8d57 0x21161d785bc8fe3 0x10ba4b4c1150609 0x2d2c53ac4ab012e)) (q (w 0x13561bd84d5077e 0x118c24787670f05 0x20fc419848d0a16 0x2dd43c1476786ee) (w 0x12342858463091e 0x20dc424883f1066 0x2c261bb805d1076 0x10142758463078d))) (q (q (w 0x2124418883d107e 0x17441d84891072 0x13ae2088b08878f 0x211c41b84d5078d) (w 0x205402e883b0912 0x21242758766878f 0xdd4423805d1076 0x20bc2388b4489d7)) (q (w 0x18445a38aff0c3e 0x1d443a686c512be 0x15542de857d0c5e 0x13643d58b270812) (w 0x20ec41b84eb0962 0x212442385df00ba 0x212c1e383770bf2 0x123c5b8878289d7))))) (q (q (q (q (w 0x1024424850b08c6 0x1d9e20b805d1076 0x20e43b384e709e9 0xdd4423883709d6) (w 0xddc2fc805d1076 0x115a1e3c84b078e 0x2df41e344e78712 0x101424443c79646)) (q (w 0xf1a275c50b0812 0x155440c43c796f6 0x257c55f45f986ea 0x163425d47678e92) (w 0x2c8c1bd83c70f57 0x122602e883b0912 0x25c41ec3c50955 0x212657e842f0016))) (q (q (w 0xf1c27587f11029 0x1224591805d1076 0x2d642aa8a7e8913 0x2c8c275c583133e) (w 0x135c28385a11086 0x20cc24488b109d2 0x17441d83c7107e 0x132427f405d9692)) (q (w 0x176599805c878f 0x122627084dd0701 0x1376344869903c9 0x132418c870509fd) (w 0x106405e845c89c3 0x121423f8380817b 0x1244245838088ff 0x104459c8b3c890b)))) (q (q (q (w 0x111c1ef89508917 0x20fe2c285bc902b 0xd32421ca75094d 0xc4c1a7484b8626) (w 0x29d61df8b2092a3 0xa1255fc32b0c85 0x2c261808305012a 0x17fa585c0b71615)) (q (w 0xcfc32245ff854a 0x12344cf4b218b16 0x2c9e18989a49647 0x20fa273c41709cd) (w 0xfd42e0483f891a 0x2ce605a81469667 0xd625a0c58f0c81 0xdac1c64b45864a))) (q (q (w 0x1fc32b86d90daa 0x126424d80250096 0x7d2025c45908ae 0x7144bb436b842a) (w 0x914343869c871b 0x27ac36b83bc848b 0x1a762c58640877b 0xe0236ac46d16dd)) (q (w 0xc0a2f9c9e10be6 0x177431546d78122 0xe042c484ba92ef 0x12e20b804a8b13) (w 0x1d9e38087670e05 0x2b9c2494b4789fa 0xd425a4c5830fe2 0x13f25acc6210b66))))))) (q (q (q (q (q (q (w 0xddc279473b8e76 0x8f4120865896df 0x9062e382b0847b 0x16f2146c28d1315) (w 0x2b9c1c04b7187ba 0x124a573c5830fe2 0x2062249c37506f6 0x155c582481996e2)) (q (w 0x1b94378804a96e3 0x1402025c4fd0dfe 0x10942544b7388d6 0xc4c1378aa696eb) (w 0x2dee53d8458954f 0x1cba5a8cb510a01 0xdec3d54b7d8dd6 0x2e0e1bd85908f57))) (q (q (w 0x115a5c2c41708b1 0x177c5804b87882e 0x2e3e16c89789713 0x16225cac9b905e9) (w 0x17441a45899162 0x2e6604c842e80bb 0x73a382c70509f9 0x1843174b9b8992)) (q (w 0x2e7e07f849a973b 0x6122bcc5d70af1 0x52a5d0c02b0126 0x53c3af4ba381b6) (w 0x168442a4ba58f5a 0x2ea61e08ba790c6 0x2c9a5d5c5a910a9 0x7b41824b27896e)))) (q (q (q (w 0x2cde2648b36975b 0x2ebe19084c91349 0xc225d8c2d910d1 0xc6431a4bb383de) (w 0x2ede0f08230976b 0x25c44a84bb985ea 0x2eee0f9830892e3 0x1d7c25c814f0f59)) (q (w 0x2efe0368854977b 0x2f0623b82d90521 0x2f0e08081030cad 0x2f1616a831b0699) (w 0x2f1e1898a7112a1 0xd325e4c4b90d8d 0x12ba169c30d05a6 0xa641844bcb8246))) (q (q (w 0x1943af4bcd860a 0x218c2cf8860979f 0x21842d2885497a3 0x4400687f697a7) (w 0x15d45d34bd590be 0x1eb25ebc2310b72 0xc8418284b7136a 0xd3c42687670616)) (q (w 0x21ac36289510bbe 0x218c280899f0e12 0x2f5c42a85a107fa 0x94c128875f109e) (w 0x26d642d8231046e 0x2f5e2d2860f10c1 0x1d425ecc5df0b91 0x213c31782d912ba))))) (q (q (q (q (w 0x177c11b82510afa 0x21a43c28a2d0b7a 0x217c4298487091e 0x219c2d4882b06ea) (w 0x21ac2d288610c12 0x218c2cd8865133e 0x25761d783a90b42 0x94c27d83fd0ebd)) (q (w 0x20ac2318a2d0ece 0x177c4ae885b0b52 0x166c432899f10d6 0x218c30488670752) (w 0xebc2d288610b42 0x1d9c30188688ecf 0x1f423b3c5a510c2 0x180c430495d80ca))) (q (q (w 0xff44164bdb8b4a 0x166c2d284c50982 0x123c5c78784905b 0x213c3af882d10b6) (w 0x214411b825104a6 0x20ac1ca846310ba 0x21a42ef87670b52 0x21944cf886b17b6)) (q (w 0x182443383a90b36 0x169443085a110c6 0x166c43285c3075e 0x123e42a83a9075e) (w 0x2d1a3b3c2510459 0x2c7a416c5df096e 0x1c5ea4b478972 0x29fc54f8a9497ab)))) (q (q (q (w 0x160c57385530c52 0x18942de4bdd933e 0x12dc1f388548c4b 0x11fc42d885717bf) (w 0x21ac3128585090e 0x118c42f885317ba 0x20b223fc867174e 0xfbc42a462588c6)) (q (w 0x1b943788b870932 0x20b620b862f0e8e 0x1f445eec06510a9 0x2f860b481530ebe) (w 0x20b425f8be38f5a 0x189442d8adb10ae 0x16142c1886b0bbe 0x118c42f88530afa))) (q (q (w 0x1f42312c867174e 0x41442d87ad02a6 0x126424f84b7097e 0x15cc38783b50caa) (w 0x9428685110102 0x2e1c22c85c90b9a 0x158c3fa8851082e 0x20b45c98856905b)) (q (w 0x1cdc37286f10ea6 0x2e9c23185df0c36 0x14ac2de854910ce 0x11fc434862515b2) (w 0x2d22416c48f10be 0x2b9c3d588b11726 0x21a4312882d10d6 0x123c42f885308fe)))))) (q (q (q (q (q (w 0x3bc17a447f974e 0x111c22083130952 0x7840f78381109a 0x213c29c85750862) (w 0x217c42985c104a2 0x20ac2d28861091e 0x14fc11646258b52 0x1104253856f105b)) (q (w 0x16dc31783810962 0x1d24312857d0b0a 0x186c3a087390cbe 0x118c42f88530bbe) (w 0x20ac2d28861091e 0x1eaa312c5490b52 0x5d25a4cae713c2 0x26d43268113161a))) (q (q (w 0x15bc2a381b90fee 0x129c2548ba90ad6 0x16141c084470882 0x170c2de825104a6) (w 0x16a4430882b0c4a 0x21ac43384630b4a 0x11fc42c86171692 0x214c42f848f174e)) (q (w 0x1694430860310d2 0x75c116447f90aa 0x11fc3048bd28ad7 0x189625b804a88ff) (w 0x26d6432859b10a9 0x117c421447f88fe 0x16944308609094e 0x2d265eb885688bf)))) (q (q (q (w 0x12dc1f3860f10ad 0x21645c9c60910ce 0x217c40a837b08be 0x101442d83d910a6) (w 0x118c23f859b10ca 0x1eaa202c5a510c2 0x1824202886b0c06 0x2184429885f102a)) (q (w 0x11fc2cd88650b4a 0x21842318b92880b 0x219454a886b0b4a 0x10141c084490b36) (w 0x217c23f8815091e 0x4344ae445f90a6 0x117c284885a92bb 0x11fc40a84a710b2))) (q (q (w 0x123c20283810882 0xf9a22fc85310be 0x15bc11843e7896e 0x8ca5c9c2530b7e) (w 0x21841298b930a7e 0x20ac2cd88650b4a 0x101422f840f0b52 0x11fc284847f091e)) (q (w 0x117e1298230880b 0x215223fc1ef0609 0x16ec1194405880a 0x2ea6066814a9727) (w 0x14fc5c94bd7823a 0x10162028ba69727 0x7c455981c10469 0x2f9e14c864297cb))))) (q (q (q (q (w 0x2b422b3c5670c61 0x25c2534ad1888e 0x15041194be98956 0x2fae12982328a83) (w 0xc125f6cbdb10a9 0x21343d681ef12ba 0xd3c4a8830b0642 0xff428087090d8a)) (q (w 0x944129884f0ebe 0x21ac2e1895d846e 0x16844318463133e 0x16a4415859b10ca) (w 0x15141194bef90aa 0x123c5f7840f04a6 0x21942d28861080a 0x21542d4882b0b36))) (q (q (w 0x25742a0454589f2 0x112454a886b0a8a 0x217c4298381088e 0x218c202848f08c6) (w 0x21942d288610b42 0x21542d4882b0b36 0x13e423084928893 0x11265f68449080a)) (q (w 0x216c29e85090b79 0x21842cd88650892 0x118620288550b4a 0x8dc1288b8f109d) (w 0x219c01785df0466 0x21ac30483930f0a 0x16142c18adb161a 0x21a4224885b08c2)))) (q (q (q (w 0x2184432882b17da 0x16942cd85a910c6 0x123c20288550b42 0xbe231885f10a6) (w 0x1852202c4b109f9 0x1262224c5150bb6 0xc02230c4fd136e 0x46c3fb448f84f6)) (q (w 0xf741e14493823e 0x2f5229ec57b0aea 0xa04181454190be 0x180c30789e28a8b) (w 0x26de0eb81c092bb 0xc025c7c1b30459 0x17025eac305012a 0x11142fe4bed842e))) (q (q (w 0x278425445d38ba6 0x2fc613785ca97df 0x8c25f9c29d0509 0x9245124bf5842a) (w 0x29642e44bf7832e 0x2fe61ec840e94b3 0xd125fdca71069d 0x2ffe10b8bfd8532)) (q (w 0x6224e6c9cd06a1 0x7b43ae40918122 0x300e0da8a689803 0x30160c381850469) (w 0x2732603c25102f5 0xc441a749cd8596 0x15ec1b585729813 0x302e27187b686d7))))))))) (q (q (q (q (q (q (q (q (w 0xaba606c26f0b99 0x146c5284c0f84de 0x9545a24c1186c2 0x304e033876e968b) (w 0x18722ffc63b0bfd 0x30564af863b8bbe 0x2a5a60bc42f095d 0x110c2554a97823a)) (q (w 0x3825a9cb53085e 0x18c260cc0030016 0x110c2174a499492 0x10ae21589a89837) (w 0xddc26d8b6b17dd 0xfd458744db9586 0x15402b8a50961f 0x3e404f813480ab))) (q (q (w 0x15d41ee857a80af 0x294603287e8813f 0x2dae033806d0eb1 0x2dac3ed80630ed1) (w 0x30761c8803096d7 0x1ed260fc0c508b1 0x308643987db01e6 0x220c3f480f30f85)) (q (w 0x24442cd88d09847 0x309e26484fc984b 0x15d2614c59b10c9 0x4ec27a4c2b8b0e) (w 0x2dac02e44f58a16 0x223c03687d4985b 0x3400386ee985f 0x91c0034c31924e)))) (q (q (q (w 0x1c3fd4c338496 0x8b261ac87d001a 0x340038187030a 0xbec1184c378346) (w 0x30ee2358b1e9873 0x30d261ec417163d 0x47c1824c358022 0x30de0088c36987f)) (q (w 0x3435d4c419496 0x1f8c00887e3000e 0x2926524861c9887 0x1c00680110ffd) (w 0xf842c94c45912e 0x52a1f0c5bf0b86 0x31260668c478236 0x187a592c5df1649))) (q (q (w 0x2ac41824c4b8e76 0x313e04c84ae989b 0x314644c83891121 0x8b2629c29f0601) (w 0x30ea62ac1d903aa 0xcbc5844c3b882e 0x10b6221842c98af 0x29a2560cac10bf9)) (q (w 0x2fda62cc23503d2 0x162c2ba4c5b8b1e 0x313262fc1e918bb 0x7541194c4d83ce) (w 0x314a631c1d918c3 0x2b042fd4c53852e 0xff420088da8bf7 0x12dc25c87c89583))))) (q (q (q (q (w 0x319e24685c298cb 0x16fa58dc4011635 0x2bcc1e24c698b06 0x13242814c6b895e) (w 0x12dc58f450387fa 0x31be091830498db 0x52a06ec0dd0295 0x13244834c718122)) (q (w 0x233a632cc650f72 0x1de2639c76d00ce 0x2b2446e4c7587fa 0x31de2ef89029593) (w 0x215263cc5ed0c81 0x1ba45c24c7b8712 0x1c4e34887128dd3 0x7bc1f1c3e30b21))) (q (q (w 0x8ca63ec6430c82 0x6e411a4c7f8362 0x320e0f7853c9903 0x25f2642c1ef0af5) (w 0x18242244c878056 0x28d66328a348893 0x176c0f786090a29 0x4c2a2809717aa)) (q (w 0x19041f186428a2b 0x10b6251842c87c7 0x8ca251c5db0c16 0xac11945458372) (w 0x9341248c429913 0x22c44f084f29917 0x323622584ef07be 0x167c02e81b70fc9)))) (q (q (q (w 0x7a46154c8f8b46 0xf0408b84aa9923 0x1f3e5b587ce9927 0x13fa64ac1d90b7d) (w 0x9746214c9787f6 0xc9c1ac4c9984ae 0xdbc24685f89937 0x2d3454a45f986ee)) (q (w 0x32343224b4d8b06 0x154c2df4c8d8c82 0x8be29d822e993b 0x4a264fc46b16a1) (w 0xcac3204ca180a2 0x167c3f24ca38bea 0x160c652c7e70c06 0x1f9a651cca3194f))) (q (q (w 0x322c3e74ca98b3e 0x31a465447cf9932 0x156c30187e50f9e 0x32661738c9a8f9f) (w 0x310a655c48d0a15 0x328e65187cf8f9e 0x31a40298c8b03e9 0x32a42c185750ae6)) (q (w 0x1f8c39186030fca 0x322e651855b0332 0x18ac14f8ca70c81 0x2a546544ca78bea) (w 0x32b62c186409953 0xbcc2e7830b0a1e 0x1be437a865f0e5a 0x1e9420b80ff173e)))))) (q (q (q (q (q (w 0x12c44f084ef0fbe 0x32a43f587e30fb2 0x1f443ee87eb04de 0x156430386050c02) (w 0x17d430187e5194e 0x328c3e98c8b1886 0x1f644588ca88a1f 0x18a465446f58fc6)) (q (w 0x2f2237cc5530fca 0x190419a87d514b6 0x1f7c3d283810b1a 0x27842778815088e) (w 0x1f9437a87e10df2 0x15642a986291886 0x1f4c3f187d90ab6 0x18a628784631946))) (q (q (w 0x1f8c40a899f1949 0x143e314850f0fb2 0x1f3c2fa8a951949 0x102c1c0450f8a1e) (w 0x1bd608c84a88c53 0x1f6a37cc4b70fbd 0x160c4f647cf8b52 0x1ea623887a88fc7)) (q (w 0x20ea52dc2470461 0x11c43c3483b9462 0x11c43c24a31910e 0xeac2b04bc990d2) (w 0x1e04238870a8757 0x11ac23887949917 0x1e8423689149947 0x11dc3c84ca59946)))) (q (q (q (w 0x11dc3bf4ca791ca 0x47409081849953 0x329465388f2995f 0x1e3c23688cc9963) (w 0x243c236879a9967 0x1e7c2368912996b 0x32e60f48230996f 0x16265dc1f10461)) (q (w 0x18243f5405987ca 0x76c0eb823287cb 0x32fe2ad83e0997b 0xe025eecbdd0ebd) (w 0xc444df4cc18bee 0x2b462408ad0937f 0x330e06680cf0fed 0x1462662c3410c89))) (q (q (w 0x148c391451986d2 0x1c9629187248e47 0x2e8228bc5230a2d 0x112c2ff4ba186ce) (w 0x2576308895c8bff 0x330a651cca3194d 0x17bc5ab4ca781a2 0x1cf6008873c96af)) (q (w 0x304262dc19f18b5 0x270c57e4c118306 0x2b161af8ac495fb 0xef2585c46d1615) (w 0xdfc26d435d86ba 0x136e0cb8cbe877b 0x1532275c36f09d5 0x270c424454d8a3a))))) (q (q (q (q (w 0x15d402983c29093 0x68c39e4cbf8ae6 0xa0614085148e7b 0x300228ac19f17ed) (w 0xdd42754bf78016 0x1944332806e89d7 0x150c2ec8a7e8ccb 0x30d643e8c349803)) (q (w 0x4a600180050251 0x22fa661c4b10951 0x28dc1ac48bf8006 0xb6c19a8358998f) (w 0x1dea664ca29186e 0x1ed2665c8e107fa 0x7ea3abc75707fa 0x33362b78053042a))) (q (q (w 0xb6c1ac4ccf8462 0x334e1ba859299a3 0x8ca66ac1fb0461 0x149c65f4cd7834a) (w 0x16fa66cc52306fa 0x24e266dc5250a4e 0x289266ec8e10712 0x337e11981b7035e)) (q (w 0x1ae22afccd30abd 0x14c0fa4cd3937a 0x19020fac5750ae6 0xffc468435386a6) (w 0xc6435c43ff8ede 0x15d404f859499c3 0x340088c048b2b 0x92c0d18c3319c7)))) (q (q (q (w 0x443854c33848e 0x33964958007001a 0x244c47b8b8511c9 0x23c42ef88f499cf) (w 0x33ae252857299d3 0x18824c8c1e71321 0x26f4319473b8e76 0x28a461b49bd9686)) (q (w 0xc941918c3699db 0x33c62c18ab499df 0x191216fc25b05bd 0x17ec5a04cf38b1e) (w 0x177c4974cf58b1e 0x30c2497c92b124e 0x4438588cb0bbe 0x24be4978007001a))) (q (q (w 0x1c00680110315 0x9dc39e4cf78a46 0x33ee008818499f3 0x33f64a385df1285) (w 0x33fe3e384bf1209 0x34063e284bf1205 0x219c681c5df10d1 0xb9c12583589a0b)) (q (w 0xc14028812a9a0f 0x2f2442b4d0997aa 0x49462783029793 0xc141968cf8989f) (w 0x9dc17f4d0b8612 0x17ec32042ff8652 0x343e2388b849a1b 0xf8c6868b830bf9))))))) (q (q (q (q (q (q (w 0x2b2a688c2a11707 0x12946844acb8706 0xbfe08a82fe9a13 0x344e5c182191a19) (w 0x34562ca82190ae9 0xf8268bc1af0465 0x1044661455f8abe 0x346e3728d0e9a33)) (q (w 0x269e27e89a70d71 0x299a68ec3890fb5 0x299e16884710172 0x33da68fc26f0561) (w 0xc0a62acc5318aa 0x443c04d218656 0x1e5c0038797001a 0x2bee57d86428f03))) (q (q (w 0x4400680070e19 0x1c0c34d23923e 0x1c4024d258022 0x349e46a8011001a) (w 0x16fc2e1858d081d 0x5403388049a53 0x2400780131066 0x169c2d18930802b)) (q (w 0x1ee2695c05d1067 0x168c6914d2d81e6 0xa2405582a71a5f 0xa9c045814a8157) (w 0x4408e8c71023a 0x17405580050016 0x14c60b408b888e 0x31bc09181f90016)))) (q (q (q (w 0x111c27981770116 0x22c0a88c2c8117 0x181c24284870c86 0x16dc31586010c0a) (w 0x190429385830b1a 0x97c59d89ff002a 0x34ba00ac35904aa 0x1c3f98187151e)) (q (w 0x33dc0d18011001a 0x27fc00a85290bea 0x561ac82551676 0x1b84547859f1a45) (w 0xce40d18cf7030e 0xd5c66d408b866a 0xce419a80070157 0x14142074447802a))) (q (q (w 0x274c31585bd04be 0xdf4292852719b6 0x22c00683790a52 0x5419c83350c06) (w 0x2ac008408b888e 0x5419a83390116 0x2ae31c8b048117 0x2ac3158a2d1a51)) (q (w 0x22c2ad825b002a 0x23641c48b1c8157 0x180c302893111da 0x22043e0879b01e6) (w 0x31a419d8327121e 0x2ac0ad850f02da 0xce4045825b0ab6 0x168446b40ab802a))))) (q (q (q (q (w 0x34b2243c59f088f 0x167c43f4505820e 0x2ac30184868fe7 0x18e4284862a8157) (w 0x156c05585bf0b86 0x5600a808b04b6 0x61c3b385a31481 0x1c69181a3030a)) (q (w 0x160c2c7800d0022 0x5417382e30a4e 0x22c1a985be8117 0x5600a86270c46) (w 0x22ec045c59f0dc1 0xc9c18040ab8026 0x121e2d386e086a7 0x8b2284c3270c81))) (q (q (w 0x23b2311c1a503c2 0x52c3f547678b3e 0x31405a87909483 0x2cee2d388ea960b) (w 0x204260bc5a71269 0x34a60068011000e 0x34b644085a110e5 0x34be49e85a111b9)) (q (w 0x34c63cd85a10f1d 0x34ce49f85a111bd 0x335269ac5a111a1 0x34d44874cd58006) (w 0x3fc08387a49a6b 0x34e607a87ae9a6f 0x7540de8cd50381 0x1e1405b8856837b)))) (q (q (q (w 0x11dc27d40b7960a 0x34a64858d289a77 0x3400880070dc1 0x446184d3d9236) (w 0x168c2d488d89863 0x1de403187ec9a7f 0x25964b28b389a83 0x2ce26a1c0c50565)) (q (w 0x7bc5594d4581e6 0x31760f58c5c9a8f 0x52a609cc1311a1 0x2e44e640cf819e) (w 0x3526165834c939b 0x79268acd150461 0x352e17882f30092 0x14840e382930321))) (q (q (w 0x303620b8c0c8527 0x26f619084bf1379 0x2db25cacb950939 0x23ba5b6c857016e) (w 0x163c6a6c8ed0b2e 0x8c402e4d4f9642 0x354e559805c9aa3 0x23326aac5a3106d)) (q (w 0x35664768d578b42 0x1b4238fc71f0b01 0x13043694d5b8982 0xf042bd4d5d898a) (w 0x2cb623a8b2c9abf 0x6b26adc4c51ab5 0x6340d64d61838a 0x9bc60780231a96)))))) (q (q (q (q (q (w 0x358e35889c51a3e 0x19626b2c0230359 0x26a2163c2cf058e 0x33a45f84d678222) (w 0x152c4754bf191e2 0x194c34881ac9ad3 0x7a45014d6b8046 0x35be63f89a89adb)) (q (w 0x287a6b8c513143d 0x166c4664d738c12 0x35de3018a1e9aeb 0x1a245c84d7993be) (w 0x35ee03288cc9723 0x10342e04d7d8ed6 0x36062cf88ea9aff 0x360e12682491011))) (q (q (w 0x3616466859b11dd 0x173a6c3c2370461 0x1abc607441d883a 0x1a5434d8d629b13) (w 0x15da6b1c0490caa 0x277a1dfc585077e 0x8c6b14d8b8c02 0x303c17982f100fe)) (q (w 0x1af44e286b11a3e 0x277a6b1c26f069a 0x1c4c2a84d8d8c06 0x7141cf8023035a) (w 0x187430f8d1f181e 0x1afc39c86a9131e 0x7842868a848e27 0x1d241788bf10c62)))) (q (q (q (w 0x166c38986b30e56 0x87452f8a5d119a 0x23c413783130c5a 0x35cc50f8d8d0a56) (w 0x355c448885711da 0x3604476471390ea 0x16842d28d628e73 0x201c45488cd14bb)) (q (w 0x5ac3db4bf1843a 0x59c3b54d6381e6 0x6cc1194d8d80ca 0x364632f8bb89b1f) (w 0x2da6c9c2511b09 0x1e40524d9582e2 0xe642f285e707a2 0x18cc31a8135028e))) (q (q (w 0x19e434184ff09fa 0x364435b87090ea2 0x1edc07984c905e6 0x239c45480e502c6) (w 0x2c646c687b6814b 0xbc431182b487a3 0x19fc34086b30cb6 0x29405b88cd07a2)) (q (w 0x51a052c85704de 0xbcc35b86831b2a 0x364c05288e51ac6 0x23c443a885704de) (w 0x1edc0b38d7c814b 0x1f7443a80a50632 0x7840d28a00814b 0x2921e8c2310466))))) (q (q (q (q (w 0x1c4a052c7131ae6 0x39c60745e59b26 0x1ad44d5865b09fa 0x7840d282f10d6e) (w 0xc64118823307a2 0x23943db87910992 0x9bc0af815102ae 0x215c43a8d7311e2)) (q (w 0x2962f280a50e26 0x2dc1658aa51a91 0x192a073c8570f22 0x188c17843d18182) (w 0x741cc86c88bcb 0xf4c01f843f00f2 0x51c27e84ff0c66 0x26ac3a38137026a))) (q (q (w 0x1adc35886790d06 0xc6407984c905e6 0xa6414b89fe80f3 0x23bc2cc8a4487a7) (w 0x1c4e2e2824d0bcf 0x280619e833f1011 0x31a2552c6b11771 0x160c6ac4bb98aae)) (q (w 0x35ce05288f51ac7 0x363632283a709dd 0x162c6b64d918b1e 0x165c2cc88ed11d6) (w 0x22ac4748d9111de 0x167c0d988ea9adb 0x36562c188ed0466 0x363645588e91b1a)))) (q (q (q (w 0x23bc2cc8d8f11d5 0x23b42cf8a449b2f 0x20242f886410b06 0x28046ccc5c50492) (w 0x287a6cdcd850e26 0x365c6ca85bf0aae 0xecc1d685c29b2f 0x19046b985e6875b)) (q (w 0x28046b688090be2 0x23d42e28d9b1b2e 0x94c6be45e7814a 0x1c40374d738fba) (w 0x35cc47782650b36 0x3612037c21d042e 0x193c331806f1b32 0xbd405d80c1008a))) (q (q (w 0x1af433e86b11632 0x201c4548713069e 0x3cc448831110ae 0x23d411b87dd0f6e) (w 0x1be43a85e7014a 0x2782331caa50d79 0x198c1a64aa5874e 0x3cc1888d8b0cc7)) (q (w 0x1bc44888750f6e 0x2802037c7dd0bce 0x35ce47a85e78e26 0x17742f68a5511e5) (w 0x238c2718d730c86 0x1b0433e895f12b6 0x23d447283510d7a 0x20226b9c2370596)))))))) (q (q (q (q (q (q (q (w 0x190c10c85f10e26 0x35cc27685e70c8a 0x2ce22f3c85711ea 0xd24389c6bd0cfa) (w 0x179c3db831101e6 0x215c16587dd046e 0x179e6cb8a008693 0x17c46cb8d6d1011)) (q (w 0x31a43b34d6d8c86 0x75c475859911de 0x28c5624d738366 0x4d402b8b9f079a) (w 0x15e33b8a0b026e 0x23d21e6c4370bd5 0x194a21bc30b0c86 0x7246b545eb8d22))) (q (q (w 0x18744c68d1f0a62 0x201c47388f313be 0xc3c42b88f104de 0x297a562c891061a) (w 0xbda29ac6170a6a 0x3046088103008a 0x303c15a82c90176 0x17742e58ac50a6a)) (q (w 0x1ac43a9895f086e 0x9bc35e86c1138a 0xc34187885711e2 0x2c846a644379122) (w 0x166452f45358492 0x202412688ef1823 0xb3432185f50a6a 0x215c21b835113be)))) (q (q (q (w 0xc2c11b88f5043a 0x2d3440444379122 0x168447788ed049a 0x23d446685350b36) (w 0x18e42ad85be8a6b 0x36344044a019402 0x22ac4748a011b22 0x160c64e4a018bea)) (q (w 0x16844ef88ef11da 0x233450f8a5d0b36 0x23d410e88071152 0x23c442b8891014a) (w 0x2a41534a5d90ea 0x35cc60788090582 0x19246a78233034a 0x28046c24d4d90ea))) (q (q (w 0x257c6a685dd158a 0x87435e86c1138a 0x215c47880a511ea 0x1982500c30b10ea) (w 0x187438887370a22 0x277c1a885b3047a 0x224440388e711e6 0x23ac30185990b2e)) (q (w 0x23d46b188ef0b32 0x215c478826f014a 0x190c32285dd10ea 0xc2c05288f51402) (w 0x21d44488a5d061a 0x16ce03780a50a6a 0xd32500c58f1011 0xbcc35886bd1af2))))) (q (q (q (q (w 0x3cc42b88f104de 0x21d444887b70622 0x16ce03787dd0b66 0xbcc07985350f6d) (w 0x8dc1a786bd0d62 0x2632562c7dd1122 0x1af44e286b10bca 0x21d447989df069a)) (q (w 0x1804133889110ae 0x29443a8ac514ba 0x16252ec5b304ce 0xa740a0864902c2) (w 0x2c04a808d033a 0x190a02cc2890506 0xc443db80590baa 0x21d42d98a5d0616))) (q (q (w 0x16644880a511ea 0x21d4137806f11e1 0x39c3ee406f90ae 0x2dc1a4843681cf) (w 0xc443db87910fba 0x23d20a0c89101ce 0xc443db830b1ada 0x1640a0889101ce)) (q (w 0xa2643a80a500de 0x358c118856f0b21 0x2db407784ad07ba 0x1a0c4ad88e31a9e) (w 0x104405288f50d5a 0x1aa439585dd0b9a 0x21d442b80b71a3e 0xa2447886430c8a)))) (q (q (q (w 0xc2c18887b70282 0x1643c882cb01ce 0x29447a885710ea 0x16603787dd1122) (w 0x39e21983c90d91 0x13fc05d80c1008e 0x256c5a7849b09fa 0x1adc34186f71356)) (q (w 0xe54472810705e6 0x138c27784ed11c6 0x201c47488e71152 0x50625887dd1156) (w 0x192a144c0f31499 0x2c6405d80c1007e 0x1a0c09b82090ca6 0xb0c17986b70cf2))) (q (q (w 0x22a41a7834d0592 0x224442b880711ce 0x1edc14480f30962 0xfe3ee88570282) (w 0x2ec060804501cd 0x2d3c24d84fd09fe 0x1bc44d5814705ee 0x1af4361867d0d62)) (q (w 0x26e45a740e7820e 0x192c022804705ee 0x41c0a380bb0182 0x13f420a847a8283) (w 0x19f450586ff0936 0x180447881410cfe 0xb2432981910d9e 0x239c45489df059a)))))) (q (q (q (q (q (w 0xe540728857100e 0x1daa104c891020e 0x504329823f02c2 0x50640388e71152) (w 0x79411f83b90805 0x1a6c0c8823d0db6 0xf2436886d30d16 0x13f427f804d0866)) (q (w 0x1bfc17b8b4f0936 0x19fc33e86b31416 0x39c10483510282 0x238c1ca88e5020e) (w 0x1edc27184ef09da 0xfc1878311061a 0x201c47488e71152 0x224410e88571156))) (q (q (w 0xe3201fc4b10fba 0xab427e830f0866 0xb4c1a883c90936 0x282c32d86ff1a92) (w 0x1a0433e80e70d56 0x41c4ad8af70cfe 0x13b4471839511ca 0x239c45484e309de)) (q (w 0x12c4455880711d2 0x1c9c6a2404d8596 0x1343db831101e6 0x16401f8791016e) (w 0x23d442b887500de 0xfe3ee8891014a 0x23ba026c5e71ad9 0x13447a40599ac6)))) (q (q (q (w 0x53401f404d814a 0x39e2ee8a9480df 0x140447783f51629 0x26ac35e8737130a) (w 0x69460786ad138a 0xb2c4798cb10466 0x1dac6bb88e50f22 0x1344788153029e)) (q (w 0x224401f806f0a6a 0x13643a8857014a 0xd02037cd7917e1 0x2ac447788ed169a) (w 0x18244758d750b3e 0x50602680a511ea 0x1343db831100dd 0x1be47888571122))) (q (q (w 0x1620a0c14110ea 0x1b044af861d0a96 0x17b447989df069a 0x190c32288eb0bba) (w 0xc4405288f50c12 0x224443a804d0f6e 0x13643a806f0282 0x190a02cc5e5181d)) (q (w 0x57401f406f8bda 0x2ae41668a648283 0x1c24362865f069a 0x27844728ae909fe) (w 0x17041d383f51162 0x82625888ab11d2 0x13fc20081550ed5 0xd343c886c31356))))) (q (q (q (q (w 0x224447989df1782 0xa2630b8c10847b 0x267c47686031b01 0x325c46642ad8ab2) (w 0x32c41fa82ad11de 0x1b0c4d584fd09fe 0x13bc258823706a2 0x13b447288e91156)) (q (w 0x362452242ad829a 0xd2627e859f0e12 0x156430181bd0c55 0x8cc0d283491962) (w 0x18dc2c1858f11da 0x13bc2588a2d074e 0x13b447288e91156 0x5343c882cb055a))) (q (q (w 0x224401f804d10ae 0x6f643a80a511ea 0x3612156c59711d9 0xff446641bd837a) (w 0x12c44df82530ed6 0x6f43db88e5009a 0xe3611b889110ea 0xe3447783fb1199)) (q (w 0x13425888e5137e 0x224443a81bd0f6e 0x153c0e8438d846e 0x1a2432880330352) (w 0x1a642cf81e48067 0x23ac47989df0066 0x10410186090c02 0x4dc478826904da)))) (q (q (q (w 0x19dc55c82f505e6 0x1af435f86c10d62 0x504574876b1812 0x22a411b838d09ae) (w 0x87442b880711ce 0x13425880a511ea 0x21d40de87b70622 0x14fc4db40339122)) (q (w 0x163c11985c319aa 0x13fc10483f50b06 0xd3447786c31356 0x23d442b88e5047a) (w 0x134258803f014a 0x21d40de87b70622 0xfe4ef80331122 0xfc26b8ae90cc5))) (q (q (w 0x13405288f513be 0x21d40de87b70622 0x1d9a01fc0331122 0x23bc52f82090b06) (w 0x29447a88570512 0xcc43a8311009a 0x1edc448803f0c2e 0x1ac455c4033837a)) (q (w 0x5c43c8403f8d7a 0x364c019404185a2 0x5061508642809b 0x28dc0a08c611011) (w 0x23d419d816306b2 0xd620dec033014a 0x18fa0a0c3350282 0x365c40441d19b2a))))))) (q (q (q (q (q (q (w 0x1340a082038672 0x82605288f50066 0xab211ecc631401 0x2592144c8090b16) (w 0xa2417287911962 0x19142ee823d11de 0x50447988570c86 0x23d40de87b701e6)) (q (w 0xd641608875014a 0x6f602682090066 0x74605281d111e9 0x177431c8b3312d5) (w 0x55c5048cb103a2 0xce440488f311ca 0x29447a80330282 0x6c421541d190ae))) (q (q (w 0x15bc5c7822d0c2a 0x18fc1ee85910782 0x2ba425584a90ba6 0x2ae20d8c80901de) (w 0x2914104c7090cbe 0x1e446588b1b130a 0x56c0ab8a090ed6 0x215c0d888e511e6)) (q (w 0x23bc19c833b0616 0x1f740a0887503a2 0x29447a804d037a 0x318c17641b18066) (w 0x6c41ac815703a3 0x23d40de87dd0282 0x6c60268033014a 0x1a0432d8cd70565)))) (q (q (q (w 0x2dc43a80f31672 0x1e44168833b0f6e 0x13405288f502e2 0x215c47980330362) (w 0x5040e841bd8fba 0x5c41ac80a511ea 0x6c4019804d037a 0x50601981b102be)) (q (w 0x29447a83350405 0x238a0d8c033009a 0x1a144ad8d451816 0x2dc65884fd0e12) (w 0x239425888570f22 0xe9c64685c0837b 0x74645588e90b1e 0x17ec30e86091ad1))) (q (q (w 0x1c0c320895f0bba 0x23bc144840109fe 0x5b4404876b03a2 0xb040de82e105ca) (w 0x23d443a81b106b2 0x12c40268033014a 0x6c647988e50282 0x23b411981a50691)) (q (w 0x15246c2887518d2 0x13f4381895f0c42 0x1f740ab8a091962 0x23d442b88e50362) (w 0x1344798033014a 0x15a026c1410962 0x2dc33f8af716da 0x215c47387dd1672))))) (q (q (q (q (w 0x107a02bc7910962 0x64409986cd0146 0x9b40d581a900aa 0x2e7c15882b311d6) (w 0x19dc505865b0c12 0xc5c33f868111e2 0x2ce405b8b6d062a 0x1f7402b87910ed6)) (q (w 0x1040af817102e6 0x1edc1ca88e315d2 0x13427688b109ae 0x239c45481410962) (w 0x21d4455880711d2 0xcc05288f510ae 0x35ec3ee404191e6 0x10400a8d84809b))) (q (q (w 0xce05288f50066 0x20dc020c5a91199 0x294a019c03300ab 0x69c157405792be) (w 0x2ec1e840a3859e 0x194c34b8510814b 0x5062d388368267 0x173a0d3c9990695)) (q (w 0x1ccc28885cb079a 0x194c32c86970353 0x6c62d188ec8357 0x64428885e30b95) (w 0x1c440d441918e1e 0x6f62c185c08353 0x142a0e8c0b70fb9 0x25c251420388c6)))) (q (q (q (w 0x19c3b540978bb6 0x7845e3423d919a 0x287a136c233046e 0x15da144c0330c22) (w 0x18a2156c2110432 0x21414642cf880e 0x1902146c2f505e2 0x17ca14fc2a1053e)) (q (w 0xdc07642e58862 0xd262058abc806f 0xe362aa840b0b85 0x1f221e4c55d0701) (w 0x24c21e6c7c50bbe 0xd321e8c987144e 0x166c44e4401859a 0x223c2d0889a8807))) (q (q (w 0x102e16687ac880f 0x9d220fc1ef1b0d 0x12dc482442b8d46 0x16844314433929a) (w 0x11ee032888e886f 0xf82251c02901d9 0x8e454544ad83ce 0x152e20b85cc8a6b)) (q (w 0x153e370859f0e19 0x237a2aec1ed12d1 0x13fc235859187fa 0x84c1a245b389fa) (w 0x4222e6c3030612 0x237a084c6510cea 0x167c49f45e580da 0x18a603288d08bcf)))))) (q (q (q (q (q (w 0x19261ad835f08b9 0x884329c23300b9 0x10aa110c237034a 0x170a042c181010a) (w 0x19446c442b8ab6 0x8fc1a846638ee6 0x168c02e46758592 0x3144ee8b3c8d13)) (q (w 0x1a8e25b86328d2f 0x1ed2355c5a71271 0x1b402e46cd8642 0x1b6e304844c8d9f) (w 0x3272393cc4d00b9 0x172399c21b042e 0x9dc1a247678b52 0x1f76344889a8f23))) (q (q (w 0x11ee3ea847b0ec5 0x13f2314c6290edd 0x11ac3bc480788d6 0x236a2d9c5b309fa) (w 0x2dca2cbc5a10b2e 0x2dca4b2c7c70eae 0x2594264894d1996 0xecc01c45b38b66)) (q (w 0x1da41fd877492cb 0x1943bb49699582 0x26de20b8b42930f 0x28062d485a711ad) (w 0x1de2504c06511b9 0x34fc02e4a2780c6 0x29365df87d0945b 0x294e2d4859d11b5)))) (q (q (q (w 0x2ec43c24a5d80ba 0x2b3c3c44ac194de 0x12dc39d4ac594de 0x2dc05c877e8e77) (w 0x16a43c74acf88a6 0x2b5e56b876295d3 0x2bde0d1800d1a49 0x1f363e684b915e1)) (q (w 0x13bc1c0858d0c89 0x1dd42c1877295e3 0x1fa42c187e68ee7 0x12a58ac59d0b46) (w 0x1f0445c88170972 0x12c46254b1b927a 0x249c6184b338bba 0x2db61fa81bc969f))) (q (q (w 0x1d7a5d8c32f19e5 0x14025dfc779059a 0x15bc5c54bf1961e 0xf042bb4b8b80a6) (w 0x304612e8bb89817 0x20d442384e71081 0x1be43f748419072 0xfa61f484fe8df3)) (q (w 0x30c63e180f51201 0x130e26384c30da5 0x18c3b644c78cae 0xad411382f68edb) (w 0x325e0a18b6a98c7 0x3356439806d0fa5 0xa4266bc3f51165 0x33ca148c46b059a))))) (q (q (q (q (w 0x3fc3da4cf3867e 0x147430d4d25919e 0x31442c4d4d8a42 0x272c6a14d4f91c6) (w 0x4546b349cb86a2 0xc002812a9ac7 0x23fc2358b1a8257 0xa7439e4b1b927e)) (q (w 0x35a6083884c9acf 0x24fa6b5c4b11699 0x19ac06541e383c6 0xb3423586208197) (w 0x35b619488088cd7 0x35ce47080670ef5 0x237a205c40b0f8d 0x33926bbc855059a))) (q (q (w 0x2eba6bdc541059a 0xb0c32c4d7d88d6 0x1c00887069b03 0x105c2e74d85801a) (w 0x86c1f04d8984de 0x12dc47f4d8d8b7e 0x169c4174d919282 0x364e2d38898905f)) (q (w 0x365644785a51131 0xd7436c83870179 0x126c24f84b3096a 0x84457b40bd882e) (w 0x33d20edc1db06bb 0x1b43ef43878672 0x24ec00a893e8db3 0x1b644674d979282)))) (q (q (q (w 0xce419a8cf68db3 0x6640ce82629b33 0x1dec03287ee9b37 0x318a6cec8e10ef7) (w 0x19fc34086b30cb6 0x16762ce86fc98c7 0xd6258dcb1b11d9 0x18c3aa4d9f84aa)) (q (w 0x34003880c9b43 0x160c5b84da38022 0x1e3c23b88de9b4b 0x241408388869b4f) (w 0x23ee47d8da29b53 0x1d526d1c477110d 0x369c1fe877908ee 0xd4a6d5c4fd09fe))) (q (q (w 0x11dc4a64dad95ee 0x368c3c34daf8f46 0x1e3c6108af49b47 0x36ce26487c69b63) (w 0x36d63da84c911c1 0x140427e84b71995 0x36ac25b8dae9b6f 0x36ce6d9894c9b73)) (q (w 0x2c6a6dccdb91b6d 0x11b43cc4b1b8b46 0x36f612f8a529b77 0x23d44798ce90c65) (w 0xcdc19988fa9b7f 0xe1e0ce83869b83 0x256a0fac58303e9 0x24d26e1cb8513ae)))))))))) (q (q (q (q (q (w 0x24e440988b50c4a 0xef45cc462591fa 0x46427186f50606 0x33544ad86d8877b) (w 0x222408389068db3 0x23741fe87768deb 0x335619c8d9e9733 0x340d1800719f5)) (q (w 0x1a7619c869c99f7 0x17ee19c858b0bf6 0x96c6cfc55707c1 0x8641314dc5832e) (w 0x371e07a887684c7 0x1de26e4c5a30f35 0x1ee26e5c8df00ca 0x36126e6cb1912b6))) (q (q (w 0x11ac5cd47bd8f7a 0x1efc4758d858bbe 0x18926e7c939126a 0x28026e8c5a70b52) (w 0x13243ab4dd38c22 0x11b44774ccb9996 0x32d44764dd58f3a 0x375e27087c0996b)) (q (w 0x37663bc806711bd 0x311a58dc5a91635 0x5f41494c47815e 0x2b3e1548ace8527) (w 0xe1a2fcc3790bf1 0x6742fd4387802a 0x20fe1be883e8bf7 0x33d2512ccdb1449)))) (q (q (q (w 0x46c53e4cf5833a 0x2dde28f8b769bb7 0xef25c8c51f1721 0x342418243bd8662) (w 0x20fe1b8883e9a13 0x332e2808ccb09f9 0x377606c80d5030d 0xdec41e4ddf8296)) (q (w 0x10be635842f0886 0xd6c4608b871151 0x23bc67e8ae08887 0x52a41ec79d128a) (w 0x85457b4cfd8576 0x36b639e8dac9bc3 0x2b625a3c0ff168d 0x112c279837507be))) (q (q (w 0x378e0d086450c82 0x330258dc5a71635 0x6844f086430f56 0x379e10282f09bcb) (w 0x15a6505872b0ad1 0x1d5268ecd1d0fc9 0x28c443a475588e2 0x21dc25f87ae9bd3)) (q (w 0x37b62d488dc9bd7 0x37be1928323169d 0x37c63df80ff11f9 0x21e26f9c27d0311) (w 0x236a43ac87508d6 0x24ce4a789330b4a 0x19446b494f8c22 0x11c43cc4df58ee2))))) (w 0x19446d4df791d6 0xdf98fd2 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,139104932995265),(23,14564114486),(25,117660227911766),(27,65289410679054060817121425),(31,11843327642267988451354),(32,14362001455),(37,156547503123621811077211596800599509188642),(38,117658348077073),(42,14362722390),(43,1896143544348737592),(44,52178486817342868605389232924977979442),(46,1425454),(48,209463475404888),(55,1139547611231649980),(60,2535548817783202240660741470543901),(66,282270278373146871828672757766),(68,916177787583101432530488442964),(69,1035908187906162795),(72,873796744135131270),(75,9003105606939358675099),(79,129207784546474),(81,11437526291494759424041),(82,117570471175457090184601610),(85,1053968769729249414),(86,121508719665298),(91,963870386016215063),(94,2121229753846818468416880760213483324064971360622711226374),(101,118477903405421912725274630),(103,87421510426759),(107,118208171557011),(110,118209782210714),(115,1139543212648267893),(132,1825580289944514897476308764278790),(148,837756402579759239),(149,981871590655615111),(153,262474119626695491017844785186),(159,16108011715),(160,117659421958230),(194,873790146729820294),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(200,549957784193497929607120731413282958934050),(201,873793445264703622),(202,873797843311214726),(209,107214464712872),(211,19647258443769736931442730),(212,8276139231400080858977336694308914),(213,4125806661722910743014263376384913609589063714),(214,10847144907794660253702),(216,128657222451247),(221,819750800968704134),(222,1139543212648169648),(223,1035923583082487942),(224,1035927981128999046),(231,4612208489316651565116),(232,7896026205551489368087),(237,1049464069583937707),(241,9150639005139001606187),(242,10994736874783114616842),(250,76473450479738993033724076),(251,1053944579064430763),(252,1053937981860438154),(253,1053944578930204810),(254,1053944579064422538),(257,123709823778905),(260,13023919262985399754778),(272,401447),(279,8597223194668955984042),(286,117657408553007),(288,93696068076206599713513494),(290,2271877479334687806636249575604240),(305,8855504605810728960144),(310,52896814142279497042845722),(313,11289920813158069854226),(314,11289920815357093109778),(319,1094477526070542490),(320,9003105586046356021395),(321,1089973376620331187),(322,1089971177462849682),(323,1089973376486105234),(324,14362820694),(326,52174511276858908223245567086349860904),(328,36573585126071831024336951),(329,1819518574713471015),(330,126034796609696959604080660),(335,139104060121269),(341,1139516821147566234),(342,129206173704365),(355,123617129618052973334986786),(359,8892357580805304238225),(361,1441187618846318617),(367,1085473625686335657),(370,42041886283447707976425676387663806658),(373,1116998273120780461),(383,6899906541816393212043),(398,3579082729849721864214),(420,1085497268072161425),(425,1139516821147631786),(430,1026919682966642856),(437,8670987639222433071242),(438,14794739153262386675778),(451,1139543762806513837),(454,1085494517279621265),(456,126458200129735),(457,117661167575174),(465,132506990485703),(467,132506990485680),(469,1117024664621293736),(470,132504641470601),(475,2028466290842674116885172300431366),(477,1292566082363932698),(478,9335142492817742848157),(479,1085496717511073962),(481,119860459298954),(482,128656552321162),(483,1585335794821365789),(484,72846377841457033391915177),(486,9298248970029465772060),(488,16108044518),(489,1085473625216540847),(496,9298244509318241452204),(497,9335151511563211866284),(498,127004197142558),(499,37783175050993312446734415),(500,1585320401323024459),(511,1008885488952279121),(512,1441218405574606903),(513,131954280882240),(514,193528878342232),(515,15705047104),(517,9150404801458388541468),(521,1103515515208163498),(526,7505328435577908255056601729613842),(527,129205167054897),(528,846853145309220565352855535686),(533,1121528812326486185),(534,995413179554291858),(535,73148646149317537614151818),(536,1085496717980950733),(537,9298276025712023183453),(539,128655074910262),(545,12618662935181008764995),(547,15435915366),(548,5030641769895663112414069523923122),(550,15436333086),(559,132502896590993),(560,3579082731499056414794),(563,122408203798455938494070850),(573,105563720646720),(575,1058449279075868826),(578,9187505488733100589209),(579,1035908187906162735),(580,8412710713539151020189),(581,86446313656174570914635807),(582,8892357587952331268290),(583,1094478076094881962),(585,6899902026121131114550),(593,65288783413194361027068039),(598,623994626214584604382704558251),(605,9335169527061367455956),(609,123314123386407213708361757),(611,16617317571321613030285861654378921990),(615,2028478672963555933725056765018140),(616,931039717331005828323848421448),(618,8929282601297611768013),(621,9298280541963685331113),(622,2150183021712667094620374800023562),(624,4612172460518827057181),(627,103367400792108542938767439),(629,76473487400253688167137481),(631,9335079443521531822237),(634,623989789920938291659305222299),(635,9298167940976341516444),(641,2535600817008393658009086796701713),(642,981870484633411611),(644,1139544861982597307),(647,9335174030106943537182),(648,194620672491619),(650,9150670557827942441133),(651,1859799),(652,16242262243),(666,11806461178466844139537),(670,1058470171877130378),(672,819754099772031030),(674,127005405601927),(677,13651113095329869389874),(678,2454431560583041301546289728946210),(679,1053968766440915078),(680,13282160193960348811304),(686,846779546028187787),(687,5111781311226231937892171847663784),(688,1117024664621220008),(691,14020088509751536091179),(692,1032479775976032704315389599826),(693,1049435481946013865),(700,74055672631994578025996458),(704,13429734148749316948012),(708,5132063721132041249219137427275970),(712,1116958684795772945),(713,1135037413930401964),(714,9298240006267967209642),(715,1966187),(718,1080944184179867695),(725,14905473672996545216558),(729,106394770402078996147478615),(742,76169411027718040785748122),(745,136355885244596),(752,13872496542212319518776),(754,136347495292959),(755,136355146301543),(757,10884029392041627942946),(761,626472924218563573681246240962),(764,9298244509318174744777),(765,9335169527061300125869),(766,1117027414004367540),(767,134706416558269),(785,96768767647783),(786,41875590779867242140325605497897672782),(788,123154966773791),(797,13872514559911175979064),(804,188022327369750),(805,14351864145614343323654),(806,120960977199251),(807,14499438098204019736582),(808,14647012050793696149510),(809,11812519982),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,3449143),(814,235851754471504),(815,3547451),(816,1860050425496748082),(817,128652524994591),(818,193138595101796551330933850118),(821,113643491624268673533354039),(824,3514649),(825,3547417),(826,1441187618577784849),(827,3416349),(828,3514653),(829,3547421),(830,3383583),(833,3514655),(834,3547423),(835,14499591230488700059682),(836,1425515),(837,14499591248083033849922),(838,14462751815227515977774),(839,13651153631026661179442),(840,3186983),(843,3209985700644520189978),(846,1139544861915488429),(847,3186995),(849,14020088509750865256508),(850,3252579),(851,2892087),(853,138553901154351),(855,3547447),(856,3383611),(857,3416379),(860,14020088512500852293692),(861,711649014735487006),(866,3547457),(867,29319845722916825340444701),(868,2028448957264014187361744988487686),(869,1085497266528657577),(870,702630266581557309),(871,11677589535),(872,14942313105852063088706),(873,15052993570294320398402),(874,12618009843415447429145),(875,846779544618852499),(876,86446239720618518619873302),(877,16308748318),(878,3187027),(880,1035908187906162790),(882,3383639),(884,34760196396652087829258262),(885,3514711),(887,1089951383434608754),(888,3383643),(889,2842911),(890,9298140900131283918875),(891,3514715),(892,9298140884736309698590),(893,74962293209726508034818217),(894,1080944184179867760),(898,4612172460519632601148),(899,702641815480746012),(901,1116972981198831736),(902,1053922586415644778),(905,1445685719036280857),(906,1089975025887764626),(907,15705358563),(909,73146911988722182323912850),(911,14905473674646081077292),(912,1085495067505336465),(913,2040035),(914,1859767),(915,102815948292142),(916,1445753894462185570),(917,3416435),(918,3449203),(921,1121528813870096557),(922,11585118278274758623261),(924,128658297241686),(925,37783396443450693089165368),(926,1026919683100868776),(929,1441187618846343197),(930,1085489020191482032),(932,3416445),(933,1053937981860438171),(937,3383667),(938,5608458783280471924752),(939,702640713217220636),(941,539798683541831705747122258066),(942,8929066404872709161106),(947,1425487),(950,981863889644150815),(953,9335119933581074186256),(957,1134993977180651599),(960,810742502202212376),(968,623979815212884694359401136284),(980,4464634531228745654297),(981,9335169527061703000269),(985,1085496718383251629),(990,810742502202245148),(998,29319808829440772280672285),(999,10603585566),(1006,128655746777152),(1009,1139541013624504350),(1016,1139543212648243401),(1017,126456320319546),(1019,819735405792378934),(1021,837749804301860922),(1023,864771402066083904),(1024,626472622171585122908373622984),(1026,80273610948686),(1027,1585333595798208599),(1028,963869287847886934),(1030,981864992377716826),(1032,1008886590141939808),(1034,1026942225639678146),(1036,9298244509318241714379),(1038,9335151511563212128460),(1040,37782916774058281436413978),(1042,4464580488581832179760),(1044,1135006073687965820),(1046,1049465718582927530),(1047,105564794052672),(1049,15705358383),(1053,9150593984535890436142),(1054,7626810007715158032282968411471928),(1055,8892389116998885998797),(1056,846824135369770947384649113646),(1057,8929215044004330766538),(1058,1085497267132694729),(1060,73148646153823890047664332),(1061,1441220604597854264),(1082,8265105217604838694970),(1112,9335079445721964413122),(1113,72846488431799447537066040),(1119,981886983818403975),(1125,1134987379708313724),(1149,981883686357368922),(1175,76171477310752275358351477),(1177,1966310),(1191,1966263),(1192,1441220604597854256),(1193,16108011694),(1194,2629919),(1195,9150621011629736509529),(1196,9150666047626010296409),(1197,1288079525166702614),(1198,127008626122806),(1199,3449209),(1200,3088705),(1201,4464634540573453647920),(1202,1049431081818857606),(1203,3579064711049407315990),(1204,131951059804241),(1205,4464634536726706651192),(1206,2892063),(1207,3088695),(1208,37782916774043986845720624),(1209,2892091),(1210,8855148803293056737310),(1211,1121523865061097589),(1212,4464634531777360625712),(1213,15839617219),(1214,129205167055014),(1215,8855419025868775497821),(1216,10551947485560669921311),(1217,8855139778499468304443),(1218,1585329197751664657),(1219,1089950282311917599),(1220,8965991420966902775942),(1221,282280554095039643588122443794),(1222,11437526296992653131814),(1223,11806479192865622130736),(1224,132503701938349),(1225,132506923163821),(1226,139104596893867),(1227,2629947),(1228,1445688469694595114),(1229,4611978784842518511658),(1230,8154325639884241059904),(1231,1139543212648366288),(1232,1139543212648317130),(1233,7121285487298574753916),(1234,3579082729848245289008),(1235,37783396492990289057349692),(1236,963850593868234838),(1237,3514721),(1238,2892097),(1239,176478126571600),(1240,68009973379528992457113734),(1241,37783396492986988710199325),(1242,16107618358),(1243,104576695600647841765384221),(1244,2842939),(1245,2580767),(1246,37783211917454912755327005),(1247,29319845686888028321480733),(1248,878304192523108507),(1249,14765744323),(1250,3383607),(1251,36574286156372784414244886),(1252,86749319824808420141703193),(1253,26296534905579585715617823),(1254,3210026233041032364057),(1255,2810167),(1256,1292563883072208918),(1257,16980418780),(1258,3449175),(1259,2810143),(1260,3247018808625449877526),(1261,3088727),(1262,1292563883072307222),(1263,9150548936445525671993),(1264,9335079443522806939842),(1265,9150593984536427307062),(1266,2892119),(1267,9150593972441799458873),(1268,68010231755542662560481310),(1269,14315123807345938333762),(1270,16107421726),(1271,16980418748),(1272,1621353595046060072),(1273,16107700288),(1274,869297544769192109),(1275,120409073901718),(1276,67706745750898610778406958),(1277,102815008735371),(1278,1062978718233223343),(1279,1085473625686343855),(1280,1884207),(1281,1094504467595583658),(1282,127005875372207),(1283,1085494516742807727),(1284,133048557625361),(1285,3416411),(1286,12765664863547799822362),(1287,9335137992517120303182),(1288,15704768542),(1289,1134992872366907451),(1290,8486340029205837258813),(1291,8929061886975671803965),(1292,269902967976462551764787347462),(1293,9298212941231439749181),(1294,12885426223),(1295,15436791894),(1296,8265123215508995563547),(1297,102816149790859),(1298,9150670557827942449320),(1299,1116971880478531615),(1300,106115154436265),(1301,8486340030308973068315),(1302,1917102),(1303,16108044462),(1304,9150422813659485626426),(1305,128657894260832),(1306,1135030266030686301),(1307,1116994424628682904),(1308,1441187618644942865),(1309,11745411121),(1310,209461327659064),(1311,4612208486566060326968),(1312,1089955782286262302),(1313,3039543),(1314,7651246166),(1315,102816753819802),(1316,37783396497499936803749944),(1317,102816149790893),(1318,100066161770543),(1319,134702725243050),(1320,1080950779504353297),(1321,1966127),(1322,13872496542762679066649),(1323,9298275992726473170974),(1324,1697920838911410258),(1325,106114617548970),(1326,1966254),(1327,8053899350),(1328,9150639008432972570679),(1329,16711041110),(1330,8053997654),(1331,4464580488031405129753),(1332,1053944579131490442),(1333,175934544551992),(1334,1035927981598785687),(1335,1116976274834137143),(1336,1445688469694529562),(1337,76171218835662161023672476),(1338,1139539913509396685),(1339,990912328639144095),(1340,8053768270),(1341,10671570967),(1342,100615985512595),(1343,16242229475),(1344,3121467),(1345,129207784136843),(1346,129207784259693),(1347,9150593954294085918775),(1348,8892393616199057277072),(1349,1441218405574565936),(1350,1589837195895308344),(1351,1139543212648317098),(1352,129205167063215),(1353,103674724075314193145274424),(1354,1139544862318485724),(1355,120410684514451),(1356,7084261359569871495198),(1357,1116999922856960055),(1358,13651108582383788974135),(1359,1062978719844114637),(1360,10588976081698453446681),(1361,5132063721132004355723840632217738),(1362,626470506366924345523415040176),(1363,37783174906860530037088278),(1364,1008893187614048303),(1365,990912328639144083),(1366,139104060407989),(1367,139102986297517),(1368,12685009069),(1369,11745444009),(1370,1139540462862344379),(1371,1053944579131490459),(1372,11585073225236054728730),(1373,106114683740217),(1374,1085497268072218825),(1375,1139544860908806325),(1376,1116992773347090489),(1377,14698438810),(1378,1116998270905163831),(1379,2028463815567242959403672777801746),(1380,1135040155125456974),(1381,1040455769877454919),(1382,1139544860908855483),(1383,711652309847171095),(1384,68917073748282960992985282),(1385,7084252354570109820987),(1386,96768768565387),(1387,105562780467247),(1388,74962293209726508034818248),(1389,8412728726839155589314),(1390,7084401006900703273116),(1391,8412728729038447247554),(1392,13872496542762007986201),(1393,129204361674891),(1394,869297544030929050),(1395,76473450479740094625972418),(1396,10200932376),(1397,1139539913039519898),(1398,1139544861244612796),(1399,819750799357165599),(1400,626470506071704371203474423965),(1401,120410617782426),(1402,1288077324264357913),(1403,1026919682631098536),(1404,26296350451642499535708185),(1405,139104597278893),(1406,1053963273782313164),(1407,1441220604597829661),(1408,4464634531777360658488),(1409,986391685037965471),(1410,963853886832238615),(1411,1121528813870252208),(1412,8929070911221921120426),(1413,3579060207452397232153),(1414,8412728726838417309849),(1415,132502963167313),(1416,132505110650929),(1417,113647919311233919278841905),(1418,1139541008456212510),(1419,3247018808627060531226),(1420,1288061931101593622),(1421,614091408131693430288086212655),(1422,3579060201952221806617),(1423,3579082731499056414746),(1424,1139539913106366621),(1425,626470506330048875623198916802),(1426,37783396492986989851140125),(1427,37782510941183410327478320),(1428,2066283061724846440470),(1429,1292583676697788442),(1430,1585333595798102089),(1431,1035925232752582790),(1432,1878069771875745852),(1433,9039899958162292932664),(1434,16712073390),(1435,4612122915974116999197),(1436,1288059732078313497),(1437,126458199195695),(1438,1288077325875011610),(1439,1558296054712623130),(1440,1139544862318100653),(1441,12765709898993713274909),(1442,1085473625619234989),(1443,3579078226249758760989),(1444,100061330137142),(1445,1058469622188753101),(1446,1139543212648267957),(1447,1089970077414260850),(1448,4464634540575601393744),(1449,599229175598864247485581377675),(1450,11437373169657520209951),(1451,1139544312226996437),(1452,113650833504979999760326712),(1453,207262304403512),(1454,1139544312227045589),(1455,157784281153592),(1456,132506990280809),(1457,76473561164708137047490754),(1458,193528073035864),(1459,1121528814205984976),(1460,4464634531777360658457),(1461,10604380207),(1462,1139543212647907409),(1463,8265136760399987286172),(1464,1085497268072095913),(1465,1585333595798167632),(1466,990912328840200339),(1467,277331515939597768003812868140),(1468,12617969311018800898073),(1469,12618289103426386845778),(1470,3039575),(1471,2271889873848535090615370251567138),(1472,7626953570371634206016490371997718),(1473,626472622208523650349258932396),(1474,12618090910408166268950),(1475,12618090910408166268998),(1476,37783396492985339442855992),(1477,15906463915),(1478,1441218405574606873),(1479,1040428282691272873),(1480,277331515939561726010775109666),(1481,1085495618804785327),(1482,27808651491857247890653210),(1483,193520556769359),(1484,1089950282312065105),(1485,4612208489316382900253),(1486,4612208495364301095000),(1487,12765561280206010277917),(1488,116009685147786),(1489,118208171556999),(1490,819742546979946512),(1491,15704965174),(1492,87421510426771),(1493,12214255663),(1494,846779546028163211),(1495,4612122915974116933661),(1496,1139543211641364653),(1497,1058448728716075162),(1498,14020088505352482938909),(1499,11812593707),(1500,9335137998015349260457),(1501,1058448728715903115),(1502,55011991293981364339523600),(1503,9150404794861318774800),(1504,4464548965583463874585),(1505,123615100291544634567647238),(1506,1441220608355999797),(1507,4611978784841981575194),(1508,9150548930945954291766),(1509,986403780672577695),(1510,102816485294234),(1511,819734302320672799),(1512,128658296979510),(1513,15436529718),(1514,103366643761299),(1515,120407194804371),(1516,13651153631026661310546),(1517,136901412118582),(1518,100065222246431),(1519,450647957474929413375727951926),(1520,123707273224246),(1521,123707272380444),(1522,8671005642625087791238),(1523,1139544860908757171),(1524,120960977551507),(1525,132502896558225),(1526,1085497266528559277),(1527,76472970792326687394119834),(1528,12987593292165791096920),(1529,1103514961828012178),(1530,130303940485293),(1531,8929066404873044705419),(1532,1008921229120831632),(1533,2398346977998698528794),(1534,9298023808193931870364),(1535,9298023808193931911324),(1536,15235178663),(1537,8633913996643820191879),(1538,873794544776331398),(1539,72846045570359781437407376),(1540,1441187618846277661),(1541,1062978719373934731),(1542,111829918476942290041921591),(1543,11437499272096421175334),(1544,9335137998015349203089),(1545,123154966773807),(1546,15532721526545035624504),(1547,133056342933551),(1548,963870386017198219),(1549,1089992620221554834),(1550,69521130735115920240345223),(1551,12617969311018801094687),(1552,837756402579128347),(1553,8855274911783164182555),(1554,16107962464),(1555,1585335794821431325),(1556,131953609793590),(1557,1085496717980573866),(1558,11678236816),(1559,105563719991343),(1560,8855419025868774957083),(1561,1026926829993599151),(1562,837768498281513018),(1563,8412526042313250930856),(1564,851283145722814619),(1565,36574249231379233229168666),(1566,34760196396652087829258266),(1567,846779545692659851),(1568,8412557569709732913320),(1569,810742502202261534),(1570,864790096045736000),(1571,102815008710679),(1572,102815008759955),(1573,4464634536726975152184),(1574,102816082665626),(1575,986399381686542483),(1576,8486466149785069477952),(1577,102816753819818),(1578,8375664084311025746090),(1579,76473487157030168680571050),(1580,837765749569536138),(1581,9335169526511208620205),(1582,1139539913509134509),(1583,1139539913509036205),(1584,101716638163113),(1585,86742604520875811462660118),(1586,1135026963334570077),(1587,72846340947976033335263408),(1588,1139543212648366256),(1589,1053962723422060682),(1590,4612122917624928157722),(1591,986391685037899935),(1592,7158142932354115649670),(1593,119856431841327),(1594,9150233644883486842959),(1595,8929205985121787617370),(1596,1139547611231781052),(1597,819711762869313590),(1598,626471413208682846405227020459),(1599,96768768680071),(1600,127005338452103),(1601,8670987648018593210506),(1602,1058470170803527855),(1603,1058448728514551943),(1604,96768768532615),(1605,74959009283906837427200087),(1606,76473265980763713637466300),(1607,824250551633797150),(1608,1085496717980590253),(1609,1058466873409249419),(1610,1085497268139139241),(1611,9664061471),(1612,9335174003719671251113),(1613,1139516821147680944),(1614,1121528814205984944),(1615,4464634540575601385552),(1616,7490215850328657715346),(1617,1008923974476701785),(1618,1117015863091470423),(1619,716156463526002742),(1620,5829855740962542395422),(1621,72846193360509896266252482),(1622,1139544862318485692),(1623,8080547694432385982598),(1624,1117015867252736089),(1625,963853889651286094),(1626,8634085150470546735193),(1627,8929233021562488823895),(1628,129204428857517),(1629,129204428857483),(1630,15637799081),(1631,1062978719844090060),(1632,76473598022154291630325941),(1633,120410617364573),(1634,626468994619191868047584755868),(1635,74960522106096258035064984),(1636,76472970675218252064743596),(1637,12987642820769193140312),(1638,130305752514731),(1639,1067464724600717487),(1640,869298094457921712),(1641,12802603403636021887036),(1642,1139543209829400749),(1643,72846488039968137544212536),(1644,15772459226),(1645,16175112368),(1646,1135033558256771143),(1647,74962293209725405503029423),(1648,114852565094406981989916701),(1649,68915929865478614002499718),(1650,1116991675178483832),(1651,846824135148410040490903928854),(1652,9298249001915302977622),(1653,8707921672962987221147),(1654,68915892985504014513070252),(1655,68915893012529460567990440),(1656,9335137998014611202235),(1657,1139543211641249949),(1658,9335169527061702738093),(1659,124806650757288),(1660,8412557571359201657000),(1661,1026919682631073959),(1662,100617327730842),(1663,9150566931049000927325),(1664,8929206002164486258781),(1665,9150404784419448447030),(1666,9150675031733708955702),(1667,1121502422705234089),(1668,66800641758581733673123996),(1669,68915671624569631903293594),(1670,9335169527061367193780),(1671,103367622207080622914215958),(1672,5132063722038993922395282962063532),(1673,626472622208523650349258932401),(1674,9298240006267967234218),(1675,100617126535337),(1676,120406858768467),(1677,124826055505240290765250582),(1678,1035914781552861214),(1679,11437499272096421175318),(1680,1139513522210095258),(1681,1053941280395296874),(1682,981870485908709403),(1683,98967590600782),(1684,1008905284121591904),(1685,15705358510),(1686,15704997946),(1687,16242262130),(1688,15704719384),(1689,16644915320),(1690,15705309280),(1691,711654509138894875),(1692,6862891406993494630427),(1693,12987052816778924785689),(1694,1035926881885814886),(1695,1916975),(1696,1116979578671136815),(1697,11437373169657520111647),(1698,10551803352778528759833),(1699,129205167055017),(1700,1441187618913443865),(1701,777516413555760094553181634604),(1702,206716307021912),(1703,8043744286519219970071),(1704,11812552750),(1705,11409891374),(1706,117659421990998),(1707,14362173526),(1708,15705227350),(1709,122408351372412926619615298),(1710,123315045737123898500644930),(1711,1058470171944239243),(1712,10847144909444330348550),(1713,7896048723000072126550),(1714,10847144907794660253719),(1715,1103507265045233832),(1716,6863008500583537827867),(1717,1139543212647948381),(1718,64684505060910222651138134),(1719,64684025391519459930357846),(1720,1094503917302759510),(1721,138548129792047),(1722,14362222678),(1723,1116992768381034553),(1724,963875885588070457),(1725,74960116241692341310070841),(1726,37783396411919996394274845),(1727,1085497267669303441),(1728,1012665177679264895597375979554),(1729,8892294512816187367510),(1730,37783396492990288721575965),(1731,11745443889),(1732,111829881506892948957519927),(1733,8966081495708430155833),(1734,9298244509318241558704),(1735,127005405601961),(1736,9298212975316300472413),(1737,126456722620463),(1738,15436611648),(1739,8633945489401927565418),(1740,1139535513248047272),(1741,1080963428250927248),(1742,138549069480060),(1743,76171219020334484220641449),(1744,684626311351885848),(1745,9150422813660022513722),(1746,9335137998015349399721),(1747,1116976276981882958),(1748,9150566947541339070491),(1749,12987624804171660402780),(1750,76472970675220451356410024),(1751,9298275989428407902297),(1752,708157923351723369901733822495),(1753,9298275991627162722397),(1754,1134992874514653262),(1755,12987642814168969207896),(1756,106394770402076797124223067),(1757,8486186877131357364311),(1758,106114751537199),(1759,940910601334199779885021052988),(1760,8043649714780571410522),(1761,34759975017706603835285526),(1762,9298244509318174482601),(1763,8043618117555973234715),(1764,128653061382168),(1765,136349106503711),(1766,10552519480646496935958),(1767,5111766452620365607820552903073852),(1768,5111766452620512956579966131822639),(1769,1499183),(1770,8855401009271242760281),(1771,579403091104695404658374082619),(1772,136349106503727),(1773,102816619421843),(1774,7158160953350030549130),(1775,7158160953350030573706),(1776,1067478468093370536),(1777,42041866001038104140269792904680480924),(1778,5132063721132262569601880192155829),(1779,11585046203638290464813),(1780,9150548933144977547322),(1781,8043618171438351753274),(1782,16241279023),(1783,8929093430319905046642),(1784,8486484144393913065499),(1785,7158178974346951868550),(1786,126453501706271),(1787,8486466127797655748697),(1788,131951999451153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x289466d8bf5186d 0xb7c4ff825105b6 0xb6e6e9894f00ba 0x2fd64a0859f1271) (w 0x24d2647cc8f0fcd 0x17249ec93d0b3e 0x253c6e982db140e 0x281e5148cee85b7)) (q (w 0x253c6e9805d19b6 0x2892514c2db06ae 0x1d245da455f8abe 0x1c0443987b51b6a) (w 0x37ee6e78ccb0b4a 0x37f648685a511a1 0x37ec6ffc5a511c1 0x15f46e7cdfd1b9e))) (q (q (w 0x25346d987049bf7 0x56c6fd4705922a 0xf326fdc57d0e0a 0x380631a86310992) (w 0x1a144d58b971b61 0x287c70087510e9e 0x2be443c4e03889a 0x23943ca87e10f76)) (q (w 0x15f411881e11c06 0x3cc66e8b1c9c07 0x1f243f787a31112 0x37ec701891711ea) (w 0xc2c512857d0e0a 0x32c46e9805d06ae 0xb6c1aa8a2914e6 0xcdc6764b1d929e)))) (q (q (q (w 0xd5c66d8b1d0666 0xb6c6e9805d0c22 0x373c3824333929e 0x1844512857d0616) (w 0xe61d68038866f 0x6d401c82bd01d9 0xa8c19b84630466 0x29cc512821b0686)) (q (w 0x1844199816d02c6 0xd541ab8a2900ba 0xe64a78dd305b6 0x336c16f8cd11881) (w 0x94466d8a0704a2 0x18c425f83cc85bf 0xcce3188c770c6a 0xcde03285a50ee1))) (q (q (w 0x1a1419b8db1143d 0xcce22683330ea2 0xccc1d6cdff1271 0x177c5f486ee8667) (w 0x1c1631a86310962 0x287c22683371b61 0xccc38287510d0a 0x1fb457c88868667)) (q (w 0x1c1647987c70f42 0x15bc38283331b39 0x374c02e81e103e2 0x8cc0da82310afa) (w 0x29cc512821b0abe 0xb6c18583550c22 0x5cc02e825105be 0xe40b5817102be))))) (q (q (q (q (w 0x17201ccdd3129e 0x183401c421b9ba6 0x245c23588f48073 0xb7e3f9888085b7) (w 0xcce3df859f0f81 0x1c1647e859f11fd 0x23f23f9c0650ee1 0x1943ba4a07896e)) (q (w 0x29ce1238cb89453 0xbca57cc427094d 0x2fa618c8b1d81e6 0x17201cc6130071) (w 0x12fc6704c419402 0xc2c0f082f098ef 0x33942358d289973 0x11ac4884cd19012))) (q (q (w 0x221a66ec94511de 0x1943b04ce190ea 0x33226cec87319db 0x86c1288c5b19b6) (w 0xe630880391266 0x8c210dc1e715ed 0x61c2ca4cc980a6 0x36c60f78d148b2b)) (q (w 0x18625b80610d45 0x3b2351c4b90dd1 0x9f40c340ad815a 0xc726e7c3050606) (w 0x12bc25584110962 0x37ee3098288863b 0xadc11a4dff88d6 0x380e0f88d5e856f)))) (q (q (q (w 0x38160f7827d0611 0x1c0c362895f16b1 0x16c44124b598e12 0x16c65ac85010b6a) (w 0x373a2dac4e30951 0x167c44d48258662 0x13f44f2884096b3 0x2c6c27c883b106e)) (q (w 0x117c068817a9077 0xcca068c1ed13f6 0x20ec38288418972 0xe427c80d10c1a) (w 0xc146158bfc81a3 0x3440f98a8f0612 0x3463068a7f0072 0x1494293840f0b79))) (q (q (w 0x924006837906fa 0x7b451182ff1566 0x24cc068814f1a56 0xe2446e40d189f2) (w 0x7cc67e83088713 0x169c41c40d181a2 0x184c068844c9077 0xc14615879081a3)) (q (w 0x1e460f98a8f0612 0x1ce258dcb591131 0xccc25c80f51876 0x29fc01c8791127a) (w 0x167c46b47918c1a 0x2e1c24c83ef11b2 0x13f437f86e50de2 0xcc42ae4b59882e)))))) (q (q (q (q (q (w 0x11ac5ac84b717ea 0x1834695893d0e72 0x310412682308663 0x30ac17f8527001a) (w 0x1e4419881f30aea 0x183453f80d11266 0x23f42d288ce801b 0x24c2006c00d01a3)) (q (w 0x184c00642ff888e 0x209425c87be801b 0x4c23586250096 0x22d437088eb126a) (w 0x169c2d485a31026 0xcc6006805d0c26 0x622223c22b0abd 0x7bc184857b06ca))) (q (q (w 0x14cc498455d9c0a 0x1d4c2b48b870b92 0x13f437f87010dca 0x24f425b85df082e) (w 0x1ce2299c73917ea 0x14ce299856988d6 0x19b46ed87cb0001 0x373c1858b8d0192)) (q (w 0x3e4012854f0026 0x110c5c380fd01ea 0x105c36286e5163e 0xccc38486ff0dd2) (w 0xaa427e8739127a 0x29fc2ae8b1b1082 0x9601c8331001a 0x14cc01280ab1049)))) (q (q (q (w 0xcc40068a7f0aba 0x29fc198855d0ad2 0x963068613001a 0x2ae012883b11f9) (w 0x29fc055855d0e09 0x363068025001a 0x2e1422d83891269 0x2ae2d288d8804b)) (q (w 0x2f2064c2ff0b3e 0x21cc46e8803020e 0x1fcc31240bd8b4a 0x52c22680c3017a) (w 0x257c6a68025015e 0x1bfc38186e50de2 0xf4144846b1b6e 0x16946d340258ac6))) (q (q (w 0x184c012403d92ae 0x3240f88a8f08be 0x344998a7f1882 0x2f64008380804b) (w 0x345a055c0ab1261 0x183401240c3849a 0x3e62358dd0804b 0x7d4547821319e9)) (q (w 0xbfe189806081fb 0xe2649c83318bbe 0x29fc07e80f91bf5 0x34ac2b1800d00ba) (w 0x232a07cc60d1266 0x1ffc3fd86ef0662 0x110e297861a8663 0x1c0c372895f170e))))) (q (q (q (q (w 0x177c25b84fd0dfe 0x11ac43f88851112 0x2b2417f888e8c4b 0x11ac17fc5a511c2) (w 0x3401c82890c4a 0x19b41c488988cdb 0xe4144862508d6 0x169446e400d801a)) (q (w 0x360068389926a 0x2d344e980c30021 0x19b61ed83c28023 0x15cc1b281870022) (w 0x3462d8583151e 0x24cc07c80250192 0xbfc49c400d94fe 0x1834309800c804b))) (q (q (w 0x9340d7822c801b 0xbfe2c3851481f3 0x7d2006c00d01a1 0x2d4a2c3ca8f0426) (w 0x373a3c8c0530016 0x30c6224801975a 0x20ee01c8b1a904b 0x1574420c3c116a5)) (q (w 0x184c41789579c0a 0x226453f800d1076 0xae411a482f8072 0x2c5a980530612) (w 0xafc0d784469077 0x2e2418482c103ce 0x153c49e827d0126 0xc2c499882f0952)))) (q (q (q (w 0x111e0068ac31002 0x12c40e785df1279 0x2b0c400830b088e 0x34ac41d8bf5001a) (w 0x1e441824447801a 0x21023c8cac31b9e 0x2cbc2df48418016 0x15bc15f81bf03ae)) (q (w 0x12c425484ab0126 0x177c5c481cf0582 0x121c60b827d0612 0xc2c42086ab00ba) (w 0x111c4ab805d0f22 0x20bc0068a7f1266 0x9f62cf8d3c837f 0x1ce20dfc613037d))) (q (q (w 0x6fc223c46b0c26 0x184c2358b3a890f 0x357a0dfc1bf00ba 0x121c0df855d03de) (w 0x2a920dfc00d14fe 0x1aae66d84878c7a 0xc2c25889a5046e 0x12ac3d583c48f23)) (q (w 0x255c412883b0f22 0x20041958a7f0c26 0x6fc6208c5b1586 0x15a4499800d0072) (w 0x34620861312ae 0x12c45ce41bf94fe 0x15a62b984ab0afa 0x200643f85a510e5))))))) (q (q (q (q (q (q (w 0x1b944af844308ad 0x1da2221c6bd0d82 0x110c4a8823b02c2 0xe041ca8d5d0cb2) (w 0x201421484250512 0x36d446a88030f1e 0x10442d288d3114a 0x144452c84d08887)) (q (w 0xe546ad870f0e32 0x246c37084250702 0x104422188b51232 0xc4c4d385df0b5a) (w 0xb5c16c8cc31002 0xc4c4d38b8905aa 0x177c2b483c11002 0xe2421885631586))) (q (q (w 0xeb46ca80c914fe 0xe4499800d037e 0x2f9a221c1bf1bfe 0x3f44194569853a) (w 0x174499844314fe 0x2d342e94659837e 0x110c25480c9152a 0x323a2e9c00d1266)) (q (w 0x27409a80f30296 0xae415e8c37054e 0xe9c31b8233035e 0x8dc1608cdb13c2) (w 0x1e4418886c7069a 0x2b0c58d82df0666 0x1c2433d86c509c6 0xbd204ec4b109fa)))) (q (q (q (w 0x223c61087b50622 0x285451582f4826b 0x377c09a85a51132 0x2a3c70181e11002) (w 0x13f4384865f013a 0x11ac2e984b109c6 0x196462d86130512 0x29fc0df84431586)) (q (w 0x3600689330072 0x3204ecc51111d 0x14cc382400d8c1a 0xcc440641358c26) (w 0x494093854e835f 0x228c26487b0837f 0x2c6c5d78332854f 0x174118823717ea))) (q (q (w 0x45e02781171066 0xccc2ef8a131735 0x24f45fa82df1636 0x6fc08b854f0226) (w 0xe409a81bf1bfe 0x105c6364117801a 0x1bbc46589a9026b 0x12c47541bf901a)) (q (w 0x204c45a88fd126a 0x241a15cc5a70b52 0x15f4185849d1c02 0x15ec2ba8bd5076a) (w 0x1d2415c805d03de 0x13f437f87010de2 0x3bc0df811118ca 0x6fe53f8a830ac6))))) (q (q (q (q (w 0x169c4d9841f00b9 0x224447588f10f6e 0xb6c23588e31ac6 0x13e401c8613037e) (w 0x36120dfc00d022e 0x232c3ff89a90642 0x49438386130dde 0xe454181bf0232)) (q (w 0x6fe08b8a7f001a 0x45c53f8a830019 0x227c09a88a28573 0xb5c100898a826b) (w 0x197c1a682f305ea 0x14842f487090d8a 0x12dc03084fd134e 0x4d40128b270626))) (q (q (w 0xa2403b80ef0c4a 0xae40d782a901a2 0x184c0068039037e 0x2012012c1bf1bfe) (w 0x269a030c6e10b4a 0x1ec415381358632 0x6be436889f1146 0x1ed215cc3211735)) (q (w 0xb6e3df82bd8b4a 0x80417a42b98572 0xb5c03c865f1316 0x207c3f588850e12) (w 0x309c5d78b371182 0xf342f485df0642 0x6bc1d682b90a42 0x18403b811d0226)))) (q (q (q (w 0x37fc53f8a8301de 0xaa408b81bf004a 0x1ce2012c00d0072 0xccc25c861316b2) (w 0x153c08a8705127a 0xd940c34061801a 0x160c5478a830ae6 0x344998061022f)) (q (w 0x1ce2030c02514fe 0x12e43098b1f082e 0x6be382893d0666 0x2a3c17d8de31a19) (w 0x6bc0dfca7f0b06 0x24cc27c80610222 0x111c012800d01de 0x45c08881be80c3))) (q (q (w 0x24cc27c806114fe 0x153a030c025001a 0x1840928127022e 0x24cc0128a7f001a) (w 0x23ec14f82be80c3 0x1bc4512849d0456 0x12c427e86ff0186 0x254047801108d6)) (q (w 0xd9430981870512 0x2a0c2b98515076a 0x3242c18a8f01fa 0x9453f800d01de) (w 0xd02008c0611266 0x61c5a686450226 0x15cc28a8365094a 0x160c54780fd1506)))))) (q (q (q (q (q (w 0x9403080110192 0x34499803914fe 0x169446f400d8c1a 0x960068011926e) (w 0x2d4a030c1ed0611 0x2dd2061c00b024e 0x149c2de4117823a 0xaec18441af8a4a)) (q (w 0xae651e8630837f 0x347a0e8cacf03a1 0x109c5a542bb92de 0x11f44e9858915b6) (w 0xcce238878e8663 0x28fa1e6c1930b29 0xf3220fc3210bbe 0x47c37e43cd8316))) (q (q (w 0x9a414a44278236 0x160c65f40a18142 0xa56562884e84d3 0x24ea221c1e114e1) (w 0x1c32223c5970b36 0x238223ec8050b42 0x236228ac9410b42 0x16843e045338b2e)) (q (w 0x168448f45898f6a 0x117e22f805c8b2b 0x2352299c4470a65 0x168445d45978b36) (w 0x1c4c6a445d3914e 0x23fc2d088ce8c4b 0x19ee1ef87448cb3 0x19ea363c1670ebd)))) (q (q (q (w 0x233a33dc3db055a 0x251a382c9010b36 0x27440a347138b36 0x1e46129838c8e8b) (w 0x2dba412c583074d 0x6641a0482f86ea 0x21066468ad89077 0xd4247dc9831139)) (q (w 0x166c3e149579582 0x1b3636688e09307 0x262e13d81e70e79 0xc0a4e8c1971b3d) (w 0x348a182c3051316 0x97461a498b8b42 0x1c671425d84ae 0x285665e8560800f))) (q (q (w 0x301251ec1ed030d 0x361c1a84a598a8a 0x1a96352871c94e3 0x1c76193875b06a5) (w 0x21023adcbcf0fa1 0x237a420c9ef0b06 0x2a0439a4aa59592 0xfb427f4a8198ee)) (q (w 0x127437886ff158b 0x57c3f543f187e2 0x19e0338d509593 0x2de05b81d10fa1) (w 0x336c0e8c25100b9 0xda4291848c959f 0x275e4eb845c9637 0x2c9e3df831910fd))))) (q (q (q (q (w 0x2e7a597c9c11585 0xb8c61b4b3b9372 0x256c69c42e785ce 0xb8c5844b4b828e) (w 0x86a5a9cc9b064e 0x32645a982e313de 0x221210dcc9b064e 0x261c3f542e39522)) (q (w 0x250c129898696a7 0x2d6608c8d0a930f 0x21e21a80870d91 0x10f621e807b0d91) (w 0x51a364c58f17d9 0x1ee05880e900f6 0x250c058c59b11b9 0x2dd62d4865296df))) (q (q (w 0x219a5c6c11f1775 0x351c02e4b9b859a 0x2e7e2458c1e973b 0x272623889c915e9) (w 0x31aa5d6cb851125 0xada049c1250126 0x276c57042b783da 0x2b825ddcd0f0bbe)) (q (w 0x3cc34b4be78bbe 0x273c22d4bed84de 0xf261e48b22982f 0x1172615c417093d) (w 0x143c3f64b7d96fa 0x30ee126805c8a1f 0x52a24fc6f3093d 0x2fac02e46f39912)))) (q (q (q (w 0x2c266298b0898a3 0x172632c26f1105 0x14c0614c6d846a 0x1c94224405383f2) (w 0x2e442740c38bb6 0x81417a44498f12 0x2b0414a420d841a 0x176e26b8848852b)) (q (w 0xad2392c4e90f55 0x25ec45d4ac184de 0x18dc55e88b0991f 0x141c27546378a16) (w 0x7da64cc4d71162 0x160c172405380a6 0xb961198d2a83ef 0x45e1c089e1022d))) (q (q (w 0xa8c0ca842508a1 0x330e2cf8c8e88a3 0x153e66185830a9d 0x330e486859f121d) (w 0x225443c87430f75 0x37345a5887699c7 0x156c64a862a9697 0x160c4bd8c8c992b)) (q (w 0x15cc1ec8cbe99fb 0x2804648883487b3 0x15643154d0b8192 0x19b469381f7053e) (w 0x23544538a95192a 0x31a20fbc5830ae6 0x17d4693855b049a 0x342c54781f103ee)))))))) (q (q (q (q (q (q (q (w 0x32450088350e46 0x7bc53841f78c06 0x146028866c8ab7 0x2de241acd77111d) (w 0x12c424d4a7188e2 0x32562a18a7e96f3 0x15ec2be83b51041 0x3bc25f8c950aea)) (q (w 0xa64195830911ea 0x23a445581d3000e 0x8d410b81ef0616 0x9c456341d383de) (w 0x172426584cd073e 0x36fc5c4861d0b96 0x239c4788ce903a6 0x1d4c47a88f31152))) (q (q (w 0x257c35f87490d7a 0x8dc185834b0d82 0xca419587b71ae2 0x224428681ef0602) (w 0x23920e9cd8304a2 0x1ecc40443b589fe 0x360c1168b8f0a76 0x12dc27e44cb83de)) (q (w 0xcb61968d6c8a77 0x170a3d9c1ef0e71 0x79c52d48218aae 0xc8c192880891cf) (w 0x2c2410a8d0c864b 0x2b1e25c849c94b7 0xc02685c4a50cd9 0x26344d4826703da)))) (q (q (q (w 0x1902687c1a50372 0x2a3a68bc32b149e 0xa7c6864d3983de 0x13942aa8c669a93) (w 0x7345bf4d4d9162 0x23bc69c8d5896ff 0x297a6afc0331aea 0x16dc1184d638a56)) (q (w 0x35c66ba88ef1adb 0x7bc2ba85b91521 0x2f5468782349b0b 0x27143a486310616) (w 0x277c1a886bd0d7e 0x215c11b82511122 0x7bc2ba857d0c2e 0x343e6ba88ef0066))) (q (q (w 0x343c6b88d850b85 0x23bc01981ef0aea 0x33a447a8d591aea 0x343e50f8d5f1ac6) (w 0x277c1a8872903a5 0x215c11b82511122 0xcc2868d7511de 0x23cc4788ce90462)) (q (w 0x14640f78a7f0c06 0x345a394c0331a1e 0x132c0f787290b06 0xcc687851914fe) (w 0x2092265cd7511de 0x1ca664682cf04c2 0x16f411b854912c5 0x277c39489638b82))))) (q (q (q (q (w 0x22ac40485f511e6 0x112c2ee889111d2 0x23bc2c186410c8a 0xcc404832b1aea) (w 0x33a61688c4a8e53 0x1b0202ac4cb00a9 0x160c0d8405780ae 0x1d2a687c8370997)) (q (w 0xa7c6298a470b06 0x96c63083589a2f 0x31a44768d55064e 0x202412d835903ba) (w 0x35d44778033064e 0x9543048a2498c3 0x5402a81970b1e 0x10b26aacd7511de))) (q (q (w 0x160c0fc80c30502 0x34842848acd009e 0x318413d85f106a6 0x22ac00a83271aaa) (w 0xcc02a8d7511de 0xc1421680c283f3 0x30e140819904f6 0x360c11881ed1add)) (q (w 0xa042c180c31012 0x23a445586430c82 0xc160f78d588187 0x30c2f88d830462) (w 0x35d4477803300aa 0x1ce2061c0550c02 0x23bc02a8a950c12 0x2d8c1da442d9aea)))) (q (q (q (w 0x18f42e083a707ea 0x1b0c4d5842d0962 0x22ac30089df069a 0x7e4448805511d2) (w 0xcc1958d830616 0xd321dacd7511de 0x23cc4ef85bf00ae 0xed42ee85ed0c72)) (q (w 0x30c185832b1b06 0x1546ba88ef0066 0x8f202bc1f91122 0x22ac31c8963059e) (w 0x14d2061c5dd11d2 0x12343b588e5135e 0x258c25883f5059e 0x8f647488ab0c8a))) (q (q (w 0x23cc4ef80c31a1e 0x215c2ee85ed0bde 0x224402a8d7511de 0x30e02b883703f2) (w 0xed641b84cb0c81 0x10b65b184090d95 0x13fc30483f50df5 0x12c431e842d11ca)) (q (w 0x10b630b88e91156 0x20dc2168a950361 0xc2c1a686c31356 0x35d44778055076a) (w 0x171453281f91122 0x20240618d8b00aa 0x30e02b81f900aa 0x34840d8c74b0601)))))) (q (q (q (q (q (w 0x66413d832b0e52 0x7e401980550186 0x6c4181405780ae 0x23cc4ef823c8187) (w 0x31e42ee85ef106e 0xcbc2c78b411322 0x35d4477885700ae 0x7e4448803300aa)) (q (w 0x17142d38a4480af 0x32f419241b180aa 0x7e601981b100ba 0x15d46bc860103a5) (w 0x215c11885b717fe 0x35d4477805700aa 0x355c47681ef03f2 0xcc19681b100ba))) (q (q (w 0x7e4126856a83f3 0x1746ab88ed03de 0x35d447780330362 0x8f65468c2683f3) (w 0x8c40f786090abd 0x154020805d1322 0xcc6ba88ef00ae 0x23ac0a08cbd064b)) (q (w 0xc946ba88ef0aae 0xc020a0c0550c02 0x1746c1827b060a 0x1540fc81410082) (w 0x1060198d7511de 0x1320a0c60900a9 0x74c542404d8246 0x13447184bf0c6a)))) (q (q (q (w 0x35e40f78bb30c02 0x1afc6ab874911da 0xc2c194834f0f6e 0x8dc02b88f510ae) (w 0x1540198d8304f6 0x94444882530ed6 0xc02026cd7511de 0x9ec0a0804d0f66)) (q (w 0x1546ba88ef1b06 0x6c441b404d8066 0x12b4118404d809a 0x15c0208a9100ab) (w 0x20dc0268d7511de 0x27fa019c0330362 0x13244d3404185c2 0x21ac434885b13c6))) (q (q (w 0x1d6a026c7ad10ce 0x1b4a02bc17302be 0x213a0a0c46508d2 0x216c11b8251134a) (w 0x12c426b830b090e 0x218c2c18a950c82 0x16a42d088651056 0x6c6429885f0b36)) (q (w 0x25f45d9802b0121 0x135c5c2885883a7 0x2e2435e886b0dca 0xa543d683110e86) (w 0x21a40af8153109e 0x18841038b7e83f3 0xa545e0895705a6 0x1e143fa885d109e))))) (q (q (q (q (w 0x257c38486c510d2 0x2a22169c4fd0e06 0x94411882e18ade 0x166c43282d302b6) (w 0x1b9422d8855070a 0x7e442d84fd0dfe 0x183c4338bc90066 0xf6c25886090c06)) (q (w 0x169443042d38a56 0x2fdc3048a6c860b 0x14642a3432583da 0x27945c2432d8c12) (w 0xeaa1dac46d0a02 0x180c2a385bb197a 0xf6e07f8ac68757 0x7042a1853d086d))) (q (q (w 0x10b642a82351566 0x180c0ac82950e85 0x1ac42d286bd10c2 0x3fc21681e105ea) (w 0x2c42a884d0622 0x10b642c815f109e 0x52c232c1d3086d 0x2154429842d0926)) (q (w 0xb4c182442d8016 0x31ac05781d3109a 0x2f5c54b84af0296 0x2c216811d0c9a) (w 0x10da169c85510a6 0x13c11a85431506 0x21545e9860f1362 0x1192027c2d30fee)))) (q (q (q (w 0xb4e001885510a6 0x2f9c0fc8b4d10d5 0x21a45e4829506ba 0x1824301824d10ce) (w 0x16942cd886110ca 0x5643c2885510be 0x3024360895f0066 0x8dc169884d14d2)) (q (w 0xac644884f046a 0x52c0af80af01b6 0x10da015c04f0006 0x2d3466240db92fa) (w 0x2abc2cd88650b06 0x9b411a41f989ae 0xb4e0dc830484db 0x10dc0fc886b04da))) (q (q (w 0xc42a884d025a 0xac077804f000a 0xae0af884f0f5a 0xac06d82d310a9) (w 0xae3d68855009e 0xaa027c6090609 0xff45d2402b82a6 0x2e144f285010d46)) (q (w 0x12e41f7846081b7 0x105c0a8812d8f5a 0x12c4535864283f3 0x21ac1db85dd0932) (w 0x2cc5f385e115c2 0x1fd442e8785052a 0x2ce4278869082e 0x7e4059814d0259))))))) (q (q (q (q (q (q (w 0x21841c2838b0c06 0x1bc44af84e7170e 0x1bfc38186c50dca 0x2ce06d84170e12) (w 0x140427e83fd1779 0x257418240b38166 0x216c42a80b301b7 0x36c42a40b38056)) (q (w 0x6c402640db8056 0x264254813d0bfe 0x11fc5d9830b0e2a 0x1684431802b0246) (w 0x27fc427412d90aa 0x25ac18583130582 0x21a42e28d050d72 0x9444df884e827b))) (q (q (w 0x2fbc3d68825046e 0x12c409e886b0b6a 0x1d24429885f0952 0x2dea09ec5010e02) (w 0x218c372813d0822 0x21342cd88650b42 0x16944308603025a 0x216c1fe85010dfe)) (q (w 0x216406d88550056 0x4f62e284530166 0x8dc1288c09109d 0x1eb43fb81b90466) (w 0x4f4090810f023a 0x166c432812d109a 0x1b142d288610c06 0x21541fe85010e12)))) (q (q (q (w 0x114c2e2802b10b6 0x4b606d80b310b2 0x13458085dd0361 0x21a43d685c50622) (w 0x74c049842e809b 0x4f609189f717ee 0x2f6c42782950099 0x56c0a7813d109a)) (q (w 0x36c096875f02aa 0x215442980b310b2 0x2d2422985c50056 0x13c433402b90aa) (w 0xae015804d90aa 0xcc2027c58313f9 0x328425440b38902 0x15e434e40db894e))) (q (q (w 0x105c550412d8b16 0x250425f87c0827b 0x221c166886c8363 0x7e65d9805c83a7) (w 0x9b65c681f30e35 0xbc201cc6070071 0xb4e35987490ace 0xcc60cb858f1449)) (q (w 0x2fa21c7c38f0a8d 0x9345c743b79376 0x10de4e78d1e885b 0x119605c846188b6) (w 0x15b41a9448188e2 0x17442ec87170a12 0x2b9c0fb44938c12 0x132e1f9845a895b))))) (q (q (q (q (w 0xb34273c6031291 0x159e062845c8a6b 0x24f42cc8a8f1285 0x1b5a2b5c93514fe) (w 0xd40764579811e 0x16ee1668ca6806b 0x30fa2ffc7230ae9 0x13dc257463983e6)) (q (w 0x92439e44f78956 0x9dc07c822d0c7b 0x1b842a7813e84ef 0x153e5d68890827f) (w 0x1f82326cdd51221 0xffc48846cb8df2 0x7bc2ba43ff92d2 0x1b5e37489008da7))) (q (q (w 0x1be6441859b10e5 0x1bee4a2859b11bd 0x2bda38ac46b184d 0xcb238bc1d5148e) (w 0x155c5c785470ada 0x116a38dcb710366 0x1ce623687298172 0xd623a5c6e508b9)) (q (w 0x8c467781e705ce 0xede1db8b188eb7 0x315a3afc24d1b1d 0x2b6c655476b833a) (w 0x1ede09386ee8f67 0x1eda3d9c4d70f65 0xcbc5a747b7824a 0xddc2118bee906f)))) (q (q (q (w 0x15e62bc814a90af 0x20fa448c5271bc1 0x137c3d5437b86f6 0x4fe004813e89bf) (w 0x215a049c00b0125 0x6bc56c437f86fe 0x1eae4f78c8c835f 0x28236cc1430db1)) (q (w 0x66c1e440a1862a 0x1e0d18006862b 0x2dfa1e4c17f09b9 0x67468b44dd8a3a) (w 0x12061688480907f 0x21a228c2a508a1 0x2c136408786be 0x18de294863684db))) (q (q (w 0x4fa42bc32f14b5 0x185c006413f801e 0x28616280a0801b 0x1142059c4830165) (w 0x67442b42c586e6 0x101637f840488a3 0x11621d2c3a50061 0x124c04b44839526)) (q (w 0x25e1938303159a 0x33da249c46b1895 0x18242bc32f0656 0x124c3f04061824e) (w 0x238e54c87d09157 0x1eca472c5dd1599 0x3fc3dd44238846 0xc9c4f78dac8f67)))))) (q (q (q (q (q (w 0x23d62828dc691e7 0x1cf24aec5a31175 0x3b43c7473d8ad2 0x17040ed85bc92d3) (w 0x76e04f858507b2 0x16163c382d9110d 0x1f6c467810710e5 0x273e47187ec9363)) (q (w 0x25120e9c1d31099 0x277e432889d059a 0x25120edc1db04d1 0xb3442549e58b36) (w 0x27f625b88e093ef 0x284c3d783211111 0x27f64fe88ce9427 0x12ba31ec24d0c79))) (q (q (w 0x25c2257c4ab1836 0x14dc53349718626 0x9bc4a545378a5e 0x296e17a82f70626) (w 0xeaa532cccd0b7d 0x252a1d5c5710456 0x3143f24a679a02 0x93421547e590c2)) (q (w 0x307c63d87e48857 0x115c68e845908ae 0x14041fc8d5c8fcb 0x8041e44a6d89fa) (w 0x2a1617982f10092 0x1faa267c3d5099d 0x26e455c46db8db6 0x2a061378a809373)))) (q (q (q (w 0xca546c4170f51 0x2bc4b44a938c1e 0x1af433e8b4b066e 0x113428289c9069e) (w 0x16943c749699002 0x22cc2388df71393 0x25a40ac860d052a 0x1904185832b0546)) (q (w 0x33dc6ca829f0be2 0x287c11b825304a2 0x6f41d9801105fe 0x2c8c18a86010c16) (w 0x29fc58d88b115ce 0x160c1348cd9191e 0x2804064805d0ac6 0x135c27484e509da))) (q (q (w 0x2a2c49f429f9266 0x218a17fc89b10c6 0x34dc3d74315859a 0xece282887701ea) (w 0x51a272c98b1a4d 0xc4444744e99656 0x2aec55c45058f6a 0x196c33f86b31a3e)) (q (w 0x35a442c49698d02 0x2a2e1268bb8943f 0x1ec21bdc37b15b5 0xb4416c87ad0072) (w 0x7445834a998efa 0x271412084589543 0x1a5c3f042418dca 0x137c5734aaf90b6))))) (q (q (q (q (w 0x2b1e1ce843c9577 0x9a24c4c9891765 0x364a54fc583153e 0xc8c2474ad98c1e) (w 0x25960ef8964891f 0x2e5256dc5df1819 0xc843df4b1b8772 0x274c39e4b2b9272)) (q (w 0x105c27487e08e7b 0x25544ad4b498dd2 0x1bd457a4b4b9096 0xa1a37ac7a30fde) (w 0x300a143c2bf0c1a 0x328c5b44b638006 0x260e4c187b496d3 0x2dee5d98bfd08fd))) (q (q (w 0x1ed25bfc1ef1901 0x17742494b8f8b42 0x11543a9868e972b 0x1df222acaa70d7a) (w 0x2c6a54cca9917ce 0x2c6e443893f03c6 0x24325d2c9ad1095 0xd5c677490d9b76)) (q (w 0x34542478a7e975b 0x7bc54882511866 0x2eb40208c36977b 0x15465e804199b6) (w 0x1cea5e4c62d1322 0x18ec697473b88ee 0x36e4381895f1a66 0x27fc16086090c5a)))) (q (q (q (w 0x3243168dc5175a 0x1542a48cdb1a6a 0xb9a31dcbc90c5a 0x2eb411889ff03ce) (w 0x18b466d863b09b6 0x1a0460a89128c77 0x28844fc8b390502 0x1f8442d8795122a)) (q (w 0x16846d34281843a 0x1cec3cd877d047a 0x6943a2473b9a66 0x288414080b5045a) (w 0x1cec3f0885b0f2a 0x30dc2af82a10a8a 0x152466d803905ce 0x18ec0b6815b02ce))) (q (q (w 0x1540ee83550582 0xa06525862d092a 0xa044ff8cbd1759 0xa0666d862d00aa) (w 0x10ca1aac5530191 0x6b22a9c4b1169a 0x1a4c159845b004e 0x1af434389c50dca)) (q (w 0x2c0405c8aff0bd2 0x2524433829508e2 0x207c3018611148a 0x227c190879f124a) (w 0x252c10e85a5126a 0x157e5bf87b6804f 0x27722f4cded108d 0x18ee05a8b3905a2))))))))) (q (q (q (q (q (q (q (q (w 0x1a1e522846b1291 0x301a146c3470519 0x1d72349c23317d6 0x7b40058bb3056e) (w 0xd3c44f42b78bd2 0xa0612882808e77 0x2eca3dbc2531285 0x230c3778091011e)) (q (w 0xadc423c5e9190e 0x2a0c64a897c856f 0x34bc2f48847056e 0x211e16882b2856f) (w 0x244a4eec5431921 0x1943bb816f078e 0x35143cf88dd07da 0x219c35b86831356))) (q (q (w 0x8cc0f081b705ea 0x3cc18c85e90462 0x252c3e287eb0712 0x2c44c343c7910a) (w 0xf1c2f488dd130f 0x94439d43c78fd6 0x2f0444f473b846e 0x2e645b3815b1292)) (q (w 0x9445b049f987ea 0x2f0423b889f0c42 0x257c27385e905a2 0x15f44fc84ff0e06) (w 0x1f1448984c90c6a 0x94c583894893f3 0x309c1fa8b9908ee 0x27e43a789ab09fe)))) (q (q (q (w 0x169449a81b710ce 0x23742f489430d26 0x1e7c3e289130992 0xa36166828c8d27) (w 0x1ac414686c315fd 0x24d40f086031292 0x169437f89ab0462 0x13fc11b823b047e)) (q (w 0x227c3bb8b99137e 0x166c349815702aa 0x17a449289130992 0xa3646e87c50632) (w 0x17a411d823f004d 0x11c43944027913e 0x219c349c3f3047f 0x183c308894911e2))) (q (q (w 0x169449a879f0c06 0x9c1a786bd0dca 0x227c0ac815d0eee 0x1f1418c83c702be) (w 0xa3446e894b110a 0x9e4a58885078e 0xd02146c1ef149d 0x17a40cc81971a8e)) (q (w 0xcac41b43c78272 0xe242af85e88e53 0x19405d8a188abf 0x1ddc433805b00be) (w 0x18440a3849d0c6a 0x19f4378874904a6 0x2c435e86bf1286 0x17a440f8237069e))))) (q (q (q (q (w 0x299c548889f0616 0x1fac1c4855f1206 0x17a409c80ef0ac6 0x16e1e387291296) (w 0x1bbc0dc8a7f1905 0x46c091811f046a 0x16e2f481ef00b6 0x17e1a784430ad5)) (q (w 0x181c4a1858319bd 0x8dc11981c10b32 0x17a449388bf00be 0x17e49a888501de) (w 0x2ab2058c4871529 0x33ac54a43c7894a 0x16644a144438b06 0x24d415284430abf))) (q (q (w 0xa9609c802714fe 0x227a221c55f1269 0x66419a82a500be 0x17e09c80270616) (w 0x110c65e835718d1 0x317c02f8b4f0682 0x4e401385e914fe 0x17c685864480bf)) (q (w 0x29fc2c185731506 0x281429a886680bf 0x1af449a834d054b 0x8dc17a86b10b4a) (w 0x110e2f48bc70626 0x9c0a8816716a5 0x110c44f862d05de 0x2e6c4a4444391ba)))) (q (q (q (w 0x24f464e81b70abf 0x15ae2f481e9042a 0x24d464e8a050abd 0x237469785a50b06) (w 0x35ac27f455f8bd2 0x6f40eb83f5169e 0xa9449e459998d2 0x8cc118856b0b32)) (q (w 0xdfa152c5e9069a 0x12ec478890300be 0x12c423584b91772 0x13fc28087c5169e) (w 0x1eac1fa833b066a 0x160c0de88250bf6 0x227c00a89491a5e 0x17e4d588c3054a))) (q (q (w 0x2b22152c73b0bd1 0x35fc3bb88dd00ca 0xd321bfcd2f0b06 0x244c1bf889f0abe) (w 0x1ac435e82a500be 0x252c17782f50d6e 0x6f4697405f8886 0xdfe4128cfc854b)) (q (w 0xc2c49382a51a5e 0x1b0c32e8912854b 0x219c29a83510812 0x2d3449a84b10c22) (w 0x237469785a519fa 0x227c11b892707ea 0x9341248b4f04a2 0x17dc57845358bd2)))))) (q (q (q (q (q (w 0x160c6568935157a 0x249c46e8d2f0b4a 0x9245a7855f9186 0x157a2b5c5e9049a) (w 0x227c5a78a170a6a 0xa941288249049a 0xbbc2f4805f0616 0x237202fc4431296)) (q (w 0x8c42f442a587f6 0x7bc02f88848887 0x1a1a2afc23103c2 0x322ccc52b0c06) (w 0x6f20dbc1b5036e 0xfec3db437f86fe 0x252a1fdc5e91732 0x26fc25884c9169a))) (q (q (w 0x934124889f169e 0xfec2cd894304a2 0x34bc11b85e911ba 0xcf429a856a8bef) (w 0x17a41268249169e 0x11dc53189488a6b 0x1b0c4d58501196e 0x227c29a894b12a2)) (q (w 0xfec2cd894304a2 0x1f140a6879f11ba 0x8dc27c85e90bee 0xca4086847e87f7) (w 0x25f423184a28a6b 0x252c377817b175e 0xc046568bd50536 0x227c15b89fb09f2)))) (q (q (q (w 0x1f140f78c53051a 0x2dea15bc5e90a6a 0x14d415b872900b6 0x9341248253169e) (w 0x2dbc11b85e904a2 0xfec44242b79a5e 0x14fc63442b7856e 0x212c0a8889e87f7)) (q (w 0x53c5cc44a38d8a 0x1b54478453589fe 0x12a437784110852 0x12c425b89031926) (w 0x1e7c37687090a6a 0xb4427345359a5e 0xfec4a585350946 0x250c697879f056e))) (q (q (w 0x23742d289350b36 0x128e15b85e90466 0x24d415b8a050bd1 0x17a2273c8dd0b4a) (w 0x9a29ac2b70466 0xadc251853507f6 0x24d42cd89431a5e 0x219c17788dd0b4a)) (q (w 0xadc2f486f309ce 0x3bc5db805e87f7 0x250c15b85e907f6 0x34bc17188dd0b36) (w 0x34ba171c2b70bd2 0xfee2f482b71522 0x8c44a181e100bd 0x17a407788dd0b36))))) (q (q (q (q (w 0x128e1fd8885056e 0x9c57585831511 0x17c07f81551206 0x166c4a1844303c2) (w 0x1f1415b84f911ba 0xfec44282e3029a 0x1a3215bcd2f0946 0xa941e784350d16)) (q (w 0x1404403839707d6 0x275437f845b08b2 0x249446086810cfa 0xa9652285e9043a) (w 0x2e2c2cd85bf1285 0x41c481831d11ba 0x8c4548853f110a 0x3141528b3d0466))) (q (q (w 0x1664522894910ce 0x1fac2f486030c22 0x14ac6978563056e 0x157c2f442a58712) (w 0x2374697859b1286 0x17a2152c2a501de 0xadc3f582a5130e 0x16dc2a342a591ba)) (q (w 0xb8e2958a44856f 0x56415880b90f3d 0x1a5c35e87eb138a 0x99c44f82cd06a2) (w 0xc0411b825101de 0xa944898a9108fe 0x8b21fdc5e903de 0x2f345a7863d13ba)))) (q (q (q (w 0xfec6f7805b1766 0x1844216894910ce 0x17a449381ef0c06 0x290202dcb6f05c6) (w 0x6941598d43015e 0x9c64c8b4c87f7 0x244c461892702a6 0xfec11a442d854a)) (q (w 0xd3435e89c505c6 0x219c3018949059a 0xfee2f4889f0616 0x150c6578a830a79) (w 0x2cf43f582350372 0xb8c46183fb01de 0xb341a686bd0cfa 0x219c2f486031292))) (q (q (w 0xd02171c89f0616 0xa944898153085a 0x1dda0f4c5e903d2 0x23743e2806502d2) (w 0x244c0f487eb01e6 0xb8c0f0805f054a 0x184402d888516de 0xa940b5891280bf)) (q (w 0x2ee45a741e980be 0x17c128805b0686 0xb8e0f48b6f0bd2 0xb8a1a1c335004d) (w 0x17c0f483431562 0x9a02fc05b0bd2 0x16c5b7892706fe 0x141c31b41e980be))))))) (q (q (q (q (q (q (w 0x2d343928ae7195a 0x230c49380270c06 0x7a41268b4f00b6 0x244c5b7805f1326) (w 0x1faa013c5e9054a 0x5a43bb81531412 0x34bc1528913004e 0x1b9426540278712)) (q (w 0x17e07f87b080b7 0xf820f4c16b0ef9 0xe41288d8d198e 0xb8e2d18782854b) (w 0x183c1a1c9c90f31 0xfee643805c8713 0x9bc357865f00b1 0x12cc25a89ea885b))) (q (q (w 0x303c10f82f0886b 0xb8c3cd421f84de 0xbb43af8b8285c7 0x34441f1444388a2) (w 0x23cc2f8809688a3 0x27bc38b81d505fa 0x239c1188233064e 0x31f217ec32706b2)) (q (w 0x91c479848f0be2 0xc9c17e82510496 0xda41b28c84848f 0x2a0c6858c8485fb) (w 0x123e566832708fe 0x7bc1808c0115c5 0x2dfc0c444a3864e 0xbf42478a7f0946)))) (q (q (q (w 0xf8c0f7830117aa 0x6261288247064e 0x62414682510a65 0x1c720c4c24b11e6) (w 0x57c6a68aed0026 0xa36566832713de 0x37940138b490cb1 0xcc05b8177071a)) (q (w 0x46c52c448f9962 0x4ec14685d3091e 0xa840778acd0962 0x7b422183d3148e) (w 0x7bc228862d1346 0xd6401c821b1612 0x185419382470312 0x91c01c81890436))) (q (q (w 0x6240f3876a8313 0x28ba0c4c039048e 0x1dac0f58189070e 0x17b4663421b8072) (w 0xc9c01c89950422 0xa360c48a2e848f 0x2ad40378263198d 0x1be0cb83270072)) (q (w 0x4ec1468d090259 0x2b94180817300de 0x86c0c48327048e 0x5451b8b4480df) (w 0x1be01c817100de 0x1ba096c5d50c81 0x1a5c3f6406f82be 0x4ee557849310d2))))) (q (q (q (q (w 0x2ec44ba869715dd 0x4ec23584b112d6 0x124c519413b955e 0x7ac10a8ab50962) (w 0xcc09d82670602 0x55c0378189064e 0xe417482c102da 0x12c42498aa88277)) (q (w 0x3bc1558215156a 0x17403780330276 0xb040b681570312 0x2d04517406f8072) (w 0xc9c03785dd0d3a 0x1741748d410312 0x1be0b681570312 0x4b664d82190259))) (q (q (w 0x86c193806f13ea 0x91c096830080df 0x4b6193821b00de 0x65c0ce860105d9) (w 0xe410d806f025a 0x62400a8b3480df 0x17c413d8096825b 0x1e7405c8864812f)) (q (w 0x86e25888e48277 0x2152123c1891881 0x313c25742638072 0x16a4131428d8246) (w 0x98e0c480391056 0x1bac22d83830659 0x30c13382b10d5a 0x175422842a19772)))) (q (q (q (w 0x2c52174c0c307c6 0x99c18180ef167a 0x1bb434286af0562 0x15b42a3838308b6) (w 0xba43048b091a92 0xb040ea81dd0542 0x174193825906b2 0x62452e42598072)) (q (w 0xcb612086fe85d3 0xba412f883f06b1 0x32c405b825911e6 0xc9c019817302b6) (w 0xe4096806f0312 0x1ba212cc263048e 0x1f7c10dca8d0436 0xf8e3bf850f0fc2))) (q (q (w 0x177403187730a11 0x289c3b68a8d0b46 0x1741de83e31b42 0x1bc0c4803302ee) (w 0x16b412c82630072 0x18e013812d1962 0x5de3e3821b0f71 0x177412084051599)) (q (w 0x12c467888fe8437 0xb4410d8c4b0b46 0x1a8c41c86a3120a 0x1e4a0bbc15102ee) (w 0x5440bb877d0d46 0x3bc5bc8cf082ef 0xac413383030186 0x1b9c20b86af1416)))))) (q (q (q (q (q (w 0x2a1c67388f70dda 0x624193803302ee 0x32c4131803900de 0x25c0318027025a) (w 0x14c2b785088187 0x2c0c637828d053a 0xc9c04b80630186 0xa82029c06f0312)) (q (w 0x155c1ac82c103aa 0xcc02988f304b6 0xe40378189064e 0x4b4658824704c6) (w 0x96c5dc8dc880a7 0x3bc61e879280c7 0x12c414e83031606 0x9c1718cf1195a))) (q (q (w 0x1e0c03188f3012e 0x14c05b80b90f2a 0x62419380331962 0x91c01c812d00de) (w 0x9645b5405384c6 0x624029815f00ba 0x1e5405c8ce680a7 0x4ec4bf86d680c7)) (q (w 0x14c174406f9222 0x13f4310891480a7 0x151c4af86ff0a92 0xe0c340867d034a) (w 0x25e58b8b3d0e8a 0x6240ab816d1859 0x1824013405380a6 0x4b62948d668187)))) (q (q (q (w 0x17020bbc0b50711 0x135c25441898f56 0x86e4b4814683ab 0x1c82123c4d71385) (w 0x5dc5824259881a 0x96e2e8802682ef 0x1f1a131c4130c7d 0x1804013428d81e6)) (q (w 0xb8e2f389368543 0x1bfa174ca8308fd 0x365202dc0c500b6 0xc4c17943278c22) (w 0x4641e14389820e 0x2cac64282e9013e 0x4b413d8cad14fe 0xc0423f824d0c7a))) (q (q (w 0x246c18589911522 0x2a44498409f83de 0x16a402e85a10b4a 0xba411b834e85d3) (w 0x24cc2d4805d013e 0x1b0c2d085a51262 0x9bc1618a84813f 0x181c00842e98396)) (q (w 0x16a402e81b5001a 0x2dd41298336877b 0xef42d4805d1266 0x280c01343bd9bfa) (w 0x10163018a0087c7 0x104e5528db51895 0x34fc6568b331699 0x369c3c782d10826))))) (q (q (q (q (w 0x57c2d4885511a2 0x37641ab815102ae 0xe410e8b6b1b36 0x32a43f64413880a) (w 0x104e6de84128887 0x9a228c60d004d 0x9ec013448f8c16 0x128e289802684f7)) (q (w 0x1462259c5c50bf9 0x175c01344cb8b8a 0x14262ec802689cf 0x9a142c5c50509) (w 0x171430a45138bde 0xa0e2e282828a33 0x29fa29ac5c51545 0x2d74013453d8b8a))) (q (q (w 0x12ee2e284ba8abf 0x21222b5cb57004d 0x1714421456d8b8a 0x13ae2e284ea8b33) (w 0x2fda26ac5c509a9 0x171467a45d18b8a 0x175e2e2892e8bab 0x34322eccc79004d)) (q (w 0x17145c145e78b8a 0x17b62e28d128bd3 0x37922f7c5c51079 0x17141c345f18b8a) (w 0x3f62e280fc870f 0x9a26fc5c509bd 0x171455245f795f2 0x17f62e287248bf7)))) (q (q (q (w 0x10ba13fc27f004d 0x17142ed442f8b8a 0x18062e28b088bb7 0x2fca304c5c51931) (w 0x1714136460b8b8a 0x18362e2875c84db 0x296a257c5c5095d 0x262401346158b8a)) (q (w 0x1a2e2e28aba8d0f 0x9a031c5c500c5 0x1714209402784c6 0x104e5df876284c7) (w 0xda2e2c8fb1105 0x320c06440378922 0x48c001860f0a2e 0xa0428a44919746))) (q (q (w 0x1684402468d8cb2 0x48c641847c8d3b 0x47c24886d78316 0x124434e46ef8236) (w 0xbf430686868d3b 0x124434e870d03de 0x107a343c2a90dde 0x35c343441f859a)) (q (w 0xd5429946878dde 0x35dc2fd861c86ab 0x184c3fb469d911e 0x1bbc248868701ae) (w 0x37419289fa8923 0x1cd206ec6ef0922 0xc5f243259676 0xff411b89be8923)))))))) (q (q (q (q (q (q (q (w 0x1af44e28d1e8d0f 0x3302379cd2d0ddf 0x68432286430b1a 0x23dc23589048b1b) (w 0x12fc5c781b08e2f 0x4f609e8af48363 0x166238ec57d0c61 0xa52220c4a70882)) (q (w 0x18c22ccc15f02b2 0x133e2ef86b9099e 0x16a4390c02b00b9 0x1622394c8550e4b) (w 0x104a2c4c6590972 0x124c5a8883507fa 0x279c4b1441388d6 0x16f42a48413112a))) (q (q (w 0x124c1668ad68827 0xcc6ec8c1300ba 0x17432085dd091e 0x95c12a8249042e) (w 0x12c42c782a9074e 0x1cee0cf89e109ae 0x1cec00980c3027d 0x1d7606183308e77)) (q (w 0x19143b1c2170661 0x34ca3b5c58f0e76 0x17dc0198d35193e 0xb3c2468bf90a92) (w 0xe9c36485bf07ea 0x17744e1876b07c6 0x191457d82170426 0x15ac0cf82a90e76)))) (q (q (q (w 0x4fa2b5c2a10b1e 0x7da09fc0130c06 0x92440a805d0b52 0x27842ac83a70b7a) (w 0x4fe2c7819f027e 0x84c29e8a8f0191 0x163c09f86450e66 0x1d8c2ea413f8ad6)) (q (w 0xd2a0fbc56b027e 0x1740f182cd043e 0x197c17886af0d8a 0x2ac42ea41e384de) (w 0x187210fc56b027e 0x121c1668afb0bba 0x1a244ae8741127e 0x67c10f805d03c6))) (q (q (w 0x16fc2a4832f0616 0x4fc2ea82170b1e 0x15ac1c384070ad6 0x4fc2ea832f1a5a) (w 0x14e42ba41e38ad6 0x84c0fb85bf03c6 0x15ac09f85d5042e 0xcfc2ea413f8b1e)) (q (w 0x67419785e683c7 0x87e2d088a683ef 0x22da1d3c2170eb9 0x180c06444878b4a) (w 0x2a7c06445599642 0xcfc2c785d90a7a 0x15662ac813f0c06 0x78a2b5cc5b1a55))))) (q (q (q (q (w 0x15642b541e38ab2 0x15ae0f180c28ab3 0x15622fbc24900b9 0xf8c50045598ad6) (w 0xdfc124835d00ba 0x67c0cb819d0ab2 0x78e2c7833f03c6 0xdc42e0850709e5)) (q (w 0x5c44178188867f 0x112c19f8cd505da 0x65c0ce86450c82 0xce412a80150b1e) (w 0x21d43e687d28313 0xcc3d7887710f2 0xaa40c441978552 0x3b20c4c1e3027e))) (q (q (w 0x1884699425592ca 0xc4401f42ed8e82 0x226c44080ff0e86 0x1a2219cc8ff0f82) (w 0x264402e433f8492 0x21fc62e883307c7 0x324452582de8ab3 0x15642d3805d0492)) (q (w 0x324406445598a7a 0xd522b5c5a700ba 0x6ac49b85bf0ac6 0xb0c16482cd046e) (w 0x1cb435e8743069e 0xc4455c86b50d62 0x1efc44c88131232 0x7fc316856b1be2)))) (q (q (q (w 0x4fc0c481e30b1e 0x6ae2ac826f0a7a 0x21e202fc05f1125 0x18fc2588d4d09fe) (w 0x257c4d5861d0bba 0x21b41a686c10d86 0x152444381d310e2 0x1ecc47b41ff8b7e)) (q (w 0x1ac44d58ab909fe 0x8221aac6bd0d86 0x224c3d884ff01fe 0x8261aa834d19c6) (w 0xb341aac0ff1209 0x197c55c805f0816 0x8244f384ff0e12 0x168464742098552))) (q (q (w 0x12c41048d4d141e 0x85c36483f503fe 0x180c0fb85d50616 0x6240d5813f03c6) (w 0x7de154819f0b1e 0x223c0ffcb5b0c39 0x172104c83511be 0x84c10485a9105a)) (q (w 0xc2c10b85bf0a92 0x6240d586030baa 0x2bec2ee82a90b1e 0xb340ff41ab83ee) (w 0x7fe1aa87c683ef 0x6ac3ae435583ee 0x2c6a2acc1ab0542 0xbbc1048c730826)))))) (q (q (q (q (q (w 0x95c2de854900ba 0x19ec25881890492 0x17641ef848f0066 0x190422584f30356) (w 0x156410b8645027e 0x95e15481e30b1e 0x152412b835500bd 0x6ac2ec81890b7a)) (q (w 0x190422584f307be 0x85c32281e3027e 0x7da12bc58f0ab2 0x1914443821716c2) (w 0x2d82177c58f1762 0x221c44081f7067e 0x1a240fb893e867f 0xf7c4c885bd0a92))) (q (q (w 0xcbc320844b09e6 0x78c09f858f067e 0x32b219fc25705de 0x19ec2798513074e) (w 0x78c09f82ef067e 0x1f72177c2570356 0x190422584f30cf6 0x21b419786451322)) (q (w 0x78c09f858f05de 0x6ac15082570312 0x17741d38b4084af 0x6ac15081ab04ae) (w 0x95e0d580c3053e 0x163c12b83a70c89 0xa7a12bc1ab0542 0xbbe458848d157a)))) (q (q (q (w 0x4c64780c30115 0x163c0d58009001e 0x1914320844b05de 0x163c12b830b033e) (w 0x6243448a608117 0xf7c2e082490cf6 0x22c320844b09e6 0x17640f18645027e)) (q (w 0x6ac2c782570616 0x1a24249893e8313 0xaa424780331466 0x170412481890962) (w 0x22c279867b07be 0x19042ec85dd0896 0x6ac12b830b0c8a 0x22e2c7813f03c6))) (q (q (w 0xaba0c4c25106fd 0x13420d5c2b11aca 0x21746ad8d030e32 0x1a0f1c86910a2) (w 0xa641414249997a 0x12e452804a84af 0x1d843c385df0a05 0x22243d7887310f2)) (q (w 0x177c3d442ef910e 0x25342408888865f 0x2a3219fc86b0f46 0x16a446788df0bf6) (w 0x21e405c8d1e86ab 0x9bc02c43a790b6 0xf7e23583e680b3 0x1cba209c11f0ba1))))) (q (q (q (q (w 0x2d1c3e1444b8cba 0x11ac69944d19106 0x166c37e44f39a6a 0x32cc4684503900a) (w 0xfd458383fe8a27 0x26ac27e80628ab3 0x10cc48a40638dd6 0x15ae08d85788867)) (q (w 0x11f42b5832b09c9 0x2f3467d458f8826 0x1b4c0c285270236 0x150c2c781ef05fa) (w 0x184420981b30372 0x13922eac97d0b1f 0x11f22ecc533049a 0x1976195830304f2))) (q (q (w 0x176233dc11b08f9 0x163c11985d50656 0x17b412680068d93 0xb415b45ed93de) (w 0xc0c14e865d0c82 0xe3a016c4cb0296 0x12c4322858d0b6e 0x1af420b86f10936)) (q (w 0x2416683510cb2 0x3bc091867b080e 0x8dc2658053005a 0x104c36485ed0a66) (w 0x180c01585d50466 0x34cc30880330b1e 0xae02e86030baa 0xb64fd81571831)))) (q (q (q (w 0x33dc6198db10b29 0x94412583231a4e 0x15ac64083cc8497 0xa7629981ef05fa) (w 0xa7215bc67b0295 0xb401582510496 0x2a44299424b8072 0x384049868c853b)) (q (w 0xadc14e804102be 0x8cc54881b30372 0xe4016802b0496 0x1060d88514805b) (w 0x1a7430e83b90629 0x1d34378895f0932 0x152402086b90e8e 0x19646c685df082e))) (q (q (w 0xc2c20385330a2a 0xbec5d08c6b1a66 0x2a4411881b9056e 0x38619482331446) (w 0x2dec640811b0309 0x101c0f7897d171a 0x320436b41b1911a 0x92e08d811f05f6)) (q (w 0x19640308093085d 0x1afc3a486b90082 0x2ecc6998515069e 0xa6407082370362) (w 0x92c0a5830b0652 0x2da43cb40618066 0x31142eb8ce5000e 0x6cc2ec82328127))))))) (q (q (w 0x53404980e19a8e 0xc2c030834502a6 0x149c369898a80c3 0x3846938cf7000e) (w 0x105c58186588127 0x3862e585c904ce 0x1a7430f839f09b9 0x1d4c36287370696)) (w 0x15fc2b280e10e62 0x177c29985ad080e 0x20d44018d330a2a 0x1b18b42)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682832433320),(6,1035928528602734689),(8,16644882552),(10,139104932995265),(18,1117019163707097185),(19,9335115480016474161266),(21,626467483240533895180473753646),(22,4685766515117920677603400385191982),(23,14564114486),(25,14362787926),(26,65289410679054060817121415),(27,75263048690874751508447377),(28,1581239),(30,9150621011629736468569),(31,11843327642267988451354),(32,1135035759427559515),(37,19109802627395240610011181250073182242),(38,12214747190),(39,9335137998013403193519),(40,121510666264731),(41,139102583791803),(42,76171219020335034714685615),(43,1013416031244902454),(44,6369444191570174390306302847287351),(45,13023797680640209903647),(46,1425454),(47,8043645193032022056987),(48,2810231493508643376159987187997271149323214963),(49,71284395073523871926744963256978956343),(51,96768432398353),(55,39881383673095563170576202846341627991),(60,2535548817783202240660741470543901),(61,86448526675474818955157523),(66,282270278373146871828672757766),(67,2028471242300489109506482273075206),(68,916177787583101432530488442964),(69,139104395567159),(72,873796744135131270),(73,1040434330340810924),(75,2765606863080066585173327414180370484304232470),(78,1035945574924869696),(79,1927667096901771329),(80,126034796605192810220724249),(81,11437526291494759424041),(82,117570471175457090184601610),(85,15705358442),(86,547234786332095277797200773256),(88,5132053817309495511269981197672624),(89,626468692572330524061378207938),(91,963870386419859479),(94,5132063720829625326867595944067266),(97,1892466),(100,1917158),(101,118477903405421912725274630),(103,87421510426759),(104,15436824666),(107,118208171557011),(109,66499000698567076326113426),(110,118210050777247),(112,7505070966115916935136394494099543),(115,1139543212648267893),(124,1085468127255675049),(126,626472622171607639805522198643),(132,1825580289944514897476308764278790),(139,626466576730713201534865498259),(148,837756402579759239),(149,981871590655615111),(150,134702188298408),(153,262474119626695491017844785186),(154,309521584070576447957808668701),(157,8855256894083166822423),(158,36574249204354882658844697),(159,1139543211574140983),(160,123314123386405015691821122),(187,83566574952471),(194,873790146729820294),(195,873792345753075846),(196,76473450479740093015228591),(197,124804368777350),(200,549957784193497929607120731413282958934050),(201,873793445264703622),(202,873797843311214726),(203,4543799557759496850596632258363447),(209,107214464712872),(211,19647258443769736931442730),(212,8276139231400080858977336694308914),(213,767611684168065468537604784168),(214,10847144907794660253702),(215,9150670557827942711496),(216,1544941102201320271381084073742753237992991706464154779700),(219,824254950284402785),(221,819750800968704134),(222,1139543212648169648),(223,842273747041992855),(224,1035927981128999046),(231,4612208489316651565116),(232,132504104607790),(233,9150449853955188408377),(234,1139534415481421978),(237,76473450479740095230066868),(241,4192877687674215211631825992392432482469347382),(242,10994736874783114616842),(244,1013416029231218712),(250,76473450479738993033724076),(251,4464634540573453680695),(252,1058448728715903022),(253,1053944578930204810),(254,1053944579064422538),(255,9150566931048664883227),(257,123709823778905),(260,74960485185550224135405628),(262,1414190210337841178),(269,477898052143236709364611104790),(271,1597547),(272,401447),(279,8597223194668955984042),(286,37783396443450692887576605),(287,12618117929805699014681),(288,1022573837773095336522956595222),(290,2271877479334687806636249575604240),(291,139103322202307),(292,1049464069583921324),(298,576945347090337350419834077318),(299,851282596369686643),(300,1085495068646187153),(301,16443531378),(302,8892168412026620747834),(305,869294245764030511),(308,9335137998015014060236),(310,71031291804385585078034547),(313,11289920813158069854226),(314,11289920815357093109778),(315,596756014607177867081553363110),(317,102816485367922),(318,1035926881885814891),(319,842273747041992818),(320,596757829361011390874142089307),(321,837769598330101875),(322,819754100241612915),(323,56221839838157080735432850),(324,14362820694),(326,9150287688076464742427),(328,36573585126071831024336951),(329,1819518574713471015),(330,1116998272919207993),(335,139103657795805),(336,2039922),(338,623996742093032378955101233304),(339,9298023790046486437952),(341,1139516821147566234),(342,129206173704365),(348,4612208495362153349176),(349,13909362977973501091862),(350,10469826588),(354,544759813944144032382082695302),(355,123617129618052973334986786),(359,8892357580805304238225),(361,126035128903319903525101618),(365,15436316700),(367,128658297012282),(368,596758131592515842923497349264),(369,136355147202680),(370,128658296930470),(371,75264044855604722401665196),(372,427413762655321143917864083924467887513646),(373,1116998273120780461),(374,15939103901042480971832),(375,41875712459459914017266282041876889655),(382,129205704024239),(383,96723216208178772049739824),(386,126456051654710),(398,66196141802114400809312278),(402,37782326473739374294351901),(403,12886401088),(406,874021033058849703535061688342),(407,37783396492984790827851801),(408,9335169526511208628397),(409,684613669787197518),(411,126453501517855),(412,4746623647146921537925904060579895),(415,5111781294601472406989464989786182),(417,15436283928),(420,1085497268072161425),(425,1139516821147631786),(426,623996741243946143484949684249),(430,1026919682966642856),(437,8670987639222433071242),(438,14794739153262386675778),(445,596758131887771846591286796482),(447,9335137998015148032176),(451,1139543209829310579),(452,94905288935630121780789279),(454,1085494517279621265),(455,8560329705973458714759),(456,126458200129735),(457,117661167575174),(465,132506990485703),(466,8006792242784579420295),(467,6288101630491383426676629151612953),(469,581901641641864836435907305643),(470,16913318012),(473,8043618172539943247899),(474,34760196392146288641253398),(475,4611951758295274070038),(477,1292566082363932698),(478,1035951071879094303),(479,1085496717511073962),(481,119860459298954),(482,128656552321162),(483,9335115471219240378523),(484,262473513392659557448776220682),(488,16108044518),(489,1085473625216540847),(492,1062978719844090065),(493,12765583798203610259485),(495,37783396492990288990232655),(496,9298244509318241452204),(497,132503701921838),(498,127004197142558),(499,37783175050993312446734415),(500,1585320401323024459),(504,436899747497369626),(509,1058448726903808046),(511,131956428898385),(512,1441218405574606903),(513,131954280882240),(514,2039855),(515,15705047104),(517,9150404801458388541468),(526,7505328435577908255056601729613842),(527,37783396492987538466070557),(528,846853145309220565352855535686),(529,5132046385739881909824718265483458),(531,8855279415932480438384),(533,1121528812326477993),(534,1072109273214080734491128037431),(535,70730241085215083955568755),(536,1085496717980950733),(537,9298276029017134923869),(538,117269494288334069109948482),(539,12654984380961251581974),(542,16617236399593237087901235419493253126),(544,8117553800061971415155),(545,9150296712870456139806),(547,16108044367),(548,7084369463005371957271),(549,203965917266000),(550,15436333086),(552,1499250),(554,436943330768375441550184389349291197915186),(559,132502560841774),(560,284752808613717738307371589654),(562,284752808613717738307371589657),(563,122408203798455938494070850),(573,105563720646720),(574,128652659474566),(575,1058449279075868826),(576,36574249186331140179812377),(577,5131994359914411246737367526473750),(578,9187505488733100589209),(579,15436636239),(580,8412710713539151020189),(581,86446313656174570914635807),(582,8892357587952331268290),(583,1761394),(584,1058472368484507787),(585,4464634536726975143992),(591,1292583126337929242),(593,129208120270962),(598,626472924403062544563535626318),(599,8080637785666051260531),(601,1117027411990839411),(605,9335169523761758765171),(609,123314123386407213708361757),(611,16617317571321613030285861654378921990),(613,15705333875),(615,4237311749011185027091816076414821594164592668),(616,594267439663483219696270639186),(618,8670983144970533838963),(621,9298280541963685331113),(622,277330306866150144393750085666),(623,9335169526510470668403),(624,4612172460518827057181),(626,128654941454504),(627,134705409581170),(628,3394610782210705539094),(629,76473450479734596463829107),(631,9335079443521531822237),(633,1117021365481447511),(634,623989789920938291659305222299),(635,76170591763467142023053466),(641,131951194357894),(642,864776895597092923),(644,15235178610),(647,9335137963375833579550),(648,194620672491619),(649,1008923974476439630),(650,16913350780),(651,1859799),(652,1117019165787865203),(665,1966314),(666,5132063718713931283487212807733363),(667,4464575984432851640345),(669,1585335794821455960),(670,15436898419),(672,819754099772031030),(674,127005405601927),(677,13651113095329869389874),(678,2454431560583041301546289728946210),(679,846816881224440323224990384150),(680,13282160193960348811304),(681,614091105937131996633853861981),(684,9187519003378393940049),(685,11806974655902626881592),(686,581900129672843494267743715462),(687,1139540463198052466),(688,1117024664621220008),(691,12617964804669589348383),(692,139102986346675),(693,103366643671187),(694,70730278001254219290083443),(700,846779544954421395),(704,13429734148749316948012),(706,9150422813657874776121),(707,76473450479738993235148974),(708,1053962170041901149),(710,76473450412170705508991157),(712,1116958684795772945),(713,1135037413930401964),(714,15705350223),(715,1876081),(716,1117016414861123641),(718,1080944184179867695),(725,14905473672996545216558),(728,4464621025927824416824),(729,106394770402078996147478615),(730,1139531116342124698),(733,48060446713487482973331513),(738,8855301948774091194429),(742,76169411027718040785748122),(744,6899902034917157068915),(745,1917123),(747,76171477031524700146016371),(749,626468390340871114055342456947),(752,13872496542212319518776),(754,136347495292959),(755,9335169523759611019379),(756,626472622134709627167352127603),(757,10884029392041627942946),(759,7626810007715084128178995918143544),(760,5132063720829219372387287820574835),(761,626472924218563573681246240962),(763,132503030833198),(764,9298244509318174744777),(765,1135043453391888462),(766,9335169526510873321587),(767,136905037275306),(768,6936818046562150465651),(772,626470506330030859575153410163),(773,1103481976277581939),(774,6899902032168378056819),(778,777502511240898437642916806682),(785,96768767647783),(786,2398346975798534291481),(788,123154966773791),(795,626471715477224913887389417666),(796,1058449279075737739),(797,4464359791307088150553),(798,8892357563211104788655),(804,188022327369750),(805,14351864145614343323654),(806,8855446079355061403737),(807,14499438098204019736582),(808,14647012050793696149510),(809,11812519982),(810,14942159955973048975366),(811,15089733908562725388294),(812,15705260122),(813,3449143),(815,3547451),(816,1860050425496748082),(817,128652524994591),(818,193138595101796551330933850118),(821,113643491624268673533354039),(822,121510666264714),(824,3514649),(825,3547417),(826,1441187618577784849),(827,3416349),(828,3514653),(830,3383583),(833,3514655),(834,3547423),(835,438260093752707001742983929873),(836,1425515),(837,5132063720829809794312181934211187),(839,13651153631026661179442),(840,3186983),(841,12618117929806302994457),(843,3209985700644520189978),(847,3186995),(849,34760196392146838866862102),(850,2990435),(851,2892087),(853,76473450416684750496833712),(855,3547447),(856,3383611),(857,3416379),(860,14020088512500852293692),(861,711649014735487006),(866,3547457),(867,869294794177167376),(869,9298167939323516395550),(870,1134992873239355453),(871,11677589535),(872,14942313105852063088706),(873,1062978719843836079),(874,12618009843415447429145),(876,10552519497138366046230),(877,10604134430),(878,3187027),(880,1035908187906162790),(882,3383639),(884,34760196396652087829258262),(885,3514711),(887,11843327641718031310870),(888,3383643),(889,97024930938033243708383254),(890,708177872841491411419981119575),(891,3514715),(892,16107651130),(893,16644964472),(894,1080944184179867760),(898,16107913306),(899,702641815480746012),(901,1116972981198831736),(902,1053922586415644778),(905,138554572243023),(906,12987070844371909402653),(907,9150593986729276547159),(909,72846303919362302492926121),(910,1711498158918238268),(911,14905473674646081077292),(912,100066228879406),(913,2040035),(914,100066229084214),(915,102815948292142),(916,12215115830),(917,3416435),(918,3449203),(922,11585118278274758623261),(924,12618009843414642122777),(926,1139531664017686696),(929,1441187618846343197),(930,2066283055127776673814),(932,3416445),(933,1860034480363323414),(937,3383667),(938,5608458783280471924752),(939,702640713217220636),(941,75264044855605821913292968),(943,132506654728361),(947,1425487),(957,1134993977180651599),(960,810742502202212376),(968,1085494517279613073),(980,4464634531228745654297),(990,810742502202245148),(999,10603585566),(1009,1139541013624504350),(1010,103371643899066700337438802),(1016,1139543212648243401),(1017,1035907085978165279),(1019,819735405792378934),(1021,837749804301860922),(1023,864771402066083904),(1024,15436562490),(1026,80273610948686),(1027,1585333595798208599),(1028,963869287847886934),(1030,981864992377716826),(1032,1008886590141939808),(1036,9298244509318241714379),(1038,9335151511563212128460),(1040,1085494517749383337),(1042,1139543212648112304),(1044,1135006073687965820),(1049,15705358383),(1050,1116998272918601785),(1053,7084401006900166336668),(1056,626472622171607642005485142204),(1058,1085497267132694729),(1059,11437526291493953937430),(1061,1441220604597854264),(1067,1139535512979595432),(1096,130304208887976),(1109,554644894634359674985068822558),(1112,9335079445721964413122),(1113,72846488431799447537066040),(1125,1134987379708313724),(1137,7084369466306188484638),(1145,9334921798841533825192),(1146,8043618171432042995739),(1149,8855301932278463569979),(1158,8486511163792654278743),(1177,1966310),(1191,1966263),(1192,1441220604597854256),(1193,16108011694),(1194,2629919),(1195,11807033199947460124720),(1196,9150666047626010296409),(1197,1288079525166702614),(1199,3449209),(1200,3088705),(1201,72846488431799449416114232),(1203,3579064711049407315990),(1205,4464634536726706651192),(1206,2892063),(1207,3088695),(1208,4612172457769041354800),(1209,2892091),(1211,1121523865061097589),(1212,4464634531777360625712),(1213,15839617219),(1214,129205167055014),(1215,8855419025868775497821),(1216,10551947485560669921311),(1217,16107405340),(1218,1585329197751664657),(1222,11437526296992653131814),(1223,11806479192865622130736),(1224,132503701938349),(1226,139104596893867),(1227,2629947),(1228,1445688469694595114),(1229,4611978784842518511658),(1230,8154325639884241059904),(1231,1139543212648366288),(1232,1139543212648317130),(1234,3579082729848245289008),(1235,37783396492990289057349692),(1236,963850593868234838),(1237,3514721),(1238,2892097),(1239,176478126571600),(1240,981886983951990811),(1241,37783396492986988710199325),(1242,16107618358),(1243,104576695600647841765384221),(1244,12802558334100885135386),(1245,2580767),(1246,37783211917454912755327005),(1247,29319845686888028321480733),(1248,878304192523108507),(1249,14765744323),(1250,3383607),(1251,36574286156372784414244886),(1253,26296534905579585715617823),(1254,3210026233041032364057),(1255,9150449851754554531870),(1256,9298244509318174343337),(1257,16980418780),(1258,3449175),(1259,1292580927314640918),(1260,3247018808625449877526),(1261,3088727),(1263,9150666030035837517881),(1264,9335079443522806939842),(1265,9150593984536427307062),(1266,136355548954703),(1267,9150593972441799458873),(1268,68010231755542662560481310),(1269,14315123807345938333762),(1270,16107421726),(1272,1621353595046060072),(1273,16107700288),(1275,11806479223652350386231),(1277,102815008735371),(1278,1135026959375114318),(1279,1085473625686343855),(1280,1884207),(1283,8486484127351483146333),(1285,3416411),(1286,12765664863547799822362),(1288,15704768542),(1289,1135009371148263485),(1290,1117024664621220015),(1293,9298212941231439749181),(1294,12885426223),(1295,8043618185727237677083),(1296,8265123215508995563547),(1298,9150670557827942449320),(1300,1080943082922958879),(1301,8486340030308973068315),(1302,1917102),(1304,9150422813659485626426),(1306,1135030266030686301),(1308,1441187618644942865),(1309,11745411121),(1310,7158178969948368552070),(1311,4612208486566060326968),(1313,3039543),(1314,7651246166),(1316,37783396497499936803749944),(1318,100066161770543),(1319,134702725243050),(1320,1080950779504353297),(1321,1966127),(1322,13872496542762679066649),(1323,9298275992726473170974),(1326,1966254),(1327,8053899350),(1328,9150639008432972570679),(1330,8892375590254467743915),(1332,1053944579131490442),(1333,175934544551992),(1334,1010265462141132823407404638274),(1335,1116976274834137143),(1336,12618117929806504124441),(1337,129205569708205),(1338,1139539913509396685),(1339,990912328639144095),(1340,8053768270),(1341,10671570967),(1342,100615985512595),(1344,37783396492986988307603485),(1345,129207784136843),(1347,9150593954294085918775),(1348,8892393616199057277072),(1349,9335137998015349252265),(1350,36574286205931623916429337),(1351,1139543212648317098),(1352,129205167063215),(1353,15503638614),(1354,1139544862318485724),(1355,120410684514451),(1356,930978063257944152151251673116),(1357,1116999922856960055),(1358,13651108582383788974135),(1359,9335137998015014084826),(1360,9187564043225106227246),(1363,37783174906860530037088278),(1365,990912328639144083),(1366,139104060407989),(1369,11745444009),(1371,1053944579131490459),(1372,11585073225236054728730),(1375,1139544860908806325),(1376,11437499272096353927190),(1377,14698438810),(1378,193520556802127),(1379,136128400686889749762659555718424179056646),(1381,1040455769877454919),(1382,1139544860908855483),(1383,132506520657966),(1384,68917073748282960992985282),(1385,7084252354570109820987),(1386,96768768565387),(1388,118210385412143),(1389,916113412467674390415538610231),(1390,7084401006900703273116),(1391,8412728729038447247554),(1392,13872496542762007986201),(1395,76473450479740094625972418),(1396,10200932376),(1397,1139539913039519898),(1398,1139544861244612796),(1401,120410617782426),(1403,1026919682631098536),(1406,1053963273782313164),(1407,1441220604597829661),(1408,4464634531777360658488),(1410,963853886832238615),(1413,3579060207452397232153),(1414,8412728726838417309849),(1415,132502963167313),(1416,132505110650929),(1417,113647919311233919278841905),(1419,3247018808627060531226),(1420,1288061931101593622),(1422,11584825526706189361181),(1423,3579082731499056414746),(1425,626470506330048875623198916802),(1426,37783396492986989851140125),(1427,8486340029207381065789),(1428,2066283061724846440470),(1430,1585333595798102089),(1431,986395533261389980),(1432,1878069771875745852),(1435,4612122915974116999197),(1438,1288077325875011610),(1439,1558296054712623130),(1441,12765709898993713274909),(1445,37782289463144991978414102),(1446,1139543212648267957),(1450,11437373169657520209951),(1452,68916852234211894783967389),(1455,157784281153592),(1456,132506990280809),(1457,1053944579668435079),(1458,193528073035864),(1460,554661820739554943554306932761),(1461,10604380207),(1462,1139543212647907409),(1464,1085497268072095913),(1465,1585333595798167632),(1467,277331515939597768003812868140),(1470,1670883296013762582),(1472,7626953570371634206016490371997718),(1474,12618090910408166268950),(1475,12618090910408166268998),(1476,37783396492985339442855992),(1480,277331515939561726010775109666),(1481,1085495618804785327),(1482,9039449585005080797240),(1483,193520556769359),(1486,129205167005742),(1487,846837433184856283151939854367),(1489,118208171556999),(1490,1589839392301080632),(1491,15704965174),(1492,87421510426771),(1493,12214255663),(1494,8412584596256037658792),(1495,4612122915974116933661),(1498,14020088505352482938909),(1500,9335137998015349260457),(1501,309521584070549423609117614102),(1502,76170997641389553070071983),(1505,123615100291544634567647238),(1506,1441220608355999797),(1509,986403780672577695),(1510,102816485294234),(1511,819734302320672799),(1512,128658296979510),(1513,15436529718),(1516,13651153631026661310546),(1518,100065222246431),(1519,450647957474929413375727951926),(1520,123707273224246),(1521,123707272380444),(1523,113643639274792352479641625),(1525,132502896558225),(1526,34759827313132582266462237),(1527,76472970792326687394119834),(1528,12987593292165791096920),(1530,138554170458236),(1533,2398346977998698528794),(1538,873794544776331398),(1541,1062978719373934731),(1542,111829918476942290041921591),(1543,11437499272096421175334),(1544,9335137998015349203089),(1547,1400667868462891030),(1548,963870386017198219),(1550,69521130735115920240345223),(1551,12617969311018801094687),(1552,837756402579128347),(1553,8855274911783164182555),(1554,16107962464),(1556,131953609793590),(1557,12765664862997775466522),(1559,105563719991343),(1560,8855419025868774957083),(1562,837768498281513018),(1564,851283145722814619),(1565,132503030800430),(1568,1884334),(1569,810742502202261534),(1570,864790096045736000),(1571,102815008710679),(1572,102815008759955),(1573,4464634536726975152184),(1574,102816082665626),(1575,986399381686542483),(1576,132502292406318),(1577,102816753819818),(1578,8375664084311025746090),(1580,837765749569536138),(1581,9335169526511208620205),(1583,1139539913509036205),(1585,86742604520875811462660118),(1586,8855274888140710928435),(1587,72846340947976033335263408),(1588,1139543212648366256),(1589,1053962723422060682),(1590,11409866798),(1591,986391685037899935),(1592,7158142932354115649670),(1594,9150233644883486842959),(1595,114852565094406981922807837),(1599,96768768680071),(1600,127005338452103),(1601,8670987648018593210506),(1605,74959009283906837427200087),(1607,15839289450),(1608,1085496717980590253),(1609,1058466873409249419),(1611,9664061471),(1614,1121528814205984944),(1618,1117015863091470423),(1621,72846193360509896266252482),(1622,1139544862318485692),(1624,1117015867252736089),(1626,8634085150470546735193),(1628,1414234198319259698),(1629,129204428857483),(1631,1062978719844090060),(1633,128658297323616),(1636,111612242813067),(1637,12987642820769193140312),(1639,1067464724600717487),(1640,74961665921321318558793817),(1641,12802603403636021887036),(1643,72846488039968137544212536),(1645,16175112368),(1646,9150666047630171045977),(1648,9150593984536695742522),(1650,1116991675178483832),(1652,36574286124867380446683161),(1654,837748700830187551),(1657,1139543211641249949),(1659,124806650757288),(1660,8412557571359201657000),(1661,1026919682631073959),(1662,76473450479740094089068732),(1663,9150566931049000927325),(1667,1121502422705234089),(1676,120406858768467),(1677,124826055505240290765250582),(1678,1035914781552861214),(1679,11437499272096421175318),(1680,1139513522210095258),(1681,1053941280395296874),(1682,981870485908709403),(1683,98967590600782),(1684,1008905284121591904),(1686,15704997946),(1688,15704719384),(1689,16644915320),(1690,15705309280),(1692,9335137998015013806255),(1693,12987052816778924785689),(1694,1035926881885814886),(1695,1916975),(1699,129205167055017),(1701,777516413555760094553181634604),(1703,8043744286519219970071),(1704,11812552750),(1705,11409891374),(1709,122408351372412926619615298),(1710,123315045737123898500644930),(1712,10847144909444330348550),(1718,1085497817961980074),(1721,138548129792047),(1723,1116992768381034553),(1725,74960116241692341310070841),(1726,37783396411919996394274845),(1728,1012665177679264895597375979554),(1732,111829881506892948957519927),(1734,9298244509318241558704),(1736,9298212975316300472413),(1738,15436611648),(1739,8633945489401927565418),(1740,1139535513248047272),(1742,102264245534751),(1745,9150422813660022513722),(1746,9335137998015349399721),(1747,1116976276981882958),(1748,9150566947541339070491),(1749,12987624804171660402780),(1751,9298275989428407902297),(1752,9298240006267967332527),(1753,9298275991627162722397),(1754,1134992874514653262),(1760,8043649714780571410522),(1761,34759975017706603835285526),(1762,9298244509318174482601),(1765,136349106503711),(1769,1499183),(1771,579403091104695404658374082619),(1774,7158160953350030549130),(1775,7158160953350030573706),(1779,11585046203638290464813),(1780,9150548933144977547322),(1781,8043618171438351753274),(1784,8486484144393913065499),(1785,7158178974346951868550),(1786,126453501706271),(1787,8486466127797655748697),(1788,131951999451153),(1789,12483747926),(1790,15436873824),(1793,1058470171944280203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b141a5823707c1 0x18c452487510a92 0x168441a81b10497 0x14542ef84070a66) (w 0x92c69941b19a66 0x13ca125c5150a66 0x2f9c30f879b02b2 0x160214ccd330bbe)) (q (w 0x38410585110d4a 0x1cdc36287530696 0x16b41ea82990e82 0x38669985df0a66) (w 0x1874105846f09b9 0x1b144af834b0c3e 0x38435c87510e9a 0x218c40b8a610496))) (q (q (w 0x101c2d685df0362 0x14ac69985330a2a 0x32040c240e18516 0xbf44be86390ad6) (w 0x38404941b183de 0x24e03081b10066 0x6e40d8856b08f9 0x34d427986e881c3)) (q (w 0x5340ac8a350cb2 0x27ec60c8c6f015e 0x6c401980e103da 0x1174565861c81c3) (w 0x1af436086e512be 0x16ec14a424b86a2 0x105c63586588533 0x132c0a4824b0822)))) (q (q (q (w 0x286c2d086cc8293 0xa6405781488497 0x177c125810d0296 0x8dc6998515080e) (w 0x38411a823303da 0x1392070c1b10066 0x24a0a4c5330ebe 0xac016806101c2)) (q (w 0x17430886030057 0x284c56988a2805b 0x34cc550853280c3 0x32fc2ca40939a7e) (w 0x149c1be852311aa 0x34f42d288d481c3 0x6c60d0819b033e 0x6c214cc4d713a5))) (q (q (w 0x1d9c46a429d8c06 0x6c218ac251056f 0xc4c4cc43238c22 0x78443e826f131e) (w 0x247c6bd85750da6 0x16840618c4504c2 0xc8c42f81b1062a 0x66c414829d0a46)) (q (w 0x16f420681a1033e 0x336c11b85270a4a 0xc562cb892311aa 0xa6618a829901c1) (w 0x34f449985a7159d 0xc560d0819b033e 0x52434443238186 0xbc40f08575123e))))) (q (q (q (q (w 0x202440387090cbe 0xc54301860f1256 0xe442f832304de 0x67c0cd85230342) (w 0x190418582991216 0x274c25885270a52 0x138c070431590fa 0x67c0d083150682)) (q (w 0x274c29385290c82 0x66c301827c81c3 0x246a18ac19f0342 0xa44474859f0c1e) (w 0x274c258830b10be 0x242c29385290c82 0x3844798c450532 0x24ac0cf81a10336))) (q (q (w 0x184413e4315862a 0x67c0d0819b062a 0x247c36982b684fb 0x149c29180e104fa) (w 0x9f62cb892281c3 0x35ec44b825f081d 0x30c30885d712d6 0x334466d837d06f2)) (q (w 0xfd40cd819f0342 0x149c292827d0b7a 0x183c14c890b1256 0x386070829d0362) (w 0x320cdc6d300b9 0x11ac2d8419f96c6 0x13644e141a1859a 0x276c31041b19382)))) (q (q (q (w 0x41c24f427d88b2 0x284c436429992b6 0xa64426406180c2 0x189c2df429d90b2) (w 0x21ac5ef8858856f 0xc56574835510b6 0x22c2191c0e10701 0x38429a434b81c2)) (q (w 0xde607089e086ab 0x2c321bec0e10919 0x3842f9438181c2 0xf360708ae68773) (w 0x12221f0c0e11645 0x384242441381c2 0x121607084ee88fb 0x32aa244c0e117dd))) (q (q (w 0x384633448d81c2 0x126e0708cf88933 0x2f224fc0e115ed 0x38456f40bd81c2) (w 0xb3e07082ce89cb 0x33f2003c0e1000d 0x38417344ef81c2 0x148e0708b5885cf)) (q (w 0x182208bc0e1022d 0x3841ae452581c2 0x12b607084ac86bb 0x33ea293c0e10eb5) (w 0x38413b452981c2 0x108e070842284ef 0x18f21bdc0e106f5 0x3840ed453581c2)))))) (q (q (q (q (q (w 0x15960708bac83b7 0x2c22b5c0e11779 0x38434540b181c2 0xdfe070837e8aff) (w 0x2b420c4c0e10311 0x384124458181c2 0x92605c884681c3 0x163e6838cb91565)) (q (w 0x3aa2cac25107a1 0x165e1e780e9158e 0x167e1af836117b1 0x14a2ddc5a11149) (w 0x152411e45d58c1e 0x176630788a88baf 0x100411b830b06fd 0x7da2f6c2cd06a2))) (q (q (w 0x1524185848501ce 0x160c2df837f104a 0xd7c1b08a9c81cf 0x2a44061886f06c3) (w 0x194395876504a6 0x22a406286490dce 0x22942dd88b90c1e 0x20c403688a48be7)) (q (w 0x180c46245f38be6 0x1e2c0ac88af08d6 0xd6c22b86490172 0x1bac2f987d706be) (w 0x176406183610e5e 0x1bb436285ec86c3 0x23141af835b08ae 0x14c44588a90c06)))) (q (q (q (w 0x22e41b0886f0c1e 0x56445743618b76 0x11c4235878b0b77 0x22a430188c506c2) (w 0xd862f987d70c1e 0x1bac22b846b0b75 0x167c197872f0f16 0x231445483611192)) (q (w 0xd7c1ad86030c1e 0xd6e2f987d70186 0xd6c45a85a51149 0x22f42cd88a486b7) (w 0x1fc4246435b86b6 0x13ea1afc37709ae 0x184445a43618962 0x22941ad88510b4a))) (q (q (w 0x115e1888b1c86b7 0x13ee3628a3b06a1 0xbf42ae81250309 0x17020c2c1b51c06) (w 0x2d7c0a3455d859e 0x187c2f184dc8b3f 0x301436745bb8c42 0x7022ecc8050d76)) (q (w 0xa120e0c97d1a8e 0x2f3400342858ad2 0x15a60f78d47189a 0x24ca1ddc3bb028d) (w 0x220a2f9ca011876 0x2274432894513ee 0x2a7c5a64609928e 0x18e648688ea8c4f))))) (q (q (q (q (w 0x4d231ec46d0a01 0x16c4f641358992 0x189c0ed46498a02 0x2cf4077856883b7) (w 0x83c32a871e8cbb 0x20c00e83cb008e 0x2d0c24e81370c6a 0x1bc433b8749028e)) (q (w 0x12fc35e86bf0cfa 0x180c4a2404786b6 0x220c13787e90c76 0x259c12783fe8107) (w 0x23bc66e80c50436 0x180c0b889110c1e 0x20c3ce88830fd2 0x93e08e812501de))) (q (q (w 0x1af459e840114bd 0x115c35b86b10d06 0x3bc127889d0b8a 0x44c3e1811d0fd2) (w 0x494441826f0a56 0x30c499424f90ca 0x24cc308824e8797 0x201a127c3cb14ba)) (q (w 0x16d42e2449d92da 0x219444e86090522 0x251440387090d8a 0x19de4b7861e8c13) (w 0x1dd446d814b14a1 0xedc3e1467b849e 0x1a2e3f4826702c2 0x2444258816d0c11)))) (q (q (q (w 0x12240b784a9006e 0x1fa4062868b128e 0x234127867b02aa 0x1400580130122) (w 0xa5c43288830132 0x23bc4a783cb0506 0x17bc0ea8910806f 0x27144d587371a76)) (q (w 0x120415883eb0d5a 0x12c4301894505a2 0x236c44189330952 0x219409d879d11de) (w 0xf2c04c8267049e 0xde4a7803711de 0xdc046c60f1265 0x31ac2b48a5c806f))) (q (q (w 0x93c0058099006e 0x111c2d481f8806f 0xb2c05a8aa68123 0x93c04888da8133) (w 0x5c444e4037806e 0x2c6433f86b308ae 0x220c0b287e90f86 0x5a45144091806e)) (q (w 0x20c499428391b6 0x2443ce82831846 0x253c432826f018a 0x1fa41e580371106) (w 0xfb4324408391de 0x24cc3018cdc8123 0x244447788db0122 0xd8425440838106))))))) (q (q (q (q (q (q (w 0x116422d841107d6 0xa5e4a788648507 0x52a041c08d0106 0x35604180d5049e) (w 0x24cc09d860f11dd 0x16ec0a9895886c3 0x45c1a68207072a 0x180c575894512ae)) (q (w 0x206c0098aa7128e 0x16942998933049e 0x1f0c39b808311b6 0x347c4e286bd0e86) (w 0xb2c1e580e506c2 0x45e01b888310ca 0x277a1cac6ef0e85 0x11a426344478c06))) (q (q (w 0x2ae428084ff01f6 0x1b0c06386b11356 0x111c3a183950d7a 0x1714477891107fe) (w 0x53430781590f86 0x219408b879d02aa 0x220c490881b00ee 0x20c49983cb006e)) (q (w 0x23ba03bc35b113a 0x183c488864d0506 0x1bac46d824f02be 0xd8468f86ad1356) (w 0x1e7416880371106 0x24cc03b8603128a 0x35443283cb0106 0x20c06a807702ae)))) (q (q (q (w 0x25fc0ac8910806f 0x1de5d4810b006e 0x1bdc4d583e907b5 0x17141e58ab90d6e) (w 0x56448888db02ae 0x1f0c4a7886500ee 0x3bc213810b1106 0xdc48080051752)) (q (w 0xed4308813a80ef 0x1e74499814f07fe 0xf2c03b88ef09f2 0x28e2041c0371202) (w 0x54c48840d58596 0x311c26840838106 0x2444326897f0dd2 0x23bc20b807702ba))) (q (q (w 0x20c01b89010796 0x1bc01c817a8217 0x1dc01b88ef0c9a 0x45e165839480df) (w 0x219408b815f1139 0x42c0af806e822f 0x25120bdc3cb0106 0x35430186bd1a36)) (q (w 0x19a06ac05d12a6 0xb40f7847f042e 0x87446d89330a66 0x220c0bd889d01aa) (w 0x219409d87c3022e 0x1dd4041806f14fa 0x1e741e588ef0216 0x19e01b890100ee))))) (q (q (q (q (w 0xa5c15480b9022d 0x1bc03384271106 0x23bc04187c30216 0xf2c03b879d000a) (w 0x12dc4d7884a80cf 0x19e046806680df 0x1de0b487751bf2 0x172041c72b1819)) (q (w 0xfbc46d40d58cba 0x240420b8c2b08ba 0x1a044ea867f1416 0xdc03b8c31028e) (w 0x23ba03bc0670fd2 0x5da03bc077011a 0x19c3f4807702de 0x19c3f488db1452))) (q (q (w 0x119a033c3cb052e 0xd6c328407786b6 0x61ad8000811b 0x195a085c35b0ca9) (w 0xd6c1b6411786b6 0x85e1ad86d082f7 0x192a127c35b13d5 0xd6c327428386b6)) (q (w 0xd861ad8bc2852f 0x2dda1b6c35b0a99 0xd6c6ad43b586b6 0xfa61ad8d5c87b7) (w 0x29203cc35b00f1 0xd6c26140a586b6 0x4261ad8108884f 0x10f2042c35b0109)))) (q (q (q (w 0xd6c0a0443d86b6 0x111e1ad86648283 0x10d222bc35b14d9 0xd6c267443586b6) (w 0xd6e1ad859688cf 0xeca234c12f11e9 0x91c1af43b38286 0x2ce2c080b286bf)) (q (w 0x15a23fc0390d8d 0x91c21140578072 0x5260a480c88847 0x18a015c0dd0055) (w 0x275c59e406388a6 0x132451f44c3818a 0x22044fb893e898f 0x133e4a088631136))) (q (q (w 0x1abc1a682b1109d 0x117622e86ed0d8a 0x93a2a6c2d106b5 0xac42f082710506) (w 0x16061668b8084e3 0x30822cbcbeb19d9 0x1a2e2ca2b0b4a 0x766119828703b2)) (q (w 0xe922f7c5b907b1 0x25c41d643a58762 0x12c423d83b19002 0xe427a848d0296) (w 0xddc65f857d074a 0x2fac11b800906ea 0x8cc308853d0bde 0x6d44a7897d08a2)))))) (q (q (q (q (q (w 0xdd401d8c1c86eb 0xc62c81d90332 0x253c309861117d6 0xdd60da897d000a) (w 0xe9640085c517f5 0x5940ac806108f6 0x78401c837508f7 0x18441198beb046e)) (q (w 0x6d411a894f12fa 0xc62c81d90c4e 0x253c22886110a7a 0xdd60da897d000a) (w 0x6ba27ac4d71699 0x142c220856f108a 0xe961d28d94835f 0xe44018847b0075))) (q (q (w 0x78401c81af0812 0x6641198237046a 0x184c303861117d6 0x31640ec837509ea) (w 0x6d44be80050006 0xd2018c94f08a2 0xb741c082bf0536 0x365201dc1b50012)) (q (w 0x12942b9857d0762 0x136401d81750296 0x13d401884b109ca 0x14f4309837509aa) (w 0x253c5f584510c22 0x24002803903b2 0x8dc001897d18b2 0x2f9a018c1b50466)))) (q (q (q (w 0x161444384fb0e82 0x6d43c388890c0e 0x1844008403b8512 0x104426c84a8835f) (w 0x2f9c53886f50f92 0x16943088df683b3 0x1e8c189878f1712 0x2c6407781af03b2)) (q (w 0x76614480af028e 0x1dfc3f68be70fdd 0x257c303828903b2 0x1af4360867d0dca) (w 0x8cc11b803b06a2 0xc406c80df01a6 0xd0a01dc1b512fa 0x181c0d782d90c22))) (q (q (w 0xc9c01880d30076 0x2d3400340318072 0x184414f89330be6 0x8cc0018c590062) (w 0xe22881b512fa 0xc6178804905e5 0x13f201dc03f069d 0x1b944d584591a32)) (q (w 0x42201fc6bd0d86 0x10c075807b0032 0x6425a843c8093 0x3a427e8501073a) (w 0x1ab433889ab01d6 0x2d41588b290086 0x64082835a80f7 0x3ac0a384fd0a02))))) (q (q (q (q (w 0x2d433886831356 0x12d42e38b1e8033 0xa0c0bd8275020a 0x29c33386690d3e) (w 0xe8400d807d087e 0x1f614780eb01d2 0x12d41cd82710109 0x13f42808105003e)) (q (w 0x19cc33e8709028e 0xacc147807d0cde 0x1cfc3568a550c42 0x11dc05a807b0032) (w 0x237c168878e8033 0x362420b8b7c80f7 0x285203ec50d0946 0x1f2042c5470c06))) (q (q (w 0x1f6203ec0c507e6 0x29e05780c50296 0x232c56d8ac31159 0x22ec301837f118e) (w 0x168428180ef0616 0x1acc39582f705e2 0x37e402826f0d52 0x180c4d089ab0b65)) (q (w 0x1adc0a688111176 0x5640aa85a10a06 0x3bc3ec878d05ee 0xad405380c50172) (w 0x7840d2822b01be 0x201413783650316 0x16dc2b940a7830e 0x2142a38a690466)))) (q (q (q (w 0x29c1b2836306de 0x1fdc06181870316 0x7f2042c2a90ff6 0x183c14440a786d6) (w 0x62c053808501bf 0x214a042c18706ca 0x2160c380850c22 0x26840dd85610a8d)) (q (w 0x87c38640a783de 0x66430180a7020b 0xdbc1b183650c22 0x29e042818b030e) (w 0x426258849d1679 0x207423180ad1915 0x77c062827d0bd2 0x38c2a4855703ba))) (q (q (w 0x6cc01585470d76 0xd8c0c5821d05fa 0x26a446387f706e2 0xae0d183730966) (w 0x1741aa89a10b39 0x2a6c20b89950056 0x30c2ea89a90966 0xd941b9818b0c1e)) (q (w 0x1fdc0c3880d010a 0xae30180a70c22 0x26a446380ef0211 0x183c3018ac31386) (w 0x2f2c12386bb1022 0x61c1b283670056 0xae30887f7010a 0x18bc2be897b0209)))))))) (q (q (q (q (q (q (q (w 0x2cf42ef867f0e92 0x180c06189a9118e 0x270c07784b10c1e 0x232c30887f71586) (w 0x2145e586bb0056 0x2160c3836506ce 0x231c062846b0dd1 0x183c30180c31352)) (q (w 0x1fdc0c38811096e 0x232c042880d0c22 0x5c43c640a78056 0x231c4068417065e) (w 0x232c30789a90c06 0x61c30887f70056 0x26f40b28706815b 0xcbc3c680ad0ffe))) (q (q (w 0x26a446384170bbe 0x232c0c3860f0c06 0x29c042880d0056 0x29e06186110fee) (w 0x231c19781590f19 0x26a440684170c06 0x2b63fb88cb0c1e 0x2b440883df114d)) (q (w 0x183c30189a9118e 0x29c3ec88cb101a 0x18440c380850186 0x229c0c3402b8056) (w 0xae01586e10b4a 0x2cba042c1b11585 0x302a053c9c309c6 0x319443240ad83e2)))) (q (q (q (w 0x4163f18a1081c7 0x281a084c52d0b95 0x68e4fe83ad0b4a 0x18ea0d8c6bd06a1) (w 0x68c1f841bb84de 0x14f449988fd03b6 0x265c20041d98b4a 0x29421a41dd9572)) (q (w 0x24b44d58069165a 0xaba0efc4b7104e 0xd6411682c1034a 0x2ae417b830b03c2) (w 0x7f613786ad0d6e 0x1e1a115ca9100b9 0x8b64438da319d2 0x187211ac9ab1589))) (q (q (w 0x1b0c39f835109ba 0x2d344444247846a 0x1632138c4b1096e 0x32a13ac33d090a) (w 0x1a44ad806b052e 0xa0e1028b908197 0x28e05181330b95 0x140a099c25300b9)) (q (w 0x322033c59b00ce 0x84043428f8c1e 0x118460f8501072e 0x1bac34b8043018a) (w 0x9bc5aa86ad1356 0xa5e2ef84928087 0x55c3f3816d0cc5 0x11dc302893e8537))))) (q (q (q (q (w 0x1e6c27c8cb5055f 0x332425742dd8536 0x24c412880c315aa 0x2c2cd85a51276) (w 0x18f217ec28f11b2 0xadc4ff43279356 0x8c40fd8213042a 0xf4400a84db0a4e)) (q (w 0x7ee17e86030b2a 0x47444081bb0fcd 0x8562548aab01de 0x2b343578d1f1101) (w 0xcbc2ee86ed1282 0x2e416887a90daa 0xe4431829b0f36 0x25c26487c0856f))) (q (q (w 0x48c08c89410fce 0x1c340dc8ab700a6 0x1044254821501de 0xb4417e84f9056e) (w 0x132c14788ed0172 0xb740fd893f0186 0xe4431829b0f36 0x13f41968492812f)) (q (w 0xb7406180970962 0x2e40fd893f05a2 0xa6c3cd828f11da 0x25e055803910c6) (w 0x2ae02d83ed0c79 0x69427e86a70491 0x9440a882330b12 0x166c49d80ab0fce)))) (q (q (q (w 0xa6c3cd88ed012e 0x375a0fdc03910c6 0xfd42be888102a2 0x365c0498c9d0502) (w 0x2ac3f381fb127e 0x166c498893b04a2 0x25c47f84f90b4a 0x218c14d879b11da)) (q (w 0x24e14788d90072 0xa6c65a82af0f35 0x24e51684f90126 0x1b14321830b0801) (w 0x14044b587090bba 0x1cdc58982fe812f 0x7ee30b80930d7a 0x70c12689f100b9))) (q (q (w 0x72429885508387 0x348c55f8881181e 0x22c38c85c30386 0xfd41e78941042e) (w 0x17742ef85490736 0x187c31085e10a02 0x1b0c4e2895f1356 0x12c448e86bd0d82)) (q (w 0x24c44d85b11276 0x26ac5b281fa8387 0x3220fdc6ad138a 0x16341fa85c30aaa) (w 0x16c449d88bb012e 0x85611b80931136 0x22cc2c983dd0955 0x177c08c896b07ea)))))) (q (q (q (q (q (w 0x25046c88a1b099e 0x24ec258819d042a 0x226c200830b0b62 0x185c15481c305fe) (w 0x99c183419d8126 0x22cc2d380a31122 0x1cdc1fa805d0ea6 0x46430f896b1322)) (q (w 0x286c26785df0636 0x348c04589411b22 0x81c185891d102e 0x185c0e182ff0802) (w 0x226c2d8893b03f6 0x28e0ce82a90126 0x170c41081d705c9 0x185c15482ff046e))) (q (q (w 0x25c4a0419d8126 0x6741fa896b0bbe 0x16c449d84b10146 0x25e049889b0386) (w 0x172051c5a50c71 0xfbc261419d83ce 0x237c20b81070532 0x1d7c02e41c3920a)) (q (w 0x79e5c2890483af 0x620fdc3131711 0x41c28e829d0ff2 0x1a8c09e827d092e) (w 0x10a00cc4170dd2 0x26ac031863d079e 0x216443b8d1f0d5a 0x6600c880b11f2)))) (q (q (q (w 0x1502021c4371709 0x18e1c3837f066a 0x347c1f583270d59 0xfcc232420788ca) (w 0x9f65d2853a842b 0xacc27e801b0a99 0x19cc35786ff01d6 0x2c2c37686e50206)) (q (w 0x38200dc739162e 0x172075cc69066a 0x255432e42818ad6 0x172147c05d0ab6) (w 0x4c427e42998ad2 0x19cc37f80e90092 0x6c37686e50d0a 0x1261688739162e))) (q (q (w 0x116202dc05b172d 0x257c32d89d50b02 0x4c6085869481d3 0xd1c17441ad835a) (w 0x21ca14ecd1f0537 0x111a157cce100b6 0x40c1a88b7300e6 0x1b0438180210202)) (q (w 0x20d407484611652 0x31402d880311be 0x13a2039c26f0066 0x3a40f340f581ea) (w 0x27542a781e793aa 0xade0d089008567 0x1abc32f829d12a1 0x2d34621429d8d8a))))) (q (q (q (q (w 0xd94015857a85bb 0x31456040138026 0x33841f3888885cb 0xba6144887710e6) (w 0x1fb44e785b10fd1 0x3146e142fd8faa 0x21644db87ac85ff 0x31407a430797c2)) (q (w 0x3d643487c719fe 0x1bdc18383f30acd 0x177c2e4872f0dd6 0x1eb2183c41701ea) (w 0x12fc6f5807705fe 0x334c5064077897a 0x146c288870f00ee 0x3d418383b300c2))) (q (q (w 0x70c4434077882e 0x7745f140f5818a 0x221a0e1c313164a 0x26020cbc84d032e) (w 0x94c2ae4307893a 0x136062804c864f 0x6aa196c46b00b5 0x27c6ca43478bd6)) (q (w 0xd565f58dca813f 0xd666798aad19ed 0xd8e5dc858303b6 0x21a44a683131571) (w 0x5940bb43659142 0xdae0b48cec86cf 0xdbe48a843307e1 0x30d436182710469)))) (q (q (q (w 0x1740458a8b0bda 0x8d62d088810b52 0xc6c18f8475048d 0x177c25b8a3f1896) (w 0x21340e982351112 0x21e43fc886d110e 0x339211ac5ad0a56 0xfc4545808b0aa6)) (q (w 0x17448a8d3310d2 0x22c3d642478b52 0x12e45a683590f7a 0x9c62c183f10962) (w 0x9c442d807d01bd 0x16a402e81db1516 0x1a4052407d820e 0x2ca404b8475086a))) (q (q (w 0x2e9c1f8826f059a 0x1f469a8817123a 0x2ab203ec1070b42 0x160c5458c450962) (w 0x2254203808b07e2 0x174123807d109e 0x184411a81070b52 0x303c0e2834680fb)) (q (w 0x77c36186ad06a2 0x774594830f061a 0x24b4435826f059a 0x16a41f884b7104e) (w 0xc4c0ee4097820e 0x25c48b885b014b 0x12dc1f84097820e 0x25c44a88a303bf))))))) (q (q (q (q (q (q (w 0x8d4083807d06de 0x2d3203ec52b0c22 0x22c67b80978a4a 0x107a11ac1db1516) (w 0x22241b587af1bd6 0x221c440884d046a 0x1742d0887110da 0x91e308807d0b52)) (q (w 0x231c699823510d1 0x84c1178c6884e3 0x2d34322854115ba 0x25ec11a8be10a4a) (w 0x84e2c181db1516 0x6ec19c81650f35 0x9c41098ba714c2 0x84e2d4805d0b42))) (q (q (w 0x1bdc0b28cff167d 0xd9404c86b70f42 0x41c4508869129a 0x1d4434280ca845f) (w 0x1dc0e18c770836 0x2f843fa886b0f5a 0x41c2d082d9059a 0x21ac02387ac80ef)) (q (w 0x1840ee834d0fea 0xd9c59440cb820e 0x1dc0658be104de 0x8bc08385a10b5a) (w 0x1e240b287b080ef 0x213c45181bb1502 0x41c109822f00ee 0x1f42958611048e)))) (q (q (q (w 0x21e4157828880ef 0x1de03b80c280fb 0x32e42d81df10d5 0x271468f860f1a9d) (w 0x216416685ed0d7a 0xd841f484668387 0xe7c21c874908d2 0x28fc35f80c103ba)) (q (w 0x2a9c18981f71602 0x70c48385df13ee 0x202c3088859059a 0x30c482887711f2) (w 0x1de03b88930cb2 0x237c42a89f711c1 0x37a0e1c88f10e6 0x20d413781df8d2e))) (q (q (w 0x50c43989b110aa 0x11ac17f407780ee 0x30c30880768427 0x25444b0861a80ef) (w 0x17042de82370a92 0x2c4430d422f8bbe 0x1d34362895f12a2 0x8bc2be86310ea2)) (q (w 0x77a117c5df0626 0x41c43289df01c6 0x9c62cd8077048f 0xabe42a81a101bd) (w 0x1be413888db11be 0x1dc61280770c22 0x1be2138c0770e0a 0x166c03b8611048e))))) (q (q (q (q (w 0xd1e0b2878e848f 0x21540ee81bb0a0a 0x1be4083824711be 0x1c1413880770c22) (w 0x1864041424780ee 0xbfc4c086970cfe 0x1dc12389f28107 0x131427f40778186)) (q (w 0x1114244424787ee 0xdfc41283230162 0x144404440b189be 0x15441ed87188113) (w 0x1d5c4d785ec84e3 0x191425884e30f5a 0xd662c1830b0622 0xb340ee81450561))) (q (q (w 0x42a158cbdd04de 0x271415843678182 0x372c1ac834f0d7a 0x8dc6ce86110c52) (w 0x1dc26f85831512 0xd9e08083668563 0xdae0f2810b0d35 0x290c0d5436f8182)) (q (w 0x2a9a0c8c6950322 0x1dec16680a5028a 0xac46e5814317ba 0xd9a0a2c6111b3a) (w 0x29455385ab0206 0x200c42a883511c2 0x158c2958dcb028a 0xac46ce86110b5a)))) (q (q (q (w 0xe7c3a48466828b 0x512158c6bf0872 0x2ee461a4145992e 0xd241bc8b4d04ba) (w 0x9764388583027e 0x93c38786dd0111 0x91c5968473042e 0x1d4c4af89ab0c3e)) (q (w 0x1af436086c308a6 0x1254295835100fa 0x21e4439887b00ee 0x9c203ec8870bbe) (w 0x28fc0fb8475039a 0x13fa10bc5df1712 0xfb408b827187d2 0x2ec0608b2d00d2))) (q (q (w 0x18744af89c70e06 0x16b412281cd038a 0xc6c3fc887b00e2 0x85c2d48889063e) (w 0x97444485df00fa 0x221c42681d310f2 0x158c295887b10e6 0x51430885ad00ee)) (q (w 0x7365458ce480fb 0x21a4036813f00ba 0x14e462f431b91be 0x94c5458c690a82) (w 0x77442a806d00ba 0xc2c25480ef0636 0x2a545a68645088a 0x160c1a483790646)))))) (q (q (q (q (q (w 0xc6e0a180a709be 0x1444387806b0215 0x12c425484110b9e 0xfe41da43238ac6) (w 0x25c427f843b040a 0x91c19189a50c66 0x1d4c3a489ab05e2 0x3bc08181010d62)) (q (w 0xec35e86bf0d86 0xc4c137856312a2 0x82c19186348077 0x1ac4122872d0e8e) (w 0x72c14d82c30d6a 0x3bc189826f0ac6 0xdba191c1010206 0xc8c4cd8aa70402))) (q (q (w 0x9bc2b181030202 0x144420e43238076 0x13fc38886e30982 0x1ac1f680bb022e) (w 0x1cb40a38b3d00d2 0x1adc35a86831356 0x158c24a832306ca 0x9bc4a688231252)) (q (w 0xc8e46f806d10d2 0x11ac38786df0111 0x13040f183db02f6 0x26ac35c8247165a) (w 0x1b0c3a9874912be 0x217435e86bf0d82 0xd8413840898bbe 0xbd4596806b07da)))) (q (q (q (w 0x1d443a7865f1356 0x91410582010c62 0x2f144a8884b0396 0x21ac18985df0112) (w 0x1254295885d0fea 0x2d5406f40898ac6 0x5ee1a886bd138a 0x36ba0e5c2cd04de)) (q (w 0x1cdc59685bb02c2 0x303c35689c51356 0xc3c1868245038a 0xb3403885ad0a56) (w 0x3cc3e4892d104e 0x804085819082c3 0x347c1788023038a 0x1af44e286b1131a))) (q (q (w 0x40c08081610802 0xb3413785630a56 0xdaa0b0c92d104e 0x1aa4359861500d2) (w 0x30412281c5181e 0x2ca4187830d0176 0x24b40e5816103ba 0x1c42d68563104e)) (q (w 0xfa2034c2cd04de 0x11d428e80bb822e 0x40c080817f0182 0x2a9c5c481f7147e) (w 0xc4c2ef80a51336 0x22413782cd00d2 0x1f418d832300da 0x16b4308814500e2))))) (q (q (q (q (w 0x21a034c52b00ee 0x3043478475098a 0x1d4c5c48a3f0206 0x9bc18980a5154e) (w 0x20d42fd88e10d7a 0x234c40181c310aa 0x16b4295832300d2 0x51403e831b00e2)) (q (w 0xac2034c0770c22 0x2e240fb8a3f01e6 0xc4c2ef80a513ee 0x245448b885b13ce) (w 0x1f418d80691212 0x1dc24a8611028a 0x3582038c6f900d3 0x1cc4357898d14a6))) (q (q (w 0x1c4434a85110b9e 0x1bf400b83610216 0x16d42718c930822 0x3bc08181011846) (w 0xdc40d85630286 0x277c0bd81df002f 0x279403b80e310ca 0x1a4308859b0a56)) (q (w 0x1844157407d80e2 0x1a403e88db11be 0xec189821680fb 0x248443289df128e) (w 0x18442cd89e51036 0x1c403480770a56 0x16bc598408980fa 0x18440e182090d7e)))) (q (q (q (w 0x236c2fd88e10626 0x1c4034807d0112 0x1a60618069184a 0x3a2038c0c5154d) (w 0x160c25d407d818a 0x183c19682888113 0x22544508611109e 0x372a034c069111e)) (q (w 0x772071c4e50f22 0x222443587c901e6 0xd3c35f87490d72 0x15540308499046e) (w 0x139426984d909ae 0x2d340e640e98962 0x5943e3413f827e 0x253404c83b70f42))) (q (q (w 0x9bc02e80e3027e 0x221c43485e5018a 0x38e1448143010a 0x11bc26680870e95) (w 0x3c403583f30d7a 0x10042cf8b89147e 0x1fe443d80610f5e 0x1ae44485df018a)) (q (w 0x1f419786810915 0x1ac0b28a310f0e 0x974676406b9112 0x21cc42681d300d6) (w 0x183c07180e90512 0x1a40a180850c22 0x23c12a406b80ee 0x36c09485bf05d6))))))))) (q (q (q (q (q (q (q (q (w 0x4e456e81750682 0x1114227840d0952 0x2a545a686450a16 0x2142c1857f0112) (w 0x102c03887c8811f 0x10345ee40db8f5a 0x3cc0ee802f0a16 0xcfa06dc06101b6)) (q (w 0x2c1455388e107e6 0x36c0b28be1052a 0x38c074806b011e 0x1a4042860f0512) (w 0x1ae308814300ee 0x18407981dd1851 0x2a9c38940859306 0x166c00b817a81b7))) (q (q (w 0x30a4166826f0d2e 0x1bec30782890df2 0x1dc308806b0a56 0x5a41218768802f) (w 0x1ed44e286bd06a2 0x20d40628bed1a3e 0x1be400b88db10aa 0x1844035860f0512)) (q (w 0xb3406d401780d2 0x2160428be1018a 0x215441a807111c1 0xa2437c8017010a) (w 0x184403586fb0c1e 0x1ec200bc0c300d2 0x13644ce806b876e 0x852038c4f9092a)))) (q (q (q (w 0x22843c4829508e2 0x1ac4514085909e 0x1c40a1808f02ca 0x100c436884f04de) (w 0x183c14480c5010a 0x1a403b8611109e 0x30c00b888f10da 0x33cc5458d28802f)) (q (w 0x13cc0394069969a 0xa245d38d351a7e 0x184400b8d2d0c1e 0x1c60a0845680d7) (w 0x1ce48e88170175 0x1ae00b806b080d 0x201c18b82c7084d 0xe5c35986ff1572))) (q (q (w 0x2c5c4b3867f0cfa 0x11ac0798bed1632 0x1ac0614085818a 0x23e247828880d7) (w 0x135c2fc85d309c9 0x2ee00b806b00ee 0x31461083f308b9 0x2e9c13782cd03ba)) (q (w 0x2bb41858d331a5a 0x15b41448411088a 0x50c26f860f15fa 0x1ac308801700ee) (w 0xb4c3e040db8176 0x7742ef86bf01e6 0x2e9c28a826f0802 0x36c0308d331a5a))))) (q (q (q (q (w 0xd3206dc611002e 0x11142b640e38de6 0x137c3078aed15fa 0x34b4553851481d3) (w 0x5dc071830b01d2 0x36c5f08165052a 0x184400b806b00ee 0x30c00b85330176)) (q (w 0x322035c017080e 0x1de035853d03b6 0x21e442681b70b2d 0x2c205dc873110e) (w 0x14145fd8129046e 0x441de85c5001a 0x7840a180a71bfa 0x36e035853d151e))) (q (q (w 0x9340898c7f0055 0x2d34222849f0b6a 0x36c2718089152a 0x160c0568c91151e) (w 0x2f4c035853d01fa 0x1ac29e80fd0176 0x1de03580c900ee 0x129409482c50681)) (q (w 0x2c41bf8a89059e 0x29c2bf8583037a 0x2ee03588008163 0x372c6fe83590749) (w 0x50c058823704a6 0x1dc0458a750552 0x15cc0ed80fd015a 0x14f454781e10b06)))) (q (q (q (w 0x42058c0bb00d6 0x2d3424f824d01ce 0x76c05380b109c6 0x14f40a180fd151e) (w 0x32403b808b00d6 0x1a44127407780d6 0x2c60358932814f 0xc140e1407780ee)) (q (w 0x11ac36282890c26 0x28fc4d38751059a 0xc4c00885df0d72 0xd206dc801075a) (w 0xa1c20780a90752 0xb643c780d3045e 0x11ac6da8b890582 0x145f58289077a))) (q (q (w 0x37f400681b70c26 0xeb41898a0100ba 0xb3410b40359002 0x246440988610076) (w 0x2632054c3130b4a 0x1af41378531138a 0x70c46b88550412 0x68c21880350152)) (q (w 0x37f42ef831301b6 0x14f440083ad0022 0x2c42d6807700d6 0x1ac03b8bf5006b) (w 0x1ac01a82e280ef 0x20cc0cf805c8153 0x30416980728163 0x1afc0818101073e)))))) (q (q (q (q (q (w 0x7dc0fd8aa7147e 0x9bc16689f7014a 0x2a42ef80b117a2 0xd416f80770626) (w 0x1ac01a8cc300d6 0x1ce0358010806b 0x1de3df81650f31 0x2104322835f0cd9)) (q (w 0x2a60f8858312f6 0x11141ec81390b69 0x2d34044850b0682 0xf34054829f152a) (w 0x26842fe8c9112f6 0x14f42c180fd151e 0x3b2044c03500d6 0x2241d640a98702))) (q (q (w 0x1ac064408980d6 0x22603589330112 0x210456e83310681 0xd0a058c35f09ea) (w 0x41c23340c185b2 0x5d41da812f041a 0x142c30e840d073e 0xf54358874912be)) (q (w 0x1b0425884390a3e 0xae423186bd0d7e 0x3040fd884b147e 0x158c2d684f90286) (w 0x8ba060c3130bbe 0x5fc14140d38406 0x18c431983d5074a 0x16b44a886bf0e92)))) (q (q (q (w 0xb5c16a83130bbe 0x80446983c881d3 0x171417a8337008a 0x3b632f81431402) (w 0x15f4318816f0ea2 0xc4c2ef85630b82 0x3c611b82d705aa 0x2e440c081830b95)) (q (w 0x18c431983d50416 0x103407687310ea2 0x16b40a180e901e2 0x30418985df0ac6) (w 0x1ac01a80890176 0x3a603982d705aa 0x604135836d1be9 0xbcc30e840d041a))) (q (q (w 0x1ac44af80d30b8a 0x1af436084b107aa 0x212c51f82b90872 0x3040b280e903f6) (w 0x1cc2ef80bb0626 0x22401a806b0286 0x1ac499806b0192 0x1ce1cc83b4806b)) (q (w 0xd603580351b29 0x20ea044c0c5011d 0x94c1bf8a2501ce 0x172060c08b0b06) (w 0x32ec02e40d3864e 0x148428f863081cf 0xa7c2af848c81d3 0xb34182883481db))))) (q (q (q (q (w 0x1b145358cac81e3 0x2dcc4b587090bba 0x11ac07888b307ea 0x37f42c1848f0512) (w 0x1ac01a84510192 0xf841d780bc8227 0x323c2af80ed06fa 0x32405ec5630b06)) (q (w 0x24cc01a806b0226 0x1ac1d6806b0022 0xfe077803e81db 0x2152089c035091d) (w 0x44c144829108a2 0xc4c01a81a307e2 0x41c076862d0022 0x44e05d806b01a2))) (q (q (w 0x5dc03b81650579 0x7940c782730c4a 0x23400086990d42 0x6040408045008e) (w 0x74358838905ea 0x3c44258b4b0d7a 0x41c0898dfd08a2 0x44500856301a2)) (q (w 0xc4c01a806b0192 0x24cc2d680bb01da 0xfc2cf400180d6 0x123c144804d08d6) (w 0x37f422880f11096 0x3b400080110626 0x7603580350176 0xcdc2088a710f1d)))) (q (q (q (w 0x59426c81690952 0x1342cf80ef0b8a 0x123c35e82890dca 0x4422880f11096) (w 0x2ec076831300d6 0x740a180350002 0x40358d948003 0x7d4108837e8003)) (q (w 0x24e200ec587151e 0x2a2201ac91900e2 0x6b201fc58314ea 0x2f72022c1c702fa) (w 0x11415a404782e6 0x1161378d1f0202 0x26ac6d5835b0a01 0x1ab401081670ce2))) (q (q (w 0x1e3c03d82b50092 0x30841198163034a 0x11ac2d088d31006 0x9bc69981430126) (w 0x314128821b0206 0xe45d38d3f00ba 0x7a2024cd2d0a66 0x1c6168806b82e2)) (q (w 0xfcc040c16b1841 0x11c4035408d88c2 0x12469a8071011a 0x174128821b01e6) (w 0x34b45d38d3f018a 0x50c01c8d330a66 0x1bac5cf4049892a 0xad420986ad0d06))))))) (q (q (q (q (q (q (w 0x2dac114825f071a 0x314137846b0f6a 0x200c42a88df010a 0x16a452988d3114e) (w 0x1eb2035c1430072 0x18c23f886b026a 0x1e442a283930e36 0x26d41288065179e)) (q (w 0xe442a886913c6 0x26ac4c2406389f2 0x40c02284470d5a 0x305c15a40718202) (w 0xffa00fc01f0042 0x6ec4b3878f02da 0x24440188db00e2 0x14ac00f84f90286))) (q (q (w 0xc72010c0c504de 0x8c4077853f14ca 0x314128821b0466 0x1c401086fa80e3) (w 0x86a010c06b00ba 0x25141288163051a 0x329423588df0b36 0x17403180c50042)) (q (w 0x13e4144804900d6 0x2134670805a8043 0xe427c802110e6 0x11c42d40218512) (w 0x2040dd40478072 0x237c46881710f1e 0x3082024c1430b52 0x10441f984a909b2)))) (q (q (q (w 0x1ab43758c1f08b6 0x50c0778103008a 0x7e062826f003e 0x2ca41f9817100f5) (w 0x9bc062801f13b2 0x1dbc0b68794803f 0x24541f980650902 0x7e024801f11a2)) (q (w 0x251423881710f39 0x11c40b8878e808b 0x3094022859b11be 0x32940b187ba808b) (w 0x18e19988de80b7 0x18c6e580650ea9 0x3cc02d817302e2 0x7c02282510436))) (q (q (w 0x11c062804900ba 0x14fc12c401f8512 0x94403282330ec2 0x166c2d4888300ba) (w 0x8400f887310f2 0x7e061860f0a56 0x58c3c982d10031 0x36a41d9810708d6)) (q (w 0x13e401c82510436 0xaec52a4019818a 0x241c010c5df05a2 0x1b62022c9050f26) (w 0x16a44d8887318c6 0x84c06f40478286 0x21cc42a88df119e 0x7c01c805d0b52))))) (q (q (q (q (w 0x12e41b187ac8093 0xfc412880cb0962 0x21544da8859143e 0x16e27c8039174e) (w 0x12402d82ff01bd 0x3d2032c01f0e0a 0x16c03280df08d6 0x19637c801f0092)) (q (w 0x7c02d801901bd 0xd8a00cc04900ca 0xba40cb8825090a 0x34b4307887109f2) (w 0x12403282510032 0x30c00f81430072 0x9bc04180f48033 0x1c14024c0df020e))) (q (q (w 0x1be401c89b5003e 0x216c02488f680b7 0x12600c801f0072 0xe409e81710f09) (w 0x21a442c8a1f01be 0x196024801f0072 0x94410d816b0765 0x7c062804700ba)) (q (w 0x194137804900b6 0x37ac274404781be 0x2a343c381630766 0x213443b80c5082e) (w 0x222406f85df0072 0x34b42d4805d046a 0x221c439884d10f2 0xe402d804710e2)))) (q (q (q (w 0x180c0618019003e 0x7e25f83248033 0x24ca023c093121d 0x6406440498032) (w 0x17140b1834280b7 0x2d4032c0190286 0x11b4667831c80d7 0x8400886050512)) (q (w 0x2a2401f8065075a 0x10c403580ef04a2 0x8602480190a7a 0x163a038c33b0311) (w 0xfd428087090cbe 0xa246e0846d0856 0x114173860513fe 0xecc0b1879300e2))) (q (q (w 0x1ac1378a7304a2 0x59c2e24045820e 0x1240a180450042 0x6a010c01900b6) (w 0x235c46988030a6e 0x4423682d10156 0x123c144801900ca 0x6e01080890542)) (q (w 0x2a242fd871d0759 0x14f42188337007e 0x840b683428043 0x18144ff830b04a2) (w 0x1e43ab40218032 0xeb40b1816d09fe 0x234c401878f13fa 0x8429e81d903b6)))))) (q (q (q (q (q (w 0x196c3a38c0f0582 0x69417b86b50d62 0xa24118823303c2 0x7f406280b51356) (w 0x94402d826f0436 0x8600d80190092 0x10442e08ccf094d 0x201c3f283f50962)) (q (w 0xe4008846b16e6 0xa8412880190286 0x68a022c48f0512 0x441838b7316da) (w 0x1a044ea804501a2 0xa2459e867d0dfe 0x6c01082a1091e 0x124128801900b6))) (q (q (w 0xe400c8bd28037 0x6e00c8c410036 0x6e00d80191bf9 0x6c010c0191001) (w 0xe4026808e8037 0x5dc02b8854808b 0x1712026c1710072 0x50c00d801902d6)) (q (w 0x15c10d8bd280af 0x134500805d04a2 0x12400c80390042 0x14bc11f404d8036) (w 0x1e3c03d80630c42 0xeea032c01111ae 0x1e6459382490c46 0x280402e80650b4a)))) (q (q (q (w 0x1a044ea865b12be 0x5cc5ee8011028e 0xa2405e83ad02d6 0x174128848f0542) (w 0x1140108a0100ae 0x6401c8171009a 0x188200cc0490036 0x3c009401b85a2)) (q (w 0x16a004c3690012 0x83c039400f8032 0x13f427f8bb507ae 0x19e44d58747026e) (w 0xc9435b86b1082a 0x1efc5938df10e6a 0x4e47e84b710fe 0x27b200cc00f0899))) (q (q (w 0xf042574021801e 0x4d2005c00b0242 0x9442a2404588d6 0x1360078a108093) (w 0x15e46f89fd100d 0x23846da8bb50f69 0x1ae06180c880b7 0xe400787250fa1)) (q (w 0x1ce01c807190aa 0x295203cc4c91769 0x1e3c03d80b90482 0x20e16882068103) (w 0x2042cd879d0276 0x140437f870312be 0x183c1448cb10df6 0xe449986f90c06))))) (q (q (q (q (w 0x840ad83ff02ae 0x29ea040c3cb184a 0x1434330408581de 0x13f400e85dd0dfe) (w 0x11ac0c48cad0962 0x310c1448335169a 0xf946d2860f04de 0x204045850f089a)) (q (w 0x1f6a044c00f0fa6 0x110c168896b07fa 0x1dfc1f287ed14ae 0x58c0b387590c06) (w 0x23600780190112 0x1fb409a846b01bd 0x2343d2801907ca 0x3c04487ef0fa6))) (q (q (w 0x3aa044c0190c06 0x23600e818904a2 0x169c3cc801b126d 0x15244af80e100ba) (w 0xcd427e8c690e06 0x32b465884b106ae 0x14f412d8517152a 0x2040458015011a)) (q (w 0x8b200dc08902ae 0x1ebc44384c90bbe 0x4d416d408f9112 0x23c1d68011007a) (w 0x6c044815102ae 0x14bc3728738807b 0xb4438a823d0dfe 0x1e1c3d7888710fe)))) (q (q (q (w 0x2d8411e408f9112 0x1e6403c82d10afa 0x257c03285a50f7e 0x1c0c12886e50e92) (w 0x16cc02e86ff0e02 0x23c50083ad0022 0xf424782891962 0x5440ad81570102)) (q (w 0x181401ec01b0112 0x332c051851280f3 0x78417886b71356 0xb9c4ff830b0462) (w 0x174137825114e6 0x20403c8a011002 0x2240a8815b02ae 0xf4150803d0036))) (q (q (w 0x1bfc13786608037 0x12c42ee8dab045a 0x36642868b4d195a 0x546d2808d19ee) (w 0x30c0ad81570116 0xf604480810036 0x253447080b90105 0x2a643e340798f46)) (q (w 0x106408582928107 0xad41c58031040e 0x2e436a8739040a 0x1e8446f81cf05e2) (w 0x4d418c8bb51046 0x257c03c80830992 0x1abc32f86e50e92 0x1c2437f87010e06)))))))) (q (q (q (q (q (w 0x183c1448cb10b66 0x56c0ab82ef04de 0x6c061803d02a2 0x6e00d86030112) (w 0x6c508403d8192 0x2fc41764083801e 0x303c35686af1356 0x27fc1608d2d1b4e)) (q (w 0x6940d98529066a 0x168434482510466 0x11c04181570186 0x54045803d0036) (w 0x1ec2eb40158102 0x14546d382a51a66 0x15642be84e080f7 0x14543da807b193a))) (q (q (w 0x168434482511a5a 0x20c0ab815b02a2 0x6c023803d002a 0x42430e40158102) (w 0x6e13785df181e 0x366446881890ecd 0x34d40458da5011a 0xe9c4b78be6807b)) (q (w 0x2454543860f0512 0xf448b86030186 0x1f840ab87951bfa 0x3c01c8081002a) (w 0xf60af8018802b 0x172023c1ef00b9 0x6e402e407b836a 0x20e10e82608103)))) (q (q (q (w 0x172044c1ed00b9 0x301402e408d9726 0x2462e8805c811f 0x172049cc5b00b9) (w 0x25f402e40a39906 0x2d662a805c8157 0x3f205dc3d300b9 0x3e402e40cb843a)) (q (w 0x7610e801c81bf 0x172003c00700b9 0x15402e40e19a72 0x13e027805c80ab) (w 0x172075cc8100b9 0x9dc02e40ed9872 0x3d61d5805c81e7 0x17207cc53500b9))) (q (q (w 0x36c402e40fd8aca 0x40e6b6805c8203 0x172084c42d00b9 0x16402e4113947a) (w 0x4860a4805c80b3 0x172094c49100b9 0x13ec02e40dd81ba 0x4d60c2805c825f)) (q (w 0x17209bc1c100b9 0xc02e40ad815a 0x4e6545805c8007 0x172060c0c100b9) (w 0x12402e413f86aa 0x176034805c8093 0x1a62868d890945 0x57c00ac01500e5))))) (q (q (q (q (w 0x32b2010c02100e7 0xcd41e689e90c6e 0x369462185fd169a 0x3c316808b007a) (w 0x50601085ad002a 0x183c3a08ae10065 0x1f6c2d481d10212 0x1e943bf831905a2)) (q (w 0x295c00c816b02e2 0x5401c81410fde 0x3c3f687d30042 0x1cc007804d0db6) (w 0x3c301803c801f 0x2445d400f802a 0x1c40078015843e 0x4226400f8072))) (q (q (w 0x3c6ca4019801e 0xbc41ac8dfc8043 0x17b406086bd0d62 0x2a3c0f08009001e) (w 0x14f40ed82a90196 0x200413789330042 0x335c5b9403d8022 0x26ac6fe804d88d6)) (q (w 0x8416685ed0d86 0x24cc24780330b06 0xf600882a9007a 0x8c0434071875a) (w 0x1a3c26284751026 0x2a9c00d8c0f0062 0x9bc06d80a503f6 0x1ac44e282cd001e)))) (q (q (w 0x1b044af86bd0ea6 0x27dc35f874901d2 0x53c3b840738626 0xfac46b40a587fa) (w 0x93c36e84210a5e 0x9f426284c10736 0x11ac4038b730cd6 0x3a4039848f0066)) (q (w 0x1b943a4895f1356 0x1af435f86c10d86 0xaa403889f70626 0xf40108801059a) (w 0x1ec0111bfa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(1,1058469619772219438),(3,98967590600750),(4,1925315),(5,8670956120620299018355),(6,1035928528602734689),(7,1581242),(8,16644882552),(9,313096002803062986698484123635130793992242),(10,195),(11,9150643533478849101855),(12,136354878406814),(13,62481221061005004897964556338986418231),(14,9335137998015013797935),(15,4612095891077415190557),(16,15436562496),(18,1117019163707097185),(19,9335115480016474161266),(21,94018043199622),(22,69823362131476081516896302),(23,14564114486),(24,1414163272303001611),(25,14362787926),(26,8276094704248351038100046053236812),(27,131956093378672),(28,1581239),(29,175867882701268329260168837000387517088950471882981407),(30,9150643532931240771639),(31,626470506330021851826008490128),(32,1135035759427559515),(33,284753715345052498620337020950),(34,37783396492990288721567773),(35,129205167022126),(36,1085494516742414382),(37,19109802627395240610011181250073182242),(38,871582634144947686614732644408),(39,9335137998013403193390),(40,121510666264731),(41,139102583791803),(42,76171219020335034714685486),(43,106394770402113077853741134),(44,6369444191567960533318928238567470),(45,114857250725023843218997307),(46,5132046387855723477599947126997038),(47,8043645193032022056987),(48,1135012671697158205),(49,1116976276444995662),(50,931034281850803989561534431287),(51,1080987614889164879),(52,916146661986501892092209881143),(53,1917042),(55,37782510941179012280967224),(59,1035951616198672408),(60,41875712281177808497086752892301828151),(61,100616522227758),(62,1042382087327481035551121268767),(64,127004801294382),(65,7084346956007787855919),(66,10670530583),(67,2028471242300489109506482273075206),(68,102815813951534),(69,139104395567159),(70,1085495618804785198),(71,873778601320824878),(72,6899902023371278147630),(73,9335169526511208603694),(75,76473450479738443814838387),(76,37783174906860529969782809),(78,1035945574924869696),(79,1927667097238200399),(80,126034796605192810220724249),(81,8670987648018592907310),(82,69519101399577840283426895),(83,1328616871293452360),(84,557134680053386916845965181064),(85,129205166981166),(86,1062978719373680686),(88,344406966280501673237048470709639021281436),(89,76473229073770266035413186),(90,8375664084310824402990),(91,963870386419859479),(93,1085473625216540718),(94,76473708761182573487202418),(97,1892466),(100,1917158),(103,87421510426759),(104,15436824666),(105,8892393609601316167726),(106,86446866914381592246206495),(107,118208171557011),(109,5111781307900025510749298422939713),(110,118210050646062),(111,1085468126920122414),(112,9335137998015013806126),(113,579412157679213952827497308182),(115,129204428562478),(116,208915598712892),(117,127005002620974),(118,851283145722650670),(120,74961887183172107359494201),(121,72844680538322124657705006),(122,581901641641864836435907272750),(124,1085466478256726062),(126,869298644482064430),(128,9298240006267967332398),(129,1085497817961938990),(130,139104127008798),(133,1823976541990764550),(137,7158178967747667476526),(139,1841990940500246534),(144,128654941454382),(148,1058472368484212782),(149,981871590655615111),(150,134702188298408),(151,1950149902479065134),(152,1328580582980009990),(153,132503030603822),(154,71032730817071915744944174),(155,8671005645374336581678),(156,9335137998015349202990),(157,8855256894083166822423),(158,36574249204354882658844697),(159,9150670519337652437023),(187,83566574952471),(195,873792345753075846),(197,124804368777350),(201,873793445264703622),(202,873797843311214726),(205,1062978719843835950),(206,102815948431406),(208,4464621025927757307959),(211,19647258443769736931442730),(212,8276139231400080858977336694308914),(213,767611684168065468537604784168),(215,16644497528),(216,226503757856816),(223,842273747041992855),(225,96723363845181756778397774),(232,132504104607790),(233,9150449853955188408377),(234,1139534415481421978),(235,132506654679086),(236,71032878386481317603303450),(237,1139543212648317146),(238,36574249087246450819522586),(243,8539508527287539113596986302324758),(251,4464634540573453680695),(252,1058448728715903022),(253,37783396492985339442847800),(255,9150566931048664883227),(272,401447),(277,129205167063086),(287,12618117929805699014681),(288,1022573837773095336522956595222),(291,1585335794821357645),(292,11437526309087280939033),(293,1135035759427330109),(299,851282596369686643),(305,869294245764030511),(308,9335137998015014060236),(310,71031291804385585078034547),(314,9335137978771412787357),(317,102816485367922),(319,842273747041992818),(320,9298217485518836817966),(322,9335043393282626437235),(324,14362820694),(327,581888338956221946707763904543),(330,1116998272919207993),(331,37783396492990289057341496),(332,129205166882862),(333,52174531574135881825906638357912756270),(334,71947000857817277339220382600986476566),(336,2039922),(339,9298023790046486437952),(341,1139516821147566234),(342,129206173704365),(345,69955653855569445169670854628402978838),(347,594277109778700493727029796919),(348,4612208495362153349176),(349,13909362977973501091862),(365,15436316700),(366,626470506329994801637519245342),(368,596758131592515842923497349264),(370,93695994163116321102151711),(374,15939103901042480971832),(382,614090802119094960405026111518),(394,41875712459469586383053874963440918575),(412,4746623647146921537925904060579895),(417,15436283928),(419,123705594855448),(420,1085497268072161425),(421,1139534415615557826),(425,1139516821147631786),(430,98967926169768),(444,1139532216458084546),(445,72846451646454874437771458),(446,1085491219483205826),(447,1139543212648005808),(448,1013429226861772953),(452,94905288935630121780789279),(455,8560329705973458714759),(458,34759015656393339046174742),(465,132506990485703),(470,16913318012),(472,76170812975724454893592624),(474,33853944816845430664527916),(475,4611951758295274070038),(476,76473745632143924931395778),(479,1085496717511073962),(481,119860459298954),(482,128656552321162),(483,9335115471219240378523),(484,262473513392659557448776220682),(497,132503701921838),(509,1058448726903808046),(511,131956428898385),(512,1441218405574606903),(514,2039855),(515,15705047104),(529,76473450434699150415782092),(535,70730241085215083955568755),(536,1085496717980950733),(548,7084369463005371957271),(549,203965917266000),(550,15436333086),(552,1499250),(554,436943330768375441550184389349291197915186),(559,132502560841774),(574,1121515617918664857),(577,5131994359914411246737367526473750),(579,15436636239),(582,8892344074404938547394),(583,1761394),(585,4464634536726975143992),(589,842273747646120104),(591,98967590625448),(598,76473745654670719161221198),(599,8080637785666051260531),(609,3210102802481504575514),(611,37783211944467164335374365),(613,15705333875),(616,594267439663483219696270639186),(622,277330306866150144393750085666),(623,9335169526510470668403),(624,4612172460518827057181),(626,1013431426891710658),(627,134705409581170),(628,3394610782210705539094),(629,76473450479734596463829107),(631,9335137998013873062076),(633,1117021365481447511),(635,76170591763467142023053466),(642,864776895597092923),(644,15235178610),(650,16913350780),(652,1117019165787865203),(657,8080516178031825715357),(658,76473450479738445626884211),(665,1966314),(670,15436898419),(677,13651113095329869389874),(700,846779544954421395),(708,1053962170041901149),(710,76473450412170705508991157),(712,1116958684795772945),(716,1117016414861123641),(719,2398346976348290105366),(729,106394770402078996147478615),(742,76169411027718040785748122),(745,1917123),(746,139103724642491),(748,873785198927495302),(749,626468390340871114055342456947),(752,13872496542212319518776),(755,9335169523759611019379),(758,96723400707168341942870071),(760,5132063720829219372387287820574835),(763,132503030833198),(764,9298244509318174744777),(765,1135043453391888462),(766,9335169526510873321587),(767,136905037275306),(768,6936818046562150465651),(773,1103481976277581939),(774,6899902032168378056819),(809,11812519982),(812,15705260122),(813,3449143),(815,3547451),(821,113643491624268673533354039),(822,121510666264714),(826,1441187618577784849),(827,1400686012351053880),(830,3383583),(833,3514655),(834,3547423),(835,438260093752707001742983929873),(839,13651153631026661179442),(841,12618117929806302994457),(843,3209985700644520189978),(853,76473450416684750496833712),(855,3547447),(856,3383611),(860,14020088512500852293692),(866,3547457),(869,9298167939323516395550),(870,1134992873239355453),(882,3383639),(892,16107651130),(893,16644964472),(894,1080944184179867760),(898,16107913306),(901,1116972981198831736),(907,9150593986729276547159),(912,100066228879406),(913,2040035),(915,102815948292142),(916,12215115830),(926,1139531664017686696),(929,1441187618846343197),(930,2066283055127776673814),(932,3416445),(937,3383667),(960,810742502202212376),(999,10603585566),(1017,1035907085978165279),(1023,864771402066083904),(1024,15436562490),(1027,1585333595798208599),(1032,1008886590141939808),(1036,9298244509318241714379),(1042,1139543212648112304),(1050,1116998272918601785),(1061,1441220604597854264),(1067,1139535512979595432),(1109,554644894634359674985068822558),(1137,7084369466306188484638),(1149,8855301932278463569979),(1177,1966310),(1191,1966263),(1192,1441220604597854256),(1194,2629919),(1199,3449209),(1201,72846488431799449416114232),(1205,4464634536726706651192),(1209,2892091),(1211,1121523865061097589),(1212,4464634531777360625712),(1216,10551947485560669921311),(1222,11437526296992653131814),(1228,1445688469694595114),(1230,8154325639884241059904),(1231,1139543212648366288),(1232,1139543212648317130),(1237,3514721),(1238,2892097),(1241,37783396492986988710199325),(1242,16107618358),(1244,12802558334100885135386),(1245,2580767),(1247,29319845686888028321480733),(1250,3383607),(1253,26296534905579585715617823),(1254,3210026233041032364057),(1255,9150449851754554531870),(1256,9298244509318174343337),(1267,9150593972441799458873),(1270,16107421726),(1273,16107700288),(1275,11806479223652350386231),(1280,1884207),(1285,3416411),(1286,12765664863547799822362),(1288,15704768542),(1289,1135009371148263485),(1294,12885426223),(1296,8265123215508995563547),(1306,1135030266030686301),(1311,4612208486566060326968),(1314,7651246166),(1318,100066161770543),(1319,134702725243050),(1321,1966127),(1323,9298275992726473170974),(1327,8053899350),(1335,1116976274834137143),(1339,990912328639144095),(1340,8053768270),(1342,100615985512595),(1345,129207784136843),(1348,8892393616199057277072),(1351,1139543212648317098),(1353,15503638614),(1355,120410684514451),(1363,37783174906860530037088278),(1366,139104060407989),(1372,11585073225236054728730),(1388,118210385412143),(1401,120410617782426),(1406,1053963273782313164),(1407,1441220604597829661),(1408,4464634531777360658488),(1415,132502963167313),(1426,37783396492986989851140125),(1435,4612122915974116999197),(1438,1288077325875011610),(1446,1139543212648267957),(1460,554661820739554943554306932761),(1461,10604380207),(1464,1085497268072095913),(1465,1585333595798167632),(1475,12618090910408166268998),(1476,37783396492985339442855992),(1482,9039449585005080797240),(1486,129205167005742),(1489,118208171556999),(1491,15704965174),(1493,12214255663),(1495,4612122915974116933661),(1501,309521584070549423609117614102),(1509,986403780672577695),(1510,102816485294234),(1513,15436529718),(1518,100065222246431),(1523,113643639274792352479641625),(1543,11437499272096421175334),(1544,9335137998015349203089),(1551,12617969311018801094687),(1554,16107962464),(1559,105563719991343),(1562,837768498281513018),(1565,132503030800430),(1570,864790096045736000),(1572,102815008759955),(1575,986399381686542483),(1576,132502292406318),(1577,102816753819818),(1589,1053962723422060682),(1590,11409866798),(1592,7158142932354115649670),(1594,9150233644883486842959),(1622,1139544862318485692),(1624,1117015867252736089),(1650,1116991675178483832),(1659,124806650757288),(1678,1035914781552861214),(1679,11437499272096421175318),(1680,1139513522210095258),(1682,981870485908709403),(1683,98967590600782),(1686,15704997946),(1688,15704719384),(1689,16644915320),(1690,15705309280),(1695,1916975),(1701,777516413555760094553181634604),(1704,11812552750),(1705,11409891374),(1721,138548129792047),(1723,1116992768381034553),(1726,37783396411919996394274845),(1728,1012665177679264895597375979554),(1734,9298244509318241558704),(1738,15436611648),(1745,9150422813660022513722),(1753,9298275991627162722397),(1754,1134992874514653262),(1762,9298244509318174482601),(1769,1499183),(1774,7158160953350030549130),(1775,7158160953350030573706),(1779,11585046203638290464813),(1780,9150548933144977547322),(1785,7158178974346951868550),(1789,12483747926),(1790,15436873824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x54c29e80b103b5 0x3c0048933017a 0xf22038c019007a 0x7dc05081c9040a) (w 0x303c01882f10572 0x2714166826f0bbe 0x1d2407486bd0d62 0xca039c4010d7e)) (q (w 0x169400d8065091e 0x1a4c522401b8552 0x235c3df879900e6 0x271416685630036) (w 0x257c35e87530dca 0x5641d684010d82 0x8440081531426 0x280401e801900e2))) (q (q (w 0x146c2e5401b8022 0x1ac46f3403d8a42 0x40c4bb4065876a 0x26ec1c440718c62) (w 0x17d465640739302 0x30ec1ae80a18616 0xee40f0882505e2 0x242188583151e)) (q (w 0xddc06987f2817b 0x160c25683b90b4a 0x1c2060c0090862 0x7841e48575040a) (w 0x1c62b1803105e2 0x1af4172822112a1 0x32e35a86b10cb6 0xa7423e875100e1)))) (q (q (q (w 0x10c42b188d30f1e 0xc4c13780090a7a 0x2a9c16182c90582 0x246414d803a80e3) (w 0xbc40bf80710b4a 0xc4c2d685630196 0xcc0628aa70132 0x9bc06083ad0c0a)) (q (w 0x365422682a90a7a 0x6c00788011bfa 0x76453c403b9266 0x3441d6810700e6) (w 0x9bc0108dfd089a 0x76c00d86171002 0xee499853d0076 0xd3a039c30b1959))) (q (q (w 0x8dc61d835d0142 0xee435888250d7a 0x10c42c18a8f017a 0x8ec6a540998012) (w 0x15f46da869b0762 0x31c2ba814d0216 0xbc4038807f03c2 0xcc2b18ab90062)) (q (w 0xeb418982a90c0a 0x6c29e826f0132 0x394401800f1b2a 0x1c649981550ed2) (w 0x2a242be814d00b5 0x1af43a38951046e 0x10c40aa80710d62 0x9bc04c83ad1bfa))))) (q (q (q (q (w 0x24cc01d8d950a7a 0x16e400800f0036 0x1c616580b9154d 0xeb4038805b0f1d) (w 0x365429e826f0132 0x18140198801001e 0x16e15489330036 0x15f4270814d0f7d)) (q (w 0x14f417881e10aea 0x8ec6c040a184de 0x25444258675006a 0x1ac44d586bd048e) (w 0x1dc41fe80a10d6e 0x204c48c879902aa 0xc4c038805b0b4a 0x37f46ca8099075a))) (q (q (w 0x1814019880104de 0x24cc00d82a9001e 0x29e201ac03b0a7a 0x5343da405b8c2e) (w 0x7e02d8417003e 0x7c3c7807114f1 0x1ba00fc26f0c2e 0x5343cc82cb014a)) (q (w 0xeb400f85a50026 0x9bc6fe8d9501a2 0x3c01a81db1002 0x14f42d6801b0ac6) (w 0x6c150803b1266 0x2640ed40139402 0x16941a387b4803f 0x3141db403580ee)))) (q (q (q (w 0xd0c01a8159089a 0xeb4302803300e2 0x84400826f003e 0x4c499801b0552) (w 0x6c1508a010a7a 0x1f8423582fc8027 0xadc482401b8fda 0x5c4f6401f91ee)) (q (w 0x772010c00f0026 0x33c09d403581fe 0x1bfc01b82410dfa 0x11ac5b981a112d6) (w 0xffc61286fb059a 0x27cc00d810f029e 0x3c00980170552 0x7740428394806f))) (q (q (w 0xb340d088fb0f86 0x2c01b8c250df6 0x1be401989f30036 0x3c00980170552) (w 0xc3c1c284dc806f 0x10041a88b870cd6 0x178c36286e512be 0x25ac38486ff0e06)) (q (w 0x236c0a783ff16e6 0xb3423581a11036 0x6c2958c250df6 0xcc4f98037003e) (w 0x4c00780170df2 0x684268401b8552 0x6c61286fb08d6 0x27cc01b801f082e)))))) (q (q (q (q (q (w 0x183c154800f0066 0x183c009401b8026 0x2e40ac878e803f 0xde16687b5072a) (w 0x3ac20081e11331 0xdc2cd806711f6 0xcc00581530df6 0x1f0a01dc26f0552)) (q (w 0xdc2cd88fb006a 0xec0a986fb0e0a 0x4c01086f913e6 0x7c019801b001e) (w 0x8dc0d3401b8552 0x7e636865303c2 0xcc010c9ad0099 0x160c01085ec806b))) (q (q (w 0x2a4c23581fb0fde 0x1f5415487ed11c6 0x4e416e40218fc2 0x19201dc08b09da) (w 0x1af421c847907aa 0xc4c0fd82b9147e 0xec3f78a5713ee 0x16b42b181650efe)) (q (w 0x352a01dc26f0fda 0x1a5434d81ab031a 0x2634011804d8216 0x3ec07b89c50d62) (w 0x1d0c1ca81dd0d7a 0x158c01d87a50622 0x9bc3e587ed0a56 0x238c3e987d50042)))) (q (q (q (w 0x4c00b82a90fda 0xd200bc01b001e 0xaa42c185ed0c1e 0x25ac1fe88728043) (w 0x53c3b0814d1b46 0xaa40e9888710f2 0x131c3d74035801e 0x22242ef803500c2)) (q (w 0x221c43681d30042 0x3c00982a910f2 0x2e5465640358036 0xcc5a6833d0962) (w 0x22c09c860f188a 0x534224403b8552 0x187c3a086af1a3e 0x228c01985df08d6))) (q (q (w 0xee154803b0c1e 0xaa401d814d0529 0x4c40d5403b9142 0x188418581c90062) (w 0x32b406380bf181e 0x904357865f12be 0x1c2437f87030bba 0x11ac25884fd0926)) (q (w 0x183c6228033169a 0x14ac154808b0272 0xca02dc7fd04de 0x183c45182a7052e) (w 0x26a02dc2a900b6 0x15dc3ff84a1019a 0x17c0f080cf0016 0xa8c17982f101de))))) (q (q (q (q (w 0x17e007830b04ae 0x2a3c4cf83a301e9 0x14342a483791342 0x152c2e5861b1126) (w 0x17c656837f0bba 0x1c0c32f875312be 0x12c427e87090dfe 0x31140198b4d08d6)) (q (w 0x22c2c181390c1e 0x9bc00982a9001e 0x228c022803280bf 0x16c14a805f0c1e) (w 0x228444a803b0f62 0x6c00780130552 0x9a201dc017006a 0x13c43a988f700d2))) (q (q (w 0x17435e803309c6 0xaa42f6860f0042 0x53403c405b859a 0x176166846b03f6) (w 0x245c4fb845503f5 0x16c307803300ba 0x16e166826f0552 0xc406380bf0099)) (q (w 0x27143588311072a 0x1af4019880f0f76 0xaa42f6860f0042 0xb34137852b0ac6) (w 0x8c03f804c80bb 0x303c68f803102fa 0x77435e89c50d62 0x17403080238802)))) (q (q (q (w 0x14ac2b182cd00b6 0x9bc00d800f0026 0x13601d8017006a 0x9a41fa844b00d1) (w 0x138c27884eb120a 0x297c5a682750962 0x14ac045813919ca 0x303c0d2801e80b7)) (q (w 0x9bc42586bd138a 0x29ba00fc94d0626 0x7e02d801f029a 0x1d4c01881170351) (w 0x1af406380bf0d62 0xc44137834d072a 0x237c3438a8880b7 0x1de42c1891509be))) (q (q (w 0x7fc4dc8a0c80bb 0x29bc0aa805d120a 0xa2c5a684b100b6 0x22c09c8ce514be) (w 0x208c29585630c5a 0x31d202dc7c70622 0x26ac02c84ff0266 0x1af436189c50d62)) (q (w 0xa6a02cc84b11be 0x16444df84ff12e6 0x16453781550ef2 0xc4402d894d1b66) (w 0x24a448a801f0f8e 0x158c01a803b009a 0x7e00b801b0026 0xd600f8153002d))))))) (q (q (q (q (q (q (w 0x22c09c80971869 0xee00f801b0026 0x2e240ac860f1bd1 0xd401d80611112) (w 0x3c443886d03a6 0x7c00b80130552 0x2d34021899c806b 0x1e242248c4508e2)) (q (w 0xee045862d0552 0x347c05c80970f01 0xec2f686bd138a 0x183c01981590b32) (w 0x13e4154808b0272 0x112415d8be68077 0xcc0ac82950f12 0x10e15488a30c1e))) (q (q (w 0x18402182cd0045 0x4c29585630076 0x7c01a815304de 0x6e007801b002e) (w 0x5643d080b914bd 0x54c3e3852b072a 0x7c01a801b1142 0x8e009800f002e)) (q (w 0x2284011815914dd 0x7c00b800f0036 0x5e52980098012 0x6e0078a1d0011) (w 0x89c2ee807305e1 0x1ac43a9898d0b96 0x9bc2f686bd138a 0x6c00e850d11be)))) (q (q (q (w 0x2400b85a910e6 0xbc4113898c802f 0x1af418989c50d62 0xaa400781c311c2) (w 0x237c004826f0b52 0x16a400d8873002e 0x180c00980c30012 0x4e29980098026)) (q (w 0x5e004800f080d 0x135c26f842315f9 0x7656c80328037 0x284200fc0091a59) (w 0x8e004800f0002 0x77201ac0090191 0xce42d085051a4a 0xbb45878b728077))) (q (q (w 0x303c35686af1356 0x240098653034a 0x10e00b82cd003e 0xe6c1e780a70355) (w 0x178427e8b730392 0x26ac176898d007a 0x1b144e2875312be 0xd4435e86c10d86)) (q (w 0x9bc2798043046e 0xd469a82cd0a56 0x2a4c0048017003e 0x2469980350552) (w 0x24007803a8087 0x2e4071403b859a 0x16342d0830b0f36 0xcc0908377006e))))) (q (q (q (q (w 0x135c26f801b0bb6 0xb340a981590076 0x174c009808b0552 0x7c02180230012) (w 0x4e0048d33002e 0x4e009800900d5 0x180c00980091a7d 0xb346994013806a)) (q (w 0x8e30780348037 0xae41ea846f010d 0x177c35c81fb0d1e 0xc401e817d1a66) (w 0x1d4c3a48c0f1572 0x1afc06389c50d62 0x244258aa70d7a 0xcc00d831304de))) (q (q (w 0x4c15485150046 0x30c00f80170012 0x2601a8603006a 0x2f4a009c94f136a) (w 0x18443e840178012 0x64004800f0002 0x6630380168003 0x1844427401b8002)) (q (w 0x6a00fc009001e 0x37f2000c0010c06 0x76c51a8d9501b6 0xac0a7814b023a) (w 0x14f400780e71bba 0x194c00b807b08be 0x32400981330002 0x1c1e3814a8037)))) (q (q (q (w 0x2b401f8ddd1876 0x160c0ed89a1151e 0x8e00980010126 0x37f41d6804505b5) (w 0x53414488010022 0x2042015c0170c26 0x177c5b4400d801a 0x441d683430626)) (q (w 0x184c0078d951002 0x14f4011802b002e 0x324000801b002e 0x8e06c814a8037) (w 0x1c8200dca010035 0x4308802b8012 0x245d540318036 0x6e00d86110062))) (q (q (w 0x3652018c0090e51 0xeb200fc00f003e 0xc4416c84711712 0xb6c1a182890162) (w 0x3c30980c91002 0xc40a9801302b2 0x184400f80010036 0xc40d780010062)) (q (w 0x54c000400f8002 0x105c6fd401b8036 0xb6c0ed83ad164a 0x14f4064880101a2) (w 0x3c01586110026 0x21a2000c01b0002 0x60048001035e 0x28042d4861110a9)))))) (q (q (q (q (q (w 0x62000c0090002 0x5a000c0010c06 0x30a007c00108a2 0x121a000c00f0002) (w 0x229c00488530c22 0x2609b80018002 0xd4c04a84a50509 0x2007c0010556)) (q (w 0x9e400040138532 0x6613d8000802f 0x200dc32b0001 0x7ac000401f8652) (w 0xc60f980008057 0x201ac0470001 0x4940004037824e 0xf608c80008077))) (q (q (w 0x201fc1230001 0x4540004043823e 0x11e0868000808b 0x2026c11b0001) (w 0xc0400040598222 0x176181800080b7 0x202fc3090001 0x2240004061833a)) (q (w 0x19e17c800080cb 0x2034c2fb0001 0x244000406b949e 0x1c6624800080df) (w 0x2039c0a30001 0x1c9c00040778156 0x1fe629800080f3 0x2042c49b0001)))) (q (q (q (w 0x34840004087989e 0x24605a80008113 0x2049c5cd0001 0x1804000409584fe) (w 0x2660fc8000812f 0x204dca770001 0x148c00040a1837e 0x2960cd80008147)) (q (w 0x2053c0e10001 0x15400040ab8456 0x13e027800080ab 0x2056cb9d0001) (w 0x2f2c00040b184da 0x2e642b8000816b 0x205ec0ed0001 0x15e400040bf81e6))) (q (q (w 0x31e30680008183 0x2065c0fd0001 0xa0400040cd8202 0x3461fd8000819f) (w 0x2029c0530001 0x44c00040d3979a 0x36e1f1800081b3 0x206ec0dd0001)) (q (w 0x1754000402d805a 0x38e09a800081c3 0x2072cdf30001 0xa3c00040d581aa) (w 0x604f800081cf 0x34c03c8d53000d 0x30ec35584aa800f 0x6c26f849f078a))))) (q (q (q (q (w 0x32203cc065006a 0x177c15c409f806a 0x441d68d9501e2 0xeb46ca82db0642) (w 0x4c01e8d5103a2 0x14f405280a70afa 0x2a3a069c09f1266 0x2cf43ea40e98172)) (q (w 0x1b14342834f109e 0x279c073889481db 0x1c242d9885b0fc2 0x3a4247803301da) (w 0x8dc0e881331876 0xc2c077803d017a 0x354205ec05b00be 0x34c05e801901f2))) (q (q (w 0x2f6064809f1266 0x34741a7895501a9 0x11f405b845b013a 0x1bb43158463005e) (w 0xd14076806b00fe 0x1ae01a80330616 0x37f46ca8baf05b5 0x182c3158463075a)) (q (w 0x744035809700b6 0xf401d8d51046e 0x29c081801301de 0x36c01a83bf0bfe) (w 0x24cc15087230c0a 0x38a035c0c9017a 0x26404a80bf0a7a 0x1ec15f4095806a)))) (q (q (q (w 0xd1403f819501a2 0x17dc042805b01d2 0x25401b803b1aa2 0xe401a80df0146) (w 0xf14043842e80ff 0x21626f806500f2 0x1ac499807f0191 0x36006870a80d7)) (q (w 0x1da03fca8300e5 0x1bc0394087834a 0x14404c406f80fe 0x13c29e8509004e) (w 0x9e01a8a8f0b06 0x33a027c53d00dd 0x402b4051804e 0x35433e86830dfe))) (q (q (w 0x9c027848f0066 0x24cc226805117a6 0x13c1508dfd00d6 0x4a000c0c900d6) (w 0x1144035853d00fe 0x1462000c0c90002 0x322013c00101ba 0x401f80518026)) (q (w 0xab4336864680af 0x642738cf70b16 0xb6a00cc0b900b6 0xeb46ca80111afa) (w 0x2b400c80cf1bfa 0x11c6a8823700fe 0xcc01a81290026 0x15c013800101ba)))))))) (q (q (q (q (q (q (q (w 0x8c01240118192 0x1ec03b80c88033 0x64021804d001a 0x600880011bfa) (w 0x15c000804f0541 0x13c064400d8192 0x4303800c8023 0x1d405682648003)) (q (w 0x3c28c80b30a16 0x8642bd8001014e 0x142a006c53d014a 0x40c2dc851906f6) (w 0x3544252800d019a 0x14f4000857b014a 0x4404f80510192 0x3e59e8bdc801b))) (q (q (w 0xa540bb80870e89 0x142c1c081748033 0x15ec05284a50b72 0x4cc0e883bf007a) (w 0x1da012c0351aa2 0x167c42740278052 0x1dfa00cc2950032 0x1f443f68d1d047e)) (q (w 0x2a437680b70032 0xa8c185802701da 0x62c67b805b01a2 0x30ec01280910a12) (w 0x35441df823703a2 0x14407780370076 0x123c01980db006a 0x6600680011266)))) (q (q (q (w 0x33dc00f812b0011 0x1424055805b1876 0x24cc06d801900fe 0x3240068051006a) (w 0x24cc01280c88013 0x4429e800100a2 0xd0a004c0090542 0x5640d28d95139a)) (q (w 0x354411b807702be 0xcc00080350e42 0x26064800901ba 0x1762006c03f00fd) (w 0xc008c03b006e 0x600980090002 0x403f853d08a1 0x606480130012))) (q (q (w 0x14f4028800d0191 0x6000800908a2 0x14ca001c0350a65 0x2ec02e40098026) (w 0x3846e2849f0196 0xd403080090002 0x4e29f8652801b 0x30ec4e840199b1a)) (q (w 0x4307842e804b 0x5e2013c03500ca 0x127c00f80190266 0x660308035004a) (w 0x1b1409f8401080d 0x206460f853f0dda 0x12342558463005e 0x642fc837d09ca))))) (q (q (q (q (w 0x9c21284290066 0x463580790822 0x284403280610012 0x6601a800d0616) (w 0x18404481d7093d 0x145402086b88053 0x100435f87490cb2 0x2e9c699802f880e)) (q (w 0x1741858019003e 0xa4012849f001a 0x1840008009006a 0x7e125802e8033) (w 0x15541c74029974e 0x1c244038a20805f 0x101c166812f0d2e 0x4fc3f64037820a))) (q (q (w 0xd2c13a8ba7006e 0x12c406c8081005e 0x4b439e80170c82 0xcc0eb8085093e) (w 0x18400480010c1e 0x99c00680350996 0x196201bc01900ce 0xb3409787310a96)) (q (w 0x14542ef8407174e 0x34cc0408267001a 0x9c06c860f0066 0x24012849f002e) (w 0xdc00c80610002 0x34ca003c007006a 0x362038ba7003e 0x1e00080070185)))) (q (q (q (w 0x36200bc60f0001 0xc003803b0092 0x1e9c26e40198002 0x2bfc1a8846f0c3a) (w 0x1f420085df063e 0x14544af86bd059a 0x19f45d38d33080e 0x64508800f0d02)) (q (w 0x75c24f828b0be2 0x183c0178c510066 0xf401d80d90102 0x18407780010a56) (w 0xd4265800700d2 0x1c5a00cc0030b5a 0x1a041598a0b141a 0x7e59e80c50cfe))) (q (q (w 0x9d406c8081005d 0x7a012c00100b2 0xcc5d38d350b12 0x142c0468546803f) (w 0x118c0d283830962 0x79c3a284c309d2 0x31416684170d02 0x2e9c6998659167a)) (q (w 0x3842038033003e 0x75c24f802501de 0xc03080010c1e 0x6400380350996) (w 0x15200fc0351422 0x400181d10026 0x79a001c035003e 0x2cf4062868109e6)))))) (q (q (q (q (q (w 0x1b2c4554013974e 0x14542ef8013139e 0x4f469840139a66 0xcc0b28a110cb2) (w 0xc20380130052 0x7c00b80331a66 0xd400380ef0032 0x1a001c0010186)) (q (w 0xc00080eb0022 0x1fc2a180768023 0x4e00080070022 0x3ac04740178a66) (w 0x7e0018d508033 0x34cc33e82cd0361 0x101c508800f174e 0x183c11b81330066))) (q (q (w 0x1c07780e11aa2 0x4c0008003002e 0x1640228018801f 0x3c00f81d1001a) (w 0x400b80130022 0x40618003000e 0x430180010c22 0x18407581928007)) (q (w 0xc02680430002 0xc06e802d0012 0x1e00080c30002 0x37400080db0059) (w 0x406180070006 0x2001ca010003 0x1f3c00040079a7e 0x13bc2ee89628013)))) (q (q (q (w 0x349a006c583195a 0xd24006801b1822 0x30bc5b588df106a 0xc070800100da) (w 0x1c2c1808b0012 0x452980030c06 0x265298000800f 0x1c006ca4d0001)) (q (w 0x3e3018002800f 0x4644788351395 0x92423882d10ced 0x4c0b6878e8027) (w 0x89430780330022 0x3c2fd88df0452 0x2dac003800300da 0x3400087cf0002))) (q (q (w 0x1e0008a010c22 0x35c006c187018d 0x32008c0070162 0x1a006c0070162) (w 0x32c418a40179746 0x88c00940198066 0x1c42fd878f12f2 0x21546bb800d0042)) (q (w 0x237c30788cd08d6 0x280469f80070c06 0x234430880010b52 0x16a40048a1d1402) (w 0x53c3b440138002 0x2cdc4bc87b50472 0x35dc01088e10bf6 0x8c30188df10aa))))) (q (q (q (q (w 0x183c466846b0026 0x1c30188df143a 0x234450080091a7e 0x12a009c0010b52) (w 0x11c46787b50972 0x23342358013007e 0x234430188df0c1e 0x169c0038a011006)) (q (w 0x4e00085a90b46 0x2d200dc0390021 0x2a5c1ab8af305c2 0x56c638805d00be) (w 0x180c07080190012 0xe400680710162 0x4c00d8001000e 0x260008d3f0006))) (q (q (w 0x6e21882e109ed 0xd7200fc0170011 0x15bc00d8b7104c6 0x180c00c84af0ae2) (w 0x2804529803900a6 0x7c0028151018e 0x240ad81570072 0x34fc00380130002)) (q (w 0x183c50040058002 0x101400c40098002 0xfc004805302ae 0xe40038001000a) (w 0x184c00840058026 0x1c0ae80048013 0x20c2e08a528023 0x141c015856f0332)))) (q (q (q (w 0x44638805f0126 0x2a5c0ea80b50136 0x2c0028001001a 0x17a009c0070012) (w 0x2c00980e51bbe 0x120a005c0070012 0x233c03188df082e 0x294c2d48a1d0a4a)) (q (w 0x45008603052a 0x4e0578033000a 0x20d40318b8911bd 0x16a450e8a010c06) (w 0x30418580131ae6 0x3401980110296 0x2c00480070002 0x3940c3805e8013))) (q (q (w 0xc4050814a8017 0x2453e80070016 0x140038153000e 0x224c5dd88a08013) (w 0xa543c488a30892 0x40048d3e8017 0x2c02006c0170013 0x16a450e88df00c6)) (q (w 0x191431f830b0bba 0xcc52985830a4a 0x140078295001a 0x1b3458040138002) (w 0x287446f80630bf6 0x40a980130b52 0xa540068033000a 0x469f8007001e))))))) (q (q (q (w 0x2600380090046 0x2400381590009 0x360af80068013 0x15da004c009000a) (w 0xf0c55685e700d2 0x294c2fe85830a4a 0x2401f80430002 0x4e002800f000e)) (q (w 0x26ca005c00b0039 0x237c47088cf0472 0x2c2d487b50ed2 0x4c6e98047007e) (w 0x240008011001e 0x5640008d3f000e 0x140068005000e 0xa80030186))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h7 h55 h59 h61 h80 h95 h103 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3992,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),Z2031,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u1 Z420 1),Z4060,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,Z2254,Z3463⟩,⟨⟨Z630,Z4129,Z630,Z630⟩,(R (R Z1495 u95 95) u125 125),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3759⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R Z1745 u66 66) 98),Z2776,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4012,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),Z2089,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z471,Z4077,Z471,Z471⟩,(R u82 Z1329 82),Z2307,Z3559⟩,⟨⟨Z659,Z4145,Z659,Z659⟩,Z1516,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨(R u82 Z914 82),(R u34 Z1815 34),(R u63 (R u55 Z2820 55) 63),Z3938⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4028,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1200,(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z529,Z4097,Z529,Z529⟩,Z1394,Z2341,Z3616⟩,⟨⟨Z722,Z4161,Z722,Z722⟩,Z1547,Z2630,Z3864⟩,⟨Z967,Z1898,(R (R Z2909 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4044,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1229,(R u123 Z2204 123),Z3341⟩,⟨⟨Z562,(R Z4113 u103 103),Z562,Z562⟩,Z1432,Z2364,Z3704⟩,⟨(R u80 Z814 80),(R u34 (R u1 Z1669 1) 34),Z2699,Z3902⟩,⟨Z1023,(R u98 Z1943 98),Z2968,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1088 18),Z2054,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u1 Z426 1),Z4064,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1287,Z2262,Z3489⟩,⟨⟨Z643,Z4133,Z643,Z643⟩,(R (R Z1499 u95 95) u125 125),(R u80 Z2479 80),Z3764⟩,⟨(R u82 (R u65 Z864 65) 82),Z1763,Z2787,Z3925⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4016,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u55 (R u7 Z1148 7) 55),Z2103,Z3111⟩,⟨⟨Z497,Z4081,Z497,Z497⟩,Z1341,(R (R Z2325 u111 111) u125 125),Z3574⟩,⟨⟨Z665,Z4149,Z665,Z665⟩,Z1532,(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨Z926,(R u98 Z1836 98),(R u63 (R u55 Z2826 55) 63),Z3942⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4032,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1212,(R u98 Z2157 98),(R Z3229 u128 128)⟩,⟨⟨Z533,Z4101,Z533,Z533⟩,Z1399,Z2345,Z3632⟩,⟨⟨(R u80 Z751 80),Z4165,(R u80 Z751 80),(R u80 Z751 80)⟩,(R (R Z1627 u16 16) u31 31),Z2647,Z3874⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4048,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1236,Z2228,Z3417⟩,⟨⟨(R Z588 u16 16),Z4117,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1439,Z2369,Z3719⟩,⟨(R u80 Z818 80),(R u98 (R u65 Z1695 65) 98),Z2706,(R Z3906 u103 103)⟩,⟨Z1053,(R u7 Z1962 7),Z2978,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),Z2064,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u65 Z446 65),Z4068,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),Z2269,Z3498⟩,⟨⟨Z650,Z4137,Z650,Z650⟩,Z1503,Z2511,Z3774⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1793 u103 103),Z2802,Z3929⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4020,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2117,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z513,Z4086,Z513,Z513⟩,(R (R Z1364 u31 31) u59 59),Z2329,Z3589⟩,⟨⟨Z678,Z4153,Z678,Z678⟩,Z1536,(R u55 Z2601 55),Z3841⟩,⟨Z949,(R u98 Z1840 98),(R u55 Z2865 55),Z3946⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4036,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1217,Z2166,Z3321⟩,⟨⟨Z544,(R Z4105 u103 103),Z544,Z544⟩,Z1404,Z2354,Z3639⟩,⟨(R u80 Z806 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2670,Z3879⟩,⟨Z995,(R u34 Z1917 34),(R u123 Z2940 123),Z3964⟩⟩,⟨⟨⟨Z353,Z4052,Z353,Z353⟩,Z1251,Z2233,Z3437⟩,⟨⟨Z620,Z4121,Z620,Z620⟩,(R (R Z1469 u31 31) u61 61),Z2375,Z3733⟩,⟨(R u80 Z822 80),(R u98 Z1731 98),Z2745,Z3912⟩,⟨Z1065,(R u55 (R u7 Z1974 7) 55),Z2998,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4008,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1115 82),Z2080,Z3087⟩,⟨⟨(R u65 Z452 65),Z4073,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1319 82),(R (R Z2297 u47 47) u61 61),Z3521⟩,⟨⟨Z654,Z4141,Z654,Z654⟩,Z1510,Z2539,Z3799⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R u63 (R u55 Z2811 55) 63),Z3934⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4024,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1190,(R u34 Z2128 34),Z3221⟩,⟨⟨Z522,Z4093,Z522,Z522⟩,(R u123 Z1382 123),Z2333,Z3596⟩,⟨⟨(R u80 Z700 80),Z4157,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1541,(R u123 Z2622 123),Z3859⟩,⟨Z962,Z1866,Z2901,Z3951⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4040,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1225,(R (R Z2193 u47 47) u59 59),Z3328⟩,⟨⟨Z555,(R Z4109 u103 103),Z555,Z555⟩,Z1413,Z2359,Z3670⟩,⟨(R u80 Z810 80),(R (R Z1654 u95 95) u128 128),Z2690,Z3897⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),(R u123 Z2953 123),Z3968⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1267,Z2243,Z3456⟩,⟨⟨Z625,Z4125,Z625,Z625⟩,Z1478,Z2435,Z3741⟩,⟨(R u80 Z827 80),(R u98 Z1737 98),(R Z2751 u125 125),Z3916⟩,⟨Z1072,Z2016,Z3012,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3993 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1082 18),Z2034,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u1 Z421 1),Z4061,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1283,Z2255,Z3465⟩,⟨⟨Z632,Z4130,Z632,Z632⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2461 u16 16) u64 64),Z3760⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,Z2781,Z3922⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u55 Z1136 55),Z2091,(R u123 Z3101 123)⟩,⟨⟨Z472,Z4078,Z472,Z472⟩,(R u82 Z1331 82),Z2309,Z3560⟩,⟨⟨Z660,Z4146,Z660,Z660⟩,Z1527,(R u98 (R u82 Z2577 82) 98),Z3820⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),(R u63 (R u55 Z2821 55) 63),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4029,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1202,(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z530,Z4098,Z530,Z530⟩,Z1395,Z2342,Z3618⟩,⟨⟨Z724,Z4162,Z724,Z724⟩,Z1551,(R u123 Z2635 123),Z3866⟩,⟨Z970,(R Z1900 u103 103),(R (R Z2910 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4045,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1231,Z2223,Z3384⟩,⟨⟨Z564,Z4114,Z564,Z564⟩,Z1433,Z2365,Z3706⟩,⟨(R u80 Z815 80),(R u98 (R u65 Z1689 65) 98),Z2700,Z3903⟩,⟨Z1038,(R u98 Z1948 98),Z2969,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3997,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),Z2056,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u65 Z434 65),Z4065,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,Z2265,Z3491⟩,⟨⟨Z645,Z4134,Z645,Z645⟩,Z1500,(R (R Z2482 u111 111) u128 128),Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),Z1764,Z2788,Z3926⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4017,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1156,Z2109,(R Z3123 u128 128)⟩,⟨⟨(R Z507 u66 66),Z4082,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1344,(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨⟨Z666,Z4150,Z666,Z666⟩,Z1533,Z2594,Z3835⟩,⟨Z937,(R u98 Z1837 98),(R u55 Z2829 55),Z3943⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4033,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1213,(R u98 Z2160 98),Z3317⟩,⟨⟨Z536,Z4102,Z536,Z536⟩,Z1400,Z2348,Z3633⟩,⟨⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z4166,(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,(R (R Z1628 u31 31) u64 64),Z2652,Z3875⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4049,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1242,Z2229,Z3424⟩,⟨⟨(R Z590 u16 16),Z4118,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1442,Z2370,Z3722⟩,⟨(R u80 Z819 80),(R u34 Z1719 34),Z2732,Z3907⟩,⟨Z1058,(R u55 Z1964 55),Z2991,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4005,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1107 82),Z2067,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u65 Z447 65),Z4069,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1303 18),Z2270,Z3500⟩,⟨⟨Z651,Z4138,Z651,Z651⟩,Z1504,Z2525,Z3793⟩,⟨(R u82 Z902 82),(R Z1794 u103 103),Z2804,Z3930⟩⟩,⟨⟨⟨Z147,Z4021,Z147,Z147⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2119 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z516,Z4090,Z516,Z516⟩,(R (R Z1366 u31 31) u59 59),Z2330,Z3591⟩,⟨⟨(R Z693 u16 16),Z4154,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1538,(R u55 Z2606 55),Z3849⟩,⟨Z950,(R u98 Z1841 98),(R u55 Z2866 55),Z3948⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4037,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1218,Z2170,Z3323⟩,⟨⟨Z546,(R Z4106 u103 103),Z546,Z546⟩,Z1406,Z2356,Z3641⟩,⟨(R u80 Z807 80),Z1643,Z2678,Z3881⟩,⟨(R u82 Z997 82),(R u34 Z1918 34),(R u123 Z2941 123),Z3965⟩⟩,⟨⟨⟨(R u7 Z363 7),(R Z4053 u103 103),(R u7 Z363 7),(R u7 Z363 7)⟩,Z1259,Z2235,Z3439⟩,⟨⟨Z621,Z4122,Z621,Z621⟩,(R (R Z1470 u31 31) u61 61),Z2377,Z3735⟩,⟨(R u80 Z823 80),(R u98 Z1732 98),(R (R Z2747 u119 119) u125 125),Z3913⟩,⟨Z1069,(R u55 (R u7 Z1977 7) 55),Z3003,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4009,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1120 82),Z2083,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,(R u82 Z1322 82),(R (R Z2299 u47 47) u61 61),Z3524⟩,⟨⟨Z656,Z4142,Z656,Z656⟩,Z1513,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),(R u63 (R u55 Z2814 55) 63),Z3935⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4025,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1196,(R u34 Z2131 34),Z3222⟩,⟨⟨Z524,Z4094,Z524,Z524⟩,(R u123 Z1383 123),Z2335,Z3613⟩,⟨⟨(R u80 Z701 80),Z4158,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1542,Z2624,Z3860⟩,⟨Z964,Z1867,Z2904,Z3952⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4041,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1226,(R (R Z2195 u47 47) u59 59),Z3333⟩,⟨⟨Z556,(R Z4110 u103 103),Z556,Z556⟩,Z1421,Z2361,Z3690⟩,⟨(R u80 Z811 80),(R u34 (R u1 Z1663 1) 34),Z2691,Z3899⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),(R Z2963 u125 125),(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4057,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1268,Z2247,Z3458⟩,⟨⟨Z626,Z4126,Z626,Z626⟩,Z1481,(R (R Z2456 u47 47) u64 64),Z3745⟩,⟨(R u80 Z829 80),(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z3917⟩,⟨Z1074,Z2019,Z3013,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3994 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),Z2051,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u1 Z423 1),Z4062,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1285,Z2257,Z3467⟩,⟨⟨Z633,Z4131,Z633,Z633⟩,(R (R Z1497 u95 95) u125 125),Z2472,Z3762⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,Z2782,Z3923⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4014,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u55 (R u7 Z1139 7) 55),Z2097,(R u123 Z3105 123)⟩,⟨⟨(R Z483 u2 2),(R Z4079 u103 103),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1332 82),Z2311,Z3564⟩,⟨⟨Z663,Z4147,Z663,Z663⟩,Z1528,(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨Z917,(R u98 Z1827 98),(R u63 (R u55 Z2823 55) 63),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4030,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1205,(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z531,Z4099,Z531,Z531⟩,Z1397,Z2343,Z3619⟩,⟨⟨(R u7 Z735 7),Z4163,(R u7 Z735 7),(R u7 Z735 7)⟩,Z1552,(R u123 Z2640 123),Z3868⟩,⟨(R u18 Z971 18),(R Z1901 u103 103),Z2912,Z3958⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4046,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1234,Z2224,Z3385⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,Z1437,Z2367,Z3716⟩,⟨(R u80 Z816 80),(R u98 (R u65 Z1692 65) 98),(R u55 Z2701 55),Z3904⟩,⟨Z1046,(R u98 Z1950 98),Z2971,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),Z2057,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u65 Z440 65),Z4066,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1290 18),Z2266,Z3495⟩,⟨⟨Z647,Z4135,Z647,Z647⟩,Z1501,Z2488,Z3769⟩,⟨(R u18 Z890 18),Z1769,Z2793,Z3927⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1177 u95 95) u119 119),Z2112,Z3177⟩,⟨⟨(R Z510 u66 66),Z4084,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1362 u31 31),(R Z2327 u125 125),Z3578⟩,⟨⟨Z669,Z4151,Z669,Z669⟩,Z1534,Z2598,Z3837⟩,⟨Z940,(R u98 Z1838 98),Z2859,Z3944⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4034,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1215,(R u98 Z2161 98),Z3318⟩,⟨⟨Z539,(R Z4103 u103 103),Z539,Z539⟩,Z1401,Z2349,Z3635⟩,⟨⟨(R u80 Z804 80),Z4167,(R u80 Z804 80),(R u80 Z804 80)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2655,Z3876⟩,⟨(R u18 Z983 18),(R u34 Z1912 34),(R (R Z2935 u59 59) u61 61),Z3962⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4050,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1247,Z2230,Z3427⟩,⟨⟨Z615,Z4119,Z615,Z615⟩,Z1444,Z2371,Z3724⟩,⟨(R u80 Z820 80),(R u34 (R Z1729 u2 2) 34),Z2733,Z3908⟩,⟨Z1063,(R u55 (R u7 Z1968 7) 55),Z2992,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4006,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1109 82),Z2070,(R u123 Z3068 123)⟩,⟨⟨(R u65 Z449 65),Z4070,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1311,Z2276,Z3505⟩,⟨⟨Z652,Z4139,Z652,Z652⟩,Z1506,Z2537,Z3794⟩,⟨(R u82 Z903 82),Z1799,Z2805,Z3931⟩⟩,⟨⟨⟨Z176,(R Z4022 u103 103),Z176,Z176⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2122 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z518,Z4091,Z518,Z518⟩,(R (R Z1367 u31 31) u59 59),Z2331,Z3593⟩,⟨⟨(R Z694 u16 16),Z4155,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1539,(R u55 Z2607 55),Z3854⟩,⟨Z960,Z1852,(R u55 Z2869 55),(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z249,(R Z4038 u103 103),Z249,Z249⟩,Z1223,Z2174,Z3325⟩,⟨⟨Z550,(R Z4107 u103 103),Z550,Z550⟩,Z1407,Z2357,Z3651⟩,⟨(R u80 Z808 80),(R u80 Z1644 80),Z2679,Z3895⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R u123 Z2942 123),Z3966⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4054,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1260,Z2240,Z3445⟩,⟨⟨Z622,Z4123,Z622,Z622⟩,(R (R Z1471 u31 31) u61 61),Z2380,Z3737⟩,⟨(R u80 Z824 80),(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z3914⟩,⟨Z1070,Z2011,Z3004,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4010,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1129,Z2086,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z459,Z4075,Z459,Z459⟩,(R u82 Z1323 82),(R (R Z2300 u47 47) u61 61),Z3546⟩,⟨⟨Z657,Z4143,Z657,Z657⟩,Z1514,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u82 Z910 82),(R u34 Z1812 34),(R u63 (R u55 Z2815 55) 63),Z3936⟩⟩,⟨⟨⟨Z194,Z4026,Z194,Z194⟩,Z1197,(R u34 Z2135 34),Z3223⟩,⟨⟨Z525,Z4095,Z525,Z525⟩,(R u123 Z1387 123),Z2337,Z3614⟩,⟨⟨(R u80 Z713 80),Z4159,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1545,(R u123 Z2628 123),Z3861⟩,⟨Z965,Z1875,(R (R Z2906 u119 119) u128 128),Z3954⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4042,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1227,(R (R Z2196 u47 47) u59 59),Z3337⟩,⟨⟨Z557,(R Z4111 u103 103),Z557,Z557⟩,Z1423,Z2362,Z3697⟩,⟨(R u80 Z812 80),(R u34 (R u1 Z1666 1) 34),Z2692,Z3900⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),Z2965,Z3970⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4058,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1273,Z2250,Z3460⟩,⟨⟨Z627,Z4127,Z627,Z627⟩,Z1490,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),Z2753,Z3918⟩,⟨Z1075,Z2020,Z3015,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1087 18),Z2053,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u1 Z424 1),Z4063,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1286,Z2261,Z3488⟩,⟨⟨Z634,Z4132,Z634,Z634⟩,(R Z1498 u125 125),(R u80 Z2476 80),Z3763⟩,⟨(R u82 (R u65 Z862 65) 82),Z1754,Z2783,Z3924⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4015,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u55 Z1142 55),Z2102,(R u123 Z3106 123)⟩,⟨⟨(R Z484 u2 2),(R Z4080 u103 103),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1337,(R (R Z2323 u111 111) u125 125),Z3572⟩,⟨⟨Z664,Z4148,Z664,Z664⟩,Z1530,(R u98 (R u82 Z2586 82) 98),Z3824⟩,⟨Z922,(R u98 Z1828 98),(R u63 (R u55 Z2824 55) 63),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4031,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1210,(R u98 Z2154 98),(R Z3228 u125 125)⟩,⟨⟨Z532,Z4100,Z532,Z532⟩,Z1398,Z2344,Z3620⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4164,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1617,(R Z2643 u119 119),Z3873⟩,⟨(R u18 Z972 18),Z1905,Z2922,Z3959⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4047,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1235,Z2226,Z3412⟩,⟨⟨Z575,Z4116,Z575,Z575⟩,Z1438,Z2368,Z3718⟩,⟨(R u80 Z817 80),(R u98 (R u65 Z1694 65) 98),(R u55 Z2704 55),Z3905⟩,⟨Z1051,(R u55 Z1961 55),Z2972,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3999,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1095 18),(R Z2059 u103 103),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u65 Z443 65),(R Z4067 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),Z2267,Z3496⟩,⟨⟨Z648,Z4136,Z648,Z648⟩,Z1502,Z2499,Z3773⟩,⟨(R u18 Z894 18),Z1782,Z2794,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4019,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1178 u71 71) u119 119),Z2114,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,Z1535,(R u55 Z2600 55),Z3840⟩,⟨Z948,(R u98 Z1839 98),(R u55 Z2860 55),Z3945⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4035,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1216,(R u98 Z2163 98),Z3319⟩,⟨⟨Z543,(R Z4104 u103 103),Z543,Z543⟩,Z1403,Z2351,Z3637⟩,⟨(R u80 Z805 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2656,Z3878⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4051,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1248,Z2231,Z3432⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,Z1447,Z2374,Z3730⟩,⟨(R u80 Z821 80),(R u98 Z1730 98),Z2736,Z3909⟩,⟨Z1064,(R u55 Z1970 55),Z2997,Z3980⟩⟩⟩,⟨⟨⟨⟨Z88,Z4007,Z88,Z88⟩,(R u82 Z1113 82),Z2076,Z3071⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1316 82),Z2285,Z3510⟩,⟨⟨Z653,Z4140,Z653,Z653⟩,Z1508,Z2538,Z3795⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R u63 (R u55 Z2808 55) 63),Z3933⟩⟩,⟨⟨⟨Z185,Z4023,Z185,Z185⟩,Z1182,(R u34 Z2125 34),Z3220⟩,⟨⟨Z519,Z4092,Z519,Z519⟩,Z1381,Z2332,Z3595⟩,⟨⟨(R Z695 u16 16),Z4156,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1540,(R u55 Z2613 55),Z3858⟩,⟨Z961,Z1854,Z2898,Z3950⟩⟩,⟨⟨⟨Z261,Z4039,Z261,Z261⟩,Z1224,(R (R Z2191 u47 47) u59 59),Z3327⟩,⟨⟨Z551,(R Z4108 u103 103),Z551,Z551⟩,Z1412,Z2358,Z3661⟩,⟨(R u80 Z809 80),(R u80 Z1646 80),Z2680,Z3896⟩,⟨(R u82 Z1000 82),(R u34 Z1924 34),Z2947,Z3967⟩⟩,⟨⟨⟨Z406,Z4055,Z406,Z406⟩,Z1262,Z2242,Z3452⟩,⟨⟨Z624,Z4124,Z624,Z624⟩,(R (R Z1473 u31 31) u61 61),Z2381,Z3739⟩,⟨(R u80 Z825 80),(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z3915⟩,⟨Z1071,Z2013,Z3010,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4011,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1130,Z2088,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z460,Z4076,Z460,Z460⟩,(R u82 Z1325 82),(R (R Z2302 u47 47) u61 61),Z3553⟩,⟨⟨Z658,Z4144,Z658,Z658⟩,Z1515,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),(R u63 (R u55 Z2817 55) 63),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4027,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1199,(R u34 Z2137 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z528,Z4096,Z528,Z528⟩,(R Z1388 u95 95),Z2339,Z3615⟩,⟨⟨Z716,Z4160,Z716,Z716⟩,Z1546,(R u123 Z2629 123),Z3863⟩,⟨Z966,Z1886,(R (R Z2907 u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4043,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1228,(R u123 Z2199 123),Z3339⟩,⟨⟨Z558,(R Z4112 u103 103),Z558,Z558⟩,Z1425,Z2363,Z3703⟩,⟨(R u80 Z813 80),(R u34 (R u1 Z1668 1) 34),Z2697,Z3901⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),Z2966,Z3971⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4059,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,Z2252,Z3462⟩,⟨⟨Z628,Z4128,Z628,Z628⟩,(R Z1494 u95 95),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),Z2762,Z3919⟩,⟨Z1076,Z2021,Z3016,Z3988⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
