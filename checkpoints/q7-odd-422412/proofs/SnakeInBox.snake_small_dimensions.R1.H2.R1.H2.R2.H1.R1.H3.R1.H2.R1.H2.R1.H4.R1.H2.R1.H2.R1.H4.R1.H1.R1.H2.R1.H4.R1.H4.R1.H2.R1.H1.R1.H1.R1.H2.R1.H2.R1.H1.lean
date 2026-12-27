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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3342701) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1384611) (lf 138553498501216) (lf 1384611) (lf 1384611)) (lf 680003) (lf 6913024071)) (node (node (lf 5301739527) (lf 131951596797976) (lf 5301739527) (lf 5301739527)) (lf 3288702989) (lf 14832738507) (lf 647215)) (node (node (lf 118207768879251) (lf 15704809578) (lf 118207768879251) (lf 118207768879251)) (lf 102816485367955) (lf 1761367) (lf 136905641238745)) (node (node (lf 8043492070650799079562) (lf 126456722931776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 9150449853405433495704) (lf 68725718605853) (lf 3359031))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 136354877866086) (lf 127005338443943) (lf 127005338443943)) (lf 1876181) (lf 108807456308923179341512744)) (node (node (lf 114361021636744) (lf 123155772080156) (lf 114361021636744) (lf 114361021636744)) (lf 3288719399) (lf 62128917192783) (lf 1990771)) (node (node (lf 1253401) (lf 119858445107246) (lf 1253401) (lf 1253401)) (lf 12148170901) (lf 53332287348761) (lf 1139544861982818492)) (node (node (lf 121508719730837) (lf 15436636262) (lf 121508719730837) (lf 121508719730837)) (lf 35738222026805) (lf 139103053766861) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 95667175669776) (lf 92919001391241) (lf 92919001391241)) (lf 11879653543) (lf 7047094345) (lf 130307900334251)) (node (node (lf 10403111059) (lf 117658348077086) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 63228026200147) (lf 68727597867093)) (node (node (lf 1269787) (lf 119858981978166) (lf 1269787) (lf 1269787)) (lf 100617327796375) (lf 136904298930389) (lf 3195157)) (node (node (lf 18144022470681) (lf 15435874382) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021045) (lf 53332555800609) (lf 3359063))) (node (node (node (lf 10403029131) (lf 85772107743256) (lf 10403029131) (lf 10403029131)) (lf 102815948431499) (lf 1663051) (lf 139104127639725)) (node (node (lf 954862087519248530) (lf 12885426211) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607913) (lf 6241820755) (lf 1990887)) (node (node (lf 87421711769739) (lf 123157785346106) (lf 87421711769739) (lf 87421711769739)) (lf 66524816023577) (lf 121510733439179) (lf 3178789)) (node (node (lf 35736342700049) (lf 123159932829786) (lf 35736342700049) (lf 35736342700049)) (lf 35738222010417) (lf 8634112179769926238370) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 1482921) (lf 15705350250) (lf 1482921) (lf 1482921)) (lf 1728707) (lf 128108608643239)) (node (node (lf 5301854219) (lf 86871887822876) (lf 5301854219) (lf 5301854219)) (lf 11879686315) (lf 14027432077) (lf 7584161873)) (node (node (lf 100615582834823) (lf 16241680498) (lf 100615582834823) (lf 100615582834823)) (lf 133603213598867) (lf 1540279456911376406) (lf 1711436585663037532)) (node (node (lf 33537319477275) (lf 136352327729216) (lf 33537319477275) (lf 33537319477275)) (lf 1414163272302936090) (lf 53332555702301) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 136355146301546) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687899719) (lf 136905372803273)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (lf 385067) (lf 101553901283135817486237712) (lf 1666395641519685682)) (node (node (lf 84122774184073) (lf 126455514972206) (lf 84122774184073) (lf 84122774184073)) (lf 16443187381) (lf 66526963769417) (lf 3227907)) (node (node (lf 990895282651873420) (lf 16107724912) (lf 990895282651873420) (lf 990895282651873420)) (lf 33539064504349) (lf 123709890928797) (lf 3260741))) (node (node (node (lf 900812294115631238) (lf 13087408144) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416589993) (lf 99135754527527676485877768) (lf 129758144512170)) (node (node (lf 14161240211) (lf 126454441230366) (lf 14161240211) (lf 14161240211)) (lf 97318524526737) (lf 102157552558725185994768402) (lf 139104664576213)) (node (node (lf 32437539397651) (lf 126456051843126) (lf 32437539397651) (lf 32437539397651)) (lf 1515577) (lf 123709622395033) (lf 3375385)) (node (node (lf 18144022437905) (lf 16643981390) (lf 18144022437905) (lf 18144022437905)) (lf 106115557138589) (lf 1585320401323032608) (lf 3539287))) (node (node (node (lf 42333143965709) (lf 100065759117336) (lf 42333143965709) (lf 42333143965709)) (lf 129204361715851) (lf 129207314784459) (lf 8855504637150434525356)) (node (node (lf 47832447000599) (lf 639011) (lf 47832447000599) (lf 47832447000599)) (lf 8855234388183685070992) (lf 6241820693) (lf 1892535)) (node (node (lf 120407060603027) (lf 128655343566906) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184567) (lf 990912328639266970) (lf 3326245)) (node (node (lf 1335331) (lf 128657491050586) (lf 1335331) (lf 1335331)) (lf 1441187618913452064) (lf 860261) (lf 3195235)))) (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 1876149) (lf 16242221170) (lf 1876149) (lf 1876149)) (lf 1646787) (lf 15504007367)) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 5436465223) (lf 132507057660081)) (node (node (lf 118208171532435) (lf 16912769148) (lf 118208171532435) (lf 118208171532435)) (lf 8929061901273685835922) (lf 14564384919) (lf 139104664527069)) (node (node (lf 86322065875085) (lf 14362001475) (lf 86322065875085) (lf 86322065875085)) (lf 102816351084699) (lf 105180088500219139439820828) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 118210990497927) (lf 9150666052578913616040)) (node (node (lf 5570224147) (lf 10603487262) (lf 5570224147) (lf 5570224147)) (lf 11812593834) (lf 132506252353737) (lf 16443662515)) (node (node (lf 101715094446217) (lf 136351119769646) (lf 101715094446217) (lf 101715094446217)) (lf 9002857885867424759956) (lf 123709622509781) (lf 3350935)) (node (node (lf 2080595991) (lf 16644595832) (lf 2080595991) (lf 2080595991)) (lf 35738221912093) (lf 139103053717661) (lf 3342663))) (node (node (node (lf 106507) (lf 123154966773776) (lf 106507) (lf 106507)) (lf 15637881001) (lf 13490512009) (lf 1941613)) (node (node (lf 29139004497941) (lf 136350046027806) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 120410819158163) (lf 139104664330421)) (node (node (lf 50031738724379) (lf 136351656640566) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 8265118743802991411352) (lf 3391773)) (node (node (lf 53328528793617) (lf 14362124374) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472861) (lf 15101296856) (lf 3440987))) (node (node (node (lf 95118293049483) (lf 13087473688) (lf 95118293049483) (lf 95118293049483)) (lf 8633913990596238000266) (lf 1679437) (lf 925799)) (node (node (lf 30238650327047) (lf 14630469667) (lf 30238650327047) (lf 30238650327047)) (lf 63225878454323) (lf 16443416787) (lf 66528305946681)) (node (node (lf 102815008776339) (lf 138550948364346) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 120410617757850) (lf 3244331)) (node (node (lf 811043) (lf 138553095848026) (lf 811043) (lf 811043)) (lf 106115490054320) (lf 1908965) (lf 3342691)))) (node (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 16913309820) (lf 56628540153895) (lf 56628540153895)) (lf 1745097) (lf 1908841)) (node (node (lf 114910844559501) (lf 13087506460) (lf 114910844559501) (lf 114910844559501)) (lf 15906349229) (lf 647239) (lf 1085497268139327664)) (node (node (lf 118209782145159) (lf 11677491246) (lf 118209782145159) (lf 118209782145159)) (lf 4094107701) (lf 53332287348821) (lf 139104597409980)) (node (node (lf 121506572230797) (lf 15033172035) (lf 121506572230797) (lf 121506572230797)) (lf 103366643761306) (lf 139103322218715) (lf 3408193))) (node (node (node (lf 84122371432583) (lf 83572547584016) (lf 84122371432583) (lf 84122371432583)) (lf 3825606697) (lf 1035937878814244998) (lf 59930565173323)) (node (node (lf 10134659219) (lf 102265185058846) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 1008921229187940496) (lf 2007157)) (node (node (lf 972878684850667668) (lf 12214362166) (lf 972878684850667668) (lf 972878684850667668)) (lf 1396146674501828646) (lf 136904298930391) (lf 3383707)) (node (node (lf 10671571094) (lf 14630469710) (lf 10671571094) (lf 10671571094)) (lf 106115557187757) (lf 9298167940976811344028) (lf 3211601))) (node (node (node (lf 614411) (lf 131951059927056) (lf 614411) (lf 614411)) (lf 90068884478223274941366282) (lf 15638143177) (lf 139104396091627)) (node (node (lf 117108257235091) (lf 12214255651) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 8929188018558074372242) (lf 2040051)) (node (node (lf 50031738740763) (lf 13087752250) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136281) (lf 1558296054712647754) (lf 3408159)) (node (node (lf 53328528777241) (lf 131955757547606) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401697964) (lf 1859683) (lf 3318163))) (node (node (node (lf 112711552966797) (lf 123155503644696) (lf 112711552966797) (lf 112711552966797)) (lf 4094009387) (lf 5436448781) (lf 876623)) (node (node (lf 84022336846697872777953286) (lf 1876131) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 92484965266054652776169490) (lf 16443482325) (lf 1693419987324829752)) (node (node (lf 120409073901723) (lf 117660629778496) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 68725987057755) (lf 3162419)) (node (node (lf 1859747) (lf 128657893703776) (lf 1859747) (lf 1859747)) (lf 12953518256) (lf 7047274595) (lf 3309929))))) (node (node (node (node (node (lf 1138823) (lf 3211631) (lf 1138823) (lf 1138823)) (node (lf 1417379) (lf 15435874405) (lf 1417379) (lf 1417379)) (lf 811075) (lf 6913024039)) (node (node (lf 3154370577) (lf 133051108442136) (lf 3154370577) (lf 3154370577)) (lf 7315267629) (lf 15906480331) (lf 13503521123394619293742)) (node (node (lf 87421443301511) (lf 16107044899) (lf 87421443301511) (lf 87421443301511)) (lf 133603213615283) (lf 48934106587159) (lf 136905641107641)) (node (node (lf 8043618171440365453450) (lf 128655746220096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1531963) (lf 68725987057749) (lf 3408183))) (node (node (node (lf 2617434119) (lf 3506553) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 138553901154406) (lf 100617059360903) (lf 100617059360903)) (lf 1026937276964864194) (lf 136905372803303)) (node (node (lf 936845489248239752) (lf 15369207836) (lf 936845489248239752) (lf 936845489248239752)) (lf 3288719399) (lf 53331750412305) (lf 64329148424243)) (node (node (lf 48932092911641) (lf 123156980039726) (lf 48932092911641) (lf 48932092911641)) (lf 16443154611) (lf 66526426882121) (lf 3162371)) (node (node (lf 846763051944411276) (lf 15704342595) (lf 846763051944411276) (lf 846763051944411276)) (lf 35738222026797) (lf 121510733389981) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 100065222246416) (lf 110511187435657) (lf 110511187435657)) (lf 12416524455) (lf 5436416009) (lf 130307900137643)) (node (node (lf 12013723795) (lf 119857371365406) (lf 12013723795) (lf 12013723795)) (lf 62126769446953) (lf 63228026216531) (lf 68727597867061)) (node (node (lf 17044376608779) (lf 123157516910646) (lf 17044376608779) (lf 17044376608779)) (lf 12282388647) (lf 123709622493337) (lf 3277077)) (node (node (lf 18144022470673) (lf 15704342606) (lf 18144022470673) (lf 18144022470673)) (lf 103916399599773) (lf 53332555735073) (lf 3408215))) (node (node (node (lf 11476885643) (lf 86871619387416) (lf 11476885643) (lf 11476885643)) (lf 129205167038635) (lf 58829979639883) (lf 139104396091597)) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 7852433491) (lf 1990871)) (node (node (lf 102815008792731) (lf 12483076154) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974297) (lf 121510733439131) (lf 3195173)) (node (node (lf 53328528744465) (lf 14630559834) (lf 53328528744465) (lf 53328528744465)) (lf 35738222010401) (lf 8929260084949279064226) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 1876137) (lf 16107044965) (lf 1876137) (lf 1876137)) (lf 1859779) (lf 15638257863)) (node (node (lf 5301854215) (lf 10469269532) (lf 5301854215) (lf 5301854215)) (lf 12684992683) (lf 15906611405) (lf 7584161841)) (node (node (lf 118207768879239) (lf 16643981347) (lf 118207768879239) (lf 118207768879239)) (lf 8929061901273753084066) (lf 1540278906820018198) (lf 1711436585663037500)) (node (node (lf 51129505521691) (lf 138551351017536) (lf 51129505521691) (lf 51129505521691)) (lf 1414162721943142426) (lf 68725987057693) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 138554169589866) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 56630687948871) (lf 136905372803241)) (node (node (lf 3422724115) (lf 133051376877596) (lf 3422724115) (lf 3422724115)) (lf 385063) (lf 132506252353741) (lf 1666395090623021106)) (node (node (lf 101715094462613) (lf 128654538260526) (lf 101715094462613) (lf 101715094462613)) (lf 12685058197) (lf 66526963769369) (lf 3260675)) (node (node (lf 990895282651824268) (lf 16241279043) (lf 990895282651824268) (lf 990895282651824268)) (lf 33539064438813) (lf 139103322218701) (lf 3293509))) (node (node (node (lf 900812294652502150) (lf 9664315408) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879653513) (lf 14027399367) (lf 1062978719843958954)) (node (node (lf 14161436819) (lf 128653464518686) (lf 14161436819) (lf 14161436819)) (lf 132503030849709) (lf 102158438020455122562727954) (lf 139104664576181)) (node (node (lf 50029725442067) (lf 128655075131446) (lf 50029725442067) (lf 50029725442067)) (lf 35737953558581) (lf 136904298930329) (lf 3424537)) (node (node (lf 35736342749209) (lf 16912449614) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472885) (lf 1585320401054597152) (lf 3293529))) (node (node (node (lf 86321394720907) (lf 102264782405656) (lf 86321394720907) (lf 86321394720907)) (lf 129205167022219) (lf 129207314768011) (lf 9298226494919463764140)) (node (node (lf 30238650327059) (lf 1335374) (lf 30238650327059) (lf 30238650327059)) (lf 8855301943827363070096) (lf 7852433429) (lf 1761463)) (node (node (lf 102814874558603) (lf 131953878499386) (lf 102814874558603) (lf 102814874558603)) (lf 101717107875993) (lf 120960977617050) (lf 3162407)) (node (node (lf 319523) (lf 131956025983066) (lf 319523) (lf 319523)) (lf 1441187618913386528) (lf 893029) (lf 3228003)))) (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 1026919682631073954) (lf 16643981413) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 1679555) (lf 15504007335)) (node (node (lf 5436219409) (lf 102265050841116) (lf 5436219409) (lf 5436219409)) (lf 11879686285) (lf 663631) (lf 132506789224625)) (node (node (lf 100615985488007) (lf 100067235512366) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 14430036119) (lf 139104664527037)) (node (node (lf 103914386186389) (lf 14362894422) (lf 103914386186389) (lf 103914386186389)) (lf 846779546229620890) (lf 105181121517887267174711324) (lf 3522875))) (node (node (node (lf 891803995751907463) (lf 3506557) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 3288670247) (lf 136355683172466) (lf 3288670247) (lf 3288670247)) (lf 127007083520135) (lf 1925227)) (node (node (lf 3422773267) (lf 10940039198) (lf 3422773267) (lf 3422773267)) (lf 11812593830) (lf 123709085524113) (lf 134706483716275)) (node (node (lf 119309428007061) (lf 138550143057966) (lf 119309428007061) (lf 119309428007061)) (lf 1499191) (lf 136903762043093) (lf 3449251)) (node (node (lf 1288047087694594070) (lf 16912449603) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 68723839311917) (lf 139103053652125) (lf 3457353))) (node (node (node (lf 2885787659) (lf 15369109520) (lf 2885787659) (lf 2885787659)) (lf 15637749897) (lf 14564335817) (lf 68727060930667)) (node (node (lf 10182981059645553156114) (lf 138549069316126) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 106114751783057) (lf 133605361377491) (lf 9298276040563618513108)) (node (node (lf 32437673615379) (lf 138550679928886) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558553) (lf 9150562459341049888920) (lf 3490077)) (node (node (lf 53330676293663) (lf 15369683030) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971869) (lf 15101296848) (lf 3490139))) (node (node (node (lf 95118293082253) (lf 10201186328) (lf 95118293082253) (lf 95118293082253)) (lf 8633913991695749628042) (lf 5436448843) (lf 925775)) (node (node (lf 47830836371463) (lf 14631067738) (lf 47830836371463) (lf 47830836371463)) (lf 32439284424723) (lf 14832836821) (lf 1693419988130267224)) (node (node (lf 120407194820755) (lf 12885450816) (lf 120407194820755) (lf 120407194820755)) (lf 106115288604825) (lf 1810525) (lf 3309867)) (node (node (lf 1368227) (lf 15033213024) (lf 1368227) (lf 1368227)) (lf 106115490054320) (lf 1941733) (lf 3178857)))) (node (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 128658296356966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1876169) (lf 66528037642343)) (node (node (lf 96766755176584) (lf 10469621788) (lf 96766755176584) (lf 96766755176584)) (lf 15906218125) (lf 1712209) (lf 132506990543024)) (node (node (lf 6715326495144419672198) (lf 13087653934) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 93091568025198314593337364) (lf 66526426882133) (lf 139104597278908)) (node (node (lf 121508719730843) (lf 15033983072) (lf 121508719730843) (lf 121508719730843)) (lf 846779546229620890) (lf 123709890977949) (lf 3440961))) (node (node (node (lf 110510650499207) (lf 85771570872336) (lf 110510650499207) (lf 110510650499207)) (lf 7046832169) (lf 1646665) (lf 7181459531)) (node (node (lf 10403094675) (lf 105563719991326) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 1080978823225868432) (lf 68727597867123)) (node (node (lf 7969822186296669536392) (lf 13087719478) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146674501828630) (lf 123709622509721) (lf 3211535)) (node (node (lf 1302682) (lf 15033172046) (lf 1302682) (lf 1302682)) (lf 106115557187741) (lf 9298167940976811278492) (lf 3162451))) (node (node (node (lf 2885902347) (lf 133050571571216) (lf 2885902347) (lf 2885902347)) (lf 102816082665643) (lf 14564270217) (lf 132507057873101)) (node (node (lf 99516339626131) (lf 12215148598) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 8929206032956583854226) (lf 2040039)) (node (node (lf 50031738707987) (lf 12482887738) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542169) (lf 1558296054712647706) (lf 3440927)) (node (node (lf 35736342732817) (lf 133055269191766) (lf 35736342732817) (lf 35736342732817)) (lf 9298010295745849426076) (lf 63229100089443) (lf 3375457))) (node (node (node (lf 918828891648401546) (lf 15369175064) (lf 918828891648401546) (lf 918828891648401546)) (lf 3020251149) (lf 7315628109) (lf 876591)) (node (node (lf 84023517546404981246148614) (lf 15435874339) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 92487031301390908245950482) (lf 14832803989) (lf 16712114361)) (node (node (lf 120409073868947) (lf 119859653066816) (lf 120409073868947) (lf 120409073868947)) (lf 9150449853405433594024) (lf 53332555816989) (lf 3277107)) (node (node (lf 368681) (lf 131956428636256) (lf 368681) (lf 368681)) (lf 1597507) (lf 57731273482279) (lf 3342697))))) (node (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 1482915) (lf 15436914790) (lf 1482915) (lf 1482915)) (lf 1630403) (lf 6912794663)) (node (node (lf 5301854225) (lf 136349643374616) (lf 5301854225) (lf 5301854225)) (lf 7315365933) (lf 14832771277) (lf 1974385)) (node (node (lf 100615985504407) (lf 16107462768) (lf 100615985504407) (lf 100615985504407)) (lf 102816619585683) (lf 1540279456911474758) (lf 1121530463204868280)) (node (node (lf 8043618172539877081226) (lf 131954281152576) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1414163272303001642) (lf 53332555767837) (lf 3424567))) (node (node (node (lf 4764917767) (lf 3539321) (lf 4764917767) (lf 4764917767)) (node (lf 127005875364007) (lf 131957099724906) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 132506789404873)) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (lf 401455) (lf 62127843434513) (lf 1666395641519816786)) (node (node (lf 84628054252200188107210772) (lf 11677769774) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685090997) (lf 66526426882073) (lf 3187075)) (node (node (lf 990878240020267148) (lf 15705071722) (lf 990878240020267148) (lf 990878240020267148)) (lf 35738222026781) (lf 139103053766813) (lf 3195205))) (node (node (node (lf 110512261177481) (lf 102264245534736) (lf 110512261177481) (lf 110512261177481)) (lf 11342766217) (lf 7047159881) (lf 129207851638955)) (node (node (lf 14161207443) (lf 123155906297886) (lf 14161207443) (lf 14161207443)) (lf 91882494582086001678942224) (lf 63227757748243) (lf 112434676557187076642734132)) (node (node (lf 32437673631771) (lf 12214640694) (lf 32437673631771) (lf 32437673631771)) (lf 12282290327) (lf 136903762026649) (lf 3211543)) (node (node (lf 35736342749213) (lf 16107044942) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021037) (lf 1585320401323098192) (lf 3424599))) (node (node (node (lf 13624369291) (lf 10939990040) (lf 13624369291) (lf 13624369291)) (lf 102816082649227) (lf 50033081278475) (lf 139104396091565)) (node (node (lf 30238650343447) (lf 1597475) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607889) (lf 6241853525) (lf 1990839)) (node (node (lf 120407194837147) (lf 15369453626) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 121510733373595) (lf 3227941)) (node (node (lf 53330676293657) (lf 15369715802) (lf 53330676293657) (lf 53330676293657)) (lf 11806208974138999439392) (lf 8929278099347788546210) (lf 3539297)))) (node (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 1482925) (lf 16108003440) (lf 1482925) (lf 1482925)) (lf 630857) (lf 15638257831)) (node (node (lf 5301985311) (lf 10940022812) (lf 5301985311) (lf 5301985311)) (lf 11611234445) (lf 14832738445) (lf 7583965233)) (node (node (lf 118209782161559) (lf 16644333688) (lf 118209782161559) (lf 118209782161559)) (lf 8929043885775664726162) (lf 14564384979) (lf 1711436585662906428)) (node (node (lf 85837127663781805736280084) (lf 639043) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399648939) (lf 68725718556701) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 133057014022256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47834057990151) (lf 132506789159081)) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (lf 97318524510375) (lf 123709085556881) (lf 16443662563)) (node (node (lf 101715094462601) (lf 131953073193006) (lf 101715094462601) (lf 101715094462601)) (lf 16443220149) (lf 66526426767385) (lf 3293443)) (node (node (lf 1302559) (lf 16241942642) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 123709890863261) (lf 3342661))) (node (node (node (lf 900812294652559497) (lf 117657408552976) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637815465) (lf 14564270279) (lf 129758144315562)) (node (node (lf 7748434236364146507923) (lf 131951999451166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 120410953392339) (lf 139104933028053)) (node (node (lf 32437539397643) (lf 131953610063926) (lf 32437539397643) (lf 32437539397643)) (lf 31339772813337) (lf 136903761928345) (lf 3490073)) (node (node (lf 53328528793625) (lf 119861129461846) (lf 53328528793625) (lf 53328528793625)) (lf 106115557073053) (lf 123709890961617) (lf 3359067))) (node (node (node (lf 95117487743115) (lf 105563317338136) (lf 95117487743115) (lf 95117487743115)) (lf 6862972516324592599178) (lf 981896882577490058) (lf 9298240007367613317292)) (node (node (lf 47830836371475) (lf 14362001443) (lf 47830836371475) (lf 47830836371475)) (lf 1466419) (lf 14564368595) (lf 1117025763931635894)) (node (node (lf 120407060603019) (lf 133053390143546) (lf 120407060603019) (lf 120407060603019)) (lf 106115288703129) (lf 120960977551514) (lf 3309863)) (node (node (lf 352291) (lf 133055537627226) (lf 352291) (lf 352291)) (lf 1441187618644951072) (lf 958565) (lf 3260771)))) (node (node (node (node (lf 873787397950750854) (lf 3342709) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1368103) (lf 16644874360) (lf 1368103) (lf 1368103)) (lf 1745091) (lf 15503777959)) (node (node (lf 97316510998665) (lf 105563585773596) (lf 97316510998665) (lf 97316510998665)) (lf 15906250925) (lf 5302214727) (lf 132506990739664)) (node (node (lf 118208171532423) (lf 102266258800686) (lf 118208171532423) (lf 118208171532423)) (lf 4094074931) (lf 972895731106496662) (lf 139104127525053)) (node (node (lf 121506572230805) (lf 14630469699) (lf 121506572230805) (lf 121506572230805)) (lf 103366643826858) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 3825541159) (lf 138554706460786) (lf 3825541159) (lf 3825541159)) (lf 1035945575462789314) (lf 7315742819)) (node (node (lf 5570256915) (lf 95668115193886) (lf 5570256915) (lf 5570256915)) (lf 11745444006) (lf 132505178546321) (lf 16309313715)) (node (node (lf 828746454143238280) (lf 102266795671606) (lf 828746454143238280) (lf 828746454143238280)) (lf 31339772796951) (lf 119311441764505) (lf 3514795)) (node (node (lf 10671571094) (lf 16913031292) (lf 10671571094) (lf 10671571094)) (lf 68723839311901) (lf 9298167940976811344076) (lf 3162443))) (node (node (node (lf 221195) (lf 126453501706256) (lf 221195) (lf 221195)) (lf 1400875) (lf 15638077641) (lf 68726792478765)) (node (node (lf 86321931657363) (lf 11677319203) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607919) (lf 120410953375891) (lf 9298276040563618513076)) (node (node (lf 32437673615371) (lf 105565599039546) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023607) (lf 1794139) (lf 3522845)) (node (node (lf 18143888220177) (lf 126458199326806) (lf 18143888220177) (lf 18143888220177)) (lf 139100905906333) (lf 15101264080) (lf 3539291))) (node (node (node (lf 112710479126669) (lf 117657945423896) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 7315497035) (lf 925743)) (node (node (lf 47832447049751) (lf 15033172003) (lf 47832447049751) (lf 47832447049751)) (lf 63225878470707) (lf 16443449557) (lf 1693419988130267192)) (node (node (lf 102815008776331) (lf 13087801408) (lf 102815008776331) (lf 102815008776331)) (lf 136902151184553) (lf 53332555817045) (lf 3326251)) (node (node (lf 1400995) (lf 15369764960) (lf 1400995) (lf 1400995)) (lf 12953551032) (lf 2007269) (lf 3211625)))) (node (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 131956831289446) (lf 100617059377319) (lf 100617059377319)) (lf 1745101) (lf 66527500755017)) (node (node (lf 114358941221000) (lf 117658213859356) (lf 114358941221000) (lf 114358941221000)) (lf 1433647) (lf 53331750412365) (lf 132506722107568)) (node (node (lf 7896026202252887867526) (lf 11677581358) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12416622771) (lf 53332287348809) (lf 139104060407996)) (node (node (lf 103914386137229) (lf 1876163) (lf 103914386137229) (lf 103914386137229)) (lf 102816283967642) (lf 139103053766869) (lf 3506497))) (node (node (node (lf 92919001325703) (lf 86871082516496) (lf 92919001325703) (lf 92919001325703)) (lf 7046897705) (lf 5436416071) (lf 7181459499)) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (lf 35737416605713) (lf 1728595) (lf 66528306159701)) (node (node (lf 972878684850667656) (lf 12214452278) (lf 972878684850667656) (lf 972878684850667656)) (lf 1396146674501730326) (lf 136903762043081) (lf 3244303)) (node (node (lf 1302678) (lf 827470) (lf 1302678) (lf 1302678)) (lf 139101174472891) (lf 9298154428528259072156) (lf 3277139))) (node (node (node (lf 5033385995) (lf 136349106503696) (lf 5033385995) (lf 5033385995)) (lf 96218878664843) (lf 15638012041) (lf 132507057873069)) (node (node (lf 99516339658901) (lf 12482723875) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 1744981) (lf 2040023)) (node (node (lf 50031738707979) (lf 117660227125306) (lf 50031738707979) (lf 50031738707979)) (lf 66524816023605) (lf 1558296054712582170) (lf 3490079)) (node (node (lf 53328528777233) (lf 136353804124246) (lf 53328528777233) (lf 53328528777233)) (lf 9298023808193998979228) (lf 106993846205060452603936802) (lf 3408225))) (node (node (node (lf 918828892453707914) (lf 126454038577176) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234859) (lf 7315496973) (lf 843855)) (node (node (lf 87421443301523) (lf 15436374118) (lf 87421443301523) (lf 87421443301523)) (lf 92487031319405306755432466) (lf 16443416725) (lf 16712016089)) (node (node (lf 120409073868939) (lf 123158187999296) (lf 120409073868939) (lf 120409073868939)) (lf 9150449853405433594008) (lf 68725718605909) (lf 3309875)) (node (node (lf 434221) (lf 133055940280416) (lf 434221) (lf 434221)) (lf 581699) (lf 7047274567) (lf 3244397))))) (node (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 1417385) (lf 15704342629) (lf 1417385) (lf 1417385)) (lf 1663171) (lf 15638257891)) (node (node (lf 5301985297) (lf 138548666662936) (lf 5301985297) (lf 5301985297)) (lf 7315234829) (lf 15906513101) (lf 7584194665)) (node (node (lf 118208171548823) (lf 16241279011) (lf 118208171548823) (lf 118208171548823)) (lf 133603213631667) (lf 1540279456911474710) (lf 2072701)) (node (node (lf 1286173) (lf 133053792796736) (lf 1286173) (lf 1286173)) (lf 1414163272303001626) (lf 68725987057741) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 127005338427527) (lf 133056611369066) (lf 127005338427527) (lf 127005338427527)) (lf 47834058006599) (lf 132506789404841)) (node (node (lf 1543675923) (lf 128653330300956) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 62128917192721) (lf 1666395641519816754)) (node (node (lf 84628054252200188107210760) (lf 15369355310) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622741) (lf 66526963769429) (lf 3195139)) (node (node (lf 990895282651873428) (lf 16107044931) (lf 990895282651873428) (lf 990895282651873428)) (lf 68723839311931) (lf 139103322218709) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 105562780467216) (lf 110512261243017) (lf 110512261243017)) (lf 15637749927) (lf 7047028745) (lf 129758144512202)) (node (node (lf 12013756563) (lf 15369224222) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 63228026183699) (lf 139104933028083)) (node (node (lf 50029859676187) (lf 15369420854) (lf 50029859676187) (lf 50029859676187)) (lf 828762948696850582) (lf 136904298930377) (lf 3277079)) (node (node (lf 53328528793629) (lf 16241279054) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021021) (lf 1585320401323098144) (lf 3490135))) (node (node (node (lf 13624500363) (lf 95667712540696) (lf 13624500363) (lf 13624500363)) (lf 129205167055019) (lf 99740291179273090748661770) (lf 132507057627309)) (node (node (lf 47830836387863) (lf 1597603) (lf 47830836387863) (lf 47830836387863)) (lf 7084346957107568115856) (lf 7852466261) (lf 1892567)) (node (node (lf 102814874558611) (lf 126456320278586) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719513) (lf 120960977617098) (lf 3309861)) (node (node (lf 53330676293649) (lf 126458467762266) (lf 53330676293649) (lf 53330676293649)) (lf 1441187618913452080) (lf 827491) (lf 3162467)))) (node (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 1876141) (lf 16241279077) (lf 1876141) (lf 1876141)) (lf 11953940565911115726914) (lf 128108608413863)) (node (node (lf 9961593105863934033926) (lf 95667980976156) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 15906218155) (lf 5436465227) (lf 132507057856689)) (node (node (lf 100615985488019) (lf 16912449571) (lf 100615985488019) (lf 100615985488019)) (lf 8929061900174174208146) (lf 14564384967) (lf 1711436585126035516)) (node (node (lf 85837127663781805736280076) (lf 1597518) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103916399583387) (lf 68725718491165) (lf 3440955))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 136355548954736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 98531217785703672605851654) (lf 9150634525732254580904)) (node (node (lf 3422740499) (lf 138548935098396) (lf 3422740499) (lf 3422740499)) (lf 96768768688294) (lf 132505178579089) (lf 16443662547)) (node (node (lf 119309428007063) (lf 133052584837166) (lf 119309428007063) (lf 119309428007063)) (lf 16443154581) (lf 103972048106303450790821912) (lf 3326211)) (node (node (lf 2214846487) (lf 16643981379) (lf 2214846487) (lf 2214846487)) (lf 68723839311925) (lf 139103322218653) (lf 3211591))) (node (node (node (lf 1138699) (lf 119856431841296) (lf 1138699) (lf 1138699)) (lf 12416524425) (lf 15638012103) (lf 129207784521898)) (node (node (lf 1220629) (lf 133051511095326) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 118211795902611) (lf 139104933028021)) (node (node (lf 50029725442059) (lf 133053121708086) (lf 50029725442059) (lf 50029725442059)) (lf 66524279136309) (lf 9150593986187843240136) (lf 3522841)) (node (node (lf 35736342749201) (lf 123159664394326) (lf 35736342749201) (lf 35736342749201)) (lf 139101174472877) (lf 123709823844560) (lf 3391835))) (node (node (node (lf 112709673787531) (lf 10201096216) (lf 112709673787531) (lf 112709673787531)) (lf 8633859947400709554314) (lf 1053954476615417994) (lf 925803)) (node (node (lf 47832446984211) (lf 14362632278) (lf 47832446984211) (lf 47832446984211)) (lf 32439284441139) (lf 14832804051) (lf 2039929)) (node (node (lf 120409073885339) (lf 136351925076026) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184565) (lf 990912328639266970) (lf 3424553)) (node (node (lf 417827) (lf 136354072559706) (lf 417827) (lf 417827)) (lf 106115557171377) (lf 1876195) (lf 3309923)))) (node (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 16912449637) (lf 30239724216359) (lf 30239724216359)) (lf 1679561) (lf 1044962122311188646)) (node (node (lf 114908697043081) (lf 10469531676) (lf 114908697043081) (lf 114908697043081)) (lf 12684992653) (lf 647243) (lf 132506990739632)) (node (node (lf 118209782210711) (lf 105564793733166) (lf 118209782210711) (lf 118209782210711)) (lf 7852171315) (lf 1777753) (lf 139104597410012)) (node (node (lf 103914386186381) (lf 14631329882) (lf 103914386186381) (lf 103914386186381)) (lf 103366643826842) (lf 123709890977997) (lf 3375425))) (node (node (node (lf 22541129293831) (lf 3383707) (lf 22541129293831) (lf 22541129293831)) (node (lf 7046766631) (lf 138555109113976) (lf 7046766631) (lf 7046766631)) (lf 963880284776317062) (lf 7315742763)) (node (node (lf 5570453523) (lf 100066161770526) (lf 5570453523) (lf 5570453523)) (lf 1450033) (lf 132506252353681) (lf 1099011914909499570)) (node (node (lf 972861642219094152) (lf 105565330604086) (lf 972861642219094152) (lf 972861642219094152)) (lf 11437233557518980268054) (lf 123709622509769) (lf 3547567)) (node (node (lf 10671571094) (lf 14362001486) (lf 10671571094) (lf 10671571094)) (lf 106115557187765) (lf 8265136760400524181660) (lf 3342667))) (node (node (node (lf 352267) (lf 128652524994576) (lf 352267) (lf 352267)) (lf 58827831894059) (lf 14027399305) (lf 110016382146554406048989228)) (node (node (lf 99516071190675) (lf 11678277678) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849681) (lf 8043744303020015894674) (lf 9150688575524852891828)) (node (node (lf 50029859659787) (lf 12482797626) (lf 50029859659787) (lf 50029859659787)) (lf 66524279136297) (lf 51133398212635) (lf 3359007)) (node (node (lf 35736342732825) (lf 128657222615126) (lf 35736342732825) (lf 35736342732825)) (lf 7084401006900703232156) (lf 123709823844560) (lf 3244381))) (node (node (node (lf 112711552868493) (lf 119856968712216) (lf 112711552868493) (lf 112711552868493)) (lf 3288703019) (lf 6241787981) (lf 876647)) (node (node (lf 47832446984199) (lf 15033720928) (lf 47832446984199) (lf 47832446984199)) (lf 63225610002451) (lf 14564368533) (lf 1693419988130136120)) (node (node (lf 120407194820747) (lf 12885540928) (lf 120407194820747) (lf 120407194820747)) (lf 136902151184537) (lf 53332555817037) (lf 3211569)) (node (node (lf 1466531) (lf 126458870415456) (lf 1466531) (lf 1466531)) (lf 12953551024) (lf 1892455) (lf 3228009)))) (node (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 96218610196615) (lf 133056342933606) (lf 96218610196615) (lf 96218610196615)) (lf 1876173) (lf 66527500754985)) (node (node (lf 114361021636748) (lf 119857237147676) (lf 114361021636748) (lf 114361021636748)) (lf 26941189349415) (lf 53331750412361) (lf 1085497268139327664)) (node (node (lf 7896026205551422750854) (lf 117659421818926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685058227) (lf 66526963769431) (lf 1139544861982818492)) (node (node (lf 121506572181645) (lf 15435874371) (lf 121506572181645) (lf 121506572181645)) (lf 1548349) (lf 121510733455517) (lf 3522881))) (node (node (node (lf 110511187370119) (lf 10939924496) (lf 110511187370119) (lf 110511187370119)) (lf 89464347826477860678582280) (lf 5973352521) (lf 130307900334283)) (node (node (lf 14161191059) (lf 10603839518) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 63227757764691) (lf 66528306159669)) (node (node (lf 972878684850651272) (lf 117659958689846) (lf 972878684850651272) (lf 972878684850651272)) (lf 1396146124410372118) (lf 119311441666201) (lf 3178773)) (node (node (lf 10671571094) (lf 1876046) (lf 10671571094) (lf 10671571094)) (lf 103916399665309) (lf 1843297) (lf 3342675))) (node (node (node (lf 5033517067) (lf 138548129792016) (lf 5033517067) (lf 5033517067)) (lf 129204361732267) (lf 8560262142083443769480) (lf 139104127639757)) (node (node (lf 117108525703317) (lf 12483584058) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 5973385299) (lf 2039991)) (node (node (lf 87421711769747) (lf 119859250413626) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023593) (lf 1558295504352788506) (lf 3522847)) (node (node (lf 53330676293661) (lf 138552827412566) (lf 53330676293661) (lf 53330676293661)) (lf 1581121) (lf 133606435250403) (lf 3440993))) (node (node (node (lf 5301739531) (lf 128653061865496) (lf 5301739531) (lf 5301739531)) (lf 4094042157) (lf 14027432139) (lf 843823)) (node (node (lf 100615582834835) (lf 15704342563) (lf 100615582834835) (lf 100615582834835)) (lf 102816619602099) (lf 9003002018649834406036) (lf 16712016057)) (node (node (lf 6862900449933387776138) (lf 15369502784) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 9150418326558640242840) (lf 68725718605901) (lf 3391797)) (node (node (lf 10773348927599370633250) (lf 136354475212896) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 614467) (lf 7047274535) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28e633886731381 0x24a251dc4530845 0x24b251eca1d0cea 0x28f651e86710cfe) (w 0x1e5c3abc8370ead 0x6ca520c1b3147f 0x1cdc3cf4a4382b2 0x2072522c3ed0f3f)) (q (w 0x29263cd8a47903e 0x108a525c3ed0dea 0x207c3ef4a4d8a7e 0x172c40ec81d149f) (w 0x1f6a529c6f714a3 0x20dc40c4a558eae 0x296641b87da94af 0x1f6c3c5c8370f15))) (q (q (w 0x1eac3ec876694b7 0xfb252ec40f03fe 0x1e0252fc6f71492 0x102c3234a5794ae) (w 0x11fc51d4a61880e 0x299639a882294c7 0xad23afc7370ebd 0x3d45214a6784ce)) (q (w 0x29ae1d288a894d3 0x6f2536c0c10375 0x78c2e54a6f8206 0x19dc50e4a71894e) (w 0x73c4284a738cde 0xc2400a4a7583a6 0x209c3bc4a7783ee 0x7fc17d87610ef3)))) (q (q (q (w 0x29ee1aa833894f3 0x12a53ec3a707cd 0xb2c1584a7f8052 0x1c62541c25f1503) (w 0x1e5a542c28b051e 0x2a261c28a878f16 0x2a2e0e983a707d2 0x25ec4be85991315)) (q (w 0x2a3e32c8694951b 0x17442e984ed14c5 0x1e9a548c56d0ad6 0x164420787d7102e) (w 0x2a4e32c86468b23 0x175254ac36d0425 0xb541fc4a978a92 0x20b441787dc9533))) (q (q (w 0x2a7608381bc9537 0x2a7e4c988ef0029 0x1f82550c7391055 0x2a963ce8aa38fc6) (w 0x152c3824aa78b92 0x17c42fa8a1506ee 0x2aae17083f89553 0x1e12556c4b10ba9)) (q (w 0x29542e447338e66 0x20b441787988f0b 0x52558c3eb155f 0x1f32559c16902da) (w 0x2ad63ed87cd906e 0x1e3255bc7350f21 0x2ae63ac878d905e 0x257a55bcab70fa5))))) (q (q (q (q (w 0x2ace4ac88df1566 0x23ce4cb88f30029 0x2acc0b7816702d6 0x2aee3e6882a9567) (w 0x5255ecaa707d5 0x5255fc911136a 0x52471c97511c6 0x5247bc8f71336)) (q (w 0x58446fc95911be 0x169c2114ac182be 0xa541fb4ac38b56 0x2b1e1e7871d158b) (w 0x293254ac3731529 0x2a941f54a4d8a6a 0x3c009817e9593 0x23e647c80149597))) (q (q (w 0x2b3620384090acd 0xcf2567c8370f01 0x299437b4ad194ae 0x2b4e52486f694cb) (w 0x1e1a56acacf0f2d 0x1d7419e8ad78e6a 0x17cc2fa871695b3 0x2b7640f87c495b7)) (q (w 0x2b862848adf8eb6 0x20643e0c8370f81 0x2b96399875a95c7 0x236e49d88db0029) (w 0x2b9e1b381050269 0xac2532ca650f8d 0xb1c1fb4ae984ba 0x2772576c3cf15d7)))) (q (q (q (w 0x2bbe4bc893f06aa 0x2542578c5a10845 0x2bce4a1893f0a3e 0x20b257ac7c10fb5) (w 0x1cd43ae482d905e 0x25f41aa89fe8ebb 0x1f842e44af79286 0x5d40dd47358e6a)) (q (w 0x28644888a9495f3 0x84a57dc3b9077a 0x103a477c9d311de 0x7dc1ca4afd8f46) (w 0x17d438c4aff83ea 0x2bfc54a8b018be6 0x2864488821295ff 0xdb41b98aff1223))) (q (q (w 0x233433988be9607 0x19d433f8620960b 0x2c263398976960f 0x1cc43b44b0b930a) (w 0x3142b5473183fe 0x2c3607e81b88ed3 0x5e40df4b0f82e2 0x2c4e0ba81be9623)) (q (w 0x6f258ac2670c99 0xb541f94b17822e 0xe1c3c687829633 0x177c3244b1b867e) (w 0x2c7e0b981b8963b 0x1f3a590c2250565 0x2c963e18b23905e 0x20a43a04b278ab6)))))) (q (q (q (q (q (w 0x2ca6261855a8e83 0x12c44c789bf1585 0x2cb616d83f69657 0x6840704b2f879e) (w 0x26a20d0c32b09f6 0x682598c9a10ce2 0x4f42e88b338172 0x64c0704b35827e)) (q (w 0x6e427b832b0176 0xfd40828ae7166a 0x19f445f4ae786ce 0x19e44654b359192) (w 0xe944574b37917e 0xe944524b39874e 0xe944b64b3b92ce 0xed44994b3d9156))) (q (q (w 0xed45154b3f911e 0x1a044bb4b41914e 0x525a2c9171687 0x3825a3c8d71236) (w 0x2d2605d84fb032a 0x2d2e4db867d13a9 0x23ae4c788eb0029 0x176e46785db1195)) (q (w 0x2d36450814713c1 0x18ba116c1f30459 0x2d3e34d869708aa 0x2d4633b86711449) (w 0x259c46481451149 0x114c22c869c96a7 0x289433d892c96ab 0x19d4337892a96af)))) (q (q (q (w 0x147c4984b5796ae 0x19ec4fc4b59923e 0x16044f04b5b9246 0x19b25aec8a11402) (w 0xdf25afc5f3090e 0xdfa1bec3810412 0xaca1c0c207041a 0x207c4074b61856e)) (q (w 0x202a5b1c78f101f 0x121c3354837906e 0x82c128869d0d2e 0x2d9e08381b896cb) (w 0xdea5b4c4cd0a29 0x8aa5b5c207041a 0x2abc1f4422b8486 0x1c325b7c70d16db))) (q (q (w 0x20bc3c14b71955e 0x202a5bac80d16e7 0x57c0dc4aa19542 0x2de6128845e96ef) (w 0x19aa5bdc32507b5 0x1b8c50f466b8be6 0x1b844ed4b7d8dce 0xe5a5becb7d13aa)) (q (w 0x206a5bfc31d064a 0x96c1584b81905a 0x2e1654383869707 0x1d845c3c8270e45) (w 0x1bd25c4c1ff0002 0x1af437b4b8b8c32 0x2e3629586f68d7b 0x20325c7c6bb11a1))))) (q (q (q (q (w 0x20dc40c480d905e 0x2e4e5ba833a9723 0x27725cac2b70d35 0x277c4ea86bb0db6) (w 0x202c3534b9796fa 0x1e5c17687398e72 0x2e6627b80e09017 0x27725cdc45b0091)) (q (w 0x27525ceca210dce 0x2e765ce86db0dba 0x2e7e51483551305 0x276a5c7cb8f11a5) (w 0x27725d0c6d90dba 0x2e8e5d08a330dc6 0x1c8e39287230001 0x23da392c6bb0d51))) (q (q (w 0x295c37c4ba582e6 0xa241384ba7867a 0xfa25d4c2b50566 0x7d415a4bab873e) (w 0x2ea65d48bad83e6 0x2ebe1a983551109 0x24c25d8ca870711 0x245a12bc96f04ae)) (q (w 0x1e4a5d9c91306aa 0x1aec38647378e6e 0x26dc36e89c88f27 0x2e361ac8b8c976b) (w 0x6fa5dbc111037d 0x43c0df4bb981c6 0x7e42f785e29777 0x2efe3c5882a977b)))) (q (q (q (w 0x2f0603180650c9d 0x12e25e1c6510c91 0x2f1634b869b08aa 0x19225e3c35507d9) (w 0x95415a4bc98cb2 0x99c1584bcb842a 0x1ae41cf871a979b 0x2f4632c8716979f)) (q (w 0x24fa5e9c3551175 0x26c25eac6df0dba 0x1aaa5ebc97506aa 0x18c0dd4bd985ea) (w 0x1b6c36c85e297b7 0x1b9437485e297bb 0x2bc62ce8af097bf 0x2f8610686d71509))) (q (q (w 0xcea5f1c4f50dad 0x2f9e1f48be595aa 0x4c52681010a29 0x2f865f0826e97d3) (w 0x1c5a5f5c17b0ad5 0xac25f6c71d065a 0xac25f7c28b0522 0xb41174bf18482)) (q (w 0x2fce15882b50482 0x2fd65d480630569 0x26a5fbc2f5070d 0xb3c1594bf985be) (w 0x2ff6312869497f7 0x1a525ffc2150c2d 0x13e438e4c018ca2 0x101c20485709807))))))) (q (q (q (q (q (q (w 0x1eee41387ba980b 0x301e20784c90f46 0x1ed2604c6b90ded 0x1aec4e547b5904e) (w 0x2ffe30c8bfe9817 0xcf2606c3bd0e35 0xd644c44c0f842a 0x304e2cb84229823)) (q (w 0x1bd260ac3ad1129 0x13cc2114ad195a2 0x306603182b0982f 0x18ba60dc08712ed) (w 0x307634a869b049a 0x108a60fc4f50845 0xf5a610c5310a6e 0x151c2114c238522))) (q (q (w 0x2dce5b987ce984b 0x1bda613c5951825 0x9a415a4c298a4a 0x2d7c14c8ac49857) (w 0x21c44328014958b 0xfe419283f690cb 0x82410682e916bf 0xb7c025809c985b)) (q (w 0x2e1c3d14c2f813e 0x68a3d1c40f0002 0x16f25c3c071079a 0x52618c3bd0776) (w 0x9241bf42018402 0x108a619c3f707ea 0x5dc0dd4c358962 0x30e608a81bc986f)))) (q (q (q (w 0x30ee2ea84850ba1 0x30f620b841d0aa6 0x6ec61fc0c10379 0xc1e183839c9883) (w 0x310e1fc829107e9 0x31162e984530ba1 0x2272623c4f50e2d 0x1782624c9cd02a2)) (q (w 0x11421145e18bde 0x113421b40458416 0x2b2656485c69897 0x16e62dc841d0b75) (w 0x1c6a2ddc4a70b95 0xb4c1584c4d8b32 0x314652a85c6989f 0x12042b54c538366))) (q (q (w 0x39c0d94c558ae2 0x3166417875898af 0x178a62dc4ad0ba5 0xcea2f1c6e30dce) (w 0x130c17a855b16e6 0x317614c871696e7 0x15ac2b3806508dd 0x31861da83e898bf)) (q (w 0x210a569cad307d1 0x7940f08943096e 0x31960bc839698c7 0x1a72633c2e10d2d) (w 0x2bd42e54c698c46 0x31643e74c6b8a12 0x5642ae8a430f9f 0x15242a1842298b3))))) (q (q (q (q (w 0x31be30c869c98db 0x31ce37c8c71856e 0x30d2612c5411849 0xcb41ca4c358956) (w 0x29542e54c758646 0x31e60a281b298ef 0x31ee41c81c310c1 0x171a5f8cbf10569)) (q (w 0x1bd255ac55b156a 0x1e543db4c7d8d16 0x31fe00084670e5e 0x6ea640c65f0c8d) (w 0x19cc4964c8382c6 0x2b5e56b87c6990b 0x19f44944c878676 0x2b96572833a9913))) (q (q (w 0x19f448e4c8b8366 0x1f1452785c6991b 0x293e63b81b28f8b 0x3d4570cae10365) (w 0x3236646892898ef 0xfe2647c49f0b95 0x9041164c9185be 0x32561e883f49927)) (q (w 0x103a64bc3bb07e9 0x4b404d47ad8f5a 0x1e0652c87809933 0x172252ccaaf0e1d) (w 0x1f8c3e34aaf8936 0x2a5654a83f88f8f 0x326e3f2879f18c1 0xe1a3c4c7a10f11)))) (q (q (q (w 0x20cc3874c9d875a 0xfca3f0c7e10fc6 0x1e2419f4c9f85c2 0x328e07a81b29943) (w 0x210443382e51529 0x74c0e881cd122e 0x141a46bc92711ae 0x32963ef8a9595ba)) (q (w 0x24723d3c7a7081d 0x3232653c92d0ce6 0x165c2b34ca98dc2 0x5642ae4cab88d2) (w 0x1eae3d5840e995b 0x2102657c81d0de5 0x74c0e8891705ca 0x1f4e3f187d29963))) (q (q (w 0x15c2659c1bb1169 0xf3c48b4cb582fa 0x32e607a833a996f 0x171a65dc59d0e2d) (w 0x19c2364c9b9936 0x6f265ec6490c8e 0x29241f44cbf820a 0x1b242d387169983)) (q (w 0x33161cf83f29987 0x331e2e984f30ba9 0x58c664c3bb072d 0x333630c86969997) (w 0x1bca667cac30e2d 0x126c2e54cd18c32 0x33561b08ad299a7 0x29fa5dec40b1779)))))) (q (q (q (q (q (w 0x7e42f04a7f848a 0xc3e0fb830e8bc3 0x1b4a114c1f30451 0x102426b46d38bea) (w 0x1b5e2fa86d689af 0x10d22f2c1f90bc9 0x101421b4435880a 0xc360fb830c886f)) (q (w 0x9b226dc40909b5 0x7d4138426d83ea 0x9be0fa826e84e3 0x1362236c40708d9) (w 0x7cc11744d98812 0xc460fb8310845f 0x1b5221cc4050871 0x7dc18546d58bea))) (q (q (w 0x9ce0fa82728617 0x11ba334c5f30cd1 0x101c531446f880e 0x18c62f8863094c7) (w 0x18ba336c5f30cd9 0x7cc115462f8be2 0x2f8e2fa8be28457 0x2f7a5eec1f917b9)) (q (w 0x10146254bdf83f2 0x178e0fc85e29897 0x188212cc1ed04b1 0xffc23346218bd2) (w 0x1b162f686c488cf 0xbea17ec1ef05f9 0x7bc17c42fb83de 0x195e2f5865685f3)))) (q (q (q (w 0x1322265c4010995 0x7ac10d44c98802 0x10be1fe842e8437 0x2c1a2eec1f10bb9) (w 0x2bec5814b078bd2 0x2c0e5d68bf295f7 0x31fa53cc1ef14f1 0x7d45f04bad87fe)) (q (w 0x1cb6396800097c3 0x2397c72f0001 0x1ca400047278e4e 0x639580008e53) (w 0x7fa395c76103fd 0x1d940ff47618ec6 0x7fe3b381fe8ec7 0xc6a11fc76f047d))) (q (q (w 0x1e94207431b8efe 0x103e3d4840e8ecb 0x1a0a224c7b30891 0x201c34147679006) (w 0x1d4641787508d07 0x1d2a18dc82f0635 0x207c11f474b903e 0x11264048448847f)) (q (w 0x1d4a3a6c7e30e99 0x1e843a747538fc6 0x1d563d087548e9f 0x1daa3b7c8270fcd) (w 0x20a43f4476b904e 0x1c9e41487268eff 0x1d923b0c8290ec1 0x205c3f547659052))))) (q (q (q (q (w 0x1e9640b87f68f43 0x1d8a394c8170e51 0x205c3d34763902e 0x1ea640287ec8f4f) (w 0x103a000c8050001 0x1f643e5440f900a 0x1cb63ec872c8f67 0x1dd23d5c7d90f55)) (q (w 0x1e5439747758f2a 0x7ce0f980148e5f 0x52102c2050029 0x7a400a41f983f2) (w 0x7d60fa801483d3 0x520fbc1f70029 0x22cc00a42038406 0x1f2e47e80148f2b))) (q (q (w 0x523ecc9090029 0x223400a47e3920a 0x1fa648680148fcf 0x523f5c9010029) (w 0x1c1094015907e 0x360068212800f 0x84a008c0110425 0x100c2ee421391ce)) (q (w 0x267447c45dd8bce 0x1fde20585e08fdb 0x2f722f2c5ef0bc9 0x102c5ef48038816) (w 0x178e20585e2900b 0x7a20fcc40b03f1 0x267410941e991ca 0x1e5645e87948427)))) (q (q (q (w 0x1f623e5c9a10f95 0x26a43f147d9935a 0x1f9e44c87e68fc7 0x1faa3f4c9b10fd1) (w 0x212400a47eb934a 0x201e1de8afe802b 0x146e291851b0f55 0x6f2404c78d070d)) (q (w 0x54464e481781c6 0x3400381f6903f 0x20a61d283e8904f 0x245a417c48b0d35) (w 0x187c52e483f87ea 0x18c137461d8c3a 0xe5c0318180911b 0x2396396877c9167))) (q (q (w 0x239e37b8ae30a0d 0x1d6247cc1410375 0x51c65148099012 0x24063318c1c91fb) (w 0x19aa482c6791255 0x242634a869d052a 0x1c6c486c2990cd1 0x1c3c55d855c933b)) (q (w 0x2f760b081ba95ff 0x1fc25efc3cd07ed 0x16b462d4bf38e5e 0xfb452486f898ff) (w 0x1a5415b8619193b 0x1c5a34cd78d36 0xb6c5a3c00d0022 0xfd41fb837306da)))))))) (q (q (q (q (q (q (q (w 0x140c14cd9924e 0x1d6c2928a9499b7 0x33161a48cc4952b 0x156a66ecabb0ab5) (w 0x1a940a088110fa6 0x337e65e85d90376 0x1f4452386870de9 0x337c45a81470ab6)) (q (w 0xe7c49583f50692 0x15cc384870d0ca6 0x1b9c48f84c3111e 0x1aec646892d158a) (w 0x165449089311266 0x249c21185a70b52 0x194e654892f1236 0x156c0a081471965))) (q (q (w 0x194c562c82b0f9a 0x247c261888f0ae6 0x248464685a90dce 0x246c49384230b2a) (w 0xf9a329cca9125e 0x20c43cf8a4718fa 0x2ecc59f870d106a 0x15cc3748653122e)) (q (w 0x24bc49886bb0b52 0x108c2d389331952 0x24b4646891b124e 0x2dc65b88c608ca7) (w 0x249c2118653198d 0x3a447346539236 0xd24433852511cf 0x1c3263ec3f519b2)))) (q (q (q (w 0x1aec63e839f158a 0x76c5b84ac58986 0x2b1448b8bb3167e 0x1b9c374891f1226) (w 0x223c2b984b71082 0x331c49986bb1242 0x169c4988c8d0ca6 0x249c21185950b52)) (q (w 0x194e654892f1236 0x194c562c6db1919 0xdbc1ba8b468ca7 0x1f3c2ad4b3f924e) (w 0x54466e870c96e3 0x18e43844c7d875a 0x18e641685590d4a 0x156a646c4970ab9))) (q (q (w 0x32ce386881f0d46 0xfd266eca3f07d1 0x19443234afb95f6 0x1c6a670c5d919bf) (w 0xbd46454ce389e2 0xed4558870c99cb 0x76c558c6bb0b02 0x33a6147866c99cf)) (q (w 0x141a54ac0e71529 0xd644734ceb81d2 0x33b632985d091cf 0x24cc38b86591209) (w 0x244c374892899df 0x1aec678c8e70cfa 0x130c48e8cef19e7 0x150c27a891f10ce))))) (q (q (q (q (w 0x108c67685170a62 0x24c4329891b124e 0x33be6538ca9125e 0x1bda67ac0e70a0d) (w 0x1e7c40c83e9179e 0x1ffa5e7c7c90f82 0x322267bc6570f56 0x1fd43104cf98dce)) (q (w 0x2fcc2ee4cfb8ec2 0x141430086a497e7 0x33fe08981bc99fb 0x340619d86a30ded) (w 0x2452681c1c918ad 0xcec45a82f502f2 0x20943af87891a06 0x244c1ac80e90dee))) (q (q (w 0x210433e89290dd2 0x1aec2e98141096e 0x247462f8bd11266 0x329c682c56b1236) (w 0x150c27a891f10ce 0x33b428b853109da 0x249c2118cef1242 0x24bc49886531236)) (q (w 0x160463e46539952 0x329e416870a98fb 0x33b616d83b907ed 0x1c5a677c6db1911) (w 0x1b6c51e499d933a 0x34260a0856a9a0f 0x194a685c6cd0e2d 0x197434b4653958a)))) (q (q (q (w 0x16040a88cb2958b 0x51c2c0855a9967 0x343e196871c9a1b 0x194a688c32d0dad) (w 0x186434a4d139876 0x1f4452386f31a2b 0x1fbc2be87aa9a2f 0x125421385dd0ab2)) (q (w 0x1f0441b85050d4a 0x18642fb86f31032 0x196c68b8695183a 0x130c35d84710c66) (w 0x1c5c688871c88e3 0x345e24086469a23 0x2d1a68ccca9125d 0x77c5644b47924e))) (q (q (w 0x1a5417184b89a37 0x171268ec6270d2e 0x2b743ee85050922 0x141268fc7d11646) (w 0x123c24a85c515ea 0x2d1a247cd1f0ab2 0x1b4420e83d51a3a 0x347e11e86209a3b)) (q (w 0x123a690cc67168d 0x1b9c48f848f8986 0x108a691c67d1252 0x1c74692c5b10b66) (w 0x223c48b83d11a4f 0x249c48d81c703a6 0xfe41b98b469a53 0x13cc6234d2b8796)))))) (q (q (q (q (q (w 0x34b616e8b46988f 0x311c6884d2f85c6 0xd840f283e89a63 0x1c3414286569a67) (w 0x1ff432b4d358e12 0x34e63738c1c9a6f 0x1bcc38486191801 0x24a43738b589a77)) (q (w 0x235c45a4d3d8cfa 0x34fe17283f691af 0x21044478d4187a2 0x7940f181d9122e) (w 0x348e69e8d229a87 0x2004310840d1a69 0x8f418c87310ff6 0x1c3437986f7050a))) (q (q (w 0x1f7c4168a470e12 0x347211ec5c50fba 0x344438b871d0832 0x19e4494892b0cb2) (w 0x15ec499888f0cfa 0x24b469185730af2 0x34762df86a10ce6 0x113e227844b0d29)) (q (w 0x348e34d84550d2d 0x32226a2c2e50d39 0x347468c4d478dc2 0x1a5c69784b89a33) (w 0x344420c841d0d2a 0x1ae419686f30c32 0x3476498871d0e2e 0xc4c1d8835f03fd)))) (q (q (q (w 0x245c5a383eb07da 0x249415b82e505c6 0x2c426543b191aa 0x3362265c5050a12) (w 0x245c42082e51a56 0x350c43381df03ba 0x34ae0b281b699b3 0x20fa0d7c1af116a)) (q (w 0x120c23743e387c6 0x142407181ae907f 0x34be24985ca835f 0x1a6c42082dd0761) (w 0xec624d84a30b86 0x172c0ef8cb719b1 0x1eac3eb85930762 0x24cc48c89250f4e))) (q (q (w 0x186414886968763 0xd41278449168e 0x142407181370272 0x172c6a18867084e) (w 0x5942b54035893e 0x223c2e58d29116a 0xd41d8858908ee 0x208c3cf87c11546)) (q (w 0x13c441288191042 0xcb427a84fd0832 0x1c7438b8d111a3a 0x16fc49889330cb2) (w 0x24845ac891f0ae6 0x1bcc68f86f6806b 0xfb419a82f88763 0xadc1728917074e))))) (q (q (q (q (w 0x1ba44894315862a 0x5bc48a82f50893 0x1a9c35284bd0ad6 0x17741d88819106e) (w 0x1d943d587f50fde 0x1a142b98919124a 0x223c35d85871252 0x2eca2c9c6790b16)) (q (w 0xd241fa87d78dd2 0x1c2c410c6f7073e 0x1f743ef882d148e 0x24563288b591262) (w 0x172c2b5816511ad 0x12f432e8b59122a 0x235e5ac891f0a0a 0x1bdc1cf834907c5))) (q (q (w 0x1f7c40c870b0b96 0x1f0c56e87c1105a 0x164c24f842711ae 0x2d6448f85730ca2) (w 0x223c498892f0d76 0x248437080350b16 0x19f449486791256 0xc5435343e39a32)) (q (w 0x20643cf883707d6 0x1bcc2ee8917104a 0x13143f7877d05ca 0x1eac4208619056e) (w 0x1a5434d85050a12 0x124424f84a30b86 0x19e448c89250936 0x6ba18ac6bb0b0e)))) (q (q (q (w 0x208c55185cb0932 0x24943b287f50762 0x223c35d86851232 0x1aec5ac88208b27) (w 0xf245a345c39262 0x245c63382db07ea 0x1a5c15b85c307d6 0x1bcc37b86190692)) (q (w 0x1f943ef879f148e 0x24c435d8b590b96 0xc542c98427035e 0x24bc2c38b59123e) (w 0xd42c5888f1262 0x19e449589210dc2 0xf8c68c867d1252 0x1d943fa83b0835f))) (q (q (w 0x9b466587d6862b 0xbb42ec86490512 0x12f423586a90d4a 0x22d40b2856b0ada) (w 0x1a5c24d85cb1962 0x1bcc37b86190d2a 0x1f0440687df1032 0xf8c0d787c315ba)) (q (w 0xd42c586bb111e 0x15cc49886e1125e 0x24ac33e892916b2 0xd668c89210cf2) (w 0x24cc32c86e11a21 0x24ac01a84dd0b06 0x15cc33e89290cf2 0x1aa419a8448806b))))))) (q (q (q (q (q (q (w 0xd601a8c84835f 0x1a9c35280b70991 0x196c2348646866b 0xd667c803487c7) (w 0xfe226ec3c90019 0x20b469a459385ca 0x1e9c18a87fd1036 0x1e943fe45c38d76)) (q (w 0x20b440c8d350762 0x12fc28287c30f82 0x124424f849d0b86 0x8f435d86790cfa) (w 0x8f633c867d0d76 0x1a6c42086271a59 0x171424d84a3151e 0x344436888231546))) (q (q (w 0x24cc32c8bd11a3a 0x19e4494892b047a 0x235448c89250cfa 0x1a8449685bf1262) (w 0x12fe01a8673123e 0x2b2448b83cb1a41 0x170e15b839f0522 0x1cba0d7c1af0a0d)) (q (w 0x6bc262808100fe 0x1ae437b83b10ff6 0x20dc52385c30e32 0x1f6c3ef81dd0f82) (w 0x126c25a85c51082 0x1894691888f151e 0x196457885a50876 0x8f4494892b1266)))) (q (q (q (w 0x249c48d867d0cf2 0x24c446a8919124a 0x24b448f8d191242 0xd625f80350ce6) (w 0xd601a8d47125d 0x20b43528ce10e11 0x1fe40c881b106e 0x171a01accf90069)) (q (w 0x6be38680819536 0x8f61f48aa50b8d 0x15b201acd3d0069 0x32942e344bf88d6) (w 0x1df635686488b87 0x1a523d2c3a51a35 0x1f5e60e87a78c5a 0x1fee1cc831f0619))) (q (q (w 0x1e140d94821873a 0x114c22c8a8e8f0b 0x235622c86949083 0x136246bc16b0731) (w 0x32ac48ac56d0192 0x24a620e859708d2 0x145c2a48d0510cd 0x249c48d8c350b9e)) (q (w 0x33cc433492d8832 0x30d42e785170a92 0x247c49889271236 0x2d6620c80351246) (w 0x12ac689851708e1 0x24c448c8925124e 0xd449186531242 0x246661a85d288e3))))) (q (q (q (q (w 0x11c2492c4bd16b1 0x194c497891f1252 0x11c648280351246 0x248c49889251259) (w 0x105c497891f006a 0x219c1ac8448920b 0x175428b85490dee 0x19443848831148e)) (q (w 0x322425886250d2a 0xd449189050ae6 0x1b4c498892f0d76 0x112649984710832) (w 0x145c2a48cf110cd 0x112449084c30baa 0x24c449786bb123e 0x11c401a89230962))) (q (q (w 0x19b2224cd471266 0x1124642447184c6 0x193c23886468893 0x4f4599813e88e3) (w 0x14c42e8490587ea 0x33e422449259232 0x105c31289088893 0x20b45238d3a925b)) (q (w 0x121c20e8d109263 0x194e62285d30ca6 0x3214499c8411559 0xd449186791256) (w 0x246c3298ac30892 0xd44918449124e 0x11263318d10806b 0x324329c46f0ad9)))) (q (q (q (w 0x246e62f84d90016 0x2a3c65e86251779 0x32a401a49278cb2 0x4fc05c80e0806b) (w 0x33bc01a40b9827a 0x168c2cf8422806b 0x193c2458ce89257 0x1dc412c4b338c8e)) (q (w 0xa5c04f4b598ec6 0xeb43f085c89767 0x5940dd47e18b16 0x1314076850a990b) (w 0x1316314842281db 0x14ce29e85330845 0x14f62a685450845 0x151625e8d091945))) (q (q (w 0x28ea2a6c37707f1 0x1a5251dc4f3090a 0x24542b34c898cb6 0x32961d383e8922b) (w 0x3202654c3a707d5 0xf0438d4c8188d2 0xe64063830c9963 0x39c6354cb7872a)) (q (w 0xf5438e4cbd839a 0x10409e4ccb8cc2 0x338661a8a8e99b3 0x6d2674c3a71591) (w 0x3222677c0e30282 0xb7434f4c89986a 0x33ce07281b299e3 0x1714384849b1801)))))) (q (q (q (q (q (w 0x30062bc87db1056 0x26a67cc4850d35 0x199438c4d0580e6 0x32ce1d68cb29a13) (w 0x2eb43d8840d085d 0x9402e80ad0e5e 0x141c28285590ab6 0x1036147826c80bb)) (q (w 0x1dda3d8c23314b9 0x119a162c2c50ec2 0x1c623b0cafd0f6a 0xb7434d47778cc2) (w 0x33aa52ec65d0f6b 0x342c2114ceb8a42 0x30c1cb4d0b95e2 0x346635c87049a27))) (q (q (w 0x141c2828025085d 0x346e3438708885f 0x3476211865f1a21 0x300202ec4c300b9) (w 0x24c43ef4c0199a2 0x33462e389318fba 0x19644208c470a9d 0x300640c8c009a3f)) (q (w 0x30043e0883719f9 0xfb267ec4c30d76 0x332690c6f90d16 0x20742e34d2981b2) (w 0x1ebe3b287ae903b 0x34b61e783cb168d 0x1cc269ac4190b6d 0x2bea15fc2bf0586)))) (q (q (q (w 0x1a8c19d4d3b877a 0xda61b483f49a7b 0x1a526a1c481182d 0x311c2114d478906) (w 0x153a6a4c6591082 0x6ea6a5c417083a 0x11642a74d4d80ca 0x24266a389088a9f)) (q (w 0x1726a3c62718cd 0x171c3ed87c10f9a 0x354628f85ca9a9f 0x2f9a6a9c4d10ad5) (w 0x172a5f3c3a705ea 0x1f1c4084caf995e 0x112620e84489aab 0x1c6c38b84871219))) (q (q (w 0x355e20e8668921b 0x14126acc4c30a0d 0x1aec5694d5b8986 0x7841b08a5e9abb) (w 0x358655b83889abf 0x247268ecac31a39 0x34b41fa4035806a 0x174c2a38ac29a5b)) (q (w 0x1b2c38c4d638baa 0x359e0748b729acb 0xfd26b4c0cb09b1 0x162c0d74d6b8652) (w 0x35be04087089adb 0x156a6b8c1330355 0x4540df4d7382a2 0x252c33c893c9aeb))))) (q (q (q (q (w 0x24f26bcc46b1aef 0x15e46744d7b8d02 0x35f6132839899d3 0x326a6bfc15f11b5) (w 0x162c5644c9b8b16 0xd844a84d81876a 0x3616133839c9b07 0xaca6c3c06303e9)) (q (w 0xeb43874d8985a6 0x363612a82b09b17 0x5846bf4d8f8712 0x296652c8ca89aff) (w 0x24f26c8c26b0739 0x5543974d93811a 0xebc1f44d9582a6 0x2ec46544d9786ba))) (q (q (w 0x16a42114d99874e 0x15ec3d24d9b8b5a 0xe841ad83e89b3b 0x367e0bc857086b7) (w 0x36861cc831f0739 0x25226d1c0851085 0x24f26d2c94b0cee 0x236a6d3c9490cfa)) (q (w 0x36a64a38011001a 0xac434886491aed 0x15e455988909b57 0x24c41cf83b50732) (w 0x32a435d83eb126a 0x2a3c3f289530f3e 0x19e4251894b0b96 0x24dc0f38dab127a)))) (q (q (q (w 0xadc16b82d51086 0x1eba559c9430562 0x174217857f0afa 0x17626187cd0f82) (w 0x10be33e86e71291 0x20d22bec6bb0d49 0x1c241b081e1148a 0xb5c32889371086)) (q (w 0x1a5435d82b705aa 0x15244a8886916aa 0x105c4a3893b184a 0x1b844a786811226) (w 0x2a3c4a9867d1292 0x19e44a58673129a 0x210a3d7c45908a6 0x24c416b85c50946))) (q (q (w 0x1a04489851716aa 0x254c35d87af1286 0x114c339894d151e 0x19e44a586e1129e) (w 0x1ebe22c867d1292 0x2542522c16f0731 0x25243d78dab8db6 0x21445b47af8cfa)) (q (w 0x19f436d89489b5b 0x128c52883149b5f 0x19f42c3858303ce 0x357c43443158ce6) (w 0x210c18a89430a92 0xadc16a82d7126e 0x10ec28b89451272 0x1aec3d786811226))))))))) (q (q (q (q (q (q (q (q (w 0x2a3c4a98daf12a2 0x253c2298673129a 0x252433c894b0dc2 0x253434e84590cfa) (w 0x24f422984590ce6 0x1ebe16a82ae862b 0x294635d857919a1 0x36a2668c57b1569)) (q (w 0x345c5e84da9800e 0x35243118701177a 0x1a526d8ca8f0cb2 0x123c49e46fd8dfa) (w 0x250c49f8db38af2 0x1bf432d8c250a66 0x251c49d8db112a6 0x14ce4a78d770a2e))) (q (q (w 0x15e467e848f00b9 0x24da02ec6bb1802 0x78c0f288431a8a 0x17449f8a4d10d2) (w 0x291c37986190882 0x24c438485c51062 0x251c49d857914a2 0x145c4a288d91272)) (q (w 0x21449e405d8d76 0x24c642188b70dfb 0x174528c5d31285 0x1964211895309e6) (w 0x251c49d86510cb6 0x253c6bb8633062a 0x15cc2bc8a5080bb 0x176432384610ab2)))) (q (q (q (w 0x24fa528c4c30d4a 0x1f3441b8a511a72 0x145c35d86f31032 0x1a5430c894f1aee) (w 0x251c299895100ba 0x34e468f4a51862a 0x254c6a484491586 0x14cc4a8805d14a2)) (q (w 0x35dc18a89471276 0x15ac0a0838880bb 0x24d427984ed074e 0xf8c12a82670846) (w 0xb5449b86070c92 0xc544a3893b0d36 0x1a04489867d1292 0x294630682ae8a67))) (q (q (w 0x15cc27685670c86 0x196c34787090846 0x1cdc41685330ca2 0x1aec37988251036) (w 0xc5428b89471276 0x1a04489867d1292 0x2bc422445338c32 0x331c5594c019a92)) (q (w 0x18fc3218617044e 0x108c27984ed0ace 0x244c29986950cb6 0x145c33e86811292) (w 0x1bbc6008953129e 0xc546bb805d1282 0x1b6c4a8893b128e 0x17649e867d1292))))) (q (q (q (q (w 0x369a299c247055d 0x353a02ec05d0dc2 0x19cc49e463f8af2 0x17602e8ab3929a) (w 0x1b842b3850d1229 0x24fa286c67d1292 0x1b9c49f442f885e 0x1b844a78579091e)) (q (w 0x107428689411803 0x11fc49d89471476 0x19cc4a684ab1286 0x19f44a4851700ba) (w 0x254c36d84488a1b 0x251c51d86e10a1a 0x253433e89491276 0x1e4a286c05d0ce6))) (q (q (w 0x145c6004cfd874e 0x2f444a9867d1292 0x108c27a8673129a 0x17451d83150a1a) (w 0x24da600c93b128e 0x1bdc1a483611532 0x1aec261807f1a3f 0x19f44a486e1129e)) (q (w 0x1a044898673129a 0x34e60b18dac80ff 0xe7c1d381a7126a 0x2534631836115a6) (w 0x190430b4c638ce6 0x189c1108c67055e 0xfdc1fc83c906fe 0x2244631893705aa)))) (q (q (q (w 0x253c03f86bb0b02 0x24fc43488430dc2 0x308463684b712a2 0x250460089430a82) (w 0x145c5e8856712a6 0x19f44a4805d1476 0x1a044898673129a 0x108c27684f509ee)) (q (w 0x24ec4a383150a1a 0x123e2bc848e80ff 0xb5c34b86430561 0x300430682b29803) (w 0x253433e894905ae 0x12e434089130ce6 0x17418a850d00fe 0x191434986169803))) (q (q (w 0x236c11382b50566 0x291c68f4c6382e6 0x318c45b8d030eb6 0x21a442181410d76) (w 0x12dc2b58951127e 0x30042a08c2118da 0x35e45e8894f12a6 0x17451d85170dc2)) (q (w 0x19cc4a6867d1292 0x13b427a86811226 0x251c18a850d0846 0x368a600c07f1276) (w 0x318e339894d096e 0x12e4681c2d70561 0x253402e831518c6 0x1a0448982690ce6)))))) (q (q (q (q (q (w 0x1fc2868c0108da 0x1740dd88b680bb 0x1fc600846d00ca 0x99c1cc405d8a1a) (w 0x17602e893c80ff 0xaca286c6751225 0x5cc5864c018d26 0x30063068c0098c7)) (q (w 0xad202ec05d1aed 0x347e1348bf1045e 0x2c9a6bcc31f0e35 0xaca6d6cd5b0986) (w 0x18dc3854db185aa 0x304e2798c129b6b 0xaca6dbc3250269 0xb5c159460f8c1e))) (q (q (w 0x36be6d7893c9b73 0x22441338d390731 0x32a41cf83b5126a 0x172c3f2879f07d6) (w 0x24dc42184a303ce 0x34e615b82d505ae 0x145c54789530d3a 0x19cc4a686791296)) (q (w 0x36ee49e86811226 0x12e416b86150565 0x252402e83151b76 0x244c339894d0cfa) (w 0x18562df893d0d02 0x254c30a8d390c1d 0x108c27984f517a2 0xc5428b89471276)))) (q (q (q (w 0x252433c894b00ba 0x244c339894d0cfa 0x352a307c93d0d02 0x183c02e85bf0a1e) (w 0x1844323450f9b5e 0x73c0a08d988c1f 0x210c49b856b116e 0x11b449a84ed037a)) (q (w 0x298c25b82b705aa 0xbc12a826708fe 0x1a5434b89530006 0x182c69884370c92) (w 0x251c37086e70c22 0x250c3078daf062a 0x253434089130a1e 0x252c33e89490ce6))) (q (q (w 0x350c02e893d0cf2 0xc544a3893b0c1e 0x252433c894b00ba 0x210a307c93d0cfa) (w 0xb5416b89371abe 0xc435d82b3056e 0x1b8421b8869129e 0x19646108c6d12a6)) (q (w 0x143c4a1860f0cb6 0x25344898daf12a2 0x19cc340894b1292 0x17449e86790cfa) (w 0x145c4a3893b062a 0x1762b985c68063 0xc562f086b70dd9 0x236a287c3030729))))) (q (q (q (q (w 0x11b2307c17502e2 0x184632786490906 0xfe230ac9471b51 0x350e16f8d3986e6) (w 0xf246afc36d07e9 0x2f7e16c8bde9b53 0xb4c286c50d1299 0x36ee18483969b5f)) (q (w 0x36f636d86e715e5 0x14ac2908bd512a1 0xf341e486149b7f 0x6a405d81aa9b83) (w 0xbc289811c8177 0x370e11082ae8a27 0x37161dc83b70c29 0x371e1cc80c70729))) (q (q (w 0x1ea6e4c2910d35 0x372e0d281a7052e 0x37361b683730c29 0x1abe35784f10dad) (w 0x15aa6e7c1dd1111 0xbd43534dd195e2 0x3756191830c9ba7 0x375e10382cb169d)) (q (w 0x12e26eccb910d49 0x2ec41f54ddb88fe 0xa4418f83dc9bbb 0x378608a88f69bbf) (w 0x2c7a6f1c0c303ed 0x9944104b1f8222 0x379e1118ba89bcb 0xad26f4c2d50561)))) (q (q (q (w 0x6da6f5c1f503e6 0x30e447b4ded82c2 0x37c608881bc9bdf 0x37ce1d281db07d5) (w 0x2825d2c1771749 0x10343234df585c6 0x444432440d8c9e 0xbd43544df790ea)) (q (w 0x37ee17a83389bf3 0x2e2620185e71711 0x2a7a6fec08710a1 0x15b26ffc113021e) (w 0x32d665a84d909de 0x3806001800b0239 0x1362701cb810e15 0x338c6e84e0589de))) (q (q (w 0x338e60284190b3a 0x193a637c49b18dd 0x20f2703c6490906 0x212a704c087011a) (w 0x382670488bf0106 0x211a705c0f50a0d 0x38364be88bb03a2 0x226a707c1630371)) (q (w 0x38464ad88bf028a 0x25ac46681451151 0x27ec33989ba9c27 0x385e2c585c69c2b) (w 0x192270cc6731299 0x382401a4e1b8cba 0x25dc04688ba9c3b 0x216c16989869c3f))))))) (q (q (q (q (q (q (w 0x3400387d89c43 0xb1c0034e239422 0x1c46f4e25859a 0xaba713c965001a) (w 0x3400381f503e6 0xe3c1584e298426 0x38b628f8ab49c57 0xe62713c0111c4d)) (q (w 0x447144e2f82ea 0x158c27784da9c53 0x1c00687949c63 0x38ce4638011118e) (w 0x238a701ce030de9 0x25fc003800d0022 0x1a74243866a9c6b 0x1aec63e4e378d2e))) (q (q (w 0x207640e86f69c73 0x38ee0b8817511c5 0x15c271ecbef0731 0x10ac4bc4e3f8196) (w 0xc941ca4e419302 0x92412182ae9c87 0x38b62618e2c9c8b 0x135a723c3c5196d)) (q (w 0x300c36b44d789de 0x392601f81369807 0x392e15a825f1751 0x1922726c6651bad) (w 0x394612f8e4f8cc2 0xaca71ec25b1c79 0x39561248e538486 0x1b52721c31d1c85)))) (q (q (q (w 0x129c4e246d59806 0x15ec45744a78946 0x5c447b4c038af2 0x219a72bc96102ea) (w 0x1a72447c88f03b2 0x196434b4e59986a 0x39760af8bb69cb7 0x16b42e984890355)) (q (w 0x39860b88bb69cbf 0x398e2b88c5508dd 0x6fa732c5791569 0xc341cb4e67822e) (w 0x162c4f84e6996fe 0x26e2601cc03113e 0x2172735c84f010e 0x302c4e34e6d8946))) (q (q (w 0x217c35d885a9817 0x174461d85bc9cdf 0x39ce36387189ce3 0x356273ac42b1279) (w 0x1dac3f947c58f8a 0x284244807c8fe7 0x2e6409a4e778136 0x2e66081803d027a)) (q (w 0x99c73cc48b0cd1 0xaca73dc71b0e32 0x89c15a421f843e 0x69c246807a9cfb) (w 0x99c3084e7f8346 0x3a0e133864e9d03 0xc52742c02d14cd 0x33c19843158dc2))))) (q (q (q (q (w 0x105c20c85bc9d0f 0x2d766018b5c9d13 0xfe2745ce891889 0x1b842f04e8d86ea) (w 0x3246e386b704ce 0x1c6a2f0c0131b76 0x135a6ddc7191cf2 0x1adc37185638ac6)) (q (w 0x3a3e11382b29cf3 0x3a4625684b30845 0x38ca749c02d0565 0x16da74ac2d10596) (w 0x34942428ac315e2 0x8944644e9789f2 0x3a6633d8677006a 0x15b274dc25f1c35))) (q (q (w 0x22d274ec46b02da 0x92434b4e9f9c12 0x3a8e25085c89d43 0x3a9616e82e31c65) (w 0x24b2753c043026d 0x24b620c8411186a 0x343e32c8d0f17a1 0x3a5e38c8e970e39)) (q (w 0xac2754c6230d2d 0x147c6574eab8516 0x1b3c1e087189d5b 0x1b6c33b88c89d5f) (w 0x3ace32c8eb19196 0x19dc4654eaf9d5e 0x3a9474a8e9e9d6b 0x3a7c72d8eb49d3f)))) (q (q (q (w 0x3a7e31586db1192 0x38ca75bcc350b9d 0x3abe7578e9f9d3e 0x396c0338e9504d9) (w 0x3ad432c86490c8e 0x231c40186db1192 0x3a56757862b0412 0x1c141928eb30e31)) (q (w 0x2f4475a4eb38d9e 0x3ae632c87189d6b 0xe1c355839f0bb6 0x1f543e88737101e) (w 0x222426181511ae6 0x15cc5788d251186 0x3ad446788c7117a 0x22dc46088cf05ea))) (q (q (w 0x18a436f86dd0db2 0x1b3c36d88c91d66 0x3abc45c8e951c66 0x22f45618eb48bb7) (w 0x1c0475a4e95918e 0x3672759c6231192 0x1c641e588bb172a 0x230c44484230cc6)) (q (w 0x2bc46928a3b09e6 0x232474a88c51d66 0x18a431187011c66 0x22e446388bd0c56) (w 0x1c062ed85171d5e 0x231c51d8a8f1d61 0x176e38085db117a 0x3a7c3678bd11d61)))))) (q (q (q (q (q (w 0x12d421145db8bb6 0x2e560b7856a8e03 0x230a6cec4590c61 0x1a0445f4e958af2) (w 0x3abe32c8b049d3f 0x22d2473c52511cd 0xf543904eb19d3e 0xb1c1584eb39a4a)) (q (w 0x25bc292886a9d6b 0x3af622a86309d77 0x3afe43285250fd1 0x3b0628f852510f1) (w 0x3b04442852113fd 0x273c29588749d87 0x3b1e29588629d8b 0x3b2620c841d0975))) (q (q (w 0x3b2e0b9817703e5 0x3b367618ec513b9 0x3b3e4398521136d 0x3b464fc852110fd) (w 0x3b4e441852113f9 0xa641578225169d 0x12276ac2070516 0x97c1584ed788ae)) (q (w 0xf341e48e329db3 0x3b7613482b09db7 0x3b7e20b8c6d1559 0x3b8617082db1c65) (w 0x3b8e1ba836f1c65 0x1aaa772c6e1119d 0x3b9e2618d591aaa 0x3ba612682470565)))) (q (q (q (w 0x33ca775c62b1c6d 0x1dd43db4cf38382 0x3bb622880488f6f 0x29d441e81e71189) (w 0xb8416d861494eb 0xb6416f86149ddf 0x3bce2cd8a909de3 0x4fa77acc210ba9)) (q (w 0x1ae41984ef781ba 0x210a77cc0cf05da 0x1b4421146fd8dfa 0xe940ef8abc9df7) (w 0x14f41b88ef6957b 0x304e29b8c129dfb 0x3bfe07e810311b5 0x200a2f2c40b0bc9))) (q (q (w 0x17bc40248038bde 0x178e2f785e2900b 0x37fa718c0c91c61 0xd9c6e64117822e) (w 0x29d653a8e0c86cf 0x3b126dec6e91b79 0x41477f4dcd9d82 0x32ee3648cba9bff)) (q (w 0x3932413c011104d 0x7c45c44e0d841e 0x39365668c5e9713 0x1d8265ec5211979) (w 0x1084671476187fe 0x36060ef8d8099c7 0x2e62759c20f1d65 0x81c7754b998412))))) (q (q (q (q (w 0x3b161088efc9d83 0x249a617c003185d 0x17a430e49278822 0x246e566891a8c3b) (w 0x191c324806708d9 0x209e10988269dd7 0x375a184c3090bc1 0x2c6f245e1841e)) (q (w 0x2e660028b989baf 0x23a493c417124d 0x2ef239ec7290e7a 0x22ba6f2c6130d6a) (w 0x389a77eca01038e 0x140bf4e2792ca 0xb40de417f8006 0x36c0af8e7e9dff))) (q (q (w 0x15aa06dc00b0792 0xc66d4e7f8ae6 0x272c251885e99b7 0x20ec251889a9e03) (w 0x19c14782709e07 0x3c1e1588f058c86 0xac2784c4170cd5 0x8541594f0b84e2)) (q (w 0x107c2f98eea9e1b 0x17cc34b4f0f8bde 0x3c243174f118be2 0x3c4e0af8bba9e13) (w 0xfda78ac1d91129 0x3b2c0dd4f1797de 0x2aee55d87929e33 0x27a78dc3cb1c65)))) (q (q (q (w 0x19c1364f1d80e6 0x1c6278fc6490c8e 0x44c6f54f2187de 0x12944dd4f23821e) (w 0xeb43c944a590a2 0x1924703866c9e4b 0x340088dea8cdb 0xb341098e251e4f)) (q (w 0x443f44f29858e 0x3cae50a8007001a 0x3cb64f08d59139d 0x1aec4ef4f2f93fa) (w 0xb545e64f3193b6 0x3cd612d8a809e67 0x2c6279bc25f055d 0xedc7144f39873e))) (q (q (w 0x199438e4f3b8772 0x199436a8d089e7b 0x3d062d68c209e7f 0x285450886bb1431) (w 0x2afc35d8e229433 0x1c00680110fd2 0x440fc4a199432 0x3d0e2f78007001a)) (q (w 0x7ca7a2c2ff104d 0x1aec5164f478022 0x16044f74f499462 0x1aec4a84f4b915a) (w 0xdd416683f29e9b 0x5ec71f83969e9f 0x101c20984709c7f 0xf0c7a244718816)))))))) (q (q (q (q (q (q (q (w 0xe4a7a8c39d0732 0x1c621c9c3bf05fe 0x14946ac4f538daa 0x3d4c6ab86d69eab) (w 0x5ac1c94d579b76 0x355c14a8f528727 0x19b414a86489eaf 0x3d6e10e82b29eb3)) (q (w 0x39fa784cf091c6d 0x2a843c94f5d897a 0x171c54d87929543 0x3d7e1668dc29537) (w 0x22fa7b0c6711191 0x92c4824f638856 0x2e9a7b2c3f90ba2 0x2e9e1ac852501d2))) (q (q (w 0x3d0a7b3c2f50675 0xe5a7b4ce431c8a 0x4546fb4f6b8782 0x444324df78a02) (w 0x21ec003887b001a 0x317662e871a9edb 0x4400680070fd5 0x1c0fa4f6f9412)) (q (w 0x1c4754f718022 0x3dce4df8011001a 0x3dd633f867b1435 0x51444f4f77806a) (w 0x2f2433b8f6e9ef3 0x84c7a181f50f96 0x176a7bdc3cb079e 0x15445378f7d8106)))) (q (q (q (w 0xb542e688531a5a 0x2b6c382869505ca 0x10842f885f31e22 0x1b74003841b0bea) (w 0x3dfe1fa83cf0796 0x1a5417285cd0971 0x17cc7888adb0e0a 0x106c2fa841f0be2)) (q (w 0xf2c36d8f7b001a 0x3dee7bf83f5079e 0x16dc2a88c631ef9 0xb542e688531a5a) (w 0x2b6c382869505ca 0x10842f885f31e22 0x4420d85f5083e 0xf441e786dd1ef6))) (q (q (w 0x27022a8c3f50796 0x5647bc4d2d8cf2 0x3dee33b89669ef3 0x15447bec2e11d19) (w 0x1ebc33d8b3e8aa3 0x3dbc10981f303ea 0x19940068011000e 0xdd41b785f30cb2)) (q (w 0x3c8434b4b3f8aa2 0x154437f86fb167e 0x1bee33b87ca8aa3 0xe5259fc013134a) (w 0x19fc3e54f21877a 0x3e061de87189eff 0xb547c1cf111c51 0x9541574b47968e))))) (q (q (q (q (w 0x19dc4eb4f85842a 0x3e260df88ce9f0f 0x3e2e42d8087138d 0x3e3607a80e510e9) (w 0x287a7c7c67f13a9 0x1c47b4f918cfe 0x527c9c00d0022 0x20e27cac7e703ba)) (q (w 0x1ea7cbc1dd03b2 0x3e660d581a700c2 0x3e6e4b4867912b5 0x3e765138679138d) (w 0x3e7e43f867910e5 0x3e8651486791391 0x3c2a7d1c6791375 0x3e8c4fc4f0b8006))) (q (q (w 0x5440ac88889f47 0x8ac785822e9f4b 0x39c49f422b8486 0x2142785cf8d10d2) (w 0x527d3c1c9039a 0x14ac2e24fa9801a 0x3e4e4fa8f929f57 0x3400880070f95)) (q (w 0x447114fad940a 0x19ec34089c29c47 0x3ec607a833c9f5f 0x2fc27d9c14519e5) (w 0x98c7274fb584ce 0x37f66fe89ba9c9f 0xfa27dbc103037d 0xac27dcc3530396)))) (q (q (q (w 0x16c12c4fbb9eb2 0x26ea7dec385070e 0x13d43694fbf8d02 0x68c03a85b49f83) (w 0x130c6fc4fc3834e 0x3f1607e81bc9bf3 0x22742d6899318d9 0xfda7e3c53b13a6)) (q (w 0xb641fb4fc985a6 0x35866b0855c9f97 0x339649f8f0b19c9 0x3f364eb866f13b1) (w 0xd27e7cccb0cca 0x2fc401a4fd18562 0x3f5633d891e9fa7 0x247c42680831181))) (q (q (w 0x3f6633c89b69faf 0x1ffc32b4fdb93ae 0x3f762c187aa8fff 0x29bc7efc161153d) (w 0x3f7e7ef81ba9fc3 0x230208bc1170379 0x160c3d64fe39906 0x11ac3274fe58b0e)) (q (w 0x323e2948c8e9fcf 0x86a7eec5871fb9 0x7ec10d4fe98466 0xbd46fd80231f7a) (w 0x3fae3c58acf1ece 0x1cc27f6c0230435 0x2a7a1a7c357069e 0x1ac0d14fef82ce)))))) (q (q (q (q (q (w 0x3fce0af8b0c9fe3 0x374e4ed8f311ba5 0x8c395876b0435 0x3fde12f8b1c9feb) (w 0x2d2a7fcc21f153d 0x1b845a54ffb8bbe 0x3ffe33989b69ffb 0x400657786db1695)) (q (w 0x26da69bc7631a6d 0x40164269003810a 0x23ba803c67713a9 0x2762804c2d10596) (w 0xac2805c9b70ce6 0x12dc34e500d856e 0x132626486aaa01f 0x3faa808c7891bf5))) (q (q (w 0x16c396876d0ee6 0x196c234864c9fd7 0x17442d48e90a027 0x31b480bc5d5202b) (w 0x213444e901998fe 0x74c0e781c5139e 0x72c43a899313a6 0x407636c8aeea037)) (q (w 0xe1405680231fd5 0x1e2c7b38dfb070e 0xbd41f48797159e 0x407e36d8aee9fd7) (w 0x1fce10d87f30c41 0x37ec11984450046 0x29f437a86f71ece 0x40863cc881b0f06)))) (q (q (q (w 0x1c2c12a85d91785 0x203441683851ba6 0x26dc33990210f1a 0x1c1c14e8b9d172e) (w 0x17dc4ed82f5074e 0x275c7fe8b4b203e 0x2e5e7ec8979127e 0x25726e9c063153d)) (q (w 0x3a4c6e94b97972e 0x275a6e9c0c10562 0x3f8444e4ffda00e 0x3040f081db10ea) (w 0x3faa7f0c1bd0376 0x26dc7f5c6790cfa 0x407e14e88ed1322 0x23ba810c3cd11dd))) (q (q (w 0xfdc1fc83cd06e6 0x90c47750239b52 0x409e11082b2a04b 0x23ba814c2d52015) (w 0x408c6d482cd058e 0x40861e49020a047 0x2c6a815d029172d 0x409258dc21501c6)) (q (w 0xfe45af82b317de 0x2e5e8158b9707ee 0x3c2c1a98be51f71 0x1c8a5f2c93f10ea) (w 0x3e141c2502581e2 0x7421f87a29f0b 0x11e402884eb014e 0x6cc2e385c90e1a))))) (q (q (q (q (w 0x2a8c415818f031a 0x1e443c587530eba 0xeb40a2858b070e 0x27643388b7c814f) (w 0x40ae35082d108f3 0x40b61e983d511dd 0x396a6c7c78b1b1d 0x19647ed502f8c4e)) (q (w 0x40ce5cb89df2063 0x40d638e8d231a49 0x19847fb50378cca 0x19bc33889d713aa) (w 0x264c4e9903713b2 0x19dc11089d49fef 0x40e632c89d70566 0x40d64c989d3206a))) (q (q (w 0x2764338902713a9 0x275c33b8b7ca077 0x23bc36587190cb2 0x40b481ec6a10596) (w 0xa4c0d1503fa056 0x40fe81f900aa083 0x40e434b86271695 0x40cc23c5039a076)) (q (w 0x3fdc47786cb0e32 0x1a8481f9039205a 0x401223ccb9713be 0x23a802c8c105ae) (w 0x276417586730122 0x23e14e8291200a 0x1cec047903d2015 0x3ac07880570e4e)))) (q (q (q (w 0x1d5c3c58c790712 0x264481583eb0f2e 0x25e41d2893f11da 0xadc460889d028a) (w 0x257423c8b9713be 0x1cee6c78796811f 0xfa26c7cd2315e1 0x5141d2901d0e76)) (q (w 0x23c4bc895d113a 0x40b2047c8c108f2 0x1cee4ef8479a056 0x1ae43638b8d13b9) (w 0x27342d2873b0e36 0x1e6c3ab8a471486 0x277c4e783ed0f2e 0x23ba39dc2b706a6))) (q (q (w 0x1c6c14a86cb2056 0x1cec2d784790e3a 0x33ca23cc93f13be 0x5141f287970eae) (w 0xadc23c889d074a 0xf9649f83531182 0x1b2c81c8ff711dd 0x396c7c344798e36)) (q (w 0x91c4ea867113b2 0x10c050473b8442 0x3fde2438c6c9f0f 0x1b12802c57b1ae5) (w 0x1c6c4ef44e389c6 0x1dac39546c5873e 0x17fc11b8ff4a057 0x2bbc37a8a7b1ece))))))) (q (q (q (q (q (q (w 0xbd447689d113ba 0xe841d1893f13b6 0x180c5ce4ff592f2 0x15c1c546038dde) (w 0x3ac0788b8902aa 0x180c6fd833f06a2 0x1b1435c86a71fea 0x2b3c3c58837148e)) (q (w 0x276c17a87970f36 0x25e41d083a3127e 0xb2c6658fcc8c07 0x27643388b9c8d8b) (w 0x1b3c36288ef05a2 0xfb457783550e36 0x277c14e893f0c06 0x180e4bc839f056e))) (q (q (w 0x275c1688d0f11dd 0x1b14339867913b2 0x1a5a362c9df136e 0x2e2681687130c56) (w 0x2e2481b903511dd 0x2e26367899313a6 0x27644eb86591d51 0x3fac339867915de)) (q (w 0x23b44c889b71696 0x25e45cb89df053a 0x3f364ae89db127e 0x23bc1a480dd0661) (w 0xacc10a873b1bf6 0x1cee4ae87211f9e 0x1ae47fa8b892015 0x1e6c5678a470e76)))) (q (q (q (w 0x2e5c4ef829d0f2e 0xe7c4ae893f13b6 0x20642ee87388e77 0x1a2c15f86f50fe2) (w 0x27444ee8aef07da 0x19c4337897911da 0x276433889d50db6 0xbd45cb89df2062)) (q (w 0x1ae44ae893f13b6 0x277c39d871b0e3a 0x3f341d0839f172e 0x2e5c362895d12f2) (w 0x40041f44739811e 0xbd41c3878b0f2e 0xe940a2893f13b6 0x1ce44ae8979113a))) (q (q (w 0x227239cc08f1182 0x1e2c1c381450d8a 0x25e415b83eb0f2e 0x3e1453d473b9182) (w 0xfa43cb8acf0f16 0x24fc4ae89dd15de 0x3f3436c82ed12f2 0xbb45cb895d0e76)) (q (w 0x2f40d3473b8e72 0x1c6a5c4c311018e 0xe9444e8b890d62 0x257439c873b073e) (w 0x1ce64bc8b9713be 0x257417a808f13b5 0x2f94460408f927e 0x3c2c1f286028e77))))) (q (q (q (q (w 0xe9444e88751182 0x277a1f2c9790e76 0xe9444e839f08f2 0x1ce41f289790e76) (w 0x11e64ae8b97011e 0x40c415886430cd1 0x33940a0856f0906 0x1d7452189cd1f9e)) (q (w 0x12f45cb89df0f0e 0x1e0c40686b90d52 0x257449f8f0b1ece 0x11e44ed871b0e3a) (w 0xe7c1d2889d07ca 0x1ce443a83530e76 0x2e5c4ef893f12ba 0xf9604788c112f2))) (q (q (w 0x11e626f84730f45 0x172407580f100b2 0x290c656855b0b8e 0x1e443ae87d31546) (w 0x10ec4e78159070e 0x169469285af139a 0x23b44e989d11322 0x15be2b988c11326)) (q (w 0x1c8a301c1451709 0x31e407580f100a2 0x1d740c782810e56 0xd2c1c387910ea6) (w 0x26441f583e906a2 0x25e449f88ed13a2 0x227430181450ae6 0x146460893f0ade)))) (q (q (q (w 0x3ac078805708f1 0x32b42ad85c70b92 0x1f3455181b30716 0x1e5c3ce87570f16) (w 0x2adc656428182b2 0x1c8c02b80590716 0x5640d980eb01e2 0x171c260852e88f3)) (q (w 0x1d5c59187db0ab6 0x1b644ed84790eb2 0xd4439581ff0f66 0x27444c88aef06aa) (w 0x10ec090893f11da 0x3e1a297c97902b2 0xb0c42689d9096a 0x264423c872b0582))) (q (q (w 0xb0e15b88ed13a2 0x96416084630951 0x1dcc0ff82bf0f72 0x11cc3d587ad0eca) (w 0x171c2e4805f09be 0x1f6c1c58cad0ab6 0x1d643ab878d1646 0xa0429783ed0586)) (q (w 0x273421d89cf02b2 0x22742d28d250b5e 0x1441d183a50742 0x23b44e989d11322) (w 0x25e414e893f1326 0x1ec2028c5731182 0xcdc2e383a309be 0xd6c1f684730ab6)))))) (q (q (q (q (q (w 0x2c8c39987db1f72 0x1d6c3ab82810f0a 0x5645218c590eb2 0x16bc4e6843b139e) (w 0x27444c885a51a4a 0x15cc4c988ed13a6 0x20247d9405f86a6 0x17c44e83a5028a)) (q (w 0xf9402888751e16 0x277c49f895d011e 0x1464608979172e 0x276202fce910bad) (w 0x406c028408fa062 0x1742028c9791182 0x3f7a140c9190a82 0x6ea15fcff314de))) (q (q (w 0x1ae45e842c39ba6 0xb0e16181bc866f 0xf960288b970d8a 0x3a4404c84f70355) (w 0x407a239c5d10ba6 0x150c7484479a002 0x273c254c5d10ba6 0x275c68783d689bf)) (q (w 0x3ffc33b8bef13b2 0x2e5c4ef86e113aa 0xe9423c452f87ca 0x24fc4bc83e5113a) (w 0x14bc4ae847993b6 0x1bd430d808e8a5f 0x2bbc1f4879b148e 0x275435c86c713ba)))) (q (q (q (w 0x277c370871b0e3a 0xf9444e83a5172e 0x11e4297897912ba 0x3e146fd408f92ba) (w 0x213426f887488f3 0x23c7f081d703be 0x1444bc899313a6 0x60a047c3e5113a)) (q (w 0x6ec0608a971c02 0x2b0c2cc81bd0966 0x2e5c4ef899313a6 0x401a1f2c051011e) (w 0x18a454789d70db6 0x276475189b689bf 0x1724766849b09be 0xfb43ce8aa30b8e))) (q (q (w 0x264c6928573056e 0x16bc4e781e513a6 0x2df226fc2bf10ea 0x171c33b87e52022) (w 0x1b6c11587048a5f 0x8542978ecd0c52 0x196433289d70566 0x15cc5aa8d230e22)) (q (w 0x7944e989931a4a 0xd4c26f85af139e 0x23c49f82bf10ea 0x2e5c4ef897900a2) (w 0x26da115d00b12ba 0x2af416b884d0946 0x22744e7808f0ae6 0xadc4bc895d0456))))) (q (q (q (q (w 0x276425089b6857f 0x15cc4e78abd057e 0x2574115889d011e 0x8fa15fc2b712f2) (w 0x1ca401b82190c3e 0x19dc12c40378ec6 0x277457780370ee2 0x9ec37086d913aa)) (q (w 0x276c17782f300a6 0x2fdc1c48387031e 0x1e643cd878b0ea2 0x21340ed8df30f2e) (w 0xafc2cc83e51892 0x23b44e88991056e 0x2e5c4ef829d127e 0x22741d2808f0ae6))) (q (q (w 0xde4bc895d0456 0xde01b82c300a1 0x1463cb878b17ed 0x1c6a047d029006d) (w 0x394c47742198652 0x8fe557869a8457 0x2fda15fce5507f1 0xcf2161c7e50e6e)) (q (w 0xf3c11542f39e1a 0x277c5af83f907ee 0xde0478037172e 0x2fda047d0031181) (w 0x1a044db422b8f1a 0xdc26fc91f07cb 0x2d542458422806f 0x123404f452f8d36)))) (q (q (q (w 0x15065238b8a891b 0x85e1ab82170671 0xfd21abc0eb2049 0x19d44ec456f86de) (w 0x186e6128aac8c07 0x309230fcc250ba9 0x19a62e985d50b5a 0x1b16395876f0bb9)) (q (w 0xf9a39cc67f123d 0x138c355473b9512 0x138e40a85dd0d4e 0x1cae39587310ede) (w 0x1a9a3b1c67b13ad 0x1fbc0ff85dd0d7e 0x138e3f884e283ff 0x174a3b7c6590d35))) (q (q (w 0x3c2c4604785896e 0x14be279852e8f63 0x39e23d9c5170b9d 0x21323dcc6b70192) (w 0x3fdc6984809810e 0x20562cc85d30ba2 0x26da476cac30ba1 0x1ba45a548099012)) (q (w 0xa543264aaf806e 0x199c2624b858512 0x1c02262c69b0d3a 0x13162628667895e) (w 0x1c0619483250e31 0x2ff25c4c3e31a15 0x12d434e4b8b896a 0x3740d34b978c4a)))))))))) (q (q (q (q (q (w 0x31265c58d2697cb 0x174262ccf131fbd 0x30d43344cad984a 0xd8c77b4ce58b52) (w 0x374e03981aa9a4f 0x37ce45586bb115d 0x29ce5398b511435 0x26125a8c35507d1)) (q (w 0x19e44c14e798ce6 0xd544484f0d92ee 0x3ece133900c9f0b 0xbf27e6c4c30e49) (w 0x15e44f748e591ca 0x19e44a54fcf946e 0x3fae04289769fc3 0x2f1a7fac25b1c6d))) (q (q (w 0x130c3544ff78572 0x1f2c33b87ea8d53 0x401e0418034a007 0x272246bc26511ad) (w 0x172428f900b8946 0x2344e450118b8e 0xd4046889aa03f 0x40a633b8a28a04b)) (q (w 0x142a816c0851375 0xd2818c3fd0802 0x85415090338566 0x2cc47242a1856e) (w 0x18ac34e48e583de 0xd4416083eca06b 0x40de33f80348583 0x3d8646686e11ec1)))) (q (q (q (w 0x328a81cc67b0069 0x252a81dc0f515ca 0x15e4386503d8cf6 0x410e1578e1ca07f) (w 0xac2822c67f1445 0xed444d50478592 0x412e0468034a093 0xd2826c6e11669)) (q (w 0xa44754504f9c7a 0x127c63550518532 0xd2829c4270a3a 0xbfc1ee50558d02) (w 0x416681c8982a0af 0x3fae45d8feb108d 0x2162816d02d10a1 0x147c2e340838106))) (q (q (w 0x171c28f885ca0b7 0x19bc4e25011a022 0x3c0c6a8505d8cf2 0x3c046a8505f915a) (w 0x404482f858b146e 0x2534337894aa023 0x212c2508858a0bf 0x19d401a44a7894e)) (q (w 0x418e042885aa0c3 0x2702832c4c31a19 0x41a634090678cfe 0xd2629c14718a5) (w 0x364c45b506b9f5e 0x1a0433a89c49b27 0x2202837c03520db 0x360c43450718cea))))) (q (q (q (w 0x30444364d83975e 0x3a44314c11975e 0x21ca839c5011e16 0x306c42350758d02) (w 0x84c0068f709837 0x23f42bd8c509ee3 0x44006818091fb 0x108c331871c98a3)) (q (w 0x196446550779a4a 0x41e633a867b119a 0x27ea629c57b18a5 0xd45ad86750cb2) (w 0x388e5088e22a0f7 0x3cf283ec49b0edd 0xd54421507f878a 0x234466508190ba))) (q (q (w 0x19c321883ea107 0x4216235864c907f 0x234a843c2e3205d 0x51c4f54e959d2a) (w 0x3dc41ce50899152 0x16143d6508b904e 0xa9c1c545858b12 0x6b47044589867e)) (w 0x423e340895aa11b 0x42464ad808d1171 0x8f2849c49b19ad 0x11ec51f06aa)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(24,14564114486),(26,1425454),(27,117660227911766),(34,7822338328240803946633),(40,11843327642267988451354),(46,1585388571379564576),(47,68917073743777711762456721),(63,1058449279075868826),(64,1715924790516842528),(65,1080943082922696735),(71,117658348077073),(83,20771215915279992755492794126762762269),(92,65289816507438526236926088),(93,990895282651816076),(109,58337349292467098156687504),(118,12618090908207934595091),(139,100615985381462),(191,837756402579759239),(208,121508719665298),(215,37783211944482009621430304),(244,80273610948643),(249,873790146729820294),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(255,549957784193497929607120731413282958934050),(256,873791246241448070),(257,873793445264703622),(258,873797843311214726),(265,107214464712872),(267,11437526291494759424041),(268,1139531664621772981),(269,10847144907794660253702),(271,96768768680071),(276,819750800968704134),(277,15385102504420222361626),(278,1035923583082487942),(279,1035927981128999046),(286,299610809352780439751368302624),(287,106394364519677170971017248),(299,9150422825756194070571),(300,10994736874783114616842),(310,837765199746654346),(311,1053937981860438154),(312,1053944578930204810),(313,1053944579064422538),(320,9187564041576979857602),(336,401447),(351,106114684674217),(352,11806208971389213605905),(353,13023919262985399754778),(354,2271877479334687806636249575604240),(377,11437774055445365186582),(380,11289668611578937106450),(381,11289920813158069854226),(382,11289920815357093109778),(387,1094477526070542490),(388,9003105586046356021395),(389,1089973376620331187),(390,1089971177462849682),(391,1089973376486105234),(392,1089973376620322962),(394,5030641769895663112414069523923122),(397,126034796609696959604080660),(410,916177787583101432530488442964),(411,1139543212648267893),(423,123617129618052973334986786),(427,117570471175457090184601610),(429,11806208973589042167833),(435,869296444452053046),(436,136902151209143),(446,1116998273120780440),(448,1116994424628682904),(457,6899906541816393212043),(472,931039717331005828323848421448),(497,1085496717980950733),(498,14362001455),(518,8670987639222433071242),(519,14794739153262386675778),(535,100061330137142),(538,126458200129735),(539,117661167575174),(540,126457260597382),(548,9335169527061703000269),(551,132506990485703),(563,12175328513094859710474),(566,119860459298954),(567,128656552321162),(568,1135039063264878779),(569,564568668108927922370963021969),(572,52178486817342868605389232924977979442),(582,995409880616927377),(583,37783175050993312446734415),(594,1008885488952279121),(595,131951059804241),(596,8412728728487013326993),(607,1058466873409224843),(610,616566985757421325704538464401),(612,7505328435577908255056601729613842),(613,846853145309220565352855535686),(619,995415378779332754),(620,1089988771796639890),(621,1089990970819895442),(622,68915893012521213693763723),(623,14362722390),(625,8276139231400080858977336694308914),(646,131953610571830),(647,1094478076094881962),(649,896316391606640786),(653,122408203798455938494070850),(663,72846193342493847952310448),(665,1049435481946013865),(670,9187505488733100589209),(672,1896143544348737592),(674,708168201471382084932696539167),(678,136902151110809),(679,9150634522432981614804),(680,139104932995265),(689,995413179554291858),(695,136902151209141),(702,13651153631026661310546),(706,123314123386407213708361757),(708,777520038599202472565867233302),(712,2028478672963555933725056765018140),(713,132504104665233),(732,1135030266232520860),(733,12987016787981636993041),(737,29319845722928921511723030),(749,9335174030106943537182),(750,194620672491619),(752,9150670557827942441133),(753,1859799),(754,16242262243),(769,131955757334575),(775,6899902026121131114550),(776,1058470171877130378),(778,819754099772031030),(781,75264524628598617919791298),(782,2454431560583041301546289728946210),(783,9187505493131415617730),(784,13282160193960348811304),(791,1117020816129196200),(792,1117024664621220008),(796,69293514628534381390676508779802746962),(799,1393953122411287568156757261497446545846714400),(809,8634067138824306376842),(811,13429734148749316948012),(819,8892357580805304238225),(820,9187505493131415535773),(821,1135037413930401964),(822,9298240006267967209642),(833,14905473672996545216558),(852,13651113095329869389874),(855,136355885244596),(862,13872496542212319518776),(866,262474119626695491017844785186),(873,1135043461982863572),(874,9150688575525389566132),(875,1117027414004367540),(893,1035908187906162795),(894,100065222246431),(896,139104060121269),(913,14351864145614343323654),(914,13651153631026661179442),(915,14499438098204019736582),(916,14647012050793696149510),(917,4125806661722910743014263376384913609589063714),(918,14942159955973048975366),(919,15089733908562725388294),(920,15089887040847405711394),(921,3449143),(922,1932097572630560800),(923,3547451),(924,117659421958230),(925,19647258443769736931442730),(926,193138595101796551330933850118),(928,3219733),(933,3449113),(934,3514649),(935,3547417),(936,3416349),(937,3514653),(938,3547421),(939,3383583),(942,3514655),(943,3547423),(944,262473514573395310948597170186),(945,128657222451247),(946,14499591248083033849922),(947,14462751815227515977774),(948,990912324880752787),(949,3186983),(951,1139543212648169648),(954,3350827),(955,1139544861915447469),(956,3186995),(958,1103515515208163498),(959,3219811),(960,2892087),(962,132506252443793),(964,3547447),(965,3383611),(966,3416379),(969,14020088512500852293692),(970,711649014735487006),(975,3547457),(976,3252579),(977,2028448957264014187361744988487686),(978,29319845722916825340444701),(979,1085497266528657577),(980,3285347),(981,14942313105852063088706),(982,15052993570294320398402),(983,1085473624813813926),(984,7896026205551489368087),(985,123709823778905),(986,1085497266528428177),(987,2711851),(988,9003105606939358675099),(989,3187027),(992,3383639),(994,284755528881373903497283764246),(995,3514711),(997,1035908187906162790),(998,3383643),(999,2842911),(1001,3514715),(1003,74962293209726508034818217),(1004,1089951383434608754),(1008,37782916796570231252451357),(1009,1080944184179867760),(1011,702641815480746012),(1012,1116972981198831736),(1013,1053922586415644778),(1014,125903880405126),(1017,277330306866150141094611181574),(1019,15705358563),(1021,73146911988722182323912850),(1023,14905473674646081077292),(1025,2040035),(1026,1859767),(1027,9334921798841869369497),(1028,117657408553007),(1029,1445753894462185570),(1030,3416435),(1031,3449203),(1034,626472622208469602208008650905),(1035,1302551),(1038,36574286124867380446691360),(1039,11585118278274758623261),(1040,8929066404872709161106),(1043,1026919683100868776),(1044,11806208973589243494429),(1046,3416445),(1047,1085489020191482032),(1051,3383667),(1055,15906463915),(1056,1139543212648243401),(1074,684627416971264024),(1094,1053937981860438171),(1095,6420169582762187407393),(1113,539798683541831705747122258066),(1130,1085497267132694729),(1131,846779546028187787),(1133,819735405792378934),(1135,837749804301860922),(1137,864771402066083904),(1138,282270278373146871828672757766),(1139,4464634531228745654297),(1141,80273610948686),(1142,9335079445721628868802),(1143,963869287847886934),(1145,981864992377716826),(1147,1008886590141939808),(1148,1302555),(1150,240187873930778806523334483997),(1152,626472622171585122908373622984),(1154,8154433764214355206280),(1156,9298244509318241714379),(1158,9335151511563212128465),(1160,1135006073687965820),(1162,8929215044004330766538),(1164,8892357587952868163778),(1165,73148646153823890047664332),(1170,8892357587952868188354),(1171,76473487400253688167137481),(1172,8929282601297611768013),(1173,8412710713539151020189),(1174,76171219020334487710736585),(1176,100066162507830),(1177,1139543212648308937),(1230,9335151511563212128460),(1292,76171477310752275358351477),(1308,1884273),(1309,1026942225639678146),(1310,16108011694),(1311,2629919),(1312,1445673074652561430),(1313,10551947470165694996502),(1314,986391685037899933),(1315,3449209),(1316,3088705),(1317,36574286156377732283760672),(1318,8412692696941886718105),(1319,29319698112917294823981078),(1320,1049465718582927530),(1321,36574286124865180886564896),(1322,2892063),(1323,3088695),(1324,309517654212968340240143351840),(1325,2892091),(1326,1085496716772614289),(1327,36574286084320138245832736),(1328,15839617219),(1329,1026940026280878283),(1330,1544801200426909752),(1331,129205167055014),(1332,86441553801713007995387935),(1333,8855139778499468304443),(1334,10671546515),(1335,10671562887),(1336,12987016787981636935697),(1337,16108044518),(1338,1008911880251637793),(1339,8965991420966902775942),(1340,282280554095039643588122443794),(1341,11437526296992653131814),(1342,11806479192865622130736),(1343,109962371203209),(1344,132502896615594),(1345,132506923163821),(1346,139104596893867),(1347,2629947),(1348,1445688469694595114),(1349,309514328670813196232205615135),(1350,8154325639884241059904),(1351,1139543212648366288),(1352,8412728728488691384474),(1353,1139543212648317130),(1354,10588976081698453446681),(1355,123709018415257),(1356,132504104665263),(1357,309521584070576447957808676896),(1358,14429708441),(1359,963850593868234838),(1360,13688047119174080364604),(1361,3514721),(1362,2892097),(1363,1445708812874547232),(1364,1031448022679232632),(1365,132504104665257),(1366,132506252411081),(1367,14362820694),(1368,309521584070549411513952895005),(1369,16107618358),(1370,29319845736440270149648410),(1371,2842939),(1372,2580767),(1373,12802603403636021887036),(1374,29319845686888028321480733),(1375,1134987379708313724),(1376,6862904954082770862138),(1377,9335079445721964413122),(1378,1085496718383251629),(1379,139102986444973),(1380,29319845722916825407553568),(1381,878304192523108507),(1382,14765744323),(1383,3383607),(1384,36574286156372784414244886),(1385,36574286084320138514333728),(1386,2629943),(1387,2810167),(1388,1292563883072208918),(1389,16980418780),(1390,3449175),(1391,2810143),(1392,26599578080260235488083990),(1393,3088727),(1394,1292563883072307222),(1395,8301904128513366237320),(1396,96768768712843),(1397,106115489980589),(1398,139101174358189),(1399,9150548936445525671993),(1400,9335079443522806939842),(1401,9150593984536427307062),(1402,2892119),(1403,9150593972441799458873),(1404,12550660235),(1405,7121289991997713752188),(1406,14315123807345938333762),(1407,37782916774058281436413978),(1408,16980418748),(1409,1035927981598785687),(1410,16107421726),(1411,1621353595046060072),(1412,12885827648),(1413,16107700288),(1414,87421510426771),(1415,102815008759955),(1416,120409073901718),(1417,102815008735371),(1418,1062978718233223343),(1419,14429905055),(1420,1085473625686343855),(1421,50478224155869445255217178),(1422,1094504467595583658),(1423,120410952949907),(1424,127005875372207),(1425,3416411),(1426,2842967),(1427,1544785255830536218),(1428,12765664863547799822362),(1429,9335137992517120303182),(1430,132504104698029),(1431,139104395731117),(1432,16108011715),(1433,9298240006267967611082),(1434,15436333086),(1435,15704768542),(1436,1134992872366907451),(1437,8486340029205837258813),(1438,8929061886975671803965),(1439,1053968769729249414),(1440,9298212941231439749181),(1441,12885426223),(1442,12886327360),(1443,8892199937223676985390),(1444,121508115734677),(1445,15436791894),(1446,8265123215508995563547),(1447,74962293209726508034556072),(1448,11806461178467179749408),(1449,8486340030308973068315),(1450,132505715417264),(1451,16108044462),(1452,2150183021712667094620374800023562),(1453,128657894260832),(1454,1135030266030686301),(1455,12953493680),(1456,11745411121),(1457,3039547),(1458,76171219020309195453202601),(1459,118208171557017),(1460,8080646800016091431062),(1461,1116998273120780461),(1462,1715907196183052320),(1463,37783211921949166198521888),(1464,1292583676697788442),(1465,2332704912893443004169322554933270),(1466,3039543),(1467,87421711728787),(1468,65289669010057027776749704),(1469,9298010295746184970396),(1470,7651246166),(1471,102816753819802),(1472,3121529),(1473,102816149790893),(1474,129206173704365),(1475,7121222421509420777611),(1476,42041886283447707976425676387663806658),(1477,1085497268072161425),(1478,13872496542762679066649),(1479,9298275992726473170974),(1480,3088755),(1481,1670866251771428886),(1482,990912328639144093),(1483,1085494517279621265),(1484,6789163014883785252999),(1485,977373487780929670),(1486,8053899350),(1487,9150639008432972570679),(1488,16711041110),(1489,8053997654),(1490,8265127720761850642528),(1491,4464580488031405129753),(1492,1053944579131490442),(1493,1441255788969918496),(1494,262466865186225991416331452422),(1495,1116976274834137143),(1496,1445688469694529562),(1497,936852638154465425),(1498,8053768270),(1499,118208171557011),(1500,10671570967),(1501,100615985512595),(1502,16242229475),(1503,3121467),(1504,129207784136843),(1505,129207784259693),(1506,8892393616199057277072),(1507,11806461178466844147744),(1508,1139543212648317098),(1509,11744403495),(1510,129205167063215),(1511,849303339624973870246088081440),(1512,1139544862318485724),(1513,7084261359569871495198),(1514,16710811702),(1515,1116999922856960055),(1516,13651108582383788974135),(1517,11476918411),(1518,10671595659),(1519,106114483200145),(1520,5132063721132004355723840632217738),(1521,1117027414004408500),(1522,8117414168678488031385),(1523,309519768837001462063827255318),(1524,68916704763853643288092819),(1525,990912328639144083),(1526,139104060407989),(1527,12685009069),(1528,11745444009),(1529,262474119589653374185372729350),(1530,1053944579131490459),(1531,11585073225236054728730),(1532,869287646546985096),(1533,96218610188433),(1534,1085497268072218825),(1535,1040455772024938535),(1536,1085495618804785327),(1537,1135026963334570077),(1538,14698438810),(1539,2028463815567242959403672777801746),(1540,1693488158186602552),(1541,1135040155125456974),(1542,1139544860908855483),(1543,1396207697464320022),(1544,1116998270905163831),(1545,68917073748282960992985282),(1546,7084252354570109820987),(1547,8412710712439907877058),(1548,96768768565387),(1549,105562780467247),(1550,74962293209726508034818248),(1551,9039931536143424225474),(1552,8412728726839155589314),(1553,7084401006900703273116),(1554,9187505493132019597506),(1555,8412728729038447247554),(1556,13872496542762007986201),(1557,129204361674891),(1558,1080970025589129360),(1559,62871522186868501603516555),(1560,66801195268999683409158331),(1561,9150454358654328406168),(1562,8892357587952331268290),(1563,14698143883),(1564,14429708423),(1565,15101264077),(1566,1117016417008984216),(1567,10671579283),(1568,1302675),(1569,12953518253),(1570,15101296841),(1571,139104060383445),(1572,5132046388157954950503711359869073),(1573,119311374540934),(1574,1139544861244612796),(1575,106114617524369),(1576,564566551012904980684949651611),(1577,29319808829410534100279318),(1578,120410617782426),(1579,10551929440923711389721),(1580,7896030709701208490070),(1581,123709823754385),(1582,139104597278893),(1583,8634067138824709439682),(1584,11806479192865420607517),(1585,120407194804371),(1586,986391685037965471),(1587,1085497268139204777),(1588,1121528813870252208),(1589,29319698144468883111936022),(1590,8412728726838417309849),(1591,132502963167313),(1592,132505110650929),(1593,113647919311233919278841905),(1594,134702725243050),(1595,26599578080272879938953242),(1596,10551803340134145040406),(1597,5756068777307792465944),(1598,4612208486017445355549),(1599,123708816728209),(1600,1139539913509396685),(1601,12550660253),(1602,14698143901),(1603,1544765462205054998),(1604,596758131887771846590951170242),(1605,16926990841650492131721238),(1606,1558296054712623130),(1607,12987052816778052313120),(1608,106115221495953),(1609,1035925232752582790),(1610,139101174431901),(1611,106115422945437),(1612,6826088024929725456524),(1613,37782510927659966457446429),(1614,36573843362462369216593952),(1615,1085473625686343849),(1616,1950088878576943126),(1617,10551929453568162258970),(1618,11806479192865622130720),(1619,1878069771875745852),(1620,11806479192865622065184),(1621,1058469622188753101),(1622,9187505493132220924098),(1623,36574286156395326617550880),(1624,1139544860908806325),(1625,940939013525403965817992208413),(1626,599229175598864247485581377675),(1627,8929070911221921120426),(1628,11437373169657520209951),(1629,1139544312226996437),(1630,3579060207452397232153),(1631,12282224793),(1632,1697892797673570336),(1633,1139544312227045589),(1634,106114683740217),(1635,15101239504),(1636,869297544366366874),(1637,1139539913106366621),(1638,132506990280809),(1639,76473561164708137047490754),(1640,29319808829438021958082586),(1641,1585381974309797920),(1642,36574286084320138514137113),(1643,596758433233301074223644999712),(1644,7969822195092963901585),(1645,981886983818403975),(1646,1292568831210225696),(1647,129207784521837),(1648,626470506330048875623198916802),(1649,1139531116543705242),(1650,75264524628598619060584605),(1651,309521584070549411513952870417),(1652,309514329630174497402702397472),(1653,12618009843415447429145),(1654,132504104689837),(1655,10670530583),(1656,8892393620597372199057),(1657,10551785325185745502233),(1658,12617969311018800898073),(1659,2271899778577775247328590166507564),(1660,1085497267401105584),(1661,2271889873848535090615370251567138),(1662,114852565094406981989965883),(1663,12282224775),(1664,7626953570371634206016490371997718),(1665,132502896590993),(1666,792728652710289544),(1667,16712073390),(1668,1139544862318100653),(1669,626472924218563573681246240962),(1670,12765709898993713274909),(1671,1139543212648267957),(1672,9335169527061367455956),(1673,846779544618852499),(1674,132506990542953),(1675,1062978719844114637),(1676,1121523865061097589),(1677,14020088509751939113052),(1678,5132063721132041249219137427275970),(1679,8671005642625087791238),(1680,931027628072796158036596424736),(1681,132506990485680),(1682,9335079443521531822237),(1683,7969817698090674757768),(1684,64383048328715367900954771),(1685,120407194837142),(1686,15435915366),(1687,1585320401054588960),(1688,9335169527061367455961),(1689,11806461196059701379097),(1690,8265136760399987286172),(1691,2271899778577775211286597128749090),(1692,106114684625049),(1693,9334921798840996798588),(1694,93696068076206599713513494),(1695,132504104698001),(1696,1139543209829179537),(1697,106114214731921),(1698,1085495067505336465),(1699,1085497268072095913),(1700,76473450479740094625972418),(1701,1117015867454570701),(1702,13624402059),(1703,1282437145588709876344517400990511179273355296),(1704,12987052816778589241376),(1705,990912328840200339),(1706,3039575),(1707,626472622208523650349258932396),(1708,12618090910408166268950),(1709,12618090910408166268998),(1710,309521584070535900715876286496),(1711,106115490029721),(1712,27808651491857247890653210),(1713,9335174022963675136194),(1714,1139544312226742453),(1715,2332704912893443004169322554933273),(1716,1089988771796639923),(1717,134703127953589),(1718,37783211944479808718897181),(1719,37783211994024354570240032),(1720,66498926812511039862808716),(1721,12765561280206010277917),(1722,118208171556999),(1723,15704965174),(1724,1139544860908757171),(1725,12214255663),(1726,846779546028163211),(1727,6715331001493094449206),(1728,4612122915974116933661),(1729,1116992773347090489),(1730,1058448728716075162),(1731,873792346357121158),(1732,106114617491601),(1733,14020088505352482938909),(1734,11812593707),(1735,626470506366924345523415040176),(1736,1058448728715903115),(1737,100066161770543),(1738,123615100291544634567647238),(1739,11806479223652350337056),(1740,37781330205425513064038426),(1741,8412728729037172129949),(1742,1117024664621359272),(1743,986403780672577695),(1744,102816485294234),(1745,819734302320672799),(1746,128658296979510),(1747,15436529718),(1748,106115020071065),(1749,127005807804470),(1750,34760011924706101771681818),(1751,8855306450176104865846),(1752,132504104591526),(1753,450647957474929413375727951926),(1754,14020088509751536091179),(1755,6973684495517471637640),(1756,132502896558225),(1757,9335151511563211866284),(1758,127008626122806),(1759,819708464468508697),(1760,7121294492848293650486),(1761,1040428282691272873),(1762,7121294495598012334134),(1763,103366643761299),(1764,1085497266528559277),(1765,66498447057536491931697290),(1766,1008923974476701785),(1767,5829873742162616893457),(1768,76472970792326687394119834),(1769,8117414164280441471121),(1770,1103514961828012178),(1771,8929066404873044705419),(1772,1697920838911410258),(1773,1008921229120831632),(1774,19647258443765338347929626),(1775,9298023808193931911324),(1776,67707778714526292569571424),(1777,873796744135131270),(1778,15235178663),(1779,8633913996643820191879),(1780,132504104591530),(1781,873794544776331398),(1782,87421711728779),(1783,8265109706362737213536),(1784,14429708435),(1785,9298248970029465772060),(1786,1085481870748164232),(1787,7932816107608877383704),(1788,111829918476942290041921591),(1789,11437499272096421175334),(1790,123154966773807),(1791,716156463526002742),(1792,963870386017198219),(1793,37783396497499936803749944),(1794,1089992620221554834),(1795,129207784546474),(1796,10604380207),(1797,12617969311018801094687),(1798,9335169526511208620205),(1799,102815008792726),(1800,837756402579128347),(1801,8855274911783164182555),(1802,16107962464),(1803,12987070831177165439005),(1804,131953609793590),(1805,1085496717980573866),(1806,11678236816),(1807,105563719991343),(1808,8929021365024385925136),(1809,1089970077414260850),(1810,8412584591307564245127),(1811,837768498281513018),(1812,8412526042313250930856),(1813,851283145722814619),(1814,299616249703458678613349761050),(1815,846779545692659851),(1816,133055739748507),(1817,810742502202261534),(1818,864790096045736000),(1819,9298244509318241452204),(1820,37783396492986989851140125),(1821,7084391984856363483200),(1822,102816082665626),(1823,986399381686542483),(1824,8486466149785069477952),(1825,102816753819818),(1826,101716571013289),(1827,76473487157030168680571050),(1828,7969898747490334834823),(1829,837765749569536138),(1830,1053963273782313164),(1831,1139539913509134509),(1832,1139539913509036205),(1833,101716638163113),(1834,12416573609),(1835,8264857502583775559738),(1836,72846340947976033335263408),(1837,1139543212648366256),(1838,118208171581587),(1839,1013422628717961364),(1840,118210050646163),(1841,1053962723422060682),(1842,37782510941183411468107802),(1843,118209782210714),(1844,73146948904731627220058258),(1845,119856431841327),(1846,9150233644883486842959),(1847,9298248963432396005392),(1848,9298172442927037055132),(1849,1139547611231781052),(1850,819711762869313590),(1851,6494028618853308776584),(1852,131954280882240),(1853,626471413208682846405227020459),(1854,127005338452103),(1855,120410617364573),(1856,8670987648018593210506),(1857,1058470170803527855),(1858,1058448728514551943),(1859,9002857885867424759829),(1860,1135028616763613340),(1861,1135030815786868892),(1862,136902151110825),(1863,127005405601927),(1864,8412728724089973784721),(1865,96768768532615),(1866,9298140884736309698590),(1867,76473265980763713637466300),(1868,824250551633797150),(1869,1085496717980590253),(1870,1058466873409249419),(1871,10603585566),(1872,1085497268139139241),(1873,12987016787981905813536),(1874,8892141388778314014750),(1875,7969898747490334834833),(1876,1121528814205984944),(1877,103915661418669),(1878,36574286156395326550442016),(1879,1139541013624504350),(1880,11678236702),(1881,76473561164692741804105885),(1882,106114617548970),(1883,72846193360509896266252482),(1884,1139544862318485692),(1885,9150422813659485626426),(1886,1117024664621293736),(1887,74959009283906837427200087),(1888,9298280541963685331113),(1889,1117015863091470423),(1890,75263159416390583672053896),(1891,5829855740962542395422),(1892,131955691233424),(1893,8080547694432385982598),(1894,1117015867252736089),(1895,963853889651286094),(1896,8634085116382599127127),(1897,8929233021562488823895),(1898,614091105678746976315996758189),(1899,941344690761965702),(1900,129204428857517),(1901,7121294485151041167390),(1902,129204428857483),(1903,8892357587951592947865),(1904,8892199937224012447774),(1905,9187347845151808798750),(1906,127004197142558),(1907,34760233285634986286137366),(1908,15637799081),(1909,1062978719844090060),(1910,896308694488260742),(1911,8892199938323725557814),(1912,7121262966551994310710),(1913,8412728727937257545882),(1914,8412728725739174199490),(1915,7969822201690302128264),(1916,6936804533559882047509),(1917,76473598022154291630325941),(1918,9298167905236373741599),(1919,11208482951),(1920,1134986279256858705),(1921,702640713217220636),(1922,130305752514731),(1923,1067464724600717487),(1924,5111781311226231937892171847663784),(1925,963870386016215063),(1926,15705047104),(1927,15772459226),(1928,16175112368),(1929,100615985537171),(1930,7084252339176946802713),(1931,106114684674221),(1932,986394982230515846),(1933,76471679385112646035685406),(1934,936845491127427217),(1935,8707921672960638042284),(1936,1139516821147631786),(1937,7158160955549053804682),(1938,114852565094406981989916701),(1939,68915929865478614002499718),(1940,1026926829993599151),(1941,1116991675178483832),(1942,846818694760842776950768074774),(1943,846824135148410040490903928854),(1944,9298249001915302977622),(1945,1085496715766096047),(1946,132503701938349),(1947,1058442681200779430),(1948,1085473625417834557),(1949,68915893012529460567990440),(1950,1139543211641372845),(1951,76473708765689468830515373),(1952,68917073748281861346967709),(1953,124806650757288),(1954,8412557571359201657000),(1955,564559297457987292910505246854),(1956,9298249016208954138736),(1957,9150566931049000927325),(1958,9150404784419448447030),(1959,1121502422705234089),(1960,68915671624569631903293594),(1961,9335169527061367193780),(1962,103367622207080622914215958),(1963,626472622208523650349258932401),(1964,9298240006267967250602),(1965,100617126535337),(1966,120406858768467),(1967,1040437628540108969),(1968,133606770196510),(1969,711625371812421662),(1970,8302007716804031750297),(1971,11437499272096421175318),(1972,8375664084311025746090),(1973,1139513522210095258),(1974,810742502202212376),(1975,1053941280395296874),(1976,1026919682631098536),(1977,98967590600782),(1978,15705358383),(1979,15705358510),(1980,981870484633411611),(1981,126456320319546),(1982,136905372475561),(1983,1035908187906162735),(1984,1139544861982597307),(1985,8892141388229699272872),(1986,6715317470896962609180),(1987,936859235224068241),(1988,1089955782286262302),(1989,133050571571247),(1990,963853886832238615),(1991,126458199195695),(1992,133056342933551),(1993,1008905284121591904),(1994,47153494062834282639663137),(1995,684626314707345437),(1996,66498447197157976588845200),(1997,15704997946),(1998,16242262130),(1999,15704719384),(2000,16644915320),(2001,15705309280),(2002,711654509138894875),(2003,1008885483583037465),(2004,564555065922452710034360025104),(2005,12987052816778924785689),(2006,1035926881885814886),(2007,1916975),(2008,11437373169657520111647),(2009,129205167054897),(2010,129205167055017),(2011,87421510426759),(2012,11806208974138932191257),(2013,9298240006267967234218),(2014,777516413555760094553181634604),(2015,15033172015),(2016,1135043461982863577),(2017,5111721883152100232445456947511441),(2018,10671562899),(2019,8302030247994227081244),(2020,106115489980561),(2021,106115489964177),(2022,111830250545370408986271794),(2023,9298276025712023183453),(2024,11812552750),(2025,11409891374),(2026,117659421990998),(2027,963865988373282902),(2028,14362173526),(2029,15705227350),(2030,122408351372412926619615298),(2031,7895922622209901772886),(2032,128655074910262),(2033,963873135131279390),(2034,123315045737123898500644930),(2035,1058470171944239243),(2036,10847144909444330348550),(2037,105563720646720),(2038,10847144907794660253719),(2039,64684431138816591129526358),(2040,6936682921528617214091),(2041,87421711753363),(2042,623994626214584604382704558251),(2043,96718529974000387191210001),(2044,64684025391519459930357846),(2045,1094503917302759510),(2046,128658297241686),(2047,14362222678),(2048,963875885588070457),(2049,1053968766440915078),(2050,12765583798204147130397),(2051,11677196305),(2052,8892294512816187367510),(2053,1116958684795772945),(2054,11745443889),(2055,1085495068646047889),(2056,871585959133831136440144814112),(2057,1085496717511073962),(2058,68917073725759463754014865),(2059,8412728726287990104209),(2060,8412728714190879137937),(2061,963817603619627039),(2062,8966081495708430155833),(2063,136347495292959),(2064,7896075762190894997590),(2065,7896075754493575372886),(2066,95667980853276),(2067,127005405601961),(2068,136355146301543),(2069,10884029392041627942946),(2070,123154966773791),(2071,9335137998015349260457),(2072,188022327369750),(2073,11812519982),(2074,1121528812326486185),(2075,1425511),(2076,1425515),(2077,26296202859679909463449626),(2078,128655074705455),(2079,14020088509750865256508),(2080,6936773003967129141396),(2081,792727004046934160),(2082,138553901154351),(2083,96218878656657),(2084,702630266581557309),(2085,11677589535),(2086,16308748318),(2087,102815948292142),(2088,1121528813870096557),(2089,3579060206902842753046),(2090,1425487),(2091,623979815212884694359401136284),(2092,128655746777152),(2093,12987052816778924843040),(2094,1966187),(2095,131957100298294),(2096,1425521),(2097,1089950282311917599),(2098,104576695600647841765384221),(2099,15435677743),(2100,1884207),(2101,1917102),(2102,1966127),(2103,1966254),(2104,131951596265496),(2105,6715326495140123959319),(2106,10200932376),(2107,626470506071704371203474423965),(2108,1139541008456212510),(2109,1139541012886437984),(2110,1139543212647907409),(2111,1139543211641364653),(2112,9150404794861318774800),(2113,1080950779504353327),(2114,1062978719373934731),(2115,9335137998015349203089),(2116,8855419025868774957083),(2117,8412557569709464420506),(2118,9664061471),(2119,12482723887),(2120,102265185058863),(2121,596758430023418982762189094944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226a79ec3d51e79 0x1bca84ac9b902a2 0x250284bc5ed0bd2 0x3ec284cc9cd01ea) (w 0x32843e44ad595aa 0x3c7616e8f1c9943 0xfb284dc0750139 0x5ac7f74ad595aa)) (q (w 0xc00281809fdf 0x1c0088fa88303 0x427619188269f53 0x427e00180050309) (w 0x692850c1591269 0x343a2cfc59f01be 0x95c51450a38ae6 0xdae1b58cd884af))) (q (q (w 0x27207dc74501f5 0x40c475474580d6 0x77c0f3883a99b3 0x429e08281b4a14b) (w 0x1be207fc0ff0f29 0x4da854c3550a3e 0x23ba855c4f309f6 0x3e1445650ad877e)) (q (w 0x24f41aa89c89f0b 0x18541aa8f2aa15f 0x42ce28f8d80a163 0x1cc285ac0df027d) (w 0x443f350b78696 0x1f8a85cc00d000e 0x42ee00680070022 0x1aaa85ec1df1135)))) (q (q (q (w 0x38da85fc2f50986 0x27a2860c6970532 0x692861ca2b0af2 0x103214bc3d9052e) (w 0xf66205800f080e 0x56e0ad815d0e59 0x26020aec67f122d 0x19f44c049178cfe)) (q (w 0x10a407650c592ee 0x15d42bb8761175a 0x3b6261855b0abe 0x1a5a214c1c71129) (w 0x5ac47147618532 0x431e1448f70975b 0x71c449424d849a 0x432e1e78f3ea193))) (q (q (w 0x28a2866c08d1185 0x433e5158a250aa2 0x3d0a866d0cd1371 0x20ea868c3cf0796) (w 0x2712869c1c703a2 0x3bf44695083a106 0x43561e58d5e9dfb 0x373e8698dcf1079)) (q (w 0x3c7a86bc1c718f1 0x21446950d98be6 0x19c43f150db90be 0x70c45050dd8f96) (w 0x1e343998588a1bf 0x23f22c4c7590eb6 0x19d43f148fd838e 0x438e1dc8fcaa1c3))))) (q (q (q (q (w 0x2332872c67513f5 0x7944c240838106 0x73443650e79102 0x79443150e983a6) (w 0x1c47950eb83a6 0x2182876c011001a 0x2222877c1cd038e 0x43be877886303b2)) (q (w 0x42ea878c6591a8d 0x5644b750bb941a 0x279487650f393de 0x43d6295896ea1db) (w 0x213287bcf711e41 0x3ea287cc87503c6 0x78c41d50fb90a6 0x42e27cbcf9710c2))) (q (q (w 0x3f2a87ecf6d03b2 0x14ac51b50ff879e 0x43d44355101910e 0x440e2c588aca1eb) (w 0x441644d858b1395 0x172c2e385791e01 0xb6417290ba9e03 0x440e8818a36a20f)) (q (w 0x218a884c2df1d19 0x20e2885c1d103c6 0x442e885883d039a 0x42ea555c3651555) (w 0x226a886cf730ce6 0x4446439910f83b2 0x444e44081d91151 0x228a88ad1110ce6)))) (q (q (q (w 0x43f687e8f6d03b2 0x277c4ee8f310e19 0x44661e48e22a22f 0x446e1e683c921d9) (w 0x3c7a865c20d2195 0x2b7c5214f1f8cb2 0x1ba451e511d9ab2 0x1ba40469066947b)) (q (w 0x267c31f8a1ea0cf 0x18fe4f38a2311f6 0x2e541cb8ce31ad1 0x43325cac16f0b4a) (w 0x4102671d0911486 0x5644f84d69879a 0xf3426e504192e2 0x271c251885a89bb))) (q (q (w 0x84c0038f46a123 0xf3c3bb4f47801a 0xf3c33086d50eef 0x419e8338e9e8dab) (w 0x3ea2866c6271c6d 0x74486988531b52 0x434e26e83f09f53 0x2fe288fc14712bd)) (q (w 0x21442e51218082 0xb7c85c51239392 0x42e645190b8a24b 0xfe41db83b92249) (w 0x449664b88a307ea 0x449e33f86810c7d 0x2762894c6e920d1 0x275a895c8810a42)))))) (q (q (q (q (q (w 0x148444e4ed19da2 0x2f6c136512d90c2 0x2f6e3f088a684db 0x1d8616d876107ed) (w 0x26c04f84570095 0x32ce65989eea25f 0x2722596c3cd1659 0x37da898c85d010e)) (q (w 0xccc8394df7820e 0x441e16f9106a0e7 0x432a496c41b1259 0x83436a50cb8aa2) (w 0x322620f8c888dab 0x3b7a06dc20d01b5 0xdcc7b24edf8822 0x2d3e7888b4e9ecb))) (q (q (w 0x2eea79fc20d1e7d 0x17ac67b4bbb82e2 0x34de2f58d3699ef 0x1312053c1c7014d) (w 0xf1c5ca44c5841e 0x32262098c88972b 0x14ba76fc41b1dbd 0xb74262452f9e22)) (q (w 0x314e0e38c52898b 0x7d264dc1df1935 0x6fc087c113021e 0x13bc20e8652a267) (w 0x264226cce6309b2 0x194e1fe89ab1ab6 0x28bc4ec8f491851 0xa3c7b851359102)))) (q (q (q (w 0x43de41390f6a26f 0x3072668c15119a1 0x13e42db8417090a 0x44e6108871d0e32) (w 0x2bc438d84491df5 0x78c435513b8422 0xa24137513d908a 0x450613e8384a27f)) (q (w 0x18e6591880d0c71 0x20e27b1cf631191 0x331c2a951438a4a 0x19d451651458baa) (w 0x257c2c08892a28f 0x452e34089c6a293 0x21da8a6c681131d 0x453e461884f0392))) (q (q (w 0x218a8a8c1c91075 0x7044544c7b98f6 0xedc7115153919a 0x298c48a51558772) (w 0xeec5224a638ba6 0x455e63685d4948b 0x12a42ca85971d22 0x456e1e483f0a2b3)) (q (w 0x454663d81c122a1 0x17448aec5431231 0x22940a889e6a2bf 0x458e2cc85d2a2c3) (w 0x25828b2c2cd0069 0x27124aec95d0a3e 0x459e51c8a1d0cfa 0x2144e051698dd2))))) (q (q (q (q (w 0x149443e516b90aa 0x2144e2516d93aa 0x288a8b8c8cd22df 0x232a8b9ca2b0cee) (w 0x19dc50f4e999d32 0x3c245a75175944e 0x27dc33e89ba9e13 0x45e633e89caa2ef)) (q (w 0x1c3c385858b1be5 0x21433e8854a2f7 0x45e68bc8a22a2fb 0x373c42890df1189) (w 0x175476b813e9b9f 0xb545af8f82a1bf 0xd2555caab006a 0x83c16d83f71daa))) (q (q (w 0x2aae89491691556 0x3b56500851f13bd 0x25a2575c3cd15d5 0x19dc4534f7b9ef6) (w 0x19dc4f44f83914a 0x454c440517f93ce 0x46060e088a0a2a7 0x279a8c1c08510a9)) (q (w 0x21442c51858af2 0x3b661638ed8a30f 0xe1a8c4c4d30acd 0x46361d6918b828a) (w 0x3c928c7d0690069 0x75441e4f258b02 0x31ee8a88c7b1112 0x45461cf82550709)))) (q (q (q (w 0x23bc795851f1f25 0x276428f89faa323 0x25744b75193945e 0x465e0428844a32b) (w 0xb341fc519992b6 0x16ee0e885baa337 0xac28cec2df07e1 0x7d4336519f80ce)) (q (w 0xa36146912ea343 0x43ac45d51a38562 0x78c42351a5a1d2 0x46a61338fbaa34f) (w 0x46ae4aa81e510d5 0x2062bc8081207d 0x4ea81fc57b0f89 0x59c5d641a18342))) (q (q (w 0x38ec45d81c7112a 0xe5c18281f4975b 0x41407f4e3b8732 0x5c40b187e681ff) (w 0x12f42b985c2a35b 0x21b22e1c5710ada 0x35409a51afa34e 0x4140ec886ca363)) (q (w 0x46ce0b081bd112a 0x2aba214c4291175 0x46de28f91b58dd6 0x3fe06080ff10c9) (w 0x321a0c3410569 0x9a47f351b98082 0x99c182839ca377 0x1e7c5238d20a37b))))))) (q (q (q (q (q (q (w 0x3272690c7e50fbe 0x34842e5868d0d12 0x77c0e988888d1b 0x74c45f44298852) (w 0x16942b54c9d92ee 0x26040e988c89a43 0x47061e38e3aa37f 0x5840ef81e510c1)) (q (w 0x4d28d9ccbf2366 0x1e525cdc1391736 0x2eb40b391c383a6 0x470c47151c58852) (w 0x471e33b8982a387 0x271a8e4c57b1f05 0x19fc49051cb8856 0x47360dd8b349243))) (q (q (w 0xe741cc8e1b20ad 0x260282bc26b1792 0x38b47fe51c7a38e 0x45d47c1857b028e) (w 0x1b945de8aab20ae 0x270c33b89c09c5b 0x1f346ad8559092a 0x130c2e387db0f82)) (q (w 0x45cc1e388d6a0af 0x3ff428f90570af2 0x235e3728f7722ea 0x348c782d10561) (w 0x192470d83930be6 0x459c71688d704d6 0xe4e3728bbd239a 0x235e4f3867d1371)))) (q (q (q (w 0x34b450d43938726 0xe4e37583929a5b 0x353c8e0857b1149 0x287c009851f0c7e) (w 0x23ec4cf87cb13aa 0x1bac33f86810cf6 0x3c22716c393006a 0x101c0fb51cd855a)) (q (w 0x46f4133839d0c9e 0x1a943008a1aa39f 0x1f0441b86391ab6 0x130c2e387db0fba) (w 0x45cc8ba85790d76 0x147c7fe46019ffa 0x2300c60123a3 0x3e43a38bbb1162))) (q (q (w 0x4c71d839f1a66 0x51c0a580252006 0x2ad43298d5b029e 0x1f14261879f0f82) (w 0x45d47c187e50fb6 0x472419985c71ffa 0xe4c5de91cf238e 0x4702012caab1c5a)) (q (w 0x473c3008025167e 0x47447168393177a 0xe4c5de8e2d239e 0x279a012c6e50dd6) (w 0x45fa07cc0251242 0xe4c5de80f9239e 0x287a012c6e5004a 0x3e66ac85092396))))) (q (q (q (q (w 0x19dc0a5c67d1385 0x564076414f9a5a 0x19f44ad89c711d2 0x3b48c1863e81db) (w 0x38c0df8b3501e6 0x1f34523909701f2 0x3c043ed87df0f82 0x18cc0278aaf0a3e)) (q (w 0x9a45e48d030dd6 0x459c5de918f029e 0x2404211404f804a 0x3ce0a58a1a81db) (w 0x13a07cc2d11eb5 0x147c893404f8dca 0x2f241458f3e8297 0xe9c04043939e3e))) (q (q (w 0x288c329c6bb0c7f 0xe4c0a591b48e8f 0x18cc0128035177a 0x52e37291671eee) (w 0x237c3ec8653157d 0x17f4379465391c6 0x1f045238d5b1203 0x15e42e387db0fbe)) (q (w 0x259c4b689710d76 0x18fc4bb49218a3e 0x18fe33e89cb1816 0x2aac55789210a3e) (w 0x1d1c4c04b3f804a 0x2abc490851f167e 0x271a012c0251556 0x2cfe50f87478cfa)))) (q (q (q (w 0x3e40084025804a 0x11b25ddcd0f15b6 0x7d45dd8d2d8902 0x19645e48647080e) (w 0x13c0a780251c1a 0x965de91670296 0x92027c63f1445 0xd8461440258dd6)) (q (w 0x18fe33e89768297 0xaba012c6e50049 0x235a716c2d1043a 0xa2c78f4025804a) (w 0x2c65a4f019792 0x35f471d4f5b80ce 0x425e07c8e349afb 0x32d2893caab238d))) (q (q (w 0x46f48e791c188d6 0x449c375815d237b 0x2aac4c08bbd004a 0xe741a182b482bb) (w 0x19e0058cb500ce 0x96c1a3821d2399 0x3146ae839d0692 0x15ac8019175060a)) (q (w 0x35f41cf916702ba 0x45d265ac025180a 0x32d42b981af0d76 0x946028d7d073e) (w 0x947bb806722e6 0x38ec7ad8398996b 0x2c8e04e3b980a 0x91c64986969eb7)))))) (q (q (q (q (q (w 0x3143218347045a 0xd242b9856b0ada 0xe7435d8d5d035e 0xd47bf8f91060a) (w 0x38ec1cf8f5b208a 0x459c65a91bd006a 0x5760ae8025177a 0x5720d7c6771f59)) (q (w 0x1bac7fe415d8dd6 0xc160ae822d8a3e 0xd4375851f1f1d 0x99c7f3415d82ba) (w 0x2ef4182815d239e 0x1c546c7415d804a 0xadc649cf11060b 0x32d61cf85731592))) (q (q (w 0x32d42b6844908dd 0x1bac8de909700ce 0x30146be83c1177a 0x2aac0ae918f1c1a) (w 0x46f48e89167004a 0x2ef4012918f0dd6 0x19442b98d6e80cf 0x256a0aec6470ada)) (q (w 0x14126b7c9670cfa 0x1e6c3e08a471202 0x2d5409c49018f2e 0x108c4808ca9056e) (w 0x31426880bf155e 0x26fc43988eb09aa 0xec205fc4bd0cfa 0x1fbc3fc85dd1bb2)))) (q (q (q (w 0x1344211843b1fba 0x267c5018a050f96 0x1aec34284bd017e 0x39fc6b783a71536) (w 0x2a6c6ae834906c2 0x5742358d6f074e 0xf8c3198c050d76 0x43140a78bbd167e)) (q (w 0x459c012806722f2 0x2fe03391b71556 0x3dd20aec3231af1 0x459c05f8bbd0726) (w 0x1aba21dc067006a 0x4ea357cbd11a1e 0x53a480c44d08a2 0x459c05f856b0d5e))) (q (q (w 0x6fc74c46af804a 0xcc4067818d028a 0x8741a183451c52 0x2bc469187110566) (w 0xfa415b83491e22 0x3e0c65a83a50f4a 0x169460291c71ef6 0x171c3f287550f3e)) (q (w 0xe941c440cf8ae6 0x6364bb8e111136 0x260459d8b530711 0x35bc899818d0cfa) (w 0x33c5e491bb04aa 0x16942e387e50e6e 0x2abc28f86af0ae6 0x301421d8e0d0dd6))))) (q (q (q (q (w 0x2aac5de8067017e 0x25da012c02522ce 0x1b9401240679c82 0x18b4022845e804b) (w 0x1bac300917e817f 0x63632988f2819f 0x8760bd817d2005 0xd0e4c5858b1129)) (q (w 0x45cc8e38d811f05 0x3dd401a82b1056e 0x35b21a2c06302da 0x471c7c186bb1672) (w 0x5a48ba91731ef6 0x46dc10e83452006 0x9455580cf043a 0x8762618e64819f))) (q (q (w 0x23cc3ec8abf153e 0x287c6a789d4868b 0x1a0447d899f13ce 0x45ec4f8443b8cfe) (w 0x1184328839f0aba 0x99c32786491b8e 0x1f34416843b006a 0x300c2e387db0fba)) (q (w 0x18cc0a0834502ce 0xd21a2cbbd1782 0x227433f8ab11f66 0x3fbc4bc89d513b6) (w 0xd1476a851f139a 0x33c2df8aab0dd6 0x147c54d4345804a 0x2a7c1da858b0877)))) (q (q (q (w 0x1bac3ec8abf11c6 0xd140b7817b0fce 0x2ef40128aab1782 0x2f040124345819e) (w 0x262a22fc0cf177a 0x29e210ec987043a 0xe1c1c4835f04ee 0x1f943cf873707d2)) (q (w 0x171c54d85ed0d86 0x33a41d385790102 0x504490821d009e 0xccc46b8aaf014a) (w 0x2aac1a2845f031a 0xd148db86eb004a 0x1f2c33e88ea809f 0x6361d68a9a8103))) (q (q (w 0x261c4c588950686 0xed46b6421d92aa 0x180633e889a88bf 0x117e22f862d914a) (w 0x1cdc53c82770711 0x25b43f2835f014e 0x326c4d58907119e 0x1aec1da8e171b02)) (q (w 0x117c2f68df30d86 0x5cc0b4821d22f2 0x2f040a08081014a 0xd1402791b7177a) (w 0x945558333019e 0x1bac82b8ffc809f 0x45fc8ba8f830af6 0x296012900302d6)))))))) (q (q (q (q (q (q (q (w 0x2f04323840703e9 0x294067c6591792 0x13c5de802522ce 0x2ad42618ffc814b) (w 0x45d47c1857b0dd6 0x44e47a9421da2fe 0x2ef432c8bc9071e 0x2940b3821d068b)) (q (w 0x940a091670b7e 0xd12052c22d009e 0x2945de80cf02ce 0x13c01291670b7e) (w 0x5f40679002814b 0x2ef401280a502f6 0xd1a052d167009e 0x157415690ed0e02))) (q (q (w 0x1f6c07c87cd169e 0x2eec28f85730b8e 0x7d455780c70182 0x178423084070dd6) (w 0x2f241c98bc10c8e 0x940a0814f0cb2 0x2948b3804f177a 0x1c740b483d6818f)) (q (w 0x101c2b281f51a1e 0xe4c5e086470bc2 0x31c0a786591792 0x2aac5de804f014a) (w 0x96372802522ce 0x13e0f381e51071 0x29659a81d32189 0x2eb40ba81df2359)))) (q (q (q (w 0x79407f81bc818f 0x30fc8d981ad11c6 0x10a40b591c4819f 0x6ec31f91be81f3) (w 0x2cd207fcaab004a 0x940dd80ff03a6 0x22540ee884681ff 0x33c052421da14a)) (q (w 0x960128aab01fe 0x33e46381d312fd 0x3fe510867d1391 0x72c439422d804a) (w 0x17bc10790d8868b 0x18fe0b98d5288bf 0x194e2f885f30d29 0x22fc44d918d12b5))) (q (q (w 0x30842438d308d5f 0x2db438547118a72 0x1e965b18bf68eab 0x1ec23eec39f17ed) (w 0x295c7b347b1a0e6 0x24860ed8838920f 0x347461084d31955 0x21ca269c53115b6)) (q (w 0x78441d45318a4a 0x24844304a7983ae 0x2ac610191a09243 0x2cee1da86bb16dd) (w 0x2ac25b1c4310a29 0x5dc25f4ab183f2 0x284149807c897f 0x5d43f14b6d813a))))) (q (q (q (q (w 0xe045bd4bad82e2 0x108a1c0c3f907ee 0x185a5ddca0d1352 0x32141ed4c03805a) (w 0xbbc18d4cab87ee 0xc9c07040d181a2 0x3baa177c137027a 0x29e4490431b8cb2)) (q (w 0x21ac0eb88929243 0x33a65af837e996b 0x28926a9cc11126d 0x1faa6b6d05d0ce6) (w 0x272a6bcc8eb0cf2 0x20ea6beca2b0cf2 0x270a41dc1cf038a 0x362401a4d8fa0ba))) (q (q (w 0x226c33c88a69bb3 0x385e33c8a089be7 0x231271dc1590ab5 0x390688588791f4e) (w 0xd2732cfa91f25 0x32744dd4e7f9a06 0x27e40e98982993b 0x3d6e0e9897a9d33)) (q (w 0x212a7bfc6791d31 0x3e0e4dd897703ce 0x230a6c7cd6d1b1d 0x3a644654f5b9eb6) (w 0x15be1e4856e9d33 0x3e3e46181c5113d 0x225443681c11175 0x3e9e0e588609f23)))) (q (q (q (w 0x21fa7d9c673137d 0x25d27f3c98303ca 0x19e44d250458396 0x2ab46cd5057931e) (w 0x3ee40728a40a0bb 0x3ee604288469483 0x16d620b84190b69 0x13c43c81e110a1)) (q (w 0x27a433c89b8809f 0x425e16b8b20a0e7 0x20ba7adcf5b13c1 0x34fc421482f890a) (w 0x2e1441750d99b82 0x15bc7c944818902 0x1752417cf7d165a 0x19cc4dc510b8966))) (q (q (w 0x1214246512793d6 0x44ce3398a30891b 0x7147d351399396 0x45ee1b9919a9f4f) (w 0x45fe6d48aeb1e86 0x25dc45f81cf1095 0x3f9e7f389f8a337 0x25f445081c51189)) (q (w 0x2b640d944298852 0x468616b8b9695b3 0x46ce06a8101026d 0x27ea8dbc6591a45) (w 0x105c69a51bd8ce6 0x470610483d69a6b 0x25f28e2c1db109d 0x528d7c04f235e)))))) (q (q (q (q (q (w 0x3f2472051c98386 0x473674b8c1ca397 0x25da8e8c5371585 0x29ac4c250bda17a) (w 0x474e3398a0c94d7 0x39028eac6731151 0x75c44451d79a7e 0x3e467c88fa710c6)) (q (w 0x21ca7d3d0491395 0x22fa824c89b0382 0x209a8ecc89b1a1a 0x43328edc30304b6) (w 0x476c1cb50cd840e 0x19e47b751db8732 0xb741718e26a3bb 0x3c9e0038f26a3bf))) (q (q (w 0x17528f0c16316cd 0x3ba431851e38a76 0x5ac0b381f8a3cb 0x47a613281f4a3cf) (w 0x20f20cdc19b0729 0xfb28f5c88903b6 0x42f44dd500da01a 0x22a40ef89faa17b)) (q (w 0x1e863d087fca3db 0x1ff64ff81d311a1 0x47be4a181d3116d 0x3c82616cc2d1865) (w 0x4732459c3bd1166 0x38228e6cb010cb2 0x20ec8f551f18136 0x47ae2ea84b71077)))) (q (q (q (w 0x207a605cc0b1391 0x1e4a8f9cf25177e 0x17225dfc387177e 0x1f343ed91f58926) (w 0x24ba8fbc4970aba 0x15bc7114f8b9f16 0x22da2b7cf7d165a 0xd23d8cf0b0f62)) (q (w 0x3df67888f0b85aa 0x259a56fcadf0a15 0x30128fcc8a5075a 0x2adc6b951fb9596) (w 0xdd41b78e28a3fb 0x26e426191d886eb 0x422a8ecc9b71396 0x45bc42c4c5198a2))) (q (q (w 0x45be5e6896ca117 0x418a8ffc52f0ba9 0x3d42831ca2d05ae 0x2d43d14f5182de) (w 0x2a43d140b589c2 0x19946e440a989d2 0x6e40af87d889d3 0x77c4558ded14de)) (q (w 0x74c46781e51106 0x37265ee87d88f47 0x22ac3d180fd0206 0x7940ef88cf1106) (w 0x3f43ec47a383a6 0x19cc4e352018206 0x34fc902ca2d2407 0x65c5fc8e22a40f))))) (q (q (q (q (w 0x24ba904c3cd0792 0x4836169920b8cea 0x6ec0139209240d 0x216c3d189870fb2) (w 0x2f74900888303c6 0x32642c94a6d94da 0xac49054c9985ca 0x18464c8a2d241a)) (q (w 0x216c90081bb00c6 0x22ac0ec81dd1106 0x29b63d1898714da 0x388404d812d07f1) (w 0x388a710c85b130e 0x37404d8c4305be 0x451a903c1290256 0x434a8a3c98705ca))) (q (q (w 0x451c04d8041025a 0x28440358e21125e 0x388642d8883130e 0x4fc8a3c36d1c45) (w 0x6ac51d82d905be 0x2844903809d0136 0x44940c2520b935a 0x3254369520d8aaa)) (q (w 0x5bc188833109ea 0x3b1409f920d13da 0x26b416f8e2306da 0x64403a80732412) (w 0xdcc8a3520d9156 0x1cc90683f1228f 0x42401392092416 0x261c0608e210fb2)))) (q (q (q (w 0x9e455885b1106 0x3886039914707f1 0x22ac2df8c951f85 0x30c89283109f87) (w 0x3f0c2d286d30662 0x3bdc83381a709e6 0x388c06e83c91d8a 0xb4c16f8095125e)) (q (w 0x1cc03a91471c42 0x388a061c8ab135a 0x68c1e683c92242 0x9c45580c3240e) (w 0x7440e3888310b6 0x261c53688cf039a 0x324471140278f46 0x30e5ef914701ba))) (q (q (w 0x4d40d180412231 0x30e5ef91470186 0x674188d19d1c45 0x388a198d14701ba) (w 0x4d4020809522b6 0x2f7c8a380c30662 0x7440e3885b1156 0x1e8c4c381b9119e)) (q (w 0x36a47114095804e 0x30e8a381350082 0x30c0c980dd0621 0x28ec05140c3a28e) (w 0x2f7c0614311826e 0x7440e3885b1156 0x25401387a3130e 0x30e0de88ce812b))))))) (q (q (q (q (q (q (w 0x30a04ac027012a 0x9c04a8883039a 0x2560cc809c804f 0x45120ccc0990355) (w 0xb9425b80a108b6 0x30946109203145a 0x9c4fe8c7f202e 0x40ca198ca11135a)) (q (w 0xfe412186d38d02 0x271c1e48e2305c2 0x246461e84f71f32 0x2cb44d68a11124a) (w 0x27f49018a2d0ade 0x14ba2b7c331004e 0xb547c547a385c2 0x1e8c7118b5f14db))) (q (q (w 0x28b4596856f0b9a 0x9c4fe89ad2406 0x417490243318662 0x26b450883310ba2) (w 0x388a198c02713fa 0x2d7c2ea87a31766 0xb9425b87851a7e 0x75442d9203145a)) (q (w 0x26b444183311156 0x29b2198c02713fa 0x31b4245869b05ca 0x26b450885d50ba6) (w 0x15be198802713fa 0x29b609c810321bd 0xfdc1458a811f15 0x3d94536914705b6)))) (q (q (q (w 0x13ec45581c3119e 0x216c2a185d11b36 0x3b7c2b784b7186a 0x9c4fe89ad1422) (w 0x2d2409b43318662 0x5d46c8456f8ba2 0xcc6198920494db 0x15240ed910b10b5)) (q (w 0x28442d78ac31156 0x261c01389fd135a 0x3b7c9024bb38662 0x28440ed88ab1b36) (w 0x261c01389fd135a 0x253a648c85b0662 0x152c5198355197e 0x71446784b70baa))) (q (q (w 0x480c51690191156 0x28444d6802713fa 0x36466488331130e 0x1e6c5238d150df1) (w 0x364434d82b707ce 0x31b41da8a330916 0x175445585170a96 0x480c51684b72032)) (q (w 0x28445d98a351922 0x261c01389fd135a 0xd544a74bb38662 0x34567298e229923) (w 0x27f44d68a110951 0x233a5d9cbb3004e 0x216c0e78d918376 0x388619889871766))))) (q (q (q (q (w 0x57c0b08a6f0fb1 0x233c0ed88ab1c42 0x261c5d9885b039e 0x3a4c3ec4bb38662) (w 0x233c0de81bb0182 0xadc5d988830396 0x4172710c331130e 0x28b425b87850a5e)) (q (w 0xadc710892f0576 0x9c4fe89ad1422 0x75c45581e110b6 0xcc44c38bb31106) (w 0x16bc1e984728577 0xe9c5d88a7c88e7 0x9547118473146a 0xd4c15a8e4b059e))) (q (q (w 0x1f644a7802d1d26 0x304791896d0282 0xd40de8c830376 0x26b450882bb2296) (w 0x78442d81d71156 0x2ecc44181cb119e 0x9c4fe8331130e 0x173422d87450577)) (q (w 0x75c45590171b36 0x2ecc44181e110b6 0x9c4fe8331130e 0x692239ca11135a) (w 0xaec5d8c06b02c2 0x11cc2e98e9109ee 0x233c42d88ab202e 0x220c0e581e103ae)))) (q (q (q (w 0x27f419889871766 0x9e4d68a11004e 0x382a15dcfb50069 0x31b42eb43318a8a) (w 0x216e6ac897a88e7 0x398a5d9c1c910d9 0xd02710c17b018a 0x2b8c614434184ca)) (q (w 0x1562762cf550d76 0x30a2791c7c31646 0x4444714f8b8d76 0x21c01a4fc3822a) (w 0xbd40a2903a810f 0x446656b8508a0cf 0x1c6a890c4c30abd 0x35542855125864a))) (q (q (w 0x1e963d28df89aab 0xd22edc5db11a1 0x1f3c2af514785a2 0x456e74981be8f9f) (w 0xd28ceca831e4d 0xa2c39052079b72 0x390c65b52098cca 0x482e17a896a996f)) (q (w 0xd21b8c3710e09 0x201418a520d856a 0x3a449b43158d6e 0x9f41c4480590da) (w 0x360c6a94285850a 0x360e2cc891a9aa7 0x1742907c5ab0891 0xbd419f52118b5e)))))) (q (q (q (q (q (w 0x485688588eca427 0x23b290bc0e1026d 0x29844d248ed955a 0x3c0098014a433) (w 0x487636e8992a437 0x13125c4c6591711 0x13163328eb30d9a 0x18fa366c2b31eed)) (q (w 0x13fa31fc42315e2 0x13fe195820509a2 0x400a90fc6772431 0x27e2801d21f0cb2) (w 0x228290fc9f70cee 0x48864be89611052 0x3a863158ea10e09 0x488e32c8a611d2d))) (q (q (w 0x4896323847f1dd5 0x53c8348e9b1239 0x1c043148704a44f 0x3a846968f731712) (w 0x191c4df898f17a2 0xb4472d4b898cb2 0x2e243678f730c56 0x200c9138bc904d2)) (q (w 0x1b6c0a79069123a 0x24760e58a408c57 0x34b2520c2672019 0x42bc4bb4b8980ca) (w 0x33d62928cf49d43 0x9625e5cbcb0715 0x411a233c4670f6e 0x71444d47b784be)))) (q (q (q (w 0x411e3098bbca01b 0x193c328846115fd 0x5042c090470c92 0xc7c1e0839d13be) (w 0x274c4c982411e4e 0xad41488267073e 0xbdc603424184ce 0x1a942c6858f088a)) (q (w 0x445c6ae86f50d4e 0x27444ed8f310482 0x20dc4ef89dd1322 0x291c3cc882d0f2e) (w 0xadc1cf83e70f36 0xf0444e81db1ff6 0x17641338395077e 0xb5c42682d512f2))) (q (q (w 0x17244e74241a012 0x182456288ee8b1b 0x99c80482af1b86 0x25e46af88748c13) (w 0x3f8a4e8c1db03aa 0x34e479d4ac5a036 0x301e7f1889c95ff 0x12dc3c287a30ba9)) (q (w 0xdcc43a81d9139e 0xfe41dd88ef113a 0xb948718d3f16be 0x2a7a3d1caaf1326) (w 0x2c3c5378fe395f2 0x2abc0e28ffb9182 0x25e288bc7a312f2 0x2b1655787a3158a))))) (q (q (q (q (w 0x22740eb911710e9 0x1e8e3d18979158a 0xdc1998bd51555 0x247c3d18602958b) (w 0x2302301cb5f05a6 0xeec44e81c10376 0xfe41b9887507ee 0x438c30188ef05be)) (q (w 0x1f404d47a3958a 0x230461e87a302ea 0x21d40ec81c1139e 0xeec1b9824f113a) (w 0xb7c74683f707f2 0x2b14871860311de 0x7147fd88748c07 0x180c4bc8aaf03ae))) (q (q (w 0x22746418aae8f47 0xe404e47a38f46 0x1e8c80d88c0958b 0x3f7a301c60312f2) (w 0x22740e888c11fe6 0x273c87c884d03ba 0x7444608a6f0c06 0x180c42689cf21f2)) (q (w 0xeec6b88c968f47 0x174c2448aab006e 0x264c2a58c6d1f8e 0x2f560c387a313a6) (w 0x73c4bc90231fad 0x180c4268a6f1182 0x70c53788c09ae3 0x180c4268d71113a)))) (q (q (q (w 0x320c08b80369ae3 0x7540e4889d1182 0x21340018d7110ea 0x316444e41178c06) (w 0x2134573887503aa 0x92c08b87a30c06 0x3d921b2c36507f2 0x72444e887517aa)) (q (w 0x21341b288c10386 0x21d21b2c7a30c06 0x70c0ea88c1197e 0x21341b29021113a) (w 0xda455543658c06 0x58c1cc436586ca 0x7540e4889d1182 0xddc1b78875218e))) (q (q (w 0xdc301884d13a6 0xfdc1fa824906ca 0x2c3c7178a9e86d3 0xe623d1c037022e) (w 0x23040e1889d1fde 0x274c61990c70f46 0xdc08b8603109a 0xfdc1fa824906ca)) (q (w 0x36c08e436986d2 0x7247f788c10372 0xdb44e88875113a 0x180c42683f506d2) (w 0x36e1b28037022e 0x230443a8b0f1fc5 0xeec44e81c303aa 0x21341b2803701b6))))))))) (q (q (q (q (q (q (q (q (w 0x457a06dc1170c06 0x301a08bcedf1b36 0x2abc4bc81db039e 0x36e301884d01b6) (w 0x325a1b2c5790b8d 0xf0c856436986e6 0x1e8e1338ffc8c07 0x28a43ac6270d39)) (q (w 0x3824e8c075095e 0x114c90b40e189f6 0x96c75a4ae78832 0xedc1dc88ee97ab) (w 0x301e2a4910a8773 0x34b262cc4a91586 0x9941ca4d718aca 0x89c53d8a9f05da))) (q (q (w 0x31d438c4eb5842a 0x99c5e44fc78782 0x169c3128e589faf 0x8ec67d4fdf9586) (w 0x27647eb8fda99f7 0x2e727f1c0371ffe 0x1a3c1584fef8bee 0x406e7ff89d91ff7)) (q (w 0x99c32486911799 0x371c75a82b4a043 0x2b3c416870b073e 0x2bbc1f687970f32) (w 0x36c15b82d512f2 0x192432886ef127e 0x3ffc4ec803704ce 0x406c810869c9d6b)))) (q (q (q (w 0xdc13386491d6a 0x277c7ed8fff13b2 0x2d2c7f18fef1e62 0xfb440582409697) (w 0xadc16a897915de 0x3ffc4ec893f01b6 0x3cc415880370bb2 0x2ef436d89dd13b6)) (q (w 0xdc5a585e504ce 0x202c32c8fc69017 0x17945de860904ce 0x3ffc4ec80371696) (w 0x199c17391b68c13 0x1864525480b9d2e 0x292e34d8695056e 0x1b3c4ee8aef1016))) (q (q (w 0x274c06d899311de 0x1c7427c86b912f2 0x3ffc4ec86590e32 0x202e01b88ef0782) (w 0x1e6a26fc60909bd 0x19643b145418a82 0x22325a5c91f0c13 0x1c047218b7f0cb2)) (q (w 0xb8472983f29d6b 0x396c4eb8fd5077a 0x23bc17083f304a2 0x3ffc4ec8037077a) (w 0xb6c3708b4e9e63 0x154426f82070cca 0x158a7e3cfff13b2 0x196413783150612))))) (q (q (q (q (w 0x3dac7c08c0d00c6 0x3cc418186cb1e42 0x264c2a883bd1f8e 0xdc26f8fff13b2) (w 0x476c2b1831484df 0x158e18482090606 0x402415882651ff1 0xc2432c856311de)) (q (w 0x274c4c9871b0e32 0x158e1338fda8613 0xc2436590090562 0x3ffc4ec803709be) (w 0x3ff2184c4df0db2 0x276426f8bd10dc2 0x333c2c64f319ffe 0x1c5434d8d230936))) (q (q (w 0x1e745518f310ae6 0x264c36c8aef07d2 0x25e426f89d301b6 0xf04804839f04de) (w 0x16367ff89d9006e 0x2bbc34b854107d1 0x1ae4363871313ba 0xe7c1e090090b1a)) (q (w 0x276406d80370612 0x9bc4bc84df1ffe 0x292c33388088613 0x274c06d89930e26) (w 0x2a9c7fb45418d72 0x199c61a884d139e 0x1c7452585730936 0x16364e980db1326)))) (q (q (q (w 0x277457785411696 0x24fc35c86c70d92 0x25e426f8fff13b2 0x1506184891f04de) (w 0x182648f86090e31 0x1b1e66784b10f4d 0x1724370849b0fad 0x15cc38a86c7139e)) (q (w 0x1bbc4e980db1326 0x1b1c5e887628d8f 0xfa43ce8aa3123e 0x276426f8609073e) (w 0x9bc4bc80db1ffe 0x407426f86a11746 0x9bc26f88ef0a82 0x22341ca45418612))) (q (q (w 0xc0c1e0880b1ed6 0xdc26f85410412 0x1632184c30904de 0x1b2448f89dd15de) (w 0x342479a8e730d72 0x24fc18483c50cca 0xdc26f8fff13b2 0x1dea137c26f12f2)) (q (w 0x19fc5be43098f52 0xee22a0c4df0d42 0xdc2a080351dd2 0x400436c82408773) (w 0xac43478ddf0c92 0x276413784df127e 0x275c13383b91ffe 0x180c2a080351fb2)))))) (q (q (q (q (q (w 0xb4429943b9806e 0x3f644eb82670772 0x276401b8541006a 0x1b8478443b99ffe) (w 0xd479a82b104ce 0x276413784df07ca 0x3ba4299c0371ffe 0x276431389d50e72)) (q (w 0x137c36c85331ffe 0xc0c2b183948a67 0x14cc1f280352012 0x3ffc4ec84df0772) (w 0x1b8426f43b9806e 0x23e0bc808e87cb 0x160438782411785 0x361436c808f139a))) (q (q (w 0x20b44eb900104ce 0xfac44e87991fb2 0x24fc06d839f077e 0xc0c15b826f13be) (w 0x213426f80372012 0x276416a897905ae 0x1e8c1ca408f9ffe 0x402418183e5011e)) (q (w 0xdc26f8fff13b2 0x23c2a0891e811f 0x9067fa82b0811f 0x276413783b9179a) (w 0x150448f808f1ffe 0x162c54d4037806e 0x2544047c94315e6 0x9be448894f12a6)))) (q (q (q (w 0x382c7b386f11bf1 0x2b743ea878901ea 0xee626187d1101e 0xf9628c851d0f59) (w 0x210c49b81e71591 0x250c8d082b705aa 0x1664578839f060a 0x19645e887190ae6)) (q (w 0x25344a489131296 0x19cc33e86810cf2 0x252226fc93b128e 0xb46f145199b56) (w 0x33ea28eca671b0a 0x924863453384fe 0x25222a0c3f707ea 0x1b8458145638cfa))) (q (q (w 0x185a2c6c2651bae 0x3562301c6e10bca 0x182629085cb15ea 0x185c3498ee91d79) (w 0x19c44a446938db6 0x5cc0dd46c7929a 0x184c5e08fe08e27 0x369c0dd8063056a)) (q (w 0x1ce662088db127a 0x37723b1c2d51c31 0x5044488935074a 0x1e8c5338fe08f47) (w 0x6ec49e893703ae 0x3a4c15b810310d2 0x1ce401682b504aa 0x24f474987631122))))) (q (q (q (q (w 0x158a39cc1bd0e72 0x10ac28c47638dc2 0x10ae261850b1eaa 0x15cc28cc0310ba1) (w 0x10ac3e18b230ab6 0xdc3b1894f0986 0x6f443480e3022a 0x35fc0b28a6f1282)) (q (w 0x1ce449e81bb0282 0x354c0278a4082cb 0x99c7998d03126e 0x19cc36d894b129a) (w 0x24f433e89490cf2 0x3e2c4a9473982ca 0xfdc1fc83d10692 0x414c29947a385aa))) (q (q (w 0x34cc37c835b07da 0x1e8c49b8d5303ca 0x253480289511122 0x252433989350db6) (w 0x23644a2867d0e72 0x130c0b289431b7e 0x1f0c59187c90f3e 0x21a421587c11032)) (q (w 0x36f42b1435b927a 0x137a215c165127a 0xe941378ad30d72 0x9be4a888910d42) (w 0x375c28e8e2109b1 0x9ba26fc1791622 0x3862137c9371aa6 0x30446d8e9305ae)))) (q (q (q (w 0x24f40dd8c37037a 0x40bc36a86148a3b 0x9bc16a838116be 0x252c1c185010d42) (w 0x1b6c339894d0cf2 0x24f40b2867d1292 0x236c78c8c2a84df 0x14ce49d8c6314de)) (q (w 0x252c2998c8504dd 0x2242137c93d0cf2 0x5944a181dd190a 0x29bc61b88da8a67) (w 0x36fc39cc86918c6 0x1474421853304de 0x6e2137c1651286 0x1f6c2e2451d9afe))) (q (q (w 0x40146d687cd0922 0x5046bf88910af6 0x24f453781bb0986 0x250421581651286) (w 0x205c1ad416584de 0x596137894102ca 0x2502137c60f0375 0x6f426f80e306b6)) (q (w 0x24d428086a11276 0x29bc137435b82ca 0x10bc0b2893506b6 0x1d8c4a74165927a) (w 0x5960b2826f927a 0x2c521adc4b1184d 0x14dc269442b8cb2 0x134e1129166885f))))))) (q (q (q (q (q (q (w 0x134c3748a6714e5 0x137e2618a9489a7 0x3c8a299cf8f12f5 0x229a307cd5b0986) (w 0x25523b1ca2b0b02 0x25aa3d1c96f06aa 0x25f23d3c9eb02b2 0x361401a47a9a1d2)) (q (w 0x29b413587fa8f5b 0x1fee36f8aaa8faf 0x1e344168db50709 0x81c3328b4e9013) (w 0x213621986169017 0x370a446cab92319 0x2b5c7b3491f85a2 0x3a44e7c509127f))) (q (q (w 0x3c824eec52513ab 0x1ad43fb8f810c82 0x18aa3fbc6e10d5a 0x126428449df9a92) (w 0x2a5636d8a3294db 0x3d42854aab86aa 0x2bbe0608d1295af 0x150257ac03f0275)) (q (w 0xf1c1cc8c9516fe 0x184c6154b1182c6 0x2d2e4018648962b 0x2e8e1fa831d0a81) (w 0x4d409c845b182d 0x305e0b381a29787 0x333e2a185491a39 0x272135c26b1c5d)))) (q (q (q (w 0x28ec297403b8076 0x344e16588268a5f 0xbfe17f8e2d055e 0x2cc63e590031661) (w 0x23244fb81cd10f9 0x23140e587a89a3b 0x32b23d4d1a510f2 0x25e2656cd9b18fe)) (q (w 0x44ac4fd485b90b6 0x34ce615906e92f3 0x27d26d5ce951189 0x12944fd4dad819e) (w 0x26c53a44a5894e 0xc036912e894f 0x223e447892280db 0x3c42491c2670c91))) (q (q (w 0x256a6dad1d305aa 0x36fe4b58dbd8ce6 0x377e51786731391 0xb4c7148db51ee5) (w 0x38be16c83f89b6b 0x12cc4df898f0845 0x90c5bf8f709d2b 0x3c2616983f89dd3)) (q (w 0x370c30b86410c05 0x180e6a382210c4e 0x14846e1c0e90a11 0x3c863e0850a9e33) (w 0x3cec12d837507e5 0x223463c4f238562 0xd161a288be911b 0x391a798c2d1204d))))) (q (q (q (q (w 0x308475b4e47841a 0xf147114f3b8b32 0x13d43888a629f03 0x6fa27ac5d122c6) (w 0x17cc89b471195de 0xb7c1b983f094c7 0x22ec0e1884695df 0x32227c7c83b112a)) (q (w 0x5d48d64c89883a 0x12b62568e949f8f 0x2a02224c5a10891 0x24598425d84ba) (w 0x2cc60058e209503 0x3bca57dc3bb15f5 0x3c442974e21980a 0x1b6103806c8a5f))) (q (q (w 0x3a5a329c6531839 0x6b46714c1d9602 0x3461d480d099c7 0x2d621d4c2131e4d) (w 0x17a467d4b5983da 0x3a561068eb499f7 0x2b9a4eec35913b9 0x152c6674ae788ae)) (q (w 0x2fe20c80be999f 0x2d2196c32d09fd 0x2c3eb40b58802 0x1f5e10391a289ff) (w 0x92540c00f1501 0xd3406840258dde 0x2fe25a80be81a3 0xcb21a6c539085d)))) (q (q (q (w 0xb243eb432d882a 0xdcc1b68006885f 0x1763ed805c8a73 0x1ada226c44d0065) (w 0x141a18ac3150816 0x1fdc3dc46b7979e 0x1ee61de8397181a 0x3d0a3ebc51f1039)) (q (w 0x23123fbc3c50782 0x2f4c45b4bcf8fae 0x3a5e6d4854097a7 0x2282266c4cd1e75) (w 0x352462f4eb582a2 0x2b6c48c84ab09da 0x3c5a255d163159a 0x2c0487b4c5f858e))) (q (q (w 0x3f344684f17877a 0x3de488f4f279186 0x3f3633d89a49e77 0x25827eac08d1939) (w 0x460443c4fd9a356 0x5744134fdba1de 0x46fc8bd8d1c82bb 0x93434a482793ee)) (q (w 0x381c32d92250d36 0xa5e14b81a6849b 0x3476435836112dd 0x22fc4dc815912b5) (w 0x1ff63fe89889fc3 0x24d27f1cbd311a1 0xd5451747a38f46 0x38727f7c94d130a)))))) (q (q (q (q (q (w 0x93418d4ff5859a 0x3fde22584b8849b 0x32927fcc673145d 0x4048d84ffd86aa) (w 0x400652691b29fff 0x272a5fdc22117f5 0xed44b850038af2 0x26e259ccb391126)) (q (w 0xb446895003a006 0x15b470285709a27 0x38166d48dce8ae3 0xe9c52c50059c82) (w 0x1dfe3bf87f494b3 0xbd42af8ab70715 0x18145d350098986 0xbd451a46058bfa))) (q (q (w 0x406e1c4838b074e 0x1a4a782cf050d2d 0x2322322c645055a 0x2e2349c94901ea) (w 0x76c42848c9808e 0x87610e88a112fa 0x1a4a80ec2d12069 0x141c2828e0b1cea)) (q (w 0x3f92349c5051ec6 0x39d62e385cb093e 0xe1402d827716b1 0x2f3459b5021870e) (w 0x164623d8590a047 0x19a633484b31959 0x32b681182d71609 0x307a60bc0d5182d)))) (q (q (q (w 0x307e2d79211188a 0x31fc77a8c212029 0x177418482f898ff 0x156435280b30c76) (w 0x130c7938e390ab6 0x2302059c8d11186 0x17dc1ae80b30dce 0x20ac41b87cd0666)) (q (w 0x22ec1da88d10f26 0x403c46640b38ff6 0x186415b868b1076 0xbe637a83e707d2) (w 0x20c43cf8a470166 0xed45c78793106a 0x234c44487fb1176 0x413446740b391a2))) (q (q (w 0x15cc36d80b30613 0x22f46cd8ac3184e 0x2adc5fb40b3918e 0x1a2e17a91f28c77) (w 0x22ec7588f33166d 0x1a2c45c8b8f05f2 0x366c44480b3116e 0x20d43cf8c271186)) (q (w 0x233c3c98831148e 0x413436d88d10ae6 0x22f456188d3160a 0xedc77042f9918e) (w 0xd247f183f907ea 0xfdc16a8eb09077 0x2ade26188e69183 0x22ea758c6e7006d))))) (q (q (q (q (w 0xbe41cf83b51182 0x234434588b91076 0x41344678b050db6 0x309c46180b3116e) (w 0x366c4448ac311a6 0x2ce59a88c7117a 0x2b0a17cc67d10e5 0x196478792191266)) (q (w 0x459c2cc814f0c66 0x23068e487e69077 0x240078013117a 0x31b44648ac29e1f) (w 0x16bc104820b06e6 0x28a2464c5ab0b4e 0x2f1e4c1894b178e 0x1c72793c2cb20d5))) (q (q (w 0x20ea807c291052a 0x289a807d00f0db6 0x118623084630c9a 0x289e17a8b931bf1) (w 0x2e4e37186d70e31 0x405609e8327026d 0x224a811c67310b1 0x2b0a7d2c1471f4a)) (q (w 0x2b0a81ac97512fe 0x414e2d788a31132 0x42b64b289591585 0x257a5ddc6731775) (w 0x3dca7bccf791f4a 0x1140504fa5a3ba 0x2dc40d9404585be 0x43a63328bfc96e3)))) (q (q (q (w 0x43de44d83a512ed 0x43e644c81c512e9 0x2fda88bc2e110e9 0x1d643c68f67198a) (w 0x28b2662c75b0e66 0x19cc440511f8ce6 0x1fec1e88c32a257 0x42868508940a26f)) (q (w 0x21da8c0c2d1205d 0x27344bd89ef0296 0x23340e288a88297 0x367475e85d4939b) (w 0x46366448c209b3b 0x44921a2c34512ed 0x2c946b951258652 0x27fa592c4c31ab2))) (q (q (w 0x77c442885d18b2 0x28544d881d703b6 0x27fc0f3885ca347 0x46ae7858c68a34b) (w 0x1f045678d3d0a0d 0x21e40ef886c9a7b 0x75c45051ad90c2 0x47262248d48a363)) (q (w 0x193a8e9c4430151 0x366c2e951db8bc6 0x29bc07e8d86a3e7 0x361e0de81bb1a06) (w 0xc6a53bca771b09 0x238a68bc6591a2e 0x245a90bc1b902be 0xedc28749178dce)))))))) (q (q (q (q (q (q (q (w 0x21640e788cc8a1f 0x45c5d95227930a 0x2ece4bf8975108e 0x20e44248853022d) (w 0x2ece5d981cb039e 0x38ee26183b91c75 0x3582914c6bb1bf1 0x5642af446388c6)) (q (w 0xed44524d618986 0x2b6c0ae522b9446 0x23340e989fa82bb 0x28fc521522d8cea) (w 0x410462b522f994a 0xc3a820c88711a6 0x379a187c3470dca 0x373466a4de78006))) (q (q (w 0x231c0e288a299ab 0x7143f34dcd92fe 0x475444d523191c6 0x48ce1338e7ca3ab) (w 0x18c291ac6791135 0x1f5a22ec45d04a6 0x20dc39252378d72 0x140e5f387970a06)) (q (w 0x118a91cc6731135 0x118e4b78a2904ae 0x48ee0b0815f0fd1 0x5291ecaa51949) (w 0x44408a8df703c6 0xf241e68010822b 0x48fe5758e269bef 0x3ca47dd850f1779)))) (q (q (q (w 0x3eee1338bcd05aa 0x38a257fcaff07ed 0xfe45af8ced04a2 0x1c1c920c2411e22) (w 0x4916311814ea487 0x491e2b98d0f1f9d 0x1f62924c36d1c51 0x492e61c8bdd1cba)) (q (w 0x24ba926c6f91465 0xd64572492fa296 0x3092572c0e519e6 0x34fa679c5d118b6) (w 0x5bc664514b8776 0x493e2a58f649993 0x457e76f8c2722bd 0xa042cb861b184d))) (q (q (w 0x2df428f8a328b2f 0x47fe8ff85d28c37 0x3722928c19f027d 0x20826e4ca6f1fe6) (w 0x9940058d850682 0xfac4c34341925e 0x490e16a9242a4a7 0x361292ac2d71459)) (q (w 0x26b43ec8de30182 0xd0492bc92f1d0a 0x2f048238a668683 0x3e7449792570682) (w 0x411e1ac833c8683 0x276c3a386e7143d 0x495e3098e9a8e8f 0x4812831d20320c5))))) (q (q (q (q (w 0x1dd4400520385aa 0x1a431b82590cae 0x63c387827b00a6 0xadc16a92528c6f) (w 0x14c03484668eeb 0x63c1c4855d04f6 0x14e3a8878d1646 0x31d2034c5251b85)) (q (w 0xf047c0427b84ce 0x20061828bd088cf 0x261a6e1c56517d9 0x24bc15b82d51b32) (w 0x2d7c32e8d149f03 0x493232ec92f07f2 0x197434b8ea90c32 0x287c7c083f90692))) (q (q (w 0x3e74339867d145a 0xe243c78a47138e 0x19446a3919c8cbb 0x26b450885730e1e) (w 0x3e042e8892f16be 0x19f428b8a2d143e 0x271c7ce865d0ce6 0x19761c4878b1056)) (q (w 0x19741cf920307ed 0x2aac4a7465d925e 0x19f450f8d159642 0x1e2c3cb83e9138e) (w 0x36641d382b70712 0x1976497865d130e 0x1e5c50f8d1507d1 0xadc1c4878b0cfa)))) (q (q (q (w 0x36664978d99074e 0xfdc5088e531bed 0x480e4978f8107f2 0xf6c2c58299047d) (w 0x3a3c3ec92031156 0x3e041fb8b5f1dba 0x19f45518a2d143e 0xe243c88f9d0ce6)) (q (w 0x27f43838383125e 0x271c6cc89870cba 0xfdc16a911e847f 0x36644c3823f073e) (w 0x28ca11fc92f138e 0x3aa41128c919922 0x24bc12f828f22ea 0x3aa45908c909b33))) (q (q (w 0x3e7433e8659143e 0x1722648c92f138e 0x91c24d8e232146 0x45d27c0ce5b0ede) (w 0xac46cc8f811a2a 0x345649783e90566 0x30741e582bf1c45 0x19643b791b70daa)) (q (w 0x34544c385511f3a 0x3456551892f135a 0x17423bac775125d 0x46dc9078ac31a92) (w 0x3e742a889ad1422 0x261c64883e89b33 0x1dd468a89fd1b32 0xe243c8878b0f2e)))))) (q (q (q (q (q (w 0x3e723bac23f146a 0x46dc9114c918ede 0x28446488f9d1a2b 0x1cd44fe4c91873e) (w 0x2aac1f684b10f3a 0x287c2b986e9129e 0x3e7433e92231a1e 0xadc508849b138e)) (q (w 0xb2c71182d5130e 0x41da555c92f05a2 0x3ae450f8bfd0da2 0x271c7ce867d0cb2) (w 0x388c368c9ad1422 0x366649782d10596 0x388c59e8aab0da1 0xb5416582d1130e))) (q (q (w 0x24bc3ba839f1922 0x8fe11f8a350706 0x24ba368c4a1138d 0x3cc471147758562) (w 0x99c11f896c9923 0x25b27c0c2b104aa 0x24bc12a82670cba 0x3b4c92589da8cbb)) (q (w 0x1b6c30d50779b92 0x32944b6461b8bee 0xd54013892f1482 0x88c1128024a147) (w 0x345668a876ea23f 0x24bc84884a124a9 0x162c6878a348943 0x261c7118abd0ae6)))) (q (q (q (w 0x28b416a82d10596 0x24bc4e384a10ce6 0x3662848cf9d056e 0x388c01383d31556) (w 0x2aae49782d10596 0x3b4c2958ba11465 0x32a43ce8aa30b96 0xb544c38aab146a)) (q (w 0x271c2508673145a 0x42444558dc91106 0xadc2df8027125e 0x2aae1a081bc8943) (w 0x128655584a112d9 0x1d1a555c60d1cb5 0x18643118a33174e 0x2ee419e4623842a))) (q (q (w 0x41dc2e347478f12 0x276a5d0c5bf004e 0x1f6425e84d519d6 0x15e44f68e9d0ad6) (w 0x1f243f28ba10ae6 0x2a523eccf9d1106 0x28d43ec874706b2 0x220c25082151556)) (q (w 0x287c3398a2d1f3a 0x24bc15989c70cfa 0x2c8449747478942 0x271c33e8a1f0942) (w 0x38c56782f28fb3 0xd4c41481bf0f2e 0x220c2508027125e 0x1f644a787471156))))) (q (q (q (q (w 0x1284159892e85e7 0x1d845af8e228e8f 0x261c3a382210c46 0x220c250892f05e6) (w 0x19f450f8673145a 0x456c3ec894f138e 0x8fa179c4a1125e 0x24bc17981411b1a)) (q (w 0x19cc51684a1004e 0x24bc7ce916f138e 0x2f347ce42f38942 0x8fa311c92f0942) (w 0x19cc1588a2d04aa 0x9c4978141138e 0x188e311896d0942 0x1dd413492010371))) (q (q (w 0x188c17984a1125e 0x1d943b342f39f3a 0x1244368847709c2 0x141c2e5905b087a) (w 0x1d5c56e87db0a12 0xa7450789ab0eb6 0x12865be8027125e 0x20fc33986971459)) (q (w 0x5644f685c3138e 0xac45e6860d12da 0x3d42508ca30566 0x186c5be8a33129e) (w 0x9c49786db0dd2 0x3e7431982f3119e 0x24ba250cb3f0bee 0x504270c0271f02)))) (q (q (q (w 0x19cc2708a2c8c37 0x12840a089c71f3a 0x1284831892e8943 0xbce4e382f3119e) (w 0x2df2250c68f0c2d 0x40ec06144e18bee 0x504176898706aa 0x2f3403f839505aa)) (q (w 0x24bc1338341004e 0x50465180c28c47 0xaba061c341004e 0x36847118d1324ae) (w 0x1e5c3ab80c31b0a 0x455451a89872146 0x28cc4a7862308ce 0x99c36d86e9123e))) (q (q (w 0x4814270892f1422 0x3ec40718f888187 0x138415a8215067a 0xd541f48797159e) (w 0x9c4a786db1466 0xd064978987073e 0x119e9078d4911d9 0x184c7658bc10c21)) (q (w 0x328c46782b5044e 0x13844d683410282 0xd541f487970eae 0x253c49786db1466) (w 0xd064c3839f004e 0x9c12a88f9047d 0x3bcc455462392da 0x233c0ac814513da))))))) (q (q (q (q (q (q (w 0x27f44d68a110c46 0x95411f814105e6 0x25b401392050682 0x32421a0c6e90186) (w 0x24bc1a08b2d0792 0x40bc7114623a40a 0xd0416a80c307b6 0x2fbc3119205125e)) (q (w 0x24bc1a082d516be 0x14bc5564341a40a 0x5444f68a91184e 0x28d43ba865d0282) (w 0x9c4d68a111a2a 0x25b417989fd240a 0xf6e45583410186 0x8fc0a081451b21))) (q (q (w 0x8fe4b6802704aa 0x1572233c6db08cd 0x271c4f6815108c2 0x17542b98c270d22) (w 0x26b45088aad0ba2 0x3a1a230c2f313fa 0x3a419d812505da 0x3224636888306fa)) (q (w 0x145c7e086f90c32 0x253c519835508c2 0x25b427086e90db6 0x291c3cb87cd159e) (w 0xadc1f5879b0e96 0xb544c38b3d004e 0x2a0c1688e23047e 0x119c45583db0682)))) (q (q (q (w 0x24bc17989fd240a 0x8fe0618a11135a 0x69a1edc52f20b9 0x24642e884f70c36) (w 0x48144d68a1107b6 0x8fc1a082f313fa 0x2b4c77c833a88c3 0x1494567874b024a)) (q (w 0x28cc3cb879b01d2 0x32a44a7837d1aa6 0x388c37486db074e 0xb5416882cb130e) (w 0x119c51a8461056e 0x25b42708027125e 0x45c44183410186 0x27f49028a11047e))) (q (q (w 0x9e7ce89ad05e6 0x30e0a082ed1b09 0x29b2013c027167d 0x54444a423f8f82) (w 0x62c0c4879285e7 0x62e89588728313 0xd06438887b186a 0x21f21bec67b10cd)) (q (w 0x1386373846185f2 0x154a27bce850069 0x14be32c8841188e 0xbd43c4873708f1) (w 0x23b46a48f9e8aa7 0x186e438887b187a 0x62a311d07510cd 0x3044328e9305ae))))) (q (q (q (q (w 0x188c5ee81bb037a 0x5840af81f48c47 0x15d42bb8afc8cbb 0xf7c31191ac8aeb) (w 0x188e027887921d6 0xbd46fd829f0709 0x1b4669f818a853f 0x219a1bec37d10fd)) (q (w 0x6ec0319075189e 0x43bc6f88c3910ca 0x1d1e43c862310da 0xe4478b86cb0f71) (w 0xef45808ee90486 0xfcc5ea82b10566 0x1b2c73d4391877a 0xb341638f170a1e))) (q (q (w 0xe461de839105aa 0x1d9620584071d05 0x1fc5e08d711d05 0x30aa3b3cc0d077a) (w 0xef413383951bca 0x1dd491981f68eeb 0x371c3b28767177a 0xef46dd8267072a)) (q (w 0x363a3b3c2d50722 0x3c5c3b3827b05aa 0x9ee1de83f7059a 0xe4413d825b1c8d) (w 0x432c5ab427b8ff6 0x1fec723826304f6 0xe460818ae684c7 0xa541ca86b10e31)))) (q (q (q (w 0xef458083f70a82 0x341a131c263041a 0x30b214ac27b0aa2 0xc0c3dc46b18ff6) (w 0x3a44a646cb8d96 0x9ec8c747679102 0x1a043fd893c8eeb 0x1ee613d87fb1226)) (q (w 0x30323eccd3d0fb5 0x17635c8d3d00ba 0x130c43b852513dd 0x3cba41fc5090a16) (w 0x27fa432c87901d2 0x1f6c30c85c70df2 0x1d5c10a8617148e 0x328c56c84250eb6))) (q (q (w 0x2072433cfdb18ee 0x231444481d900ba 0x1ec4433886311a2 0x1dd401b8b9518ca) (w 0x9c18e83490f72 0x44fc32081410d96 0x390c5bf806307ee 0xca460685730e02)) (q (w 0xa543fd8c331d9a 0x17613d83bd07ea 0x7d40de85131805 0x34d42db8631082a) (w 0x9245808b1102e2 0x190432f8c0d1d2a 0x2dfc03183f7227e 0x30cc3808e430652)))))) (q (q (w 0x144e1de83f50ff6 0x185c22e8ebd0129 0x1b440e6907a88bb 0x197e1fa834915b2) (w 0x182c0fa884d1a49 0x197c10a845d080a 0x1ec483c886702ce 0xdc766805d0a26)) (q (w 0xd43dc87751602 0x3a5435882490692 0x9ec89f86410282 0x390c5bf806307ee) (w 0xca460685730e02 0xfd414a87fb1866 0x5d877a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,1035928528602734689),(19,1982578),(24,14564114486),(26,1425454),(27,14362787926),(29,936859233143586951),(34,64080743203950998997770385),(39,1008889889078911009),(40,11843327642267988451354),(41,4649849668905177246855952763819621033412083729),(46,9335061425274261823640),(47,68917073743777711762456721),(51,1035945574924869696),(52,12618117929805699014681),(54,792728652374745227),(63,1058449279075868826),(64,126453636219014),(65,1080950781652107311),(67,11677589521),(71,337597330710339236539262759284722513477661),(74,8154397715624180719752),(82,1035933478015475745),(83,2535548817783202240660741470543901),(84,16617236399593237087901235419493253126),(89,1013431425616298014),(90,2028471242300489109506482273075206),(92,65289816507438526236926088),(93,990895282651816076),(95,596752388456989396940082192529),(97,1058448728513732635),(99,58035339139943329654644769),(103,1031429878388105249),(104,126034796605192810220724249),(109,14362001441),(112,995394484165582994),(118,5132063720829625326867595944067266),(121,15705358442),(124,58035339135439730027274273),(125,118477903405421912725274630),(127,16644882552),(135,7158160953350030549130),(138,64985629549024475609833505),(139,8892357587951122882713),(165,931005870987166365753912754266),(167,1917158),(173,122407096840672632358789126),(174,1139531664017686696),(178,100067303481398),(191,837756402579759239),(192,981871590655615111),(196,114852565094406978030247963),(197,16107372568),(198,2535600816706162261670368614023197),(204,66498631664601462463430801),(205,8154303151577884762267),(208,547234786332095277797200773256),(215,1035926881885814891),(244,80273610948643),(249,873790146729820294),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(255,549957784193497929607120731413282958934050),(256,873791246241448070),(257,873793445264703622),(258,873797843311214726),(265,107214464712872),(267,11437526291494759424041),(268,1139531664621772981),(269,10847144907794660253702),(270,1008911880117420065),(271,96768768680071),(276,819750800968704134),(277,15385102504420222361626),(278,1117019163707097185),(279,1035927981128999046),(286,299610809352780439751368302624),(287,1860035030454755350),(288,76171219020335034714685615),(294,76473450479740095230066868),(299,9150639005139001606187),(300,10994736874783114616842),(302,132502896615563),(305,139101174456493),(309,1058449279075737739),(310,837765199746654367),(311,12214747190),(312,1053944578930204810),(313,1053944579064422538),(317,139101174456495),(320,9187564041576979857602),(322,1414190210337841178),(326,53199119406701092650754182),(330,139104932602043),(331,623988277804297955955510034580),(335,6369444173129812637842476311650351),(336,401447),(349,129205167005742),(351,106114684674217),(352,11806208971389213605905),(353,13023919262985399754778),(354,2271877479334687806636249575604240),(375,65289816381322892860866696),(377,7084252335878412132379),(380,10201391128),(381,11289920813158069854226),(382,11289920815357093109778),(383,596756014607177867081553363110),(386,626470506071744914045481230512),(387,1094477526070542490),(388,10604134430),(389,1089973376620331187),(390,1089971177462849682),(391,56221839838157080735432850),(392,37887480772766443021092091777892057224),(394,74962403921718345767469234),(397,9335137998015014060236),(406,544759813944144032382082695302),(408,6937292252650342671580691286982687),(410,916177787583101432530488442964),(411,1139543212648267893),(416,1013426478417903640),(417,9298023790046486437952),(418,864778000074915873),(422,626468692572330524061378207938),(423,123617129618052973334986786),(427,117570471175457090184601610),(429,72846193360510446223368386),(434,12987070831177367224352),(435,869296444452053046),(436,869297543762387097),(437,7969817691493336531089),(440,9187577554574280925337),(442,75264044855604722401665196),(446,128654538637336),(448,623996740321928747607938793624),(456,517519691585268614672229220487),(457,626472622208528154501192302766),(468,1026919682832433320),(472,931039717331005828323848421448),(476,859166961513258265664530341919),(492,129205704016046),(493,72846193360510444545376413),(497,1085496717980950733),(498,123314123386405015691821122),(518,8670987639222433071242),(519,14794739153262386675778),(532,1008911880251736097),(533,9335137998013403193519),(535,788225052747374726),(538,126458200129735),(539,117661167575174),(540,126457260597382),(541,309521584070576447957741568032),(548,9335169527061702992077),(550,8006792242784579420295),(551,132506990485703),(559,129207985717422),(560,15436283928),(561,41210814413745933865844880046157168666),(563,626470808782878220613358198978),(566,119860459298954),(567,128656552321162),(568,1135039063264878779),(569,68917073743773313179074713),(572,52178486817342868605389232924977979442),(576,1085496717645291693),(582,121509793628305),(583,37783175050993312446734415),(592,72846525428928118129041574),(594,131956428898385),(595,67706930240863943483523105),(596,8412728728487013326993),(597,9335137992517053276377),(598,1013426478417846350),(607,1058466873409265803),(610,626472924402904899882799308945),(612,7505328435577908255056601729613842),(613,846853145309220565352855535686),(614,5132046385739881909824718265483458),(617,131953946189999),(619,995415378779332754),(620,73148646149317537614151818),(621,1089990970819895442),(622,8412584596254762442891),(623,86744892187379471762055193),(624,14429650968),(625,8276139231400080858977336694308914),(628,1139543210836074669),(634,626471715514104891236194934978),(635,1058448726903808046),(639,73148682898672905106964619),(641,3579439765654531617179110517549393493321203744),(646,131953610571830),(647,1094480824873951402),(652,123709823565878),(653,122408203798455938494070850),(654,6715331001492758904886),(663,76473708761182572614697112),(664,684613669787197518),(665,8043645194137707954209),(668,8412584594056007590023),(670,9187505488733100589209),(672,1026926830530494635),(674,708168201471382084932696539167),(678,136902151110809),(679,9150634522432981614804),(680,139104932995265),(681,1072109273214080734491128037431),(689,126456051654710),(695,68010047157495888950247560),(696,8929210537655118545042),(698,117269494288334069109948482),(702,13651153631026661310546),(706,123314123386407213708361757),(708,86742604520875811462660118),(710,6899902034917157167243),(712,2211030263823540322784191168659484),(713,132504104665233),(715,9187564041576979849410),(719,8080633257327412322444),(730,1135030266232520905),(732,1135030266232520860),(733,12987016787981636984849),(737,542278793642921171429886263318),(749,9335137963375833579550),(750,194620672491619),(752,9150670557827942441133),(753,1859799),(754,16242262243),(768,10469826588),(769,72846303919362302492926121),(770,4464575984432851640345),(772,284755528844462396549617623062),(775,34760011924706101771714630),(776,1058470171877130378),(778,819754099772031030),(781,76473708761177074854723608),(782,2454431560583041301546289728946210),(783,9187505493131415617730),(784,13282160193960348811304),(785,1008889883777048600),(789,1139547611097399374),(790,15436316700),(791,1117020816129196200),(792,1117024664621220008),(795,4237528169261099874800303179665015762296455185),(796,1032479775976032704315389599826),(797,12802558334100885135386),(799,626466576730713201534865498259),(802,581901641641864836435907305643),(809,9150670557827942711496),(811,13429734148749316948012),(814,7158106903557298151558),(819,8892357580805304238225),(820,9187505493130475708561),(821,1135037413930401964),(822,9298240006267967209642),(833,14905473672996545216558),(837,37783396492986988307603485),(838,36574175444400737622622240),(841,103371643899066700337438802),(852,13651113095329869389874),(855,94907539740198321588387890),(856,74962256122560483270262928),(859,42041297796418856933272514776873041942),(862,13872496542212319518776),(866,262474119626695491017844785186),(867,131956831862838),(870,128658296930470),(872,869298092377251864),(873,11812520015),(874,9335169527061300125869),(875,1117027414004367540),(893,1035908187906162795),(894,100065222246431),(896,139104060121269),(904,846779544954421395),(905,14698143891),(913,14351864145614343323654),(914,13651153631026661179442),(915,14499438098204019736582),(916,14647012050793696149510),(917,4125806661722910743014263376384913609589063714),(918,14942159955973048975366),(919,15089733908562725388294),(920,15089887040847405711394),(921,3449143),(922,1932097572630560800),(923,3547451),(924,986388384623018008),(925,19647258443769736931442730),(926,193138595101796551330933850118),(928,3219733),(930,936835043887767688),(931,67707778701016043375304728),(933,3449113),(934,3514649),(935,3547417),(936,3416349),(937,3514653),(938,37783211994006760236449824),(939,3383583),(942,3514655),(943,3547423),(944,132506721984685),(945,9298212941231439978587),(946,129205704024239),(947,8855256894083166822423),(948,990912324880752787),(949,3186983),(951,1139543212648169648),(954,139103657533627),(955,1139544861915488429),(956,3186995),(958,1103515515208163498),(959,2957667),(960,2892087),(962,132506252443793),(964,3547447),(965,3383611),(966,3416379),(969,14020088512500852293692),(970,711649014735487006),(975,3547457),(976,2990435),(977,9150449853955188408377),(978,287236849089221411937397956634),(979,8855419042361449373723),(980,1008911880251703329),(981,14942313105852063088706),(982,1058448728715903022),(983,1085473624813813926),(984,963870386419859479),(985,123709823778905),(986,1085497266528428177),(987,129204361732241),(989,3187027),(992,3383639),(994,284755528881373903497283764246),(995,3514711),(997,1035908187906162790),(998,3383643),(999,1292583126337929242),(1001,3514715),(1003,36574286124867380379582496),(1004,874021033058849703535061688342),(1006,11585406521845049909274),(1008,37782916796570231252451357),(1009,1080944184179867760),(1011,702641815480746012),(1012,1116972981198831736),(1013,1053922586415644778),(1014,125903880405126),(1017,277330306866150141094611181574),(1019,1139535512979595432),(1021,1581239),(1022,9150593972440189042721),(1023,14905473674646081077292),(1024,5132053817309495511269981197672624),(1025,2040035),(1026,7084369463005371957271),(1027,9334921798841869369497),(1028,126035128903319903525101618),(1029,9335169526511208628397),(1030,3416435),(1031,3449203),(1034,626472622208469602208008650905),(1035,1302551),(1038,36574286124867380446691360),(1039,11585118278274758623261),(1040,8929066404872709161106),(1043,69521499557409053551149089),(1044,11806208973589243494429),(1046,3416445),(1047,9187564039375808602208),(1051,3383667),(1053,139103657795805),(1055,846825948315481241548315213846),(1056,1139543212648243401),(1062,8560329705973458714759),(1069,846816881224440323224990384150),(1074,56829405717592269223790770980137918519),(1075,1520408451906820673887040109669524083173931992390272499734),(1082,1085494517749383337),(1094,37781108803955435071840278),(1095,8264925057129149480993),(1113,626463553456856899838322901138),(1120,47153494062834282639138847),(1124,76472860120860647828562073),(1130,1085497267132694729),(1131,15436824666),(1133,819735405792378934),(1135,837749804301860922),(1137,864771402066083904),(1138,282270278373146871828672757766),(1139,4464634531228745654297),(1141,80273610948686),(1142,9335137994166656237762),(1143,963869287847886934),(1145,981864992377716826),(1147,1008886590141939808),(1148,1302555),(1150,29319808829440772280672285),(1152,7416487435122425118868),(1154,8154433764214355206280),(1155,13909362977973501091862),(1156,9298244509318241714379),(1158,9335151511563212128465),(1160,1135006073687965820),(1162,8929215044004330766538),(1163,118210385412143),(1164,8892357587952868163778),(1165,73148646153823890047664332),(1166,2398346975798534291481),(1168,702645114417717281),(1169,1062978719843836079),(1170,8892357587952868188354),(1171,76473487400253688167137481),(1172,8929282601297611768013),(1173,8412710713539151020189),(1174,9298244509318174744777),(1176,100066162507830),(1177,1139543212648308937),(1183,12654984380961251581974),(1198,8265105217604838694970),(1212,8855446079355061403737),(1230,9335151511563212128460),(1254,8855148809891133005857),(1255,284752808613717738307371589654),(1256,8892253978219175354504),(1258,284752808613717738307371589657),(1262,36574249186331140179812377),(1263,626472924403062544563535626318),(1292,76171477310752275358351477),(1299,287236849089221411387440816150),(1308,1884273),(1309,1026942225639678146),(1310,16107626670),(1311,2629919),(1312,96722736381154319414001696),(1313,10551947470165694996502),(1314,986394433816969373),(1315,3449209),(1316,3088705),(1317,596758433233301089616807788576),(1318,8412692696941886718105),(1319,29319698112917294823981078),(1320,1049465718582927530),(1321,36574286124865180886564896),(1322,2892063),(1323,3088695),(1324,37782916774043986778521632),(1325,2892091),(1326,1085496716772614289),(1327,36574286084320138245832736),(1328,15839617219),(1329,130304208887976),(1330,1544801200426909752),(1331,129205167055014),(1332,86441553801713007995387935),(1333,8855301932278463569979),(1335,10671562887),(1336,12987016787981636935697),(1337,16108044518),(1338,1008911880251637793),(1339,601709890642776143012215996550),(1340,702640711069343769),(1341,11437526296992653131814),(1342,11806479192865622130736),(1343,109962371203209),(1344,139103657549970),(1345,132506923163821),(1346,139104596893867),(1347,2629947),(1348,1445688469694595114),(1349,309514328670813196232205615135),(1350,8154325639884241059904),(1351,1139543212648366288),(1352,8412728728488691384474),(1353,1139543212648317130),(1355,123709018415257),(1356,132504104665263),(1357,309521584070576447957808676896),(1358,14429708441),(1359,963850593868234838),(1360,13688047119174080364604),(1361,3514721),(1362,2892097),(1363,1445708812874547232),(1364,1031448022679232632),(1366,132506252411081),(1367,14362820694),(1368,76171182131329593450250374),(1369,16107618358),(1370,29319845736440270149648410),(1371,36574286205931623916429337),(1372,2580767),(1373,12802603403636021887036),(1374,29319845686888028321480733),(1375,1134987379708313724),(1376,6862904954082770862138),(1377,9335079445721964413122),(1378,936832844864520327),(1379,139102986444973),(1380,29319845722916825407553568),(1381,878304192523108507),(1382,14765744323),(1383,3383607),(1384,36574286156372784414244886),(1385,36574286084320138514333728),(1386,215421213946507966182341214239),(1387,12617964804669589348383),(1388,16926990787607296603275286),(1389,16980418780),(1390,3449175),(1391,1292580927314640918),(1392,26599578080260235488083990),(1393,3088727),(1394,36572035410387666330664985),(1395,63173790476715710720688274),(1396,96768768712843),(1397,106114617548957),(1398,139101174358189),(1399,869298093518168209),(1400,9335079443522806939842),(1401,9150593984536427307062),(1402,65289410679054060817121415),(1403,9150593972441799458873),(1404,12550660235),(1405,7121285480150742540412),(1406,14315123807345938333762),(1407,8412584595155787833497),(1408,16980418748),(1409,1035927981598785687),(1410,16107421726),(1411,1621353595046060072),(1412,12885827648),(1413,16107700288),(1414,87421510426771),(1415,102815008759955),(1417,102815008735371),(1418,1058472921260220555),(1419,14429905055),(1420,1085473625686343855),(1421,50478224155869445255217178),(1422,1094504467595583658),(1423,120410952949907),(1425,3416411),(1426,284754017687192385712879280150),(1427,1544785255830536218),(1428,12765664863547799822362),(1429,9335137992517120303182),(1430,132504104575133),(1431,139104395731117),(1432,1053962721878532243),(1433,9298240006267967611082),(1434,15436333086),(1435,15704768542),(1436,1135009371148263485),(1437,309521584070553915114117136413),(1440,9298212941231439749181),(1441,12885426223),(1442,12886327360),(1443,8892199937223676985390),(1444,121508115734677),(1445,136905037275306),(1446,8265123215508995563547),(1447,9150670557827942449320),(1448,11806461178467179749408),(1449,8486340030308973068315),(1450,132505715417264),(1451,16108044462),(1452,262473513392659557448776220682),(1453,128657894260832),(1454,1135030266030686301),(1455,12953493680),(1456,11745411121),(1457,7969961829224621981831),(1458,76171219020309195453202601),(1459,118208171557017),(1460,8080646800016091431062),(1461,1116998273120780461),(1462,7674764354758795935880),(1463,37783211921949166198521888),(1464,27808651527870649867649046),(1465,2332704912893443004169322554933270),(1466,3039543),(1467,87421711728787),(1468,65289669010057027776749704),(1469,9298010295746184970396),(1470,7651246166),(1471,102816753819802),(1472,3121529),(1473,102816149790893),(1474,129206173704365),(1475,7121222421509420777611),(1476,121510666264731),(1477,1085497268072161425),(1478,13872496542762679066649),(1479,9298275992726473170974),(1480,3088755),(1481,76473708738653579025809588),(1482,9335142492817742848157),(1483,1085494517279621265),(1484,6789163014883785252999),(1485,55616786497414924738887814),(1486,8053899350),(1487,9150639008432972570679),(1489,1026926830530486443),(1490,8265127720761850642528),(1492,1053944579131490442),(1493,1441255788969918496),(1494,8855279415932480438384),(1495,1116976274834137143),(1496,8117283551094550700171),(1497,72846082531392026856136735),(1498,8053768270),(1499,118208171557011),(1501,1080980472493310031),(1502,16242229475),(1503,309521584070553912365539541018),(1504,129207784136843),(1505,564567458592812495182448738452),(1506,8892393616199057277072),(1507,792356587177400500631468638240),(1508,1139543212648317098),(1509,11585343440663337033754),(1510,129205167063215),(1511,4543650976844674457477683794411550),(1512,1139544862318485724),(1513,7084369466306188484638),(1515,1116999922856960055),(1516,13651108582383788974135),(1517,4746470122329664754961400484814880),(1518,10671595659),(1519,106114483200145),(1520,5132063721132004355723840632217738),(1521,1117027414004408500),(1522,8117414168678488031385),(1523,309519768837001462063827255318),(1524,68916704763853643288092819),(1525,990912328639144083),(1526,139104060407989),(1527,12685009069),(1528,11745444009),(1529,262474119589653374185372729350),(1530,1053944579131490459),(1531,11585073225236054728730),(1532,869287646546985096),(1533,127005338443921),(1534,1085497268072218825),(1535,1040455772024938535),(1536,1085495618804785327),(1538,14698438810),(1539,123708548259985),(1540,1693488158186602552),(1541,1135043461780512846),(1542,1139544860908855483),(1543,1396207697464320022),(1544,1116998270905163831),(1545,68917073748282960992985282),(1546,7084252354570109820987),(1547,6936818031167041331340),(1548,96768768565387),(1549,105562780467247),(1550,9335115465721481019580),(1551,76473598022165836770853021),(1552,8412728726839155589314),(1553,7084401006900703273116),(1554,9187505493132019597506),(1555,8412728729038447247554),(1556,13872496542762007986201),(1557,129204361674891),(1559,62871522186868501603516555),(1560,66801195268999683409158331),(1561,9150454358654328406168),(1562,8892357587952331268290),(1563,14698143883),(1564,14429708423),(1565,15101264077),(1566,1117016417008984216),(1567,10671579283),(1568,1302675),(1569,12953518253),(1570,15101296841),(1572,5132046388157954950503711359869073),(1573,119311374540934),(1574,1139544861244612796),(1575,106114617524369),(1576,564566551271195428713596698780),(1577,3579078226246335963158),(1578,120410617782426),(1579,10551929440923711389721),(1580,9335079445720152088721),(1581,123709823754385),(1582,139104597278893),(1583,12953444525),(1584,11806479192865420607517),(1585,120407194804371),(1586,986391685037965471),(1587,1085497268139204777),(1588,1121528813870252208),(1589,29319698144468883111936022),(1590,8412728726838417309849),(1591,132502963167313),(1592,132505110650929),(1593,113647919311233919278841905),(1594,134702725243050),(1595,26599578080272879938953242),(1596,10551803340134145040406),(1597,711654513233231905),(1598,4612208486017445355549),(1599,8412728725738234290321),(1600,1139539913509396685),(1601,12550660253),(1602,14698143901),(1603,1544765462205054998),(1605,16926990841650492131721238),(1606,1558296054712623130),(1607,12987052816778052313120),(1609,76473450416684750496833712),(1610,139101174431901),(1611,106115422945437),(1612,8892199922378860535948),(1613,4612122915974116999197),(1614,1008911880251097121),(1615,1085473625686343849),(1616,1544764912113598486),(1617,10551929453568162258970),(1618,11806479192865622130720),(1619,1878069771875745852),(1620,11806479192865622065184),(1621,623987975609736540446910677151),(1622,842269348190101534),(1623,36574286156395326617550880),(1624,1139544860908806325),(1625,63145348291007673556275872826944610333),(1626,6862891440529069260833),(1627,8929070911222122463402),(1628,11437373169657520209951),(1629,1139544312226996437),(1630,3579060207452397232153),(1631,12282224793),(1632,1697892797673570336),(1633,1139544312227045589),(1634,710635919714376543991970873366),(1635,15101239504),(1636,986394433817034909),(1637,1139539913106366621),(1638,132506990280809),(1639,626470808561485763232178651289),(1640,29319808829438023770046493),(1641,1585381974309797920),(1642,4543789635498434097596882393235481),(1643,596758433233301074223644999712),(1644,5866753749205552021582),(1645,981886983818403975),(1646,1292568831210225696),(1647,129207784521837),(1648,626470506330048875623198916802),(1649,86446239720557494717898774),(1650,75264524628598619060584605),(1651,309521584070549411513952870417),(1652,74960522092585459152912536),(1653,12618009843415447429145),(1654,132504104689837),(1655,10670530583),(1656,8892393620597372199057),(1657,9187505493132220842129),(1658,12618117929806504124441),(1659,277331515939597768003812868140),(1660,1085497267401105584),(1661,277330306866150144393750085666),(1662,114852565094406981989965883),(1663,12282224775),(1664,7626953570371634206016490371997718),(1665,132502896590993),(1666,792728652710289544),(1668,1139544862318100653),(1669,626472924218563573681246240962),(1670,12765709898993713274909),(1671,1139543212648267957),(1672,9335169527061367455956),(1673,8892357563211104788655),(1674,9335137998015148032176),(1675,9335137998015014084826),(1676,1121523865061097589),(1677,14020088509751939113052),(1678,9150422813657874776121),(1679,8671005642625087791238),(1680,1139531116342124698),(1681,132506990485680),(1682,9335079443521531822237),(1683,7969817698090674757768),(1684,64383048328715367900954771),(1685,120407194837142),(1686,121510666264714),(1687,1585320401054588960),(1688,9335169527061367455961),(1689,131957167276171),(1691,277331515939561726010775109666),(1692,106114684625049),(1693,9334921798840996798588),(1694,1022573837773095336522956595222),(1695,132504104698001),(1696,1139543209829179537),(1697,106114214731921),(1698,1085495067505336465),(1699,1085497268072095913),(1700,76473450479740094625972418),(1701,1117015867454570701),(1702,13624402059),(1703,1282437145588709876344517400990511179273355296),(1704,12987052816778589241376),(1705,1116998272919207993),(1706,1670883296013762582),(1707,626472622208523650349258932396),(1708,12618090910408166268950),(1709,12618090910408166268998),(1710,309521584070535900715876286496),(1711,106115490029721),(1712,104576326557677776622018591),(1713,9335174022963675136194),(1714,1139544312226742453),(1715,2332704912893443004169322554933273),(1716,7121240444704224657556),(1717,134703127953589),(1718,16108044367),(1719,15436562490),(1721,12765561280206010277917),(1722,118208171556999),(1723,15704965174),(1724,128652659474566),(1725,12214255663),(1726,16913350780),(1727,6715331001493094449206),(1728,4612122915974116933661),(1729,626470808524578760987141374156),(1731,8892204438073652748433),(1732,106114617491601),(1733,14020088505352482938909),(1735,1966314),(1737,100066161770543),(1738,123615100291544634567647238),(1739,11806479223652350337056),(1741,8412728729037172129949),(1742,1117024664621424808),(1743,986403780672577695),(1744,102816485294234),(1745,819734302320672799),(1746,128658296979510),(1747,15436529718),(1748,106115020071065),(1749,9298167939323516395550),(1750,1031447472856350753),(1751,8855306450176104865846),(1752,132504104591526),(1753,450647957474929413375727951926),(1754,7121253956603625144465),(1755,6973684495517471637640),(1756,132502896558225),(1757,9335151511563211866284),(1758,12483174458),(1759,16107651130),(1760,7121294492848293650486),(1761,9335115471219240378523),(1762,7121294495598012334134),(1765,66498447057536491931697290),(1766,1031429878388588577),(1767,1008893188419747873),(1768,76472970792326687394119834),(1769,8117414164280441471121),(1770,1103514961828012178),(1771,8929066404873044705419),(1772,106114013339694),(1773,1008921229120831632),(1774,19647258443765338347929626),(1775,16644964472),(1776,67707778714526292569571424),(1777,873796744135131270),(1779,1053944579668435079),(1780,132504104591530),(1781,873794544776331398),(1782,87421711728779),(1783,8265109706362737213536),(1784,14429708435),(1785,15704752156),(1786,1085481870748164232),(1787,8412584596254762442899),(1788,111829918476942290041921591),(1789,11437499272096421175334),(1790,123154966773807),(1791,716156463526002742),(1792,963870386017198219),(1793,37783396497499936803749944),(1794,67706967156870089911959585),(1795,129207784546474),(1796,10604380207),(1797,12617969311018801094687),(1798,9335169526511208620205),(1799,102815008792726),(1800,837756402579128347),(1801,8855274911783164182555),(1802,16107962464),(1803,15705350223),(1804,131953609793590),(1805,1085496717980573866),(1806,11678236816),(1807,105563719991343),(1808,1026944424796725402),(1810,8412584591307564245127),(1811,837768498281513018),(1812,8412526042313250930856),(1813,851283145722814619),(1814,1085468127255675049),(1815,106115221528721),(1816,133055739748507),(1817,810742502202261534),(1818,864790096045736000),(1819,9298244509318241452204),(1820,37783396492986989851140125),(1821,299616249518986732075724759071),(1822,102816082665626),(1823,986399381686542483),(1824,1008893188151312417),(1825,102816753819818),(1826,101716571013289),(1828,7969898747490334834823),(1829,837765749569536138),(1830,1053963273782313164),(1831,1139539913509134509),(1832,1139539913509036205),(1833,101716638163113),(1834,12416573609),(1835,8264857502583775559738),(1836,72846340947976033335263408),(1837,1139543212648366256),(1838,118208171581587),(1839,1013422628717961364),(1840,118210050646163),(1841,1053962723422060682),(1842,4543737650481146651058823999266847),(1843,118209782210714),(1844,73146948904731627220058258),(1845,119856431841327),(1846,9150233644883486842959),(1847,9298248963432396005392),(1848,9298172442927037055132),(1849,1139547611231781052),(1850,8276094665860160089353458796740640),(1851,6494028618853308776584),(1852,131954280882240),(1854,127005338452103),(1855,132502560841774),(1856,8670987648018593210506),(1857,1058470170803527855),(1860,1135028616763613340),(1861,1135030815786868892),(1862,136902151110825),(1863,127005405601927),(1864,8412728724089973784721),(1865,96768768532615),(1866,9335137971623983227054),(1867,8412584595705207955609),(1868,8634085138376321482785),(1869,1085496717980590253),(1870,1058466873409249419),(1871,10603585566),(1872,1116998272918601785),(1873,12987016787981905813536),(1874,8892141388778314014750),(1875,7969898747490334834833),(1876,1121528814205984944),(1877,103915661418669),(1878,36574286156395326550442016),(1879,1139541013624504350),(1880,15503638614),(1881,76473561164692741804105885),(1882,8264843959346414444571),(1883,72846193360509896266252482),(1884,1139544862318485692),(1885,9150422813659485626426),(1887,74959009283906837427200087),(1888,9298280541963685331113),(1889,1117015863091470423),(1890,309521584070549423609117614102),(1891,5829855740962542395422),(1892,131955691233424),(1894,1117015867252736089),(1895,963853889651286094),(1896,8634085150470546735193),(1898,9298167937122211668057),(1899,941344690761965702),(1900,129205569708205),(1901,7121294485151041167390),(1902,129204428857483),(1903,132506252288153),(1904,8892199937224012447774),(1905,9187347845151808798750),(1906,127004197142558),(1907,34760233285634986286137366),(1909,1062978719844090060),(1910,896308694488260742),(1911,8892199938323725557814),(1912,7121262966551994310710),(1913,8412728727937257545882),(1914,8412728725739174199490),(1915,7969822201690302128264),(1917,76473598022154291630325941),(1918,9298167906338033598497),(1919,11208482951),(1920,76473450479738993235148974),(1921,702640713217220636),(1922,8892375590254467743915),(1923,1067464724600717487),(1924,106115221545105),(1925,132504104607790),(1926,15705047104),(1927,878288799226003489),(1928,16175112368),(1929,100615985537171),(1930,7084252339176946802713),(1931,9334921798841533825192),(1932,12618009843414642122777),(1933,76471679385112646035685406),(1934,1085481871016698001),(1935,76473450479738993033724076),(1936,1860034480363323414),(1937,75264044855605821913292968),(1938,114852565094406981922807837),(1939,132506856071341),(1940,1026926829993599151),(1941,1116991675178483832),(1942,846818694760842776950768074774),(1944,132506654728361),(1945,1085496715766096047),(1946,132503701938349),(1947,1058442681200779430),(1948,1085473625417834557),(1949,8043618171432042995739),(1950,1139543211641249949),(1951,9335169527061702738093),(1952,68917073748281861346967709),(1953,124806650757288),(1954,8412557571359201657000),(1955,1026919682631073959),(1956,9298249016208954138736),(1957,9150566931049000927325),(1958,9150404784419448447030),(1959,1121502422705234089),(1960,68916852234211894783967389),(1961,9335169527061367193780),(1962,103367622207080622914215958),(1963,626472622208523650349258932401),(1964,9298240006267967250602),(1965,8265123235304366096417),(1966,120406858768467),(1967,1040437628540108969),(1968,133606770196510),(1969,1035914781552861214),(1970,1013428676367556761),(1971,11437499272096421175318),(1972,8375664084311025746090),(1973,1139513522210095258),(1974,810742502202212376),(1975,1053941280395296874),(1976,1026919682631098536),(1977,98967590600782),(1978,15705358383),(1979,15705358510),(1980,8043618172539943247899),(1981,128658297012282),(1982,132506520657966),(1983,8634085138371019284511),(1985,1008911879311573025),(1986,9150404801458388541468),(1987,936859235224068241),(1989,113643639274792352479641625),(1990,963853886832238615),(1991,864778000343892001),(1992,864778000343957537),(1993,1008905284121591904),(1994,47153494062834282639663137),(1995,702645114417979425),(1996,66498447197157976588845200),(1997,15704997946),(1999,15704719384),(2000,16644915320),(2001,15705309280),(2002,128654941454504),(2003,1134992873239355453),(2004,477896845173195353846318374943),(2005,12987052816778924785689),(2006,1035926881885814886),(2007,1916975),(2009,1876081),(2010,129205167055017),(2011,87421510426759),(2012,864770298594459679),(2013,76170997641389553070071983),(2014,777516413555760094553181634604),(2015,15033172015),(2017,7932964730244871307328),(2018,10671562899),(2019,842260551895662620),(2020,106115489980561),(2021,106115489964177),(2022,15705071663),(2023,9298276025712023183453),(2024,11812552750),(2025,11409891374),(2026,8265006123014907240479),(2027,9335137998015013806255),(2028,8265006138415116664865),(2029,8264852999535111446559),(2030,122408351372412926619615298),(2031,626470506182456906985476997296),(2032,981886983951990811),(2033,9150449851754554531870),(2034,123315045737123898500644930),(2035,8634085138375918829601),(2036,10847144909444330348550),(2037,105563720646720),(2038,10847144907794660253719),(2039,9150666030035837517881),(2040,6936682921528617214091),(2041,87421711753363),(2042,869292046204256400),(2043,1008921229187932304),(2044,136355548954703),(2045,1085497817961980074),(2046,96718677800160054364004384),(2047,7932928700348475007112),(2048,564565645204083058395279679624),(2049,1135026959375114318),(2050,8265010639266368323617),(2051,11677196305),(2052,284753715308100463677694885914),(2053,1116958684795772945),(2054,702604427185627167),(2055,1139547610023338157),(2056,871585959133831136440144814112),(2057,1085496717511073962),(2058,972877035583225992),(2059,8412728726287990104209),(2060,8412728714190879137937),(2061,777502515926371432365142917146),(2062,1121528812326477993),(2063,136347495292959),(2064,52174349017582079009859655311515041832),(2065,131951059656720),(2066,95667980853276),(2067,127005405601961),(2068,136355146301543),(2069,10884029392041627942946),(2070,123154966773791),(2071,9335137998015349260457),(2072,188022327369750),(2073,11812519982),(2074,9335065932722649694272),(2075,1425511),(2076,1425515),(2077,26296202859679909463449626),(2078,128655074705455),(2079,284755528844466903997535723542),(2080,5801393134317497642352485331558432),(2081,792727004046934160),(2082,878307482668359705),(2083,11437526291493953937430),(2084,702645109988270111),(2085,11677589535),(2086,16308748318),(2087,102815948292142),(2088,1121528813870096557),(2089,1139534415615557660),(2090,1425487),(2091,1917123),(2092,128655746777152),(2093,12987052816778924843040),(2094,72846193360510446021918877),(2095,131957100298294),(2096,1425521),(2098,104576695600647841765384221),(2099,284752505349182113926925770781),(2100,1884207),(2101,1917102),(2102,1966127),(2103,1966254),(2104,131951596265496),(2105,15705260122),(2106,10200932376),(2108,1139541008456212510),(2109,1139541012886437984),(2110,1139543212647907409),(2111,1139543211641364653),(2112,9150404794861318774800),(2113,131951999451183),(2114,1062978719373934731),(2115,9335137998015349203089),(2116,8855419025868774957083),(2117,131951059927071),(2118,9664061471),(2119,12482723887),(2121,596758430023418982762189094944),(2122,981870485908709403),(2123,1085494516071653521),(2124,8043744286519219970071),(2125,936861432972189832),(2126,1103507265045233832),(2127,981886983952621703),(2128,8043618185727237677083),(2130,702640713217089569),(2131,100615985512601),(2132,113643491624268673533354039),(2133,995412625906122888),(2134,9335065932722649645114),(2135,1116992768381034553),(2136,74960116241692341310070841),(2137,37783396411919996394274845),(2138,7969952807728763314312),(2139,1012665177679264895597375979554),(2140,810742502202245148),(2141,1080962878159519856),(2142,1008911880116879393),(2143,111829881506892948957519927),(2144,9298244509318241558704),(2145,9298212975316300472413),(2146,15436611648),(2147,1026919682966642856),(2148,6862891410292029530143),(2149,1139543762806513837),(2150,9298244509318174343337),(2151,8633945489401927565418),(2152,1139535513248047272),(2153,68915892990005414580166795),(2154,139101174407321),(2155,10551974491763392094230),(2156,72844901894741361357668368),(2157,1134993977180651599),(2158,1080990364205138054),(2159,557138306461838821665126088838),(2160,1080944184179867695),(2161,106115422855313),(2162,131956428505135),(2163,8855301930079440609313),(2164,9335137995814782705837),(2166,981883686357368922),(2167,711654513232846881),(2168,9335137998015349399721),(2169,9150566947541339070491),(2170,9150422813660022513722),(2171,864776895597092923),(2172,878307490922766367),(2173,810742502202146832),(2174,54408008319310178454085665),(2175,139101174341777),(2176,9298275989428407902297),(2177,9298275991627162722397),(2178,1134992874514653262),(2179,869293696008462448),(2180,136902151053457),(2181,123709555286161),(2182,131953476337832),(2183,702614873418506265),(2184,702645111263707169),(2185,8855139800492855271457),(2186,1080949682677227553),(2187,1085494517749522601),(2188,1400667868462891030),(2189,8043649714780571410522),(2190,284753715345052498618726211606),(2191,824254950284402785),(2192,12765664862997775466522),(2193,136349106503711),(2194,139102986379445),(2195,16107913306),(2196,1499183),(2197,131951596527640),(2198,7895909108658951888924),(2199,6494010602255776055430),(2200,136349106503727),(2201,138554572243023),(2202,7626810007715158032282968411471928),(2203,9335169500119573962904),(2204,16913399932),(2205,5132063721132262569601880192155829),(2206,6862873421734660751393),(2207,1053939631262097546),(2208,11585046203638290464813),(2209,5608458783280471924752),(2210,9150598488137800417432),(2211,132503030800430),(2212,8043618171438351753274),(2213,1085473625619013777),(2214,1597487),(2215,8043492068451037167649),(2216,1414234198319259698),(2217,8855148809893817745441),(2219,8412728721890614984857),(2220,8412728727937257513105),(2222,72846193360509896333213849),(2223,8892357587952800907417),(2224,8486484144393913065499),(2225,139103322202320),(2226,106114751733806),(2227,1966310),(2228,1966263),(2229,126453501706271),(2230,8486466127797655748697),(2232,131951999451153),(2233,138554170458236),(2235,15436873824),(2236,16913318012),(2237,106114617516185),(2238,126453501517855),(2239,1022423230030520473),(2240,9335137998015349252265),(2241,1035907085978165279),(2242,8486484127351483146333),(2243,1080943082922958879),(2244,1094495670428688586),(2245,11584825526706189361181),(2246,596758131887771846591286796482),(2247,1884334),(2248,74961665921321318558793817),(2249,9150666047630171045977),(2250,9150593984536695742522),(2251,837748700830187551),(2252,102264245534751),(2253,864777999538044961),(2254,72846451628423431014703272),(2255,111612242813067),(2256,1085494517279613073),(2257,9335169459979681013789),(2258,9150593946049359388705),(2259,7084198295981418356761),(2260,9298240006267967332527),(2261,9187564043225106227246),(2263,1008911879848984609),(2264,8264843959344669401113),(2265,7969961800084342595720),(2266,12483747926),(2267,1139543212648112304),(2268,68915413320603656676008073),(2269,1058470171944280203),(2270,131956428505167),(2271,8486367051903113371681),(2272,7084401006900166336668),(2273,58034269170230913495998497),(2274,8043428983966091452445),(2275,128658297061440),(2276,5132063721132262641674869070831810),(2277,67706967188404633487999009),(2278,626472622171607642005485142204),(2279,581900129672843494267743715462),(2280,76472970819354333613318338),(2281,136128400686889749762659555718424179056646),(2282,16107405340),(2283,72846045642424522435133473),(2284,856730677555863145197710762062),(2285,129207046324394),(2286,1053941280395296847),(2287,8892168412026620747834),(2288,968376734893449369),(2289,123709488234649),(2290,1117024664621220015),(2291,1022419930287661190),(2292,7158178969948368552070),(2293,72846082639478968474411041),(2294,8855446047466539458593),(2295,8264961087019841667105),(2296,792720405232156719),(2297,8412728721890346549405),(2298,1585320401323024416),(2299,3579082731498452025370),(2300,8486340029207381065789),(2301,986395533261389980),(2302,11621863147636018077725),(2303,1085491219214647472),(2307,132502292406318),(2308,9335151512112028033195),(2309,8855274888140710928435),(2310,11409866798),(2311,9335169527061703041229),(2312,139103322177693),(2313,11437499272096353927190),(2314,9335079445721628819601),(2315,58034306113265254154682432),(2316,15839289450),(2317,107212048482320),(2318,16711704662),(2319,128658297323616),(2320,792349332072929274772731658272),(2321,76473450479740094089068732),(2322,1062978719844090065),(2323,8855301933380123099169),(2324,916113412467674390415538610231),(2325,9298194926832661831741),(2326,8855446048562896822305),(2327,309512515282083774287235506198),(2328,58034195383254618657267743),(2330,10469859356),(2331,74051171000361621890990112),(2332,10469908508),(2333,9150301219222755262584),(2334,13023964301730452537376),(2335,58337533795945429102469178),(2336,76171219020313594237943983),(2337,8892384591956231446653),(2338,136905372811497),(2339,614091105937131996633853861981),(2340,564558995411017848237443055769),(2343,1121520015226773657),(2344,66801121355896757796577416),(2347,8892389116445774422183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b0c30b8c4b2215 0x22cc0c080130452 0x1ac418e87751602 0x2dfc031913f0c82) (w 0x30342d787011c86 0x9246ce8329189a 0x1fec6198e9507ee 0xa5413d83bd07ea)) (q (w 0x10cc0fa445d80ba 0x8a2219c4051586 0x5c421986171dfe 0x190402e8d9d08ba) (w 0x1c04031913f181a 0x92474a832916fe 0xfd41fb8c331c86 0x2c043fd82950eea))) (q (q (w 0xfd202ec27b077a 0x1741de8263100e 0x23b48e8892480bb 0x166425588ec84c7) (w 0x23b4561915c84f7 0x30408e42959dbe 0x10ce0dd8cdb037a 0x1b84013445d8ff6)) (q (w 0x240401580488957 0x4272289c5150276 0x394270460b8bea 0x197e2cc856a8c83) (w 0x3072365ccc50365 0x2b323bac69b1a46 0x60c0dd47b98b32 0x12dc6a248079882)))) (q (q (q (w 0xb9425b91fe9107 0x22ce1708d389157 0x9a320c6411f19 0x1df438b46ad8d5a) (w 0x233e0a288ac8efb 0x2532480c66f1edd 0x1b64013491f8cea 0x24be8148a208db3)) (q (w 0x45624a7cbc100fd 0x25b67c88f8f1b9a 0x2622370c6e12189 0x1ba463489370d16) (w 0x262c8628b4505ae 0x25ec25b897518b2 0x3e3c6e6897522be 0x2c2c44a84291f22))) (q (q (w 0x2732370c6e1004e 0x261e58581c52472 0x3d824d5d00d12ed 0x2cc2544987930e) (w 0x40924d6c8bd1dbe 0x31b4245869b05ae 0x43e40e284a923d6 0x12dc7c88dcd209a)) (q (w 0x271e7c78429130e 0x122c34d82d71689 0x12dc25485d518da 0x3e3c6e68975130e) (w 0x122e4e384291f22 0x8fe07a823f0fb5 0x261e07486231009 0x38ca4e3c62310d9))))) (q (q (q (q (w 0xb4c2a649db9f52 0x1b8637089548a9b 0x20e641e81cb1071 0x20e40f081cf10c5) (w 0x20f65af8f729073 0x26924f6ca8320a9 0x1ba4862447188e2 0x5641d3838693fb)) (q (w 0x381c0b7846c941f 0x2ef49158e83129e 0x344c30583031d72 0x2f341ca807f05a2) (w 0x99c502839f1e6a 0x19f45e68a1a80ff 0x11b634080350cf2 0xb5c1f581cf10a9))) (q (q (w 0xd403f846d056e 0x19f450d91670d02 0x408203fc79d0cf2 0x11b611c82f50696) (w 0x148424c849318d5 0x1b7c07f40e781ce 0x1a0401a8223004a 0x28461658f36929f)) (q (w 0x459c36982d722f9 0x45dc4a78681006a 0x253e16d906c8da7 0x41a250fcb1d004d) (w 0x400c40e4a2d8db6 0x3b1c4684a339816 0x1b963728026946b 0x9a371c6e3004d)))) (q (q (q (w 0x177c01343038606 0x1b5e35086d68bbf 0x9a2f2c6a10bc9 0x1ad401346b38d66) (w 0xc36350830c8d6b 0x9a26dc6a109b5 0x1a8437646c98d92 0xc2e350830a8ddb)) (q (w 0x2ef2536c6a117c1 0x1a845f14a838d42 0x2aae6618026952b 0x9a588c6a11a21) (w 0x1a8448d4b1d9976 0x245635089149237 0x24a2493c6a1124d 0x1a8469849298d42))) (q (q (w 0x2cf63508dd69643 0x39a259fc6a11c61 0x1a847374ba18d42 0x2ee63508f3e974f) (w 0x28625dec6a11e91 0x39cc0134a198d42 0x2f863508f5297ab 0x3d5a5f1c6a11aad)) (q (w 0x1a8440a4c038d42 0x30763509134902b 0x44ea36ac6a10da9 0x1a848654c2d8d42) (w 0x2e563508b94988f 0x11221c9c6a10725 0x462401344498d42 0x302e3508c0a9897)))))) (q (q (q (q (q (w 0x9a634c6a1241d 0x1a8426c4307860e 0x31ae3508d8289b3 0x9a644c6a1196d) (w 0x1a846ea4315862a 0x13fe35084fe9923 0x13d2410c6a11041 0x1a8466744f58d42)) (q (w 0x15c63508570996f 0x9a65dc6a12035 0x29dc013450f8a1e 0x330e35091c894ef) (w 0x2192233c6a108cd 0x359401348658d42 0x1df63be8026999f 0x28ca013c48b004d))) (q (q (w 0x4204423448b8d42 0x28ce535896a8d43 0x53a66dc1e5234d 0xc37385e31d02) (w 0x4902683cd7502f2 0x81c5b24d1185aa 0x34c633c88ea96cb 0x7e40bc8e811af1)) (q (w 0x5c40ba8d071a6b 0x355e6838d309a8b 0x99c3b2882114ed 0x35146838d570fd6) (w 0xd5459d4a778666 0x35145db8a769677 0x355e9228d8e94ef 0x25dc8578c0b0de9)))) (q (q (q (w 0x2edc37588da9acb 0x29de6a28d0714ee 0x29dc733858d1625 0x47f440f458d9a8a) (w 0x2c4e0018d1e94ef 0x2af25dbca9d09c1 0x3d9a683c4a3056e 0x3e6c68fc797159e)) (q (w 0x1c6c3318efa9a8b 0x27ba6b8c2110e3a 0x3ce26bac9e10a3e 0x48d43b14d838692) (w 0x79431147638b02 0x229c0e388ca9b0b 0x29bc6ff851c9b1b 0x374c1b3451d97ba))) (q (q (w 0x137c62b4d9187a2 0x145459f86e289bf 0x1854576837a967f 0x352e2d58d4a9b33) (w 0x210a39cc739116d 0x13b448a4dc798b2 0x16443854dc98ace 0x250a2c8c6bb0f26)) (q (w 0x3494561889103b2 0x14326e6c93b128e 0x22441e88d3f1f92 0x78c0ec89371086) (w 0xc48854dd383ca 0x16bc44881d51086 0x21a46e68dd31286 0xfd41e58ef09b9b))))) (q (q (q (q (w 0x374e87f836707f2 0x2bb41fb894f1225 0x232486a8615079e 0x374c42181dd1286) (w 0x250a4a7cdcd1276 0x251c0ef81db1b8e 0x253c49b4dc79276 0x14324a7cdcd1b8e)) (q (w 0xdcc1b38d99165e 0x24dc64a8da906ee 0x16bc4a18dcd03ce 0x37fa6ccc94f1122) (w 0x1ac6ff4dd597ba 0x2546ebc1b7013a 0x25425a8e18812b 0x24ec6928043127a))) (q (q (w 0x3bc46824095928e 0xf441fa836d06ce 0x10c04a91ef126e 0x34942d78d991086) (w 0x251c6e6894f1122 0x4c468240959276 0xdb46c883671de2 0x47bc49b83d107ea)) (q (w 0x24ec4a38c59012a 0x34166ff81bc929f 0x24da4a7c51d129d 0x253c4488dc71ba6) (w 0x250c0189214929f 0x24ec4a3889103b2 0x3bc26c8c94f10d2 0xf4464a83f70432)))) (q (q (q (w 0x250c01892108433 0x25410c893703ca 0x8666c8894f10d2 0x253e1e88c1f0e35) (w 0x1c0c1948133226d 0xf442e8871b1cbe 0x21a456383668e07 0x78c3818942958f)) (q (w 0x8644218095158e 0x78c5634703992a 0x3254381894f1286 0x210c04a893b128e) (w 0x45c70c47038432 0x7844a18869127a 0x251c381893703ce 0x1c0e10c88431276))) (q (q (w 0x77428cc5191285 0x86442187031122 0xc461d4095812a 0xfe42c98dae8433) (w 0x3bc403b809e8e07 0x1de381836d06ce 0x76443481dd1086 0x253e44882191286)) (q (w 0x210c4a786671565 0x107410c894303ba 0x866448893b128e 0xb6616c83670e05) (w 0x244a381c6751fa1 0x2534681894f9af6 0xfdc1b3828b0e06 0x146216cc2d907f2))))))) (q (q (q (q (q (q (w 0x224416c886903b2 0x250c63685d085b3 0x210c0ea81dd10d2 0x224449d894705b2) (w 0x71c39c42d98432 0x2544a185b903b2 0x386228cc89105b2 0x24ec8ab85b9896e)) (q (w 0x1da381c93d128e 0x146416c8703090a 0x309c036880680ef 0x3a342598dc50c2a) (w 0xb6449d89470c3e 0x2d7c10c80770a32 0x16e4663406d87ee 0x146416c80950b7a))) (q (q (w 0x112381c93d0432 0x1c0c61385950966 0xfe45af806d06fe 0x146416c893b128e) (w 0x247a036c21900ee 0x1b4169891305ca 0x115c537804880db 0x152c1bb85d5120a)) (q (w 0xb1c2864077a49e 0xac44a742199dde 0x24141b683670432 0x251c51d8f650092) (w 0x3a2403181031276 0x21a40de8dff02ee 0x6ec036884303aa 0x224416c80950a32)))) (q (q (q (w 0x1b401885d480db 0x12dc559406d8a32 0x492210cc1c31086 0xd42c982e514ba) (w 0x19cc340894b129a 0x8646a1893d0cf2 0x21a40e18843128e 0x22dc44885190382)) (q (w 0x16e42ea406d80da 0x76c421893d0062 0x1b449b81df1286 0x13ec5e1406d9122) (w 0x49442eb4219883a 0x36a477842d998da 0x4d46ff91ef126e 0x47bc49b450d80da))) (q (q (w 0x3740c88ef11bae 0x1d403582d90a1a 0x24ec4a3809d0142 0x3edc8f742d980da) (w 0x3541f888db126e 0x1b4035819d0322 0x47bc1fc89368a1b 0x1ac28681351bfe)) (q (w 0x3a4204cc09900da 0x122404c8c6d216a 0x266036893b128e 0x37fa286c3c91de1) (w 0x143449b91ef1762 0x4fc09a8a3b0332 0x666036893b128e 0x3bc449b851d23dd))))) (q (q (q (q (w 0x26c80c819901ba 0x24ec4a382d90132 0xc440d5409980da 0xdb41b98ef11b82) (w 0x4bc036893b128e 0x6f48f741998266 0x924192861485b3 0x16b45b580a30356)) (q (w 0x24ec4a386691d22 0x4bc16c841d00da 0x4ce49b80990266 0x4cc286cc6d05b1) (w 0x264097893b128e 0x1d42864133926e 0x24ec4a389370266 0x4ce04c812f00da))) (q (q (w 0x4cc1b380730331 0x236a099c09900da 0x4dc06a81911f6e 0x1b403581331bfe) (w 0x37c0cf805e8323 0x64480c91ee80bf 0x251c0398367126e 0x64604c806d1276)) (q (w 0xc9430a82490135 0x19a42d48b6b0356 0x666036893b128e 0x664286cdd523dd) (w 0x4ac0c8806d07be 0x3bc404d41998132 0x143228ec36d0a33 0x24dc0cc809d1d22)))) (q (q (q (w 0x1b449d89470a3a 0xb6204cc1910132 0x24ec4a3809d1d22 0x26409b80df0322) (w 0x24da0ccc06d0266 0x26480a81990a32 0xdea04cc1330322 0x24ec80c4133864a)) (q (w 0x11ca0c8c94700da 0x10c6cd8075012e 0x47bc6bf81ba8333 0xe40368dc1126e) (w 0xb660c880990082 0x6dc0948ff11bfd 0x26401c806d1afe 0x4b41fa447385b2))) (q (q (w 0x64423991ef126e 0xd9a286c09905b2 0x24dc018813917be 0x14340c8847323de) (w 0x3bc41f8436780da 0xd9c03680dd0262 0xb6423991ef126e 0x341204cc0990322)) (q (w 0x264498806d17ba 0x31b402f81368133 0x41742e8405f80ea 0x2acc036893b128e) (w 0x59401a406d8062 0x24f40c8c6810263 0x250c0e688b705b3 0x1b604c886900da)))))) (q (q (q (q (q (w 0x17546cd84b11565 0xc449d89470ba2 0xd9e29d85d08133 0x11ce839857b1be5) (w 0x32bc75084a30d41 0x292a286c51f0fae 0x1864286897d15ee 0xd5460d450d8d2a)) (q (w 0x37f401a821d0fae 0x1ae437180372262 0xb2c14880350e32 0xccc69182dd05b6) (w 0x16642d285730cca 0x171228cc20f15e2 0x12ac540451d8936 0x202a28cc5190026))) (q (q (w 0xa4440545ad8956 0x199428c871d0b73 0x3e8c7568fa08cd3 0x186410e8c4b006e) (w 0x126c3338c351bb6 0x287c69184e90d2e 0xa2c35c8acd0cd2 0x3cf462e83cf0522)) (q (w 0x83c19985190e3a 0x146636c8665163a 0x19a600986db1501 0x33c2043c2cb010d) (w 0x1a0431546a1896a 0x1a541658a3b006a 0x19a457886291a46 0x53a381c665041e)))) (q (q (q (w 0x41441458a831792 0x146433287030e3a 0x1c0c2dc8bb88e07 0xa7c1f345b98a32) (w 0x1e7c01a825706aa 0xbd439b83850f12 0x1c0c5f78bb884af 0x1ae437a47398a32)) (q (w 0x28a4182835518ba 0x95c81c8fcd104a 0xe7c1078739006a 0x199434b8619078a) (w 0x14643818bb90522 0x3e6c28c8c471e1a 0x14643818bb9078a 0xc16303864884af))) (q (q (w 0xa2c2dc869704ae 0x14643818bb90522 0x289c7cd42578cca 0xdc09c80e320e6) (w 0x81c199820d06f6 0x20646ac814a8a33 0x3d9c3c38acf0f8e 0x14647ec8ecd130e)) (q (w 0x348a28cc333006e 0x14622dcc6651e4e 0x83c4768b2f04ae 0x1c840ca81ba8a33) (w 0xb74148821d14ea 0x83420c86d71a46 0x1ed20cacb2f0cca 0x108c759821d095e))))) (q (q (q (q (w 0x1994107820d0dae 0x468c45644af965e 0x340c83547039312 0x4824759821d0e73) (w 0x65425784fb09fa 0x23b459786650a32 0x482439c4195841e 0x340c747828c895f)) (q (w 0x3ebc01a85e11b0e 0x3acc10e842905ba 0x23b45978665040e 0x16e40ca86b9041e) (w 0xa361ea8bb8832b 0x116434f82911771 0x28ec2798d4b0846 0x153a27ec665041e))) (q (q (w 0x12bc10e4519986a 0x29e430d44af965e 0x12bc25b8c6d1e1a 0x1a5c2748519083a) (w 0xa3427e87210522 0x83c1068195152a 0x2f820cacb2f0cca 0x202a257c20d078a)) (q (w 0xa441458e5b060a 0x199425781951772 0xc1633c898e832b 0x65633281952432) (w 0x87468190552179 0x14661ea828b09fb 0x26222a7c2cb20a9 0x153c7c145b9a34a)))) (q (q (q (w 0x17860ca85ad05b6 0x6542f082dd0b59 0x240ed921a8bc3 0x12dc34fd03520a6) (w 0x108a390c4b1186a 0x53a34fc5ab0d3e 0xb7434f893321d2 0x2cbc2f087210d36)) (q (w 0x83c38e87190d92 0x16b22f0c1950cca 0x6542f087398522 0x14661e78518832b) (w 0x226425b81db0029 0x24007801312ea 0xa4428c82630d36 0x199410783d5079e))) (q (q (w 0x14645dc86e28a33 0x19247bb4195832a 0x12ac35682cb218e 0x2f5c5dc87190eea) (w 0x83c103820d165e 0x17860ca86650a33 0xd54356cd871689 0xa54381821d0852)) (q (w 0x2f5c60883d5041e 0x6562f08195079e 0x255444981df12c1 0xf542a884fc8bc3) (w 0x1c8227ec1950516 0xa542ea85d1082a 0x21c214ac5510a96 0x1c0e4ba889903ae)))))))) (q (q (q (q (q (q (q (w 0xa046b185a70e41 0xa562a882950e06 0x65410783d509fa 0x3454754814e89fb) (w 0x83c10e82dd0e43 0x19940ca855109fa 0x131431486a08eeb 0x29bc10144c58cca)) (q (w 0x2ee05d81a902c2 0x2ec14980791789 0x15442628a750cca 0x18ac2a787208353) (w 0x271c0d485b30a7a 0x19a4332820f03ca 0x6542a8877509fa 0x18ac04387208a9f))) (q (q (w 0x83c043c5b30a7a 0x153c66d89c7108e 0x15443ba8669098a 0x18a60ca866509fa) (w 0x471c05d82931d51 0x336c4e386291996 0x131453a86650a9e 0x154427e87750cd2)) (q (w 0x21c0d440bb832a 0x2ec428897d009e 0x83c3ba8669098a 0x65433284fd0aa2) (w 0x2ee33e89a0810f 0xa0436d81a9931e 0x65404382950b5e 0x1b6c0a74087841e)))) (q (q (q (w 0x345c0a742959996 0xf543328bd51506 0xa5614a82570db6 0xa32262ce0d1eed) (w 0xa54262428d852a 0x131614684aa852b 0xa5227ec2cb0069 0x287c8344295898a)) (q (w 0x345416590c7006a 0x83c103820d052a 0x81e33283d5051a 0x25844ae88fd1171) (w 0xccc01b889312be 0x209437c8fa0851b 0x20a41d28050852b 0x229c4c1896902a2))) (q (q (w 0xb2c81c43d593d2 0x153e79a8034898b 0x18a64b38e4f1eea 0xb2c74d8b831ef5) (w 0x2a0c314867f006a 0xd474d814e8c53 0x18cc6ab462b8cfe 0xadc3958a210d2e)) (q (w 0xfac1a5835106aa 0x1e2c40787971052 0x280c1d28bf70f1e 0x4584452898111f6) (w 0x199413a87070c56 0x95c5978207010e 0x9d631482f51506 0x2582179c2f312f5))))) (q (q (q (q (w 0x1c5c2b98fdf0b92 0x291c55186f50d72 0x25541f4879b0f3a 0x18644b787a312b2) (w 0x3ad44f046298d2e 0x1e2c5518bf70b92 0xb0a315c7970f3a 0x25ec44a85c902a2)) (q (w 0xb0e31583e92442 0xd54315c15113dd 0x1cdc5fb82f31f0a 0xb0c57b85c90fca) (w 0x19e490c42c38666 0x15cc1618fdf1656 0xa44274849b0c52 0x1b6c2578bb9073e))) (q (q (w 0x2cbc13a8257040e 0xccc1078665010e 0x12be66086f48587 0x13a675089c912ee) (w 0x13a43408a510069 0xa4434b86190516 0x9d436d8bb9073e 0xccc3328087165e)) (q (w 0x9d61618c5d0d72 0x22b2161c355095d 0x18a616184af8c56 0x16b2315c2b12071) (w 0x16b613a86d904ea 0x13a4735850d08c5 0x1a5430c80350706 0x2cbc16582dd010e)))) (q (q (q (w 0x1b8c01b84810ae6 0x16dc13a8bd5090a 0x1c7412b871909f2 0x81c33285ad0522) (w 0x18a417944638666 0x21c34a861908c6 0x121413a8bd5165e 0x95c38c84f90b6e)) (q (w 0x16b4148871d040e 0x333416144638cca 0x41fc38e896f0522 0x3332148c0870cca) (w 0x25bc4b482c3098a 0x40e41618a28898b 0x121479a86950c32 0xf1438c84f90b6e))) (q (q (w 0x21c12b8665098a 0x13162318291040e 0x16dc36487391d71 0x95c14884c50902) (w 0xa462318275040e 0x13e42db848120b1 0xf1438e8f350e32 0x95c332829112aa)) (q (w 0x1b642318b2f040e 0x1ce4684429184ea 0x1b6413a82910d72 0x9d4255883b04ea) (w 0xa4439c871c8523 0xa4613a86d90cca 0x2b0c61a8bfd1075 0x486425586fa878b)))))) (q (q (q (q (q (w 0x9d4004800f0026 0x1c6427c83c50cca 0xa441cf820f0e3a 0x2f5428c43c58cca) (w 0x9d43328291073e 0x40e43eb8a2888c7 0xccc371803716b6 0x1a6c16584630ae6)) (q (w 0xf142db8481090a 0x1c645ea86b909f2 0x9d4148839f0e3a 0x199412b8087040e) (w 0x81e16a8d14810f 0x9d619d8fed0671 0x34fa148d00514e9 0x470c4cd42cb8796))) (q (q (w 0x53a1e2c009001e 0x118e1e98ccf124e 0x120664e8f7f166d 0x1202242c0132001) (w 0x169423184c58cb2 0x36b469285b10cce 0x3122231ca750026 0x4c1e98463098a)) (q (w 0x28a231cdad14ea 0x4216ec2dd00e6 0x10c23182dd1bea 0x36b43d48d250cce) (w 0xb762d8801314ea 0x2f0c1b683730021 0x30458084638026 0x390403d80d50346)))) (q (q (q (w 0xf4404a81951a82 0x16cc16e87fb0aa2 0x71c45142dd8016 0x28a262c9f5118e) (w 0xb9433384230086 0x12ac32c8b4e8a1b 0x146671d83151a86 0x31444e805d1126)) (q (w 0x4c0028de30202 0x154445682e50016 0x16b406c84628b5b 0x143427c859d113e) (w 0x2c009857300fa 0xb943318cf88b5b 0x17428c828c8c53 0x118c6f1810101b6))) (q (q (w 0x13e42ce89e113fe 0x14340e380d909de 0x142b98fdb0b5a 0x1f426282e50026) (w 0x6540058dcf0c52 0x10a43fd80950aa2 0x18bc72d451985ba 0x2c9418a8ee51a86)) (q (w 0x36c02e828d0a3e 0x230c0718de30202 0x13bc27c859d08c6 0x43bc286841901b2) (w 0x14642ed88c51112 0x654262862900fa 0x1fec2a882e5012a 0x2c16e84291b9e))))) (q (q (q (q (w 0x3662b980050026 0xb7629c8039027d 0xc561b683730019 0xfc409f83cb2371) (w 0x13ec16e8795062a 0x3e1c21144f389e6 0x231487784f30cce 0xb9426280d9117a)) (q (w 0x15440ca8dcf0c52 0x13ce21487fb012a 0x1f9a27cc31507f1 0x39da286c8f7038e) (w 0x3f6c27c850d0072 0xb9404a819509e6 0x373c26287fb0aa2 0x52279c0d90852))) (q (q (w 0x1a286c8f703a2 0x3742868539193e 0x61469f807b0346 0xf442d985a501b2) (w 0x65438384f315f6 0x6163fd80950aa2 0x61428cc31507e9 0x15440ca84f307a2)) (q (w 0x475a0c2c7fb012a 0x6142d6c4f307a2 0x29d47c387a8830b 0xb5c7ea80348bb7) (w 0x29d43338a750bb6 0x16cc06c83c50846 0x6160c284f30b62 0x232c53a82d72071)))) (q (q (q (w 0x16cc2118b551082 0x61427985b1117a 0x3bdc83c87008bb7 0x28416b8ea5006a) (w 0x1ea433380430bb6 0x61445e842314ea 0x28627985b10b66 0x1e522edcda91dc1)) (q (w 0x176c27c83f10a72 0xf442d68095032a 0x61405087fb0aa2 0x2c02050c4f301b2) (w 0x27d406780d987a2 0x1312050c4f30142 0x45ec71940cf81b2 0xa4457591cb01b3))) (q (q (w 0x19d41e888b51f92 0x41820c2c0a1119a 0x1ea44fd83d12396 0x6560d685af0142) (w 0x227c4498e3b1159 0x21ac5928876898b 0x358c28b84c50382 0x31ec20884b32216)) (q (w 0x3f6c3fd80950c82 0x6b47c8805d01b6 0x2b0c0e08870898b 0x16642b984c520a6) (w 0x228a262c1ad1fb6 0x3bd2279c87b0382 0x13840e088991d22 0x169c2d584f3098a))))))) (q (q (q (q (q (q (w 0x13160d68c7b1fb6 0x41c426281cd0329 0xf448e580350142 0x6b426285af0f52) (w 0xca475c837c832b 0x62c59782d51eda 0xf4464a83f70492 0x78c42b437d938e)) (q (w 0xca475c903916b6 0xfdc6198d3f05aa 0x1fec1e88551192a 0x321a262c5af06fa) (w 0x325417a8d590692 0x1744b589eb12f2 0x3564538884e89e7 0x13e63e38aa31e5a))) (q (q (w 0x3e4a2d6d13d12c1 0x13e42908ecd06de 0xd242d68f670f0e 0x3f241fb83f50492) (w 0x13cc33a803515d6 0x254074805d07a2 0xdf426280db0ff6 0xd21b7c5af0b4a)) (q (w 0x1a044fd84c5a342 0x13c4dd91770ce6 0x266c4fa897d0846 0x260c3338926809f) (w 0x25dc339867921ce 0x13a279c97f12ea 0x16c42d9836f1b0a 0x13cc66d404f8b5e)))) (q (q (q (w 0x25d44bf897d0846 0x16bc1be836f009e 0x13e2d985a50b62 0x39745ee8c3911c5) (w 0xdbe02785af0f52 0x30e469f90e10069 0x39741e88fc917ba 0x6f408a88f686fb)) (q (w 0xdf472e85af1872 0x6540c28bdd009e 0x4446f041158b5e 0x6145bb8dee830b) (w 0xdbc0f2837d97ba 0x13c08a87a9138e 0x7948d8404f8b5e 0x45478a897c822b))) (q (q (w 0x30c5a24115938e 0x2c8c19d855b1e1a 0x1f243e189550f12 0x20146a9885b164a) (w 0x36c26189fd012a 0x442c28b8c251842 0x40d454681d5108e 0x1c1c4bf889510da)) (q (w 0x16ac2df87030ae6 0x30e02781150b32 0x2747008061036d 0x75c451436f96da) (w 0x1840dd44f390f6 0x116c7488b6d013a 0x1c0c7c884f3242a 0x13cc5618921022a))))) (q (q (q (q (w 0x4542d385ab0186 0xdba061c04f0e06 0x4854748845b1842 0x1fec027836f9586) (w 0x13ce2d585a70186 0x3a46b381231649 0x1b9c41d412382a2 0x389c09180db09f3)) (q (w 0x82c43d88a31e2e 0x25402785730422 0x16c606190ff0ff6 0x36c02e81232159) (w 0x13e43fd80950ae6 0x13cc208889910e2 0x13ce061804f0b62 0x13cc4f2899706dd))) (q (q (w 0x169c06187fb009e 0x21da1b7c5ab0b32 0x13ce427889f03aa 0x36c02e81231089) (w 0x13e40ea87fb012a 0x166427980c30ae6 0x1b6c45645b1809e 0x176a314c3590bb7)) (q (w 0x3d9c3c387c71eaa 0x3a4449883b0c52 0x16c427c80db00ba 0x13cc06187fb012a) (w 0xdbe027859906de 0xd0430f861b0315 0xdbc43d84e110e2 0x22e21a0c5ab0b4e)))) (q (q (q (w 0x3bd406d805d0246 0x230c63d88890966 0x2cc45e88c710c6 0x15cc2cc85ab0682) (w 0x1fec04a804f032a 0x43bc46243418186 0x12ce33a888e86df 0xf2c1658fc92226)) (q (w 0x114333911489e7 0x226445184f321fa 0x43fc20c841703b2 0x13e6061804f0682) (w 0x16c604d824f07f1 0x18427990fd05be 0x30e46f887e70376 0xfe22edc1d921fe))) (q (q (w 0x3d9c16f861b8692 0x1f24279878921fa 0x44b407488931ab2 0x227c2ed80db00ba) (w 0x228c44c84f915e2 0x43fc3fd809503b2 0x654027834106de 0x12d470a44f38186)) (q (w 0x27ea27cc99b008a 0xf2c1658fc90966 0x2bc42d084f91f26 0x258409189e10b3a) (w 0x2542b980db00ba 0x266c06190ff0ff6 0xd0427988a113ea 0x6140de4123809e)))))) (q (q (q (q (q (w 0x27e483d864c830b 0x18c627888f0cf6 0x48c0c28d4d0376 0x13c1a0836f09e6) (w 0x1f72091c0c3032a 0x5443ea86d10e6e 0x1472165c4c31ae6 0x3a340228aa31d9a)) (q (w 0x2fdc87e879105be 0x1fec04a839f0796 0x16742d086d111f2 0x17443582cb10ee) (w 0x21e4430874701b6 0x15cc87f812310e2 0xd041b787fb012a 0x1160618195009e))) (q (q (w 0x214443c81d51141 0x13c1a080451f2e 0x6ec5378ba4808b 0xdcc1b68f92809f) (w 0x1ae41fa89f90eee 0x1aa485f839f0c7a 0x1cdc4078bf70716 0x130c6b987d50fa2)) (q (w 0xbd447c804f13c2 0x15cc06d805d12c2 0x22843fd8095008a 0x42e2027c045153a) (w 0x2d5a061d0fb03ba 0x3f47ca80650c9a 0x9b40dd8b49026a 0x2e648bd824b05c2)))) (q (q (q (w 0xef438a83cb0186 0x1141fa83f9079e 0x19610e8dcf009e 0x48e44981dd1089) (w 0x19ec45381dd10ad 0x30c57686d5006a 0x1941b9837706da 0x11410e8dcf009e)) (q (w 0x2bb436a8b56809f 0xb847b94065965e 0xba44d488c8832b 0xa7433a8681032a) (w 0x13c03b90d500ca 0xb548864195808a 0x1940ca803522f6 0x114027807721aa))) (q (q (w 0x1b9c26180da832b 0x1e4441d87d31ae6 0x389c17a8151070e 0x34e41cf90ed2172) (w 0x1942b9819507ee 0x1dc3fd809521aa 0x34ec022804f0b32 0x114383807700ca)) (q (w 0xe441004065809e 0x82c34f8411152e 0x76c85c40778b4e 0x1da0cace3521f6) (w 0x13c0228b0f15f2 0x36ea136c065032a 0xb7e1eb82cb9a66 0x6de07e856f036d))))) (q (q (q (q (w 0xde436b82df00ee 0x11c05c826d0486 0x82c34f85491dbe 0x13c2d38045032a) (w 0x3b74114404780ca 0x4cc6dd82cb00ef 0x656102820905d6 0xb2c102820900ed)) (q (w 0x65486f832b1b76 0x1de102820905d6 0x824194832f21bd 0x104476f8076832b) (w 0x40c0ca810501fa 0x152454b8457202a 0x169c03282110d3e 0xdc4022804f008e))) (q (q (w 0x115c80a8103032a 0x1a7c2a48a9708aa 0x11c2d380650422 0x80a023c045009e) (w 0xe4203bc20d036e 0x2ba401a4195800a 0x4145b5900f20da 0x65403b800b15ce)) (q (w 0x2a5c76f84570172 0x83c34f84110a92 0x1140328047041a 0x41ba023c04f0b4e) (w 0x11c7c78b2f15da 0x43b471d8e2680cb 0xddc1b68f2b1c66 0x1b9c06d805d120a)))) (q (q (q (w 0x16642b984571076 0x2540228f0f1192 0x1940238f8f0ff6 0x214a032c04f0b9a) (w 0x414c56180b30386 0x106c032915680ef 0x16ac0238f0f00ee 0x2eea023c045009e)) (q (w 0x14ec2ea89bf096e 0x3c5c7138e3b01b6 0x8441078aa913ca 0x169c2b988c918b2) (w 0x1fec04a85990b56 0x301c82981c5206a 0x19cc4d4404f808a 0x1962d384b7095a))) (q (q (w 0x36c02e8e3b2159 0x17542a5853b1362 0x254027899700ca 0x2cc0e290350ff6) (w 0x15cc2cc8c0720a6 0x3562027c047008a 0x3c6a032c4c3164e 0x1de7e48aed22f6)) (q (w 0x25642e81db1159 0x3f747a687f90761 0x2e64a88939128a 0x353a0cac31f0615) (w 0x1aec47341b7931a 0x28dc4ee897084db 0x2ada165c953110e 0x1a044dc89c91816))))))))) (q (q (q (q (q (q (q (q (w 0xdc83a8d7b05bf 0xbae550922885d3 0x123a18fc2f508f1 0x5d459e43298a3e) (w 0x3dc0778bf2865f 0x1f1c407850b217e 0x1e443c78465092a 0xbd4261838b2012)) (q (w 0xdc639a88108683 0xde64b58cd11151 0x328201ec03d0269 0x145c0188d5905ea) (w 0x3e8c28f8fa08723 0x23ac33987e28763 0x2a8c2e38864879f 0x105c53f44558f8e))) (q (q (w 0x10bc8978e7700fa 0x27fa232ce8f0566 0x5c438844799f9e 0x12cc1e08fa48967) (w 0x3d1a279c32f1af2 0x7cc2f981711b42 0x13cc13387651246 0xcbc11082270c26)) (q (w 0x13e653384f38dd2 0x14766c782d11f49 0xf041cb83011af1 0x152e0b88d788a93) (w 0xacc27c83c10a39 0xb441d4456f89e6 0x12822cecb011806 0xc8c2a48719005e)))) (q (q (q (w 0xc8e2f281bf072e 0x1c746b8868f1099 0x130c3e6855b0ae6 0xd541f690730f2e) (w 0x5e42a58f0d0012 0x179402e83230282 0x15bc2ce8d8f056e 0x59427c82b3065e)) (q (w 0x1ba401b84f30db6 0x185c16b8d9c82cb 0xbc1048921022a 0x152c786859d0206) (w 0x6ec0de8163071e 0xad42f286e9065e 0x5947d0402f8566 0x13cc36d84f9005e))) (q (q (w 0x385a017c03500ba 0x3dcc7a18f292352 0x59616a82cd076e 0x1d942598e7d1561) (w 0xb540b28d8f04ce 0x363a0b2caf9005e 0x5945e68d11179a 0x1d8c6be4165805e)) (q (w 0xe3c73e8d348647 0xaca0b8c17102ea 0xcbe7da82210a3a 0x47720b8c1710375) (w 0x3d0c1d485f31246 0x41ca197c32f1ee6 0x1a9417684c318ca 0x111467d44a18d4e))))) (q (q (q (q (w 0x20641f38d650dee 0x128440988370f3e 0x1a1478686550c6a 0x3e846be86bb1b1e) (w 0x13ce33c8ea111d2 0x1e7c1f382b71c6d 0x1c2c70188350c32 0x19e475084f309f3)) (q (w 0x35f435d8f0d1b1e 0x13e47d044f39f42 0xec227ccd7d1b1e 0x1aec37b85170ba2) (w 0x1e8432b451d9f42 0xf9c25082830bba 0x209440c879f106e 0x1a142b9847b0a3a))) (q (q (w 0x12867d086bb1b1e 0x1bd4141852319f5 0x1e7c52383e70dee 0x12843c988351062) (w 0x252c47f8b9f09f2 0x3c3434286bb09e6 0x17dc7d08d8f1afa 0x39f40f944a18626)) (q (w 0x1d94533826b0966 0x1284197426b84ce 0xcbe0b8826b006e 0x12865a086791f4d) (w 0x9ae1358f0d1906 0x12ce6c78f311f49 0x5940b8826b065d 0x1ba436d802f805e)))) (q (q (q (w 0x19742324165806a 0x2fec7478edd0562 0x5dc46f417185a6 0x30544c5426b82e6) (w 0x46ac6c7432f9672 0x385a232cfaf1f42 0x107c2f789bf1dd6 0x19f44df44f38be6)) (q (w 0x844105820f1f5a 0x14762cc8ada89f3 0x26fa2a4c6db09f1 0x15be16a854ba0aa) (w 0x2a222cec6e909f1 0x259417a8a7d074e 0x42c4324892304aa 0x12ac71a82e71412))) (q (q (w 0x251c27c856f0cf2 0x24442a485ef0b3a 0x12dc108820f0416 0xadc2f985f10d2a) (w 0x3ecc50689bf1e22 0xb9c28e84f285cf 0x30dc53787ec85cf 0x84487e80cf18c6)) (q (w 0x16dc4fa820f0416 0x17cc2fa871907a2 0x107c2108adb05ce 0x459c33f8f7c819f) (w 0x844105820f1f5a 0x40e228ec4ab0843 0x9543248a090966 0x416c3f28737070a)))))) (q (q (q (q (q (w 0x1b6c3738a1511de 0x33c28e82f50842 0x17bc10887fb128e 0xb9c4fa820f0416) (w 0x17cc2fa8719073e 0x33e4b28adb0ae6 0x33c1eb85a509e5 0x17d438c820f0422)) (q (w 0x6ba067cadb0be6 0x83c108820b0db6 0x19dc3738a048843 0xe7c4a3823d13a6) (w 0x228c0ef8adb0ae6 0x17cc2fa8719078e 0x3c5c71a82e713ea 0x83c108820b019e))) (q (q (w 0x6ba1e3c421142a 0x84410583c70dd2 0x248c2a541af841e 0x17bc06781af1412) (w 0x3ecc50640cf8be6 0x25fc17284b8835f 0x1ba450c8a532162 0x3c4420f841b0956)) (q (w 0x82c10782112322 0x17c40d786950936 0xb9c4fa8a150be6 0x33c2a484f90dce) (w 0x231c641845e878f 0x30c81c81d11412 0x84417282d510a6 0xb9c4fa820f0416)))) (q (q (q (w 0x3fcc3f6441b9e22 0x228c43d8a6f17ba 0x38d46d68d8103ca 0x464478882b70836) (w 0x244417389f5035e 0x844107820b019e 0x13e436d86e7078e 0x6be4918034819f)) (q (w 0x1a32105cde70049 0xfda107c3550a3e 0x166c56642118776 0x470c47b42e79596) (w 0x141c57186f8878f 0x290c0ac87ce8837 0x10862ea87a8883f 0xd222fc1d31309))) (q (q (w 0x3b5451b40838106 0xcbc59c895489e7 0x13e62868794865f 0x147645c81cd10d5) (w 0x15264a0841f1269 0x322a5c1290e89 0x15be0678bdf1b52 0x33c1dd8e970731)) (q (w 0x45ec18a90d28b3b 0x16860678b2d05aa 0xfe46d48f2920dd 0x45ec70e45a7819e) (w 0x46c09785a68b57 0xfe2097c7fb0006 0x46c09685a78496 0x13722dbc7fb0006))))) (q (q (q (q (w 0x136c37144dd819e 0x176e26e83f48b9b 0xc08d812d0b6e 0x2e1c18a45b78ff6) (w 0xc08d85b7027e 0x16de067812f0ff6 0x310c0068aef1fe9 0x16dc06e812b07e2)) (q (w 0x33c3fd80030236 0xc2d5811a8257 0x2fe409584dd0ff6 0x4a409584dd033a) (w 0x1fec001811b0b6e 0x91412590428253 0x64c18a813f0082 0x33c03183cd09ba))) (q (q (w 0x2bbc7fa83f08257 0xb1c28c419d86e6 0x4ac70e80cf0562 0x46c097812900c6) (w 0x31fa122c7fb0006 0x15bc1224519819e 0x4bc094812b033a 0x4a63fd80030236)) (q (w 0xc5416d807123e1 0xd445985db025a 0xc08d81290b42 0x38a2038c0cf0ff6) (w 0x13ca08dc0cf15d6 0x4a637a86f90d76 0xb845b2865b18cd 0x1bfc34b412b84a2)))) (q (q (q (w 0x254c6d98940825b 0x4be83a82df1286 0x67620e84691229 0x2b0a122c0cf0845) (w 0x33c52642df819e 0x11a60678a908847 0x2bc2279c0cf14d9 0x33c5f445a1819e)) (q (w 0x16de0678c208b57 0x31b22edc0cf1869 0x33c00845ef819e 0x36067800c8023) (w 0x342a003c0cf000d 0x33c6a445f1819e 0x17d606789248be7 0x246230fc0cf19c1))) (q (q (w 0x33c4954629819e 0x14f6067853c8c6b 0x374232ac0cf1a49 0x33c7124657819e) (w 0x198e0678e908cb7 0x3962332c0cf1d6d 0x33c7144669819e 0x1a860678f288d3f)) (q (w 0x2052364c0cf1e89 0x33c25446d1819e 0x1bee06790188953 0x3b237fc0cf1ee1) (w 0x33c8e840ed819e 0x1c0e0678c268e03 0x366a388c0cf1e81 0x33c8ce4715819e))))))) (q (q (q (q (q (q (w 0x199e06786668e2f 0xea2188c0cf0621 0x33c62843a9819e 0x1cae06792228e43) (w 0x48521bac0cf06e9 0x33c4764735819e 0x1d160678f508e73 0x45a31fc0cf0c7d)) (q (w 0x33c77a4117819e 0x1d8e0678e208e8f 0x31622a0c0cf0a81 0x33c8634775819e) (w 0x1e860678bc28eef 0x277a1adc0cf06b5 0x33c79147b5819e 0x1f560678f468f9f))) (q (q (w 0x3a5a17fc0cf05fd 0x33c77947dd819e 0x13d606784f48fdb 0x133240ac0cf196d) (w 0x33c29c44cd819e 0x210e067918c8a73 0x932427c0cf1a25 0x33c57f424d819e)) (q (w 0x21860678df690a7 0x457a432c0cf23e5 0x33c7dd4869819e 0x2006067880090f7) (w 0x165a447c0cf1745 0x33c6614597819e 0x228e0678cf2913b 0x98a140c0cf0501)))) (q (q (q (w 0x33c8ac4263819e 0x231e06789ac916b 0x119a13dc0cf04f5 0x33c1ed4467819e) (w 0x23260678d1487b7 0x862476c0cf19c9 0x33c0cc4219819e 0x17e067805e8333)) (q (w 0x81a477c0cf202d 0x33c2424207819e 0x118e0678462890b 0xc5216ec0cf05b9) (w 0x33c6094315819e 0x105c38a8628819f 0x411a20ec413083a 0x395434f48fd81d2))) (q (q (w 0x2cb4482cb5f07f2 0x3d3c8a88bf09227 0x246616a8a72922b 0xb541fb83bd1a21) (w 0x4948e98126923f 0x346c37a492388ee 0x1f443e68a471056 0x2bac6d480d88fa3)) (q (w 0x249616a8b0481b3 0x15f620084030af9 0x172495c6791319 0x8dc3f949318dce) (w 0x45ec6d4811a8fe7 0x1b9c4c8411b85aa 0x251e6d4869e9267 0x2d4415b839f1191))))) (q (q (q (q (w 0xb0a4a7c35507da 0x18641cf8655066e 0x196434b88c9236e 0x10042018bd8866f) (w 0xaa6154838a8807 0x225c4ca85731ae5 0xfec08b88690ba2 0x1b6c4d746978802)) (q (w 0x21bc34b89990a3e 0x1414818851701d2 0x1f4c3e3840107fa 0x24cc25584031022) (w 0x17cc6a58b208807 0x20342be89b30cb2 0xff428b85050f86 0x26444d7840107f6))) (q (q (w 0x225c0ef89988d2f 0x1e7c5ca8599129e 0x141430787c9132a 0x26bc20083ff07fa) (w 0x1744b989910db6 0x100c4ab84ab0dce 0x183e2b9892b1346 0xfec28f84671331)) (q (w 0x2f4440c8c0888cf 0x119c282860f0f82 0xff402e897306aa 0x264436d89af0802) (w 0x100c4ab84ab0dce 0x2652201c92b1346 0x17442b988690ab2 0x1f4c282851f1332)))) (q (q (q (w 0x9b4408886f0f8e 0x1a5c20189b30afa 0x1b6c37389af1322 0x10041fd83ff07fa) (w 0xfee255892b1346 0xfec4cf867d1319 0x269c339898c87f7 0x210433243fb87f6)) (q (w 0x17121fec4190b32 0x1ba44cf43ff8ae6 0x26341fd89390cfa 0x10061d2918a87f7) (w 0x100e3cf8b6107d9 0x1d948e7817b03e5 0x1a6a233c2232376 0x33740d945058cce))) (q (q (w 0x1bdc35f8cfa8ab3 0x37ac825457d8df2 0x8ba2e2c8eb0f2a 0xea2117ca671f6a) (w 0x99c7da8e3d1b42 0x1a5e2b2871c8c1f 0x1ea47c885191071 0x133e2678d289083)) (q (w 0x22ea437c28b0dfd 0x20e443688470392 0x22f48228870912f 0x24ce00983c49257) (w 0x266c4ba81e71091 0x41a48a391669273 0x257662d85b692af 0x172a4b2cd171a1d)))))) (q (q (q (q (q (w 0x162c0c649738a42 0x172c11f8b04831b 0x9364b2824c92ff 0x260665181410c1d) (w 0x36a485d82c70105 0xeec8f083f706d2 0x46cc12781388107 0x2612127c0d50a76)) (q (w 0x1cb43ff436985a6 0x7423a8059050e 0x15740c7870f0162 0x1d4441681b31a1a) (w 0x1e5c3cc87570f9a 0x2162058c3fb0b02 0x71c0e189fb0eea 0x11d645488cd22a6))) (q (q (w 0x233457286db145d 0x15764b582f51152 0x1b2c52782d30949 0x1b9c4ec919301ea) (w 0x11d436d86d113f6 0x1574440896b119a 0x22d484544758282 0x11d451880a713f6)) (q (w 0x233450589030026 0x22044b582f51152 0x5cc0bd81690aba 0x2e72053c3fb0282) (w 0x1d743cb8ca316a2 0x273420087910f16 0x50405389851466 0x5a44548173119a)))) (q (q (q (w 0x5ec4b582f50bee 0x22d442c40a7929a 0x454c0e381c313f6 0x459a200c8a9119a) (w 0x1ba405344758956 0x29e23a906f22ce 0x1bda3ffca5520b5 0x39c440498794ae)) (q (w 0x39e4fd81d313b2 0x263645484011119 0x29c62a87a10ad5 0x2c0098de3017a) (w 0xc2c18e80cb000a 0x27ea05ed16908ea 0x20647d58c1d0cbe 0x12443c38acf1546))) (q (q (w 0x28bc1ac89dd0676 0x459c2b585730db6 0x22044ec89c512d6 0xbb4053894d0ece) (w 0x2f44ec84750196 0x1b9c8b340bda2d2 0x233205ec0bd0617 0x72c440431d931a)) (q (w 0x398c307906e8cbf 0x29c00580cb017a 0x35b434087ac817b 0x26365de8a2e8197) (w 0xd4c07281cb17cd 0x29c06589c49323 0x66402f40bd817a 0x372c24485d280bf))))) (q (q (q (q (w 0x3542cd81a500be 0x11a202fc00b0026 0x66618e8a310b32 0x6642cd876900bd) (w 0x2f44b580a70026 0x384c2ae916680bf 0x3d402f88810fda 0x4c8b4894d05ea)) (q (w 0x11d405e896b014e 0x25fa02fc9d9119a 0x1fec4a681998926 0x39c4bc81cd130a) (w 0x276446689c51102 0x134412240e793f6 0x4c31a856b033a 0x157636d91668913))) (q (q (w 0x25e68b386db2325 0x42ea4bfc1d30331 0x97c1fc837306da 0x74442c82d3055e) (w 0x25e44bf89850332 0x276446689c5042a 0x363c02f80e713f6 0x15aa073d06d006a)) (q (w 0x142425e849107fe 0x2a8c4bc83ff8a0e 0x39c19f87870f8e 0x271405382f501ea) (w 0x27ec4ec88cd12d6 0x17e23a80bd00be 0x17c05ed1691299 0x29c0dd405f8616)))) (q (q (q (w 0x347c41440a780be 0x25e62b985d081cf 0x25fe2bc8aa71949 0x45c24cac6fb2115) (w 0x422a4ccc8591882 0x310446680130a32 0x137c4ca8880933f 0x11d400986df145e)) (q (w 0x23343d3899f13b2 0x265605389eb1882 0x134e4ca84d31479 0x489c4cac0130df5) (w 0x233426981cb1102 0x134e3fd89851882 0x422a4cfc80d1bf1 0x265662088cd132a))) (q (q (w 0x363c4d1c9810069 0x315c3d388cd2106 0x2dfc88349a7919a 0x1e9c1dd821107ea) (w 0x310446680a70282 0x448424b89c48f4f 0x269c0e589850f4e 0x1f243e1875f1646)) (q (w 0x233432085171ab2 0x134c4a689991882 0x27ac23a89951102 0x266400988ef014e) (w 0x134c28c89d889a7 0x2712269c0131332 0x130c890850b092a 0x2b743ac8b2313d6)))))))) (q (q (q (q (q (q (w 0x134c84481b30eb6 0x1e9e62088cd014e 0x1e9e3d3830b13b1 0x214c517868b12d5) (w 0x420c01a82d30a9a 0x261442c87751462 0x1e9c4e691530386 0x134c45489eb0026)) (q (w 0x134e0538c41119a 0x12a469685e31665 0x289400987750016 0x276432080a70cf2) (w 0x310446684d301ea 0x23344e29187138a 0x11d405e84d39882 0x146e1fd851a817b))) (q (q (w 0x22a6c3fb0e51 0xfec396400187f6 0x1cb61fd872e8e53 0x1eaa207c3fb081d) (w 0xfec57e472f87f6 0x1c8e1fd87228f4f 0x3652393c3fb0e4d 0xfec30e47ab87f6)) (q (w 0x214e1fd8cf68c3b 0x3f92477c3fb1fb9 0xfec1ab499587f6 0x16161fd858486af) (w 0x56a472c3fb11c9 0xfec054415b87f6 0xf961fd83e48153 0x39d239ec3fb0e79)))) (q (q (q (w 0xfec2ba499987f6 0x16461fd85908aeb 0x248a1a0c3fb0681 0x6b47ed43fb87f6) (w 0x269e0c38f3a9247 0x9ea4d6c1ad1ef1 0x2c038427b8f72 0xdbe491836e80e3)) (q (w 0x3e24d7c5bf1b09 0x173426b40c7818e 0xff63dc83fc89af 0x1b422e6c7fb1865) (w 0x33c1a646d18f72 0xd363fd90d8819f 0xa02266c7b90999 0x1b745c9428191da))) (q (q (w 0x26ce92b8a1091db 0xba259c4b3029d 0x1fec1c0402f8b1a 0x115628084548703) (w 0x26fe53a8bb31f1d 0x274e07a8adf1945 0x28a24ecc58b16dd 0x252c4c189691ffa)) (q (w 0xcec49b49df9456 0x1f243cf878907d2 0xd641fd450b8a16 0xbdc39187a693cb) (w 0x340217bc33b0d7a 0x36e48cb49e986aa 0x2d4c33e8e1093eb 0xc3c12483a8940b))))) (q (q (q (q (w 0x1a449124a098566 0x451422d844c941b 0x29648bc444d8baa 0x2834226445b9ade) (w 0x1bac15986e91506 0x88c8b486e50dbe 0x35bc5028ddc941b 0x3e3c1978feb1423)) (q (w 0x1fec5068117037a 0x36e415b82550012 0x45a453386e90566 0x28244b28223056a) (w 0x1ba454180031c96 0x299c00291690dca 0x166468749658446 0x190c46a8652941b))) (q (q (w 0x4312329c5cf1b92 0x21a402648d59422 0x194c25884350066 0x36e410482b50012) (w 0x259437586df0dd2 0x140018e4b1412 0x45a4372822314ce 0xd1c1908af48067)) (q (w 0x88c00483630bde 0xcc1ad8703089a 0x1b7c37589651252 0x1450491690dca) (w 0xc5338e4b0012 0x20947c540338446 0x1b7c68e896f0806 0x2abc111886b12e2)))) (q (q (q (w 0xad637480fe809b 0x22bc25e859b0ad5 0xd6e7c58cf52082 0x357433e86e922d9) (w 0xd6c44383a710e6 0x6cc63c8141056a 0x234a1adcaaf01c6 0xd6c43188d11f16)) (q (w 0x1f0452386df155e 0xfb43cb879b0eae 0x42415982b7009a 0x299c01981130232) (w 0x1ba4230404d8446 0x13436f82b506c2 0x1fec4fe80330212 0x4663fd89fc809b))) (q (q (w 0x46458286730cbd 0x225c6dc87fb068a 0x42408987fb009a 0xea2019c2230066) (w 0x20ec8b389571a1e 0xc72580330dd2 0x1b941118a670566 0xe1402d83868067)) (q (w 0x27ec37d8880809b 0x273491381d30396 0x16e4c288cd1352 0x171a028c05107d5) (w 0x1f0455185071eba 0x2a208cc7970f3a 0x172c22180190aee 0x2a8c09381250b8e)))))) (q (q (q (q (q (w 0x322c02a87870e9a 0x2a607281cd0676 0x172c00c815707f5 0x2a8c09381b30b8e) (w 0x3940e6874d0eba 0x15dc3518ab48033 0x1c8c20782fd02ae 0x34c39f87430ef2)) (q (w 0x111c00d80ab09d6 0xc5c0e68127024a 0x110417b88e48157 0x172c0ab801f0aee) (w 0x1d5c3f281b30b8e 0xc5c05587490e9e 0x1e1c5c686f9067a 0x39405480191046))) (q (q (w 0x21f200cc52b039a 0x41a2054c85503c6 0xd6443940ab8956 0x2d7c34f41579392) (w 0x2d7c87d42f79e62 0x216411082d5165a 0x212c33e86730152 0x4842df91af1f2e)) (q (w 0x19740dd40a983c6 0x2d7c86289751d1e 0x2fec38b42fd8562 0x3c3486290e712ea) (w 0xc5e33981e50242 0x90c11085931439 0x2cb412f8d6c86b7 0xbf418b835b0d3e)))) (q (q (q (w 0x19f405481e50562 0xb5c1b442fd8ce6 0x229c0b881ba862f 0xbf444c8895114a) (w 0x19e433e8673062e 0x2a40f281d90242 0x6d40cb8d3e85fb 0xa401691670136)) (q (w 0xdfa04dc2d3044e 0xfe45af824306ea 0x1fec169809b085e 0x2a417e910f12ee) (w 0xc5a04dc1e50242 0x2a615982d31612 0x26c05481e31095 0x36c442c419783ca))) (q (q (w 0x2a48d781970ce6 0x78c09085bf0136 0x88476d409b83ca 0x36245828b351a7e) (w 0x26c3d48e4106de 0x26e0e681210b7e 0x302c3858b811719 0x12ac32889cb1392)) (q (w 0x1fec090837f1a8e 0x2d7c1cf83d10db6 0x27141728d3f0b26 0x270401a86750d02) (w 0x444401a867f0d02 0x1a0409087fb00da 0x7945a2809b006a 0xd4340884b0136))))) (q (q (q (q (w 0x3db204dc1e30136 0x3cc416a8b2d16be 0x19cc01a887d1102 0x2a643986810cfa) (w 0xac4110825f128d 0x36a435041978566 0x65e08d9167032e 0x1a045ee8cd90379)) (q (w 0x363a0f1cff3006a 0x2a40f1811b032e 0x212a0cbc09b0153 0x22cc4ed41e38ce6) (w 0x16fc7208b2d1b52 0x21640e888cc8487 0x2bac8bd90fa84bf 0x16fc72081d11b52))) (q (q (w 0x90c12f8675006a 0x19d401a80d9032e 0x65c720824304be 0xf2487d41978b7e) (w 0x2e4437a41d1879a 0x177c17a8ba70d4e 0x40e212fce1b0bb2 0x217412f885718be)) (q (w 0xa2c3b08619165e 0xd212fc2db07ee 0x154c6fd8385054e 0x209417ec7890e6e) (w 0x287c17a86bb0dea 0x22b4457862b114e 0xa2c5a7825f03ba 0x1864091839f0532)))) (w 0xb6c3b08ced07ee 0xdb41bb80c3165e 0x22cc3fd806d0692 0x61c1971f2e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,164713282907300581937537245383196120678425),(18,1035928528602734689),(19,864778000343646241),(23,5030609566527761580877169369702446),(24,14564114486),(25,1058469619772547207),(26,1425454),(27,14362787926),(29,936859233143586951),(30,6789163011584847675527),(34,1139532211961094177),(35,9335047882586253582369),(38,1414163272303001611),(39,76472860120840854135791649),(40,284745856294081232413839851546),(41,4649849668905177246855952763819621033412083729),(45,1080969474289303585),(46,139102583791803),(47,1080984317696565360),(50,34760011924706101771321366),(51,1035945574924869696),(52,12618117929805699014681),(54,12214255649),(56,869281600038428811),(59,76471679322054553664364574),(63,15791448857819310727199),(64,126453636219014),(65,594276205741072290173856907376),(67,139104395567159),(71,337597330710339236539262759284722513477661),(74,9150287701274698194977),(76,123707273224246),(77,6509830169),(80,9335137991967364071457),(82,1035933478015475745),(83,131956093378672),(84,106113543675928),(85,933935),(88,436943330585811472800078864689718490275866),(89,1013431425616298014),(90,2028471242300489109506482273075206),(92,4192877687674215211631825992392432482469347382),(93,15436636239),(94,131956496031856),(95,596752388456989396940082192529),(97,8892199939970576424993),(99,7084391982655930638369),(101,1080966726852755535),(103,76473229073770266035413186),(104,126034796605192810220724249),(108,7121231429258632699934),(109,14362001441),(112,995394484165582994),(115,284745856257174233466464870422),(118,626472622171585114112280559810),(121,15705358442),(124,58035339135439730027274273),(125,118477903405421912725274630),(127,16644882552),(135,7158160953350030549130),(138,1008911880117485601),(139,1085491218274820249),(140,794823699591872109683300106262),(141,1085473624813707417),(145,6862891436133170233377),(148,7626810007714493832351594782195768),(149,9298244493372705677481),(150,1121528814205608112),(151,41875712459469586383053874963440918575),(152,100066228879406),(153,9150449855604658192552),(165,931005870987166365753912754266),(167,1917158),(171,1116976275706552375),(173,14942272559708702466054),(174,1139531664017686696),(178,69823362131476081516896302),(184,4766938243796315878053930675142801),(191,837756402579759239),(192,981871590655615111),(194,1008924524702416992),(196,114852565094406978030247963),(197,16107372568),(198,309521584070576445756839034909),(200,100066229084214),(202,851282596369686643),(203,869281049409757217),(204,594258975005922024704899997728),(205,8154303151577884762267),(206,8670960626972396986483),(208,547234786332095277797200773256),(212,1884355),(215,1062978719843835950),(219,156547503123621811077211596800599508926496),(232,7121294485150973952016),(241,9664602128),(244,80273610948643),(249,873790146729820294),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(255,549957784193497929607120731413282958934050),(256,873791246241448070),(257,873793445264703622),(258,873797843311214726),(259,9335137998012799221935),(261,70730646787499860863950945),(263,36574175444400187866800160),(264,106115422879901),(265,107214464712872),(267,11437526291494759424041),(268,8154420253965228908694),(269,10847144907794660253702),(270,1008911880117420065),(271,96768768680071),(276,819750800968704134),(277,15385102504420222361626),(278,1117019163707097185),(279,8671005645374336917638),(286,299610809352780439751368302624),(287,13023797680640209903647),(288,76171219020335034714685615),(289,72844901786648922114760737),(290,116561924391106),(294,1139543212648317146),(295,68010010214469245141696659),(299,1139543211574140983),(300,10994736874783114616842),(302,132502896615563),(305,1139543211977138370),(309,8080511661237051899962),(310,37783396492984790827851801),(311,12214747190),(312,1053944578930204810),(313,1053944579064422538),(314,767611684168065468537604784168),(317,139104395993307),(320,1121528813467484317),(322,1414190210337841178),(326,4543799557759496850596632258363447),(328,1008905832937685025),(330,15939103901042480971832),(331,623988277804297955955510034580),(335,6369444173129812637842476311650351),(336,401447),(340,1414162721943183386),(346,16644497528),(349,129205167005742),(351,106114684674217),(352,11806208971389213605905),(353,36574286156377732552253472),(354,2271877479334687806636249575604240),(357,5111781294601472406989464989786182),(364,12215115830),(366,65289115477105685801607303),(367,1139534415615557826),(371,8302021228702559617179),(372,623996741244392052081371799599),(373,2535600816705977789725482202652727),(375,65289816381322892860866696),(377,8043645193032022056987),(379,8892371081156611137708),(380,10201391128),(381,11289920813158069854226),(382,1072109271000223747116519317554),(383,72844680538322124993282214),(385,102816485367922),(386,1597547),(387,842273747041992818),(388,10604134430),(389,1966295),(390,819754100241612915),(391,56221839838157080735432850),(392,4482892896340643333590559902236808),(394,869296444452053131),(397,9335137998015014060236),(398,39881282201619169471486543297115471894),(399,6369444191570174390306302847287351),(401,1135035759427559515),(404,37783396492990288990232655),(406,544759813944144032382082695302),(407,1135012671697158205),(408,6937292252650342671580691286982687),(410,916177787583101432530488442964),(411,42041724009302902393496153898562805792),(416,156547503123606954285140045239261426106394),(417,9298023790046486437952),(418,864778000074915873),(422,8892199930625599651856),(423,123617129618052973334986786),(427,14351814606019314769930),(434,12987070831177367224352),(435,123709823836313),(437,7969817691493336531089),(439,1008893188419813409),(440,1670888794243072032),(442,9187347845152077373612),(444,4868238865723254535751849076211744),(446,1008924524702572640),(448,76171477090079192420417688),(456,537320987417808517285672173590),(457,626472622171607639805522198643),(468,98967791960232),(472,1117021365481447511),(476,859166961513258265664530341919),(482,8265019652512937033761),(483,67706930159792552986853409),(487,131951194357894),(490,38884340917427581238689006064270499872),(492,129205704016046),(493,8892344074953217671325),(497,1085496717980950733),(498,15052993577442018517068),(510,9335137998014946959561),(511,7140254997666629847310661516386326),(512,72543629724567234864349217),(513,15975668589031089176608),(518,8670987639222433071242),(519,1805998431794724936),(525,36573843362474465589395478),(526,132506252320925),(527,27506087995559712257204246),(528,7969930294128740073505),(529,977399330331181209),(532,1008911880251736097),(533,9335137998013403193519),(537,65894353213230434630205592),(539,117661167575174),(540,126457260597382),(541,309521584070576447957741568032),(548,9335169526510470668403),(551,132506990485703),(554,71284395073505132211378290059744043040),(557,623991299897134734488310775840),(558,65894353244757831045054616),(559,8855301908088200896543),(560,15436283928),(561,547231159702156343303824638099),(562,1053969320357929080),(563,71032730817071915745009831),(564,1013430877135847578),(566,427413762655321143917864083924467887513646),(567,128656552321162),(568,1135039060580458602),(569,1053962170041901149),(570,1966194),(572,9298276029017134923869),(576,1053965470993203233),(578,7933018772341022417032),(580,581898015048859899945064489075),(581,41875712444584986988392238206501191712),(582,121509793628305),(583,37783175050993312446734415),(592,1135035759427330109),(594,131956428898385),(595,67706930240863943483523105),(596,1013430875457790097),(597,1892466),(598,1013426478417846350),(599,9150566931048664883227),(601,128654941479084),(607,1058466873409265803),(610,1085494517279367214),(612,7505328435577908255056601729613842),(613,846853145309220565352855535686),(614,76473450434699150415782092),(615,64987621918987124745617555),(617,8855450546118566215735),(619,995415378645115026),(620,70730241085215083955568755),(621,981901281160478835),(622,869298643206905995),(623,299616249482075199291347124249),(624,14429650968),(625,8276139231400080858977336694308914),(628,614076294640027436117242904608),(633,626472621913249611393849704563),(634,76473598008652290116305011),(635,1058448726903808046),(636,67705675727151245697269793),(638,132503030833198),(639,71031291804385585078034547),(641,3579439765654531617179110517549393493321203744),(642,8892393609601316421777),(645,31905163512812197951481212663652155414),(646,67705232996282978609143839),(647,869297544567799922),(649,4381532852081048213366829793575056),(652,1013428126678753425),(653,14942407690241203429452),(654,6862900447730471485473),(663,76473708761182572614697112),(664,684613669787197518),(665,8043645194137707954209),(668,869296444452053127),(670,1121515617918664857),(672,106115490021547),(674,708168201471382084932696539167),(676,4422025862299828705672540457263126),(677,62869935586733627999920267),(678,1787947744971800582),(679,132503701921838),(680,139104932995265),(681,1072109273214080734491128037431),(684,19647258430245742634549270),(686,2040048),(689,126456051654710),(695,7121199903511216791691),(696,8080637785666051260531),(698,14315123814493904920648),(702,511804786755282129721090455014657052999714),(706,15052993577442286829597),(708,86742604520875811462660118),(710,118210050777247),(712,517249969361716922252418954640481151582236),(713,132504104665233),(715,1121528813467689154),(718,869297542957056153),(719,8080633257327412322444),(720,1139532216458084546),(723,106115221495945),(725,7933045819780329840787),(726,8264979098125117898785),(728,869291496448336012),(730,1135030266232520905),(731,1013429227600052418),(732,9150593972439249518625),(733,12987016787981636984849),(737,542278793642921171429886263318),(738,873785198927495302),(742,1116998823077904536),(749,1085491219483205826),(750,194620672491619),(751,129208120270962),(752,8265006138415385100321),(753,1859799),(754,15705333875),(759,1013429226861772953),(760,76473745632143924931395778),(761,9335137998014409965762),(762,1085491220020125890),(768,10469826588),(769,72846303919362302492926121),(770,4464575984432851640345),(772,284755528844462396549617623062),(773,134702188298408),(775,129205167055002),(776,1058470171877130378),(778,819754099772031030),(781,12953452601),(782,299613227610234533879222730786),(783,76473450479742294186164418),(784,13282160193960348811304),(785,1008889883777048600),(788,1085491220020101314),(790,15436316700),(791,1117020816129196200),(792,1117024664621220008),(794,995415927595483293),(795,4237528169261099874800303179665015762296455185),(796,1032479775976032704315389599826),(797,12802558334100885135386),(799,76472638683373868250554515),(800,83566574952471),(802,581901641641864836435907305643),(810,1139532215182966941),(811,9335038905077571535002),(813,869293696008708231),(814,7158106903557298151558),(817,1013426478418247825),(818,8892344074404938547394),(819,1085484072456175761),(820,8892375602350840627376),(821,1135037413930401964),(822,9298240006267967209642),(833,14905473672996545216558),(837,37783396492986988307603485),(838,36574175444400737622622240),(841,103371643899066700337438802),(843,9335115471219240435867),(847,810744701695393960),(848,106114953126063),(852,13651113095329869389874),(854,72844938833260556980461632),(855,94907539740198321588387890),(856,74962256122560483270262928),(857,134705409581170),(858,15235178610),(859,42041297796418856933272514776873041942),(862,13872496542212319518776),(866,262474119626695491017844785186),(867,131956831862838),(868,842273747646120104),(869,3914940843157395123115444261830678),(870,128658296930470),(872,9335169517714377220211),(873,1035951071879094303),(874,9335169523210190692467),(875,1117027411990839411),(876,2039922),(880,7084387480707046834209),(881,1761394),(882,1499250),(886,1117019165787865203),(894,100065222246431),(895,98967590625448),(896,9335065932723790733506),(897,1013431426891710658),(904,8302030247998388715677),(905,14698143891),(906,1013431425616593053),(907,8892389096105144869032),(912,65893357062023359596052636),(914,13651153631026661179442),(915,1769933346462318598),(916,1823976541990764550),(917,9335137998013873062076),(918,1841990940500246534),(919,1824012830304206920),(920,15089887040847405711394),(921,3449143),(922,1139534415279964305),(923,3547451),(924,1139543211977146562),(925,19647258443769736931442730),(926,23575750736072334194589702),(928,3219733),(930,8080516178031825715357),(931,1013428127618662594),(933,3449113),(935,3547417),(936,3416349),(937,3514653),(938,37783211994006760236449824),(939,3383583),(942,3514655),(943,3547423),(944,132506721984685),(945,123709756252314),(946,129205704024239),(947,8855256894083166822423),(948,990912324880752787),(949,3186983),(951,1139543212648169648),(954,1139534413803233425),(955,98967926169768),(958,9335115480016474161266),(959,2957667),(960,2892087),(962,132506252443793),(964,3547447),(965,3383611),(966,3416379),(969,14020088512500852293692),(970,711649014735487006),(975,3547457),(976,66800678679089828448092308),(977,9150449853955188408377),(978,287236849089221411937397956634),(979,1747451636638908488),(980,1008911880251703329),(981,15089702383366206349318),(982,1058448728715903022),(983,1085473624813813926),(984,963870386419859479),(985,123709823778905),(986,76473745654670719161221198),(987,129204361732241),(988,139103322202307),(989,3187027),(992,3383639),(994,284755528881373903497283764246),(995,3514711),(997,1035908187906162790),(998,3383643),(999,9187347846251589001384),(1000,104878927082586842463961144),(1001,3514715),(1002,98967590600871),(1003,36574286124867380379582496),(1004,874021033058849703535061688342),(1006,869298093652418713),(1008,37782916796570231252451357),(1009,1080944184179867760),(1011,702641815480746012),(1012,1116972981198831736),(1013,1053922586415644778),(1014,1013430325702008986),(1017,33853797224871843395330054),(1019,1139535512979595432),(1021,1581239),(1022,9150593972440189042721),(1023,10588976087196683132960),(1024,626471413245788021328593789104),(1025,2040035),(1026,7084369463005371957271),(1027,981886984019738762),(1028,126035128903319903525101618),(1029,9335169526511208628397),(1030,3416435),(1031,3449203),(1034,76473229073769164979773555),(1035,1302551),(1038,36574286124867380446691360),(1039,11585118278274758623261),(1040,6899902032168378056819),(1043,69521499557409053551149089),(1044,11806208973589243494429),(1046,3416445),(1047,9187564039375808602208),(1051,3383667),(1052,711652313672458273),(1053,139103657795805),(1054,869291496649850958),(1055,846825948315481241548315213846),(1056,64986921005764917521293345),(1057,72846451646454874437771458),(1062,8560329705973458714759),(1063,1085466478256726191),(1065,33853944816845430664527916),(1069,846816881224440323224990384150),(1072,869298643206906003),(1074,1013424278791012509),(1075,1520408451906820673887040109669524083173931992390272499734),(1076,1085491219952844953),(1079,103915929821352),(1082,1085494517749383337),(1085,9298217485518836818095),(1089,1085495068646187153),(1094,37781108803955435071840278),(1095,106115490013355),(1099,864778000075456545),(1102,626472622171607635959312040051),(1105,1121520017038917777),(1109,1085491218275115153),(1113,132504104542361),(1114,1013430325701976209),(1120,47153494062834282639138847),(1123,8892344040315849678878),(1124,1139543212648005808),(1127,9150287688076464742427),(1130,4665429634035850269335508341833760),(1131,15436824666),(1133,819735405792378934),(1135,837749804301860922),(1137,864771402066083904),(1139,4464634531228745654297),(1141,80273610948686),(1142,9335115469020821160116),(1143,14942425704640249831496),(1145,981864992377716826),(1147,1008886590141939808),(1148,1302555),(1150,11437526309087280939033),(1152,1053941280395296881),(1154,106114684674220),(1155,13909362977973501091862),(1156,9298244509318241714379),(1158,9335151511563212128465),(1160,1135006073687965820),(1161,1085473624880963741),(1162,94909864187588044262957106),(1163,118210385412143),(1164,1053968769595351215),(1165,70730278001254219290083443),(1166,2398346975798534291481),(1167,1085496166010282159),(1168,702645114417717281),(1169,1008892088638775327),(1170,869292046606909470),(1171,76473450479734596463829107),(1172,8670983144970533838963),(1173,878307491057958945),(1174,9298244509318174744777),(1175,136355147202680),(1176,139103724642491),(1177,1008913531800895521),(1180,1008913531800780833),(1183,12654984380961251581974),(1191,792358098593123057195991621664),(1198,8302025744398761345169),(1206,68010157901031067291451425),(1209,12986944724889504055321),(1212,15101263965),(1215,309514329630138468605683499040),(1216,708172733763010338040922243103),(1219,1400686012351053880),(1222,9298276037806449909872),(1224,37783174906860529969782809),(1226,15053106169082507141192),(1228,1010265462141132823407404638240),(1230,9335151511563212128460),(1231,126034796857414182844719159),(1233,708172733762614003680923615263),(1235,981886975428763675),(1237,864776895596863519),(1238,981886983817388059),(1239,83569393803297),(1241,1085496718316134573),(1247,8892195421527541555231),(1251,1008911879848075288),(1254,8855148809891133005857),(1255,284752808613717738307371589654),(1256,8892253978219175354504),(1257,26297162157928485549760538),(1258,284752808613717738307371589657),(1260,309520072249075010235386822685),(1262,36574249186331140179812377),(1263,6490995069910369124448569723273248),(1266,209531928449054416897175884165599798392596960473333766),(1268,7626953570371634206016490975977494),(1270,132506923147343),(1274,72844643608798027286265887),(1282,1035930179481075739),(1286,9335137998014946959541),(1287,94905288935630121780789279),(1302,2039855),(1306,9150296712870456139806),(1308,1884273),(1311,2629919),(1312,96722736381154319414001696),(1313,10551947470165694996502),(1314,986394433816969373),(1315,3449209),(1316,3088705),(1317,596758433233301089616807788576),(1319,29319698112917294823981078),(1321,36574286124865180886564896),(1324,37782916774043986778521632),(1325,2892091),(1327,36574286084320138245832736),(1328,15839617219),(1329,130304208887976),(1330,1544801200426909752),(1331,129205167055014),(1332,86441553801713007995387935),(1333,8855301932278463569979),(1335,10671562887),(1337,16108044518),(1338,1008911880251637793),(1339,37782326473739374294351901),(1341,11437526296992653131814),(1342,11806479192865622130736),(1345,15436898419),(1346,139104596893867),(1347,2629947),(1348,1445688469694595114),(1349,309514328670813196232205615135),(1351,1139543212648366288),(1353,1139543212648317130),(1356,132504104665263),(1357,309521584070576447957808676896),(1358,14429708441),(1359,963850593868234838),(1361,3514721),(1362,2892097),(1363,1445708812874547232),(1365,1139540463198052466),(1366,132506252411081),(1367,14362820694),(1368,76171182131329593450250374),(1369,16107618358),(1371,36574286205931623916429337),(1372,2580767),(1373,12802603403636021887036),(1374,29319845686888028321480733),(1375,1134987379708313724),(1376,6862904954082770862138),(1378,936832844864520327),(1380,29319845722916825407553568),(1382,14765744323),(1383,3383607),(1384,36574286156372784414244886),(1385,36574286084320138514333728),(1386,215421213946507966182341214239),(1387,12617964804669589348383),(1388,16926990787607296603275286),(1390,3449175),(1392,26599578080260235488083990),(1397,106114617548957),(1398,139101174358189),(1399,869298093518168209),(1401,9150593984536427307062),(1402,65289410679054060817121415),(1403,9150593972441799458873),(1404,12550660235),(1409,1035927981598785687),(1410,16107421726),(1411,1621353595046060072),(1413,16107700288),(1414,87421510426771),(1416,9335169523761758765171),(1417,1058472368484507787),(1418,1058472921260220555),(1419,14429905055),(1420,1085473625686343855),(1421,50478224155869445255217178),(1423,120410952949907),(1424,9335169523761758806131),(1425,3416411),(1428,12765664863547799822362),(1430,132504104575133),(1432,1053962721878532243),(1434,15436333086),(1435,15704768542),(1436,1135009371148263485),(1437,309521584070553915114050027549),(1438,6899902034917157068915),(1439,8154433776309922652310),(1440,9298212941231439749181),(1441,12885426223),(1442,12886327360),(1443,8892199937223676985390),(1445,136905037275306),(1446,8265123215508995563547),(1447,9150670557827942449320),(1448,11806461178467179749408),(1451,16108044462),(1452,262473513392659557448776220682),(1453,128657894260832),(1454,1135030266030686301),(1455,12953493680),(1457,7969961829224621981831),(1459,118208171557017),(1460,8080646800016091431062),(1463,37783211921949166198521888),(1464,27808651527870649867649046),(1465,2332704912893443004169322554933270),(1466,3039543),(1467,87421711728787),(1468,65289669010057027776749704),(1469,9298010295746184970396),(1470,7651246166),(1471,102816753819802),(1474,129206173704365),(1476,121510666264731),(1477,1085497268072161425),(1478,13872496542762679066649),(1479,9298275992726473170974),(1483,1085494517279621265),(1485,55616786497414924738887814),(1486,8053899350),(1487,9150639008432972570679),(1488,56826413437437135541125235),(1492,1053944579131490442),(1493,1441255788969918496),(1494,8855279415932480438384),(1495,1116976274834137143),(1498,8053768270),(1499,14429708312),(1502,9298239943588489093232),(1503,309521584070553912365539541018),(1504,129207784136843),(1506,8892393616199057277072),(1507,792356587177400500631468638240),(1508,1139543212648317098),(1509,11585343440663337033754),(1510,129205167063215),(1511,4543650976844674457477683794411550),(1512,1139544862318485724),(1513,7084369466306188484638),(1515,1116999922856960055),(1517,4746470122329664754961400484814880),(1518,10671595659),(1519,106114483200145),(1521,626472622134709627167352127603),(1522,8117414168678488031385),(1523,309519768837001462063827255318),(1525,990912328639144083),(1526,139104060407989),(1527,12685009069),(1530,1053944579131490459),(1531,11585073225236054728730),(1533,127005338443921),(1535,1040455772024938535),(1536,1085495618804785327),(1538,14698438810),(1539,123708548259985),(1541,1135043453391888462),(1542,1139544860908855483),(1543,1396207697464320022),(1547,6936818031167041331340),(1548,96768768565387),(1553,7084401006900703273116),(1556,13872496542762007986201),(1557,129204361674891),(1558,5132063720829219372387287820574835),(1559,62871522186868501603516555),(1560,66801195268999683409158331),(1563,14698143883),(1564,14429708423),(1565,15101264077),(1566,1117016417008984216),(1567,10671579283),(1568,1302675),(1569,12953518253),(1570,15101296841),(1571,1139543209829310579),(1574,1139544861244612796),(1577,3579078226246335963158),(1581,123709823754385),(1583,12953444525),(1584,11806479192865420607517),(1585,120407194804371),(1588,9335169526510873321587),(1589,626468390340871114055342456947),(1591,132502963167313),(1592,132505110650929),(1593,113647919311233919278841905),(1594,134702725243050),(1595,26599578080272879938953242),(1597,711654513233231905),(1598,4612208486017445355549),(1600,1139539913509396685),(1602,14698143901),(1604,6936818046562150465651),(1605,16926990841650492131721238),(1606,1558296054712623130),(1607,12987052816778052313120),(1608,1103481976277581939),(1609,76473450416684750496833712),(1610,139101174431901),(1611,106115422945437),(1612,8892199922378860535948),(1613,4612122915974116999197),(1614,1008911880251097121),(1617,10551929453568162258970),(1618,11806479192865622130720),(1619,1878069771875745852),(1620,11806479192865622065184),(1621,623987975609736540446910677151),(1622,842269348190101534),(1624,1139544860908806325),(1625,63145348291007673556275872826944610333),(1626,6862891440529069260833),(1628,11437373169657520209951),(1629,777502511240898437642916806682),(1630,3579060207452397232153),(1631,12282224793),(1634,710635919714376543991970873366),(1635,15101239504),(1636,986394433817034909),(1641,1585381974309797920),(1642,4543789635498434097596882393235481),(1643,596758433233301074223644999712),(1647,129207784521837),(1649,86446239720557494717898774),(1651,309521584070549411513952870417),(1652,74960522092585459152912536),(1653,12618009843415447429145),(1654,132504104689837),(1655,10670530583),(1661,277330306866150144393750085666),(1662,114852565094406981989965883),(1663,12282224775),(1665,132502896590993),(1667,438260093752707001742983929873),(1671,1139543212648267957),(1676,1121523865061097589),(1680,1139531116342124698),(1683,7969817698090674757768),(1685,120407194837142),(1686,121510666264714),(1687,1585320401054588960),(1688,80273610948715),(1691,277331515939561726010775109666),(1694,1022573837773095336522956595222),(1695,132504104698001),(1697,106114214731921),(1698,97024930938033243708383254),(1704,12987052816778589241376),(1705,1116998272919207993),(1706,1670883296013762582),(1708,12618090910408166268950),(1709,12618090910408166268998),(1710,309521584070535900715876286496),(1711,106115490029721),(1712,104576326557677776622018591),(1716,7121240444704224657556),(1717,134703127953589),(1719,15436562490),(1720,76473450412170705508991157),(1722,9150593986729276547159),(1723,15704965174),(1725,12214255663),(1726,16913350780),(1728,4612122915974116933661),(1729,1085473624812920889),(1731,8892204438073652748433),(1732,106114617491601),(1733,14020088505352482938909),(1734,8633787881006215995425),(1735,1966314),(1737,100066161770543),(1739,11806479223652350337056),(1743,986403780672577695),(1744,102816485294234),(1745,819734302320672799),(1746,128658296979510),(1747,15436529718),(1748,106115020071065),(1749,9298167939323516395550),(1754,7121253956603625144465),(1755,6973684495517471637640),(1756,132502896558225),(1758,12483174458),(1759,16107651130),(1761,9335115471219240378523),(1764,8117553800061971415155),(1767,1008893188419747873),(1772,106114013339694),(1774,19647258443765338347929626),(1775,16644964472),(1780,132504104591530),(1781,873794544776331398),(1782,87421711728779),(1789,11437499272096421175334),(1794,67706967156870089911959585),(1796,10604380207),(1797,12617969311018801094687),(1798,9335169526511208620205),(1799,102815008792726),(1800,837756402579128347),(1801,8855274911783164182555),(1802,16107962464),(1804,131953609793590),(1806,11678236816),(1807,105563719991343),(1811,837768498281513018),(1813,851283145722814619),(1814,1085468127255675049),(1815,106115221528721),(1817,810742502202261534),(1818,864790096045736000),(1820,37783396492986989851140125),(1821,299616249518986732075724759071),(1823,986399381686542483),(1824,1008893188151312417),(1825,102816753819818),(1826,101716571013289),(1828,7969898747490334834823),(1830,1053963273782313164),(1832,1139539913509036205),(1833,101716638163113),(1834,12416573609),(1835,8264857502583775559738),(1837,1139543212648366256),(1838,118208171581587),(1840,118210050646163),(1841,1053962723422060682),(1842,4543737650481146651058823999266847),(1846,9150233644883486842959),(1848,9298172442927037055132),(1852,131954280882240),(1854,127005338452103),(1855,132502560841774),(1856,8670987648018593210506),(1860,1135028616763613340),(1861,1135030815786868892),(1863,127005405601927),(1865,96768768532615),(1868,8634085138376321482785),(1869,1085496717980590253),(1870,1058466873409249419),(1871,10603585566),(1872,1116998272918601785),(1873,12987016787981905813536),(1875,7969898747490334834833),(1876,1121528814205984944),(1877,103915661418669),(1879,1139541013624504350),(1880,15503638614),(1884,1139544862318485692),(1885,9150422813659485626426),(1887,74959009283906837427200087),(1888,9298280541963685331113),(1889,1117015863091470423),(1890,309521584070549423609117614102),(1892,131955691233424),(1894,1117015867252736089),(1895,963853889651286094),(1896,8634085150470546735193),(1899,941344690761965702),(1900,129205569708205),(1901,7121294485151041167390),(1902,129204428857483),(1903,132506252288153),(1905,9187347845151808798750),(1907,34760233285634986286137366),(1910,896308694488260742),(1915,7969822201690302128264),(1918,9298167906338033598497),(1920,76473450479738993235148974),(1921,702640713217220636),(1922,8892375590254467743915),(1923,1067464724600717487),(1924,106115221545105),(1925,132504104607790),(1926,15705047104),(1927,878288799226003489),(1929,100615985537171),(1932,12618009843414642122777),(1934,1085481871016698001),(1935,76473450479738993033724076),(1936,1860034480363323414),(1938,114852565094406981922807837),(1941,1116991675178483832),(1944,132506654728361),(1945,1085496715766096047),(1946,132503701938349),(1950,1139543211641249949),(1953,124806650757288),(1957,9150566931049000927325),(1962,103367622207080622914215958),(1964,9298240006267967250602),(1965,8265123235304366096417),(1967,1040437628540108969),(1969,1035914781552861214),(1970,1013428676367556761),(1971,11437499272096421175318),(1972,8375664084311025746090),(1973,1139513522210095258),(1975,1053941280395296874),(1977,98967590600782),(1978,15705358383),(1981,128658297012282),(1986,9150404801458388541468),(1989,113643639274792352479641625),(1990,963853886832238615),(1991,864778000343892001),(1992,864778000343957537),(1993,1008905284121591904),(1996,66498447197157976588845200),(1997,15704997946),(1999,15704719384),(2000,16644915320),(2001,15705309280),(2006,1035926881885814886),(2007,1916975),(2011,87421510426759),(2012,864770298594459679),(2014,777516413555760094553181634604),(2015,15033172015),(2017,7932964730244871307328),(2018,10671562899),(2019,842260551895662620),(2020,106115489980561),(2021,106115489964177),(2024,11812552750),(2025,11409891374),(2027,9335137998015013806255),(2028,8265006138415116664865),(2032,981886983951990811),(2033,9150449851754554531870),(2035,8634085138375918829601),(2036,10847144909444330348550),(2039,9150666030035837517881),(2041,87421711753363),(2043,1008921229187932304),(2044,136355548954703),(2045,1085497817961980074),(2046,96718677800160054364004384),(2047,7932928700348475007112),(2049,1135026959375114318),(2051,11677196305),(2053,1116958684795772945),(2056,871585959133831136440144814112),(2057,1085496717511073962),(2058,972877035583225992),(2062,1121528812326477993),(2063,136347495292959),(2065,131951059656720),(2067,127005405601961),(2069,10884029392041627942946),(2070,123154966773791),(2071,9335137998015349260457),(2073,11812519982),(2075,1425511),(2076,1425515),(2077,26296202859679909463449626),(2078,128655074705455),(2079,284755528844466903997535723542),(2084,702645109988270111),(2085,11677589535),(2087,102815948292142),(2088,1121528813870096557),(2091,1917123),(2093,12987052816778924843040),(2095,131957100298294),(2096,1425521),(2098,104576695600647841765384221),(2099,284752505349182113926925770781),(2100,1884207),(2101,1917102),(2102,1966127),(2103,1966254),(2105,15705260122),(2110,1139543212647907409),(2113,131951999451183),(2114,1062978719373934731),(2115,9335137998015349203089),(2118,9664061471),(2119,12482723887),(2121,596758430023418982762189094944),(2122,981870485908709403),(2123,1085494516071653521),(2124,8043744286519219970071),(2125,936861432972189832),(2127,981886983952621703),(2128,8043618185727237677083),(2130,702640713217089569),(2131,100615985512601),(2132,113643491624268673533354039),(2133,995412625906122888),(2135,1116992768381034553),(2137,37783396411919996394274845),(2139,1012665177679264895597375979554),(2140,810742502202245148),(2142,1008911880116879393),(2143,111829881506892948957519927),(2144,9298244509318241558704),(2145,9298212975316300472413),(2146,15436611648),(2148,6862891410292029530143),(2150,9298244509318174343337),(2151,8633945489401927565418),(2152,1139535513248047272),(2154,139101174407321),(2155,10551974491763392094230),(2157,1134993977180651599),(2158,1080990364205138054),(2159,557138306461838821665126088838),(2160,1080944184179867695),(2161,106115422855313),(2162,131956428505135),(2168,9335137998015349399721),(2169,9150566947541339070491),(2170,9150422813660022513722),(2171,864776895597092923),(2172,878307490922766367),(2175,139101174341777),(2176,9298275989428407902297),(2177,9298275991627162722397),(2178,1134992874514653262),(2179,869293696008462448),(2180,136902151053457),(2181,123709555286161),(2187,1085494517749522601),(2188,1400667868462891030),(2189,8043649714780571410522),(2190,284753715345052498618726211606),(2191,824254950284402785),(2193,136349106503711),(2194,139102986379445),(2195,16107913306),(2196,1499183),(2197,131951596527640),(2199,6494010602255776055430),(2201,138554572243023),(2203,9335169500119573962904),(2204,16913399932),(2208,11585046203638290464813),(2209,5608458783280471924752),(2210,9150598488137800417432),(2211,132503030800430),(2212,8043618171438351753274),(2213,1085473625619013777),(2214,1597487),(2215,8043492068451037167649),(2217,8855148809893817745441),(2224,8486484144393913065499),(2225,139103322202320),(2226,106114751733806),(2227,1966310),(2228,1966263),(2229,126453501706271),(2230,8486466127797655748697),(2233,138554170458236),(2235,15436873824),(2236,16913318012),(2237,106114617516185),(2238,126453501517855),(2239,1022423230030520473),(2240,9335137998015349252265),(2241,1035907085978165279),(2242,8486484127351483146333),(2247,1884334),(2249,9150666047630171045977),(2250,9150593984536695742522),(2251,837748700830187551),(2252,102264245534751),(2253,864777999538044961),(2255,111612242813067),(2256,1085494517279613073),(2260,9298240006267967332527),(2263,1008911879848984609),(2265,7969961800084342595720),(2266,12483747926),(2267,1139543212648112304),(2270,131956428505167),(2271,8486367051903113371681),(2272,7084401006900166336668),(2273,58034269170230913495998497),(2274,8043428983966091452445),(2277,67706967188404633487999009),(2278,626472622171607642005485142204),(2282,16107405340),(2284,856730677555863145197710762062),(2285,129207046324394),(2286,1053941280395296847),(2287,8892168412026620747834),(2289,123709488234649),(2290,1117024664621220015),(2291,1022419930287661190),(2292,7158178969948368552070),(2293,72846082639478968474411041),(2294,8855446047466539458593),(2298,1585320401323024416),(2299,3579082731498452025370),(2300,8486340029207381065789),(2301,986395533261389980),(2303,1085491219214647472),(2307,132502292406318),(2309,8855274888140710928435),(2310,11409866798),(2312,139103322177693),(2313,11437499272096353927190),(2315,58034306113265254154682432),(2316,15839289450),(2318,16711704662),(2319,128658297323616),(2323,8855301933380123099169),(2324,916113412467674390415538610231),(2326,8855446048562896822305),(2327,309512515282083774287235506198),(2328,58034195383254618657267743),(2330,10469859356),(2331,74051171000361621890990112),(2332,10469908508),(2333,9150301219222755262584),(2334,13023964301730452537376),(2335,58337533795945429102469178),(2337,8892384591956231446653),(2339,614091105937131996633853861981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0444d81dd1095 0x65c0618a99006a 0x30c0f188588187 0x97c0ee91d484bf) (w 0x52061c1970186 0x29d45ee8a6f1fe6 0x130c6aa4197843a 0x97e2ec85df217e)) (q (w 0x30c04d8197138d 0x29bc90b41978b7e 0x87453a8bdd0533 0x3f45ee88e2862f) (w 0x65c0f383170206 0x30c4e38a75043a 0x2c2a0cbc09b0b7e 0xd020f3c9750d5a))) (q (q (w 0x24ec4ac84ab11f2 0x954133822511e6 0x36e46428deb1326 0x1a0401a8a9d1a06) (w 0x18cc3f388eb03d2 0x2f7444d41e98bee 0x3c6c380350d02 0x29bc4e38fc503d2)) (q (w 0x26c4e381e703be 0x42f20f4c1970b7e 0xf3a112d1ed0ce6 0x3f141128a6f17ba) (w 0x271c0cb81e703d2 0x23320f3c5bf0136 0x1b6c8f241e988be 0x126412f42258c2e)))) (q (q (q (w 0x3b748e1425f81ea 0x65c33981e905ae 0x16fc64e8681006a 0x7a416b8e8f03ce) (w 0x32743408673006a 0xc5e0f385bf032e 0xd064aa81d31171 0xd6e46981d31315)) (q (w 0x265a052cf310149 0x26c455f9229180a 0xe7c4d286db1192 0xe1433c83cf0282) (w 0x1e0c3c6880d0716 0x22f21b1c8eb05ea 0xcfc07180f5037a 0x95410a82ad06c6))) (q (q (w 0x191a1b1c1f505ea 0x185c5d482b30d1e 0x101c2028411044a 0x12ac0fa81f906c6) (w 0x89619988df11b6 0x2aba139c40d04e5 0x9cc11283638dce 0x8960fa840703f2)) (q (w 0x7d411286e91275 0x9ce34088ea844b 0x2a4c11486310c2d 0xc143f5422984ce) (w 0x82436d822906d3 0x104420284070dd2 0x8a611281f903ea 0xfee2b987ff1945))))) (q (q (q (q (w 0x267428b81a11d7d 0x94c07a841b17c6 0x47c30c862704a2 0x88401786170f2a) (w 0x10140fc829d0eca 0x2a7c4d888db0826 0xbe10984150dae 0xd42798a9321c1)) (q (w 0x2f5c2618a85005e 0x12ac4988a9f0dae 0x101c20a81f90dce 0x236c0fa88f3044a) (w 0xbe36d82290dd2 0x26c40a080f907f5 0x30145668931153e 0x1e5447b86e70db6))) (q (q (w 0x10240178d9f0f72 0x236c11281f5080e 0x29841b4402f8dd2 0x1d6441687090ca2) (w 0x2a7c4d88ca30d76 0x3e637386db0956 0x7042a08d5f10e1 0x15cc3f380f921f2)) (q (w 0x2b340a0838f02de 0x2afc37488db180a 0x8946cf8795005e 0x3e60fa84070812) (w 0x1f9c0a0859d0789 0x314c03287c510e2 0x130c07a851f04da 0x1b6c2558a9f1362)))) (q (q (q (w 0x7d447b85790dce 0x23cc37488db044a 0x6b40178abf01f2 0x51c2ce87e68343) (w 0x30c43ee42218282 0x19428b85d11ce2 0x89420984150442 0x130c136887101ea)) (q (w 0x2a7c36d89b111e6 0x236c0178abf0dce 0x26a2110c1f50dd2 0x73c3e88849096e) (w 0x1aec2618b711652 0x12b433c84708453 0x4e2128c415096e 0xe5c5d0830d0642))) (q (q (w 0x21240e78b6f073e 0x1754114814104a2 0x29946ac42298d76 0x238c5eb82290a2e) (w 0x1aec13688710442 0x47c4d884c301ea 0x7d437386db153e 0x23cc0178abf044a)) (q (w 0x236c0d081ad01f2 0x325c5eb411f8dd2 0x1f0440c86f70692 0x1aec2e885171ab2) (w 0x1b6c54f89b101ea 0x15cc2c087e70dce 0xbc55f81a1023e 0x89425580f911e6)))))) (q (q (q (q (q (w 0x47e37488db03ea 0x6862c08fc70375 0x18e43848cdf1349 0x3562110c407105a) (w 0x68411087c3102e 0x26c435d81f90a2e 0x1b9c54f84c30db6 0x1bd45ff833c8343)) (q (w 0x38c40d878317ae 0x58c70782210b3a 0x6842e88e710ae6 0x1aec20a840503f2) (w 0x1b6c4d8826d10e2 0x1b9c54f88f30986 0x263a0d0c8db157e 0x26c40d088f70652))) (q (q (w 0x23cc37386db153e 0x12ac08f88bd157e 0x1ba411281f501f2 0x263c0fa402f805e) (w 0xbe01787cb0cfa 0x47ea07cc2e71809 0x421208fcacd0b4a 0x26c52941a184d2)) (q (w 0x22044fd8359177a 0x2772110c94d145e 0x2714110896b0922 0x1bda110c6ef0242) (w 0x302c4ad8229920e 0xd6437782210ce6 0x19cc4c6422181d2 0x482c4a642519816)))) (q (q (q (w 0x9a6009802e84a7 0x1a9a173ceaf166d 0x39464543218bf6 0x45e433e91848653) (w 0xd641944369a006 0xf165e58a7a8653 0xca21fdc79707d9 0xda48fb432985ea)) (q (w 0x2a0c8b389e7049a 0x2a1c5a844058cfa 0xd5c2ba440d97ee 0x285c5518089191e) (w 0xce2208c579121e 0xfcc1578349042a 0x2fdc1c5839f04aa 0xabe17a87870f22))) (q (q (w 0x47d219ccbcd0069 0x33ec37a43f39546 0xfcc3ce882307da 0x15e468789708827) (w 0x19546b844158ae6 0x1c9c07d442f87a6 0x3ee0448a430116 0xb2616482c714e9)) (q (w 0x10d608580392029 0x1a7a221d0c91171 0x26c270444797de 0x117e8929136889b) (w 0x3e8a238c44d06f9 0x4392256c2d31dba 0x16c489744eb85ca 0x184256803509d6))))) (q (q (q (q (w 0x7544288c390376 0x113427084711142 0x25720c2c44d030a 0x9ca238c7350e02) (w 0x397413944ad963e 0x12b661c84ad100e 0x12b461c8e6104e5 0x30bc25b906c895b)) (q (w 0x6ec23880611d16 0x12b40078bdd186e 0x75444d44ad830a 0x58434084eb9096) (w 0x13ce0dd84ad09c2 0x39743408c3911d5 0x22a2275c68109d6 0x13aa2a0c85903aa))) (q (q (w 0x12b625684e109e6 0x13ae280921d1361 0x101c37391db029d 0x4c004802f09e7) (w 0x192c8ee4577801e 0xbc47582050402 0x121c23f8c3903f2 0x397429b85b710ca)) (q (w 0xf3a23fcaeb17ba 0x17542d485db1872 0x39745ee847f0ba2 0x48e40ea81e288ff) (w 0x1b741c082d50a82 0x15dc23f86e3008a 0x138425680350b1a 0x6f2022c1850ba2)))) (q (q (q (w 0x2dea022c0450a22 0xb4c28c84711d56 0x15dc0228f091f92 0x61425680350b1a) (w 0xb4c36e8380808b 0x394c85c41858a32 0x61465690e30382 0xc94169804509c2)) (q (w 0x11c428c8f091f92 0x1bbc722837e830b 0x3c00984eb005e 0x3f2419281850012) (w 0x21220c2c7fb1e12 0xafa192c8bd0392 0x408a0e8c1d1059a 0x212c0e883f705aa))) (q (q (w 0x61463d84e10392 0x24941fb41d1808a 0x2c141ed85f4890f 0x7442438edb059a) (w 0x13840c28c7b064a 0x409c4fb4185808a 0x1dfc31041d18ce2 0x7442fc85dd088a)) (q (w 0x206435386f50dee 0x3d9c3c18acf101a 0x280437186bb05ea 0x44244ff913706b2) (w 0x18cc27082090462 0x3e8c1698bcd12c2 0x20bc674859283a3 0x3940e88e150ff6))))))) (q (q (q (q (q (q (w 0x39041b788c505a6 0x13843fd806d030a 0x3efa0c2c045089a 0x7460c28035089a) (w 0xd40e8914d0a31 0x61483041d1830a 0x16dc0598c5a8413 0x2ca192c8bd0a6e)) (q (w 0xc9619285d12216 0x1d1a226c95d0ba1 0x454c17284b7091a 0x70444c844d0412) (w 0x13840e8836f064a 0x61401a8e09008a 0x45c1854045808a 0x19bc59689a8830b))) (q (q (w 0x476c7b289a50426 0x4c203802f1b52 0x14ec0c28009001e 0x30ec74484ba830b) (w 0x14ec2e8804f0baa 0x78a027c045030a 0x475458281c18386 0x614787804f0802)) (q (w 0xc5486f404f808a 0x16ac46040038006 0x42c28941d18872 0x1d8400181d10a72) (w 0x30ec7b286e70c5e 0x13bc36e8edf0166 0x3c3c02785db09f6 0x14ec2e885d5030a)))) (q (q (q (w 0x420a001c6e3008a 0x12dc185404f8cea 0x114001853b0baa 0x61613e8d368007) (w 0xb948838f591201 0x1a7c81b41d18dfe 0x7465ef83d103a2 0x440e88d3f21b9)) (q (w 0x350c2b78fad000e 0x1b9c6d485e317be 0x71c7c941d1808a 0x27e20f1d0b91c66) (w 0x19d433780350f6e 0x2bbc7e581e28413 0x84e0e88003008a 0xbd43c982fd1069))) (q (q (w 0x3bf4221858b0612 0x78c46890ff21c6 0xd241b9837707de 0xe7c02287fb00da) (w 0x222400188c50426 0x38ca109ce2f03a2 0x84e02282131a86 0x7440f18d430089)) (q (w 0x36344fc42fd8006 0x3e8c0e392348613 0x1b9c8bb43098612 0x71c4f6889a8617) (w 0xc10983090616 0x4752184c2fd03a2 0xc2410981d1038e 0x84c10489fa8427))))) (q (q (q (q (w 0x82600182fd0612 0x114104836d0b25 0x23340e388a88427 0x8265af820885fb) (w 0x84c33a82fd13f5 0xb4c01a800303a2 0x1b1435341d18412 0x7447024209842e)) (q (w 0x22f2109c0450006 0x2400780130a1a 0x14e401e8006842f 0x1c427c403d8216) (w 0x7446e780450202 0x399476d40718006 0xbf66e783cd06e6 0xf484f82930421))) (q (q (w 0x4d412583f08613 0x3bb42d5430b86e6 0xc2c0088079090a 0xc2403884f90192) (w 0x1140d381ab00c2 0x84c00181d11b9e 0xc260cb8fbe8193 0x2184185c3730b4d)) (q (w 0xc0e88dcf0192 0xc542d34325808a 0xf419284f909ba 0x7446e780c9079a) (w 0xc9602282130006 0x1c419282fd0269 0x11406483cd007a 0x84c00181d11b9e)))) (q (q (q (w 0x5b40b484f88193 0x169c09a416d9b9e 0xf403882fd1736 0x7446e78045079a) (w 0x912192c2130006 0x4dc01f802b16d2 0x42c01e80790846 0xc940d381ab02da)) (q (w 0x85c6e780450192 0xae109800303a2 0x1e629f810b1c91 0xfdc27c8d690629) (w 0xbf4228851509aa 0x1c40b687a1026e 0x18d42d1853f00f2 0x74410b8dcf008a))) (q (q (w 0x32601582130006 0x23b426d829b08c5 0x2cfc28a81a30dc6 0x14fc2da845107a2) (w 0x1220b6c4170832 0x373c022816d0616 0xac109800303a2 0xfda015c0710192)) (q (w 0x1c4015813505fa 0x11400181d10426 0xb6c1218f928093 0xb24830416d9b9e) (w 0x1240b68f9313f6 0x1c4015813506e6 0xc0e88213008a 0x20a015c1d10186)))))) (q (q (q (q (q (w 0x68c01a909f0cea 0x324149865b05b6 0x373c109803d079a 0x114015800303a2) (w 0xac01e83cd07ee 0x7440228dcf0426 0xb840b6402b8006 0x1c00684f8807b)) (q (w 0xac06a8c430093 0xc0e88dcf0426 0xc2401a4071808a 0x11400181d122f6) (w 0x744061407180e2 0x231457590068107 0xdcc024808310a2 0x7446e7821301aa))) (q (q (w 0x11401580710006 0x2252001c045153a 0xae490884703aa 0x914003843116f1) (w 0x116004807500e6 0xc56285d514e9 0xec38a40719872 0x1c43d488970bae)) (q (w 0xee61c80090006 0x1c661c80030841 0x175c38a819f00f1 0x37c02240798012) (w 0xe421a813d026e 0x1c4085807914ea 0xee61c80030076 0xc01d85d50851)))) (q (q (q (w 0x46fc4fb403b9872 0x1c61a08960808b 0x10a453a80392135 0x24001853b0846) (w 0x225a01dc03b1872 0x1ea403ccf910a32 0x30e400480030076 0x14ec38a85d08077)) (q (w 0xc44b8a751f1e 0xec22b8c390012 0x1ea428c8f908107 0x2400180830072) (w 0xc03c40399872 0x2d8a041cc390012 0x17442cd871509ae 0x4dc004800501be))) (q (q (w 0xe4041853b0216 0x32407085d08193 0x42c29d9015026e 0x20e01c80050106) (w 0x87c01a922d122d 0x1bac36e837b0492 0x37c333813d086a 0x1ea401c810b026e)) (q (w 0x30e40418a750852 0xe601d80090006 0x3274064c67300b5 0x29d401c85350cce) (w 0x30e401d80830f52 0x280201cc0030012 0x26c7df403b86b6 0xc54e81148107))))) (q (q (q (q (w 0x3f0a085c37d01c3 0x6f40018107135e 0x3860708bdd0216 0x27404f824b0095) (w 0xc01584e08097 0x7845db409d953a 0xc083c8e3002a 0x2745ee8e5d0072)) (q (w 0x1a0473f83ce813b 0x444085c8eb005e 0x274088c1bd0072 0x1b9c0318b02826f) (w 0x41bc58b81bd0376 0x38404e84b7026e 0x16dc037804a80c7 0xe48f185d50a6e))) (q (q (w 0x27409b8063001e 0x3c28c404b81c2 0x2c1433989aa80c7 0x18c370806f939a) (w 0x18e25b804b0006 0x28e204ec4d30fc5 0x1b4371809d0dce 0xe425b80630dd6)) (q (w 0x46cc1278ed680c7 0x27629d80390202 0x1e5400a81cf11c5 0x3863399226802b) (w 0x27400a800f022e 0x466c44b8f8f0072 0x18e001804b00c6 0x327433e86e70089)))) (q (q (q (w 0x18e001804b00c6 0x1e209bc3171e19 0xc3d4816d9256 0x18c8f1419f8096) (w 0x19f40224063833e 0xc031819f993a 0xd2025c6e70096 0x92409e406385ae)) (q (w 0xf3a051c0410146 0x68a05ec673017a 0xe6209ec0dd077e 0x305c1e3816b04c2) (w 0x12c01c80730786 0xc53a84290f52 0x73e17189d08357 0x73c0e8c0cb1939))) (q (q (w 0x24cc21186eb061a 0x1040b5800b0dc6 0x29d43d481ab001a 0x75600184290096) (w 0xc34214816b03a1 0x1040e7800b0dc6 0x29d40d5800d0f52 0x73e02580030852)) (q (w 0x73c086c10d06d5 0x1ea453a81ab001a 0x92425341cf8006 0x29d43d48041027e) (w 0x112c2a580a2827f 0x73c09f80df048a 0x29d40d5800d03aa 0x1ea4214816b027a)))))))) (q (q (q (q (q (q (q (w 0x28e00189330096 0x327405180bf0195 0x73c09f80df048a 0x29d40ea810d061a) (w 0x3400586e31266 0x1ea4214816b027a 0x28e0d5804b0006 0x1047ff82490621)) (q (w 0x35409e81a50022 0x28c1e381670202 0x10a43d4804b0072 0x6ac001893314ea) (w 0x4418084ce8147 0x3547538041048a 0x108c24281670202 0x28c0358075078e))) (q (q (w 0x10a453a89330356 0x12c01c80030f52 0x14ec04b85d480d7 0xbc64486e2812f) (w 0x25c2428d271dee 0x1ac29d803900ea 0x81203ac04b077e 0x1d460b802f09e6)) (q (w 0x1d60258039077e 0x2cfa04bd0f91179 0x1b9c5bf85d10872 0x4e4021804b0072) (w 0x81408080d7202a 0xe40018075012e 0x48c203ac06b0a76 0xbc18688210336)))) (q (q (q (w 0x40410c86628147 0xdec05980a30026 0x1b7460385d10baa 0xe400186eb0dc6) (w 0x1d4035853b0096 0x4048558662817f 0x175405980a30026 0xc3718c070ba2)) (q (w 0x10403a804b0072 0x1ac29d80bf021a 0x5404e85d48083 0xc29d80411f1e) (w 0xc0b6806b0072 0x48403c401580d6 0xc00a800f00d6 0x1048f184e08083))) (q (q (w 0x3244bb404180d6 0xc0358041096e 0x22ec7dc919a8083 0x1ba020c0030082) (w 0x104420853b23d6 0x1ac00a800f0006 0x1bac59e8e1c8083 0x1b8c020816b0a32)) (q (w 0x54007806b0096 0x1060258af9002b 0x12c00a8e61020d 0x52001c0390006) (w 0xe02080030222 0x30e472e8bdd0215 0x3f45ee87ea802b 0x57c3f54039836a))))) (q (q (q (q (w 0x229c537803902c2 0x260c74c8fe703be 0x350c7b740398b7e 0x10601c83c9079a) (w 0x12e16982e516ad 0xfc2035c6731385 0x12e01c80410096 0x12c1b68bdf1edd)) (q (w 0x10601c804115de 0x65c020809b10fd 0x32640358a248083 0x36340dd81bd00c2) (w 0x21fc0ee88570072 0xe602088a703b2 0x29bc01c8fc50fd5 0x229c6c681d910fe))) (q (q (w 0x18dc1c440398082 0xfdc5f78f6e8083 0xd454c82d506da 0x12e6c788b31f5e) (w 0x2d2030c6e7029d 0x382c2e5843d0042 0x40ec02a80f5139e 0x32e43c38aa30f8e)) (q (w 0x10f42e5405585ea 0x161c4ca83e50a12 0x1be35d87d680d7 0x1d629586dd1451) (w 0x12c43f85bf1da2 0x30648cf857080f3 0x289450d82d50956 0x270c00586730cfa)))) (q (q (q (w 0x2a8c4b9409d80c2 0xa3c0968b188147 0x1f3c15882710516 0x246453985511d82) (w 0x232a059c09d0db6 0x5040b989690652 0x25a205fc56b17d6 0x28ac60687891ece)) (q (w 0x33ac13686b90f92 0x21fc074835911ce 0x3263fd894b0096 0x232c433858b114d) (w 0x1740bc816f1456 0x5043f5822717ea 0x32425e856b017e 0xd6404e80390b7e))) (q (q (w 0x179403089d701d2 0x1e40598a290956 0x1fec4a5804b10fe 0x171c3ec87d6813b) (w 0xe4255809d0ae6 0x2cc514835900f2 0x21fc03089d701d2 0x3cc3fd894b0096)) (q (w 0x8fc249897280f3 0x171c3c088fc813b 0x244c1598473042a 0x1e43398a2505aa) (w 0x252c025887f13ae 0x2f6a03cc0390ff6 0x126c32889691226 0x433c2328ea92486)))))) (q (q (q (q (q (w 0x289416a80791452 0xe433e86731436 0x21fa030c0611386 0x1840258ed100ea) (w 0x2d42025d06b0b7e 0x1ae43cf871b073e 0x1862e58a530fca 0x1e5c40c8c73178d)) (q (w 0x1d6377804b0072 0x8c41688b070069 0x8dc2ff862080f3 0x3dbc65889691bf6) (w 0x21c3fc869d00f2 0x126c23b8a2b0e5e 0x1ae435d86190882 0x1bdc37c86bd0b96))) (q (q (w 0x1e745678a471546 0x15cc50387970f36 0x260c01c868d144a 0x334c03a40798096) (w 0xe43c38acf1546 0x1a74312814e80eb 0x26940308d710936 0x260c01c868d144a)) (q (w 0x15b2059c2b70096 0x126c66b866b0906 0x277c35d816f14a6 0x2cc51590c31682) (w 0x1a345128573041a 0x2f1c4c18b51073e 0xe4377833300f2 0xbb41cd40b38096)))) (q (q (q (w 0x335c33f820914c6 0x206424d8035106e 0x5bc37b8a531e6a 0x2d044ef86bb075e) (w 0x3dbc0438a2b2186 0x9fc1cf8a0711fe 0x1bbc03c8bc716a2 0xe43468a2500ea)) (q (w 0x2cc199804b1306 0x21d412386cc80eb 0xccc5e382b70d3a 0x2ce02580390dde) (w 0x294c35d80611455 0x15cc03a80b30936 0xe403c868d144a 0xd2030c04b1306))) (q (q (w 0x12544e9407584b6 0x27242618159083e 0x3cc401a407993de 0x2fe6ac89ee8167) (w 0x62064c3a71ab9 0x5642f4854911ba 0x40fc26f841b0aae 0x15200cc4c30f8a)) (q (w 0x2a8c22a897308ee 0x25044af8f670f0e 0x6600c88f113c6 0x185202ac93f1ab1) (w 0x32e62388c90796 0x3d9c24880a30f0d 0x12644ea40a393aa 0x3ce91e836481af))))) (q (q (q (q (w 0xcf42e3801b13c9 0x1d3c3c487db024e 0x32f43e487c102aa 0xd200dcf1918ee) (w 0x21ec01a41019e66 0x290451f8980820f 0x183c01a410d806a 0x49e11f8d2e8223)) (q (w 0x1ccc56e89e90a0d 0x3b6401a412d948e 0x4f6394876c8273 0xf84236413f8436) (w 0x256a0b0cf6702bf 0x1cf20b6d195024e 0x5541f68d510126 0x1e6c3ef802102a6))) (q (q (w 0x3a8409689cf1916 0x3d409388e91392 0x2dc2049c2f5006e 0x4b405f4147828e) (w 0x2b7442d80bf95ba 0x69610789ea8337 0x1e2439b81611951 0x343c71941618f3e)) (q (w 0x101c017864e8357 0x3d490941b58026 0x46542478970839f 0x746557895f12b6) (w 0x23447f1868d1199 0x3d488e41d59176 0x2504832889083b3 0x3d40a341dd8132)))) (q (q (q (w 0x51e4a888ad1e96 0x1f4c0ee849915ad 0x1aec35288110f8e 0x22420eec4c3028e) (w 0x16048a4851b03b2 0x2aec59441df8afe 0x179c2ee87ef03be 0x51c0ee89ad065e)) (q (w 0x1e44b741478986 0x264448407981ea 0x7761d38e39081a 0x1220efc3a70f49) (w 0xa344b740498022 0x1ffc5344209926a 0x84e16b8504841b 0x272210bc0f504dd))) (q (q (w 0x49a10ccea320b6 0x40ac13a421b8a3e 0x1fe03f90c4847f 0x3d0a121cdb92245) (w 0x934123cf3d17da 0x2fda124d02f0cb2 0x26244a88a37074e 0x93e4da81168497)) (q (w 0x14648cb425b8c82 0x72c08b887684c3 0x25ec4cb81ad0a66 0x27fc23c91f684df) (w 0x1e7420a83f284e3 0x21c8c0894f1c4e 0x19e44b48681006a 0xecc294841284ff))))))) (q (q (q (q (q (q (w 0x15e45b7881d075e 0x1e8c13f89710d76 0x23744aa896f126a 0x9fe34285f712c2) (w 0x460404392471e55 0x27fc7d0895123ee 0x2242145c681006a 0x343c12390b9010e)) (q (w 0x19648fb85730af6 0x250c12f8362848f 0xd41269181048e 0xd5a123c1590d02) (w 0x18429485750112 0x47dc17a83551916 0x3e8c47f8a071aee 0x1860ac8679048e))) (q (q (w 0x460471a857317d9 0x3c3404391f70cb2 0xa2c030893712fa 0x9fc0ac8681006a) (w 0x8cc11f40618dd2 0x1e743c383ed1bf6 0x322c1d183a10822 0x254c17a8355081a)) (q (w 0x47dc2bc890f142e 0x103211fc1590d02 0x28044a18247874e 0x47da11fc159047e) (w 0x25f44c5825f8af2 0x5640308271047e 0x1862fb86e904fe 0x1b41dc84970abd)))) (q (q (q (w 0x1ff42618159212e 0xc06d89bf00e2 0x1a0401a81ad00c2 0x8fe2f9873880c3) (w 0x984557427198d2 0x256408b886b156e 0x224c8a48b3a84c3 0x9c44b886bb04c2)) (q (w 0x25544b78969126a 0x1ba4030867912b2 0x26c41388fa084c3 0x31a4530823e84ff) (w 0x45c43f423f8cb2 0x35dc5cf832907aa 0x19e413f823f134a 0x45c7a58c8c84ff))) (q (q (w 0x26443c888850fa6 0x26244a88a370496 0x3ea145c1591362 0x3c9426388350ebe) (w 0x254c448814703ba 0xd841aa809911b2 0x224207dc1590cf2 0xfa446c89530162)) (q (w 0x51e0ac832f081a 0x103464583a704b5 0x3ec0a3809905ea 0xa2c0ac86790d0a) (w 0x21b408b889481f7 0x24dc4c583290d16 0x9fc14580fb12ea 0x17dc374826102b2))))) (q (q (q (q (w 0x38ec46d40fb80c2 0x4c4ac89b1212e 0x47fc2b98009001e 0x26fc25b82d70ba6) (w 0x18407d800301b6 0x4e3408035035a 0x1864b0816d155d 0x254a009c0130955)) (q (w 0x426207dc94304be 0x1e5c5678f670dce 0x51e4a08355129e 0x269c3d589950b21) (w 0x103422284e5105a 0x2b4c5b7879901e2 0x3ff45f383a70586 0xd540a389f10d76))) (q (q (w 0x278c47886e91282 0x3d6a0a3c9ef12be 0x12aa0b6c1ad04de 0x25ec839816d028e) (w 0x3ff44e540138026 0x25dc4ad89c9127a 0x5b681d8362828f 0x3f8449e8ea105ea)) (q (w 0x77600981ad12b6 0x77212dc51f03b1 0x1bca0eec4ab0dd2 0xadc30c8ca91492) (w 0x97e35d869b0d2a 0x291c6548c710de5 0x1c2c41a88310f3e 0x1aec1d3825f0ca2)))) (q (q (q (w 0x327408b89aa84bf 0x9860d68345131e 0x5b2009c01303ba 0x5644a68fef04a6) (w 0x9be339801303bb 0x9fe49e820f06c5 0x36fc13789c51392 0x4c70a80130dd2)) (q (w 0x36fa137c013224e 0x19cc00986e903ba 0x2abc2d7836683bb 0x40ec87b88731396) (w 0xbd42068329048e 0x7744e4893d1d42 0x4c3748dbf02b2 0x776009912704de))) (q (q (w 0x77400981ad00b5 0x6b43398c9c80b7 0x272a137c05b03ba 0x466c3ba8c0b03be) (w 0x564339898f068a 0xc06d81ad1b7a 0x9bc374806d224e 0x16e0ee801300b6)) (q (w 0x40ec3ac86f1133d 0x2c2a0eec1d914d2 0x4e255801300b6 0x16e24e85870b91) (w 0x1cc78e859f0ccd 0x77e84b904a80e7 0x91440084f10cad 0x9be22488c9236e)))))) (q (q (q (q (q (w 0x1fe2145c5dd0669 0x253a146c62111de 0x16944488f03154e 0xe7c1d2871d0ae6) (w 0x6c419d428f8cb2 0x1bf417a8355081a 0xa6e07887288527 0xfac3cb8acf0525)) (q (w 0x1ba48169123051e 0x19645e282b72332 0xa6a149c0130892 0x1ca43b9429b82a6) (w 0xb6e07882c984b2 0x1db40ff8b7504e9 0x91c0d88be683ff 0x6b437e90db06aa))) (q (q (w 0x1ba48cc82932246 0x1a0c0aa829a8363 0x3a844e5824717ce 0x448c0d888e9127a) (w 0x1ba434286330bee 0x16420d8c2932332 0x1e642728445105a 0x6c684681b08527)) (q (w 0x343c8ef902f1c4d 0x196412b8b8b0b42 0x1eec145429b92b2 0x149c39787a70fde) (w 0x2a8c37b805b191e 0x1e742808837148e 0xfb403087970f36 0x258c00985550bee)))) (q (q (q (w 0x25bc35d896112b6 0x14a411d828c80c3 0x1aec6ae8b6f0586 0xb8e4ca85c8851b) (w 0x323c04484930e5a 0x2b443ef80eb01e2 0x8ec11986f5148e 0x258c0488685058a)) (q (w 0x25c41d983af11ba 0x1aec030828d0d02 0x1e8c4b0829b12e2 0x258c4ad896f126a) (w 0x1a1400986330bee 0x3caa030c1b10dd2 0x95c01a82fda302 0xc264e48951011a))) (q (q (w 0x396c30a86071ca1 0x23401a82d72302 0x504184840d127a 0x1c74278839f0ad6) (w 0x16841228bd11a1e 0x47c22486591716 0x22c3944309835a 0x12f435585dd0fde)) (q (w 0xc2e31985730ad6 0x139c13e849f10a5 0x2b243868a590b92 0x2a8c1c2805b0616) (w 0x54c3c58837105a 0x1e643ce814102aa 0x18cc65480510f2e 0x1c3a028c3a705ea))))) (q (q (q (q (w 0x203c41582830616 0xd2c3c7878b058a 0xbd4319823902be 0x54c0aa8141074e) (w 0x2f9c13b82da8617 0x5540a9830b1516 0xb6e02882f50c66 0x1efc2c185dd0991)) (q (w 0x3ac39685c90fe2 0x328c044808b0926 0x1d74551880f0366 0xb6c12587910f1e) (w 0x242c50986330aaa 0x2344a882f5146e 0x1ef414541b39392 0x23bc207851f0fde))) (q (q (w 0x16c64785830172 0x20b45238aa30f26 0x1e643cd879d106e 0x2e635d89450f2e) (w 0x22c24987ab05c5 0x1cdc5518389191e 0x9dc38588351066 0x329411c82c50506)) (q (w 0x1aec05c8d971952 0x251446c8953074e 0x2e631985550bee 0x1e5c5678cb906c5) (w 0xd5417a823987da 0x24442b98be48517 0x26d424980730b92 0x2064647857d2202)))) (q (q (q (w 0x37ec3c38acf1546 0xe8416282310466 0x1a142fb839f0746 0x285c48783550122) (w 0x1ce0a288af0282 0x8cc13b872903fd 0x29ec7b383850046 0x2d443cb8acf0f16)) (q (w 0x17dc0aa815300e6 0x243c1aa82f50c66 0x2241644073942e 0x37ec3c1878d1976) (w 0x3ac07882c50466 0x103464583a30742 0x243c50b828b00e6 0xbd404886850c66))) (q (q (w 0x1cb44ca407386aa 0x3c429485e90113 0x2dbc0aa815303da 0x2a2c5f38d5d0586) (w 0x1cc1d386bb048e 0x23405c82f506aa 0x24403083090366 0x4c34286e90362)) (q (w 0x161c05a40738bee 0x55407887250a52 0x2f9c41b8d5d16de 0x1e5c17a83a7048e) (w 0x24f47508c0b1396 0x1cc4de88e9028e 0x24434285f70366 0x1ba40d880610612))))))))) (q (q (q (q (q (q (q (q (w 0x51414940738026 0x3ff46ae82c316de 0x2bdc1d386bb048e 0x27cc4ff8a011286) (w 0x6c4030830900e6 0x18600985550dd2 0x41b47f440739b7e 0x1aac409878914f6)) (q (w 0x1ca43f8876d0bba 0x12f43f180170f56 0x384c69085a51d3a 0x6b40a0815502a6) (w 0x5e05389030c66 0x25347f7823902da 0x17dc7fc801304a6 0x1cc03086e90ce6))) (q (q (w 0x2724374827e8123 0x2460308091138a 0x28c402883a70519 0x240c505894d1fde) (w 0x17dc37486731ff2 0x24403980610026 0x1e643438ca6814f 0xe9c374814709d2)) (q (w 0x29c4e28c0b1396 0x385403980610122 0x2f9a030c4ab00c2 0x3d4096407381ea) (w 0x29e32c8b108123 0x24dc373821b155d 0x25dc4be89890dd2 0x4684891406180c2)))) (q (q (q (w 0x51420640b98e06 0x1e4c4b88953115e 0xadc1f58799105a 0x1664312832f0cd2) (w 0x15cc38185950b36 0x95c68782fc81d7 0x221408b88ac825b 0x4b451b8991111a)) (q (w 0x3d417a80350172 0x3e44b78951203e 0x3c8205ccaaf035a 0x1e5c291858f016a) (w 0x2dbc0a1808b0932 0x224c5a885591aba 0x3d446e8963065e 0x1512045c9710d76))) (q (q (w 0x21ac048826d0eb6 0x25c404581171d76 0x465a045c1ad01f2 0x24d43d1808b0536) (w 0x2e40758aaf12b6 0x6b407c86e90dce 0x22ba045c01300c2 0x4b64488f8500e6)) (q (w 0xc42e784b70df9 0xcbc0968145081a 0x272c24c82ca825b 0x2646a98f8d17ce) (w 0x22c13d812d022e 0x1b9c55780b901d6 0x6b4009806101f2 0x103470c408b8dd2))))) (q (q (q (q (w 0x2e68ea832f028a 0x8e2075cbe72265 0xbd481d8673002e 0x2abc6df8e1906aa) (w 0x22c2fb8ddf0dce 0x1fb200bc0130dd2 0x419c81d889b0282 0x5c49e8ea105ea)) (q (w 0x2abc6df81ad01f2 0x184374808b0dce 0xd5407540178026 0x2e605c809901ea) (w 0x24f475080731395 0x2abc6df80170172 0x1ba40458ddf0dce 0x225200bc4ab00c2))) (q (q (w 0x149406b4073911a 0x24dc4c4886d1aa6 0x45c039898a8117 0xbd40d680f904f6) (w 0x22c73c8955126e 0x24dc3738aaf01ea 0x255403080130dd2 0x5e255801712ee)) (q (w 0x15cc0508cfd0075 0x32740ef8a7480c3 0x74c8de8017035a 0x1ce00b81ad193a) (w 0x343c79e91811f25 0x7fc23d851a8117 0xe1438586f704ee 0x1aec53e823b0f26)))) (q (q (q (w 0x22c01d8129074e 0x20b43cb881900c2 0x2b3c4fd80350f1a 0x32e433986810f06) (w 0x1cc0368af705ea 0x36c31985f7193a 0xc21487fd00e2 0x6b40e989f311ea)) (q (w 0x26fa01dc4ab002e 0x12a2030c1ad0f0a 0x3848cd40738b36 0x1cc89583448173) (w 0x166c03081cb0172 0x5c0d680f912da 0xffa01dc03b0026 0x20ac41987c11546))) (q (q (w 0xb5c34c86510e12 0x3d409b8b4502d2 0x189425a86e900da 0x19cc4c581e90d76) (w 0x25d42b986350b4a 0x25f428f81ad14ea 0x1ce4bb800301b6 0x343c79e90871c69)) (q (w 0x3140218db68173 0x15ac2448297034e 0x2e409b816901aa 0x25f453a87a90006) (w 0x26240d686e100e6 0x39e400980170076 0x10e255803b12ee 0x1b842cd80611615)))))) (q (q (q (q (q (w 0x4c00b81ad0076 0xec404940178086 0x2abc6bb8fa31f5e 0x1ba400b8f9b0dce) (w 0x416c10c8a2e8077 0x6b4240803a8087 0xf944cc403b802e 0x281c47f808880e7)) (q (w 0x5c01d8f0c8113 0xeac1a785848077 0x1e343ed8bf720b6 0x293c3ac8757087a) (w 0x51483390d718ee 0x12aa049c0f50a3e 0x1b8c557403b8076 0x13d448691628173))) (q (q (w 0x3562cc87b904f6 0x24b42cd80970e05 0x3546c781ad00c2 0x24b482b8702812f) (w 0x5c01d80130b32 0x384424c850a81ab 0xbd41aa840d01ea 0xe7c7d08f9b1aee)) (q (w 0x2abc25e84f1189a 0x11243738e4d1236 0x1ba400b8013035a 0x229a06bc0d50076) (w 0x1aec3cc81451012 0x35f417a8b51081a 0xcbc7d08f9b1aee 0x35e374801701ae)))) (q (q (q (w 0x246a070cd4507d1 0x1b9c6268e4d09e2 0x2f9c6be40eb8892 0x3841cf80eb1f36) (w 0x26408b8d530c82 0x5c01d801301ae 0x91a06bc0d50dd2 0x24ec4da85690282)) (q (w 0x101c4ac87b91362 0x4c06a80d70812 0x5c6c786e90076 0x35600b8f0d0956) (w 0x4c00b803b012e 0x166c0308d8e812f 0x35404b81ad004e 0x4e00b80130076))) (q (q (w 0x4c541824d029d 0x24d488f89f48077 0x1864ad896f12c2 0x37740bf82b704dd) (w 0x1b4c502802521ee 0x6b408f917701fe 0x4c5418bc904aa 0x5a410f802e812f)) (q (w 0x13c437f8d2105a2 0x16940538bd11a1e 0x68474d8bc9012e 0x4c54183930cb2) (w 0x2a0c1c980611b4e 0x4c0a7803b0026 0x5fc19683d68077 0x23245e286670aca))))) (q (q (q (q (w 0x227432c876f04de 0x4c6b74061823e 0x45dc14788d4812f 0x18415b82d72246) (w 0x21c6408333035a 0x9341c981a10076 0x2f2412a86590c8e 0x18604b80131506)) (q (w 0x1bfc168833701fd 0x47c03085a51a1e 0x6b41c98bc9049a 0xec04380131506) (w 0x1e9a01dc013029e 0x1e2c1e240618ed6 0x4c8b340a7959e 0x51a01dc03b01ab))) (q (q (w 0x1e7c55786eb0ac6 0x2a6c41a83550a3e 0x3fc35d879316de 0x35e6b79179074e) (w 0x12e406e845315e9 0x21cc084825f061e 0x44146ae834906c2 0x36e455786d30a3e)) (q (w 0x9488f86eb000a 0xe9c834803522ee 0xa3206ecd6f22f2 0x23ec4a4805106aa) (w 0x3ae1d3867d1406 0xbd42ff8acf14f5 0x270449e84e90f2e 0xf8c06e80eb028e)))) (q (q (q (w 0x1aec1d380d706d2 0x35bc8bc80ff22ee 0x1a1401d80131506 0xec8b980d581aa) (w 0x354497403b8026 0x82c01a40dd8026 0x202404440eb9eea 0x5540a9844501e2)) (q (w 0x3245f38b6f0f32 0xd547fe82470586 0x1aec0758da505ea 0x3dec01d83a701ba) (w 0x35490f801301aa 0x4c07f403b8026 0x229408b887c8113 0x37611f803a81ab))) (q (q (w 0x45e2075c5ef0275 0x35206ec01301ba 0x4c0a740d59342 0x376009916701ba) (w 0x4734611880b07ad 0x1182078c3fd141a 0x145c4bc410986c2 0x4240648b6f023f)) (q (w 0x97a084c3a70d76 0x7b40c2412d8f66 0x1c2c386847b11aa 0x1a146548799105a) (w 0xd7c1ae83a70d76 0x9dc4de8b58826f 0x28141c4917d00ae 0x4ee39b81ad20d2))))))) (q (q (q (q (q (q (w 0x50e12f85170ba9 0x34dc0f781f10d4d 0x1c2c386847b0506 0x12dc09d8813106a) (w 0x1a140d681370286 0x25c1d386bb0c66 0xd74009803b01ba 0x263a09bc08906be)) (q (w 0x61c08b80d50cfa 0x18748b5413b8242 0x12dc14281ef05e2 0x4b450283870dea) (w 0x15cc23d878b148e 0x1d5427287970f36 0x4dc0648ca516de 0x25c1d381090276))) (q (q (w 0x4c0d680890d76 0x4c0a780dd0076 0x214a01dc01322ce 0xec8624089887e) (w 0x3d405c403b8026 0x2d3c19b91c08173 0x21c32c82d71192 0x426109803481bb)) (q (w 0x1c2a096cedd0069 0x199209bc5ed0bd6 0x3a820a1c83b1556 0x3ae20b6c3550ac6) (w 0x1f9435c879f1756 0x335c24d8d5114a6 0x1b8c557851f02da 0x1b940a791770cb2)))) (q (q (q (w 0x3b20bfc0130076 0x50c2ed861f08b2 0x18cc32c92191556 0x4c0bf814f01db) (w 0x4c07f91670076 0x4620a1c01322f2 0xec37141198282 0x8f4372893c82ff)) (q (w 0xda48fb817f155e 0x1c1c07f83a70076 0x4c46b81590286 0x4ec300417f812e) (w 0xbec48e864101aa 0x1dc43bd825903fa 0x15c058854d0002 0x283c1c481ef015e))) (q (q (w 0x48bc3cb801d0f16 0x45dc372816d194a 0x18cc46b815902fe 0x4c0a780ff20d2) (w 0x25c0a183a70076 0x600991670d0a 0x85c28f81190ab1 0x5b465286e3155e)) (q (w 0x3fc1d391770dca 0xec04b81430002 0x1fb4502401d8026 0x2abc10b85590282) (w 0x3fc372816d0dc6 0x25c0a183a70026 0x6b401d800101f2 0x4c8624001803a))))) (q (q (q (q (w 0x4c8bb40018002 0x35200ec00103a6 0x7148b382610cfa 0x4009801d0396) (w 0x7612788868003 0x600980012189 0x2f2478f82891191 0x1cc51140139e02)) (q (w 0x32045e2403b9406 0x7ac09f40578cb2 0x442c3814073846a 0x2be37e80978ba2) (w 0x2bb416990d50d3d 0x1cc19f40b1a2f6 0x1ce17a8f6702a6 0x9541c2839f07ed))) (q (q (w 0x1e0c158878d0233 0xd416a861b1ece 0x3ebc17a80f5027f 0x1fec6c78f9b1aee) (w 0x1d743e383308287 0x2e5c19f86350f0e 0x226c70482ab05ca 0x24c07a82f50a3e)) (q (w 0x263c474893d1392 0x1fec340906d137a 0x6344484093835a 0x180c065834d12a6) (w 0x368c8d08e8f086e 0x2bcc55982d5010a 0x16fc3fd893d12a2 0x1e1c55185ba8197)))) (q (q (q (w 0x54c0aa80730e7a 0x8488c833e82a7 0x302c379401f803e 0x12943448a470162) (w 0xca4527875b10e6 0x23a44e281531946 0xd42df81ad0332 0x3d417a85f7003e)) (q (w 0x183478285c28043 0x1b2c15982b10282 0x377a0a9c0f505aa 0x24c01a81530042) (w 0x46c46786ca8043 0x27243398a2f05aa 0x3d40108ec30a3e 0x50c04980350196))) (q (q (w 0x49a010c5bf155e 0x844ad8935232a 0x8655787fb0b7e 0xc449d80af1285) (w 0x1fb470840938ff6 0x21a443983290282 0x41b44c789c91376 0x3842057c1ad0d02)) (q (w 0x12f424c856b0b36 0x1e1c3e38e0b0a12 0x6b40a0815500e6 0x7e07a82f5003e) (w 0x43546d486af1395 0x1a8424c81570f1a 0x33145708c8b0eb2 0x3d40d6801f1946)))))) (q (q (q (q (q (w 0x164a00fc03505ea 0x2144e788510692 0x7c4dd8e150932 0xc7200fc0af01ea) (w 0x1b442e88a310b36 0x145c51785251102 0x166c446889a80e7 0x21cc36885d11396)) (q (w 0x1cc33989c90a4a 0x145c0d68e1501f2 0x3b0c08d88a080e7 0x49e29889c88197) (w 0x49c89180852285 0x3014065809710d2 0xb543658141028a 0xd400f851700e6))) (q (q (w 0x24c07a82f5015e 0x1834441401f955e 0xb5404282b3108a 0x19cc340896b006a) (w 0x8400f895b12c2 0x46c01a401f8bee 0x12ac373801e8043 0x27c435d89ee803f)) (q (w 0xd6400c40738d4e 0x56428f811b10ee 0xb5436590f3135a 0x6607a85bf0ff6) (w 0x1aec1ac89071719 0x27bc43b89f1010b 0x2cb44598f728127 0x32e43980af9b52)))) (q (q (q (w 0x3f844ad858919c5 0xd8a0a1c1ad0d02 0x24f44e489b904b6 0x1fec01a868112b6) (w 0x9244484153803e 0xb5407d85730af6 0x2acc4a090a123ee 0x16fc3fd8d77127a)) (q (w 0x3ec0ec836281f7 0x55600f912702a6 0x5541b1851f00f1 0x36fc00f815301f6) (w 0x3ec00c836282ab 0x660a98155003e 0x8248db86550491 0x1b9c4ac85bf03a2))) (q (q (w 0x55416a80191f36 0x7c0d687fb02a6 0xc9c1fa40198956 0xbd40ee807881f7) (w 0x54e1b1807982b2 0x1fec559801f224e 0x1a2c45041559b7e 0x54c4f0417f9402)) (q (w 0x6400f87fb1286 0x38e439c895282a7 0x264448893b0986 0x25444a083630ff6) (w 0x55400f87fb0062 0x3cc438b415382a6 0x41cc01a82d516be 0x3d403c8143132e))))) (q (q (q (q (w 0x54c17a8155003e 0x45245b8407986c6 0x2adc435811b135a 0x24d44af80f50986) (w 0x25c41b186bb0ff6 0x3e6c340803504e2 0x25644b7895b12c2 0x6400f815500f2)) (q (w 0x29da00cc6db0956 0xa44024401f8b02 0xfe416682d3058e 0x45ec6da804880f3) (w 0x2d62024caeb1b52 0x8d418c82790c7a 0x2fdc1c58d6100b2 0x1e2439b8b231ece))) (q (q (w 0x3b9c3e487c30bce 0x3d428b83911ab2 0x1b417a800301b6 0x6b4027405982b2) (w 0x226c0248872809f 0x3b741e7805f0ce6 0x71c0e682d31d1e 0x6b470a8d8f0186)) (q (w 0x17e02780350032 0x1f1c5b985c11ab1 0x36c03c82af0692 0x5643fd806d0006) (w 0x1fec03680f5035a 0xb4c893800301b6 0xd46df8e150186 0x17e00c805f009e)))) (q (q (q (w 0x25c45185470e05 0x41240b48762812f 0x3a3c76e83cf017a 0x50e6c782d3116a) (w 0x54e2e98c450975 0x166c20081c123a9 0x24a407c814302a6 0xd46c78003035a)) (q (w 0x3e600c805f009e 0x17442b98e3b1bbd 0x36c07c912700b2 0x13c3fd806d0006) (w 0x13e36d801900be 0x224c8bd8da9247d 0x17e0e481c310d6 0x2d6a027c04f1b7d))) (q (q (w 0xb7207cd0390072 0x69c47584ed079a 0x3a7400184890ad6 0x1e3415440df81be) (w 0xaac0e741438f06 0x37c0a081438286 0x2e5c31a819d048a 0x30c0e382e51136)) (q (w 0xf6404189bb10e6 0x1b417a800301b6 0x3e401a86810ff6 0x36a061c019009e) (w 0x1b417a80030286 0x1a040618fe10ff6 0x30e00c81ad006a 0xf3430c81291159)))))))) (q (q (q (q (q (w 0x1a7c043876120a2 0xe140a282551ebe 0x1e0c412878d17ee 0xd241cf8f670aa6) (w 0xb5403c83f716be 0x3d40d682f50186 0xc06d87fb00da 0xd2061c04f0032)) (q (w 0x110c28e8049211e 0x640d680c312c2 0x55c09382288093 0x165c43489c91816) (w 0x4fa061c27b131e 0x36a06fc2f50d02 0x1fec03680030186 0x4fe17a81428253))) (q (q (w 0xabc38a87d323b1 0xb5455685d10e72 0x3f8409f803500b2 0x37c4c781291372) (w 0x1fec03680f5035a 0x13c00c800301b6 0x12dc42240598092 0xd416a805f23fe)) (q (w 0x1644ac895b0d02 0x6600c804f0092 0x12aa01cc03913f1 0x12c4fc40198032) (w 0x13e00c91668093 0x118202cc019029d 0x640d68a050236 0x170a06fc0e500bf)))) (q (q (q (w 0x1b7455785211e0e 0x17c8bc808501fe 0x50416a8bc500ae 0x6454183e301be) (w 0xf4410340e5809e 0x1f9439b89148253 0x148480e849b0b96 0x1b7458c8aaf2236)) (q (w 0x21dc094809306ea 0x3b6416a89ad0236 0x24e0ac80df05ea 0xdd48bc808501fd) (w 0x281402f85930252 0x6b406f809301ca 0x16476c804f05aa 0x181400d40938032))) (q (q (w 0x2744e089bd11d2 0x17c07f852106b2 0x1b643718aaf0032 0x6e02780930172) (w 0x1e3c399861b1bf5 0xacc12a82150716 0x13c16a82f50562 0x3c1c2b3405f8036)) (q (w 0x126c2b984bd0d36 0x147c6a8905b0d26 0x640d687fb01fe 0x1b8c55786d905aa) (w 0x354483e83688127 0x24c46b80ff041a 0x1d5c3ed875b15ba 0x1b643718aaf1946))))) (q (q (w 0x6402c801b00be 0x369a00dc04f05aa 0x6e00d87fb0032 0x17e54d8d831039) (w 0x6e00c801b231d 0x6e00d801922ed 0xfdc5af8e55088d 0x3e40d682d500f2)) (w 0x49c01b009e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,1761313),(3,98967590600839),(6,98967590600843),(8,98967590600851),(9,9335137998015013798062),(10,118208171581585),(11,9150643533478849101855),(12,127006546542623),(13,8265010642008502698015),(14,9298244504365405536280),(15,4612095891077415190557),(16,1085473623605714990),(18,1035928528602734689),(19,864778000343646241),(21,7084252369418885275673),(23,94018043199622),(24,14564114486),(25,1058469619772547207),(26,1425454),(27,14362787926),(28,128657893703713),(29,67797767817202491704115577268115963936),(30,596754805902705669437358473249),(32,34714165490186653896648644401968018193376327450641),(33,106394622792065170369339424),(34,8486511185786645037089),(35,9335047882586253582369),(36,128657894416490),(37,128655813328993),(38,1414163272303001611),(39,131954348867615),(40,1440709695088790153299303112707174539992682265665383694367),(41,4649849668905177246855952763819621033412083729),(42,284753715345052498620337020950),(43,626470506330021851826008490128),(44,128655813984287),(45,12987070831176561827872),(46,139102583791803),(47,328064272886914192097276801103970362392608),(48,1328616871293452360),(49,132503030603822),(50,34760011924706101771321366),(51,1035945574924869696),(52,12618117929805699014681),(53,67797768039999964398932169738355474454),(54,12214255649),(55,309521584070576447957741535264),(56,8265006138415519318049),(57,916151800548384033570558787634),(58,102815948431406),(59,76471679322054553664364574),(60,8265010640916776730657),(63,15791448860575337668639),(64,126453636219014),(65,123148456697881),(66,309521584070576429813651939350),(67,139104395567159),(68,277331515939620290400600293420),(69,5132046387855723477599948335456352),(71,337597330710339236539262759284722513477661),(72,1042382087327481035551121268767),(73,8634085138927955959839),(74,9150287701274698194977),(75,1121520016971808913),(76,123707273224246),(77,6509830169),(80,9335137991967364071457),(81,156546007458148055864755836975851614969878),(82,72844864969728566370246689),(83,1022591367418737079345844994074),(84,106113543675928),(85,933935),(87,1085473623605715022),(88,1139516820342120593),(89,132506654679086),(90,2028471242300489109506482273075206),(93,15436636239),(94,1080987614889164879),(95,8539508527287539113596986302324758),(97,4888617853690662760188945172455446),(99,7084391982655930638369),(100,309521584070535900715809177632),(101,1085473623605100568),(103,76473229073770266035413186),(104,126034796605192810220724249),(106,8892366595144202551320),(107,41875712474317008984058252680722128928),(108,7121231429258632699934),(109,14362001441),(110,189339732056234169474750588020989526864387805255491616),(112,4746544395708120701562857948708886),(115,284745856257174233466464870422),(117,557134680053386916845965181064),(118,76473708761182573487202418),(120,344406966280501673237048470709639021281436),(121,309514329630174497402702463008),(124,128657894260769),(125,106115490029717),(127,16644882552),(128,1085496715766095918),(131,9298217485518836817966),(132,8892393609601316167726),(133,80274080743558),(134,4766829272729370187430001906024479),(135,7158160953350030549130),(136,129205166882862),(138,1008911880117485601),(139,1085491218274820249),(140,11585424569786180263986),(141,1085473624813707417),(143,15100256345),(145,6862891436133170233377),(147,1116976276444995662),(149,9298244493372705677481),(150,129204428562478),(151,41875712459469586383053874963440918575),(152,100066228879406),(153,9150449855604658192552),(155,208915598712892),(156,129205569691694),(157,1085493969134264473),(158,1328580582980009990),(163,792357796619728951528634564640),(165,931005870987166365753912754266),(167,1917158),(169,1080987620392665232),(171,1116976275706552375),(173,14942272559708702466054),(174,1139531664017686696),(175,52174531574135881825906638357912756270),(176,589389831027239135962893374267281216110614),(178,69823362131476081516896302),(182,74961887183172107359494201),(184,4766938243796315878053930675142801),(191,5111721864410392392200977469890615),(192,981871590655615111),(196,114852565094406978030247963),(197,16107372568),(198,309521584070576445756839034909),(200,100066229084214),(202,851282596369686643),(203,9664471073),(205,69955653855569445169670854628402978838),(207,1035951072483721249),(208,1062978719373975691),(210,4868318083307114444611828096360480),(212,1884355),(213,626470506329994801637519245342),(215,1062978719843835950),(218,1058470170333364358),(219,156547503123621811077211596800599508926496),(231,93695994163116321102151711),(232,5111781306087596138159010994724922),(234,5030631850959625915637973905571870),(241,67706487500997274711064609),(243,8671010151721199214625),(249,873790146729820294),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(256,873791246241448070),(257,873793445264703622),(258,873797843311214726),(263,36574175444400187866800160),(264,106115422879901),(270,1008911880117420065),(272,343044507239899838570446477423284188536857),(274,8523233525602546958470),(277,15385102504420222361626),(278,1117019163707097185),(279,8671005645374336917638),(287,9335169526511544574067),(288,76171219020335034714685615),(289,9150670524288542375967),(290,116561924391106),(291,309521584070432314625576140826),(293,6369300612286909530330409959120922),(294,1139543212648317146),(296,1135043461646295155),(302,132502896615563),(304,1085473068547317791),(305,1139543211977138370),(308,107213860454534),(309,8080511661237051899962),(312,76473708761182573151404147),(313,80273610948655),(314,767611684168065468537604784168),(320,1121528813467484317),(327,2821372338866350286621850630917256252188221472),(328,1008905832937685025),(330,15939103901042480971832),(332,58034306113266904227463232),(335,6369444173129812637842476311650351),(336,401447),(346,16644497528),(349,129205167005742),(351,106114684674217),(352,11806208971389213605905),(353,36574286156377732552253472),(364,12215115830),(367,1139534415615557826),(371,139104127008798),(372,623996741244392052081371799599),(373,2535600816705977789725482202652727),(375,65289816381322892860866696),(377,8043645193032022056987),(379,8892371081156611137708),(380,10201391128),(383,72844680538322124993282214),(385,102816485367922),(386,1597547),(387,842273747041992818),(397,9335137998015014060236),(399,6369444191570174390306302847287351),(400,111829918476949987696984103),(401,1135035759427559515),(407,1135012671697158205),(412,129205167063086),(417,9298023790046486437952),(436,1135033564565086301),(439,1008893188419813409),(440,1670888794243072032),(442,9187347845152077373612),(444,4868238865723254535751849076211744),(448,76171477090079192420417688),(457,626472622171607639805522198643),(468,98967791960232),(472,1117021365481447511),(487,131951194357894),(490,38884340917427581238689006064270499872),(493,8892344074953217671325),(497,1085496717980950733),(509,1855518784363036704),(513,15975668589031089176608),(514,581901339742054953806261911578),(518,299616248522722925113529073690),(526,132506252320925),(532,1008911880251736097),(533,9335137998013403193519),(535,9335137978771412787357),(537,65894353213230434630205592),(539,117661167575174),(541,309521584070576447957741568032),(548,9335169526510470668403),(551,132506990485703),(557,623991299897134734488310775840),(558,65894353244757831045054616),(559,76473708666583888547782808),(560,15436283928),(563,71032730817071915745009831),(564,1013430877135847578),(567,128656552321162),(568,1139534415212855441),(569,1053962170041901149),(570,1966194),(575,68010010327079028511727773),(581,41875712444584986988392238206501191712),(592,1135035759427330109),(594,131956428898385),(597,1892466),(599,9150566931048664883227),(601,128654941479084),(607,1058466873409265803),(610,1085494517279367214),(613,846853145309220565352855535686),(614,76473450434699150415782092),(620,70730241085215083955568755),(623,299616249482075199291347124249),(625,8276139231400080858977336694308914),(635,1058448726903808046),(638,132503030833198),(639,71031291804385585078034547),(641,3579439765654531617179110517549393493321203744),(647,869297544567799922),(663,76473708761182572614697112),(668,869296444452053127),(670,1121515617918664857),(679,132503701921838),(680,139104932995265),(681,1072109273214080734491128037431),(684,19647258430245742634549270),(686,2040048),(696,8080637785666051260531),(710,118210050777247),(715,1121528813467689154),(720,1139532216458084546),(726,8264979098125117898785),(732,9150593972439249518625),(738,873785198927495302),(742,1116998823077904536),(749,1085491219483205826),(750,194620672491619),(751,129208120270962),(752,8265006138415385100321),(754,15705333875),(760,76473745632143924931395778),(762,1085491220020125890),(769,72846303919362302492926121),(772,284755528844462396549617623062),(773,134702188298408),(776,1058470171877130378),(784,13282160193960348811304),(785,1008889883777048600),(788,1085491220020101314),(790,15436316700),(797,12802558334100885135386),(799,76472638683373868250554515),(800,83566574952471),(802,581901641641864836435907305643),(813,869293696008708231),(814,7158106903557298151558),(818,8892344074404938547394),(822,9298240006267967209642),(837,37783396492986988307603485),(843,9335115471219240435867),(847,810744701695393960),(848,106114953126063),(852,13651113095329869389874),(856,74962256122560483270262928),(857,134705409581170),(858,15235178610),(859,42041297796418856933272514776873041942),(862,13872496542212319518776),(867,131956831862838),(868,842273747646120104),(872,9335169517714377220211),(874,9335169523210190692467),(876,2039922),(881,1761394),(882,1499250),(886,1117019165787865203),(894,100065222246431),(895,98967590625448),(897,1013431426891710658),(904,8302030247998388715677),(905,14698143891),(906,1013431425616593053),(907,8892389096105144869032),(912,65893357062023359596052636),(914,13651153631026661179442),(916,1823976541990764550),(917,9335137998013873062076),(918,1841990940500246534),(920,15089887040847405711394),(921,3449143),(923,3547451),(924,1139543211977146562),(925,19647258443769736931442730),(928,3219733),(930,8080516178031825715357),(933,3449113),(936,3416349),(937,3514653),(938,37783211994006760236449824),(939,3383583),(942,3514655),(943,3547423),(947,8855256894083166822423),(948,990912324880752787),(954,1139534413803233425),(955,98967926169768),(958,9335115480016474161266),(962,132506252443793),(964,3547447),(965,3383611),(966,3416379),(969,14020088512500852293692),(975,3547457),(977,9150449853955188408377),(978,287236849089221411937397956634),(979,1747451636638908488),(982,1058448728715903022),(983,1085473624813813926),(984,963870386419859479),(986,76473745654670719161221198),(989,3187027),(992,3383639),(995,3514711),(997,1035908187906162790),(998,3383643),(1001,3514715),(1002,98967590600871),(1003,36574286124867380379582496),(1008,37782916796570231252451357),(1012,1116972981198831736),(1017,33853797224871843395330054),(1019,1139535512979595432),(1021,1581239),(1025,2040035),(1026,7084369463005371957271),(1030,3416435),(1034,76473229073769164979773555),(1035,1302551),(1039,11585118278274758623261),(1040,6899902032168378056819),(1043,69521499557409053551149089),(1044,11806208973589243494429),(1046,3416445),(1051,3383667),(1052,711652313672458273),(1054,869291496649850958),(1055,846825948315481241548315213846),(1057,72846451646454874437771458),(1062,8560329705973458714759),(1063,1085466478256726191),(1065,33853944816845430664527916),(1076,1085491219952844953),(1079,103915929821352),(1095,106115490013355),(1099,864778000075456545),(1109,1085491218275115153),(1113,132504104542361),(1114,1013430325701976209),(1123,8892344040315849678878),(1124,1139543212648005808),(1131,15436824666),(1135,837749804301860922),(1137,864771402066083904),(1141,80273610948686),(1147,1008886590141939808),(1148,1302555),(1150,11437526309087280939033),(1154,106114684674220),(1155,13909362977973501091862),(1156,9298244509318241714379),(1161,1085473624880963741),(1163,118210385412143),(1167,1085496166010282159),(1168,702645114417717281),(1169,1008892088638775327),(1171,76473450479734596463829107),(1172,8670983144970533838963),(1174,9298244509318174744777),(1176,139103724642491),(1180,1008913531800780833),(1183,12654984380961251581974),(1191,792358098593123057195991621664),(1215,309514329630138468605683499040),(1219,1400686012351053880),(1224,37783174906860529969782809),(1233,708172733762614003680923615263),(1241,1085496718316134573),(1257,26297162157928485549760538),(1260,309520072249075010235386822685),(1287,94905288935630121780789279),(1302,2039855),(1306,9150296712870456139806),(1311,2629919),(1314,986394433816969373),(1315,3449209),(1317,596758433233301089616807788576),(1321,36574286124865180886564896),(1325,2892091),(1327,36574286084320138245832736),(1331,129205167055014),(1332,86441553801713007995387935),(1333,8855301932278463569979),(1335,10671562887),(1338,1008911880251637793),(1339,37782326473739374294351901),(1341,11437526296992653131814),(1342,11806479192865622130736),(1345,15436898419),(1348,1445688469694595114),(1351,1139543212648366288),(1353,1139543212648317130),(1361,3514721),(1362,2892097),(1366,132506252411081),(1367,14362820694),(1368,76171182131329593450250374),(1369,16107618358),(1371,36574286205931623916429337),(1372,2580767),(1374,29319845686888028321480733),(1375,1134987379708313724),(1376,6862904954082770862138),(1383,3383607),(1386,215421213946507966182341214239),(1388,16926990787607296603275286),(1397,106114617548957),(1403,9150593972441799458873),(1410,16107421726),(1413,16107700288),(1414,87421510426771),(1417,1058472368484507787),(1418,1058472921260220555),(1421,50478224155869445255217178),(1424,9335169523761758806131),(1425,3416411),(1428,12765664863547799822362),(1432,1053962721878532243),(1434,15436333086),(1435,15704768542),(1436,1135009371148263485),(1437,309521584070553915114050027549),(1438,6899902034917157068915),(1441,12885426223),(1443,8892199937223676985390),(1445,136905037275306),(1446,8265123215508995563547),(1448,11806461178467179749408),(1452,262473513392659557448776220682),(1454,1135030266030686301),(1455,12953493680),(1459,118208171557017),(1463,37783211921949166198521888),(1464,27808651527870649867649046),(1467,87421711728787),(1469,9298010295746184970396),(1470,7651246166),(1471,102816753819802),(1474,129206173704365),(1476,121510666264731),(1477,1085497268072161425),(1479,9298275992726473170974),(1485,55616786497414924738887814),(1486,8053899350),(1494,8855279415932480438384),(1495,1116976274834137143),(1498,8053768270),(1503,309521584070553912365539541018),(1504,129207784136843),(1506,8892393616199057277072),(1508,1139543212648317098),(1511,4543650976844674457477683794411550),(1513,7084369466306188484638),(1515,1116999922856960055),(1518,10671595659),(1523,309519768837001462063827255318),(1530,1053944579131490459),(1531,11585073225236054728730),(1533,127005338443921),(1536,1085495618804785327),(1541,1135043453391888462),(1543,1396207697464320022),(1556,13872496542762007986201),(1557,129204361674891),(1558,5132063720829219372387287820574835),(1563,14698143883),(1564,14429708423),(1565,15101264077),(1566,1117016417008984216),(1567,10671579283),(1568,1302675),(1570,15101296841),(1583,12953444525),(1584,11806479192865420607517),(1585,120407194804371),(1589,626468390340871114055342456947),(1591,132502963167313),(1594,134702725243050),(1597,711654513233231905),(1598,4612208486017445355549),(1602,14698143901),(1604,6936818046562150465651),(1608,1103481976277581939),(1609,76473450416684750496833712),(1610,139101174431901),(1613,4612122915974116999197),(1614,1008911880251097121),(1617,10551929453568162258970),(1618,11806479192865622130720),(1620,11806479192865622065184),(1621,623987975609736540446910677151),(1622,842269348190101534),(1625,63145348291007673556275872826944610333),(1626,6862891440529069260833),(1631,12282224793),(1635,15101239504),(1636,986394433817034909),(1642,4543789635498434097596882393235481),(1651,309521584070549411513952870417),(1654,132504104689837),(1655,10670530583),(1661,277330306866150144393750085666),(1663,12282224775),(1667,438260093752707001742983929873),(1671,1139543212648267957),(1676,1121523865061097589),(1685,120407194837142),(1686,121510666264714),(1688,80273610948715),(1694,1022573837773095336522956595222),(1695,132504104698001),(1697,106114214731921),(1704,12987052816778589241376),(1705,1116998272919207993),(1709,12618090910408166268998),(1710,309521584070535900715876286496),(1711,106115490029721),(1717,134703127953589),(1719,15436562490),(1720,76473450412170705508991157),(1722,9150593986729276547159),(1723,15704965174),(1725,12214255663),(1726,16913350780),(1728,4612122915974116933661),(1731,8892204438073652748433),(1732,106114617491601),(1733,14020088505352482938909),(1735,1966314),(1737,100066161770543),(1744,102816485294234),(1747,15436529718),(1748,106115020071065),(1749,9298167939323516395550),(1759,16107651130),(1761,9335115471219240378523),(1764,8117553800061971415155),(1767,1008893188419747873),(1772,106114013339694),(1775,16644964472),(1780,132504104591530),(1781,873794544776331398),(1782,87421711728779),(1789,11437499272096421175334),(1796,10604380207),(1797,12617969311018801094687),(1798,9335169526511208620205),(1802,16107962464),(1806,11678236816),(1807,105563719991343),(1813,851283145722814619),(1814,1085468127255675049),(1818,864790096045736000),(1820,37783396492986989851140125),(1823,986399381686542483),(1825,102816753819818),(1830,1053963273782313164),(1835,8264857502583775559738),(1838,118208171581587),(1841,1053962723422060682),(1846,9150233644883486842959),(1854,127005338452103),(1855,132502560841774),(1856,8670987648018593210506),(1863,127005405601927),(1865,96768768532615),(1871,10603585566),(1872,1116998272918601785),(1880,15503638614),(1884,1139544862318485692),(1890,309521584070549423609117614102),(1892,131955691233424),(1894,1117015867252736089),(1895,963853889651286094),(1900,129205569708205),(1905,9187347845151808798750),(1925,132504104607790),(1926,15705047104),(1929,100615985537171),(1941,1116991675178483832),(1944,132506654728361),(1953,124806650757288),(1962,103367622207080622914215958),(1969,1035914781552861214),(1970,1013428676367556761),(1971,11437499272096421175318),(1972,8375664084311025746090),(1973,1139513522210095258),(1977,98967590600782),(1989,113643639274792352479641625),(1991,864778000343892001),(1996,66498447197157976588845200),(1997,15704997946),(1999,15704719384),(2000,16644915320),(2001,15705309280),(2007,1916975),(2011,87421510426759),(2014,777516413555760094553181634604),(2018,10671562899),(2020,106115489980561),(2024,11812552750),(2025,11409891374),(2027,9335137998015013806255),(2028,8265006138415116664865),(2033,9150449851754554531870),(2041,87421711753363),(2043,1008921229187932304),(2045,1085497817961980074),(2046,96718677800160054364004384),(2049,1135026959375114318),(2053,1116958684795772945),(2056,871585959133831136440144814112),(2057,1085496717511073962),(2073,11812519982),(2075,1425511),(2076,1425515),(2077,26296202859679909463449626),(2078,128655074705455),(2087,102815948292142),(2091,1917123),(2093,12987052816778924843040),(2095,131957100298294),(2100,1884207),(2102,1966127),(2103,1966254),(2105,15705260122),(2115,9335137998015349203089),(2119,12482723887),(2121,596758430023418982762189094944),(2122,981870485908709403),(2130,702640713217089569),(2131,100615985512601),(2132,113643491624268673533354039),(2135,1116992768381034553),(2137,37783396411919996394274845),(2139,1012665177679264895597375979554),(2143,111829881506892948957519927),(2144,9298244509318241558704),(2146,15436611648),(2150,9298244509318174343337),(2152,1139535513248047272),(2154,139101174407321),(2161,106115422855313),(2168,9335137998015349399721),(2170,9150422813660022513722),(2171,864776895597092923),(2177,9298275991627162722397),(2178,1134992874514653262),(2187,1085494517749522601),(2195,16107913306),(2196,1499183),(2204,16913399932),(2208,11585046203638290464813),(2210,9150598488137800417432),(2211,132503030800430),(2213,1085473625619013777),(2215,8043492068451037167649),(2224,8486484144393913065499),(2226,106114751733806),(2227,1966310),(2228,1966263),(2230,8486466127797655748697),(2235,15436873824),(2236,16913318012),(2237,106114617516185),(2239,1022423230030520473),(2240,9335137998015349252265),(2241,1035907085978165279),(2247,1884334),(2249,9150666047630171045977),(2250,9150593984536695742522),(2260,9298240006267967332527),(2263,1008911879848984609),(2266,12483747926),(2267,1139543212648112304),(2274,8043428983966091452445),(2277,67706967188404633487999009),(2282,16107405340),(2291,1022419930287661190),(2292,7158178969948368552070),(2300,8486340029207381065789),(2303,1085491219214647472),(2307,132502292406318),(2310,11409866798),(2312,139103322177693),(2324,916113412467674390415538610231),(2330,10469859356),(2331,74051171000361621890990112),(2333,9150301219222755262584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577049 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7c413837305f1 0xb5403c8ed916be 0x734049918f035a 0x45dc00d804f0032) (w 0x646b7401b8032 0x17f4034401b8036 0x21cc0ab81270df2 0x6d2049c0ff1382)) (q (w 0x2762058009001e 0x36a48bd86ff0cd9 0x3b6448240b9a2fe 0x22ac70e804f05aa) (w 0x6a400d81ad009e 0xb4c1c040198032 0xe0200dc8b5012e 0x6402c404f85aa))) (q (q (w 0x16663187e88033 0xe4c04bc2d51209 0x147c0db40df8aa2 0x11f4143808881cb) (w 0x63c2e385c91b16 0x13043a98aa31056 0x207c53b87910f16 0x259c45291f922c2)) (q (w 0xbda044c9e70af2 0x3b3a094c2d518be 0x3b3c08188eb18c6 0x21c06f413f837a) (w 0x50e00c8b3481bf 0x3b6416a8b5f1955 0x51654180df231e 0x3b6416a837507f1)))) (q (q (q (w 0x459c0a2814282ab 0x5a65e081ba828b 0xac45bd8e5d005d 0xb5461c83f907ee) (w 0x41a401a8b131db2 0x2a0c12687fb0286 0x3fc1cf82ea8287 0xd416a815507ee)) (q (w 0x41a48bc88d706d2 0x2abc541824d1ade 0x5148b391770286 0x51600c8b048287) (w 0xb3432d8011079d 0xfd41fc8c2b0796 0x3d9c19f8349042a 0x46836803505ea))) (q (q (w 0x4fe09f86732325 0x12942b580b102e1 0x4fc28385cb097a 0x2a8c0218573097e) (w 0x38c00887870f8e 0x36fc8368035037a 0x51437386d5155e 0x221a008c1430db6)) (q (w 0x321453791d5031a 0x377c1108713079e 0x1b9c61b8aaf027e 0x1fec0a280111b7e) (w 0x4670a81430db6 0x43447a18d6b1d71 0x10e04390f101be 0x36443187b10109))))) (q (q (q (q (w 0x6343408889006a 0x22fc468851f11a6 0x2abc00c87fb1172 0xb5408c87ae810b) (w 0x3b3428f80588163 0x5dc235857080b3 0x9ac3b4400b8016 0x6f42b98e9311be)) (q (w 0x1aec01a805f05aa 0x25c44b791950d02 0x1ebc01a40df92b6 0x23ac11281f30d02) (w 0x1a0405880348233 0x3d9c19f8157042a 0x171c3f287890e6e 0x38c062856b0ae6))) (q (q (w 0x46463181730372 0x16617a8aaf00b2 0x632058ca6f009d 0x272444d80c58a3e) (w 0x2c401a86811396 0x2c06f8059190a 0x1b9c55786db010a 0x1660a180110086)) (q (w 0x4ac3018bfb1fed 0xfe45af869f222e 0x1a0401a89b305aa 0x4402180591376) (w 0x182405440118286 0x6ec07184a50306 0xf3c11381bd1b12 0x1668368035224e)))) (q (q (q (w 0x310402c8b1502d1 0x64582906d006a 0x50c70a86e7155e 0x42fc03940598022) (w 0x46c51a407385ea 0x1a2c01a888900be 0x36ac4688b8f0d02 0x22e445f88d31186)) (q (w 0x1a045a3405f8032 0x804101820511d6 0x2a63738142810b 0x392058c2d51d1d) (w 0x23a44dc89c92006 0x46c6c3901081bf 0x154c3f28f3106fe 0x2d7c1fb8349073e))) (q (q (w 0x1a0401a82d507f2 0x2a455781d101be 0x17dc31987fb00be 0x50c02c80430022) (w 0x2adc72e8aae80bf 0x46c5ee887911ee 0x228434080350162 0x28044ff86bb0d16)) (q (w 0x23144b089e11376 0x16402186db00be 0x460a180190022 0x21bc1fb40599b1e) (w 0x17e16a8de916be 0x41ca054c019166d 0x2146be868b18c6 0x974043804f1136)))))) (q (q (q (q (q (w 0xb5405880971226 0x3e6c33c90391f42 0x1240a786db0152 0x416a008c0590022) (w 0x11d2027c9c92006 0xafc02f40598022 0x25e01a805f85aa 0x4600880590156)) (q (w 0x272c8828d8b1135 0x2a6255814e80b3 0x1fec00c8191116d 0x44055c7fb127a) (w 0x12206fc09d0023 0x444c780df0cf2 0x3a41ac80a28023 0x1264438a371396))) (q (q (w 0x1aec6fd83210de9 0x16bc22f40a385ea 0x29bc55840df992a 0x28da072cc3718c6) (w 0xd208cc96f1966 0x17c81b411b85a6 0x1c4455687148257 0x17c8c7413f8bea)) (q (w 0x37e06f845c80bf 0x11a40a9817120dd 0x1b9c49485990da2 0xfc17741438956) (w 0x23e45df403f8206 0x44e41d68ddf05ea 0xd400d81530ae6 0x32148ea8dbf20da)))) (q (q (q (w 0x12ac37389290286 0x1bfc00686108037 0x205486a8f651e86 0x12ac37386d501be) (w 0x99c01a400d8036 0x40e111803481bf 0xd20a1c2270069 0xb3c01a415584ca)) (q (w 0x5a6156803482af 0xd20b8cc2b0069 0x37ac01a41779802 0x61659e80348307) (w 0xd20c6ce0d0069 0x299c01a418f9d02 0x66635080348323 0xd20cece930069))) (q (q (w 0x2bac01a41a79ed2 0x6c614e8392835b 0x4a0d9ce2d0069 0x472c01a4013853a) (w 0x6e67e48034836b 0xd20e0ce8f0069 0xea401a41c38e2e 0x71e7eb8034838b)) (q (w 0xd20e4c2410069 0x39f401a41cb8856 0x7463018034839b 0xd20e9ce2b0069) (w 0xbfc01a41d998be 0x77e656803483bb 0xd20f4c6450069 0x26cc01a41ef909e))))) (q (q (q (q (w 0x7f66c3803483e7 0x1ac20ffd1a90069 0x3fec01a4201853a 0x8262a98034840f) (w 0xd2105d1e90069 0xc7c01a407780ee 0x84e2598034841b 0xd210bcbfb0069)) (q (w 0x163401a42199626 0x87e5fa80348437 0xd2110c91f0069 0x100c01a40d981b2) (w 0x89623380348447 0xd2113c22f0069 0xcc01a41a18342 0x29605280348067))) (q (q (w 0xd2114c47f0069 0x4a401a422fa302 0x3e614e80f88253 0xd206ec0dd0069) (w 0x2e401a42318486 0x1e603c80348173 0xd2058c0b10069 0x22c01a40a7814e)) (q (w 0x240078268806b 0x22e00180da8013 0x2efa06dc05f22cd 0x234c41a81890b16) (w 0x36403b82091112 0x46c0dc8863073e 0x1de17a81970136 0x3b8c1b783cd0369)))) (q (q (q (w 0xd2403b88d106ee 0x6445c88c500f2 0x1de06d84ab0022 0x37645af81d90fa9) (w 0x237a03cc2170236 0x3665378ff317ba 0x46e4b085ad0246 0x65c25580431c29)) (q (w 0x48e00880db00f2 0x62610488250ded 0x318c1a4839f1d9a 0x2c404283f907ee) (w 0xc61b8e151e16 0x280435d899b0236 0x65c4ff84ab0246 0x4406d807700f2))) (q (q (w 0x29bc01083ce836b 0x228443c8bdd1fe6 0x6d44f0868b156e 0x27fc0918a010d76) (w 0x46c255808b032e 0x4403b80db00f2 0x1de03c81968043 0x8606d86db0041)) (q (w 0x4401080771f45 0x6474f802181b6 0x318c53780848033 0x1a04041906d10e6) (w 0x44001800b013a 0x6406d84ab0042 0x1de83680208033 0x444dd809b0195))))))) (q (q (q (q (q (q (w 0x26e460587a48107 0x21669f839f212a 0x65c4ff817f13c1 0x10c4ad8083010a) (w 0x22c00c868100ee 0x36c25580210022 0x8407c80db0db6 0x42fc2ef40118022)) (q (w 0x4405540198bb2 0x4400691668023 0x459c36d8d8f028a 0xeb40a88b1a801b) (w 0xf3c8ea81bd02e2 0xbd46208c390452 0x86893913920da 0x1de83681ad0171))) (q (q (w 0xe7c0d180fb0b99 0x15cc2ad870d0282 0x1dc61e815300f6 0x20ac8ea81ad17ba) (w 0x204441b801f0fa6 0x8401b86a90986 0x44e4128912700f2 0x443fd801b20da)) (q (w 0xbd4006814522ce 0x11d42ae8d8f1b7e 0x70a00dc05f001b 0x867858b5f1166) (w 0xdfc373843703a1 0x2d7c8ff84b10042 0x1fec78580b107f2 0x3a406140218022)))) (q (q (q (w 0x21a43738873006e 0x2adc43940778ff6 0x226c37380af006e 0x272c03b89b90d16) (w 0x1a044ad89c91816 0x1fec00d80430042 0x4a2008c011001a 0x34008814f1f5e)) (q (w 0x44255801a8023 0x4436d805e8023 0x2744d2400d801a 0x360068011860a) (w 0x252200dc7fb0d8e 0x6c3fd800d0256 0x1fec0068ab28037 0x24f434080208087))) (q (q (w 0x1fec00d893b0086 0x3482f8021801a 0x40f409440438ff6 0x3400d80430042) (w 0x3600d86db0ff6 0x6e00680011669 0xfb415b819d0379 0x3486240218f2e)) (q (w 0xe1414791768087 0x253c06e87970f16 0x2f2412a809d001a 0xccc0d886ed0006) (w 0x459c0218a83049a 0x17e07f8d6f05ea 0x1de28f90931aa1 0x253c3ce8aa322ee))))) (q (q (q (q (w 0xdc32c804306aa 0xccc02f91670dc6 0x42947f9818280bf 0x79431181fd14de) (w 0x17c021917700f3 0x6c8b38219013a 0x17e83480ff0666 0x8c05a407ba2f2)) (q (w 0x1c942c3852911f6 0x2f9c0518dfb009a 0xbd406b82470192 0x1e2c5678355001a) (w 0x1e6c5238797106e 0x3ff43cc882d026e 0x5442a4083874e 0x12444e040858946))) (q (q (w 0x1e9c3dd84cb0bfa 0x3cc2c385830882 0x147c82d8d512152 0x4dc04186e3006e) (w 0x1f044168a471546 0x1e5c3cc879b0f3a 0xccc03d8ffd074e 0x17c0218d6f06aa)) (q (w 0x39fc49c405fa2ee 0x864004c0790012 0x17c021906900f3 0x34199801b22ce) (w 0x23dc7f9821c80bf 0x1ee4cd8a6f03fa 0x17e07f805f22ed 0x484409f81170a5d)))) (q (q (q (w 0x2a0c078824c8107 0x2748b380ed0106 0x238a055c05f001a 0x2be537829901fa) (w 0xda05cc27d16b1 0x25d409f8117100a 0x14e2c080528187 0x188406987410fe9)) (q (w 0x8dc36086c3016e 0x141c213833b024a 0x3a447e8c290df2 0x19f443e916d00d2) (w 0x2de19980370126 0x1d2c05b81a9027d 0x1e6c56787c1148e 0x4ec8bc8ffd0f2e))) (q (q (w 0x2de1aa8685030e 0x212c46b909500a5 0xdc04981fd10d2 0x19f4051889b0dc6) (w 0x102029c6330666 0x21544f391610b02 0x229434281fd10d2 0x34411b80b88083)) (q (w 0x1341c287550586 0xd5417a86bb1bf6 0x4dc3cb878b159e 0x24e5a88799105a) (w 0x1be4213842d0fe5 0x2df48b6806911fa 0x10443e80930dc6 0x18cc02989c1114a)))))) (q (q (q (q (q (w 0x1e2c56783550d0a 0x1d443cb88370f82 0x1e6c5238799105a 0x2dc8bc81a916a2) (w 0x10c6b780b71672 0x17c00d80ab22ce 0x18c04f4041a0d2 0x76c4254053896e)) (q (w 0x24e09d81fd1136 0x27e3c2806307b5 0x7840eb884b1136 0x24e33e809310e6) (w 0x7f406a81db10a9 0x27c45240a38242 0x21f40f081d710aa 0x459c02180930146))) (q (q (w 0x27402f801b0082 0x1a9a020c0ff20d2 0x178202fc5ed0bce 0x24e0068fd901b2) (w 0x27e429878b2281 0x28e38582071a31 0x2ae5348ab9141d 0x2de1cf86cf1d71)) (q (w 0x46dc1c291470eee 0x19645e485f104aa 0x460a05cc09d07c6 0x17c433e84190212) (w 0x2741f186590f6a 0x192413e80a28197 0x1341c2825516b2 0xa8465440a38c66)))) (q (q (q (w 0x1e2c3998797039e 0x20d405140d18f1e 0x26f443981610a7a 0x27454183e30c66) (w 0xd441a483a705ea 0x142051cbe70696 0x28c33e8a0302be 0x18cc068838503da)) (q (w 0x2f9c4c883a70d0a 0x45e436e803701ea 0xccc54182f50196 0x35bc8bb90c5166a) (w 0x67c8b38041001a 0x10145da4051801a 0x235c8bc81590156 0xbd40219177166a))) (q (q (w 0x93402086ef1ade 0x67c8b38a8300a2 0xe7c75c4051801a 0x1ddc05b83ea8157) (w 0x46dc3cb82b7228e 0x2f2405c85f10f16 0x2de04e83e30cb2 0x1dcc22d82bd1f79)) (q (w 0x34ac3948651220a 0x95407180f70c92 0x1341c280a3015a 0x1b7401b863317ee) (w 0x2dc8bc83a70666 0x43140208a8305ea 0x212c09088e9001a 0x28e8b3809d03fa))))) (q (q (q (q (w 0x1c3c69580e300d5 0x2f14398865100b2 0xb0415b82bd0696 0x1e5c4158ca9194a) (w 0x1e443c587c71546 0xf8c0fe884b0146 0xccc36e8037013a 0x2dc8bc83a722ee)) (q (w 0x1448628a8305ea 0x35bc006804122ce 0x2f9a02cc8e9137a 0x21ca035c35301d2) (w 0x2dc8bc806b00b2 0x348628a8305ea 0x10436e80371ade 0x229202cc33322ce))) (q (q (w 0x194407e87e11a56 0x9547db86490f96 0x2a0c5fb83850282 0x28e17a83330432) (w 0xb0401d82bd216d 0x1e5c02d8ca9194a 0x28c3c8878b1546 0x21f40fe88550946)) (q (w 0x16433e88fb1406 0x2dc8bc83a700d6 0x35bc17a9177218a 0x3436e809d006e) (w 0x2a0c8b380410666 0x1bbc5da403b80a2 0x29bc7f988ea80b3 0x164261801f1136)))) (q (q (q (w 0x21cc0358bb480b3 0x16617a86ef00b2 0x16e5378ff30f95 0x1ac4bf8085006d) (w 0x22402d887d06a6 0x235c8bc80590cfa 0x35bc17a9177218a 0x18cc006803b049a)) (q (w 0x459c54186850082 0xee19980510432 0xec8bb80792189 0x459c199800d00a2) (w 0xee83480410db2 0x21ca028c0b70499 0x35433e889b022e 0x118404e886880b3))) (q (q (w 0x7c44c805880b7 0x4ec02d88d70986 0x1b7401b806b08c2 0x35bc17a805122f2) (w 0x459c02083330086 0x1b648348a830076 0x2742cb40438082 0x18b40d4828080a3)) (q (w 0x235c17a84c3003e 0x2a0c1268d6f22f2 0xec02180510116 0x10436c804122ce) (w 0x231428f81d48077 0x6944f7404191a2 0x5c582404393c2 0x2ba028c00d0076)))))))) (q (q (q (q (q (q (q (w 0x544206405997ba 0xccc642804080b7 0x1e6006803b002e 0x2162068cef01cd) (w 0xd541078a6b1152 0x10403c8e151bbe 0xccc6df80371616 0x1e6006803b002e)) (q (w 0x42c0a080a70041 0x377c1aa8bdd0376 0x109c67d40219882 0xfb46ad90a90746) (w 0x1e7c3e08a4716a2 0x1f943ed87df0d7e 0x842528d5114a6 0x147c1078903138a))) (q (q (w 0x17dc70a8ddf06aa 0x1e4021804105ea 0x5c6df80371616 0x86199803b001a) (w 0x377c28f820f06f1 0x10c26180211c2a 0x3401b8b0b00f2 0x8601d86e70666)) (q (w 0x226a020c6e70075 0x10e1aa90f7010a 0x7345a882551511 0x10c33980bd14d6) (w 0xbd40058c851bbe 0x29bc7f983ce80f3 0x16bc35b408597ba 0x21cc06480e92272)))) (q (q (q (w 0x3d52044cddf024e 0x22043b380a3927e 0x130c04280890ce6 0x2261998ddf224e) (w 0x19cc535805b1151 0x2246ef91270086 0x16c1aa8dde80b7 0x1446df8b0b00f2)) (q (w 0xdc010800d0076 0x1cea010c3330082 0x48348198255056e 0x340f38e148083) (w 0x16e01d802100a2 0x145c02ac81700a9 0x2adc0c54079a422 0x3214893807904a2))) (q (q (w 0x73203ccddf010a 0x2c846e483cf0c86 0x166462285d10c7e 0x62a042c9290016) (w 0x2148ea80e503ae 0x11c2e840858006 0x10ca044c8150eea 0x31f48ea40a78006)) (q (w 0x29c04482512272 0x1e404291270986 0x36fc5858ddf06aa 0xccc006805100b6) (w 0x274010808b0076 0x14655280768043 0x1444a7405b806e 0x147c06488d30cb2))))) (q (q (q (q (w 0xccc4688bd31d62 0x6aa028c8c51176 0x62203bc0870142 0x1dc4698b8f074e) (w 0x29d4052851f00c6 0x2f4c46280510116 0x14645d833311a2 0x21c2d7822f0355)) (q (w 0x14b423d809e80ef 0x1d545b7879709ca 0x2e3c7fe83a70192 0x45c431807711a6) (w 0xbd446886850c66 0x9d40fd8fbc80ef 0x1e6394876d0ee6 0x2b3c3c58a7b0046))) (q (q (w 0x10343cb814d0292 0x22241d2882901ce 0x23442fb863300ee 0x451203bc2f51162) (w 0xc41c84b7098a 0x45c4638f8e810b 0x22ec0288077010a 0xccc4688bd31172)) (q (w 0x84006803b002e 0x253c373805a802f 0x2b02028c3330cb2 0x256a02dcb6714de) (w 0x16c87a8a530946 0x25bc4b08015108a 0x5600683330f46 0x1f5c2bc8c8512bd)))) (q (q (q (w 0x25bc4b08015006e 0x5600683330f46 0x5419789d91125 0x1e8c02889710d76) (w 0xccc4b0896f12aa 0x56010800d0076 0xf4c2b992371d71 0x1b9c71a80371a1e)) (q (w 0x16e1998087045e 0x2c7b380af1009 0x15e4412897b0f12 0x1aec28f87d70dee) (w 0x16c373898b006e 0x1646a9405b8666 0x1664c4833300b6 0x8dc026813d04e9))) (q (q (w 0x3bc6fd86f9073e 0x1cdc5238eb901ee 0x1f7c35c8d3d0f12 0x171c3eb87e50fb6) (w 0xdc687851f0ae6 0x21c11786e71c6a 0x238417a85f70666 0xd0c037803680b7)) (q (w 0xccc02d86e71316 0x158407e80cc80b7 0x3edc005864d11c6 0xe140a082f304aa) (w 0xe7c0ca832b070e 0x113c0f4400b801a 0x16845498bc9151e 0x1bcc4bd85d90c32)))))) (q (q (q (q (q (w 0x232435c86a90d4e 0x20dc523800b1d72 0x1f943ed87df0e6e 0x343c28f85730b8e) (w 0x8bc3738e35006e 0xccc00680870cb2 0xda005c2f50076 0x2c373898b018a)) (q (w 0x16444a805b1aa6 0xec199898912fa 0x5c00a8021001a 0x278400c831a8017) (w 0xdc2d285b3106e 0x1b9c02880350f2e 0xd61aa8333129e 0x2f745378ff3157d))) (q (q (w 0xd5428f80c90092 0x3ff428180c88093 0x1b9c01b80491402 0xd5417a8333006a) (w 0x3dc0778078806b 0x1e2c1d280e7009a 0xdc47a88a1159e 0x253c37380510f2e)) (q (w 0xbd42fb86330666 0x2b403c404986aa 0x3d9c02681eb0046 0x1e5c567878b1bf6) (w 0xcbc011cb51081a 0x18cc1aa80350092 0x84006803b0bee 0x2c00b801505ea)))) (q (q (q (w 0x126c1b88018806b 0x16cc49389ef0636 0x343c21785730b4a 0x21c1178f2b173a) (w 0x85402040198bee 0x32943cb8acf1bf6 0x10651b83a705ea 0x29bc91d8b0d0fd1)) (q (w 0x640208baf17ba 0x13439684e28033 0x3dc077878b106e 0xbd41f480e70f2e) (w 0x341c5e24041874a 0x19644ff84491392 0x18ec594404990ba 0x7f402489ef095e))) (q (q (w 0x343c2b98041175e 0x8bc7958b9d0626 0x17dc3198707010e 0x10645683a51216) (w 0x8342e480631cd9 0x1e74567878b1546 0x12665289c90f2e 0x2af42e48a5b02bd)) (q (w 0x2ebc0fe885d2016 0x10451b91030092 0x27fc00c88ad074a 0x5400580351426) (w 0x5c010803b0c66 0x560f3897c8017 0x39fc0dd81c10cb9 0x2403d91af00c6))))) (q (q (q (q (w 0x452004cbdd002a 0x2400ac21d03fa 0x8401d800d0016 0x2adc4af4009802e) (w 0x21ac64280370d76 0x20c08b813f12e2 0x2400b80210666 0x9c4010400b92de)) (q (w 0x47c6ae40198012 0x6419789711676 0x25543d1800b1126 0x24199800d12de) (w 0x21b4762897a8033 0x354c4c480c31316 0x27c407480a2806b 0x33bc5f3401d803a))) (q (q (w 0x2212020c01d048e 0xd40208a3700d6 0x4fc6a98c85006e 0x1061998083022e) (w 0x21b440289071f15 0xdc4bd88691aa6 0x22544c586e70d16 0xd5401140498666)) (q (w 0x18cc138832f0092 0x10417a803b0bee 0x8400b80090032 0x3a45ce4023801a) (w 0x20b408c8869110a 0x1e5c3cc878b0f9a 0xe942fb83e901ce 0x262402088ad04e2)))) (q (q (q (w 0x5c00480190046 0x12601d800d0042 0x27bc00f84c31739 0x28dc0248baf10d2) (w 0x8c4c488ad04e2 0x17dc00c82f50082 0x5c010800d0076 0x76c42240198012)) (q (w 0x2c65a889303fa 0x5c010800d12aa 0x321401a400b8032 0xaa00fc083022e) (w 0x7cc436807d00a6 0x25ec4348c371252 0x7c44a898b0d16 0x22c00183331312))) (q (q (w 0x1aec914814a803f 0x761998d53003a 0x27bc3f7842d02b5 0x92c0f885dd1392) (w 0x206441f8073003a 0x2b3c3e3878d101a 0x205c7b387870f06 0xccc08b8d53190a)) (q (w 0x76c42f401d8c66 0x471444f4023915e 0x82415b83e68057 0x165412240358f3e) (w 0x29c61e8785098a 0x204a020c0031242 0xac1aa9229006a 0x21a40fe80950046))))))) (q (q (q (q (q (q (w 0x7c00e832f0082 0xc045800b047e 0xccc00b80090032 0x84006803b0bee) (w 0x2e8368009813a 0x1e2439b829f14f9 0x2200bc3a70f3e 0xe1200cc00d1686)) (q (w 0x1a9c15386b90156 0x2b3c3c5883714f6 0x272417a894f0f2e 0x256c00c80130bb2) (w 0x4e004800b0d02 0x1e2c1c282a714f5 0x272c3cb83a7159e 0x1a04199800d028e))) (q (q (w 0x4c4e4800905ea 0x24340801912b6 0x6684780088027 0x1a0464e81e71375) (w 0xec00680130012 0x3e2c00b8824803b 0xd5443488731396 0x204c35489b8803f)) (q (w 0x7c4e586bb002e 0xbd40458b4306aa 0x1a044e482710d02 0x2c009801d0032) (w 0x12ac04e8009001a 0x24c03840098076 0x4e5ee81828017 0x22005c00d0015)))) (q (q (q (w 0x363c004c03b0db6 0x38c607821e802f 0x6600481bd0376 0x7642b81db114d) (w 0x48d200fc6791095 0x3c3200fc01f03b6 0x3932010c009001a 0x8e2cc8449099a)) (q (w 0x3e6a015c917006d 0x459b40358012 0x53a01dc009001a 0x425420640498012) (w 0x14e1ea867921ee 0x2a8c14a8c6f1aa1 0x8546fd87870f12 0xd400480172066))) (q (q (w 0x9d202cc02106aa 0x8dc220847700c2 0x17c35e85c71aa2 0x291c551829514f6) (w 0x1e743cf8acf106e 0xadc1f687970f36 0x17dc17a83b100b2 0xd40248fa306aa)) (q (w 0xccc75880090042 0x1660048fa10092 0x3c5ee81fd0439 0x87c01688eb023a) (w 0x6f40dd86790182 0xec02c80030072 0x5c0048333001a 0x41cc02a8036801f))))) (q (q (q (q (w 0x484464282630a2e 0x10a016d0570666 0x3443483d50cf2 0x5c1aa802d20ae) (w 0x3402940558012 0x382029c3550012 0x19e41cf887f01d2 0x84c20c80431ae2)) (q (w 0x11240118c6b006e 0xb402a80530b32 0x21c199800d06aa 0xec0049057002e) (w 0x3e840108035001e 0x11c31440238012 0xb402087750a86 0x3e840a7873906aa))) (q (q (w 0x3c01d802320ae 0x840048333006a 0x24054400f802e 0x247d7400f801e) (w 0x3e02486db001e 0x2ebc5eb81fd0b71 0x47fa00cc01906aa 0x3e3a011c4b700c6)) (q (w 0x3400c402d822e 0xd547d04019802e 0x10637380488077 0x1d5423d85230169) (w 0x1aec3c980c90e4a 0x13402f81eb1f42 0x20dc4168dfb17ee 0x1e6407b8acf0f16)))) (q (q (q (w 0x246528be70f2e 0xdc01d83a705ea 0x3c1998d7d0082 0x8601a80210012) (w 0x26c0cb81fd10d9 0xd64ba88bb12fa 0x3e004800f1af9 0x6ec3c181410455)) (q (w 0x3c1d38b370032 0x8407c800b006a 0x3400080170012 0x12aa005c0490956) (w 0x72007c0490042 0x78443f4019803e 0x784439401d90ae 0x45c00e86791096))) (q (q (w 0x5c0118f0d0032 0x240059057001a 0x1b6c0048faf001e 0x45a455980098092) (w 0x3e0048da68017 0x22da00bccbf1241 0x2400680010dd2 0x1b7c00740018036)) (q (w 0x24da00dc0010033 0x76004800d0dd2 0x600086db0035 0x45da00dc08d04c1) (w 0x7e5ae90c501ae 0x2ddc0df8173049a 0x34096810f005e 0x3c0818e7f1506)))))) (q (q (q (q (q (w 0x2c03180012066 0x370c0df4021829e 0x15c0879147038a 0x9345498bc90342) (w 0x2c000818d0cb2 0x45e4062862c805f 0x2abc6b780ff22ee 0x3c08286eb1a56)) (q (w 0x9601288f6806b 0x429c5378f132476 0xd400f81051bda 0x335200fc00f001a) (w 0x45e423083a70d76 0x348628d6f01fe 0xbc00f800f0dd6 0x4010800f1506))) (q (q (w 0x44c0df401f829e 0x7e834801e8043 0x1ba4017c0090261 0x35ea01ac01f0002) (w 0x7c37480350012 0xd600482d8803f 0x76006801d2189 0xd842928d5d22f1)) (q (w 0x118455780f1074a 0x1bac0a78d6f0c5a 0x32140058869001a 0x74000801f006a) (w 0xad400080350dd2 0x20201ac001006a 0x47898cff17ba 0x7c00480990dd2)))) (q (q (q (w 0x38e426191b4803f 0x235c316824d22f2 0x2c541814f1ade 0x401a802f0dd2) (w 0xad44a8401f803e 0x24f200fc009003e 0x7c83486810dd2 0x3c4c009401f8012)) (q (w 0x4004806d19fe 0x2c00680148027 0x5a006c0130002 0x4c00e800d0046) (w 0x7c03680010016 0x1b437490690012 0x62000c009003e 0x3a000c0010db6))) (q (q (w 0x12aa005c0010dca 0x2ea000c00b0002 0x263c004893b0dd2 0x261c180018002) (w 0x2005c2270001 0x2914000400d8222 0x4e1808000801f 0x200ac3030001)) (q (w 0xf040004017876e 0x761df80008033 0x200fc0df0001 0x5ec000402f82fa) (w 0xee0b78000806b 0x2020c1790001 0x5ac000404382ea 0x1260b18000808f))))) (q (q (q (q (w 0x2026c3bb0001 0xe54000405382ce 0x15e1cb800080ab 0x202cc39d0001) (w 0x554000405b80ea 0x1861de800080bf 0x2035c38d0001 0xe3c000406f8786)) (q (w 0x1ce63a800080e3 0x203acced0001 0x2472b4077830a 0x1e60c780008013) (w 0x203dc1910001 0x2dfc000407da09e 0x20e72180008103 0x2042c6c90001))) (q (q (w 0x3dac00040899c7e 0x2560d380008127 0x204cd0e30001 0x2eb4000409ba3ce) (w 0x27e1838000813b 0x2050c7210001 0x1eb400040a39912 0x29e5988000814b)) (q (w 0x2054c7450001 0x6bc00040ab8202 0x2be0e38000815b 0x205ac3390001) (w 0x72c00040b78392 0x2ee15d80008173 0x205ec4ff0001 0x74c00040c18fee)))) (q (q (q (w 0x3160ee80008187 0x2064c8210001 0x452c00040cb83be 0x3462878000819b) (w 0x2069c1ff0001 0x332400040d5820e 0x36627b800081af 0x202ec05d0001)) (q (w 0x31c00040db9b42 0x3761058000818f 0x206fc54f0001 0x59400040e18436) (w 0x396108800081c7 0x2073c2210001 0x89400040e99262 0x3be4d1800081db))) (q (q (w 0x2078c10d0001 0x3f4c0e2400180fe 0x15b203ec0db00fa 0x1bfc23791471926) (w 0x17c00f80190892 0x36e00f814e80ff 0x43140b686bb0ea9 0x18b41da80ff22f2)) (q (w 0x3f447859179218a 0x2bc328800d0076 0x36c8b38a83015a 0x3de0608bc881e7) (w 0xfac49b8ca31175 0x25f207cc79f0ebe 0x250c4628af701e2 0xdc07c87e52022))))))))) (q (q (q (q (q (q (q (w 0x18c8a380f70dc6 0xec06182b71e16 0x15402c839f0282 0x540f78fd080b3) (w 0x36c8b380f300b2 0x39fc53a4059829e 0x459c00f80ab0187 0x39c33b80448157)) (q (w 0x459c02c80ab0072 0xfac51f80ee808b 0x1ec428480671ec6 0x1c1428b80310a7a) (w 0x3e403980830f92 0x7c01b839f07ba 0x43146c0862c80b3 0x1c1428b917922ee))) (q (q (w 0x16405180551922 0xd47e882b71e16 0x81c00681410076 0x404c5a580ab015e) (w 0x200c36e80df003e 0x53c02291670db2 0x31454180ec808b 0x16600f80a5013e)) (q (w 0x81406c8103068d 0x15407b83dd0106 0xd47e884fd010a 0x6cc0548059005e) (w 0x136202cc7fb003e 0x17c03f846f0112 0x1640a740678892 0x1fa2022c04522ce)))) (q (q (q (w 0x2f0403c4025804a 0x1ce10a807a80b3 0x1de02c807700f1 0x1ad43be8b890149) (w 0x2f2432c80b91506 0x2a0c03b4083803e 0x21604180d480ef 0x1d743ed8001009d)) (q (w 0x1b8c01b80ef0eae 0x2146d3808300ee 0x45dc0229167166a 0x30c02280770db2) (w 0x459c022801f010a 0x1640064001829e 0x437280451506 0x3843764001829e))) (q (q (w 0x340a740458002 0x4041c041009f 0x2e14696871e810b 0x543598f430cc2) (w 0x18b2044c0c100aa 0x45e486280ff2166 0x2ec04480d522ee 0x1247e882b700b2)) (q (w 0xdc00f8219001a 0x214022800101c2 0x31c0044045829e 0x30fc0218d308113) (w 0x28e010822c813f 0x94081807b029d 0x45dc0518043187e 0x1b62000c0450002))))) (q (q (q (q (w 0x53c042800100ee 0x11603b814e804b 0x600086df0049 0x1742012c0171abd) (w 0x21600086ed019e 0x1a4437688430b9d 0x159404280d3040e 0x432780ad1fa2)) (q (w 0x36c027814f1506 0x328c37e4085808a 0x19040398ad88147 0x1a442e940739aa6) (w 0x3f4432780ad0aca 0xa403d40a5803e 0x1cc2ac89368053 0x1a443140739aa6))) (q (q (w 0x1cc45b88d11ec6 0x3e407587c90f62 0x364195839f0052 0x1ad40fc8f4300aa) (w 0x3c2c8a380a5012a 0xd47e89013056e 0x7c0278141005e 0x459c371803701be)) (q (w 0x2a034c0850002 0x451c7a1801d0302 0x16435a80b500aa 0x7c8b380df00d2) (w 0x2e0a78085009e 0x3f4401380d10331 0xc376800d0076 0x1dc001c01f0016)))) (q (q (q (w 0x3d0c8b283f880d3 0x7c09c80d1012a 0x4d40ab889680e7 0x64c03780951e86) (w 0x7bc8b3406f803a 0x3f440378055002a 0x9c04d80d90052 0x1a4006805900e6)) (q (w 0xe005801f0006 0x2e011802d112d 0x53a001c003029d 0x40279167014a) (w 0xc36c80451506 0x6f200ac0830007 0x1e461f81f901b2 0x540018219001a))) (q (q (w 0x10402c4003829e 0xd401785c4802b 0xc00080330047 0x2a0c3724001801a) (w 0x34001800100b2 0x540a74001829e 0xc3728a83009e 0x7c6c740018002)) (q (w 0x360068d8e8007 0x40ca00ac01f01ce 0xa686080278c1a 0x262c4be83430875) (w 0x254c0478890805b 0x451c866402f92a2 0x437384d88067 0xb2022c01f00be)))))) (q (q (q (q (q (w 0x382c11887c90446 0x18c5cd8d531d9a 0x2cdc017802902d2 0xcac00e8133073e) (w 0x16c00f80330dfe 0x2d447864029806e 0x18343e4879f0462 0x145c01889091c16)) (q (w 0x176c38186650ada 0x135401b8029125a 0x11400280a709a2 0x4731807f097a) (w 0x2cdc02f805b001a 0x1600f8015073e 0x16c04980b30dfd 0x35f419187928053))) (q (q (w 0x2d443cc882d20e6 0x35dc7d0802d9e1a 0x15c1cf8005003a 0xa401986ff002a) (w 0x16c000800d003e 0x76250802c800b 0x189442640299aee 0x1f9482d8b4c805b)) (q (w 0x3c341aa82232076 0x8c4468402f85ce 0xb7c2178d77005e 0x15cc06e8143005a) (w 0x182c0ae80130e32 0xdc05980670dfe 0x16c00680010dce 0xbb400a801f0bca)))) (q (q (q (w 0x41ca017c00500d6 0xd5411188130d52 0x35f435d8f0d1aee 0x3e840a182ed002a) (w 0x11406e86e7006e 0x3401986ff0026 0xbc002805b0002 0x19e41304005803e)) (q (w 0x2c01c8a750196 0x3400f800501ce 0x747d0400580fa 0x12aa009cf0d1aee) (w 0x2002c001000a 0x2c406e40158dce 0x40018005006a 0x1bd44458cfa803b))) (q (q (w 0xecc63083ed0a46 0xd540488b510d76 0x3c346be8a470f2e 0x1d6c3ab8d771f42) (w 0x30b400e8b370146 0xdc05986ff0626 0x50c373802d240e 0x17dc01d803501ba)) (q (w 0x1c402d81410002 0x1a1400f85e5000a 0x2ca46ba401d8006 0x1d643ad819b1646) (w 0xb2017cca301ea 0x14c21780dd0286 0x11cc017402d8002 0xbe01b8d771f46))))) (q (q (q (q (w 0x15cc2e781770c2d 0x2dc428b8215084a 0x1d6c05f8ad913a6 0x328c07a83550986) (w 0xbc6bb8fa120e6 0x5040748f0d006e 0x1b9c05986ff005a 0x1794001805b0002)) (q (w 0x2cdc00e8005003e 0x9c05b402d803e 0xb400080031e16 0xec405f4027803e) (w 0x35dc65180f50eb6 0x3f8c6d58bce805f 0x3e846be86bb005e 0x41cc26f8f9e805f))) (q (q (w 0xa401b8117166e 0x3e840138f0d005e 0x740168015006e 0xc00f80050282) (w 0x18c0e080dc802b 0x2c2148a7500a6 0x4001801501ce 0x4255801f000a)) (q (w 0x73401180048007 0x1ea00ac0030002 0x1400a80590c26 0x7e6c7801d8002) (w 0x3f42011c1cd0305 0xd541fd40278006 0x28c6bb8fa10eae 0x18c01b8f0d166e)))) (q (q (q (w 0x3a47e886e7056e 0xc00f80050282 0x8a014c01d0002 0x3c2c0098053008e) (w 0x7400a8029004e 0xc0028001003e 0x39fc0058a74800b 0xc002801f012e)) (q (w 0x437480010956 0x80a001c0010db6 0x10c000805b039a 0x38c0068003187e) (w 0x12ac000800301c2 0x37c07140058002 0x1400180e10002 0x387c000c0010956))) (q (q (w 0x1683480008007 0x2e00b808107e9 0x196454980710d2d 0x2006c24d1792) (w 0x3a7c00040139f5e 0x1cac35c8a4a802b 0x3dca00ec6591d72 0x2e2c00e8019210e)) (q (w 0x387c70489c91d42 0x140748001011a 0x4c32c8087002a 0x483680050db6) (w 0x7683680008033 0x6400fcd930001 0x8e36d80048033 0x9e4bb8ea115a9))))))) (q (q (q (q (q (w 0x23f42928359130d 0x350c03a883c8053 0x9c172802910e6 0xaac15286e7006e) (w 0x8c60589c9003a 0x382400c8005011a 0x7c0008e9f0002 0x6600090690dd2)) (q (w 0x35c007804d111d 0x373c04c81e2801f 0x248c1728d4316be 0x22ac63d401f9b9e) (w 0xc007801f10d2 0xa4401e400f8032 0x7e00f80cd01ca 0x31ec45980250141))) (q (q (w 0x504032402580ea 0x1c5455685170016 0x453c1938f990ae6 0x10741fa82e106fe) (w 0x9402680e5022e 0x1d436d801f1156 0x1b407a800f0006 0xe00e80190116)) (q (w 0x7400183df0035 0x483480190002 0x400d801c8007 0x5400187fb0032) (w 0x2e00b83f48007 0x272007c1f50191 0x2f400740158cea 0x3b34097400f8006)))) (q (q (q (w 0xa8c0144017806e 0x3f14605887314be 0x24f4857800f00a2 0x272437389b70a3e) (w 0x41a47d780030db6 0x26ec37480010d02 0x1a0400e8b4320d2 0x321444d400f8002)) (q (w 0x14424589cb1936 0x1b6c4e4893d215e 0x26dc28f800f0042 0x1b6c4e48b430dce) (w 0x41a400e8faf0006 0x3e00086811376 0x26e444d857b036d 0x147c00780410092))) (q (q (w 0x1b6c4e486e7136e 0xc83488e91376 0x4340867b0cfe 0x4545378088801f) (w 0xc00781bb0092 0x660dd8002801f 0x7e404f86110095 0x10c007800903ea)) (q (w 0xc00c8041187e 0x437390688013 0x1c29c800a8037 0x1e83688b300ea) (w 0x1740038a2d002d 0x6402080090036 0x3c3fd80030002 0x25ec7628988800f))))) (q (q (q (q (w 0x354c436898b100a 0x8141ee80548013 0x10c0fb820303ea 0xc00c8c3f0092) (w 0x2c00680148017 0x30fc021800103f2 0x41b2006c0030032 0x3e003800104e2)) (q (w 0x12dc61e8cc70b79 0x30e4007906d0f0a 0x1040248001001a 0x8c00180070032) (w 0x10c1398000801b 0x560018019187e 0xaa007c023001d 0xae467340098012))) (q (q (w 0x212c4e489cb1372 0x10400486811136 0x8c00791290092 0xc00c8001001a) (w 0x2a004c0011f5e 0xfc25d400b94de 0x30ec2ea80151d92 0x1243ba88150e72)) (q (w 0xc0048019187e 0xc004800b000e 0x802004c0011f5e 0x18423882630dba) (w 0x1c004800100ba 0x7e40fa8610800f 0x6461f80410086 0x30e4001400b8006)))) (q (w 0x1fec000800b05d2 0x640208009000e 0x600980230006 0x40018a6f0029) (w 0x880050956 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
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
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3817,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u82 Z901 82),Z4140,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u34 (R u1 Z1668 1) 34),(R u55 Z2606 55)⟩,⟨⟨(R u7 Z307 7),Z3936,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u18 Z1088 18),(R u98 Z1936 98),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z542,Z4008,Z542,Z542⟩,Z1267,Z2170,Z3111⟩,⟨⟨Z666,Z4073,Z666,Z666⟩,Z1445,Z2339,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z4156,Z950,Z950⟩,(R u98 Z1742 98),Z2670⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z3952,(R (R Z404 u71 71) u80 80),(R (R Z404 u71 71) u80 80)⟩,(R u7 Z1135 7),Z2019,Z2912⟩,⟨⟨Z565,Z4024,Z565,Z565⟩,(R u82 Z1322 82),Z2230,(R Z3229 u128 128)⟩,⟨⟨Z716,Z4092,Z716,Z716⟩,Z1501,Z2363,Z3620⟩⟩,⟨⟨⟨Z184,Z3900,Z184,Z184⟩,(R u82 Z997 82),(R u34 Z1811 34),Z2733⟩,⟨⟨(R u65 Z443 65),Z3970,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1199,Z2070,Z2977⟩,⟨⟨Z618,Z4040,Z618,Z618⟩,Z1381,Z2261,Z3413⟩,⟨⟨Z778,(R Z4108 u103 103),Z778,Z778⟩,Z1533,Z2448,Z3716⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3918,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1057,Z1852,Z2788⟩,⟨⟨(R Z510 u66 66),Z3987,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1226,(R u34 Z2122 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z646,Z4056,Z646,Z646⟩,Z1413,Z2307,Z3488⟩,⟨⟨Z794,Z4124,Z794,Z794⟩,Z1617,Z2537,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z907 82),Z4144,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u98 (R u65 Z1694 65) 98),Z2624⟩,⟨⟨(R u7 Z315 7),Z3940,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u82 Z1103 82),(R u98 Z1944 98),(R u55 Z2865 55)⟩,⟨⟨Z546,Z4012,Z546,Z546⟩,Z1280,(R (R Z2195 u47 47) u59 59),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z674,Z4077,Z674,Z674⟩,(R (R Z1471 u31 31) u61 61),Z2344,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z964,Z4160,Z964,Z964⟩,Z1754,Z2690⟩,⟨⟨(R u1 Z411 1),Z3957,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u55 (R u7 Z1145 7) 55),Z2034,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z593,Z4028,Z593,Z593⟩,(R u82 Z1329 82),Z2240,Z3321⟩,⟨⟨(R Z721 u80 80),Z4096,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1506,Z2368,Z3637⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3905,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1007 82),Z1824,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z450 65),Z3975,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1211,Z2086,Z2997⟩,⟨⟨Z624,Z4044,Z624,Z624⟩,Z1394,Z2267,Z3432⟩,⟨⟨Z782,(R Z4112 u103 103),Z782,Z782⟩,Z1538,(R (R Z2459 u47 47) u64 64),Z3724⟩⟩,⟨⟨⟨Z262,Z3923,Z262,Z262⟩,Z1065,Z1886,Z2802⟩,⟨⟨Z522,(R Z3993 u103 103),Z522,Z522⟩,Z1231,(R u34 Z2135 34),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z651,Z4060,Z651,Z651⟩,Z1427,(R Z2324 u111 111),Z3496⟩,⟨⟨Z830,Z4128,Z830,Z830⟩,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z914 82),Z4148,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u98 Z1730 98),(R u123 Z2634 123)⟩,⟨⟨Z353,Z3944,Z353,Z353⟩,(R u82 Z1113 82),(R u55 Z1964 55),Z2901⟩,⟨⟨Z551,Z4016,Z551,Z551⟩,Z1287,(R u123 Z2206 123),Z3220⟩,⟨⟨Z702,Z4081,Z702,Z702⟩,Z1490,Z2351,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z970,Z4164,Z970,Z970⟩,Z1781,Z2699⟩,⟨⟨(R u1 Z421 1),Z3961,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2054,(R u123 Z2942 123)⟩,⟨⟨Z605,Z4032,Z605,Z605⟩,Z1337,Z2250,Z3328⟩,⟨⟨(R u7 Z735 7),Z4100,(R u7 Z735 7),(R u7 Z735 7)⟩,Z1514,Z2374,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3909,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z1011 82),(R u98 Z1829 98),Z2753⟩,⟨⟨Z471,Z3979,Z471,Z471⟩,Z1215,Z2097,Z3010⟩,⟨⟨Z628,Z4048,Z628,Z628⟩,Z1399,Z2271,Z3452⟩,⟨⟨Z786,Z4116,Z786,Z786⟩,Z1542,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3737⟩⟩,⟨⟨⟨Z281,Z3927,Z281,Z281⟩,Z1074,Z1905,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z529,Z3997,Z529,Z529⟩,Z1242,(R u98 Z2151 98),Z3087⟩,⟨⟨Z656,Z4064,Z656,Z656⟩,Z1436,(R (R Z2328 u111 111) u125 125),Z3521⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4132,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R (R Z1653 u80 80) u95 95),(R u98 (R u82 Z2583 82) 98),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z4152,Z926,Z926⟩,(R u98 Z1736 98),Z2647⟩,⟨⟨Z395,Z3948,Z395,Z395⟩,(R u82 Z1120 82),(R u55 (R u7 Z1977 7) 55),(R Z2908 u119 119)⟩,⟨⟨Z558,Z4020,Z558,Z558⟩,(R u18 Z1299 18),Z2224,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z706,Z4085,Z706,Z706⟩,(R (R Z1497 u95 95) u125 125),Z2358,Z3615⟩⟩,⟨⟨⟨Z172,Z3895,Z172,Z172⟩,(R u18 Z981 18),(R Z1795 u103 103),Z2706⟩,⟨⟨(R u65 Z434 65),Z3965,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,(R Z2059 u103 103),Z2965⟩,⟨⟨(R Z614 u80 80),Z4036,(R Z614 u80 80),(R Z614 u80 80)⟩,(R (R Z1363 u31 31) u59 59),Z2255,Z3341⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z4104 u103 103),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,Z1528,Z2378,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3914,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1046,(R u98 Z1839 98),Z2781⟩,⟨⟨Z489,Z3983,Z489,Z489⟩,Z1222,Z2114,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z634,Z4052,Z634,Z634⟩,Z1404,(R (R Z2297 u47 47) u61 61),Z3462⟩,⟨⟨Z790,Z4120,Z790,Z790⟩,Z1548,Z2488,Z3756⟩⟩,⟨⟨⟨Z293,Z3931,Z293,Z293⟩,(R u18 Z1081 18),(R u34 Z1918 34),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z533,Z4004,Z533,Z533⟩,Z1256,(R u98 Z2160 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z660,Z4068,Z660,Z660⟩,Z1440,Z2332,Z3553⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4136,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u55 Z2595 55),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3820,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z902 82),Z4141,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u34 (R u1 Z1669 1) 34),(R u55 Z2607 55)⟩,⟨⟨(R u7 Z308 7),Z3937,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u18 Z1089 18),(R u98 Z1937 98),(R u55 Z2829 55)⟩,⟨⟨Z543,Z4009,Z543,Z543⟩,Z1268,Z2174,Z3113⟩,⟨⟨Z669,Z4074,Z669,Z669⟩,Z1447,Z2341,Z3574⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3863,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z960,Z4157,Z960,Z960⟩,(R u98 (R Z1745 u66 66) 98),Z2678⟩,⟨⟨(R Z405 u80 80),Z3954,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u55 Z1136 55),Z2020,Z2922⟩,⟨⟨Z584,Z4025,Z584,Z584⟩,(R u82 Z1323 82),Z2231,Z3317⟩,⟨⟨(R Z718 u80 80),Z4093,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1502,Z2364,Z3632⟩⟩,⟨⟨⟨Z185,Z3901,Z185,Z185⟩,(R u82 Z998 82),(R u34 Z1812 34),Z2736⟩,⟨⟨(R u65 Z446 65),Z3971,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1200,Z2076,Z2978⟩,⟨⟨Z620,Z4041,Z620,Z620⟩,(R u123 Z1382 123),Z2262,Z3417⟩,⟨⟨Z779,(R Z4109 u103 103),Z779,Z779⟩,Z1534,Z2450,Z3718⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3919,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1058,Z1866,Z2793⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,Z1227,(R u34 Z2125 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z647,Z4057,Z647,Z647⟩,Z1423,Z2309,Z3489⟩,⟨⟨Z795,Z4125,Z795,Z795⟩,Z1618,Z2538,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z909 82),Z4145,(R u82 Z909 82),(R u82 Z909 82)⟩,(R u98 (R u65 Z1695 65) 98),(R u123 Z2628 123)⟩,⟨⟨(R u7 Z318 7),Z3941,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u82 Z1107 82),(R u98 Z1948 98),(R u55 Z2866 55)⟩,⟨⟨Z547,Z4013,Z547,Z547⟩,Z1283,(R (R Z2196 u47 47) u59 59),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z675,Z4078,Z675,Z675⟩,(R (R Z1473 u31 31) u61 61),Z2345,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z965,Z4161,Z965,Z965⟩,Z1763,Z2691⟩,⟨⟨(R u1 Z414 1),Z3958,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u55 (R u7 Z1148 7) 55),Z2051,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z594,Z4029,Z594,Z594⟩,(R u82 Z1331 82),Z2242,Z3323⟩,⟨⟨(R Z723 u80 80),Z4097,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1508,Z2369,Z3639⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3906 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1008 82),(R u98 Z1826 98),(R Z2749 u119 119)⟩,⟨⟨(R u65 Z452 65),Z3976,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1212,Z2089,Z2998⟩,⟨⟨Z625,Z4045,Z625,Z625⟩,Z1395,Z2268,Z3434⟩,⟨⟨Z783,(R Z4113 u103 103),Z783,Z783⟩,Z1539,(R (R Z2460 u47 47) u64 64),Z3730⟩⟩,⟨⟨⟨Z275,Z3924,Z275,Z275⟩,Z1069,Z1898,Z2804⟩,⟨⟨Z524,(R Z3994 u103 103),Z524,Z524⟩,Z1234,(R u34 Z2137 34),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z652,Z4061,Z652,Z652⟩,Z1428,(R (R Z2325 u111 111) u125 125),Z3498⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4129,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z4149,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R u98 Z1731 98),(R u123 Z2635 123)⟩,⟨⟨(R u7 Z363 7),Z3945,(R u7 Z363 7),(R u7 Z363 7)⟩,(R u82 Z1114 82),(R u55 (R u7 Z1968 7) 55),Z2904⟩,⟨⟨Z555,Z4017,Z555,Z555⟩,Z1288,(R u123 Z2216 123),Z3221⟩,⟨⟨Z703,Z4082,Z703,Z703⟩,(R Z1494 u95 95),Z2354,Z3596⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3878,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u18 Z971 18),Z4165,(R u18 Z971 18),(R u18 Z971 18)⟩,Z1782,Z2700⟩,⟨⟨(R u1 Z423 1),Z3962,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2055,Z2947⟩,⟨⟨Z607,Z4033,Z607,Z607⟩,Z1341,Z2252,Z3333⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4101,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1515,Z2375,Z3656⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3911,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1012 82),(R u98 Z1836 98),Z2755⟩,⟨⟨(R Z484 u2 2),Z3980,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1216,Z2102,Z3012⟩,⟨⟨Z630,Z4049,Z630,Z630⟩,Z1400,Z2273,Z3456⟩,⟨⟨Z787,Z4117,Z787,Z787⟩,Z1545,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3739⟩⟩,⟨⟨⟨Z287,(R Z3928 u103 103),Z287,Z287⟩,Z1075,(R u34 Z1906 34),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z530,Z3998,Z530,Z530⟩,Z1247,(R u98 Z2154 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z657,Z4065,Z657,Z657⟩,Z1437,Z2329,Z3524⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4133,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z940,Z4153,Z940,Z940⟩,(R u98 Z1737 98),Z2652⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R Z3949 u103 103),(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,(R u82 Z1121 82),Z2011,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z559,Z4021,Z559,Z559⟩,Z1311,Z2226,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z707,Z4086,Z707,Z707⟩,(R Z1498 u125 125),Z2359,Z3616⟩⟩,⟨⟨⟨Z174,Z3896,Z174,Z174⟩,(R u18 Z983 18),Z1799,(R u55 Z2712 55)⟩,⟨⟨(R u65 Z437 65),Z3966,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1191,(R Z2060 u103 103),Z2966⟩,⟨⟨Z615,Z4037,Z615,Z615⟩,(R (R Z1364 u31 31) u59 59),Z2256,Z3384⟩,⟨⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R Z4105 u103 103),(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111)⟩,Z1529,Z2379,Z3697⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3915,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1051,(R u98 Z1840 98),Z2782⟩,⟨⟨Z491,Z3984,Z491,Z491⟩,Z1223,Z2115,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z637,(R Z4053 u103 103),Z637,Z637⟩,Z1406,(R (R Z2299 u47 47) u61 61),Z3463⟩,⟨⟨Z791,Z4121,Z791,Z791⟩,Z1551,Z2499,Z3758⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3933,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1082 18),(R u34 Z1922 34),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z536,Z4005,Z536,Z536⟩,Z1259,(R u98 Z2161 98),(R u123 Z3101 123)⟩,⟨⟨Z663,Z4069,Z663,Z663⟩,Z1442,Z2333,Z3559⟩,⟨⟨(R u18 Z890 18),Z4137,(R u18 Z890 18),(R u18 Z890 18)⟩,Z1659,Z2598,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z903 82),Z4142,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u98 (R u65 Z1689 65) 98),(R u55 Z2613 55)⟩,⟨⟨(R u7 Z309 7),Z3938,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u18 Z1094 18),(R u98 Z1942 98),Z2859⟩,⟨⟨Z544,Z4010,Z544,Z544⟩,Z1273,(R (R Z2191 u47 47) u59 59),(R Z3123 u128 128)⟩,⟨⟨Z670,Z4075,Z670,Z670⟩,(R (R Z1469 u31 31) u61 61),Z2342,Z3575⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z961,Z4158,Z961,Z961⟩,Z1746,Z2679⟩,⟨⟨Z406,Z3955,Z406,Z406⟩,(R u55 (R u7 Z1139 7) 55),Z2021,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z588,Z4026,Z588,Z588⟩,(R u82 Z1325 82),Z2233,Z3318⟩,⟨⟨(R Z719 u80 80),Z4094,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1503,Z2365,Z3633⟩⟩,⟨⟨⟨Z186,Z3902,Z186,Z186⟩,(R u82 Z999 82),(R u34 Z1813 34),Z2745⟩,⟨⟨(R u65 Z447 65),Z3972,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1205,Z2080,Z2991⟩,⟨⟨Z621,Z4042,Z621,Z621⟩,(R u123 Z1387 123),Z2265,Z3424⟩,⟨⟨Z780,(R Z4110 u103 103),Z780,Z780⟩,Z1535,(R (R Z2456 u47 47) u64 64),Z3719⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3921,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1063,Z1867,Z2794⟩,⟨⟨Z518,Z3990,Z518,Z518⟩,Z1228,(R u34 Z2128 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z648,Z4058,Z648,Z648⟩,Z1425,Z2311,Z3491⟩,⟨⟨Z796,Z4126,Z796,Z796⟩,(R Z1627 u31 31),Z2539,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z910 82),Z4146,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u34 Z1719 34),(R u123 Z2629 123)⟩,⟨⟨(R u7 Z320 7),Z3942,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u82 Z1108 82),(R u98 Z1949 98),(R u55 Z2869 55)⟩,⟨⟨Z548,Z4014,Z548,Z548⟩,Z1285,(R u123 Z2199 123),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z694,(R Z4079 u103 103),Z694,Z694⟩,Z1478,Z2348,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z966,Z4162,Z966,Z966⟩,Z1764,Z2692⟩,⟨⟨(R u1 Z417 1),Z3959,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1156,Z2052,(R u123 Z2940 123)⟩,⟨⟨Z599,Z4030,Z599,Z599⟩,(R u82 Z1332 82),Z2243,Z3325⟩,⟨⟨Z724,Z4098,Z724,Z724⟩,Z1510,Z2370,Z3641⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3907,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1009 82),(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z455,Z3977,Z455,Z455⟩,Z1213,Z2091,Z3003⟩,⟨⟨Z626,Z4046,Z626,Z626⟩,Z1397,Z2269,Z3437⟩,⟨⟨Z784,Z4114,Z784,Z784⟩,Z1540,Z2472,Z3733⟩⟩,⟨⟨⟨Z276,Z3925,Z276,Z276⟩,Z1070,(R Z1900 u103 103),Z2805⟩,⟨⟨Z525,Z3995,Z525,Z525⟩,Z1235,(R u98 Z2145 98),(R u123 Z3068 123)⟩,⟨⟨Z653,Z4062,Z653,Z653⟩,Z1432,(R (R Z2326 u111 111) u125 125),Z3505⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4130,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3771⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3849,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z917,Z4150,Z917,Z917⟩,(R u98 Z1732 98),(R u123 Z2640 123)⟩,⟨⟨Z391,Z3946,Z391,Z391⟩,(R u82 Z1115 82),(R u55 Z1970 55),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z556,Z4018,Z556,Z556⟩,(R u18 Z1293 18),(R Z2218 u111 111),Z3223⟩,⟨⟨Z704,Z4083,Z704,Z704⟩,(R (R Z1495 u95 95) u125 125),Z2356,Z3613⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R u18 Z972 18),Z4166,(R u18 Z972 18),(R u18 Z972 18)⟩,(R Z1793 u103 103),(R u55 Z2701 55)⟩,⟨⟨(R u1 Z424 1),Z3963,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2056,(R u123 Z2953 123)⟩,⟨⟨(R Z612 u80 80),Z4034,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1344,Z2253,Z3337⟩,⟨⟨(R (R (R Z771 u71 71) u80 80) u95 95),Z4102,(R (R (R Z771 u71 71) u80 80) u95 95),(R (R (R Z771 u71 71) u80 80) u95 95)⟩,Z1516,Z2376,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3912,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1023,(R u98 Z1837 98),Z2762⟩,⟨⟨Z486,Z3981,Z486,Z486⟩,Z1217,Z2103,Z3013⟩,⟨⟨Z632,Z4050,Z632,Z632⟩,Z1401,Z2276,Z3458⟩,⟨⟨Z788,Z4118,Z788,Z788⟩,Z1546,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨Z288,Z3929,Z288,Z288⟩,Z1076,(R u34 Z1911 34),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z531,Z3999,Z531,Z531⟩,Z1248,(R u98 Z2157 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z658,Z4066,Z658,Z658⟩,Z1438,Z2330,Z3525⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4134,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z948,Z4154,Z948,Z948⟩,(R u98 Z1739 98),Z2655⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z3950,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,Z1129,Z2013,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z562,(R Z4022 u103 103),Z562,Z562⟩,(R u82 Z1316 82),Z2228,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z714,Z4090,Z714,Z714⟩,(R (R Z1499 u95 95) u125 125),Z2361,Z3618⟩⟩,⟨⟨⟨Z175,Z3897,Z175,Z175⟩,(R u18 Z985 18),(R u34 Z1800 34),(R u55 Z2713 55)⟩,⟨⟨(R u65 Z440 65),Z3968,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1196,Z2064,Z2968⟩,⟨⟨(R Z616 u80 80),(R Z4038 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R Z1366 u31 31) u59 59),Z2257,Z3385⟩,⟨⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),(R Z4106 u103 103),(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111)⟩,Z1530,Z2380,Z3703⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3916,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1052,(R u98 Z1841 98),Z2783⟩,⟨⟨Z497,Z3985,Z497,Z497⟩,Z1224,Z2117,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z638,Z4054,Z638,Z638⟩,Z1407,(R (R Z2300 u47 47) u61 61),Z3465⟩,⟨⟨Z792,Z4122,Z792,Z792⟩,Z1552,Z2511,Z3759⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3934,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1083 18),(R u34 Z1924 34),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z539,Z4006,Z539,Z539⟩,Z1260,(R u98 Z2163 98),(R u123 Z3105 123)⟩,⟨⟨Z664,Z4070,Z664,Z664⟩,Z1443,Z2335,Z3560⟩,⟨⟨(R u18 Z894 18),Z4138,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u34 (R u1 Z1663 1) 34),(R u55 Z2600 55),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z906 82),Z4143,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u98 (R u65 Z1692 65) 98),(R u123 Z2622 123)⟩,⟨⟨(R u7 Z310 7),Z3939,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u18 Z1095 18),(R u98 Z1943 98),(R u55 Z2860 55)⟩,⟨⟨Z545,Z4011,Z545,Z545⟩,Z1274,(R (R Z2193 u47 47) u59 59),Z3177⟩,⟨⟨Z671,Z4076,Z671,Z671⟩,(R (R Z1470 u31 31) u61 61),Z2343,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z962,Z4159,Z962,Z962⟩,Z1751,Z2680⟩,⟨⟨(R u1 Z408 1),Z3956,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u55 Z1142 55),Z2031,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z590,Z4027,Z590,Z590⟩,(R u82 Z1328 82),Z2235,Z3319⟩,⟨⟨(R Z720 u80 80),Z4095,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1504,Z2367,Z3635⟩⟩,⟨⟨⟨Z187,Z3903,Z187,Z187⟩,(R u82 Z1000 82),(R u34 Z1815 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z449 65),Z3974,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1210,Z2083,Z2992⟩,⟨⟨Z622,Z4043,Z622,Z622⟩,(R Z1388 u95 95),Z2266,Z3427⟩,⟨⟨Z781,(R Z4111 u103 103),Z781,Z781⟩,Z1536,(R (R Z2458 u47 47) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3922,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1064,Z1875,Z2795⟩,⟨⟨Z519,Z3992,Z519,Z519⟩,Z1229,(R u34 Z2131 34),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z650,Z4059,Z650,Z650⟩,Z1426,(R (R Z2323 u111 111) u125 125),Z3495⟩,⟨⟨Z797,Z4127,Z797,Z797⟩,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z912 82),Z4147,(R u82 Z912 82),(R u82 Z912 82)⟩,(R u34 (R Z1729 u2 2) 34),Z2630⟩,⟨⟨(R u7 Z323 7),Z3943,(R u7 Z323 7),(R u7 Z323 7)⟩,(R u82 Z1109 82),(R u55 Z1961 55),Z2898⟩,⟨⟨Z550,Z4015,Z550,Z550⟩,Z1286,(R u123 Z2204 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z695,(R Z4080 u103 103),Z695,Z695⟩,Z1481,Z2349,Z3593⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z967,Z4163,Z967,Z967⟩,Z1769,Z2697⟩,⟨⟨(R u1 Z420 1),Z3960,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1177 u95 95) u119 119),Z2053,(R u123 Z2941 123)⟩,⟨⟨Z601,Z4031,Z601,Z601⟩,(R u82 Z1334 82),Z2247,Z3327⟩,⟨⟨(R u7 Z729 7),Z4099,(R u7 Z729 7),(R u7 Z729 7)⟩,Z1513,Z2371,Z3644⟩⟩,⟨⟨⟨Z194,Z3908,Z194,Z194⟩,(R u82 Z1010 82),(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z459,Z3978,Z459,Z459⟩,Z1214,Z2094,Z3004⟩,⟨⟨Z627,Z4047,Z627,Z627⟩,Z1398,Z2270,Z3439⟩,⟨⟨Z785,Z4115,Z785,Z785⟩,Z1541,(R (R Z2482 u111 111) u128 128),Z3735⟩⟩,⟨⟨⟨Z277,Z3926,Z277,Z277⟩,Z1072,(R Z1901 u103 103),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z528,Z3996,Z528,Z528⟩,Z1236,(R u98 Z2148 98),Z3071⟩,⟨⟨Z654,Z4063,Z654,Z654⟩,Z1433,(R Z2327 u125 125),Z3510⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4131,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1643,(R u98 (R u82 Z2577 82) 98),Z3773⟩⟩⟩,⟨⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z922,Z4151,Z922,Z922⟩,(R u98 Z1735 98),(R Z2643 u119 119)⟩,⟨⟨Z392,Z3947,Z392,Z392⟩,(R u82 Z1119 82),(R u55 (R u7 Z1974 7) 55),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z557,Z4019,Z557,Z557⟩,(R u18 Z1297 18),Z2223,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z705,Z4084,Z705,Z705⟩,(R (R Z1496 u95 95) u125 125),Z2357,Z3614⟩⟩,⟨⟨⟨Z147,Z3881,Z147,Z147⟩,⟨(R u18 Z974 18),Z4167,(R u18 Z974 18),(R u18 Z974 18)⟩,(R Z1794 u103 103),(R u55 Z2704 55)⟩,⟨⟨(R u1 Z426 1),Z3964,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1182,Z2057,(R Z2963 u125 125)⟩,⟨⟨(R Z613 u80 80),Z4035,(R Z613 u80 80),(R Z613 u80 80)⟩,(R Z1362 u31 31),Z2254,Z3339⟩,⟨⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R Z4103 u103 103),(R (R (R Z772 u71 71) u80 80) u111 111),(R (R (R Z772 u71 71) u80 80) u111 111)⟩,Z1527,Z2377,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3913,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1038,(R u98 Z1838 98),Z2776⟩,⟨⟨Z488,Z3982,Z488,Z488⟩,Z1218,Z2112,Z3015⟩,⟨⟨Z633,Z4051,Z633,Z633⟩,Z1403,Z2285,Z3460⟩,⟨⟨Z789,Z4119,Z789,Z789⟩,Z1547,(R (R Z2487 u80 80) u128 128),Z3745⟩⟩,⟨⟨⟨Z289,Z3930,Z289,Z289⟩,(R u18 Z1077 18),(R u34 Z1916 34),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z532,Z4000,Z532,Z532⟩,Z1251,(R u98 Z2158 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z659,(R Z4067 u103 103),Z659,Z659⟩,Z1439,Z2331,Z3546⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4135,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2594,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z949,Z4155,Z949,Z949⟩,(R u98 Z1740 98),Z2656⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z3951,(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,Z1130,Z2016,(R Z2911 u128 128)⟩,⟨⟨Z564,Z4023,Z564,Z564⟩,(R u82 Z1319 82),Z2229,(R Z3228 u125 125)⟩,⟨⟨Z715,Z4091,Z715,Z715⟩,Z1500,Z2362,Z3619⟩⟩,⟨⟨⟨Z176,Z3899,Z176,Z176⟩,Z995,(R u34 Z1810 34),Z2732⟩,⟨⟨(R u65 Z441 65),(R Z3969 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1197,Z2067,Z2969⟩,⟨⟨(R Z617 u80 80),Z4039,(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R Z1367 u31 31) u59 59),Z2258,Z3412⟩,⟨⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R Z4107 u103 103),(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,Z1532,Z2435,Z3706⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3917,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1053,Z1850,Z2787⟩,⟨⟨Z498,Z3986,Z498,Z498⟩,Z1225,(R u34 Z2119 34),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z645,Z4055,Z645,Z645⟩,Z1412,(R (R Z2302 u47 47) u61 61),Z3467⟩,⟨⟨Z793,Z4123,Z793,Z793⟩,Z1606,Z2525,Z3760⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3935,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u18 Z1087 18),(R u98 Z1932 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z541,Z4007,Z541,Z541⟩,Z1262,Z2166,(R u123 Z3106 123)⟩,⟨⟨Z665,Z4072,Z665,Z665⟩,Z1444,Z2337,Z3564⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4139,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u34 (R u1 Z1666 1) 34),(R u55 Z2601 55),Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
