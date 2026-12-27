import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133050571571216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876149) (lf 680003) (lf 129207784521898)) (node (node (lf 1187857) (lf 12885426211) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 5436465223) (lf 139104664576213)) (node (node (lf 7896026205551422750854) (lf 133053390143546) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3825639445) (lf 66526963769431) (lf 3408159)) (node (node (lf 2214846487) (lf 15435874405) (lf 2214846487) (lf 2214846487)) (lf 1414162721943142426) (lf 1585320401323098144) (lf 3539291))) (node (node (node (lf 4765048839) (lf 128653061865496) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 98531217785703672605851654) (lf 925799)) (node (node (lf 3422773267) (lf 16241279011) (lf 3422773267) (lf 3422773267)) (lf 62125695688721) (lf 63227757748243) (lf 1693419988130136120)) (node (node (lf 828750302635262088) (lf 639043) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339772796951) (lf 121510733439179) (lf 3211569)) (node (node (lf 18143888220177) (lf 131957099724906) (lf 18143888220177) (lf 18143888220177)) (lf 35738221977629) (lf 893029) (lf 3342697))) (node (node (node (lf 1138699) (lf 15369207836) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 15638012103) (lf 7583965233)) (node (node (lf 10182981059645284720658) (lf 126455514972206) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132504104607917) (lf 1089988771796639890) (lf 139104664395965)) (node (node (lf 120407060603027) (lf 15704342606) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 53332555767837) (lf 3350935)) (node (lf 88521223381137) (lf 139100905971869) (lf 127558852821158) (lf 3375481))) (node (node (node (lf 95118293049483) (lf 119857371365406) (lf 95118293049483) (lf 95118293049483)) (lf 3020251149) (lf 1679437) (lf 134156727894226)) (node (node (lf 47830836371463) (lf 128655075131446) (lf 47830836371463) (lf 47830836371463)) (lf 92487031319405306755432466) (lf 16443416725) (lf 3449251)) (node (node (lf 103914386186389) (lf 14630559834) (lf 103914386186389) (lf 103914386186389)) (lf 101717107875993) (lf 123709890928797) (lf 3342667)) (node (lf 811043) (lf 35738222010417) (lf 8855486620552901755048) (lf 83572547584016)))) (node (node (node (node (lf 1204363) (lf 86871619387416) (lf 1204363) (lf 1204363)) (lf 56628540153895) (lf 696397) (lf 139104396091627)) (node (node (lf 792721505079361672) (lf 14362001443) (lf 792721505079361672) (lf 792721505079361672)) (lf 401455) (lf 647239) (lf 139104933028021)) (node (node (lf 84628054252200188107210760) (lf 12885540928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622771) (lf 66526963769429) (lf 3178789)) (node (node (lf 87971601793174) (lf 16107044965) (lf 87971601793174) (lf 87971601793174)) (lf 12550824107) (lf 15101296800) (lf 3408225))) (node (node (node (lf 11208417415) (lf 138548666662936) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 127008023044231) (lf 876623)) (node (node (lf 10403094675) (lf 16912449571) (lf 10403094675) (lf 10403094675)) (lf 62126769446929) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 32437539397651) (lf 827459) (lf 32437539397651) (lf 32437539397651)) (lf 1396146674501828630) (lf 120960977617050) (lf 3309875)) (node (node (lf 53328528777233) (lf 133057014022256) (lf 53328528777233) (lf 53328528777233)) (lf 68723839311901) (lf 1941733) (lf 3285391))) (node (node (node (lf 614411) (lf 133051376877596) (lf 614411) (lf 614411)) (lf 58827831894059) (lf 1663051) (lf 132506990739632)) (node (node (lf 99516339658901) (lf 136351119769646) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 6241820755) (lf 139104597278908)) (node (node (lf 120407194820747) (lf 16912449614) (lf 120407194820747) (lf 120407194820747)) (lf 35737953558553) (lf 105180088500219139439820828) (lf 3506497)) (node (lf 123705863938193) (lf 1581243) (lf 66528037642343) (lf 3473785))) (node (node (node (lf 918828891648401546) (lf 126454441230366) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315267629) (lf 6241787981) (lf 2007157)) (node (node (lf 87421443301523) (lf 138550679928886) (lf 87421443301523) (lf 87421443301523)) (lf 133603213631667) (lf 1540279456911474710) (lf 3211535)) (node (node (lf 103914386137229) (lf 131956025983066) (lf 103914386137229) (lf 103914386137229)) (lf 136902151184565) (lf 139103053717661) (lf 3293523)) (node (lf 1859747) (lf 1441187618913452064) (lf 7315742795) (lf 95667175669776)))) (node (node (node (node (lf 1105927) (lf 105563317338136) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 1876169) (lf 139104127639725)) (node (node (lf 96767761850504) (lf 15033172003) (lf 96767761850504) (lf 96767761850504)) (lf 97318524510375) (lf 53331750412305) (lf 9298276040563618513076)) (node (node (lf 101715631349911) (lf 12885729344) (lf 101715631349911) (lf 101715631349911)) (lf 12685090997) (lf 66526963769369) (lf 3309861)) (node (node (lf 35736342749213) (lf 16644874360) (lf 35736342749213) (lf 35736342749213)) (lf 1548349) (lf 1859683) (lf 3539297))) (node (node (node (lf 84122371432583) (lf 100066027552796) (lf 84122371432583) (lf 84122371432583)) (lf 11879653543) (lf 5436416071) (lf 647215)) (node (node (lf 12013723795) (lf 105564793733166) (lf 12013723795) (lf 12013723795)) (lf 132503030849709) (lf 133605361361107) (lf 2072701)) (node (node (lf 32437673615379) (lf 16643981379) (lf 32437673615379) (lf 32437673615379)) (lf 101717107957927) (lf 1810525) (lf 3506487)) (node (node (lf 53330676293657) (lf 138554706460786) (lf 53330676293657) (lf 53330676293657)) (lf 103916399599773) (lf 7047274535) (lf 3391859))) (node (node (node (lf 11476770955) (lf 10940039198) (lf 11476770955) (lf 11476770955)) (lf 129204227498123) (lf 99740291179273090748661770) (lf 64329148424243)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 5973385237) (lf 3187075)) (node (node (lf 8043618172539944263826) (lf 15369683030) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35737953542169) (lf 139103322218715) (lf 3195205)) (node (lf 123708011454617) (lf 1532087) (lf 132506789404873) (lf 3219847))) (node (node (node (lf 5301854225) (lf 136350046027806) (lf 5301854225) (lf 5301854225)) (lf 12684992683) (lf 14832738507) (lf 68727597867093)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 8929061901273753084066) (lf 14430126278) (lf 3211543)) (node (node (lf 8117288054694580748428) (lf 15033213024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136902151184537) (lf 9298167940976811344028) (lf 3424599)) (node (lf 1384611) (lf 12953526449) (lf 130307900334283) (lf 9664225296)))) (node (node (node (node (lf 319495) (lf 119856968712216) (lf 319495) (lf 319495)) (lf 127005338427527) (lf 125358554317000) (lf 132507057627309)) (node (node (lf 1812111379) (lf 15704342563) (lf 1812111379) (lf 1812111379)) (lf 96768768688294) (lf 1728595) (lf 2039929)) (node (node (lf 720660063086346376) (lf 131954281152576) (lf 720660063086346376) (lf 720660063086346376)) (lf 16443220149) (lf 1558296054712647754) (lf 3424553)) (node (node (lf 53328528793625) (lf 131956831289446) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311931) (lf 1089997568963535010) (lf 3178857))) (node (node (node (lf 110511187435657) (lf 10469621788) (lf 110511187435657) (lf 110511187435657)) (lf 12416589993) (lf 5436416009) (lf 7584194641)) (node (node (lf 14161436819) (lf 119858445107246) (lf 14161436819) (lf 14161436819)) (lf 106114751783057) (lf 120410953375891) (lf 1711436585662906428)) (node (node (lf 85232590957988797898440714) (lf 15033172046) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12282388631) (lf 53332555816989) (lf 3440955)) (node (lf 88521357598865) (lf 139101174472885) (lf 128108608643239) (lf 3277173))) (node (node (node (lf 13624500363) (lf 105563719991326) (lf 13624500363) (lf 13624500363)) (lf 6862972516324592599178) (lf 129207314768011) (lf 1666395090623021106)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 63225878470707) (lf 16443416787) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 133055269191766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974297) (lf 139103053766861) (lf 3342661)) (node (lf 1335331) (lf 1499295) (lf 136905372803273) (lf 3441021))) (node (node (node (lf 3154370567) (lf 12214255651) (lf 3154370567) (lf 3154370567)) (lf 15906250925) (lf 14832738445) (lf 112434676557187076642734132)) (node (node (lf 118209782145171) (lf 15369453626) (lf 118209782145171) (lf 118209782145171)) (lf 3825639475) (lf 118211594469526) (lf 3244315)) (node (node (lf 8117414157133615890572) (lf 131956428636256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1531963) (lf 1843297) (lf 3359067)) (node (lf 1482921) (lf 106115557171361) (lf 129758144512202) (lf 123154966773776))))) (node (node (node (node (node (lf 1138823) (lf 136349106503696) (lf 1138823) (lf 1138823)) (lf 1026919682631073954) (lf 811075) (lf 1941613)) (node (node (lf 1140957193) (lf 12886237248) (lf 1140957193) (lf 1140957193)) (lf 1433647) (lf 663631) (lf 139104664576181)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (lf 7852204085) (lf 53332287348761) (lf 3440927)) (node (node (lf 2080595991) (lf 15436914790) (lf 2080595991) (lf 2080595991)) (lf 12685107371) (lf 1585320401323032608) (lf 3244381))) (node (node (node (lf 10134560903) (lf 131951596797976) (lf 10134560903) (lf 10134560903)) (lf 3288670247) (lf 127008023060679) (lf 925775)) (node (node (lf 5570256915) (lf 16241680498) (lf 5570256915) (lf 5570256915)) (lf 62126769446957) (lf 63228026183699) (lf 1693419987324829752)) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 120410684874907) (lf 3244337)) (node (node (lf 35736342732825) (lf 133056611369066) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 958565) (lf 3244397))) (node (node (node (lf 106507) (lf 126454307012636) (lf 106507) (lf 106507)) (lf 15637749897) (lf 13490512009) (lf 132507057856689)) (node (node (lf 10182981059645553156114) (lf 128654538260526) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030833297) (lf 1089990970819895442) (lf 139104127525053)) (node (node (lf 120407060603019) (lf 16107044942) (lf 120407060603019) (lf 120407060603019)) (lf 35737953558581) (lf 68725987057741) (lf 3375425)) (node (lf 106113677893785) (lf 139100905906333) (lf 127558852591782) (lf 3408249))) (node (node (node (lf 95118293082253) (lf 123155906297886) (lf 95118293082253) (lf 95118293082253)) (lf 7315234859) (lf 5436448843) (lf 134156727894194)) (node (node (lf 47832447049751) (lf 131953610063926) (lf 47832447049751) (lf 47832447049751)) (lf 133602945179827) (lf 1098999269653364884) (lf 3514795)) (node (node (lf 103914386186381) (lf 15369715802) (lf 103914386186381) (lf 103914386186381)) (lf 136901614297257) (lf 139103322218701) (lf 3211601)) (node (lf 1368227) (lf 35738222010401) (lf 9150634525732254580904) (lf 85771570872336)))) (node (node (node (node (lf 1335435) (lf 95667712540696) (lf 1335435) (lf 1335435)) (lf 56628540203047) (lf 11953940565911115726914) (lf 132507057873101)) (node (node (lf 87970662154376) (lf 14362632278) (lf 87970662154376) (lf 87970662154376)) (lf 3154468903) (lf 53331750412365) (lf 136905641074869)) (node (node (lf 84122774184073) (lf 117660629778496) (lf 84122774184073) (lf 84122774184073)) (lf 12685058227) (lf 53332287332377) (lf 3195173)) (node (node (lf 1318945) (lf 16108003440) (lf 1318945) (lf 1318945)) (lf 12550824091) (lf 15101296800) (lf 3440993))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 117661167575174) (lf 876591)) (node (node (lf 12013707411) (lf 16912769148) (lf 12013707411) (lf 12013707411)) (lf 91882494582086001678942224) (lf 120410953392339) (lf 16712106168)) (node (node (lf 50029725442067) (lf 15435874371) (lf 50029725442067) (lf 50029725442067)) (lf 1396146674501730326) (lf 120960977551514) (lf 3359031)) (node (node (lf 53330676293661) (lf 136355548954736) (lf 53330676293661) (lf 53330676293661)) (lf 95509714816837451367415836) (lf 2007269) (lf 3309935))) (node (node (node (lf 2885902347) (lf 136349911810076) (lf 2885902347) (lf 2885902347)) (lf 90068884478223274941366282) (lf 50033081294923) (lf 16175169712)) (node (node (lf 117108525703317) (lf 138550143057966) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 7852433491) (lf 139104060407996)) (node (node (lf 120409073868947) (lf 119861129461846) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023607) (lf 105181121517887267174711324) (lf 3522881)) (node (lf 123708011454621) (lf 1581239) (lf 108807751488355205487820872) (lf 3506553))) (node (node (node (lf 918828892453707914) (lf 128653464518686) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315365933) (lf 7315529805) (lf 68727597867123)) (node (node (lf 118207768879251) (lf 105565599039546) (lf 118207768879251) (lf 118207768879251)) (lf 133602945163411) (lf 1540279456911376406) (lf 3244303)) (node (node (lf 121506572181645) (lf 133055537627226) (lf 121506572181645) (lf 121506572181645)) (lf 136901614280857) (lf 139103053652125) (lf 3342675)) (node (lf 368681) (lf 1441187618913386528) (lf 7315742763) (lf 100065222246416)))) (node (node (node (node (lf 73735) (lf 10201096216) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 1745101) (lf 130307900154029)) (node (node (lf 792721505079361672) (lf 15033720928) (lf 792721505079361672) (lf 792721505079361672)) (lf 11879702699) (lf 53331750363153) (lf 9150688575524852891828)) (node (node (lf 101715094462601) (lf 15369502784) (lf 101715094462601) (lf 101715094462601)) (lf 12416622741) (lf 66526426767385) (lf 3326245)) (node (node (lf 53328528793629) (lf 16912449637) (lf 53328528793629) (lf 53328528793629)) (lf 35738222026805) (lf 106993846205060452603936802) (lf 3162467))) (node (node (node (lf 110510650499207) (lf 102265050841116) (lf 110510650499207) (lf 110510650499207)) (lf 12416524455) (lf 7047028807) (lf 13503521123394619293742)) (node (node (lf 14161207443) (lf 11677491246) (lf 14161207443) (lf 14161207443)) (lf 106114751783081) (lf 120410819158163) (lf 68727329235005)) (node (node (lf 32437673615371) (lf 16912449603) (lf 32437673615371) (lf 32437673615371)) (lf 101717107957911) (lf 53332555817045) (lf 3522871)) (node (node (lf 53330676293649) (lf 138555109113976) (lf 53330676293649) (lf 53330676293649)) (lf 139100906021037) (lf 6913024039) (lf 3424627))) (node (node (node (lf 13624254603) (lf 95668115193886) (lf 13624254603) (lf 13624254603)) (lf 129205167055019) (lf 129207314784459) (lf 1666395641519816786)) (node (node (lf 17044108140563) (lf 12214452278) (lf 17044108140563) (lf 17044108140563)) (lf 32439284441139) (lf 6241820693) (lf 3195139)) (node (node (lf 8043618172539944263818) (lf 126458199326806) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 66524816023605) (lf 123709890977949) (lf 3227973)) (node (lf 123708011454609) (lf 1532079) (lf 132506789404841) (lf 3375485))) (node (node (node (lf 5301985297) (lf 138549069316126) (lf 5301985297) (lf 5301985297)) (lf 15906218155) (lf 15906480331) (lf 68727597867061)) (node (node (lf 118207768879239) (lf 119859250413626) (lf 118207768879239) (lf 118207768879239)) (lf 8929061900174174208146) (lf 118211594469526) (lf 3375385)) (node (node (lf 8117414157133615939732) (lf 15369764960) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 9298167940976811278492) (lf 3490135)) (node (lf 1417379) (lf 12953526433) (lf 130307900334251) (lf 9664315408)))) (node (node (node (node (lf 581639) (lf 123155503644696) (lf 581639) (lf 581639)) (lf 127005875298439) (lf 1630279) (lf 9298226494919463764140)) (node (node (lf 3422724115) (lf 15704809578) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 63227757764691) (lf 66528305946681)) (node (node (lf 828750302635278484) (lf 133053792796736) (lf 828750302635278484) (lf 828750302635278484)) (lf 16443154581) (lf 1558296054712647706) (lf 3244331)) (node (node (lf 35736342749201) (lf 133056342933606) (lf 35736342749201) (lf 35736342749201)) (lf 33539064438813) (lf 1089999767986790562) (lf 3211625))) (node (node (node (lf 110512261243017) (lf 117658213859356) (lf 110512261243017) (lf 110512261243017)) (lf 11879653513) (lf 7047159881) (lf 7584194609)) (node (node (lf 7748434236364146507923) (lf 123156980039726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607919) (lf 133605092909203) (lf 1711436585126035516)) (node (node (lf 87421711769747) (lf 827470) (lf 87421711769747) (lf 87421711769747)) (lf 100617327796375) (lf 68725718605901) (lf 3506491)) (node (lf 123705863954585) (lf 106115557073053) (lf 128108608413863) (lf 3309941))) (node (node (node (lf 909820593553113227) (lf 10603749406) (lf 909820593553113227) (lf 909820593553113227)) (lf 1417261) (lf 128657491853515) (lf 134706483716307)) (node (node (lf 30238650327059) (lf 12214640694) (lf 30238650327059) (lf 30238650327059)) (lf 63225610002451) (lf 14295916693) (lf 3293443)) (node (node (lf 85837127663781805736280076) (lf 136353804124246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614297269) (lf 121510733389981) (lf 3162439)) (node (lf 319523) (lf 1433759) (lf 136905372803241) (lf 3506557))) (node (node (node (lf 5301854215) (lf 12215148598) (lf 5301854215) (lf 5301854215)) (lf 12684992653) (lf 15906480269) (lf 139104933028083)) (node (node (lf 118208171532423) (lf 126456320278586) (lf 118208171532423) (lf 118208171532423)) (lf 4094074931) (lf 53332287348821) (lf 3391773)) (node (node (lf 1302559) (lf 133055940280416) (lf 1302559) (lf 1302559)) (lf 1414163272303001642) (lf 53332555800609) (lf 3391835)) (node (lf 1876137) (lf 869298094524989600) (lf 129758144512170) (lf 126453501706256))))) (node (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 630857) (lf 68726792233005)) (node (node (lf 5436219409) (lf 639011) (lf 5436219409) (lf 5436219409)) (lf 3288719403) (lf 5302214727) (lf 134706483601589)) (node (node (lf 31338296188951) (lf 138550948364346) (lf 31338296188951) (lf 31338296188951)) (lf 4094074901) (lf 66526426882121) (lf 3490079)) (node (node (lf 1288047087694594070) (lf 15704342629) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 103916399648939) (lf 1585320401054597152) (lf 3318163))) (node (node (node (lf 11208302727) (lf 133051108442136) (lf 11208302727) (lf 11208302727)) (lf 7046766631) (lf 118210990497927) (lf 925743)) (node (node (lf 5570453523) (lf 16643981347) (lf 5570453523) (lf 5570453523)) (lf 35737416572945) (lf 102157552558725185994768402) (lf 136905641238713)) (node (node (lf 32437673631771) (lf 14630469699) (lf 32437673631771) (lf 32437673631771)) (lf 11437233557518980268054) (lf 120960977617098) (lf 3162419)) (node (node (lf 53328528777241) (lf 136355146301546) (lf 53328528777241) (lf 53328528777241)) (lf 35738221912093) (lf 1876195) (lf 3309933))) (node (node (node (lf 221195) (lf 128653330300956) (lf 221195) (lf 221195)) (lf 8560118009301034123400) (lf 15638012041) (lf 16175169768)) (node (node (lf 86321931657363) (lf 131953073193006) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 1744981) (lf 139104597410012)) (node (node (lf 120409073885339) (lf 16241279054) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136309) (lf 53332555702301) (lf 3408193)) (node (lf 123705863938201) (lf 7084401006900703232156) (lf 127008761233574) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 10604027934) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 6241755211) (lf 134156727763122)) (node (node (lf 47832446984199) (lf 133053121708086) (lf 47832446984199) (lf 47832446984199)) (lf 133603213615283) (lf 1761367) (lf 3547567)) (node (node (lf 121506572230797) (lf 126458467762266) (lf 121506572230797) (lf 121506572230797)) (lf 136901614297241) (lf 123709890863261) (lf 3162451)) (node (lf 1400995) (lf 11806208974138999439392) (lf 9150666052578913616040) (lf 86871082516496)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 1679561) (lf 132507057873069)) (node (node (lf 96766755176584) (lf 14630469667) (lf 96766755176584) (lf 96766755176584)) (lf 385067) (lf 53331750412361) (lf 139104664330421)) (node (node (lf 101715094462613) (lf 119859653066816) (lf 101715094462613) (lf 101715094462613)) (lf 12148170901) (lf 66526963769417) (lf 3227941)) (node (node (lf 18144022470681) (lf 16242221170) (lf 18144022470681) (lf 18144022470681)) (lf 102816351084699) (lf 15101296800) (lf 3490145))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 126457260597382) (lf 843855)) (node (node (lf 14161191059) (lf 100067235512366) (lf 14161191059) (lf 14161191059)) (lf 106114751783085) (lf 133605092925651) (lf 16712007864)) (node (node (lf 32437539397643) (lf 15704342595) (lf 32437539397643) (lf 32437539397643)) (lf 1396146124410372118) (lf 990912328639266970) (lf 3408183)) (node (node (lf 35736342700049) (lf 138554572243056) (lf 35736342700049) (lf 35736342700049)) (lf 103916399665309) (lf 1892455) (lf 3482023))) (node (node (node (lf 5033517067) (lf 138548935098396) (lf 5033517067) (lf 5033517067)) (lf 129204361732267) (lf 58829979639883) (lf 16175136944)) (node (node (lf 954862087250813074) (lf 102266795671606) (lf 954862087250813074) (lf 954862087250813074)) (lf 7084346957107568115856) (lf 6241853525) (lf 1139544861982818492)) (node (node (lf 120409073868939) (lf 123159664394326) (lf 120409073868939) (lf 120409073868939)) (lf 66524279136297) (lf 123709890978005) (lf 3547567)) (node (lf 106113677861009) (lf 1581231) (lf 108807456308923179341512744) (lf 3539321))) (node (node (node (lf 2080514059) (lf 131951999451166) (lf 2080514059) (lf 2080514059)) (lf 7315234829) (lf 5436448781) (lf 66528306159701)) (node (node (lf 87421443301511) (lf 12482797626) (lf 87421443301511) (lf 87421443301511)) (lf 133603213598867) (lf 1540278906820018198) (lf 3178773)) (node (node (lf 121508719730837) (lf 136354072559706) (lf 121508719730837) (lf 121508719730837)) (lf 106115288604825) (lf 9298167940976811344076) (lf 3359063)) (node (lf 434221) (lf 1441187618644951072) (lf 59930564976683) (lf 102264245534736)))) (node (node (node (node (lf 2617319431) (lf 10201186328) (lf 2617319431) (lf 2617319431)) (lf 127004935774343) (lf 1876173) (lf 139104396091597)) (node (node (lf 1204243) (lf 15435874339) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 62128917192721) (lf 9298262528114529304756)) (node (node (lf 101715094446217) (lf 126456722931776) (lf 101715094446217) (lf 101715094446217)) (lf 16443187381) (lf 103972048106303450790821912) (lf 3162407)) (node (node (lf 18144022437905) (lf 16913309820) (lf 18144022437905) (lf 18144022437905)) (lf 35738222026797) (lf 133606435250403) (lf 3309923))) (node (node (node (lf 110511187370119) (lf 105563585773596) (lf 110511187370119) (lf 110511187370119)) (lf 11342766217) (lf 5973352521) (lf 1974385)) (node (node (lf 12013756563) (lf 11677581358) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 133604958691475) (lf 1711436585663037532)) (node (node (lf 50029859659787) (lf 14362001486) (lf 50029859659787) (lf 50029859659787)) (lf 12416639143) (lf 53332555817037) (lf 3359035)) (node (lf 88521357631633) (lf 139100906021021) (lf 6912794663) (lf 3506547))) (node (node (node (lf 11476885643) (lf 100066161770526) (lf 11476885643) (lf 11476885643)) (lf 129204361715851) (lf 120410282221707) (lf 1666395641519816754)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 63225610018867) (lf 7852433429) (lf 3227907)) (node (node (lf 8043618172539877081226) (lf 128657222615126) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 66524816023593) (lf 139103053766869) (lf 3260741)) (node (lf 7084274890716363292816) (lf 1532063) (lf 136904835915977) (lf 3391869))) (node (node (node (lf 3154370571) (lf 11677319203) (lf 3154370571) (lf 3154370571)) (lf 12685025453) (lf 13758980237) (lf 112434528969722038816768052)) (node (node (lf 118209782161559) (lf 123157785346106) (lf 118209782161559) (lf 118209782161559)) (lf 8929061901273685835922) (lf 14430126230) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 126458870415456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7084382990303170461848) (lf 9298154428528259072156) (lf 3539287)) (node (lf 1482915) (lf 12953460897) (lf 130307900137643) (lf 117657408552976)))) (node (node (node (node (lf 2617434119) (lf 15369175064) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 47834058006599) (lf 9298240007367613317292)) (node (node (lf 3422740499) (lf 16107044899) (lf 3422740499) (lf 3422740499)) (lf 35737416622097) (lf 63228026200147) (lf 1693419988130267224)) (node (node (lf 828746454143238280) (lf 136352327729216) (lf 828746454143238280) (lf 828746454143238280)) (lf 9002857885867424759956) (lf 1558296054712582170) (lf 3309867)) (node (node (lf 53328528793617) (lf 136354877866086) (lf 53328528793617) (lf 53328528793617)) (lf 68723570860077) (lf 827491) (lf 3228009))) (node (node (node (lf 900812294115631238) (lf 119857237147676) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 7047028745) (lf 7584161873)) (node (node (lf 15944596496403) (lf 11677769774) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849681) (lf 133605361344659) (lf 139104664527069)) (node (node (lf 87421711769739) (lf 1876046) (lf 87421711769739) (lf 87421711769739)) (lf 12282290327) (lf 68725718605853) (lf 3522875)) (node (lf 123705863954577) (lf 139101174472877) (lf 127008828350631) (lf 3342709))) (node (node (node (lf 1155085) (lf 10603839518) (lf 1155085) (lf 1155085)) (lf 3288703019) (lf 119860459298954) (lf 134706483716275)) (node (node (lf 47830836371475) (lf 15369420854) (lf 47830836371475) (lf 47830836371475)) (lf 92484965266054652776169490) (lf 16443482325) (lf 3326211)) (node (node (lf 121506840682651) (lf 138552827412566) (lf 121506840682651) (lf 121506840682651)) (lf 106115288719513) (lf 139103053766813) (lf 3211591)) (node (lf 352291) (lf 864793395251757214) (lf 132506789159081) (lf 3539325))) (node (node (node (lf 5301985311) (lf 12482723875) (lf 5301985311) (lf 5301985311)) (lf 15906349229) (lf 1062970472097464460) (lf 136905641320661)) (node (node (lf 118209782145159) (lf 128655343566906) (lf 118209782145159) (lf 118209782145159)) (lf 7852171315) (lf 66526426882133) (lf 3490077)) (node (node (lf 18144022454295) (lf 136354475212896) (lf 18144022454295) (lf 18144022454295)) (lf 1414163272303001626) (lf 53332555735073) (lf 3440987)) (node (lf 1482925) (lf 581699) (lf 1062978719843958954) (lf 128652524994576))))) (node (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 696393) (lf 110016382146554406048989228)) (node (node (lf 97316510998665) (lf 1335374) (lf 97316510998665) (lf 97316510998665)) (lf 3288719399) (lf 647243) (lf 139104933028053)) (node (node (lf 84628054252200188107210772) (lf 12885450816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852236853) (lf 66526426882073) (lf 3522847)) (node (node (lf 10805829783) (lf 15705350250) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 1843420) (lf 3375457))) (node (node (node (lf 13355786375) (lf 136349643374616) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 127007083520135) (lf 876647)) (node (node (lf 10134659219) (lf 16644333688) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 16712106216)) (node (node (lf 50029859676187) (lf 15033172035) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501828646) (lf 990912328639266970) (lf 3277107)) (node (node (lf 35736342732817) (lf 138554169589866) (lf 35736342732817) (lf 35736342732817)) (lf 68723839311917) (lf 1908965) (lf 3342701))) (node (node (node (lf 352267) (lf 131951865233436) (lf 352267) (lf 352267)) (lf 1400875) (lf 127556839325832) (lf 132506990739632)) (node (node (lf 117108257235091) (lf 133052584837166) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607913) (lf 5973385299) (lf 139104597409980)) (node (node (lf 120407194820755) (lf 16643981390) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558569) (lf 68725987057693) (lf 3440961)) (node (lf 106113677893777) (lf 9298023808194401697964) (lf 1908841) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 15369224222) (lf 112711552966797) (lf 112711552966797)) (lf 3288702989) (lf 7315497035) (lf 133605831098546)) (node (node (lf 84023517546404981246148614) (lf 136351656640566) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 133602810945683) (lf 1540279456911474758) (lf 3383707)) (node (node (lf 103914654638221) (lf 128657491050586) (lf 103914654638221) (lf 103914654638221)) (lf 106115288703129) (lf 139103322218653) (lf 3277139)) (node (lf 1466531) (lf 1441187618913452080) (lf 1925227) (lf 10939924496)))) (node (node (node (node (lf 89070240874630) (lf 102264782405656) (lf 89070240874630) (lf 89070240874630)) (lf 88859811084653856798556166) (lf 1745097) (lf 139104127639757)) (node (node (lf 96767761850508) (lf 14631067738) (lf 96767761850508) (lf 96767761850508)) (lf 385063) (lf 62128917192783) (lf 9298276040563618513108)) (node (node (lf 88520954929289) (lf 123158187999296) (lf 88520954929289) (lf 88520954929289)) (lf 16443154611) (lf 53332287234073) (lf 3260709)) (node (node (lf 18144022470673) (lf 16643981413) (lf 18144022470673) (lf 18144022470673)) (lf 846779546229620890) (lf 1843360) (lf 3514795))) (node (node (node (lf 1122313) (lf 95667980976156) (lf 1122313) (lf 1122313)) (lf 89464347826477860678582280) (lf 1646665) (lf 843823)) (node (node (lf 10403111059) (lf 102266258800686) (lf 10403111059) (lf 10403111059)) (lf 97318524526737) (lf 118211795902611) (lf 136905574121656)) (node (node (lf 50031738724379) (lf 16107044931) (lf 50031738724379) (lf 50031738724379)) (lf 12416639155) (lf 120410617757850) (lf 3424567)) (node (node (lf 53328528744465) (lf 136355683172466) (lf 53328528744465) (lf 53328528744465)) (lf 139100906021045) (lf 7047274595) (lf 3359091))) (node (node (node (lf 10403029131) (lf 10603487262) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 50033081278475) (lf 1990771)) (node (node (lf 954862087519248530) (lf 105565330604086) (lf 954862087519248530) (lf 954862087519248530)) (lf 8855234388183685070992) (lf 7852466261) (lf 3162371)) (node (node (lf 6862900449933387776138) (lf 14362124374) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 66524279136281) (lf 123709890977997) (lf 3178821)) (node (lf 123705863905425) (lf 1581215) (lf 136905372803303) (lf 3187075))) (node (node (node (lf 3154370577) (lf 133051511095326) (lf 3154370577) (lf 3154370577)) (lf 11879686315) (lf 7315628109) (lf 66528306159669)) (node (node (lf 100615985504407) (lf 12482887738) (lf 100615985504407) (lf 100615985504407)) (lf 6863008549520194945170) (lf 118211661586583) (lf 3277077)) (node (node (lf 6936696433977169445004) (lf 138553095848026) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184553) (lf 8265136760400524181660) (lf 3408215)) (node (lf 10773348927599370633250) (lf 12953559225) (lf 7181262891) (lf 105562780467216)))) (node (node (node (node (lf 188423) (lf 117657945423896) (lf 188423) (lf 188423)) (lf 127005875364007) (lf 1876181) (lf 139104396091565)) (node (node (lf 1543675923) (lf 15436374118) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 101553901283135817486237712) (lf 9298276040562678857908)) (node (node (lf 6789122479188201341064) (lf 128655746220096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685058197) (lf 1794139) (lf 3309863)) (node (node (lf 35736342749209) (lf 128658296356966) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026781) (lf 1053968771944571042) (lf 3342691))) (node (node (node (lf 92919001391241) (lf 10469531676) (lf 92919001391241) (lf 92919001391241)) (lf 15637749927) (lf 7047094345) (lf 7584194665)) (node (node (lf 14161240211) (lf 117659421818926) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 133605361377491) (lf 1711436585663037500)) (node (node (lf 50031738740763) (lf 14630469710) (lf 50031738740763) (lf 50031738740763)) (lf 12282388647) (lf 68725987057755) (lf 3391803)) (node (lf 123705863954589) (lf 106115557138589) (lf 128108608643271) (lf 3539315))) (node (node (node (lf 13624369291) (lf 102265185058846) (lf 13624369291) (lf 13624369291)) (lf 129205167022219) (lf 129206375243915) (lf 1666395641519685682)) (node (node (lf 47830836387863) (lf 119858981978166) (lf 47830836387863) (lf 47830836387863)) (lf 32439284424723) (lf 14832804051) (lf 3260675)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (lf 66524816023577) (lf 121510733455517) (lf 3293509)) (node (lf 8265006124671624773784) (lf 1499311) (lf 136904835915945) (lf 3416479))) (node (node (node (lf 5301854219) (lf 11678277678) (lf 5301854219) (lf 5301854219)) (lf 11879686285) (lf 15906611405) (lf 112434676543674628493180980)) (node (node (lf 118208171532435) (lf 12483076154) (lf 118208171532435) (lf 118208171532435)) (lf 1482805) (lf 14430027926) (lf 3522841)) (node (node (lf 8117414155484147122316) (lf 128657893703776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9150449853405433594024) (lf 9298167940976408625308) (lf 3293529)) (node (lf 1417385) (lf 106115557171377) (lf 129207851638955) (lf 119856431841296)))) (node (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 8486322021408760414342) (lf 56630687948871) (lf 925803)) (node (node (lf 5570224147) (lf 16107462768) (lf 5570224147) (lf 5570224147)) (lf 62126769446959) (lf 63228026216531) (lf 1693419988130267192)) (node (node (lf 828750302635278472) (lf 138551351017536) (lf 828750302635278472) (lf 828750302635278472)) (lf 1499191) (lf 1558295504352788506) (lf 3326251)) (node (node (lf 53330676293663) (lf 138553901154406) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860061) (lf 860261) (lf 3309929))) (node (node (node (lf 900812294652502150) (lf 123155772080156) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 99135754527527676485877768) (lf 7584161841)) (node (node (lf 46731190542357) (lf 15369355310) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766673) (lf 981902380739747986) (lf 139104664527037)) (node (node (lf 120407194837147) (lf 15435874382) (lf 120407194837147) (lf 120407194837147)) (lf 828762948696850582) (lf 68725987057749) (lf 3277117)) (node (lf 123708011454623) (lf 139101174472861) (lf 127558852821190) (lf 3252619))) (node (node (node (lf 86321394720907) (lf 117658348077086) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 128656552321162) (lf 134706483585203)) (node (node (lf 30238650327047) (lf 126456051843126) (lf 30238650327047) (lf 30238650327047)) (lf 92487031301390908245950482) (lf 14832803989) (lf 3350935)) (node (node (lf 86322065875085) (lf 123159932829786) (lf 86322065875085) (lf 86322065875085)) (lf 136902151184567) (lf 139103322218709) (lf 3457353)) (node (lf 417827) (lf 1581121) (lf 136904835670185) (lf 3383707))) (node (node (node (lf 9961593105863934033926) (lf 12483584058) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 15906218125) (lf 5436465227) (lf 136905641320629)) (node (node (lf 6715326495144419672198) (lf 131953878499386) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094107701) (lf 53332287348809) (lf 3359007)) (node (node (lf 2214846491) (lf 138553498501216) (lf 2214846491) (lf 2214846491)) (lf 1414163272302936090) (lf 1585320401323098192) (lf 3490139)) (node (lf 1876141) (lf 614467) (lf 129758144315562) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c24dac4b709e1 0x1fba150c2a10552 0xa8615087e9053e 0x26de4d58623128d) (w 0x26e63108623127d 0x26ee4cc86251181 0x26ec310862f1189 0x1bfe3ef86fe9377)) (q (w 0x26fe0c289bd8e86 0x208a4e0c7df0e85 0x270e4d589790a22 0x1d2a4e2c1370309) (w 0x271e1f6874b8dca 0x1d1c4e4c7c70f89 0x27361f6869f1397 0x16fa4e7c13711e9))) (q (q (w 0x1f1c3c549d18b2a 0x1a842c289d38f8a 0x275e37f878693ab 0x1cd24ecc7df0f81) (w 0x1e1438849db8fbe 0x102c4eec1ef0eae 0x27664ec872a93bf 0x1c1a4f0c2370bc9)) (q (w 0x196c2fc47078dca 0x279607189c493c7 0xe5c42349e7833e 0x214c129885693d3) (w 0x27b607984f693d7 0x27be30f86271331 0x27c60cf819b0ff1 0x27ce0f382ed001d)))) (q (q (q (w 0xc9a392c7cf0e49 0xe641f349f58696 0x27de18a869687cf 0x1b1a4fcc30905dd) (w 0x1d0a4fdc27104e6 0xfa41bd89fd93b6 0x247a4ffc19f0732 0x2806486890f0aa2)) (q (w 0x1d4a501c6090c89 0x152420587830f7e 0x281e10b85c0940b 0x1e22504c67b0cc9) (w 0x1a9a505c7d50fae 0xf344294a0d8bb2 0x7144314a0f879e 0x284e37387d29423))) (q (q (w 0x1d243c6c78f0f19 0xfac50bc583142b 0x1b86370872e9433 0x1d12397c9d70b05) (w 0xfac50dc7d50fae 0x287e3ef8778943b 0x1b8c39d4a218f0e 0x1cde3eb87369447)) (q (w 0x288c3bf4a258e02 0x223e447800e9447 0x3a513ca1f0fa5 0x220c0074a299156) (w 0x224e449800e9107 0x106243fc87f001d 0xfaa515c5630abe 0xf143634a2d942a))))) (q (q (q (q (w 0x7fc10085a90b56 0x54c0048150945f 0x54e3ef872a82a3 0x1a82395c9d90655) (w 0x54c3a14a319396 0xdf251ac32b1467 0x1b8c3984a3785a2 0x28ee382832b1473)) (q (w 0x1c0c3b8c7c70ee1 0x1db251fc4eb147b 0x29063e0876d8fbe 0x3a521c6e10e05) (w 0xd2c4ad487b90f6 0x1062522c90b11aa 0x14044734a478ab2 0x1e1a524c8d911aa))) (q (q (w 0x1f5c3ea4a4b8eda 0x293e1b88120949b 0x218a371c6e30e09 0x25f2382c8591432) (w 0x286646c890f0696 0x1c3c17086d90e4d 0x254444582028db3 0x29463a7840a9117)) (q (w 0x294e2d485ab0d8d 0x22ae4ca88ab0405 0x2956436862310b9 0x295e312862f0b99) (w 0x246452cc6231211 0x7bc36f871294b7 0x102c18089dc8dbf 0x1c4e05985288603)))) (q (q (q (w 0x17fa4eec67b0d55 0x2d4007425384a6 0x297e33d866294bb 0x1dea530c5950bf5) (w 0x29963b78a638fae 0x254a533c67b0d4d 0x192a534c9570b9e 0x174c2e14a6b8c2a)) (q (w 0x173c4624a6d8422 0x5b40674a6f9182 0x2172067c31709be 0x21aa538c8690c5a) (w 0x2132539c85d0c52 0x232a53ac399072e 0x269a53bc82f0752 0x242253cc8450752))) (q (q (w 0x29f64588a7b8c62 0x254a53fc877001d 0x3a540c9350c5a 0x16ac3304887910e) (w 0x12bc27a4a838b4a 0x8c411b864c950b 0x21a40928842950f 0x16ac3544a8991f6)) (q (w 0x18ac4624a8b8b4e 0x187c4614a8d9342 0x2322546ca8d0c4a 0x25da547c8b70a02) (w 0x257a548c8bb0c56 0x2a4e41f897f0a7a 0x17fa54ac5d1088d 0xdfa54bc27104fa)))))) (q (q (q (q (q (w 0x1eca54cc39f0492 0x2a6e39c87b38f8e 0x1d0c54ec7df0f5d 0x286c1f44a9f8caa) (w 0x1cb2551c6b91543 0x1eba552c7b10fae 0x9042234a139426 0x2aa62d4861a954f)) (q (w 0xdf2555c1530fa5 0x1f3c3674aad93fa 0x7bc0008709155f 0x2ace2e3869e9563) (w 0x1a82336c66d0d41 0x19ac4384ab58a22 0x1ec63eb87b0956f 0x195255cc29b0c95))) (q (q (w 0x245a3d7c6e70f5e 0x21ca55dc9a50696 0x1b3c0004ab7956e 0x19ac32b46cf8da2) (w 0x2af60a388928da3 0x276619589d90d45 0x2afe1a4834b104d 0xfa4560c9fd06fd)) (q (w 0x240c12488c89587 0x22b41a588b0958b 0x1b96372873c958f 0x2ad239ec6030d75) (w 0x16942cc4ab5869e 0x276c3e9459983d2 0x1802565c37d1593 0x1ae2566c05500ae)))) (q (q (q (w 0xd2c1f64acb9596 0x2b4630485fa959f 0x2162569c6090d89 0xb6432c4ad58696) (w 0x291e2aa8a4695af 0x13ca56cca330651 0x1bc3fc4adb81d6 0x19a43644add90c6)) (q (w 0x1b2c18c86c495bf 0x2b8e16c837c95c3 0x1912572c2c50111 0x13743654ae78ba2) (w 0x1d963e7876495d3 0x19ac4a44aeb8e9e 0x231414e87fe95db 0xd3c48e429d8542))) (q (q (w 0x106426b858695df 0x2bce25b852e95e3 0x149257ac54f0831 0xe7c41a4af78a9e) (w 0x1cae395869e95f3 0x2bee014802d09f1 0x1914325823d0bc5 0x2bfe13a83c495fb)) (q (w 0x2ae2291c52309e9 0x135c20c4b018c06 0x1ab418a86949607 0x153457a4b058d4e) (w 0x2c1e184837495eb 0x1a9c35582410bc1 0x1b9c3e986ba8bc3 0x4557874e8dcf))))) (q (q (q (q (w 0xc6434b474f8816 0xeec0b74aaf8d82 0x7c40074b0980c2 0x1a9c2d58b0483e3) (w 0x165e2d285969617 0x15ca516ca2d0b01 0x13d22b8c5710826 0x13743304573896e)) (q (w 0x2c3e2588529161b 0x1aaa2efc5df0d4d 0x1faa588c6a70482 0x7ba589c8ad00de) (w 0xe0c36346d98db2 0x28f651e84e88707 0x61458ac9d70b01 0x14bc2388528962f))) (q (q (w 0x2c6e06b81849633 0x1d3a58ec7d70e01 0x1982227c44b089e 0x15c22f4b1f8b2a) (w 0xfa222fc5290a4a 0x28c41f44b218752 0x186e23b861a9463 0x1b9e28c86e70ef1)) (q (w 0x1a72591c4ef09c5 0x191a592c5c70cd2 0x110c01f4b27858e 0x173c3264b29804e) (w 0x13ac52585849657 0x1dee58e877a965b 0x2c7609b851d138a 0xa6c597c5c70c99)))) (q (q (q (w 0xd5c1f68b318d46 0x191413c861a9667 0x275c2c2461b8c9a 0x2cde0928184966b) (w 0x2ce620c84ab08b9 0x2cee3f0818f100d 0x160259ec5370a39 0xf259fc51b1442)) (q (w 0x183c2fc4b41847e 0x80c30685e49687 0xfa25a2c6850cfa 0x28e43b94b478316) (w 0x290c1944a398652 0x6125a4c1851487 0x28fc0c24b35966a 0x174c2e04a3f81c6))) (q (q (w 0x16125a6c2131697 0x5dc4174b4f891a 0x1ad435b853d0722 0x2d4e1da882e96a3) (w 0x2d5629b85391196 0x202a3acc7590815 0x4140c58b578236 0x1a842c084eb0682)) (q (w 0x1f5c3e187890ede 0x232c29b86b50faa 0x416334868109c2 0x2d2a5acc031022d) (w 0x856101861d042a 0x2d142df802d0b81 0x1a14340821503ee 0x2d2e20985950cc2))))))) (q (q (q (q (q (q (w 0x1aea5adc0f51015 0x6c41f48b5d9436 0x283c4584b5f8732 0x22c41cc88ae96c3) (w 0x2d9631688c096c7 0x27ca3b9c78f0ee5 0x73c2c74b6784ae 0x230431688b496d3)) (q (w 0xbbc004825896d7 0x1fa4038885296db 0x2dc621684f096df 0x2c825b9c3d510a5) (w 0x1cca5bac7910e96 0xac27a47338e9a 0xf545b14b7789e2 0x22c25b1c853141e))) (q (q (w 0xe7c1be4b798732 0x2df60c5858c96f7 0x18741018b4d05dd 0x2dfe2ca827316ce) (w 0x8725c0c32d1159 0x16545a285c10676 0xce41028b808677 0x7dc30e85d30b82)) (q (w 0x1f543eb872d0676 0x1804029805716a2 0x344058800f16fe 0x2d2c209860309ea) (w 0x1a143348877117e 0x199c16884dd09c2 0x165433086811196 0x10ac2df433b96d6)))) (q (q (q (w 0x1f562ca81f7168a 0x1f745a2c7330659 0x14dc08286b501a2 0x161c45688bb151e) (w 0x170420d82050426 0x187410185d30b7e 0x22e419d88b70faa 0x22fc5a584130c06)) (q (w 0x1374342866910ee 0x19f4464866705a2 0x165433086811196 0x15c52e410596d6) (w 0x13740828b0f0a4a 0x16545a586610cce 0x41645f887716d6 0x1ab219dcb7716e1))) (q (q (w 0x182c4dd436386c6 0x1f5645f81050832 0xb41098b6716d9 0x1a5c2eb85bf0b82) (w 0x199c300830f0406 0x184c3ea85950cc2 0x41420c84730c1e 0x612082c8bf10ee)) (q (w 0x11dc2c347d581c6 0x1b9e22486e694bb 0x19dc3ab87850f75 0x1dc42744b4b8816) (w 0x8cc3564b518f16 0x18025b6c5d70b82 0xcbc3314b7184b2 0x175c10985c096ff))))) (q (q (q (q (w 0x231431188b49703 0x1d4e3a9840a9707 0x2e162e0802d0855 0x27842e24b878b7e) (w 0x173c35349e18b7e 0x2dc622e8b709713 0xc215821d0b89 0x80c17182e516e2)) (q (w 0x198c2ca8b870ba6 0x106425884ad09b2 0x21dc5c1860d0c16 0x2dac2ca8105117e) (w 0xd3c0e8880a820b 0x2d8a5b8c8ad158e 0xdec1c08b8b826e 0x2e3e33d86c4971b))) (q (q (w 0x2bda5c8cb211161 0x19a435c4af788a6 0x2e560db8b6e9727 0x102a5cbc1370a39) (w 0xc3c34b47578eae 0x163a5ccc6610cce 0x68c1f44b9b837e 0x274c34e4b9d86ae)) (q (w 0x6640d88b60973f 0x13d4075880a9743 0x2d4c4574ba38a22 0x102a5a9c137024e) (w 0xb2c3f44aeb95d6 0x2e960cf819d1162 0x91c1c48b8d115d 0x1e3c3bf4b8d85a2)))) (q (q (q (w 0x2ea60a6852e974f 0x1de25b9cb73115d 0x38c19447799382 0x49c0978b729383) (w 0x2eae2aa86c496e7 0x11725bacb750b01 0x2eb62fd85f900b2 0x22c4563835716b5)) (q (w 0x2ebe4e583e896b7 0x14dc5d8c6c51195 0x38c4564bb38a62 0x2ede2e38646976b) (w 0x9c412c4bb98536 0x13742c34385870a 0x11c42c34bbb8cc2 0x22fc5dd8419177b))) (q (q (w 0x4145b585950bf2 0xe341c088ae9777 0xb441238b0f0246 0x2a3c2e3869c871b) (w 0xe325dfc8c9170e 0x2efc3e287c70e72 0x2c3c05a800f16ee 0x19f4333866910ee)) (q (w 0x104c02c845d0cc2 0x2e2c59e438d9176 0x1e3c3e9877f0d72 0x22bc39a873b0fbe) (w 0x1cd629b8389171a 0x16542fc838d14c1 0xe365dd8b6b020a 0x22e436587351195)))))) (q (q (q (q (q (w 0xe3420c845308e2 0x19a445f8bbb1176 0x1641c284490cc2 0x29842ca86670bf2) (w 0xe1643b810516d6 0x1aaa1c6c5cf0c89 0x7a42cb473586be 0xbce0f382f28b2f)) (q (w 0x1a3a10ec1e30439 0x16ac349468f8b56 0x1a562d586948d27 0x9622cdc1e90b35) (w 0x78c10f425983ca 0xbd60f382f4843f 0xbc2348c5ab0d21 0x79c17742f183ce))) (q (q (w 0x1dfe2d589f685df 0x179234bc5ab0d2d 0x16a430e45e58b4e 0x178e2d385e28c3b) (w 0xa723e2c1e713f1 0x1374557429d87be 0x92e0ee824a8fbf 0x17322e5c59f0b95)) (q (w 0x168c33b45cd8b3e 0x11461ff84508cef 0x19d233cc5a30cf1 0x77c17046758b46) (w 0xb7e0ef82de85c3 0x181a16ec1df05b9 0x100425446078b42 0x129620084a48953)))) (q (q (q (w 0x83a253c401094d 0xff421041db83b6 0x10860f08592841f 0x2a122c9c59f14ad) (w 0xffc227487781d6 0x856003821487ff 0x2227c6db0001 0x1b4c00046db8dba)) (q (w 0x1b5636a80008da7 0x7ba000c6d70001 0x1c2c0f746d78e12 0x1c2638681ee8dbb) (w 0x7ba385c70f03dd 0x1c6411741ef8e22 0x1c363a8840a845f 0x10fa205c7550815))) (q (q (w 0x1eac319443f8ebe 0x1bee3eb86fa8c67 0x10fa117c7c7045d 0x1e3c37a443f8f5a) (w 0x1bf63c786fc8deb 0x1e4a37bc74d0ded 0x1f3c3ad470f8f9e 0x1c563e787148e23)) (q (w 0x1b72369c7d10da5 0x1f4438646dd8fa2 0x1c663df879c8e1b 0x1c2236ac7bf0da9) (w 0x1efc3a947098f7e 0x63d480008e9b 0x102a385c7a90e15 0x1e143b4440b8f52))))) (q (q (q (q (w 0x1d4e3c287768ea3 0x1d5a227c785089d 0x1d0438f47558f0a 0x1b6e3a086da8e3f) (w 0x3a0f1c1e3001d 0x7a400741f583ea 0x7660ec800e83d3 0x3a0f2c1e5001d)) (q (w 0x7cc00741e783ce 0x1d06428800e83e7 0x3a3abc897001d 0x227c007475b9146) (w 0x1da6416800e8ebf 0x3a3bbc8a7001d 0x1f9c00747859136 0x1e0038202801f))) (q (q (w 0x80a005c00b0405 0x100c210400d801a 0x16942cd42038b3a 0x166e2d587de8843) (w 0x1d5210ac5a90429 0x96227ec50509fa 0x86c17745058582 0x9642e281fd0f1f)) (q (w 0x79c1c484bf0852 0x2ef457847938172 0x16542fc88bf070a 0x12fa3cecb6b020a) (w 0x1ea605c81e70852 0x19323d5c73706f9 0x2aa413c81f70bc6 0x1eb60978b7a8bc7)))) (q (q (q (w 0x79a3dfc3330f89 0xfa23e3c00b000e 0xd5c59047cf872e 0x12fc05c86628fa3) (w 0x1f7e23b864a8faf 0x22ba3f3c61515f9 0xf64429482d8792 0x2e6c0e98b6e90a3)) (q (w 0x226e2278728912f 0x13a244fc39906f9 0xdf2451c6a11482 0x27de1cb88a7824a) (w 0x1f523d5c7ab0e01 0x135c58649f9824e 0x198c26c866694af 0x2abe1e588ac950b))) (q (q (w 0x2bc646186291169 0x1e74586c6291185 0x193413c8aa88f3b 0x1e7445a4b6b8c8a) (w 0x1aec513851c8f3b 0x2dbe1cf853d025e 0xfaa5bdc67d1711 0x7242c64b8b96ba)) (q (w 0xfb44e586a2971b 0x191414d85c71397 0x1c53f4b9b8c96 0x19925ddc00b001a) (w 0x2f0e1688bc18932 0x202c41781271635 0x2f160c581d10396 0x186a592cb250c89)))))))) (q (q (q (q (q (q (q (w 0xa6c5c54bc78b9e 0x173c322864d0c06 0x283c1e58bb49717 0xe640a288ae976b) (w 0x2f2659083e9105e 0x13e25e5c6690cc1 0x128c1ff44f98852 0xfa21ffc51b0a3a)) (q (w 0x289c28d4bcd8e96 0x146c53284e8979f 0x2f4624f850701ae 0x2f445e9c33b116d) (w 0x744429880b024e 0x1e7446384d7037e 0x22e42b0882f0b1e 0x106446485310a9a))) (q (q (w 0x2dcc28d4bd1917e 0x2f5424f8bd297ab 0x29dc35c87d3143e 0x19ac26b8bd11162) (w 0x1584417879d118e 0x153445c855f1196 0x22fc20c88c90a62 0x228e06c88a297a3)) (q (w 0xea45b18bc51161 0x287c38387d30d72 0x2dcc24f851b0f02 0x19142db8bac978b) (w 0x230c52686b50c06 0x214c0c286290e02 0x13d445a80d1030e 0x2dcc5e288b709e2)))) (q (q (q (w 0x2e0c45c858f0316 0x14c4464866b17a2 0x20bc2af88cb09ae 0x22fc20c854d0ac2) (w 0x146a5e2c79d118e 0x22c45b98b210ef2 0xd042c7818b07e6 0x231c3558bd3093e)) (q (w 0x22e426b85310f3a 0x20bc2af88cb0a9a 0x13745c18b890ac2 0xfce5e288bf0832) (w 0x1ae2590c77b0a35 0x2dce1cf812f179e 0x161a5e2c9bd07d1 0x106c2764bcf87e6))) (q (q (w 0x2f4e16c8b4897a3 0x14f41d48a1d0d71 0xed43644a1d8cd6 0x2f5e139861c97ab) (w 0xd5c5ab4bd98c02 0x2d5e458834116b6 0x73c3a587d11015 0x287435c82a10fba)) (q (w 0x19ac458853d0752 0xb6451c42a18316 0x228e1a788a28fa3 0x2eb251cc6091619) (w 0x1d543d24bdb8c12 0x2f7e1358bdd8c0e 0x1b745f0c79b0b99 0x2ddc0578a7e97c7))))) (q (q (q (q (w 0x14a402b8be589ea 0x2fa62558be78a4a 0x2fae19486510d41 0x1bfc4e487431665) (w 0x3cc53f4b338e06 0x7245ca4adb95b6 0x2dce29e8b72972b 0x23125f6ca4d0d6d)) (q (w 0x48c2944bef8c46 0x2fce34386c497e3 0x1aaa5fac49909e9 0x146a5fbc3410cd2) (w 0x2ec25fcc1270a7a 0xa825d8c6690cd6 0x287445842a1912e 0x62c325829b07ea))) (q (q (w 0x20bc46582a1118a 0x22fc23b85651456 0x231c45c88b5179e 0xc6436542a18f3a) (w 0x2ff618c869297f7 0x163c46482a10b0d 0x5d405480cc8543 0x171c3224bff82f2)) (q (w 0x1df44e48c018d3a 0x3016243851c9807 0x1b2a603cc030a31 0x17e25fec6c517fa) (w 0x9642fd4c0988e2 0x20bc32d8b550786 0x14c429c8bb30d96 0x301e2248c0696ab)))) (q (q (q (w 0x301a605c59516c9 0x2eb42fc845716aa 0x4141c284991816 0x22e445a88c915e2) (w 0x30245d64af1918e 0x230c0828c0b15a6 0x22d457886690c52 0x2eea578c8c71196)) (q (w 0x174c3224b55917e 0x301e1e18b551777 0x129a606c1ab1459 0x2bc45c144a795d6) (w 0x174c3418b5495e3 0x93c57e864515a6 0x2eb42fc85fb08e2 0x2302607c105117e))) (q (q (w 0x2eee5aa862d1776 0x1b2c417868d0786 0x14c429c8bb317fa 0x22ec45a8a390c9e) (w 0x139c240857e9823 0x1df453187710f12 0x15fc52584e69827 0x304c28c847f090a)) (q (w 0x127c5c18c11090b 0x292e45a88bb116e 0x2ff4365868d180d 0x2304461860915a6) (w 0x23145c1c62d0c52 0x14c429c882f0c46 0x301e32788b51176 0x2d5a608c22d0b99)))))) (q (q (q (q (q (w 0x1b1c5aa86a3062e 0xb2416582c30b8e 0x192c32287e90cd2 0x1e242bf84911806) (w 0x23143be8a631392 0xb644564c138c46 0x214c1c183d9115e 0x196433486c716a6)) (q (w 0x16443c38a9d0ca6 0x11fc2fc85ff0afe 0x230c28c851b0892 0x300446443838c52) (w 0x2d6c1944c158c12 0xf6450780d1115a 0x1b1c5a9885309ea 0x272460a86690ca2))) (q (q (w 0x23243c8878b0e66 0x202a5adc4990c12 0x22c40d884f501e2 0x1fa45d282cb10a6) (w 0x15fc2c084910c96 0x30545ad8c04982b 0x182460983830932 0x188c46286291186)) (q (w 0x22d445d8a4b180e 0x1212525c8c91196 0x292c5784b5b893e 0x22c2525c8b91176) (w 0xe441df8b5707d2 0x2ecc5fe86cb09c2 0x14e441785311192 0x8842e6869e95e3)))) (q (q (q (w 0x1d1c5aa8b571392 0x138434683bf0786 0x2ff45d886cb15e2 0x2314461860915a6) (w 0x1e6c31686230c52 0x15ec29c870d105e 0x22cc45e85310a6a 0x193c284850d151e)) (q (w 0x3c427a4af19192 0x15a42b584189767 0xefc609c6cb180f 0x64c0cf882f1162) (w 0x48c0c44c15917e 0xc6c3634c178a36 0xfac1f6839116ae 0xb2c1618b551162))) (q (q (w 0x192c3f4829b0592 0x2eb25abc5830922 0x195c2c88bb10ad6 0x305c3be87b30cb2) (w 0x22bc0d582d9105e 0x283c1ea88ad1162 0x3c45d9849907b2 0x182445c8c1510a6)) (q (w 0x2d4c609882e9763 0x30145a9c8bf024e 0x231431488c30c12 0x305e3c38a1f0c46) (w 0x17e460cc5910cb1 0x22b4457844905b2 0x12641ec83d50a32 0x2a7460b88531766))))) (q (q (q (q (w 0x230c3048787143e 0x306e31188c50c52 0x12645a98bb310a5 0x11fc50f85190a3a) (w 0x306c5ab85830e86 0x231446186091762 0x22d457886230c52 0x14444058a8f1172)) (q (w 0x5fc4294af19192 0x112428c417f9766 0xe142ca84990bf2 0x192c13a86ca96a7) (w 0x115c238825916af 0x2eb460785fb0bf2 0x23144618595020a 0x18b431186291182))) (q (q (w 0x2bc44638bb1916a 0x292e46588bb1496 0x22c2578c2c316a9 0x2cc2614c0f976a) (w 0x108c60ec4f709e2 0x1ae41358606983f 0x5c1ff4c218d6a 0x308e3d1860687ff)) (q (w 0x108c612c5d10b7d 0x307e2078c1e984f 0x2a3c28b85791496 0x160c5738c1a9853) (w 0x2a3c3278c290316 0x1444405862d1182 0x230c46586091192 0x188c46284830c52)))) (q (q (q (w 0x22c416c882c9837 0x214c07a819f115a 0x195424c8bb309ea 0x12640bf482d8ca6) (w 0x1d542258b3d0a32 0x22f441682030f2a 0x1f4c54e8ba71166 0x112e30186b502ff)) (q (w 0x192a0bfc66b02fd 0x1ae4416cb63174a 0x5fe335844b02fe 0x1ad435c86031059) (w 0x19ac0bf87db0897 0x20b624c851a82ff 0x2b1c34f8bb907d9 0x22c41cc88af07a2))) (q (q (w 0x4dc1ff89c49773 0x22bc1e48bb887ff 0x21d445e8b6307fe 0x1ad435c86030cd6) (w 0x1c1c50f8a4d1392 0x1e1c3c4878b0e96 0x18a40bf85830f22 0x306c241866b0c5a)) (q (w 0x14242868623118a 0x2324288880b151e 0xffe07a821c82ff 0x306e3168c1f1181) (w 0x305c429818709e9 0x232c28b8c1b1496 0x1e1c50f83830932 0x18240bf864f0af2))))))) (q (q (q (q (q (q (w 0x230c31188c51196 0x174452543838c52 0x15e42c0818b0c8a 0x145c46583830c12) (w 0x18b44608623118a 0x2d6c45b86291186 0x1c345f0438382fe 0x1a74350849d045a)) (q (w 0x1f6450f89c90a32 0x127428c4a4b8fa6 0x180c3d18c030e9a 0x122c52586b51842) (w 0x18a4316847f091a 0x1014610447f8cd6 0x1b7c3d087a70b9a 0x1a84135822d05fe))) (q (q (w 0x272435a86b90d3a 0x15fc3c4878b149a 0xe0c335847f080b 0x232443a88b3117a) (w 0x18a43168623118a 0x2e0c417417f82fe 0x14c429b85391196 0x193c31188c502fe)) (q (w 0xe0e21185be82ff 0x13da23fc0f509ed 0x165461347a78846 0x4145c1cb651497) (w 0x2f8631488c3118e 0x2302601c4410c89 0x232c3168bb11496 0x18a44618bef0a2e)))) (q (q (q (w 0x2ec60bf88c7151e 0x198c3bf831b0239 0x9645aa802505ca 0x3cc13785d30b8a) (w 0x29fc32586450852 0xe1422b84130976 0x165452585f9175a 0x1ac431688c114c2)) (q (w 0x18a44618be11762 0x5fc4638a8f0a2e 0x2fbc46485111016 0x305e14d83ec9763) (w 0x1932614c42913d9 0x940454c2b8596 0x12440c585c50fd2 0x29fc2bf85810852))) (q (q (w 0x298c22b84750f12 0x23042ca8b530bf2 0x12b425d84190c5a 0x2ec45f088bf070a) (w 0x188c462817f118e 0x188c46288c71706 0x2e625a9cb0d02fe 0x103c5b28b838b2a)) (q (w 0x231c45f8609020a 0x126431188c502fe 0x2ec45a988b7090a 0x302c5d64be1961a) (w 0x231c28b8385081a 0x2f8458684850932 0x2ec40bf8b53116e 0x1216078818882ff))))) (q (q (q (q (w 0x232c3118a391189 0x16542fc4a398a6e 0xf0c1e08bba96a7 0x28e431188c50d96) (w 0x232c29c882f0a62 0x19820bfc17f0a6e 0x170a51cc681095a 0x1a0c3314bb18846)) (q (w 0x1dc36d4bbb85c6 0x2c943624be18eb2 0xd540f74b259192 0xfac1f682f7074a) (w 0xb2c16488b116aa 0x302e43a88bd0536 0x139c275809f0951 0x64c0d58b60985b))) (q (q (w 0x214c09f818896c3 0x17444e841818302 0x2e945b14c2f820a 0xf8e1f188b107f6) (w 0x13ac068818b0301 0x174c60189d08303 0x1a042298b550832 0x29845a982710632)) (q (w 0x22fc30486cb0d8a 0x50c22c852a9863 0x2e6425e8a7f1867 0x414617840f084e) (w 0x230c6188595117e 0x2bac6164c358c52 0xe12575c481091a 0x30b645f84190962)))) (q (q (q (w 0x274425e842714fd 0x30b420785d11732 0x29845a9805908a6 0x232c2a3882f186a) (w 0x14c445f85951862 0x302a61bc6291186 0x15f432587e90586 0x2d842c24c0b8922)) (q (w 0x1d543c1854b1816 0x152e45988bd0e9a 0x2d542e382750c8d 0x46c017823f087e) (w 0x107427580d10232 0x16140c58ba11016 0x4fc294402f891a 0x20bc2c28c1510a6))) (q (q (w 0xbc2a5854508d2 0x1f2c3a5876d0f1a 0x13643e687c10f92 0x2c9418c84e1081e) (w 0x182436586c517fa 0x22dc29888c91196 0x1a82017c8b9151e 0xb7221fc69d1822)) (q (w 0x22c41cc83ed0642 0x152e17d829b0596 0xc845da8b7905b9 0x2f2429442dd85f6) (w 0x126425082dd181e 0x12042be84e709d6 0x2abc45842dd8a62 0x214c457819f05b2)))))) (q (q (q (q (q (w 0x1264294813f028a 0x1adc16e86530b0a 0x2a74526878d0caa 0x1f0c3e5874b0eda) (w 0x80c21f87cd0f82 0x1d543cd87950e52 0x14c445988bd0e1a 0x20bc33585430c6a)) (q (w 0xb7631486030a8e 0x2efc0a285f10a59 0x2ed44588399115e 0x1e2c52689c90d6e) (w 0x1f2630188b70f12 0x4fc429819f181d 0x22dc3e485850a52 0x139c2758499151e))) (q (q (w 0xf8a3e4ca8f116e 0x1a841c8818b0682 0x1e2c3e086b70b0a 0x1dbc3b8876d149a) (w 0x10bc246841d0f92 0x22dc298860305ba 0x2324463866b151e 0x30dc0178547105e)) (q (w 0x230431488c31172 0x195216ec17f0c5a 0x1d2c54e83eb0a96 0x80c45887cd0f82) (w 0x1e5439482cb0d3a 0x1fa42e3829b0942 0x192c27384eb0eaa 0x1234248857d0c8a)))) (q (q (q (w 0x18a445988bd0902 0x6021f1c66b0a86 0x1f2c3c685850912 0x22f4386879b087e) (w 0x20bc33586351166 0x22dc5da8bb88a97 0x303a2bec8c90cd6 0x191c14d857d07d6)) (q (w 0x1d2c4e4869d0b8e 0x22dc2c287910f16 0x604464866b151e 0xf8c2a5841d09d6) (w 0x231c2a18a8f116e 0xbc2a3882f1192 0x18a446188b9186e 0xb740bf862d1182))) (q (q (w 0x1c343cd843e8303 0x1db43e08c0087c7 0xbc33582dd0302 0x2a3c4648c37118e) (w 0x18a4461862d1182 0x2ff2017c17f1172 0x14fc46586091862 0x18a4461802f098a)) (q (w 0x5fc45c862d1182 0x1292017cbef0a62 0x29632a8653014a 0x19ac1f187c1153a) (w 0xe120c0ca510eca 0x80a16ec4b71496 0x6063aa81810f2a 0x1494294845917c9))))) (q (q (q (q (w 0x182c22985f88a97 0x194c20c85910afb 0x2a742a584990956 0x170a394c8bf0f82) (w 0x50453f842915f6 0x1e6e292852908b2 0x51412c826f0c91 0x114c2ff852b00aa)) (q (w 0x1e6c25584190c16 0x10bc394869d0b8e 0x150c335882f0302 0x22cc45e88bf0a8e) (w 0xb7446384e50a62 0x188c46286291186 0x60645c862d1182 0x1ca63048be917f9))) (q (q (w 0x1ca4465853f0301 0x230446288c305ba 0x232431686230c52 0xbc298817f1172) (w 0x12e40a18a7e8303 0x2a3cdc5250a56 0x108c4f647c9876e 0x114c22c841914fe)) (q (w 0x30a43cd4aaf917e 0x152c5f484b9155e 0x18b431488c11186 0x14c445c8547105e) (w 0x230a2a5c5111016 0x188c31488c50e52 0x193c2a588cb0f37 0x5fc45c802f0a62)))) (q (q (q (w 0x2f9a0c0c8c90302 0x604463454b896e 0x22e4298802f0a96 0x2934610402f82fe) (w 0x1d341f187a30f86 0x1c643d141818cd6 0x1f0438ccc21087e 0x139c3b7876d149a)) (q (w 0x123424581810936 0x19ac314862d0902 0x18a4316866b080a 0x1fa42e98af08303) (w 0x15fc2488a030c96 0x2ff434687cb0f1a 0x232c3048ad3164a 0x18a446088c30302))) (q (q (w 0x21d445988bd0c5a 0x22dc32788c51192 0x280a202c02f0c46 0x2abe523849b8ba2) (w 0x60446088c31196 0x22f445f862d0c52 0x22e446488751166 0x188c46288b702fe)) (q (w 0x2baa0c0c405005e 0x123431683e31482 0x1b7c3d043e38916 0x10fc13582ff045a) (w 0x1ad435c869d0d42 0x1dbc3b68a4d0f82 0x13145c1849909ce 0x1234240862d07c6))))))))) (q (q (q (q (q (q (q (q (w 0xe24161825887c7 0x29845a9864b00b2 0x20bc0c98b62880b 0x10143018c350d76) (w 0x230c61888cb005e 0x22e431688c10c52 0x29343c5858102fe 0x198c575876f0ee2)) (q (w 0x1fa41f186690ce2 0x22f445f848b0922 0x22dc46488751166 0x230c61888cb0b2a) (w 0xbc31188c50c52 0x18b44608181118e 0x2f8a1f1c17f1172 0x9ac17f822d085e))) (q (q (w 0x1ae434e86a1177e 0x232443a88bd0d6a 0x114c61644059182 0x274461785d116a6) (w 0x101424c8bca8f43 0x1db452689c909ce 0x15fc3c387890f16 0x22dc61883e31196)) (q (w 0x230c3d0841b0b2a 0x231c31688c10c52 0xbc31188c50302 0x1fa21f1c17f1172) (w 0x12440c580510116 0x109c2bf858114fe 0x1dc4082878b0886 0x14842738b530c02)))) (q (q (q (w 0x106c2ca8499097a 0xe143048c02820b 0xf8c52b81051706 0x230446185950f42) (w 0x22dc45f862d0c52 0x231c0178623118a 0x4160bf88b90302 0x30ac5d28851158d)) (q (w 0x1c620c0c5c70c9a 0x1e243c58a4d1392 0x60435043e38cd6 0x293422541818d3a) (w 0xf8c2c081810f86 0x123424584910fd2 0x2920c0c66b118a 0x1e8c1018c210812))) (q (q (w 0x1b5c38487510e1e 0x9ac11682ff03de 0x1ae435a869d0d42 0x1e2c54e8a4d1392) (w 0x6042bf87870f12 0x139443a88bd0cd6 0x18a446182dd118e 0x22e4462862d1182)) (q (w 0x232c557879a8303 0x230446182dd0302 0x232445f862d0c52 0x15da0c0c8c51172) (w 0x13c2116caf30286 0x188c0c042dd8846 0x4160bf8105005e 0x60635c8a0b0b01))))) (q (q (q (q (w 0x22bc1cf82d91595 0x48c0a1814d105e 0x3d422c88ad0a5e 0x2e8c27a8b7714fe) (w 0xbfe33585111016 0x80c6108a130149 0x29443ca87a50eca 0xec22343e38eaa)) (q (w 0x13dc2e180f5043a 0x106421185d113da 0xbfc25583e308c2 0x22cc45e88bf0bce) (w 0x22e428485010a1a 0x19ac31a85111016 0x2d944638b0d0b5a 0x1034207822c8077))) (q (q (w 0x2c3425b838508b2 0x152c5d18b7714fe 0x15e4358803b096e 0x5fc45c8a8f005e) (w 0xffa017c8c9020a 0x27b427b85c30462 0x291c21185d10c96 0xee30488bf0e52)) (q (w 0x1b2c1c3827104b1 0x2b6c279422d8a52 0x22fc1168a471806 0x12ac2908bfc845b) (w 0x17e42fd8459045a 0x2c34304803b0b32 0x414288880b151e 0x232c0bf88b91192)))) (q (q (q (w 0x108c5b2403b805e 0x152c2788a47045b 0xbc465803b096e 0x5fc45c8a8f117e) (w 0x50c579402f820a 0xbe0178bee8077 0x1702082c0370489 0x16020bfc5c50882)) (q (w 0xe5c606424596a2 0xe1618c869685ff 0x16545a984711759 0xf8e21484f6870f) (w 0x6121ffcc0309e1 0x18241ff44058e5e 0x2eb432d86c687ff 0x14ac05b84c08813))) (q (q (w 0x153c2298af70897 0x161c45d44618826 0x6441f544c1805e 0xf2c1ec88b110a6) (w 0xca45b8858e89e7 0x12c3ca844f01ca 0xdec1be84a10406 0x22b416c86570caa)) (q (w 0x1744326829b09e6 0x18b431188c1118a 0x1d2c39986e5153a 0xe7c35c87dd0fa6) (w 0x22cc2988553105e 0x232433588b710ea 0x2f3c260802f1176 0x231c01788bb08c2)))))) (q (q (q (q (q (w 0x22ea072c5e71196 0x163a250c02f0542 0x2dcc417854b972a 0x22ec07288b9093e) (w 0x231c33588b7005e 0x22bc58688c91196 0x1aec50d84f281cb 0x2a1c10e86030536)) (q (w 0x5fc60184270c9a 0xe7c2ca87a10ba2 0x14c4586879d16ca 0x3942608553105e) (w 0x22bc465802f1176 0x152c2ba44f397de 0x13cc20685870a97 0xbc45d879d081e))) (q (q (w 0x2425f40e581ca 0x118425044f388ba 0x2c3401788bb179e 0xf245b88b9088c3) (w 0x1d2c2c7818b07a2 0x191430186b50fba 0x154c4178b650ba2 0xbc45d84c10a62)) (q (w 0x118446488c70cd6 0x1302250c0e51196 0x22ec20684a10a96 0x1186230840f005e) (w 0x109c250ca870439 0x2d942ca87a102fe 0xbc45d879d07a2 0x39623080e5161a)))) (q (q (q (w 0x103c206854b0b19 0x22ec23080e50f3a 0x2e542ba454b805e 0x10342a585870e33) (w 0x22ec230879d081e 0x3965f780e5005e 0x11864178a771739 0x13dc223810f0b1d)) (q (w 0x230446285d10846 0x118431686231016 0x29dc35c87dd0e96 0x14c42a783f30aa6) (w 0xbc45d80e50982 0x232c463866b1162 0x306c150410f9192 0x43c01788bb01ca))) (q (q (w 0xbc2c788ba821f 0x12dc11684f08543 0x22ec072810f0f3a 0x17445b540e5805e) (w 0x3445fa422d881a 0x1034072871887e7 0xa84087879d081e 0x39601788bb0982)) (q (w 0x22ec07288970b1d 0x18545fe40e5805e 0x2eb42e88598821f 0x2fbc150c6091406) (w 0x158c2a886291186 0x39445f84c11456 0x230a230c02f1176 0x18b431488c10936))))) (q (q (q (q (w 0x22ec230879d01ca 0x1062017cbef005e 0x2f5a072c55b0aae 0x11862fc860108ee) (w 0x1306384871b0495 0xe322a5c0fb07c5 0xbc5f7854f8c12 0x160c50586ba8e33)) (q (w 0x16fc016821c8e53 0x1ab419a872f8b82 0x191219ac5c116da 0x176420c47518c16) (w 0x1e8602a82588f37 0x1e8e2fc86010c26 0xf8a1c1c5d50705 0x2fc43ea47c381fa))) (q (q (w 0x137458247e98932 0x21462e78b89105f 0x21d620785d91609 0xfa244bcb030675) (w 0x22be1cc86b917ee 0x1b2a225c44b0a49 0x106245cc611152e 0x22f636588bb8c1e)) (q (w 0xfa2464c3710d59 0x50429448cb8732 0x29061cc83ea9417 0x29de344835b0d51) (w 0x1b2253fc4531685 0x15442c34a8f875e 0x2b1e11c864c955f 0x1a2c322860d16aa)))) (q (q (q (w 0x173c5c48b050d5a 0x18b431188c1118a 0x1a5245fc02f117e 0xf0c36548c58632) (w 0x22fa56dc6111597 0x8e435647198e32 0x22fe30485db0c8e 0x2d92575c5c71405)) (q (w 0x9bc16647198e32 0x18b43118a6e95e3 0x1c6638c8b0c94df 0x1cba57bc18b0115) (w 0x12f43334afb96da 0xcd62ca8334960b 0x2e2a586ca47171d 0x9f43644b258732))) (q (q (w 0x2d4606a81849687 0x2d8623b84730a49 0xcea5b1c5310d75 0xcd44614b658932) (w 0x18b43148a6f1182 0x222017c02f0e32 0x185c363471980c6 0x1f5e3eb86609183)) (q (w 0x10621c1c5950705 0x9cc12c48c38c16 0x277e11189de96e3 0x2de615586dd0e41) (w 0x19e25c8c4d90831 0x2e56329865905fa 0x10625cec6110d8d 0x14aa5d0ca4717e6))))))) (q (q (q (q (q (q (w 0x7c1074ba381ca 0xfb200fc4e909ce 0x1ae25d2c6a30c7e 0x274c2c04bb58cd6) (w 0x2ee6207856e93a7 0x2efe15182a70dbd 0x2f263aa87bb0ce9 0x2f225e5c0b50a51)) (q (w 0x1982183c307099e 0x1ad25e7c4ad0cfa 0x1912183c6bb060e 0x12ec27a4bd788e6) (w 0xcd62e7833497cb 0x1b1a4e3c9c70f21 0x2f9e30b864b04ea 0xbba2f1c4730bc5))) (q (q (w 0x2f5c5b54be98616 0x178e2f18afc96d7 0x2c0a593c5d3164d 0x12f45054b0388e2) (w 0x2e7e5cf85849417 0x43a5ebc7730f69 0xdcc356410f8826 0x2a1c2e04bef8bae)) (q (w 0x2fde51b866497e7 0x622600c49f09d1 0x19ac5184c0b8276 0x303e511837e981b) (w 0x1aaa017c02f1169 0x35458e4c118d12 0x306e34186c8982b 0x1a2610c6830d8d)))) (q (q (q (w 0x4bc28d4c2d88ea 0x27862ca89e0985f 0x30c601480b303c5 0x30d6470862911a5) (w 0x99c23684d10601 0xc060ad8159044e 0x2dd209dc13b10f5 0x151c5164b758a8e)) (q (w 0xd5c4734c378752 0x30ee078880c9873 0x30f629b8a171481 0x239c52485111875) (w 0x16543004c3b8af2 0x31061cf86ba987f 0x290209dc13d0275 0x1f44694b5d96ba))) (q (q (w 0x1c8403882aa9887 0x4cc36d47218dba 0xe8c1f44c458262 0xc0c35c4c4786a6) (w 0x2902181c3a307d2 0x1062624c3991582 0xbfa2b0c5650ac2 0xd441f442ff8a72)) (q (w 0x1c43f543518726 0x34005887a8acb 0xa542e14c4b91ba 0x312e0038c4a989b) (w 0x2d6e29b8b5b11a5 0x234a627c07111a5 0x234a628c8df0c5a 0x2152629c8e30c46))))) (q (q (q (q (w 0x3156456807107b6 0x271262bc3991769 0x233a51ec49f147a 0x6cc62cc855079e) (w 0xa4c3254c5b833a 0x2c041f54c5d8bfe 0x17ac35b4b018d76 0x3186188811698bf)) (q (w 0x318e29580b70a49 0x2152632c3c10d91 0x182c1c64c67879e 0x31ae10885c098d3) (w 0x192a636c3991819 0x180c3254c6f8c16 0x312e46e8c4a98e3 0x5e2639c3bb076e))) (q (q (w 0x1b2a054c1750152 0x87a63ac27504f2 0x16545ec421f846e 0x27cc5824bd996a6) (w 0x19fc33149f390f6 0x9d43254c7785ca 0xd9c1b68c4a98f3 0x31f60d4882a98f7)) (q (w 0x31fe102829b0531 0x1a9a640ca470a51 0xb6432a482f905e 0x194c552832a9907) (w 0x1a9c35686690682 0x13c461884f6990b 0x171c10289d8990f 0x192a4ecc5bf0b8a)))) (q (q (q (w 0x2b041f54c898562 0x28d651a83ec9917 0xbba646c0b103cd 0x199c3308c8f861e) (w 0x324e25b86669923 0x12dc330830f0ccd 0x32541778666992b 0xd2451a4c95896e)) (q (w 0x171411b821c946b 0x4f40c44c978b7e 0x2af60a48abc9933 0x325a64dc2c90121) (w 0x2dc42fc4c9d8846 0x108c20c4b718c02 0x1b1c23b856e993f 0x2a6c32b4ca18d92))) (q (q (w 0x329616c86569947 0xc9a545ca8b1321 0x16745584ca785b2 0x110427b4ca98806) (w 0xc441fc83749957 0x23121fcc6ab1622 0x173c2e046c18d82 0x4ac05e8158995b)) (q (w 0x4ae2ec8644817b 0x1f1c30883b30d8d 0x1a9c3e283090b4e 0x198405c86ab1622) (w 0x1802657c67b0cc6 0x1f92658c5fb08e6 0x1fca659c07300fa 0x32cc65ac85d00de)))))) (q (q (q (q (q (w 0x13a265cc08d196f 0x1940494cbb81c6 0x21640ce87ee997b 0x49441c4cbf921e) (w 0x211a660c8ef10ba 0x330e47f886d024a 0x17ea662c5470b01 0x10ac64b4cc78c1a)) (q (w 0x12c41e9845d0006 0x331c2f08419179e 0x1f1412786011962 0x2c4435583090f8e) (w 0x198405c86a70b4e 0x32e40174bcf8cc6 0x2e43e283d507a6 0xba664c6630cc2))) (q (q (w 0x11146644ccb996e 0x17ec13f8279179e 0xc243e387c5049e 0x1a9c2d38b110d56) (w 0x2f3e33186610172 0x3326484807d10b1 0x263400580070eb5 0x2c003887e999b)) (q (w 0x1d0243fc00d11f2 0x3443380070016 0x344414ccf90ce 0x334648980070016) (w 0x334e3318a850efd 0xdda4e9c9d30d41 0xdde11983090662 0x171266ac17f0855)))) (q (q (q (w 0x16542e04cd78b2a 0x336e26b84be99b3 0x462574cae90d25 0x2d0c3624cdd806a) (w 0x337e30b8c889687 0x934670c6110bf5 0x1a46574869099c7 0x2ba624884951285)) (q (w 0x339629b85391099 0x20ca673c07311dd 0x191a674c8f50a72 0x151c4b74ceb8c12) (w 0x24da672cce5107a 0x25123fbc7f700e6 0x19ec3634aed95da 0x1cf6526873c99db))) (q (q (w 0x15d25e0c6691781 0x2a4a677c40d081e 0x14c42c54a9399ca 0x33c61398cce99cb) (w 0x14aa679c24d198d 0x18944294cf58286 0x33e611c864699ef 0x161a67dc48f0b05)) (q (w 0x17745f94cfd94ae 0xb0c1648cce97e7 0x340601c811899ff 0x2fec5694d03839a) (w 0x173c3234bfb8c12 0x31e630b8c789a0b 0x53a683c5b90531 0xebc3634d0980ae))))) (q (q (q (q (w 0x189c4354d0b8d12 0x1a245c48d0d90d2 0x1a9a685cd0b0c12 0x2b1c3564d0f8d12) (w 0x342c6678ac78bb6 0x170431388689a17 0x1ab443584210466 0x2c4433d85db117e)) (q (w 0x344e3438b109a23 0x129a68aca2b0d91 0x11b405f84350a06 0x5642c1858105b2) (w 0xdf461780bd02b6 0x276c50f86fb0f1a 0xfa43a187450e92 0x21844158397025e))) (q (q (w 0x1b242988a47180e 0x215468a88630362 0xdac1ad88591012 0x219c1a0831106d2) (w 0x1764344886510b6 0x2fe30486c6817b 0x1a2468780bd0d55 0x342c42b8d11199e)) (q (w 0x21962f7851c817b 0x1dba685c44d0a39 0x142164d0f949a 0x1aaa216c4c3183a) (w 0x2f3c331832f865e 0x2dfc5e74d118be2 0x14dc4304b7f8b2a 0xbbc0048b709a2b)))) (q (q (q (w 0x333c68bc2130422 0x1984333867f16ce 0x2db46674d198b2a 0x34762eb85c09a37) (w 0x170268fc62510d9 0x2d9c66785d31a2e 0x2d4c3008bd904e6 0x5dc4154d178b2a)) (q (w 0x18745b7827f04fa 0x2952690c8730c06 0x96410885c10ba6 0x348e02c8595199e) (w 0x1104692c4f50855 0x348c0fb824d0e5e 0x2e417382eb0162 0x333a691c595000a))) (q (q (w 0x174c365864b04ea 0x7dc1eb82589a4f 0xbbc69385e51a53 0x1ea45cc87d70d06) (w 0x219c1c3845d0826 0x109c2148b870bea 0x165402c8d230e82 0x349e31888528f53)) (q (w 0xbbc6948ccf049a 0x106425886610d0a 0x1d0421387a908a6 0x21742ca88671a46) (w 0x12fa3d4c38900b2 0x1d02691c42b000a 0x348a694c4290976 0x1d02695c41908a6)))))))) (q (q (q (q (q (q (q (w 0x10342138bad097a 0x199c5428d291a56 0x219c2fa80590f52 0x11643a047a98b2a) (w 0x13ce2798d2d897a 0x14c659c08d1965 0x11745e587409a5f 0x8c410888531a5e)) (q (w 0xc3c30886bd199e 0x13cc33086671732 0x108c213844302fe 0x17ec42e8867081e) (w 0x2f2e2ca87a91962 0x349600280b11a49 0x2e1c0fb8cc70bc9 0x34943a08429042a))) (q (q (w 0x12c433086850d02 0x106454285fb08b2 0x219c3d48cb11796 0xba43974d258b2a) (w 0x1794690885707a6 0x295c2fd8ccf198e 0x219c6588419150a 0x8446934d2f8b2a)) (q (w 0x7dc30e85d30b82 0x198434284e11a5e 0x15c21584ad1472 0x3494430845d0006) (w 0x17ec6588bcb0832 0x165443384490f52 0x1a1468b47a990ba 0x2a142568a390cc2)))) (q (q (q (w 0x1c125e5c5950826 0xe7c247829f0356 0x20ac4318a9310b2 0xc6c0bb8a5d0796) (w 0x1cbc17186630632 0x11dc42981f90bca 0x32ca382c86d10e6 0x84c2e0823d0486)) (q (w 0x1a5c667866305de 0x1064305860f0e0a 0x10ac42988571796 0x95402a825700a2) (w 0x217443380030012 0x1ea43008b5304e6 0x22ec5cc47058b2a 0x219c2148d291796))) (q (q (w 0x22ee3d48b530b2a 0x1064691860f1731 0x14dc5af4a938b2a 0xf341a7886310b2) (w 0x215408e880919fa 0xc24186885704b2 0x21cc10a82e505c6 0x18045a982730c06)) (q (w 0x2d7e2ca8a850826 0x2d7c5e5c60914a9 0x10ac013802b1526 0x219c43087051176) (w 0xae3d48b5310e2 0x198434286810429 0x295210ac4130962 0x10ac10a84190afa))))) (q (q (q (q (w 0x18045a9827310ce 0x85601585950f52 0x85457980551175 0x16543d486010056) (w 0x217412a8d268057 0x8562ca87a90c02 0x2e6405a86bd0a59 0x14b625e86610cce)) (q (w 0x2024382c5071145 0x126461880ad023a 0x21545b882ed0cce 0x333c11982130422) (w 0x18045a982730d06 0x2dc245dc6690b2a 0x228c42a821707a2 0x2b408e88090a0e))) (q (q (w 0x2e643bf84991862 0x14b43eb86691176 0x5fc42f82150e82 0x103c21184270886) (w 0x21c43d48b530056 0x346a015c59510ce 0x13cc5a9860104e6 0x19f42ca840d084e)) (q (w 0x33c210ac02b0cfe 0x2e1c6588b530bae 0x34a410a84191a56 0x19fc33e859510ce) (w 0xb468c42158056 0x9cc66785d70b82 0x14b6015859516a6 0x1cbc01682eb0e81)))) (q (q (q (w 0xe3452a47a98b82 0x1064658852d08e6 0xac33f867d10ce 0x33cc52a452d8b2a) (w 0x346c2ca81f70f52 0x854333852d0baa 0x85601585950cfe 0x14b633182e3179d)) (q (w 0xcbc17747a98b2a 0x165433086630172 0xcbc1748bce865f 0x165410a86630f52) (w 0x344430042158056 0xac10a82510bf6 0xcc4356432f8b2a 0x19f420c85d502fe))) (q (q (w 0x333c1288cb1065e 0x85443382e31702 0x2bea197c5950056 0x10642ea87a987a6) (w 0x19fc1778b671962 0xc2ca88670cfa 0xcbc01582150012 0xac2ca832f179e)) (q (w 0x8c411a8cb2865f 0x9540288ccf10a6 0x13ca11ac85d04e6 0x180465884190846) (w 0x199c10a800310ce 0x13ce2ca832f150a 0x170402c823516a5 0x13cc1288ccf0bae)))))) (q (q (q (q (q (w 0xcbc331867f042a 0x1062015c5950056 0x2f6210ac60b0ba2 0x1a0c10a85e5081a) (w 0x198c542867f046b 0x2d4c64b8ccf05c6 0xc02c825504a2 0x16542e2823710ce)) (q (w 0x1d02197c02b13a2 0x198c12c80b90432 0x13ce33f8c770cc2 0xb943a0821904b1) (w 0x228e33086630172 0x13cc45186850469 0x219c13985f5199e 0x27442ca85c5046e))) (q (q (w 0x96211ac32f0056 0x217245dc21707a2 0x2bee4298a938c62 0x14dc4158a1102e5) (w 0x147c28c812f0a62 0x218c0e888589423 0x1a7c280834b0236 0x28443be89c90d3a)) (q (w 0x218442f87051012 0x1d0469684bb016e 0x2bec141821913d6 0x126461888bb10aa) (w 0xc6c3418b9910e6 0x19a43428319062a 0x7f427988a310e2 0x171c2ca85c510ce)))) (q (q (q (w 0x1124197802b13a2 0x1d02197c23516a6 0xbac64b44f38f1e 0x13ce2e284f3000a) (w 0x934429864b1a3d 0x8d41978ccf04de 0x27442ca85c5046e 0x2f2c2fd42358056)) (q (w 0xbba197c595046a 0x1e3e0fe821707a6 0x103c34b866319ee 0x27442e282370bca) (w 0x18740fe886d0056 0x8d42fd832f1962 0x19f45e748538b2a 0xac4e885d50832))) (q (q (w 0x219c2ca82351962 0x13cc02b8d209147 0x218445182e910ae 0x19843c784b109b6) (w 0x106433e8a57150a 0x18740fe88530baa 0xac2e289d110ce 0x18042248cb10bf6)) (q (w 0xba61978595046a 0x14041a780d913b1 0x161c08e88631012 0x171464b8029004a) (w 0x5da279c85f10aa 0x8643a0805300ae 0x21845b7882b09e6 0x198442b84ad0962))))) (q (q (q (q (w 0xb941858309061a 0x295c542868505c6 0x331c10a8871199e 0xcbc43982e90b9e) (w 0x27442e2823710ce 0x180c30084490056 0xba62ca82350bf6 0x85466782e71509)) (q (w 0x171411b8867198e 0x8d42fd802b13a2 0x2782197c2e90b2a 0x1062279c40f0cfa) (w 0x18442798b990baa 0x2e41738661199e 0x27442e2823710ce 0x8d465885fb0056))) (q (q (w 0xba619782e90b2a 0x13ce66786110d2d 0x13cc0fe86830c39 0x198c54284190baa) (w 0x17ec658832f05d2 0x27442e28237046a 0xae43385950056 0x206a11ac33d09ed)) (q (w 0x25f2174c5010a0e 0xba617488270a06 0xcbe4a68511102d 0xbca279c5111011) (w 0xbce187865f0172 0xba6174832f12b5 0xcbe40a85031269 0x1e3e27884410675)))) (q (q (q (w 0x214e1dd83b7199d 0x13c451c47b00d1 0x27660b981790d96 0x27ae16382c1199d) (w 0x19840588339191d 0xce654284ad09ea 0x1932508c02b10dd 0x6345a84b5f8bb6)) (q (w 0x1c7e38f876096a3 0x218a3b0c4430079 0x27c64f887e50366 0x238a589c2cb1625) (w 0xf3c42a8b130c4a 0x312a456c3cd115a 0x1632589c2bf058a 0x3240904b678aa6))) (q (q (w 0x2e0662787ea96df 0x21ea346c68d0831 0x1b025e5c0e901da 0x14c61646c189ba) (w 0x22b61e588ac985b 0x31ea537c63114dd 0x27c465f435d86ba 0x3be0778bca93e3)) (q (w 0x1f1a5d5c6811755 0x104443a47c7801a 0x7860f08ca890eb 0x2e6210ac5a90429) (w 0x10042534b999506 0x2f262d18bc8894f 0xcfa5e5c1ab186d 0x1034150433f9176))))))) (q (q (q (q (q (q (w 0x1b54375807e8543 0x25fc0c9884c8dd7 0x21fe47c887e9177 0x30de54286970cc5) (w 0x2e12627c5310a51 0x87a5c2c9d10b2a 0x20e210fc02d0b76 0x2eb22ddc7e30922)) (q (w 0x169420a8c778b52 0x169c2d4864698f7 0x32a60d28834991f 0x32ce2e0817f0bc9) (w 0x23a65fca271769 0x16412c4cf180c6 0x2ed267bc5fb0bf2 0x32c430e4d11873e))) (q (q (w 0x343bb4d178bf6 0x34664c880070016 0x257266accd50b89 0x13d268dc9590cd6) (w 0x289c35c4d2189b2 0x11ec0354a2797f2 0x185c34888c088f7 0x263433589948d23)) (q (w 0x19ac66649919322 0x2c00687771452 0x7a23bbc991000e 0x1694003800b001a) (w 0x348e00681e29323 0x25b234ac4d90d29 0x1cfa692c84b0a7a 0x19ac473473f8e16)))) (q (q (q (w 0x34a625b86609a4f 0x14aa695c4b716ed 0x11645d44d2d828a 0x34be21485c29753) (w 0x192a698c6870d55 0x12646274d338c32 0x284e5098bb4989f 0x2f0628d8bc10d71)) (q (w 0x34d6437802b10d5 0x2bca69bc2d90651 0xe0269cc05500b2 0x149409184991946) (w 0x1c3c24ca38a56 0x261e4c3800d0016 0x34ee006800703c9 0x340058007110d))) (q (q (w 0x1afc3234d3d927a 0xb1c5af4d3f8d52 0x1a1c53584189a83 0x185469884189a87) (w 0x19342ec8d430d8e 0x1aa2698c6991516 0x221a321c6c70c86 0x18ac4cb4d4380e6)) (q (w 0x49441e4d458c5e 0x190e3218d309a8f 0x2d526a4c5cf0e5d 0x2b444c382c10c56) (w 0x34005800703ca 0x190c2d586891322 0x34c41608d41079a 0x34f4039800e8c87))))) (q (q (q (q (w 0xf345aa4d31800e 0x2b444c3862b16ab 0x2c003899103ca 0xef434c8a8b001a) (w 0x1aa2545c6430772 0x339c3f64d4b8cf6 0x24e4226895e99cf 0x351e09b8d469a9b)) (q (w 0x2a2c16385db1a7d 0x113458e46438c86 0xda430b8b549517 0x261c315864306de) (w 0xdbc1b486090c2e 0x18bc3ab4d3f8c86 0x354631789829a9f 0xdbc1b48d4f000e))) (q (q (w 0x35440054d4f8c86 0x190c1b4836f1a9e 0x169c1fb86469a9f 0xdbc69f8d4f001a) (w 0x16ac363864306d2 0xda469f8d4f001a 0xa0c6a4864306de 0xda41b7899106be)) (q (w 0xdbc1b48b550c86 0x1a94460435f8c86 0xef416086430c8e 0x205a1afcd3f06be) (w 0x224a1b7c0e301aa 0xfde005800d000e 0x5e40b9804f00d1 0x4bc09b882a8c87)))) (q (q (q (w 0x230609388328d4b 0xdbc40680d711a9 0x6540cc87f896ab 0xfde4b983f69a7f) (w 0x2c00680070ead 0x3466647579306 0x353e22089b4999b 0x2d426a8c0e30655)) (q (w 0x323427a4d53824a 0x33861278ce09aab 0x355e1a4819707d1 0xdec1be804b0495) (w 0xdac1ad80fe9ab3 0x2fe26adc0090006 0x1942b64d5d8ef6 0x32926afc17302de))) (q (q (w 0x169c3534ca5893e 0x18ac4a04d618b56 0x241774d638c62 0xea429e8a269acb) (w 0xdac1b98d3c944f 0x6ee0dd858e9acf 0x2f4a6b4cc0f0a39 0x255a6b5c8d516aa)) (q (w 0x185c6b6c9550c3e 0x1e943034d6f95b6 0x35ce29f87549ae3 0x35d62a1853f0eb1) (w 0x2d3a6bbc4590c01 0x150c6b94b4f8a1a 0x35e611181da9ae7 0x746ac81eb03b5)))))) (q (q (q (q (w 0x54c69b82d9194e 0x740ed4d7b93b6 0xd341a286de9afb 0x360602f816e9aff) (w 0x320a6c1c4990ca5 0x254a6c2c9591a36 0x1c540ed4d878b2a 0x362e00e8d898dae)) (q (w 0x2426c6c24d14c1 0x7f461b4d8f888a 0x364e31089529b23 0x173c3544d958b2a) (w 0x192c31089569b2f 0x1aac5224d9992a6 0x367648589ff1b37 0x25644ad8ce51769))) (q (q (w 0x36661498d9899cb 0x255433185951501 0x37c00c832a9b3f 0x54c4ed837f188a) (w 0x2a8c28687431aea 0x256c5228a3107d2 0x2354444894f1246 0x3686485819f0732)) (q (w 0x165468ec2111a39 0x19fc4458a811b47 0x91c6cf86691b42 0x308a6cfc955049a) (w 0x18ec2a18c238e12 0x19a435b86b904d2 0x1d0c3e98d9d07d6 0x276c1a083470686)))) (w 0x256416c837b13fe 0x22244a7819f1b3e 0x91c485839911aa 0x1b3b))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,846849518089030855946956030024),(21,1094503917570736158),(23,1425454),(29,8966104026352293486731),(82,916177787583101432530488442964),(84,8117414157133615882380),(94,9335174030106943537182),(95,1139544862318485692),(103,121508719665298),(114,1026942225773822109),(119,716156463526002742),(130,70124486732194071539032209),(135,9335169527061703000269),(149,136905372827849),(157,6715331001493094449206),(168,981886983952629915),(169,3383607),(191,127008761258150),(192,37783211944482009621430304),(221,15100797081),(236,80273610948643),(237,10847144907794660253702),(240,29922832695026112912244742),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(257,194620672491619),(263,12027736546106405347334),(266,8892398125847945208020),(270,819750800968704134),(271,128106460790951),(278,1135039612953878729),(279,127243279689435022388150280),(282,118210789040295),(290,29319845722928921511723030),(293,10994736874783114616842),(297,1062978718233223343),(300,837765199746654346),(334,1080959577744744497),(336,9335142504913780293833),(366,127008023134409),(367,11289920813158069854226),(368,11289920815357093109778),(372,1117015867252736089),(375,837769598330101906),(376,1089973376620331187),(377,134704335896755),(378,1089973376620322962),(383,29319808829428677921341469),(384,212523165492200682788326650029407069528578917757329434),(385,114859759342597481028821024),(387,517249969341432039186687935647780430217282),(407,963853889651286094),(410,9187573055923731357870),(412,1094498968695120058),(413,126458267320520),(415,571983915489858026226276548746),(424,11806208973589042167833),(430,869296444452053046),(431,139104932995265),(433,136904768413865),(439,963853886832238615),(443,1116998273120755879),(449,9187573052624927908041),(450,1135043461982617789),(451,8966180598543021744346),(454,136905372827879),(497,127008022642823),(499,11806479192865622130736),(505,14429085719),(507,1008905284121591904),(508,9187577530932499062936),(511,9335137998014275797193),(514,29319845686869884500394006),(516,626471110829865676385589756092),(517,14794739153262386675778),(528,16242262243),(534,73148498570861901959028936),(543,931039717331005828323848421448),(549,8929215044004330766538),(551,14942159955973048975366),(552,12175328513094859710474),(559,1053963273782313164),(560,9298240006267967611082),(573,1067447680156934282),(575,118210789040281),(578,968361891486449817),(589,1139543212648358089),(592,1085467577432727686),(594,12470404365078758055954),(595,282280555275775397087943393298),(596,12470512453668838203410),(608,2150183021712667094620374800023562),(633,5829855740962542395422),(636,1040449725516660871),(638,122408203798455938494070850),(642,72844901912760708811284618),(657,986406529518493846),(662,9187577560622870315189),(677,127008022716551),(679,1139547611097555175),(688,1026944424931295389),(690,819734302320672799),(696,1135030266232520860),(697,133605361377430),(702,1085496717980950733),(713,1621353595046060072),(715,15705358563),(716,16242229475),(717,136355885326525),(733,702640713217220636),(741,13282196226605860044872),(742,13282160193960348811304),(751,136905573867689),(752,9187577558973267345608),(753,623996742093032377857938645192),(754,1117024664621220008),(771,13429734148749316948012),(781,9298244509318241878237),(782,1135039063399170220),(793,14905473672996545216558),(801,544755279439118145865691332752),(822,13872496542212319518776),(826,13724918087124272185396),(827,13724936101522781667380),(828,13724936103172250435636),(838,9335156008563756302517),(839,1135043461982863572),(840,76473708765689468830515373),(841,1117027414004367540),(842,1135041812513841332),(843,1135043461982617780),(850,711654509138894875),(864,134706416558269),(871,14351864145614343323654),(872,13651153631026661179442),(873,14499438098204019736582),(874,14647012050793696149510),(875,14315123789751604543522),(876,2312442300355490579888528234397714),(877,15089733908562725388294),(878,14499591230488700059682),(879,15089887040847405711394),(880,3449143),(881,3514655),(882,3547451),(883,61357597517900201402712124),(885,193138595101796551330933850118),(890,3514649),(891,3547417),(893,3416349),(894,3514653),(895,3383583),(898,4464634531228745654297),(899,3547423),(900,14647165183078376472610),(901,14794739135668052885538),(902,14499591248083033849922),(903,3187043),(904,3187015),(905,990912324880752787),(906,3186983),(908,6494033124652764766344),(911,2711851),(912,18611220377559431438428876180721778719),(914,3186995),(916,37782916796576829731733536),(917,36574286156372784414244886),(919,8560329705972183711912),(921,3547447),(922,136905573802167),(923,3416379),(926,1878131345130750012),(927,11695686131284848214050),(928,711649014735487006),(933,3547457),(934,14647165200672710262850),(935,2028448957264014187361744988487686),(936,132506923630797),(937,3318105),(938,14942313105852063088706),(939,1035926881885814886),(940,15052993570294320398402),(941,1089951383434608754),(943,1080944184179867760),(944,896308694488260742),(946,3187027),(948,702641815480746012),(950,3383639),(952,3449175),(953,3514711),(955,76171477310752275358351477),(956,2842945),(957,2842911),(959,1135043461982617785),(962,1053922586415644778),(966,3514721),(967,128108541436114),(969,4685796233235572398658551666794634),(973,9187564044325960188108),(974,1094498417932353582),(976,837765199746654363),(977,71032730754029767500349595),(979,127008023060630),(980,9187523510829667803318),(981,1292566082363998234),(982,11585118278274758623261),(983,1860050425496748082),(984,3416435),(985,3449203),(991,837771247530205330),(993,127008022913159),(994,837771247731761298),(995,1026919683100868776),(996,68915893012521213693763723),(999,11806208973589243494429),(1000,12654984380961251581974),(1002,10551929453568162258970),(1003,9003105606939157643476),(1007,132505983885488),(1011,76473708761179824573751496),(1012,708168201471382084932696539167),(1019,119856431841327),(1046,1558361475721682970),(1047,9298280542513307353309),(1064,76171514204273961842016477),(1065,7121294485151041167390),(1074,12765628834750780497946),(1082,1135044011537342665),(1083,118211795427475),(1085,819735405792378934),(1087,837768498281513018),(1089,864771402066083904),(1091,80273610948686),(1093,963869287847886934),(1095,981864992377716826),(1097,1008886590141939808),(1099,8486529216131899162824),(1101,11326598117525976858630),(1103,11585118263981107462170),(1105,1067447679351627914),(1107,11584825526706189361181),(1109,1135006073687965820),(1110,12953460790),(1111,940931153109499728499986358304),(1116,1139539913106604205),(1117,9298167905236373741599),(1118,76473229087281614337671356),(1119,1139547611097555113),(1120,6862891406993494630427),(1121,8892398125847609508040),(1122,1135041812513849533),(1124,136904768495769),(1125,11806479192865622130720),(1219,1053941280395296874),(1224,124806650757288),(1242,133605361377478),(1243,16644964472),(1244,1884273),(1245,16108011694),(1246,2629919),(1247,1445673074652561430),(1248,11437373169657520209951),(1249,9150666047626010296409),(1250,10551947470165694996502),(1251,1589806406348177440),(1252,3449209),(1253,36573843362462369216593952),(1254,36574286156377732283760672),(1255,8264979067335235330075),(1256,1094503917638443206),(1257,36574286124867380446691360),(1258,36574286124865180886564896),(1259,2892063),(1260,626464157735231702525732356240),(1261,3383611),(1262,139104933011640),(1263,16617053857906804222948496783695994914),(1264,614091710584585833374241325254),(1265,9039999100585275711690),(1266,86441553801713007995387935),(1267,708131022280062442320593084447),(1268,8855139778499468304443),(1269,8892199937224012447774),(1270,118210788794503),(1271,16108011627),(1272,1008911880251637793),(1273,601707171482019217629267410998),(1274,11437526296992653131814),(1275,11584848044704326213661),(1276,86441553801710807428620317),(1277,139104596893867),(1278,2629947),(1279,309514328670813196232205615135),(1280,8154325639884241059904),(1281,139104396075240),(1282,2028478672963555933725056765018140),(1283,1044962122311065775),(1284,1139547611231568050),(1285,1094495670428213395),(1286,136905574195401),(1287,12952387614),(1288,1058472916629209118),(1289,13688047119174080364604),(1290,2892097),(1291,1445708812874547232),(1292,9150593972441799458873),(1293,3121473),(1294,309521584070549411513952895005),(1295,3383643),(1296,2892123),(1297,2842939),(1298,2580767),(1299,37783211917454912755327005),(1300,1134987379708313724),(1301,1139536065151606984),(1302,29319845722916825407553568),(1303,1139536612692541596),(1304,36574286084320138514333728),(1305,2629943),(1306,19647073926779507122053142),(1307,1414228693312036890),(1308,1139544311555875029),(1309,1292563883072208918),(1310,284753715345052498618726211606),(1311,26599578080272879938953242),(1312,11806479192865622065184),(1313,1292563883072307222),(1314,9150548936445525671993),(1315,1139536064883155144),(1316,9150593984536427307062),(1317,8966203116541158547657),(1318,3416445),(1319,9187347831406638301320),(1320,14315123807345938333762),(1321,16980418748),(1322,16107421726),(1323,133605831188693),(1324,12885827648),(1325,16107700288),(1326,15906644173),(1327,1139547611231699122),(1328,1094504467595583658),(1329,3416411),(1330,2842967),(1331,139104933011688),(1332,9187528005075795230806),(1333,139104395829424),(1334,1085494517078286505),(1335,136904835448911),(1336,15436333086),(1337,15704768542),(1338,1134992872366907451),(1339,1139547610493149365),(1340,9298212941231439749181),(1341,12885426223),(1342,12886327360),(1343,1139539913509396685),(1344,15436791894),(1345,16309330130),(1346,133605831123122),(1347,16174620839),(1348,8486340030308973068315),(1349,264946977058585753522872246294),(1350,16108044462),(1351,1139544860908806325),(1352,128657894260832),(1353,10603585566),(1354,1085494517279801480),(1355,129206173802669),(1356,94905289007684416478355482),(1357,3039547),(1358,3383667),(1359,1445719259778662450),(1360,1715907196183052320),(1361,37783211921949166198521888),(1362,3039543),(1363,905332389169143944),(1364,1135037413930401964),(1365,3121463),(1366,1445688469694595098),(1367,16980386011),(1368,2028404384168011861222355525255174),(1369,1693481561117065272),(1370,13872496542762679066649),(1371,9298275992726473170974),(1372,16175169585),(1373,9150639008432972570679),(1374,8265127720761850642528),(1375,1116976274834137143),(1376,1445688469694529562),(1377,19647258443769736394440730),(1378,9150422825756194070571),(1379,16712081577),(1380,3121467),(1381,1139540462862180509),(1382,129207784136843),(1383,11806461178466844147744),(1384,1139543212648317098),(1385,1139544862318485724),(1386,7084261359569871495198),(1387,13651108582383788974135),(1388,1445686270402904086),(1389,1139539913106366621),(1390,1008893187614048303),(1391,139102986403957),(1392,139104060407989),(1393,11585073225236054728730),(1394,7121204408759574691976),(1395,132506990731465),(1396,131947905556497),(1397,139104396075113),(1398,1135040155125456974),(1399,9150449786876590481433),(1400,7084346957107501006992),(1401,1094495120404332698),(1402,1026944424931451080),(1403,79723989368865),(1404,7084252354570109820987),(1405,11678236702),(1406,9150670557827942875336),(1407,7084401006900703273116),(1408,940931152814351823320633540640),(1409,1026942225236975816),(1410,1094498968963268755),(1411,7084382990303103352984),(1412,58337054090517623562469515),(1413,1135044011537268948),(1414,76473745663678469782593736),(1415,1094498968963555482),(1416,16712106153),(1417,7121262966551994310710),(1418,1292586425544015904),(1419,29319845722898681519357974),(1420,120410617782426),(1421,10551929440923711389721),(1422,27808651491856696322809878),(1423,1099011915513651410),(1424,1292583676697788442),(1425,73752592532275843088703636),(1426,616566985867709920896671506464),(1427,1085497268072095913),(1428,109412682498185),(1429,136905372786864),(1430,29319698144468883111936022),(1431,16174678121),(1432,13873036977466138624049),(1433,86749319432977109074837529),(1434,29319698112917294823981078),(1435,10551803340134145040406),(1436,68916704768357243251392650),(1437,5756068777307792465944),(1438,12765709902292852490266),(1439,29319845736440270149648410),(1440,900821639964467334),(1441,139104597278893),(1442,1950088878576943126),(1443,1441240395807162424),(1444,16926990841650492131721238),(1445,2515308503280075497729613917339700),(1446,1085494518957400233),(1447,12987052816778052313120),(1448,10551785325185745502233),(1449,1094504467595583690),(1450,963870386016215063),(1451,1139543212715376813),(1452,55616491349509745386070151),(1453,450647957474929413375727951926),(1454,309517654212968340240143351840),(1455,136905372336297),(1456,130306826453197),(1457,1711489362825150524),(1458,126458267238483),(1459,123709756276893),(1460,15100747921),(1461,1135039612953886923),(1462,136904701657257),(1463,6789217058629136621704),(1464,8670987639222433071242),(1465,4612208486017445355549),(1466,37782510927659966457446429),(1467,14430126215),(1468,2271877479334687806636249575604240),(1469,1121529914053157077),(1470,15101296673),(1471,9187577560622870356153),(1472,100065222246431),(1473,623996742166823858302160109778),(1474,8966176093294126874824),(1475,1044962122311319752),(1476,136905574195431),(1477,616566985867709920896671514656),(1478,123709823361169),(1479,1139547611231781084),(1480,1103507267192979656),(1481,1711502556964552764),(1482,921139219441970303187357958226),(1483,12765561280205473407007),(1484,9298276039463033012434),(1485,72846488039968136470396960),(1486,1139544861915447469),(1487,36574286156395326617550880),(1488,76473745632148873740386504),(1489,8412701696994047139994),(1490,931027628072796158036596424736),(1491,3514715),(1492,1058466323049701515),(1493,1139544312226996437),(1494,1062978719844090060),(1495,1697892797673570336),(1496,1044962121573015718),(1497,118211594150041),(1498,14020088512500852293692),(1499,132506990280809),(1500,8265136760399987286172),(1501,1139544311555612853),(1502,15101173963),(1503,123616834470152191827386402),(1504,7708172377343631389729685710012442),(1505,134156726722611),(1506,1292568831210225696),(1507,76171514199766513923948765),(1508,297140974714950986839901093940),(1509,4612122915974116933661),(1510,1950094376806318112),(1511,9187577560622870315190),(1512,1540340479806816278),(1513,284744042757759830836367278102),(1514,1139544860908806301),(1515,3039575),(1516,76171292834334579537576138),(1517,9335137998015014060236),(1518,2271899778577775247328590166507564),(1519,2271899778577775247328590166507581),(1520,16617053865335653605904364094353457158),(1521,2271889873848535090615370251567138),(1522,133605092409491),(1523,139104597450925),(1524,851282596369686674),(1525,7626953570371634206016490371997718),(1526,1878069771875745852),(1527,136904701190297),(1528,120960977616923),(1529,1085494518957547689),(1530,14429634643),(1531,94909679945346522674585626),(1532,12765709898993713274909),(1533,1139543212648267957),(1534,9335169527061367455956),(1535,544757697290793403921059741836),(1536,12618090910408166268950),(1537,132506990485703),(1538,1558296054712623130),(1539,1139536064882999453),(1540,1062978719844114637),(1541,720663362091008147),(1542,309521584070535900715876286496),(1543,1562782060006162458),(1544,139104932528309),(1545,9335115476166841434269),(1546,227808473021290068920909422617),(1547,1441249191900151840),(1548,1666456664415027250),(1549,1139544311153000629),(1550,1089990971021230278),(1551,1089998118048161993),(1552,1139544312226742453),(1553,2271899778577775211286597128749090),(1554,1085494518957547718),(1555,1085494518957662409),(1556,127008022667399),(1557,132506721984657),(1558,111611974123661),(1559,12765561280206010277917),(1560,116009685147786),(1561,1058466873409249419),(1562,15704965174),(1563,9298276039463032750258),(1564,9150404751430072582169),(1565,74960116147105199498666038),(1566,309514329630138468605683433504),(1567,1094503917571096746),(1568,14020088505352482938909),(1569,100059182391327),(1570,123615100291544634567647238),(1571,11806479223652350337056),(1572,37781330205425513064038426),(1573,819754099772031030),(1574,1044962120431968431),(1575,120406858768467),(1576,15436529718),(1577,16107618358),(1578,819698566514982929),(1579,114852565094406981989965883),(1580,100059853537310),(1581,819708462119526417),(1582,1085497268340605103),(1583,14020088509751536091179),(1584,57128423418805974448898184),(1585,120960977551507),(1586,1139544860908757149),(1587,106115086336030),(1588,1121528814138876109),(1589,1044962122311000233),(1590,309521584070535900715809177632),(1591,132506923409584),(1592,16174678125),(1593,7121294492848293650486),(1594,139102986313901),(1595,1058471821681836236),(1596,139104395698349),(1597,15772459226),(1598,5829873742162616893457),(1599,96218676338727),(1600,9335079442422691332250),(1601,13651113095330338922551),(1602,616564261504849560192244039702),(1603,118210788909194),(1604,132506990272685),(1605,19647258443765338347929626),(1606,98416425255046),(1607,16175112368),(1608,8966135548799832473746),(1609,1094498968963571890),(1610,73450582456316567458594962),(1611,8523413684433464967302),(1612,720663362091008139),(1613,1085460429667442824),(1614,69823804979450584575099014),(1615,8523422700980582056135),(1616,76473561110659443088392348),(1617,544759813427198308464242081834),(1618,111829918476942290041921591),(1619,11437499272096421175334),(1620,7084252339176946802713),(1621,128107534688406),(1622,1121528813870399654),(1623,9335174031210683580598),(1624,129207784546474),(1625,9150666051479267508390),(1626,86871082909743),(1627,10604380207),(1628,792720405232156719),(1629,12617969311018801094687),(1630,7563957791726800871560),(1631,12802603403636021887036),(1632,837756402579128347),(1633,8855274911783164182555),(1634,12987070831177165439005),(1635,1085496717980573866),(1636,105563719991343),(1637,11678236816),(1638,8929251051358054056050),(1639,810742502202261534),(1640,864790096045736000),(1641,9298276039463032791218),(1642,1040455773099180166),(1643,1094503917571063974),(1644,1094503917638443174),(1645,995415378779332754),(1646,7416311777694326096007),(1647,139104395583661),(1648,1139539913509134509),(1649,1139539913509036205),(1650,7707929740795434395092829399072828),(1651,102264245534767),(1652,8264979100320718872634),(1653,1139543212648366256),(1654,1139547611231781052),(1655,1135028616763613340),(1656,792728652911714449),(1657,1085496717980590253),(1658,990912328102027403),(1659,8707921672960638042284),(1660,1085497268139139241),(1661,12987016787981905813536),(1662,133605831221461),(1663,8892141388778314014750),(1664,7416311777694326096017),(1665,7416460396482029322385),(1666,1121528814205984944),(1667,8597223194668955984042),(1668,7490215850328657715346),(1669,12765628834750780792858),(1670,128658296782878),(1671,3121495),(1672,114852565094406981989916701),(1673,139104932765865),(1674,8043492053604476100638),(1675,9298240006267967209642),(1676,1116991675178483832),(1677,9298249001915302977622),(1678,1121523315976298665),(1679,131951998918686),(1680,134704604553366),(1681,68915413320611904489603206),(1682,9150566931049000927325),(1683,9150404784419448447030),(1684,1099011914909573335),(1685,133605361377415),(1686,990912328102273181),(1687,1044962121572728967),(1688,564555065922452710034360057903),(1689,132504909906093),(1690,1040418382992457758),(1691,11437499272096421175318),(1692,1094495120404078731),(1693,8412526040113959207050),(1694,98967590600782),(1695,1008885483583037465),(1696,136905372475561),(1697,657601420891381777),(1698,15705358383),(1699,981870484633411611),(1700,75264524642109965081100456),(1701,1139547611231748280),(1702,1008926170479853643),(1703,1094502817254269129),(1704,11437373169657520111647),(1705,10551803352778528759833),(1706,968389380619190406),(1707,11806208974138932191257),(1708,777516413555760094553181634604),(1709,9187311814154826997899),(1710,10588994098295986184221),(1711,41875225666782005104206695762565955729),(1712,2040037),(1713,1916975),(1714,837769598330101899),(1715,1121498023584800846),(1716,27808651491857247890653210),(1717,35560540662162895937369245264870891546),(1718,131957100560470),(1719,76473302838225811004432470),(1720,14905473674646081077292),(1721,122408351372412926619615298),(1722,123315045737123898500644930),(1723,1058470171944239243),(1724,10847144909444330348550),(1725,562195989859546511480684886221122076860462),(1726,10847144907794660253719),(1727,123617129618052973334986786),(1728,56825417187140972093513867),(1729,1666447868389384290),(1730,7505115548278825726657081645686839),(1731,8966176090544206037078),(1732,2069053383298060412922936460328966),(1733,2069053383298060412922936460328983),(1734,8966180598543021367469),(1735,1049449225908387985),(1736,9298276039463032733869),(1737,126458199416918),(1738,8966176090544206127190),(1739,1121530463808970936),(1740,8707899148364693200982),(1741,73752371067748223084576825),(1742,2386441103344119563231247773604030443120189471),(1745,9187573052624927580329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x367e3fa80711269 0x198c2f985951b31 0x85432545f392aa 0xa5c14985c11966) (w 0x1a144aa8a810b2a 0x30da6ccc1f90cfe 0x222c54085951b46 0x17cc12686b11b32)) (q (w 0x2d1c67245f392aa 0x1aaa5a3c90b148a 0x36665a38ce586d6 0x1d0c3e98b11168d) (w 0x256416c837b13b6 0x368646a890b0732 0x1f4c6d08d991115 0x276c3a18d57102e))) (q (q (w 0xe644ac82d906f6 0xfaa6ccc8d51216 0x29a42c5863b0316 0x14c414b8b470b82) (w 0x195435b86b90b22 0x2a042d68d990cd2 0x276c3d987430fa6 0x256416c837b0e72)) (q (w 0x23546ce894d0be6 0x91c42f890b0732 0x2c022f9c955049a 0x161c2c785310316) (w 0x254c1cc862112ae 0x2d1e31489349603 0x2cf22f9c8f10be6 0xa6c1f34d99826e)))) (q (q (q (w 0x1adc3ee874b0c9a 0x198c5428669042a 0xe6453085950c06 0x364468b4d9d9502) (w 0x29146ce89571b2a 0x255a6c8c90b0d62 0x183449a8d958c46 0x368c5e7867f1116)) (q (w 0x36445408a610b2a 0x31143cb4d9192aa 0xdf46c2801d0406 0x276c54e89f51a6e) (w 0x1ac4444892302a6 0x36164ac82d90732 0x10ec237863b17b9 0x2ed435b8269099a))) (q (q (w 0x1f4c1f386a10d3e 0x346c6c287430f82 0x253c491895b148a 0x256448583990d62) (w 0x129432c4d1b91aa 0x31142c8876b094b 0x81400e80db0b82 0x2a741938d3706fa)) (q (w 0x14dc3a1815313b6 0x67c5c583e90a7e 0x2e2e2e782d90732 0x2e2c4a688510b0d) (w 0x1ac444489511246 0x1c746bd4b8b92b2 0x36c025844f0e2e 0x34dc6bdc37d003a))))) (q (q (q (q (w 0x1d0c0a989db064e 0xe640cf89ff07d2 0x35ec1bd4d8585b2 0x54c4ed83271a6e) (w 0x2d8c2c64d7b85b2 0xfa41f3818b0c76 0x25346bd87430fa6 0x248c5c589571b0a)) (q (w 0x16b44ac83991112 0x114c2ff4b639502 0x173c3564b8b8c16 0x29a431189349af7) (w 0x346c5b183410d5a 0x23544858a810b5a 0xa0c6c8885f16c7 0xa543264d1b968e))) (q (q (w 0x364629885869b0b 0x641964d9d9546 0x23c42f98d1a9b43 0x346e2c7894c8be7) (w 0x12fa6d2c18b033e 0x14726d3c667150a 0x17ca2f6c6bb0bda 0x298c5e045f387b6)) (q (w 0x13545e44bc1949a 0x56435c846b086a 0x151c2c086bb0b06 0x19fc1b486aa9b53) (w 0x17ce1e685f29b57 0x29a26d6c1c11b3d 0x2c0435682a90b5a 0x36a44a681cf0fea)))) (q (q (q (w 0xd04522834b0686 0x1d0c3e983e907d6 0x1cec4ed86fd0f1a 0x36b441d812506fa) (w 0xe6416888d51246 0x2c0632788f11216 0x2d541a48ad91aad 0x242a6d6c8d5102e)) (q (w 0x8c0804daf9b4a 0xc34184811b16de 0x84466a430d85ce 0xc34177888b000a) (w 0x25544ab859519e6 0x24d454086290c46 0x242c1cc8dad1602 0x17cc168885f1b5e))) (q (q (w 0xd2c6d4430d91e2 0x1d0c3e983e90606 0x1cec4ed86fd0f1a 0x20ec092854706fa) (w 0xe6446a8923061a 0x217c6d7864f1216 0x346c47885f305a2 0x217c6d68daf1602)) (q (w 0x17cc168890b0732 0x2d1c5b1430391e2 0x217c47882830606 0xc3606f86ce8607) (w 0x8142f9c2470531 0x54c4ed832506f6 0x2d541a48d570e86 0xc0a580c8d5102e)))))) (q (q (q (q (q (w 0x10d43a7430387b6 0x10c26a8097002e 0x16042c186b908da 0x1f4c0ad8159030a) (w 0x276c37e86e30f1a 0x4942a3837d0e76 0xf341814097873e 0x255466c89528607)) (q (w 0x8c44ab861f0c42 0x222a236c2b7047a 0x255a5b1c3c10786 0x174c6754d1b8bb6) (w 0x36be30b864a9b53 0x25544a986111b19 0x36bc4ab861f0c42 0x29143348ab29b1b))) (q (q (w 0x2e3c362864712b6 0x287c41686649567 0x252c1f681370e86 0xc74298855d0682) (w 0x222c34180c90d92 0x11b45b1829b0562 0x9de13b816e905b 0x36c62638463094d)) (q (w 0x254c108859502fd 0xaf46ca807e9b67 0x192a03fc2830102 0x173c2cb8d958c12) (w 0xd045228d4b14be 0x25742368b629b6b 0x19ec55a895a9b6f 0x15746db86c90cd2)))) (q (q (q (w 0x1bfc4e489c51296 0x25341f687430e8e 0x36de14d834912ba 0x254c2ca8a5f1965) (w 0x255c30f862112aa 0x23c414a846d105a 0x217c485830312ba 0x17c45a38954905b)) (q (w 0x254a5a3c6c50cc6 0x255c2e385c918d6 0x196c4ad8ab30d3e 0x2d1c334867b0d7e) (w 0x4dc4a5852b0a52 0x189c4aa4ab38246 0x254c310895719d6 0xdfa5a3c211046e))) (q (q (w 0x252a6dcc9db0be6 0x36e409b8ab30aba 0xfa43a187471392 0x2ace5b18b471216) (w 0x352c4ab85d71b25 0x2acc1a08a451b6a 0x17045404ab396c6 0x4dc4a585290cb6)) (q (w 0x2d1c2e38db90246 0x1a0c4ad888b0d3e 0x352e36486690cf6 0x146c5cb80db1b61) (w 0x252c2178137138a 0x157460385810b06 0x27243c68d4b0a62 0x1d1c3a486ff143e))))) (q (q (q (q (w 0x25444a783e90e86 0x29126a5cd8d0c9e 0x352c6c9c34113ba 0x2ace48588d51566) (w 0x185420c85dd0c99 0x36cc45e4d4b92a2 0x255c30f862112aa 0x1a04341888b1a96)) (q (w 0x22f64a886c90d96 0x7046d8c0390121 0x160c0428dbb8fea 0x287c3a5878707da) (w 0x36cc4aa4dbd8f02 0x192c4ab861f0c42 0x36ce34186bd1116 0x146c6de83411b35))) (q (q (w 0x4dc6d986650932 0x14c42ae8c071296 0x2acc1c88d8d117a 0x1632559c90b12a2) (w 0x25346cdc567038a 0x217c478882d1566 0x222a416c30312ba 0x31d42368b631836)) (q (w 0x217c4ae8db70ace 0x16b4540446d91aa 0x64227871703b6 0x54c6dc832b0266) (w 0x8845a3874305ae 0xe445b18d571b5a 0xa0c47888891246 0xd245aa830312ba)))) (q (q (q (w 0x22f20edc8d5102e 0x25740ed88bd9b1a 0x217c5aa846d0606 0x76e4788303102e) (w 0x160424c8a0905d1 0x1bfc53187870a36 0x253409b89c50e02 0x14c42ae85671296)) (q (w 0x23c44168b5503b6 0xc0c4ae885f1216 0x1ba403f8d9e83b7 0x36c06f80470da6) (w 0x1bfc4ed8b3706fe 0x222449183eb0e86 0x20ec092890b072e 0x76c46a829b10be))) (q (q (w 0x14e4617482d91e2 0x306e2e8864c9567 0x2b4c30a85970832 0x361c4aa4c7592a2) (w 0x2aca6c3c61f0c42 0x12c43a1894b143e 0x255c6da8c7507d2 0x198c36284991b0e)) (q (w 0x1b1648583970cca 0x2944060854502b1 0xb4c02386cf0dda 0xdf41bf80db01be) (w 0x1bfc4ed86fb166e 0x143428487430e8a 0x256c5228a3107d2 0x248c36286690cf6))))))) (q (q (q (q (q (q (w 0xe5c46a8889129e 0x1b1608181251216 0x20ec36285871299 0x20b4478830312ba) (w 0x8ba362c85f03b6 0x1fd451880830b96 0x134426a861f0c4e 0x304125807f080e)) (q (w 0x1e6436b871d0dd2 0x1b3c22786d30dda 0x11c169832104c2 0x56406d80df0646) (w 0x2cdc1be837f02b6 0x1d1c37f89db0df6 0x248c1f587430e8a 0xe5c1418889129e))) (q (q (w 0x242c46a829b024a 0x160203fc53110be 0x1bb44a680c109a2 0xb4c4a586cf0aa2) (w 0x56406d80df0086 0x2cdc1be8c2f02b6 0x276c50f86fb0f1a 0x1d0c3a287490dfe)) (q (w 0x361c4ab8db507d2 0x248c33286630932 0x242c1cb88d51112 0x20e2988103024a) (w 0x56c445805d0501 0x36e437d8297168e 0x29141f487430e8a 0x19ec341859b0d7a)))) (q (q (q (w 0x49448583970106 0x40c362807f0a62 0x20ec42f830312ba 0x2d4202ec8f103b6) (w 0x355a03fc1250dfe 0x205c1cb807f0e86 0x174485885f1076 0x17646a88f103b6)) (q (w 0x257203fc4cb0cf1 0x1b5a041c3910d92 0x8946c540c18e2a 0x1a7c4fa8d370b62) (w 0x22244a7895b148a 0xe5446a895905b2 0x25520acc90b0726 0x29a4445861f15b6))) (q (q (w 0x16cc4a985c1047a 0xe020edc591040a 0x37c0f08133008e 0x329c196834701b6) (w 0x19540ac868903b6 0x2a744e480830cd2 0x1d0c3a3815313b6 0x23544ac82d912ba)) (q (w 0x20e4858393072a 0x35b20edc23d0d59 0x222a117c2b115b6 0x1b24344822f03b6) (w 0x20c1f68341148a 0xe4414d895d0506 0x2fec44540839216 0x18a44ab8955056e))))) (q (q (q (q (w 0x163a0edc22f0c46 0x76c49a422f838a 0x176c32341db92ba 0x222a130cb630d7e) (w 0x25544a98adb17de 0xdea169c61f0c42 0x256416c89db0be6 0x1aa41698d1a8647)) (q (w 0x1d0c1f48341148a 0x1b245b18b470646 0xc8e48588d518ca 0x4dc24c85291295) (w 0x2a741be86570246 0x352c445440793b6 0x255c13086cb1b5e 0x2914344868705a6))) (q (q (w 0x19a4203874307d2 0x242c181895d0646 0x23c446a895905b2 0x1f0410187ae84c3) (w 0x18fc5df869f0f2e 0x253c4ad8a4507da 0x188430f890b1112 0x187c310820285a7)) (q (w 0x1b5c6a5870f12ae 0x1a24343888b0442 0x2a744e4865502b2 0x253c3a1874702a6) (w 0x256416c82831112 0x242c1c9839511aa 0x88c6c441598cd2 0xb644fa8d37003a)))) (q (q (q (w 0x1a7a191c393072a 0xc8c0a987c1165e 0x255c30489550c4e 0x256c52282d307da) (w 0x256416c8889129e 0x1b2c485839311aa 0xb4e1c886c90cd2 0x255c3108bef12a5)) (q (w 0x1a24343888b1a96 0x1b2c6b7815905a6 0x23c413083910d92 0x566181895d0506) (w 0xb4e1b985db0d59 0x217c18181db02b1 0x187c155415980ba 0x17ec391806d12aa))) (q (q (w 0x96c138870903c2 0x22244a786cb078a 0x185c44541e18b22 0x1e5c10142ab85a6) (w 0x255c30f8621177e 0x1a2432a81e10556 0x36c06f86ab0cd2 0xd0452283470686)) (q (w 0x253c1f483eb166e 0xc0c4ae82831112 0x276c3a187390f66 0xb641be873b0dc6) (w 0xe5c09288d512b2 0x786478890b1076 0x56602e885f02b2 0xdf409281db1075)))))) (q (q (q (q (q (w 0xa6c1f5874313b6 0xbba0edc85f1216 0x252c45e8a0b0782 0x1d0c4ed837d026e) (w 0x25744788a4507d2 0xb4e168890b0606 0x2e44ab8d870cc1 0x1b241e082ef0556)) (q (w 0x984169867b171e 0xfa205cc30312ba 0xdf44ed87431b26 0x2e441d81e1024a) (w 0xc0c4ae88f103b6 0x564168885f1216 0x1b340e088a28173 0x7f4187817302ee))) (q (q (w 0xbc400480b50156 0x9fc45141db85ea 0x2ac0b981770382 0xbcc6488009016a) (w 0x76c36486cb0cba 0x2e41c883971076 0xc0c4ae88f102b2 0x1744ac40ab9216)) (q (w 0x235447882d105b2 0xa6c56c83e480bb 0x205c1a4885f16aa 0x2e642f8b0111aa) (w 0x56609287ab1aa5 0x217c5aa846d0105 0x2e41cb883b102e 0x22f44ae40839216)))) (q (q (q (w 0x20c48580b90722 0x23c4181805d0156 0x12645f88d6a8107 0x252c36486690cae) (w 0x1cb437187b1138a 0x20c4ac8d370e62 0x2d541a480b90722 0x235447880ab102e)) (q (w 0x217c485830312ba 0x118c3a7408380ba 0x37c02480ab898e 0x146c2c0858301b6) (w 0x2e9c3c689c5172e 0x4dc1be873b0dc6 0x159c4a5842f129a 0x253c491855d180e))) (q (q (w 0x14c442f888912a2 0x76e0928aac8173 0x36c06f80430d9d 0x56c13386d7166e) (w 0xdf439d86fd0dc6 0xfac1f483470686 0x2354444894f1246 0x76c09285311216)) (q (w 0x217c46a80b91076 0x37c02380aa8087 0x146c2c0858301b6 0x1e340c28381172e) (w 0x1d2437f89db143e 0x2e5a055c1370e86 0x11c02483811446 0x61406d80df0d9e))))) (q (q (q (q (w 0x127428a40b9826e 0x298c3c3851b0b02 0x256405c87010dfe 0x1b5c0f7875313ba) (w 0xd04522834b068e 0x2354444894f1246 0x242c09b842f0206 0x1b5c1528dba83b7)) (q (w 0x22244a789230172 0x113424b40b98536 0x2efc3b1824b054a 0x1d64386871d03de) (w 0x13426384630eaa 0x2e5c28d85810b06 0x1cdc53187870702 0xfb405c87010dfe))) (q (q (w 0x253409b80ab03b6 0x301c2b3894b085e 0xe5c1c9883b0aba 0x253c4918043072a) (w 0xa0c46a888912a2 0x10e298885f1216 0x16041ca84c713bd 0xfb4231851b064a)) (q (w 0x1b843c38d5706a2 0x1bfc055840514c6 0x271458e87010e06 0x252c217894d026e) (w 0x248c2ae8c070ace 0x14c44448951129e 0xe5c0ac40ab8692 0x205c5aa80ab1076)))) (q (q (q (w 0x23c402e80830086 0x242c181895d11aa 0x242c42f8da510be 0x17633d86c88087) (w 0x2b8a021c3db0085 0x10a041c74313b6 0x18c449a4043879a 0x10e02180ab916e)) (q (w 0xc9a05cc6691905 0xc320acc34d040e 0x1c3c10141db81b6 0x1fc32c41e18dae) (w 0x1c3c3de82030caa 0x32ba03fc6d70dbe 0x19bc32a42078b2a 0x9863ca81ef0406))) (q (q (w 0x1b22133c2ef0cc5 0x1d422742a5948e 0x1a0436442ab80f2 0xbc65aa885e85a7) (w 0xbce29b81371781 0x35a2181c3d70085 0x165466a430d889a 0xc0e18180aa8647)) (q (w 0xbce09b8a3705e5 0xc9613782790bfd 0x192c32686190f35 0xc5418886c686a3) (w 0x101e2be8ba087cb 0x19da217c5951775 0x11b634f86a3099e 0x304a24bc0c902e5)))))))) (q (q (q (q (q (q (q (w 0x175435644cb95ce 0x1456461864a89a3 0x2c122cdc5dd0831 0x73c2c645cb85d6) (w 0xd661ac8b6e8c33 0x251231fc06302f1 0xb8232bc9a30c52 0x14dc4b6465d9136)) (q (w 0x1acc35046779366 0x312a33cc7c107d2 0x19321d6c3ad0762 0x1be409c43b18ba6) (w 0x1c449c41398daa 0xff420084ec8d53 0x77c050865c87fb 0x38c52187d48143))) (q (q (w 0xeae39f83aa8cbb 0x1ae20bbc05102ed 0x184c2ff46bf8a6e 0x1b161d488388c27) (w 0x1b36539802b14e1 0x1ba613e82751a09 0x107427f848d1659 0x1be63188938883b)) (q (w 0x187e314861f1285 0x1ffa37ec4450079 0x1c2657487f3091e 0x2fe2391c0711001) (w 0x18bc49f473f893e 0x18b44c147538c62 0x1e660938b168ec7 0x251a3cdc5d70b85)))) (q (q (q (w 0x310c42a47ab80fa 0x2afc61c880c8feb 0x2afc5778810902f 0x2d5406c8808905b) (w 0x93c663488989ca 0x222e03e886e849f 0x339244dc00b1a75 0x14e458a48a38d12)) (q (w 0xb243e348b793f2 0x182443548bd8586 0x230e312862b10da 0x25e23ccc5390f31) (w 0x263466648d58c12 0x18c43128942926b 0x200c1a587ea929b 0x254603e886c929f))) (q (q (w 0x36a24aac4590bfd 0x34f449f895b8592 0x18c46b1862f129a 0x268e68a88729307) (w 0x277e423812712d1 0x27e62a285410eb1 0x288e196828b0701 0xa161bf828507d5)) (q (w 0x215a521c17b196d 0x29a64778a4580fa 0x21a2522ca45005d 0x4bc41c4aad9a6a) (w 0xa346244abf926e 0x1a7256cc1370512 0x2462574c5a30b3e 0x1cec1424aeb95d6))))) (q (q (q (q (w 0x38c46b42858e92 0x11ac5ef494b9296 0x3542235c6b50d72 0xb0c6784aef9466) (w 0x2bbe57783ec9603 0x1f1a582c06302e9 0x16545464b17861e 0xe441404b1d9376)) (q (w 0x16e02d81f2965f 0x5c25a3c0390115 0xf0c5824b6380ca 0x155c0658170960b) (w 0x3241e081729777 0x50c0a0888697bf 0x2b1656289a497e3 0x305a073c6f101cd))) (q (q (w 0xb241d846f18e86 0x305e01b81169827 0x30e60d581b30fc5 0x310e1a585010d45) (w 0x3126469834b128d 0x2c003800d0ed1 0x1c006875e98eb 0x6ac41c4c838016)) (q (w 0xb6424f8658998f 0xa060318280999b 0x33964d3853712cd 0x34561e3827b02e1) (w 0x20d268dc3731321 0x9bc44d4d3b8326 0x21aa6b5c23d1a97 0x64c41c4d6d80fa)))) (q (q (q (w 0x1f44304d6f90ba 0xee44c84d87926e 0x6743f14d89877a 0x25444a14d8b8326) (w 0x32ce10e8cb292a3 0x23ba6c6c7c71b4d 0x22ec4394a45948a 0x362c63e87e49177)) (q (w 0x362e0c98b3698fb 0x21ca39ec73d0c95 0x20fa6c9c80500e2 0x1b845114d9f831e) (w 0x288e38087030e6e 0x204245bc193116d 0x20226d6c19f0332 0x36326d9c19f0362))) (q (q (w 0x223a6c6c00d1322 0x223e006800b000e 0x36d60cc8193100d 0x36d440481a51055) (w 0x36d63048b26834b 0x251a641c98b1905 0x223a6dbc8150a22 0x14444d9488f92c6)) (q (w 0x151c4a44db99052 0xb2c6414dbb9072 0x6bc4044dbd857e 0x6643f04dbf833a) (w 0x207a6dfcdbf0fca 0x1f44844dc18a06 0x14dc58a89c49b87 0x71c15f83fa962b)))))) (q (q (q (q (q (w 0x371e1db89349b8b 0x37261dd83b7111d 0x2c564778b15126d 0x33da6e5c7c714bd) (w 0x27146c34dcd8c12 0x36dc58a4d8794d2 0xeec6e24b159292 0x1f261dd87c89b8b)) (q (w 0x18026e7c4730a55 0x1c6914dd184ae 0xef45ce4d238016 0x2e7667488f2877b) (w 0x5ca349cd210d25 0x1f241fd4ce9838e 0x49c4794d218386 0x375601b8ae49ba7))) (q (q (w 0x375e4a380711005 0x376659b89c51079 0x376e109823d0b81 0x112a63ac84118e9) (w 0x3776209845308c2 0x377e411850312ad 0x3786407850311e1 0x200e4018073128d)) (q (w 0x222213fc27f08f5 0xb146de447b863e 0x1a460fe86909113 0x308a5eec5a117b9) (w 0x7042c74c238b42 0x25e0c980969b7b 0xb0c1a8c1ff06a1 0x1e660c987989bc7)))) (q (q (q (w 0x37725bac1ab16e9 0x9cc44d4ddd8afa 0x1b24087868c9bcb 0xdea6f3c201148e) (w 0x14f44194de984c6 0x6543f14deb91e6 0x2cee59d88089bdb 0x37be439818d1099)) (q (w 0x37c6436818d108d 0xfea6f9c3b707ed 0x6346f64df5876e 0x4bc4b24ded9676) (w 0x140447a4df79086 0x18b44a148f191e2 0x207a4ccc9b91332 0x267a4dcc9530a0e))) (q (q (w 0x24e26fcc9a70c4e 0x25226fdc9750c5a 0x18b43fd4dfd8c5a 0x367c4314dff80e2) (w 0x257263ecc7d0ff2 0x23ea4aec97f0a02 0xba6cfc8fd0c4e 0x37c44114e0187ae)) (q (w 0x380e0c6883e9be3 0x1ff23fdc0710ff5 0x14dc4b24e0580e2 0x382603887fe9c0f) (w 0x287c1be8bc3185d 0x1c44374bc393b6 0x383625b85249c17 0x1062453c39f114d))))) (q (q (q (q (w 0x14f46884e0f85ba 0x3846314893e9a23 0x1f926fecdfd133d 0x37b459d882b0342) (w 0x23fc31088fa9677 0x255c28089789bdb 0x1aa43fc4e139356 0x385647889028d53)) (q (w 0x23bc70bc0710fd9 0x202403887e09c33 0x33ec5108d0a9c37 0x2182510c12f0a72) (w 0x21aa70ec6a51a8e 0xb141fd4e059c0a 0x26ac310899c9c3f 0x388e0f28d169c43))) (q (q (w 0x38966d68db310b1 0x2320d7c1af0fdd 0x36020b3c09102ce 0x14c41224d818382) (w 0x916297852b0932 0x2042142cba70509 0x70408b41af835e 0x34ec42c452f818a)) (q (w 0x389e01b800a9a77 0x19926bbc2551aed 0x7040b74e29895a 0x1d2c4e48ba49c57) (w 0x272a5d2c7910f16 0x2e942c286410c7a 0x6ac0cf882a9397 0x67c42e4ba59a76)))) (q (q (q (w 0x15742944d3b9212 0x24540cf88689c5b 0x220c0cf87409c5f 0x38ce6a2802e9c63) (w 0x38ca3f3c7e70831 0x1d4c0174e3587ae 0x1a4271cc3d71c6f 0x38ee6e68ad104e2)) (q (w 0x7d40f38ad1186d 0x322271ec1e903ca 0x18bc7004e3f8c1a 0x60633581809c83) (w 0x23ba721c6c30c95 0x2902722c8fb0c5a 0x38444cb4e478536 0x38460478cb6932f))) (q (q (w 0x25020c0c39f0301 0x265e4cb86270c5a 0xf12724c3db005d 0x2dc3334e4b8622) (w 0x6c43f04e4d816a 0x67c6684e4f8366 0x394e0d587689ca3 0x1fba72aca570ad9)) (q (w 0x6a661c88350352 0x244e433819f1225 0x30e639b839905e5 0x395e4ce86271349) (w 0x205272cc62f1339 0x72465b4e5b832e 0x38a63408e289cbb 0xbae17584bb0ccd))))))) (q (q (q (q (q (q (w 0x2daa72fc4550a49 0x19122f1c5e30b4e 0x117a2d3c5a70b52 0x11642924b6b9cbe) (w 0x2a8435b4e5f88be 0x39861e6802e9543 0x2a6c32c4e63996e 0x34427c4a9b95c6)) (q (w 0xbc623d82f089f3 0x2a1c14a80250439 0x174432685c3088e 0x11ee160889a804b) (w 0x71408889dd19dd 0x350e6a1800e950f 0x163a732c1a70fc1 0x6b43f14e678316))) (q (q (w 0x3dc5f24e698346 0x3996732880697cb 0x32aa711c1f31c45 0x19ac5514e6b830e) (w 0x388a737c3a91cdb 0x327c4da4e2383d2 0x2c445838662993f 0x16546484b078d56)) (q (w 0x39a47324e718676 0x39a631488fc9ccb 0x20b44674e7391de 0x116e238845a905b) (w 0x39d648b86291211 0x39de30f86231341 0x20e441e8d0b1089 0x1cdc531837f073e)))) (q (q (q (w 0x39e66a38dd90e02 0x1f8e0cd81910fc5 0x385a73dc1370a35 0x1dec73d4e7d8392) (w 0x17444cb477b938a 0x39fe2d3861b0ac2 0x3a0606884990ef5 0x1dec5e384990f1d)) (q (w 0x2c5649b8531162a 0x206c6a68c1510c5 0x381260ac8d912ee 0x34fc4314e058c52) (w 0x24e269fcdbf1036 0x67c48b4d3b9a76 0x67c4864dbf92ee 0x24240d987f29d07))) (q (q (w 0x3a0c4304e859272 0x3a1e6df886a9d07 0x35a2744c07d005d 0x20f2745c44d0d4a) (w 0x2162746c8610322 0x3a3e41a8811031a 0xba748c197100d 0x3a561ed8e939ac6)) (q (w 0x163a5e3cbc7132d 0x295c2ba41b7836e 0x3a5e1c3859508ee 0x17fc32585db15e1) (w 0x2974238875115fa 0x163c2ba81bd082a 0x33bc74b833b09ae 0x3a540db83cf07b6))))) (q (q (q (q (w 0x1d0c3348bc2836f 0x2bc61cf88cb1546 0x312474ccad91c01 0x2d945134e9b8322) (w 0x1aac35686690b9e 0x64457883411d36 0x3447338e78944f 0x2e9c617849909ea)) (q (w 0xbc54c82490e76 0x25045138909079a 0x24dc42e8839157e 0xd2c5784a279292) (w 0x21144d288e10322 0x1a941eb862910d6 0x2bc61248e8a9533 0x2f1a5b2c3991ada))) (q (q (w 0x2d940178a991ac2 0x6dc2988cef144e 0x18a44b34a999cea 0x6dc6778a271532) (w 0xf347494a998a62 0xa6254cca9916cb 0x13dc15e861b043e 0xbc068880507ae)) (q (w 0x2bc45458071048e 0x265453a81911d16 0x14c44d3884d10e6 0x26561e68e88843f) (w 0x25bc439821f123e 0x6dc2988a271532 0xd6c1ee421f99de 0xfd414986ab1322)))) (q (q (q (w 0x192c2ed865b04de 0x1d4457e85f90bfe 0x15d420a8a5d08e2 0x3a5c19d84d70b1e) (w 0x6dc1bc8cef043e 0x355c06a89be843f 0xf5c65a802e8cb7 0x72440a865b11a6)) (q (w 0xe642c7818b038a 0x24dc42e8909026e 0x292c6ff47519292 0x26fe0e485a70ac2) (w 0x1b32513c5a518ed 0x1c43f749bf937e 0x26fc2c74a8b90b2 0x25963168964937f))) (q (q (w 0xba51bca371781 0x26fc3a84a998c62 0x72c10f81b71cfe 0x15b20dbc21f0b1e) (w 0x2e2210fc40d081e 0x6b43fc47518cfe 0x39c24dfce4f1036 0xe1c3a94af197ca)) (q (w 0x2bc426b856d08ee 0xde41ed802f07b2 0x2bc674a81b7043e 0x2a625e3c3db14f9) (w 0x3ac6484c7787b6 0x32d627884f50b6e 0x34460a8e051629 0xde429884f5196a)))))) (q (q (q (q (q (w 0x192a58ac1b715e2 0x1e0423b874b1c8e 0x126426b8e7b0ada 0x169c30d8531162a) (w 0x18a449b461b836e 0x39d430d8b1592ce 0x27c41eb86cd132e 0x6dc5788cb7005e)) (q (w 0x2a2e54589088c37 0x30e460ac7451195 0x39ea65ac9391892 0x31c2142c137050a) (w 0x1f4c01786bb057a 0x342c6b48a1f0492 0x14c46df8137089a 0x31c6741895e889b))) (q (q (w 0x269461c834b1829 0x32d4314897711c2 0x30566b1802f07ae 0x1b3460a844d1a75) (w 0x2cac58a8e750732 0x358c4cb802f057a 0x113657881b70c36 0xe1c2ca84771ca9)) (q (w 0xa6c39e87888c37 0x1f942488c3d0b06 0x1cf61cc886310ba 0x135c26e86e517ed) (w 0x11dc35d856d0fba 0x28da5fbc5310c06 0x29043a1874513b6 0x4dc5fb864b0536)))) (q (q (q (w 0x1cf61cc85310e7a 0x4dc1cc8bf70c95 0x24243168914946f 0x1cf415e8a3697ef) (w 0x259449b473d833e 0xbc5fb873d146f 0x186c53887531bf6 0x11360db8af1089a)) (q (w 0x1cf609b8c0f1cf5 0x2bf2578c6291b7d 0x265449c4c0f88ee 0xc943ef499590c6) (w 0x1d4c730432588e2 0x11345b2861b182b 0x18a44d3444d836e 0x176c1b14c399292))) (q (q (w 0x186c316899e86c7 0x11344a481b71872 0x11361ec88d2836f 0x38024cfca831c1d) (w 0x39dc4a04a8380fa 0x30f60db861f8c3e 0x2e6423084990dcd 0xe1c2ca860314ae)) (q (w 0xe64373c5311332 0xe6448c4cb59212 0x6dc65a86e70c46 0x186c4cc46e7987a) (w 0x342e0e5858e996b 0x3a5a6b6c4bb05dd 0x30f40db89991a16 0x6dc61e8cb50dce))))) (q (q (q (q (w 0x25a431189368dcf 0x1b9e37381b7196b 0x3a5c30d85a90ac1 0x1b9c61e83870706) (w 0x1efa1c1c1b71332 0x35842f046e78162 0xbce39b82f28bc3 0x30f635385b70cc1)) (q (w 0x198433183691ad9 0x13c239ac7350d56 0x188c4a44c3d987a 0x6dc1c18d6d935a) (w 0xe0e31189ac836f 0x2662702c1911d21 0x383e23b841515fa 0xba723c6231355))) (q (q (w 0xf3c4ca4e4f8526 0x39561e68a98932b 0x68c1ab82491585 0x20e440a8941072e) (w 0x2b0e4848947157e 0xbc32d83d711a5 0x205442e8ac3072e 0x2afe4848abf1072)) (q (w 0x2b0e2e182350049 0x265c738c5d10846 0xde42b38a2f1456 0x1dec42e4e77836e) (w 0x66c3f94e79926e 0x187a73fc90910ba 0x3a043c74e779cee 0x10944f64e819956)))) (q (q (q (w 0x4bc1cb8d6893db 0x25dc41f8d4d0492 0x13d424c82849a9b 0xa161eb80f5005e) (w 0x276c50f886506fd 0xa1462483e90e86 0x217469d8397157e 0x1a9448488391282)) (q (w 0x15bc26e8bc2850b 0xaf41f48a6b0e86 0x1c447087fd0696 0x26946df83d7072e) (w 0x1b34314802f108a 0x1a941428e751ac6 0x39dc0db8b150a62 0x64443142859d2a))) (q (q (w 0x21965d2890f107e 0x301a142c2850c3d 0x199a55fce710b4e 0x35a627a8c910162) (w 0x6dc1428abf132d 0x18a44bb42858c3e 0x28ec0c24abf9272 0x39c615e8c1a9477)) (q (w 0x39de06280eb0231 0xf6c20c83d91939 0x152c2d484771472 0x280a2a5c3870b2a) (w 0x38da64ec58f1cd6 0xa142a58e6b87b6 0x3443bd4e83836e 0x267c211849909ee))))))))) (q (q (q (q (q (q (q (q (w 0x3a04366402b8056 0xac4cc84191406 0x158c2af8a2f0832 0x267e0db83790a62) (w 0x37ec31188d5070d 0xa140db899f1272 0xac20c48d59d06 0x16542d484771472)) (q (w 0xae0db8531070e 0x37ea236c7bd08d9 0x6dc2b382850a96 0x1ef40158dfa8f7b) (w 0xa140db88d50ace 0x11dc51c856e8f7b 0x25e246ac3870b2a 0x24e4525899f8c46))) (q (q (w 0x152c64e89989d03 0x32760db89631456 0x34446b834b1475 0x5fc27b8205046a) (w 0x25944b685950846 0x159c64e88611a8e 0x24dc486895f1456 0xa140db87bd12c6)) (q (w 0x258e2068bb88f7b 0xcec26b8e0f0add 0xa140db88d512c6 0x99a4b2c7bd0af2) (w 0x301c10085a50b56 0x2d1446b426787b2 0x81411a879101a2 0x5fc67d82d109ee)))) (q (q (q (w 0x301c4b486630846 0x16a430486bd126e 0x14c41c385950056 0x1d8c49e402b836e) (w 0x2eb41e089908b4b 0x365471f82b70812 0x2664017860907fe 0x16943b1cc070ea6)) (q (w 0x3a0c01581b70ad6 0xae14287bd12ca 0xcec60784d70add 0x163c4b145a59456) (w 0x182451783870b4a 0x26642c788d48f7b 0xa140db83790f7a 0x37ea3dec02b0316))) (q (q (w 0x159c4b98c071d02 0x259614281b70f7a 0xb2409089bf035d 0xf0c4c882390476) (w 0x365420483c102da 0x2eb4513841907fe 0x15ac2bc818b0c12 0x2f94133416d8ad2)) (q (w 0x2dba133cc071226 0x8dc1bb87c70072 0x198c4f88e2513a2 0x108c2e286110d7a) (w 0x62c1c385950a96 0x99c4cc84110af2 0x25943de816d06f2 0xae0db82850056))))) (q (q (q (q (w 0x1d0c1ed886507d1 0x4bc1cb802f1786 0x257c487883f1a9a 0xccc583416d8cf6) (w 0x165c2c78a870cc6 0x277451585d51956 0x99e33d86a71ac2 0x13dc18880f106e9)) (q (w 0x297c71485b71942 0x1a9c4ee83d90f8a 0xa165f2867b1622 0x165c1ec87c50cc5) (w 0x277433d8be5050a 0xdd43e1805a850b 0x2884436405b88f2 0xcce3bd882b10d6))) (q (q (w 0xccc4308d470809 0x44473c80930e12 0x16dc27b80d10226 0x16c1b287c514be) (w 0xc441e2827513f6 0x135c2b78ca108f2 0x173c61e84990976 0xd040b6845b1622)) (q (w 0x14c433d86a713ba 0xac133828502a2 0x384202dc379036e 0xf140eb802f04ea) (w 0xc2423c836507ae 0x12ec2b78ca10f8a 0x165c19d8a390cc6 0xa1433d89dd00b6)))) (q (q (q (w 0x6dc015826712c6 0xde4142886506f2 0x16e0db802b04ce 0x1e3c33184bb0f7d) (w 0x301c2ea8cab0b2e 0x35844ee837900b6 0x6dc015867b0d4e 0x44633d8b7e80b7)) (q (w 0x21643c083971799 0x1a943bd851b1056 0xe5c5e28b3682db 0x243441e886103af) (w 0x3440c5818702da 0x14c45158cab0b1e 0xd0433d86a71ac2 0x2a5c1e2416d93ba))) (q (q (w 0x258c6508b030622 0x358433d837902da 0x5b626b849913ba 0x6be4df81af121d) (w 0x5b460385d91331 0x277402d81110f1e 0xac33d86a71ac2 0x16e5b2802b836e)) (q (w 0x4462c783f51b29 0x4444b18c7b0b49 0x325a088c609070e 0x108c0bf84f70052) (w 0x74c2c7416d8b2a 0xbc088894c84cf 0x6dc015805b079a 0x10241ff84188223)))))) (q (q (q (q (q (w 0xba142c609144e 0xefc1428333929a 0xf34088856b0ad2 0x16e02d81b70056) (w 0x16dc20c84d709e1 0x33b42cb84770baa 0xda44c88d89077a 0x35843538b110e6a)) (q (w 0xac02d867b13ba 0x2422015c1b706f2 0x2354607405b998e 0x27a448c411192c6) (w 0x25e43118938836f 0x24f4311898a850b 0xf4c6b1879c86d3 0xac67785711ce6))) (q (q (w 0x20240d1882a86ef 0x25221dece8f1c0a 0x303c44b43c58d8a 0x135c19d440998f6) (w 0x3a5c20489988823 0x247a204ccef06ee 0x1e7222dc84d0322 0x17fc3ef82930ea6)) (q (w 0x11dc6b0833b1606 0xddc74b84110aea 0x152e2b8840919de 0x11dc2a589e30bc1) (w 0xcec2088b030aea 0x10246b083771d2e 0xac739437799de 0x21fa2a5c3d30813)))) (q (q (q (w 0x3a4a2b8c2c30592 0x8443cd454b8a96 0x10a410c85c48423 0x1696311875e8aeb) (w 0xf3401783cf14d1 0x163c73e88568bc3 0x3912362c8ef07b6 0x152c1bb86c50c36)) (q (w 0x188c47f46c58056 0x23bc3628a988e13 0x11c412946c58056 0xf4c362425388ee) (w 0x163c72e802e8e6b 0xddc39a86c507aa 0xf641eb8a4486ef 0x1b141298e368e6b))) (q (q (w 0x87c30d84110ada 0x28ea129c54b06ee 0x5fc27b820501a2 0x385a1bbc5950846) (w 0x215c4778d95057a 0x1b7c236454b87b6 0xe941d089c90412 0x35432d87031476)) (q (w 0x8260c8834b16a2 0x8244078b691c2d 0x23ec2a588ff0b92 0x215c093819106ee) (w 0x21f4358864f07b6 0xd2c47b88ef11e6 0x23344778a991206 0x1bc2104c8eb1066))))) (q (q (q (q (w 0x2d4413f808d0dfe 0x215c6768d5b024e 0x61c1fc837503aa 0x163c0c58a87101e) (w 0x1a9c1a08cab088a 0x82433d89dd0bbe 0x28ac46688f311d6 0x39a42b3883311f2)) (q (w 0x61e015825311de 0xf34017802b19cd 0x1c220c3c18704ce 0x94c47788f90222) (w 0x10442b741118056 0x94c4b188d50222 0x1c22088c409030e 0x23e460388ef1496))) (q (q (w 0x1d8a0c3c2530056 0x61c129856b11f2 0x44601584090222 0x102408882071c89) (w 0x3a4a088c2530056 0x163a0c3c11107a6 0x5b420c41bd837a 0x28e42b185a907a6)) (q (w 0x94c2ca88d5070e 0x69c3f241d58222 0x188c47142099056 0x4441e98e3684ff) (w 0x24e20eac18703aa 0x5b43a9405b80b6 0x301c0c383d3005e 0x75408883b514a6)))) (q (q (q (w 0x67c438411184a6 0x67c42a416d92fa 0xb1c23d418791b2 0x94e4c88dca83ab) (w 0xae01587350221 0xae01583d10221 0x822088c089196d 0x104421642098fc6)) (q (w 0x251a1bbc02b0676 0x18a44d243a195da 0x2b243d643a5928e 0x307c2b043b59a22) (w 0xdf45648bb487f3 0x10b624185828813 0x121c28e8a1f0f0e 0xfb463f832a88db))) (q (q (w 0xdda23dc74b0e66 0x1442ff437795ea 0x215223ec45708fa 0xba178cb5505e2) (w 0xb041a8454b8576 0x1a9c2ec8a2a86a3 0x32da2b6c67b1ac2 0x271446045c9879e)) (q (w 0xf2c02145df830a 0x1b16037802e8c37 0x2e246bd83150d29 0x1d8e02f81708de3) (w 0x147a3cdc3d3005d 0x154c1fc43f387e6 0x1e7618a837487f3 0x246a3d6c3cd1235))))))) (q (q (q (q (q (q (w 0x1bc70047bd879e 0x1aac2ec8b9080df 0x1a2c49a47bf8d5a 0xaf439147c38832) (w 0x1324051874e8fc7 0x134c04c874e8147 0x174c1b081048993 0x1a1c5c441058426)) (q (w 0xe3413c8b2a86c3 0xb0c3068d0484f3 0x41c04c818489a7 0x594045409981a6) (w 0x596318894481a7 0x22a3a7c6251351 0x2d1c60348978216 0x5960b288c69183))) (q (q (w 0x67c43788d587b6 0x58c572893491f3 0x1ef20b1c3bb076e 0xb1449a47bd91f2) (w 0x43406480891b8a 0xb2c3a749638216 0x44c690474f9236 0x231c3a78089006e)) (q (w 0x246c4c6805f0f5a 0x24d23a7c801104a 0x188c4a247ad86ce 0x24d41b38120918f) (w 0x21240af8063058a 0x1eb61b687ac92cb 0x22c031896507f6 0x1d3c3ad802302c6)))) (q (q (q (w 0x2004412891b015e 0xdc04840239092 0xfec1db893502c7 0x26a23a7c0630f5a) (w 0x1d3c3adc2cb118e 0x375449a474f9092 0x5bc1dd83b712cb 0x8c424874f12c6)) (q (w 0x6740c988251002 0x62c3de886f0332 0x24a011c8f91236 0x37143a7c16f022a) (w 0x1ef615f80630776 0x258e3de80c912c9 0x45c0b780371b8d 0x258e3de87ad12c6))) (q (q (w 0x3240b48e1f1269 0x37d449a49658f5a 0x259408b8037010e 0x21243de87ad12c6) (w 0x21bc0ce81931002 0x23e448d818b079e 0xafc67840878046 0x58460b89348f7b)) (q (w 0xfea49ac7ad076e 0x1ef43d689350eb6 0x6740c988011092 0x8c47c891b0316) (w 0xf3c4374023810e 0x23e448d8023010f 0x20940cc80868047 0x8e47c891b0046))))) (q (q (q (q (w 0x8e0118e6712f5 0x5c2043c5670b19 0x32ea3adc05f027a 0x7e42f247ad8fd2) (w 0x141c5998b1a8f7b 0x23e60ca88108fd3 0x24d607d80f71105 0x258e16c81250cb9)) (q (w 0x1b222cdc59b1405 0x1a2435589658622 0x26fe5eb84ec9317 0x117205ec0bd10e1) (w 0xf4c36249e388e2 0x27a616c88fe8d8b 0x9ae135826306fd 0x146240bc8171059))) (q (q (w 0x159c5c645198a62 0x27ee70088ce905b 0x28aa510c2d90659 0x4aa513c5510542) (w 0x173c5c34a2f8c2e 0x101e3048406948b 0x108252fc6171595 0x176c5338b6d117e)) (q (w 0x299c13c8d3c94cf 0x146a534cb890d12 0x177c4794a87893e 0x33e435745df9bb2) (w 0x189c4bb4a978bb6 0x1d4c67988b49593 0x31e44c84acb932e 0x22fc4ee8ced07ca)))) (q (q (q (w 0x29a44cb86090b32 0xf942ec86ae917f 0x2a5c4f18d3d080e 0x18242fc893d15a6) (w 0x176c15b8cea880f 0x95420386891a7a 0x22d445f8acb15a2 0x101e53489970ea6)) (q (w 0x1abe06a81971469 0x242232dc1970cb5 0x35c27448b59892 0x1c7c12548bf8a0e) (w 0x97c026846508a2 0xe041be8e7b0a3e 0x1edc3da86e5174e 0x2662026c1370cb2))) (q (q (w 0x2f0212fc61f0b2a 0x64441c44518a7a 0x1c7e0938b5088cb 0x217a49ec0310121) (w 0x217e6d2830307aa 0x217c48583c90c35 0x217e0188af68c37 0x1602485c5610b19)) (q (w 0xa1c3cd49e38a6e 0x29a603e879a946b 0xcaa021c3d30085 0x10c0554a97851e) (w 0x2ae2db86a68087 0x1e76353879d0d59 0x2f8a24ac4950b05 0x171c4e64acb8456)))))) (q (q (q (q (q (w 0x273632586450536 0x197e32f838b0a51 0x2bb635d85e90a39 0x32ec69b869b1949) (w 0x1dc43c0873301c6 0x1a6e24f877d0f66 0x2c1e27d84ff0eb1 0x2ac2599c66b16e5)) (q (w 0x8a40098265060a 0x4241f68099020e 0x149468485288453 0xdde1bb8586860b) (w 0xfa2558c1910f9d 0x3f43af42298452 0x3a3448640f981f2 0x240c1a588ea81fb))) (q (q (w 0x25a409b88fe968b 0x2d566d6890e96a3 0xdea5b9c46f1845 0x2dfe39b8a4d18be) (w 0x229a38fcd5d0e3d 0xb646a988a7944a 0x1f463e884ea970f 0x2e3669b8a331195)) (q (w 0xfce4e2813707e5 0x13ac27684c70951 0x131e312802e8953 0x31dc4454b91879a) (w 0x1db424484ea9117 0x2f062808b9a9773 0x17ee36582710bf5 0xd041a58d7b135d)))) (q (q (q (w 0x33cc65887c29787 0x1ab435585990bb6 0xd2c4d788751af6 0xf5c472898d0682) (w 0x171c3f18cea8f87 0x291c56986690d3e 0x272446a886f131a 0xfcc4ac47e38e8e)) (q (w 0x26bc3f1896b13ca 0x21bc0118bc306c2 0x16641eb88e511aa 0x18242ff844915a2) (w 0xd863a18a1f0dfe 0x1064238838d17f9 0x18242ff898d06c2 0x31321b0cad10b32))) (q (q (w 0x18246018d950ba2 0x26bc14d8ace87e7 0x280c2dc85cf0532 0x2b442cc83f306c2) (w 0xd861eb88e50046 0x25141b082931b29 0xfce07184ec86c3 0x2ce42e289590836)) (q (w 0x14a42fb84530932 0x25ac42480e51746 0x48c09b81251336 0x276c3b6837f0c5a) (w 0x251446a886f131a 0x9a45b945b9848e 0x1aac33486b70d72 0x89c1a1834b135e))))) (q (q (q (q (w 0x1f4c52088cb0682 0xe6401188a10e86 0x95414b85b88047 0x382a2dcc3d711ca) (w 0x36644bd45f791aa 0x180430c896b0892 0x13d42de84d70956 0x34406a882509ee)) (q (w 0x8146a8832b12b2 0x200415e85150532 0x26342dc87c30bee 0xf5c47288d510de) (w 0x54c1b089b10732 0x2514316899b143e 0xa6473887228533 0x26c4011862d1336))) (q (q (w 0x21bc1eb88e506c2 0x179c4a289a911aa 0x251446a886f1d12 0x8e48088c70cae) (w 0x25141e6888b005d 0x1c4a011c0231236 0x7046804299815e 0x365411e8a0286c3)) (q (w 0x34e0ae80d2847b 0x22a0aec0cb0239 0x73404940338066 0x16e60cb8b548a2b) (w 0x16f6712881b10c6 0x17de1f58a1b0d7d 0x32e232bcddf12f1 0x268c43146bf8486)))) (q (q (q (w 0x24dc14f85f68e47 0x250c4a489391212 0x17de4898972853f 0xd6e1ad867f1b2d) (w 0x146a3e1c4dd0aed 0x229c59b451b974e 0xaec1658cca8fc7 0x209672d885c9003)) (q (w 0xa9620786870549 0x1612424c5010b01 0x12ac640486f8a02 0x16a46f2488b881e) (w 0x228671688648b53 0x229e162836d07f5 0x20d442c818f0fdd 0x40c2dc48c78412))) (q (q (w 0x7360e688a68b73 0x412087c559021d 0x6d43ad41058592 0xa9620b82a48eb7) (w 0x2bf220bc4171115 0x3584417488b8b4e 0x229e0bd8d86905f 0x104246aca7f1bb9)) (q (w 0x10346074411881e 0x7ee0fd859a91cb 0x2b2a260c1dd0981 0x1854365459b8b3e) (w 0x28e20080a29203 0x230244bc1c1112d 0x105447248c18382 0xdb41b38006882b)))))))) (q (q (q (q (q (q (q (w 0x4e6022813891cb 0x264248dc50113a5 0x21524a2c3b3075e 0x2854424495995aa) (w 0x25ee6a38dd292d7 0x19924c6c07d1a75 0x380c40d46e78dce 0x49c236499b834a)) (q (w 0x26a61e68dbe9347 0x11b409b83d311f9 0x18c40178629162a 0x26bc6d78ce4935f) (w 0x18c401782b11352 0x26a655f86290c3e 0x20524d7c61d1759 0x35ac3224a15823a))) (q (q (w 0x286e658860b0c96 0x5540a8804f02f1 0x29fe68a817282a3 0x23ba14fc07d053d) (w 0x2b2e42e8937026e 0x199a56acd6504b1 0x2825aac4bb05da 0x5d443242f985f2)) (q (w 0x5b448e4b738316 0x2f0e4ac887082db 0x26aa5a2cb451199 0x2f3647189190696) (w 0x2f6a159c2b31995 0x9f45c74bd79436 0xd2c465427d80ba 0x14be075852e97c7)))) (q (q (q (w 0x2ea5f2c5371291 0xea448240bb81d6 0x319253aca751066 0x5440b94c0f8d06) (w 0x2f965f2893682a3 0x26764a3862d1339 0x18025aec39916b9 0x2ca22fcc5f90b52)) (q (w 0x236047808d0382 0xe041cc82d91361 0x38c434460186fe 0x69c3fc49b191be) (w 0x6a60d4883f121e 0x123e48c848f1211 0x17e201dc4590075 0x2d7a3fcc59516da))) (q (q (w 0x19fc2964b29856e 0x2bc0f486668a5b 0x116427a8529191a 0x19fe70684b716ee) (w 0x6e601881b90231 0x35d25afc52d0bf1 0x305e2c08585091a 0xdec025825d0981)) (q (w 0x10d4180404b86fa 0x301c48084188603 0xabc15a8cce9203 0x31261e685bc987b) (w 0x1c62502c46f1409 0x18947004c4d8062 0x31fe315802e98bf 0x1c121dac2d90769))))) (q (q (q (q (w 0xf4c6cf4705893e 0x37fc0688a149903 0xfac3a186ff0bbe 0x29c41048d470fd2) (w 0x18b440a42099c8a 0x2e6c28389b90bbf 0x163c1eb818b102e 0xebc18b82090376)) (q (w 0xf9434186c70722 0xaf415d899117ee 0x267471f8a810536 0x15b40158d95088a) (w 0x16645158a0303f6 0xbc3048bdb18f6 0x157c2b38753132e 0x14720fdc5510ac6))) (q (q (w 0x7ec4cc42098ef2 0x141e1b383fa83f7 0x245c4708acf1349 0x1de61a589cc8abf) (w 0x1fa608f83130231 0x20ca4dcc6291089 0x351c47981270d4a 0x2a065908184942b)) (q (w 0x2c42567c61715cd 0x26e441c4b218cf6 0x20e41cb89089373 0x233c0cd87ea98f7) (w 0x32863148986993b 0x211a65cc2b71b51 0x2422663c86d0322 0xc544b24825904a)))) (q (q (q (w 0x160c180858092cb 0x1d0c3c383eb07d2 0xe5c38086ff0df6 0x30045328c2e8603) (w 0x2bcc0154a65893e 0x21d6327887495e7 0x94a2fdc6110bf5 0x27745908d610622)) (q (w 0x1654726425380ba 0xe5c5608ab0985f 0x108c643817e9583 0x35545424c878b2a) (w 0x15a41694ce7895a 0x33be0d1883e85a7 0x2714678c3d311d5 0x18f43514cf98e0e))) (q (q (w 0x33e43c887cd0b0a 0x1894017891d102e 0x33ec575891e99f7 0x1e443e689e30d46) (w 0x205c48e851119f2 0x233c06a85790b72 0x6409c4aeb9022 0x61404c832b1a6e)) (q (w 0x1f3438386f70e66 0x247c3358cc50d42 0x144444089071406 0x26606a85790b72) (w 0x3543998d3719e1 0x171c04c848e8273 0x1e443e685850d46 0x24742888aeb0272)))))) (q (q (q (q (q (w 0x15e42dc8817119e 0x18f448c40999022 0x19ac2e3891f1406 0x14443e68ab50d46) (w 0x123e21c84c88273 0x41c195801900ea 0x1bdc39981850212 0x160423481390e0e)) (q (w 0x220448389110b0a 0x3542bc85b90a22 0x1e443998a968273 0x35404c802f0272) (w 0x205c467891d1022 0x3ac07988828133 0x94e13e82528273 0x16e63048c0917b5))) (q (q (w 0x21b231ec2430df9 0x1bf648c87ff0336 0x23e254bcc9d10a9 0x1f8247cc7ef045e) (w 0x23e40cb819b045e 0x39ea47cc8c713e2 0x3292575c49f0d36 0x3b40c44bdb8cd6)) (q (w 0x33418b81749813 0x2712066c00900be 0x2cba18bc8cb137a 0x26f61f683e90536) (w 0x2192597c4db0231 0x1d2c33c4c9d9cce 0x20e233cc7750eda 0x19043944ca58c46)))) (q (q (q (w 0x2b14186463b8c76 0x3242186c903134a 0x3362320cc9709de 0xa562e78335052a) (w 0x1ca669189911959 0x19f427a86e70d55 0x3262373c419095a 0x2ac2784ac5836a)) (q (w 0xedc1dd800c8157 0x13c42db8d68998b 0x33c42db8b5499e3 0x37044ba4cf189e2) (w 0x14c45fd867699f3 0x34060e4858e99f7 0x1b2a011c3d30045 0x482684c3b30c2e))) (q (q (w 0x8c0b24d1582d6 0x5961a7832a8047 0x163a6a3c481147d 0xf5c4584d4d83a2) (w 0x4bc41a48b18796 0x205431188229aa7 0x356e31188149aab 0x152e318854b1021)) (q (w 0x207a0dfc1bf1c35 0x390440f45df8bbe 0x35864da802a9abb 0x307457a85d11585) (w 0x161c27884d71ac2 0xa6c50e854a9587 0x74c0df454b8c9a 0x62c14d8a1d1022))))) (q (q (q (q (w 0xf5c1e68816837f 0x1f6401789c90d3e 0x192c30186b50c62 0x19ac2a585c7037e) (w 0xac0118851104e 0x158457a88071032 0x14c40c58ac30846 0x20a440e85870b1e)) (q (w 0xaa0dfc5df102a 0x6fc2a5c5870aa2 0x201e0fd85868fb3 0x2abc0df4a1d837e) (w 0x307c51585869587 0x2b0c50e81bf103a 0x20520dfcd550fb2 0xf6c40587d98c62))) (q (q (w 0x207666b80229017 0x14d45284a1d8836 0x3343ad4ac38a66 0x32be6578022819b) (w 0x202e40d880b1b65 0x8a649cc930045 0xf3c43542f385e6 0x16ae2d58b1699af)) (q (w 0x14a258bc0d5037d 0x199c0114d618aa2 0xe1e1c380228ccf 0x35961e4859519ed) (w 0x16646b5c3c919ed 0x8a6c3c1fd1b56 0x2c5c1b74a099412 0x9e43a8872886df)))) (q (q (q (w 0x11962328908962f 0x2ee60718bb90f0d 0x2bb65318a4d15d9 0x252449b8ad911dd) (w 0x2ca40174ad980fa 0x366640588109653 0x369644181b3001d 0xabc15a8e511879)) (q (w 0x23bc5c38838987b 0x21744a4881511a6 0x1f940cb87e0970f 0x6b40cd88088fc3) (w 0x4dc44f41ad8fc2 0x2e0c3428b1e8fc3 0xb641a1804a8fcb 0x120c596404b844e))) (q (q (w 0x35c281889f8912 0x29865308022965b 0x21b26d6c5950a59 0xb2c4a64db3879e) (w 0x13cc43845c98b92 0x12de25b802289e7 0x8a171c2e30045 0xb9c01142e585ca)) (q (w 0x1a16342802285cf 0x8a341c6830045 0x198401146638cc6 0x199633280228cc3) (w 0x1a3a2cac5950045 0x193c210468f8c9e 0x130e32784c28843 0x8a33dc67b0045))))))) (q (q (q (q (q (q (w 0x12b401146818d02 0x12c62588022895b 0x8a25ac4b50045 0x12ec01144bd897a) (w 0xbd632782f48977 0x8a33ec67d0045 0x193c2cc42ed85da 0x2c2e3278b0a8b33)) (q (w 0x8a587cb0f0045 0x2e3c0114b999732 0x2e0e5c18022971f 0x30725fec64f17f9) (w 0x2dec0114c1d8c9e 0x28e651c802296f7 0x8a525ca4b0045 0x295c01149d193a2))) (q (q (w 0x2a16542802294af 0x21425d5cbab0045 0xcd401148518c9e 0x2d4e5a98022866b) (w 0x8a60fc64f183d 0x193c22549b5936a 0x1f5e3eb80228897 0x8a150c64f0541)) (q (w 0x282c01149e193c2 0x325664a80229417 0x8a5e7cbcf0045 0x193c4624bd997b2) (w 0x27ce4f98022918b 0x1b02417c64f105d 0x33f401146c18c9e 0x334e669802299fb)))) (q (q (q (w 0x8a61bcc370045 0x34ac0114b85970a 0x34a669480229a57 0x1dda348c64f0d21) (w 0x33b401147778c9e 0xce619c802299db 0x8a648cc910045 0x2c340114d399a72)) (q (w 0x15ce2b98022961b 0x8a6a7cd4f0045 0x2774011405d80ba 0x10be217802293bb) (w 0x8a6d3cda70045 0x30fc0114207840e 0x368e6d18022987f 0x8a366c6cd0045))) (q (q (w 0x193c3494b1d963a 0x2c7e58f80228d27 0x23526dfc64f1bcd 0xbac01148d58c9e) (w 0x172e2e5802285d7 0x43a6e0c64f1c75 0x38f4011410f8c9e 0xae01580229b8f)) (q (w 0x8a6b4cd690045 0x327c01147518ea2 0xe8632783a0993f 0x8a378c64f0de1) (w 0x15b40114d8d9b1a 0x36ae6d580228adb 0x1a52513c64f144d 0x336401146958c9e))))) (q (q (q (q (w 0x197e32f802299b3 0x8a1adc35b0045 0x9f4011445188a2 0x2bce579802284fb) (w 0x8a3fcc7f90045 0x14b40114c0f981e 0x180632786008a5b 0x8a590cb210045)) (q (w 0x2d54011403b8076 0x2d7e5af802296ab 0x8a169c2d30045 0x30bc0114c87990e) (w 0xa5614a8022985f 0x8a320c6410045 0x339c011425384a6 0x33c6678802299cf))) (q (q (w 0x8a1fcc64f07f1 0x152c01143238646 0x193e37380228a97 0x8a33fc67f0045) (w 0x359401146e79842 0x2c5e58b80229843 0x8a12fc25f0045 0x36b401147e58fca)) (q (w 0x253e4a787ee8047 0x39ba6b2c1b711fd 0x17b41bf4dad8696 0x17b6097853d073e) (w 0xabe15a82af0015 0xad63a181531a6d 0x1a320bbc05502ed 0x80436586c90c2a)))) (q (q (q (w 0x2a40aa81748403 0x1a360e8836e8c2b 0x23ba405c1b11015 0x21aa6e5c8ff0c46) (w 0xd726e9c8450326 0x319a31fc3bf0c7e 0x114c2254dd58326 0x15642254dd98826)) (q (w 0x1faa225c41308a6 0x281435b4ddd96d2 0xfea502c66b176a 0x9a436f4de5915a) (w 0x5a404446df8d6e 0x6640d88c589bcf 0x68c0c68c589beb 0x23642b3818d9062))) (q (q (w 0x23620d1c80d1bea 0x6ac0d38c599bba 0x64c0c78c58834f 0x69e0d388cf18ce) (w 0x316c46c4c598346 0x316e62c88310ace 0x3ba069c0d31811 0x37760c4808b00be)) (q (w 0x301c01c80d30276 0x2c4c38c40d391ba 0xefc6f2836706ba 0xe40698187119e) (w 0x301c2b38c5b0fd6 0x23740d18c591062 0x45438c40d38316 0xd9c31f835d1626)))))) (q (q (q (q (w 0x61c46783bf1bca 0x68e5b480d30316 0x4ec0af80ef0371 0x6e60458ddd00be) (w 0x4ec5828bdf1895 0x68c0dc8031006e 0x20c20d1c0d30316 0x20320d1c1a3034e)) (q (w 0x23620c6c1a3031a 0xf3c46781b1105a 0x69e0c681a3101a 0x21540cc808711b1) (w 0x68c406818d034e 0x162c46c40878316 0x34c0c58855033a 0x34e1e780870fd6))) (q (q (w 0x233c0d9858f11b1 0x21c3f5818b01a6 0x20c46ea88d8810f 0x2362069c18b0b1e) (w 0x34c46781ab1cce 0x34542c440d39062 0x61c45688ce831b 0x68e0c5811701de)) (q (w 0x2c4c6ee8187119d 0x6340d180c902be 0x62c045809100be 0x302443d418d81a6) (w 0x3bc08c80c502be 0x57e069805f0316 0x61a0d1c16b0b11 0xd74467815f1b7a)))) (q (q (w 0x57e0c680d300c6 0x2bda0c6c275078d 0x36f4069415f82be 0x6e601c890a834f) (w 0xc646258275011d 0x300218ccbe90cca 0x239c61d8bb51a1e 0x336c18c86c10d56)) (q (w 0x17c29880e511ae 0x3bc07480430eb6 0x344089810b01e2 0x233c0c3813b0312) (w 0x23741c88c73075a 0x34c04388e90316 0x57c01b80310072 0x18cc1a711b2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,846849518089030855946956030024),(17,1121525515335147634),(18,1085494517279801526),(21,121510666362994),(23,1425454),(25,905311495763624071),(29,8670956121169920614514),(33,14362787926),(37,427413762655321143917864083924467887513646),(38,19109802617489906538005272892369387551),(45,1008911880116879393),(46,1139547609687883890),(55,12281176081),(63,4125806661722910743014263376384913609589063714),(65,11843327642267988451354),(67,139100435169313),(70,7342596867240332763276),(75,2535548817783202240660741470543901),(76,5030619471559233034823523358998559),(80,282270278373146871828672757766),(81,2028471242300489109506482273075206),(82,916177787583101432530488442964),(84,8117414157133615882380),(85,9187577554025263587538),(92,13651694059682269716535),(93,64987511238522682488291475),(94,9335137963375833579550),(95,1139544862318485692),(96,10884029392041627942946),(102,4462655047742924050855373231497355),(103,121508719665298),(105,100066027552801),(114,1026942225773822109),(115,118477903405421912725274630),(119,716156463526002742),(124,8855405529915917942896),(126,8043645194137707954209),(130,8892371075658583056529),(135,9335169526510470668403),(136,6493974576756956397615),(149,136905372827849),(156,7932964726946336424000),(157,6715331001493094449206),(168,4462669911486872350414054800654482),(169,3383607),(172,11437526291494759424041),(174,7859141724053636825224),(175,6715303973296984735777),(177,792726453888426129),(178,11437526291493953937430),(179,851277097133547656),(182,9150593972440189042721),(187,8117414163180929843339),(191,127008761258150),(192,2535600816706162261670368614023197),(195,8264961087019841667105),(198,9298023808194401697969),(209,1013397887625896077),(210,711654513232846881),(211,8301854572423850410017),(212,1008911880117420065),(214,711652313672458273),(215,1008911879848984609),(219,8855301932278463569979),(220,68917073473529294567383177),(221,15100797081),(222,15100797073),(223,123709487775768),(230,869298093518168209),(234,8892357570357997478059),(235,19647221536757595215470614),(236,80273610948643),(237,117570471175457090184601610),(240,262474119626695491017844785186),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(253,139103657795805),(256,9335137989766931775669),(257,194620672491619),(259,9335174026812368273522),(260,1445706064028319770),(263,12027736546106405347334),(264,1121523314097250473),(266,8892398125847945208020),(270,819750800968704134),(271,1135030266232520905),(276,239478555724302879372056982676053456799775627191435274),(278,1135039612953878729),(279,15100780697),(282,118210789040295),(286,139104396075177),(290,542278793642921171429886263318),(293,10994736874783114616842),(295,1085496717980688557),(297,139104932823154),(300,837765199746654346),(303,16107987058),(304,549957784193497929607120731413282958934050),(307,15101075601),(309,1414190210337841178),(315,56826044448500371395133588),(316,136905372786861),(318,1139547609687761010),(319,131953609793590),(320,71333560125763489681875089),(322,16107962464),(330,9187564045425672855666),(332,120960977133715),(334,1080959577744744497),(335,41875550200192757538463205033714647071),(336,9335137998014477049971),(338,1139547609620979900),(341,14942159963120948469778),(343,8412526042863006523531),(345,869292046204256400),(346,11843327641718031310870),(361,1139527816330846322),(366,127008023134409),(367,11289920813158069854226),(368,11289920815357093109778),(369,100617462112370),(370,102816485367922),(371,99517816004722),(372,1117015867252736089),(373,1017931725567844466),(374,102816350888050),(375,837769598330101906),(376,963870386419859479),(377,1032479775902164654429017956383),(378,837769598262722675),(380,282270278373169389826809610246),(383,29319808829428677921341469),(384,390660774542806199975480254115423709274138),(385,14362820694),(386,66499000698567076326113426),(387,517249969341432039186687935647780430217282),(390,41210814413745933865844880046157168666),(395,309512515282083774287235506198),(396,6973688999116762693665),(401,8671010163816297185394),(402,1085496717645291693),(407,963853889651286094),(409,1966254),(410,9187564045425672831090),(412,1017931727581429874),(413,126458267320520),(415,571983915489858026226276548746),(424,1121528812595060909),(428,6752323570481717518472),(429,9187564043223428407410),(430,869296444452053046),(431,139104932995265),(432,7416298266895443984529),(433,136905372393641),(436,1966309),(439,1013393482733314071),(443,1035953273722036424),(449,138554572243023),(450,1135043461982617789),(451,8707921675711766282354),(454,136905372827879),(464,1135043453391888462),(466,16644915320),(469,2515266397298923014271456770277404),(472,132506654736553),(474,37783396492986988307603485),(478,864778000343957537),(482,1134992873239355453),(497,127008022642823),(498,139104060121269),(499,11806479192865622130736),(505,12617964804669589348383),(507,1008905284121591904),(508,69823878811473873017741427),(510,188022327369750),(511,9335137998014275797193),(514,29319845686869884500394006),(515,139104932995150),(516,309521584070553912365539541018),(517,14794739153262386675778),(520,126458670014677),(522,1117025214175879373),(523,1139531116678127770),(526,3579060206902842753046),(528,15705333875),(534,1585320401323024416),(535,9335110974215340597362),(543,931039717331005828323848421448),(549,9335110967620351402099),(550,10670948406),(551,14942159955973048975366),(552,1032495794575179479080858001434),(557,9298023790048297885727),(559,1053963273782313164),(560,9298240006267967611082),(562,864776895596863519),(565,517249969260297448407461202620828797698114),(566,3579082731498452025370),(573,1072108970797933207916078432278),(574,1062978719441330315),(575,118210789040281),(578,968361891486449817),(583,136128400686889749762659555718424179056646),(586,12987016787981905428497),(587,66497856869815823421882521),(589,1139543212648358089),(592,1085467577432727686),(594,7505328435577908255056601729613842),(595,282280555275775397087943393298),(596,846853145309220564801958363154),(598,118211795902578),(600,120410819158130),(602,117112149532786),(603,120410953375858),(605,118211661160562),(606,120410684416114),(608,262473513392659557448776220682),(609,981901281160478835),(611,1425521),(612,16617236399593237087901235419493253126),(613,76473450484245344258850973),(616,136904701452472),(617,9187564045425672822929),(633,9150296712870456139806),(636,1040449725516537879),(638,122408203798455938494070850),(642,72844901912760708811284618),(643,7121289988699447361689),(650,7121235930108675588232),(652,1558366973212639306),(653,1932094823784398874),(657,986406529518493846),(662,1121525514999603314),(663,64986551913254707258335368),(677,139103322169458),(679,1139547611097555175),(687,792356587177400500631468638240),(688,1026944424931295389),(690,819734302320672799),(694,9335174030110500823154),(696,8892168412026620747834),(697,120410952876146),(698,1040455773166362759),(702,1085496717980950733),(713,1621353595046060072),(714,129208120270962),(715,15705358563),(716,15436898419),(717,277330306866150144393750085666),(722,1080944184179867727),(723,1974501),(724,130304208887976),(725,134702188298408),(732,9335137998015014084826),(733,702640713217220636),(734,1008911880251703329),(740,12953460783),(741,1017933924591100018),(742,13282160193960348811304),(751,15436283928),(752,12953534522),(753,76171477306278366437531848),(754,1117024664621220008),(758,940939013525403961419945697309),(761,96768768655403),(763,1031447472856350753),(764,1058470170803470504),(765,1139539913509404845),(768,777502511240898437642916806682),(771,13429734148749316948012),(777,1058458625931321514),(778,4462669911486872350414054800588938),(780,123709823328401),(781,14362001441),(782,1135039063399170220),(783,1966314),(793,14905473672996545216558),(797,37783101264017565484982304),(798,128102769434758),(800,38386042735230309766337391595998986354),(801,544755279439118145865691332752),(807,75264044954694361174982770),(811,8855446079355061403737),(813,2398346975798534291481),(814,26296202859679909463449626),(815,9039895508444775866482),(816,134155586912370),(817,134155586650226),(818,134154512908402),(819,124258908258418),(822,13872496542212319518776),(826,13724918087124272185396),(827,9298276025712023183453),(828,849264650346164774728439889952),(829,139104933027954),(830,136905641074802),(831,1058466873409724530),(832,139104664330354),(833,139104664068210),(834,134704470073458),(838,8301904116411758010391),(839,1135043461982617715),(840,9335169526508390031475),(841,9150688560678224183411),(842,1135041810433212531),(843,1135043461982617780),(845,859166961513258265664530341919),(850,711654509138894875),(852,123154966773791),(855,2398324453952576544793),(863,8596975464802405154863),(864,134705007009907),(866,12549611537),(870,10604134430),(871,14351864145614343323654),(872,13651153631026661179442),(873,14499438098204019736582),(874,14647012050793696149510),(875,14315123789751604543522),(876,2312442300355490579888528234397714),(877,15089733908562725388294),(878,14499591230488700059682),(879,67964488909673283996701188193312374818),(880,3449143),(881,3514655),(882,3547451),(883,1139540460714762354),(884,1121528813870096557),(885,193138595101796551330933850118),(888,9298280541963484291187),(890,3514649),(891,3547417),(892,15033172015),(893,3416349),(894,8855301933380123099169),(895,3383583),(898,36574286205931623916429337),(899,3547423),(900,131953878229050),(901,14794739135668052885538),(902,14499591248083033849922),(903,3187043),(904,3187015),(905,990912324880752787),(906,3186983),(908,6494033124652764766344),(911,37782289539703984942719001),(912,18611220377559431438428876180721778719),(913,9298167939323516395550),(914,3186995),(916,75264524642111064458494120),(917,36574286156372784414244886),(919,8560329705972183711912),(921,3547447),(922,12483747898),(923,3416379),(926,27808651527886044909617183),(927,104576695600647841765384221),(928,711649014735487006),(933,3547457),(934,14647165200672710262850),(935,3813551096499689358700880822673548),(936,1121528813870030962),(937,1884207),(938,14942313105852063088706),(939,1035926881885814886),(940,15052993570294320398402),(943,1080944184179867760),(944,896308694488260742),(945,66496823744058005491163275),(946,3187027),(948,702641815480746012),(950,3383639),(952,3449175),(953,3514711),(955,76171477031524700146016371),(956,72846488039983529633177632),(957,27808651527885493341773846),(959,1135043461982617785),(962,1053922586415644778),(966,3514721),(967,128108541436114),(969,4685796233235572398658551666794634),(972,3579078226246335963158),(973,1531950),(974,9187523489386238115992),(976,837765199746654363),(977,71032730754029767500349595),(979,127008023060630),(980,9187523510829667803318),(981,136347495292959),(982,6937292252650342671580691286982687),(983,1860050425496748082),(984,3416435),(985,3449203),(990,1117024664621220021),(991,9187564041576040202424),(993,9298262518218454827164),(994,837771247731761298),(995,1026919683100868776),(996,8412584596254762442891),(999,11806208973589243494429),(1000,284752808613717738307371589654),(1002,10551929453568162258970),(1003,9003029041347177382002),(1004,10200932376),(1007,132505983885488),(1008,94905288935630121780789279),(1009,37781108803955435071840278),(1010,623996741871657937073822146674),(1011,76473708761179824573808840),(1012,815239503753166984),(1018,100066161770543),(1019,119856431841327),(1020,9187537021626939244658),(1021,1035907085978165279),(1024,132504104607902),(1025,136349106503727),(1027,16980426977),(1029,1008889885924794401),(1035,1116998272919207993),(1038,1058472919313989746),(1042,864778000074915873),(1047,1135044010866090099),(1060,12987052816778924843040),(1064,76171514199764864455123059),(1065,7121294485151041167390),(1071,689130466977046561),(1074,1008911880251736097),(1079,12987052816778589241376),(1082,1135044011469906035),(1083,118211795427475),(1085,819735405792378934),(1087,837768498281513018),(1089,864771402066083904),(1091,80273610948686),(1092,869293696008462448),(1093,1117025214578606280),(1095,981883686357368922),(1097,1008886590141939808),(1099,5792966772910915199116),(1101,1026919682631098536),(1103,3579064714900919287830),(1104,626465367804920604102992543777),(1105,139104932503705),(1107,86446239720557494717898774),(1109,1135006073687965820),(1111,940931153109499728499986358304),(1112,12281446446),(1114,1116998272918601785),(1115,29319808829440772280672285),(1116,1139539913106604205),(1117,9298167906338033598497),(1118,8892357563211104788625),(1119,12618117929806504124441),(1120,76472970801304746436206732),(1121,1139541008456212510),(1122,1135041810500395123),(1123,864778000343892001),(1124,136904768495769),(1125,11806479192865622130720),(1130,8670987648570161209459),(1138,8412584594056007590023),(1144,8265105217604838694970),(1148,864777999537676319),(1152,76473450448206100000374941),(1161,1031429878388105249),(1165,36574286124867380379582496),(1178,7932964730244871307328),(1182,792721505616273543),(1186,1139535512979595432),(1189,8043744286519219970071),(1190,1966127),(1191,9150449851753615007760),(1192,131951999451183),(1194,1062978719373934731),(1196,7084369466306188484638),(1197,9335137998015349203089),(1198,9298167937122211668057),(1201,284752505349182113926925770781),(1202,139102986379445),(1205,11843354684208932642848),(1213,8043618171432042995739),(1217,1139509673315147823),(1219,1053941280395296874),(1221,139104932823221),(1222,8265006123014907240479),(1224,124806650757288),(1226,15033966688),(1227,1917158),(1228,1966310),(1229,8264852999535111446559),(1230,16644882552),(1231,131956428505167),(1233,29319845736435318991872029),(1236,8634085152670979055647),(1239,76171182131347190468673708),(1240,8486322015906839584791),(1242,120410953269362),(1243,16644964472),(1244,15704752156),(1245,16108011694),(1246,792352958149339777467081490464),(1247,1670883296013762582),(1248,11437373169657520209951),(1249,9150666047626010296409),(1250,10551947470165694996502),(1251,1589806406348177440),(1252,3449209),(1253,36574175444400737622622240),(1254,72846488039983529633185824),(1255,8264979067335235330075),(1256,1058473471284658290),(1257,36574286124867380446691360),(1258,36574286124865180886564896),(1259,2892063),(1260,626464157735231702525732356240),(1261,3383611),(1262,139104932528242),(1263,8855419025868774957083),(1264,614090803705735665615608791154),(1265,12987070831177367224352),(1266,86441553801713007995387935),(1267,708131022280062442320593084447),(1268,8855274888140710928435),(1269,8892199937224012447774),(1270,118210990121095),(1271,16108011627),(1272,1008911880251637793),(1273,559615093345517799776568885302),(1274,11437526296992653131814),(1275,11584848044704326213661),(1276,123314123386407213708361757),(1277,105557411676206),(1278,2629947),(1279,309514328670813196232205615135),(1280,8154325639884241059904),(1281,139104396075240),(1282,4237311749011185027091816076414821594164592668),(1283,1044962122311065775),(1284,1139547609016713330),(1285,990912325082046578),(1286,136905574195401),(1287,12952387614),(1288,1058472916629209118),(1289,13688047119174080364604),(1290,8043618172539943247899),(1291,1445708812874547232),(1292,9150593972441799458873),(1293,8892389114799929794740),(1294,1058472917166080071),(1295,3383643),(1296,11437499272096353927190),(1297,86742604520875811462660118),(1298,2580767),(1299,76473450479740095162982515),(1300,1134987379708313724),(1301,1139536065151606984),(1302,29319845722916825407553568),(1303,1139547611097276589),(1304,36574286084320138514333728),(1305,2629943),(1306,12549759015),(1307,15436824666),(1308,1139534964968824946),(1309,16926990787607296603275286),(1310,284753715345052498618726211606),(1311,26599578080272879938953242),(1312,11806479192865622065184),(1313,9664061471),(1314,9187564043226314358984),(1315,1139536064883155144),(1316,9150593984536427307062),(1317,8892389116448459006066),(1318,3416445),(1319,9187347831406638301320),(1320,14315123807345938333762),(1321,16980418748),(1322,16107421726),(1323,124259646742642),(1324,12885827648),(1325,16107700288),(1326,15906644173),(1327,1139543211641249949),(1328,1062978720179241074),(1329,3416411),(1330,284754017687192385712879280150),(1331,1139547611097522345),(1332,12550004767),(1333,139104395829424),(1334,1085494517078286505),(1335,136904835448911),(1336,15436333086),(1337,15704768542),(1338,1135009371148263485),(1339,1139547610493149365),(1340,9298212941231439749181),(1341,12885426223),(1342,12886327360),(1343,5111711971772808855189187672096916),(1344,27808651527870649867649046),(1345,12281569311),(1346,124259109585010),(1347,12765664863547799822362),(1348,8486340030308973068315),(1349,105563720646720),(1350,16108044462),(1351,1139544860908806325),(1352,128657894260832),(1353,10603585566),(1354,1085494517279801480),(1355,7084369466307731963937),(1356,1425487),(1357,284755830743754298146871984154),(1358,3383667),(1359,1445719259778662450),(1360,37783211994006760236449824),(1361,37783211921949166198521888),(1362,3039543),(1363,905332389169143944),(1364,1135037413930401964),(1365,3121463),(1366,711631420401696798),(1367,16980386011),(1368,11806208973589243486237),(1369,12765583798204147130397),(1370,13872496542762679066649),(1371,9298275992726473170974),(1372,16175169585),(1373,9150639008432972570679),(1374,8265127720761850642528),(1375,15705309280),(1376,19647221536763092773609498),(1377,117269494288334069109948482),(1378,716158662482206859),(1379,16712081577),(1380,128657893679200),(1381,981886983951990811),(1382,129207784136843),(1383,1139543212379676845),(1384,1139543212648317098),(1385,1139544862318485724),(1386,56221766037669437796352171),(1387,13651108582383788974135),(1388,76170370253843043344187423),(1389,1139539913106366621),(1390,1008893187614048303),(1391,139102986403957),(1392,139104060407989),(1393,11585073225236054728730),(1394,7121204408759574691976),(1395,132506990731465),(1396,206716307021912),(1397,299616249518986732075724759071),(1398,126035128862779262621941786),(1399,215421213946507966182341214239),(1400,8634085138371019284511),(1401,995413728706117746),(1402,1026944424931451080),(1404,7084252354570109820987),(1405,11678236702),(1406,9150670557827942875336),(1407,7084401006900703273116),(1408,1085462628690796689),(1409,1026942225236975816),(1410,76472675437228434505547921),(1411,123314123386405015691821122),(1412,58337054090517623562469515),(1413,1135044010866016371),(1414,76473745632148873740353650),(1415,1017933926604423282),(1416,16712106153),(1417,7121262966551994310710),(1418,15705260122),(1419,9187564043226448199794),(1420,120410617782426),(1421,10551929440923711389721),(1422,131956630470770),(1423,1099007517198532722),(1424,139104932405362),(1425,73752592532275843088703636),(1426,616566985867709920896671506464),(1427,1085497268072095913),(1428,136905372278830),(1429,136905372786864),(1430,3579060206900091281433),(1431,7859263322892843270280),(1432,13873036977466138624049),(1433,37783396492986989851140125),(1434,29319698112917294823981078),(1435,10551803340134145040406),(1436,68916704768357243251392650),(1437,711654513233231905),(1438,12765709902292852490266),(1439,29319845736440270149648410),(1440,900821639964467334),(1441,139104597278893),(1442,9150449853955188408377),(1443,905311496300535948),(1444,16926990841650492131721238),(1445,2515308503280075497729613917339700),(1446,1085494518957400233),(1447,12987052816778052313120),(1448,8855419042361449373723),(1449,1062978720179503218),(1450,1017931725836279922),(1451,1139543212715376813),(1452,55616491349509745386070151),(1453,450647957474929413375727951926),(1454,37782916774043986778521632),(1455,9187537018878160076914),(1456,130306826453197),(1457,66498483964537087903039633),(1458,1917121),(1459,123709756276893),(1460,15100747921),(1461,1053963273782313099),(1462,136904701657257),(1463,6789217058629136621704),(1464,8670987639222433071242),(1465,554663635604325655665584472097),(1466,4612122915974116999197),(1467,14430126215),(1468,2271877479334687806636249575604240),(1469,1121528813870293106),(1470,15101296673),(1471,126035128903319903525101618),(1472,100065222246431),(1473,623996741871657937073956601970),(1474,8671014676764995158130),(1475,623978001565770236149292228686),(1476,136905574195431),(1477,1085496717511073962),(1478,309519768837001462063827255318),(1479,1139547610761887858),(1480,1581169),(1481,1711502556964552764),(1482,921139219441970303187357958226),(1483,12765561280205473407007),(1484,9298276030116244635762),(1485,72846488039968136470396960),(1486,8265123232005697019962),(1487,36574286156395326617550880),(1488,76473745632148873740386504),(1489,8412701696994047139994),(1490,864778000343506977),(1491,3514715),(1492,1058466323049701515),(1493,1139540462795399282),(1494,1062978719844090060),(1495,1697892797673570336),(1496,1044962121573015718),(1497,118211594150041),(1498,14020088512500852293692),(1499,132506990280809),(1500,13023797680640209903647),(1501,66196547657538609962229900),(1502,15101173963),(1503,123616834470152191827386402),(1504,596758430023459518457370312736),(1505,9150449851754554531870),(1506,1292568831210225696),(1507,12886204480),(1508,297140974714950986839901093940),(1509,4612122915974116933661),(1510,9150666030035837517881),(1511,9187577556224219463794),(1512,1540340479806816278),(1513,284744042757759830836367278102),(1514,1139544860908806301),(1515,76473450479740095230066868),(1516,76171182131349938308202610),(1517,916113412467674390415538610231),(1518,277331515939597768003812868140),(1520,16617053865335653605904364094353457158),(1521,96718677800160054364004384),(1522,1135026959375114318),(1523,139104597450925),(1525,7626953570371634206016490371997718),(1526,1878069771875745852),(1527,136904701190297),(1528,986374640459890766),(1529,1085494518957547689),(1530,14429634643),(1531,15436611648),(1532,12765709898993713274909),(1533,1139543212648267957),(1534,9335169523761758765171),(1535,544757697290793403921059741836),(1536,12618090910408166268950),(1537,132506990485703),(1538,1558296054712623130),(1539,1139536064882999453),(1541,720663362091008147),(1542,309521584070535900715876286496),(1543,1139531664151781490),(1544,139104932528309),(1545,132506654679185),(1546,1884353),(1547,8276094665860160089353458796740640),(1548,1666456664415027250),(1549,132506654941360),(1550,981902930495455347),(1551,1040451375120064627),(1552,71335294367415393269940338),(1553,277331515939561726010775109666),(1554,1085494518957547718),(1555,1085494518957662409),(1556,127008022667399),(1557,132506721984657),(1558,111611974123661),(1559,1058472916428152946),(1560,116009685147786),(1561,1058466873409249419),(1562,15704965174),(1563,9298276030114096889970),(1564,16913350780),(1566,475423383278404302773246763041),(1567,1058472919582457970),(1568,14020088505352482938909),(1569,113643491624268673533354039),(1570,123615100291544634567647238),(1571,11806479223652350337056),(1572,1008902534402867233),(1573,819754099772031030),(1574,53199119357155449502834823),(1575,120406858768467),(1576,15436529718),(1577,16107618358),(1578,819698566514982929),(1579,114852565094406981989965883),(1582,1085497268340605103),(1583,1499249),(1584,57128423418805974448898184),(1585,120960977551507),(1586,1139544860908757149),(1587,106115086336030),(1588,1121528814138876109),(1589,1044962122311000233),(1590,309521584070535900715809177632),(1591,132506923409584),(1592,8265123235304366096417),(1594,810742502202245148),(1595,1302607),(1596,139104395698349),(1597,864776895597092923),(1598,1008893188419747873),(1599,1425515),(1600,128658296922170),(1601,1080962878159519856),(1602,616564261504849560192244039702),(1603,8671010164368401842290),(1604,132506990272685),(1605,19647258443765338347929626),(1606,98416425255046),(1607,16175112368),(1608,8338874179505261527154),(1609,1017933926738837618),(1610,68312389450507019835555954),(1611,8523413684433464967302),(1612,720663362091008139),(1613,1085460429667442824),(1614,105563720744993),(1615,69823878784448976517693554),(1616,1053941280395296847),(1617,544759813427198308464242081834),(1618,10469908508),(1619,11437499272096421175334),(1620,7084252339176946802713),(1621,128107534688406),(1622,1121528813870399654),(1623,9335174026812032729202),(1624,129207784546474),(1625,614090803558139169737283010694),(1626,16107913306),(1627,10604380207),(1628,9335137998015349252265),(1629,12617969311018801094687),(1630,7563957791726800871560),(1631,12802603403636021887036),(1632,837756402579128347),(1633,8855274911783164182555),(1634,8412584596254762442899),(1635,8855148809891133005857),(1636,105563719991343),(1637,11678236816),(1638,111829881506892948957519927),(1639,810742502202261534),(1640,864790096045736000),(1641,9298276030114432434290),(1642,1040455773099180166),(1643,128655813328926),(1644,1058473471284396146),(1645,995415378779332754),(1646,7416311777694326096007),(1647,139104395583661),(1648,1139539913509134509),(1649,1139539913509036205),(1650,9298212975316300472413),(1651,8338896712343852466290),(1652,66498041368780108440174737),(1653,1139543212648366256),(1654,1139547610761625714),(1655,8264843959344669401113),(1656,70428452356703584060072050),(1657,1085496717980590253),(1658,990912328102027403),(1659,8707921672960638042284),(1660,8486511163792654278743),(1661,614091105937131996633853861981),(1662,124259915178098),(1663,8892141388778314014750),(1664,15100780689),(1665,7416460396482029322385),(1666,1121528814205984944),(1667,8597223194668955984042),(1668,1139543211641364653),(1669,15101075613),(1670,128658296782878),(1672,114852565094406981922807837),(1673,139104932765865),(1675,9298240006267967209642),(1676,1116991675178483832),(1677,9187500967539676381337),(1678,1121523315976298665),(1679,131951998918686),(1680,564558995374124356240726499467),(1681,1026919682631073959),(1682,9150566931049000927325),(1683,9150404784419448447030),(1684,1099002568590942322),(1685,120410952753266),(1686,990912328102273181),(1687,1044962121572728967),(1688,564555065922452710034360057903),(1689,132504909906093),(1690,1040418382992457758),(1691,11437499272096421175318),(1692,986406527370879090),(1693,1008911880251097121),(1694,98967590600782),(1695,1008893188151312417),(1696,136905372475561),(1697,657604719695413295),(1698,15705358383),(1699,217903744039531901117022855194),(1700,75264524642109965081100456),(1701,1026919682966642856),(1702,15101075609),(1703,1049459124130619506),(1704,11437373169657520111647),(1705,7084252335878412132379),(1706,16107372568),(1707,11806208974138932191257),(1708,777516413555760094553181634604),(1709,10201473048),(1710,126456119361560),(1711,41875225666782005104206695762565955729),(1712,1139534415481421978),(1713,1916975),(1714,8855301948774091194429),(1715,1121498023584800846),(1716,8338896710697806643314),(1717,8707921672961107804332),(1718,16913399932),(1719,711654509541703713),(1720,14905473674646081077292),(1721,122408351372412926619615298),(1722,123315045737123898500644930),(1723,1058470171944280203),(1724,10847144909444330348550),(1725,136905372786872),(1726,10847144907794660253719),(1727,123617129618052973334986786),(1728,56825306493165181198278795),(1729,1666447868389384290),(1730,132506721837223),(1731,75264340192685826256576686),(1732,1139535513248047272),(1733,10551974491763392094230),(1734,68916815462319288170643570),(1735,1049449225908387985),(1736,1843293),(1737,1134993977180651599),(1738,139104396075184),(1739,1121530463808970936),(1740,1008911879848075288),(1741,139103321694361),(1742,68006689561794613394997280),(1743,128658297012282),(1744,1396146124410241031),(1745,9187537021625127215218),(1746,58033826439365945212018721),(1747,8338910223695174844530),(1748,9335137998015349260457),(1749,136902151151730),(1750,309521584070553915114050027549),(1751,139104395591853),(1752,905320292863385745),(1753,131954348261406),(1754,9335137998015349399721),(1755,1116976276981882958),(1756,9298275989428407902297),(1757,1134992874514653262),(1758,123705595469969),(1759,626472622171535567917967384691),(1760,626472622171607639805522198643),(1761,105557411618847),(1762,869295894763380881),(1763,74962293205176722878677106),(1764,8043649714780571410522),(1765,16107651130),(1766,76473450479738993033724076),(1767,1067474072664383642),(1768,1058470170803527819),(1769,8633787881006215995425),(1771,136349106503711),(1772,8670960626972396986483),(1773,1040455771018895529),(1775,8855401009271242760281),(1776,7896044216647773003834),(1777,1121528812594897041),(1778,869298094524858422),(1779,57128238951367436309504136),(1780,11585046203638290464813),(1781,8043618171438351753274),(1782,131956831895610),(1783,9297870667660967288857),(1784,8855148809893817745441),(1785,67706967192906584519057504),(1786,819708462119526425),(1787,8486484144393913065499),(1788,138554170458236),(1789,15436873824),(1790,16913318012),(1791,126453501517855),(1792,1499182),(1795,8486484127351483146333),(1796,1080943082922958879),(1801,9150666047630171045977),(1802,9150593984536695742522),(1803,837748700830187551),(1804,102264245534751),(1806,981871590654828571),(1808,136355549855864),(1809,9298240006262598221958),(1810,864778000075071521),(1811,68915413320603656676008073),(1813,56825306493165181198278796),(1814,1139531116342124698),(1815,8486367051903113371681),(1816,58034269170230913495998497),(1817,15705358510),(1818,15705358519),(1819,1884334),(1820,1884343),(1825,1139543211708489904),(1826,15436562490),(1827,136355548954703),(1828,1302574),(1829,7084401006901038776476),(1831,11879669806),(1833,47153494035810483368894497),(1834,1581135),(1835,136355147202680),(1836,136354877866031),(1839,990912328639283339),(1840,1581102),(1841,12953305232),(1842,702645114417717281),(1843,1843233),(1845,1884319),(1846,309521584070553915114385768480),(1848,1085494517279613073),(1849,15704997946),(1850,15705047104),(1851,7932820613957418115208),(1855,864777999538044961),(1858,1008911879311573025),(1859,8634085138376321482785),(1860,11677589535),(1865,1917102),(1866,1917087),(1868,55312968343251016309014559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6240858d8101dd 0xc4069818b0276 0x3792077c31902be 0x3bc0c388cf0226) (w 0x57c18c818b034e 0xd7415f808e8277 0x3bc0c388cf0236 0x6260c5813b034e)) (q (w 0x624031835d0235 0x61c46780d30316 0x4ee09d81a701de 0x32408a8b1307f5) (w 0x233c09d80d30316 0x69c18c80ef030e 0x6ec46c40d382be 0x1fac4678a970366))) (q (q (w 0x67463340ef81a6 0x1fac0778d4d11b2 0x68c08c40d381a6 0x399c6fa88d881df) (w 0x1632069c0d3101a 0x1cc62a413b8396 0x1ce4698d010fd6 0x57e46f862111c5)) (q (w 0x61e58a85391371 0x9f467682751c85 0x68e6a786448313 0x2e7c45a8491129d) (w 0x27320d3c5011236 0x171c0d3890f1432 0x10c40181a78c8a 0xbc36386690346)))) (q (q (q (w 0xb0415882750352 0x185c18f864b0586 0x291c2a8855d0a62 0x31fc48b41a383fe) (w 0x185c0d18b5684fb 0x291a0c4c6170312 0x68e30b81ff0256 0x9c42cc8ad1132d)) (q (w 0x62430b86cb0dd2 0x31e434841a38346 0x68e0c481a30633 0x1a4202dc63100b5) (w 0xac454c435d8786 0xeb66d782c11d0a 0x185c1e3c2c10c95 0xeb41618dae8923))) (q (q (w 0x301a1d6c18b0b1e 0x162e52f81ff145e 0xd72310cc031849 0x337c719435d8b16) (w 0x1a46158802e8c7f 0x7fc31f8ae71201 0x185c1e1835d05a6 0x18bc3bc89148c7f)) (q (w 0xbc5308e5914c2 0x18fc6ca82b11a96 0xeb40ff81f703fa 0xd7436386690b16) (w 0x185c1e386170786 0x23c445b885686bb 0x10c41988f311ea 0xe5c04143c7863e))))) (q (q (q (q (w 0x245c47e812f0f9e 0x31fa2c5c967108a 0x35143cd463f8562 0x32023adc8fb19c2) (w 0x1d6c317802f19e6 0x3224017475b8b32 0xfaa3bcc6170c5e 0x276c3f5c7431572)) (q (w 0x210c48a839715c6 0xeb430b87791bee 0x1d6c0d1849106ba 0x1de66a9890c8eb7) (w 0x25b2401c6170719 0x2ebc34f412f825e 0x22d44a38909101b 0x1d6c4018318905b))) (q (q (w 0x1d6e1a5880c8633 0x4be3ad812f1095 0xc32401c62d080d 0xde441687f7034e) (w 0xeb432285c7005e 0x14c424882b10586 0x33b40158043064a 0x1b1c26e856f0632)) (q (w 0x36bc13a86cb0346 0x69e18f835d0c2e 0x171c0d3812f0ef1 0x33b424883ad0c8a) (w 0x9d41ae81a30632 0x1d6a097c6171b5e 0x1b2c4818275176e 0x69e1d686171a12)))) (q (q (q (w 0x23f43ad863f176d 0x1d6c4d242759206 0xf4c32285c718fe 0x4bc1d6861704ea) (w 0x1a0463c80be84eb 0x69c13a83250ade 0x4bc18c835d0346 0x15bc192827c834f)) (q (w 0x1b2c1e986c709ba 0x185c0d388eb0766 0x4bc248835d0346 0xecc40188fa834f) (w 0x4bc0d38ced0dd2 0x2f9a097c3190c2e 0x7ec097c12f0cd2 0x7fc5678a2a834f))) (q (q (w 0x185c5ab812f034e 0x28ac57381fa825f 0x4bc1c881ff0d96 0x31fc55d41a78c2e) (w 0x192c15883250922 0x69c36384dd0ade 0x33b41ae86cb0346 0xc6430b812f0722)) (q (w 0x31fc48d89a483f7 0xc7c01580431522 0x192c15881fb0a62 0x13740d3856f064a) (w 0x1b2c3638ced0cd2 0xd7418c812f0722 0x4be30b81a3075a 0x1b741ce86050d75)))))) (q (q (q (q (q (w 0x84107875d0e1a 0xc9a0d3c2250866 0x265a0fdc3291afa 0x7fe1e086e70542) (w 0x83e69d8af114e5 0x15740ff82758c12 0x132a0ffc5f7180e 0x17dc1e081ff04ea)) (q (w 0x9d6161871883ff 0x7fc13a8c9b0019 0x17dc2de8c070072 0x30aa0ffc18b13e2) (w 0xb2c64789011b1e 0xdb40064275877e 0x294c13ec11b06ce 0x1a4062816f015e))) (q (q (w 0xefc1d682751a7e 0x62c2b4856b03fe 0x64c42041ff8012 0x145213ac97310ce) (w 0xa8616584190072 0x20cc186caeb0cc9 0x3ac059883b0792 0x212c0048005191a)) (q (w 0x31c13e431986be 0x13742aa883d0632 0x24298806b0542 0xc961658a6a8633) (w 0x186c1e4830d078d 0x25f413e8c8d01d6 0x135c26e855512be 0xc641508193018e)))) (q (q (q (w 0x9d400285311336 0x62c63e832500d6 0x21c1af83ad0012 0xc360ff88650796) (w 0xf1c2808a650cc9 0x3234075861b0792 0x155413e886101a2 0xa8406384d709ba)) (q (w 0x2f4431882b034a 0x9d4192806b061a 0x31f41e58087075a 0x1400481ff10ca) (w 0x482035c5310316 0x2a043c8e50062 0x389a05ec36706da 0x2f41fd81210772))) (q (q (w 0x31e26f80870e82 0x6940638db10831 0xb2c13a806b10c6 0xeb40c58c7d064a) (w 0x90c09040c790ca 0x33c1dc86470016 0x33e05e83fb0d86 0x24f444981930ed1)) (q (w 0xeb4063899b019e 0x219463e82750596 0x1e12063c06b0316 0xfec01788e50c56) (w 0x7fe16583cd1b2a 0x3e449819d001d 0x239400382c707f5 0x1a40b780c9001e))))) (q (q (q (q (w 0x1ac0c5815503fe 0xf241df856b0aba 0x3072007c3ad018e 0x404090802b0886) (w 0xb1c00580c90236 0xc05e80cf0832 0x15a4035818b001e 0xeb4063856b0aba)) (q (w 0x306c6a2400f8796 0xbc2b585690832 0x34fc1658d95079a 0x3e0078069818e) (w 0x16f401c818b0121 0x2634017415593e2 0x10644f88155057a 0x3c06385690ad6))) (q (q (w 0x2dbc46183e4801f 0x24415e8cff005e 0x62c4f885bd0072 0x15a42b5800f0832) (w 0x30740154155818e 0x46c01a84430202 0x27ac064836716de 0x1d0201ac3cb0832)) (q (w 0xd406783fb11ca 0x5541df8069075a 0x15a4035818b001e 0x3e063856b0aba) (w 0x25cc48983bf14a5 0x21a2007c0c7001e 0xd6102820b02fe 0x25e2034cd1f141d)))) (q (q (q (w 0x3c2de806b9722 0x2cea063c17b0ace 0x5ec1de899b04ce 0x33c0cc80c6819f) (w 0x31c3128822818f 0x16f41e6802f001e 0x31e0bd80cf0ace 0x33e2b383cf001d)) (q (w 0x33c6d98625141d 0x2f1c2de40cf818e 0x31dc49c41558ace 0x36640aa81b103ff) (w 0x33e2b380cf0b7a 0x243a0aac1b119dd 0x5566cc81551952 0x20440d081bd0fdd))) (q (q (w 0x33c0aa83bd106a 0x6840de8e648343 0x68606783bd02aa 0xf3c0d2c1a510c5) (w 0x68406380cf1cce 0x6a41e78c7c818f 0x6861ed8332819f 0x31a067ce67019d)) (q (w 0x1aa067c0cf16d2 0x2e44423406b8326 0x3c432806900d6 0x35844504069819e) (w 0x324c058857280d7 0x189c46f40cf992a 0x197c69441a991c2 0x6a2105c0cf1926))))))) (q (q (q (q (q (q (w 0x34ac64f887b1752 0x324c17684b71632 0x27ca13ac8dd019e 0x536067814d1a56) (w 0x82c0a68a5704e9 0x82e31688de829b 0x30d40a6859518a1 0x9d65b48564829b)) (q (w 0x9e46bd82331895 0x2f8213ec751195a 0x23a206ec0dd01c2 0x131429f84190936) (w 0x2d3c2c2846901ba 0x234443c88db1092 0x53402188dd01a6 0x106206ec5950afa))) (q (q (w 0x15f43048bab0c42 0x103c5c240e18b2a 0x38434e8b990b8e 0x139c24c8b1f0cd2) (w 0x1e1c3c5876d1392 0x9f44738a4901ba 0x53402188dd0b2a 0x188c471820b0af2)) (q (w 0x2c3433d8a0c81bb 0x9d446c427d8c12 0x5340bd82f101ba 0x146798c9681bb) (w 0x2a1458f8c910b56 0x15f42e884190962 0x20744e8823704fe 0x106c20f88df0b2a)))) (q (q (q (w 0x53402188dd01ba 0x349c3cf843e81bb 0x239c46888db1ae6 0x23bc6bd870884eb) (w 0xb641a08b451c8a 0xcba13fc32d0656 0xe8438242a18c46 0xbb63188937128e)) (q (w 0x220a186ca1317b5 0xdec73943199ca6 0xc96196872d0e6e 0xd7655f85010749) (w 0x1ca2197c32f1271 0xac46bd8b89062a 0x19dc4be42b1856e 0xadc6508d3c873b))) (q (q (w 0xd2c1f443ad8c3e 0xee643a8a448767 0xf1e53a8af9123d 0xda21f2c96b0765) (w 0x14044e543698b4e 0x38c4449441f8696 0x10fe0918c8a8867 0x5c2248cac912e9)) (q (w 0x1d8a029c05300ae 0x67c48c40578382 0xa7614e83ea8937 0x23aa262c95d1365) (w 0x21621e3c3c714ea 0x66440c40998132 0xf4c47644df90c2 0x62c029886489cf))))) (q (q (q (q (w 0x14562908cda80a7 0x4842aac0371cc5 0xc2aa80fe8acb 0xda43e445558796) (w 0x1574347831c8ad3 0xaa17ac9b505ea 0xf34167456f8986 0x15a40b7806100be)) (q (w 0x70c08985551a42 0xda41e5800301fe 0x48458480bc859f 0xc07f81c3059e) (w 0x332a167c3690796 0x70c1fd82ad1b8a 0x2c0e682b2855b 0x4340e183fb055a))) (q (q (w 0xc07f82cf0192 0x398a086c3690796 0x4342b4816915ca 0x3fc0e182cf0216) (w 0x1592085c3cb0006 0xeec2b48161017a 0x222086c3690386 0x39820b4c11307e2)) (q (w 0x398c0b483fb0b92 0x42c086804f0386 0x13e1e5800301fe 0x482085c2c70c99) (w 0xda420c833b09b6 0x43465e8cb6821b 0x42c2e985dd0486 0xbc0e1836d058e)))) (q (q (q (w 0x18f45b7410b879a 0xf45b7410d8006 0xbd42b7403d8006 0x190c090844309e2) (w 0x1ab401e840d081e 0xb0400580c9021a 0xf2c69083c90596 0xf61b485690386)) (q (w 0x2f416080610221 0xbc085803d0226 0x3fc0e1804f079a 0xda41e580030202) (w 0x221c7448740807b 0x13e1e6803d01e6 0x4044728719196d 0xf2c1e6802f009e))) (q (q (w 0x20041b481130386 0x1a8c33584c4809f 0xda450d40618d3e 0x42e1608d32817b) (w 0x23644748b5b11ad 0xba401787d905da 0xaec6c381d4821b 0x11c43ef84150bfe)) (q (w 0x35aa088c3690c16 0x7f46d583cd0b32 0xfec1b88bfe8227 0x75444d83bb00ce) (w 0xda430584130226 0xda40068d3080cf 0xedc1e786148227 0xaec165802f0226)))))) (q (q (q (q (q (w 0x11d422b864b06a2 0x35040338b8b0bfe 0x2bf4088860b0826 0xda41e4860b081a) (w 0xb2c6a1802e80cf 0x34003864b0576 0xda43058b270016 0x1852085c0670216)) (q (w 0x9645c585ff08ea 0x182c1e7847d0c16 0x10a088c3b703fa 0x442086cc1d021a) (w 0xf24085864b0576 0x104c08641118c16 0x16dc3d085fc821b 0xd9c189816f021a))) (q (q (w 0x44e1db81fd0796 0x2401e80c90235 0x17fc2db8259021a 0x11c408983cf1ad6) (w 0x4442b5855b08f2 0x192c15d8c210c8a 0xf241e5810b03fa 0x42e30580671a16)) (q (w 0x2cac2e78b0b0529 0x104c033810b06be 0x42e1b4841880cf 0x291a086c3691455) (w 0xda459c411186d2 0x5a61b48b828227 0x2a006c3690019 0xda4003400b86d2)))) (q (q (q (w 0x7561b48850800f 0x39214ac3691741 0xda44f040e586d2 0xace1b48c06855b) (w 0x2c0a15dc3690f8d 0xda426542c186d2 0xb3e1b4889a858f 0x1f9a176c3691745)) (q (w 0xda445e42f586d2 0xd461b48c9e8627 0x15821f8c36915e9 0xda46c6441586d2) (w 0x110e1b488c08833 0x1efa23cc369144d 0xda46a5447d86d2 0xdde1b48376898b))) (q (q (w 0x2392265c3691a45 0xda4480455586d2 0x15961b48bd68ac3 0x33122b5c3690e51) (w 0xda4327456f86d2 0xfe61b483f88b4f 0x2c5a2e4c3690fc9 0xda415745f786d2)) (q (w 0x6e61b481b8855f 0x382043c369010d 0xda413e40e186d2 0xac61b482b084fb) (w 0x5921b4c30919a5 0x38c0eb416581b2 0x123c08441d78322 0x2ab2247c469020e))))) (q (q (q (q (w 0x17f60178c7f0c5e 0x1fc2302c6291241 0x5040b9461580e2 0x2cdc273462181ca) (w 0x38c1fe87750e0e 0x1856680861489cf 0x48c1f884ab0a51 0x139c32d89251246)) (q (w 0x241c40983a90e3e 0x74c0e782151266 0x192c3268d950316 0x1fc415e8e710b1e) (w 0x100430a883700e2 0x1cf20e9c605125a 0xe646588537048e 0x33c483810b124a))) (q (q (w 0x165452583cd0672 0xce61e988ed0802 0x29021d4c3cd120d 0x241c1cc88cb0096) (w 0x1edc3a586e5079a 0x100c19c82d90cb2 0xa0c18f84011252 0x74c49383d311da)) (q (w 0x365219cc605125a 0x139e1a583ed0536 0x36541498ad714c1 0x24c42738743153a) (w 0x18241e689070a9e 0xf4c47683391266 0x181449684010806 0xce60cf83a88527)))) (q (q (q (w 0x23b4200840315ad 0x2f8c59589308753 0x3841e68933120e 0x23b44f289250752) (w 0x1ec43f882bd07a6 0x1dbc038874b0e0e 0x248c07183fd0eea 0x74c49383390526)) (q (w 0x74e4908605125a 0xe02149c07d1241 0x137433f4339851a 0x292c2be8d290216) (w 0xa4c45943a98b2a 0x18c449041d383a6 0x216c1ed88b30527 0x18b449041d383a6))) (q (q (w 0x24820e9c1d31256 0x74e0e9892f0c46 0x74e0e983d711a1 0x10bc56884c51b29) (w 0xcfa1fec595169a 0xcfe0fe82e319a6 0x14a2200c5310afd 0x22ca201c4530226)) (q (w 0x11720e9c29303a6 0xe242fc82939962 0x19843338c91061e 0x1400189d1046e) (w 0xc3e40e821b0b2a 0x20b21c4c59519f9 0x19a43188a7d078a 0xfd416686630392)))))))) (q (q (q (q (q (q (q (w 0x192c3c9826f0316 0xab4658858d042a 0x12fc0158c870216 0x8dc2e3830f0712) (w 0xc002859513a2 0x207410d8219005e 0x19f45de810a859b 0xb345e785d516be)) (q (w 0x86c4e882370b2a 0x2fec26542cd903a 0xac64385fb055a 0x81c1878389097e) (w 0xc002821b059a 0x20744e882370b2a 0xab601585868007 0x246488389097d))) (q (q (w 0xa5c61f8cb108ba 0x165464b881d07a6 0x199a001c2ad0006 0xab640e8595066e) (w 0x20742ca83371509 0x8d425f42cd8006 0xc40e82ad059a 0x11745b842358012)) (q (w 0x16542f2840d07a2 0xc10b89d1046e 0x161a10bc235103a 0x2d7c19b86670582) (w 0x8de11b85950baa 0xcdc1fe833f186d 0x165411b8217067a 0x8d400189d1103a)))) (q (q (q (w 0xc1498c3e8007 0x5a2001c595046a 0xcc42d586ad0c22 0x42c0bf8a610426) (w 0x161a10bc5951962 0x1ea40b442358d7a 0x12fc10b8c91046a 0x11743eb80091b4e)) (q (w 0x298408584410846 0xc2ca8cb1187e 0x1f5a10bc59519fa 0x161c52b86bd0056) (w 0xe1c2c342358b2a 0x1cba11ac235046f 0xa4e2ca81f905c6 0xa4c2fc821305dd))) (q (q (w 0x42a109c59519b2 0xa4e1c4823714ba 0x369c1e8800904b1 0x8c414885ab0e5e) (w 0x108c5ec864d0fae 0x1654206817f0882 0x9cc2fa82350006 0xa4c1c48217046e)) (q (w 0x85e2ea879c8007 0x612118c02b04a5 0x19bc2cd4235978a 0x42a11bc6a30d42) (w 0x17442e142598d16 0x10a41f18c310226 0x12e427a411396ee 0xa46255810a84e7))))) (q (q (q (q (w 0x53e2958c63029d 0x792149c9ed0215 0xa4427a42ad8976 0x354402282f88583) (w 0x1c1c39987d5065a 0x65442c42cd83a6 0x6b60d688110fde 0xbe63a98b291331)) (q (w 0xc3e0d989c70929 0x74c29a85331695 0xcde2ca8c368663 0x6544bf8d011009) (w 0x6564398def0332 0x42a19ec6311291 0xf8c156433f8f4e 0x183c5a9845709ea))) (q (q (w 0x165451c833f1962 0x12ec6738168855b 0x23fa1c3c5950012 0x246447189ab17c6) (w 0x1ef41094389935a 0x7e465943c585de 0x11cc12a83c5186e 0x12b419f840d1962)) (q (w 0xe1c71185951922 0x12b427a43c587c6 0x37441e2433f867e 0x16543058e2308e6) (w 0xf161f18387067e 0x2c1098ddb0d7d 0x84e0178595186e 0x2dcc0bb83c7053d)))) (q (q (q (w 0x198c33483850636 0xf64508821305c6 0xbc30583c50796 0x95c5a9805115e6) (w 0x15402c825504a2 0x104c1f1838703ca 0xc2ca833f1962 0x115c29687f880a3)) (q (w 0xab40288595067e 0x8740fb8ad480a3 0x199c66c82e7052e 0x12ec5aa82eb19e2) (w 0x32c41f1805103ca 0x1462b98595067e 0x302a02ac2831375 0x19d42354059836a))) (q (q (w 0x160c4f1843509f6 0x1c0437f8a4d0f0e 0xcea0bbc1d30a6e 0x231420781b58956) (w 0x8762dc8bfa8427 0x9462e48683163d 0xa7e16886690cc5 0x254a140c3c30501)) (q (w 0x151c0c042ad99f2 0x16145dc8a548303 0x87610e856485c7 0x2ec214ec29d1231) (w 0xf544a842eb9956 0x10a440e433b805e 0x46a014c3e30052 0x3140e28e77047e)))))) (q (q (q (q (q (w 0x9b42278d70847f 0x27c00b84670092 0x2fe428e815b0d76 0x287c37d8a4d030a) (w 0x14f43a187450dfe 0x3804471409f83a6 0x359432d415b92a2 0x9b643683cd1232)) (q (w 0x1b8c3ea84f512ad 0x246466389f70e76 0x2dc0578123079a 0x504423814710da) (w 0x238c0a588ff05b2 0x25e45b487fe828f 0x21b46f88193031e 0xf3448c414b908e))) (q (q (w 0x2664617861e831f 0xccc1eb8146867f 0x154c4bc4147867e 0xcfe436814b0332) (w 0x199426e83511331 0x14a458c85730162 0x250a1a8c4bd028e 0x68443643859772)) (q (w 0x14c46ef8581070a 0x255c25e81470a52 0x250a1c2c8e306a2 0x1f0c35543c58906) (w 0xc0448c837113ba 0x262444e88471986 0x74c4bc88ff0a62 0xdc446589188603)))) (q (q (q (w 0xe409083f58682 0x39406281c1135a 0x1bfc3a183011c5a 0x51c58c88ff0a52) (w 0x1d2c1fa4301897a 0x1e444d680390242 0x38b407280c50382 0x1f541e28cc30b06)) (q (w 0x21b447f85310602 0x14a41a8895712f2 0x250a180c4bd028e 0xc041e2c7ff00e2) (w 0x25e41c281a110da 0x2e4c332430191c6 0x1f8c38082d1149a 0xe161cf80e3166e))) (q (q (w 0xb9c1e781bb06e9 0xdd633286ab1622 0x1d2c1e783db0539 0xdd433486b90fba) (w 0xe7c1c2886d037a 0x154c6b08847135a 0x51c29485310602 0xd444ab88ff097a)) (q (w 0xe452741bd91c6 0x6740cf87ff1232 0x154c4118979018a 0x21b40a5833f01ca) (w 0x14a40de818b0342 0x19920dec4bd028e 0xd8409080b10efe 0x71e01c80c5038e))))) (q (q (q (q (w 0x13ac35185b5034d 0x1db452689c902ca 0x2ee433886730e66 0x1e443c387890f16) (w 0xcfc1a788491236 0x38c2988989113a 0xf120b2c1d310da 0x26b40b28823038e)) (q (w 0x14a4716855701ca 0x26ac47f84bd028e 0x384c4bc895710da 0x275c424416586a2) (w 0x594423814b166e 0x51c294853112f2 0x38c4d588ff097a 0x5961a8895710da))) (q (q (w 0x211c0a583851359 0x23fc29885531ac2 0x38b44d641a790da 0x67c1f28d650732) (w 0x69c4bc81651232 0x51c294853110da 0xd444ab88ff097a 0x238c0de81a11356)) (q (w 0x172c1eb8b1c82cb 0xf4c19d416582ca 0x208a0b2c165034f 0x25e40cf8957165a) (w 0x211c0a587e2837b 0x18c43cd41c790da 0x3540cb8b8c853b 0x330c13643018692)))) (q (q (q (w 0xcfe07584f48677 0x38021a8ca831285 0xd444364375929a 0x3be0dc80ee86a3) (w 0x9ec0778c2d0a55 0x7142a9817302e2 0x74448c40ef818a 0x154439b858d13ee)) (q (w 0x71c59b89ad0e02 0x52e43688470296 0x52c2a9871301dd 0x3be0d388ff028e) (w 0x250c5b381c91c11 0x1f4136802e8297 0x3bc411814b1986 0xd4447182d901c6))) (q (q (w 0x5940d388ff1286 0xb8a077c95710da 0xf2c471814b8906 0x6f432b81991232) (w 0x255c43689431046 0x12cc08541b992f2 0x6f607285291bb2 0xc542ae8adb1905)) (q (w 0x17543568b0b0d4e 0x5940a381bd081e 0x27da0e2c9990c3e 0x7120e8cd8b144a) (w 0x744423899917de 0x25e470983cd1232 0x5940d388ff05b2 0x2534017895701c6))))))) (q (q (q (q (q (q (w 0x52e0cf814a82cb 0x7161b683671905 0x250c0b2814b031d 0x6e44bc895710da) (w 0x3be4a6802f01de 0x126424084010a51 0x56a0a5c4e909d6 0xb7407240ef81de)) (q (w 0x3e441188e30676 0xbc29484f5067e 0x3bc25c8999129a 0x3be0d381470012) (w 0x3ba07cc2b50f9d 0x3dc02840ef8342 0x2664001861e828f 0xf120b2c0ef02b7))) (q (q (w 0x63e0d0886d1b7a 0x1ffc0d0806f10d9 0x72436287fe80df 0x1be680806e834f) (w 0x2f4a136c3cd0665 0x69c13dc8ff16a2 0x208c0e589190692 0x63c1b7858f0316)) (q (w 0x21b40b2806f11c6 0x2b8a037c0ef0342 0xf4c47f83cd036e 0x684436806f13be) (w 0x614380873701de 0x21b4077806f13be 0x1be73383330342 0x21b40378b6906dd)))) (q (q (q (w 0x21b44a18e090342 0xdd4471406f8342 0x8d2037c16500de 0x24644718bcd01c6) (w 0x63e0d0835082cb 0x14c429b82531359 0x1dec36c41a792d2 0x282417d82230932)) (q (w 0x96c16883e907da 0x320c6a8865d1232 0x2774451834106e2 0x38c4c4889d1642) (w 0x1bfc3a187030dc2 0x7b40bb42538faa 0x17a43d287bb0c0e 0x2cf423183070eaa))) (q (q (w 0x13fc27d8253135a 0x69c2c084050cae 0x1bfc5318a4d0f0e 0x25a44c487d50e02) (w 0x1a644ab80e312f2 0xdc641417783a6 0x3141b881211b56 0x1ffc42383711b8a)) (q (w 0x6740c989191046 0x5dc0c5819f0332 0x1bc4bc80ef012a 0x684436818f11c6) (w 0x31401b812082ef 0xefc4ec41a78386 0x16044f18531135a 0x6743ea86ff0f0e))))) (q (q (q (q (w 0x94e45b88470ffe 0x1a146af80af0235 0x320c173831d0d06 0x31412981a70ade) (w 0x384c45b88470386 0x25a4037897902ee 0x255c0c788e301de 0x9da0d3c1a110da)) (q (w 0xeec08d83fb015e 0x211c0e180c5034e 0x25e40bb8e13116e 0x238c077896900de) (w 0x6844368957031e 0x278c17e8330815f 0x27243c386a10b02 0x197438186ff0862))) (q (q (w 0x38c3ea8a3f166a 0x13741598696834f 0x2dc04986650072 0x18c0bc816f016a) (w 0x69c0ce87ff057e 0xdb41b381c50ade 0x26240e180af0682 0x22dc42380c51356)) (q (w 0x1bc4bc81771c26 0x63c47180ef12d2 0x2be0d0886d12ae 0x24645e6819f034d) (w 0x2d64d588e31312 0x208c0cc834f034d 0x26ac70980b5015e 0x25a44c4895702ee)))) (q (q (q (w 0x25e40d0886d01de 0x2be0c788e300de 0x278c17e84370661 0x1e1c35086a30b02) (w 0x2d2438186ff1392 0x13d205ac185166a 0x26ac05a84bb01a2 0x3bc4b4806f12f2)) (q (w 0x238c0d0886d1312 0x208a0bbc0af031e 0x5dc1a781a7867e 0x26ac05784bb11c6) (w 0x12ec19f4177831e 0x66441180af038b 0x1bc4bc81a110da 0xcfc4e1417782ee))) (q (q (w 0x2bc25d806f02ee 0x298c231851c82ef 0x2a042028701094e 0x142c2878537030a) (w 0x282441189ad0332 0x13d406880b101d6 0x21b44b48989012a 0x139403789790342)) (q (w 0x5dc07780af0976 0xefc32d8918812b 0x14c44d6805d0722 0x211c3c3858113c6) (w 0x3540c287990dfe 0x5dc04a81a70332 0x63c47180af0976 0x68443680ef12d2)))))) (q (q (q (q (q (w 0x13f202ec06f12f2 0x74c36a406f83a6 0x60e98000812b 0x1b6a057c1d3089d) (w 0x74c3a640b183a6 0x63e0e9840a82ef 0x29420d3c1d30ea9 0x74c3ac425383a6)) (q (w 0xad60e986ce84ef 0x2f2216ec1d30da5 0x74c62242e383a6 0xbee0e98bdc85cf) (w 0x35d2183c1d31ae5 0x74c04b431d83a6 0xaae0e982aa812f 0x27e20edc1d303b5))) (q (q (w 0x74c050433183a6 0xcce0e984c88143 0x2c1a114c1d30451 0x74c375433b83a6) (w 0xe160e98c1686a3 0x28121cfc1d31585 0x74c24743c583a6 0xfd60bd899a83a7)) (q (w 0x28520abc15712f5 0x2401e43fd82f6 0x6961fa81a4807b 0x268a1fac5791015) (w 0x1bc429244018326 0x2cbc5a0811a880b 0x2f8c4d2440b89b6 0x269c470891711fa)))) (q (q (q (w 0x10d616d832c885f 0x1612220c0770161 0x12dc294444f8906 0x119e15a825288af) (w 0xb6e194866d05b6 0x23a235c2cb18dd 0x201403284738316 0x22ec439897f033a)) (q (w 0xae426389ac8903 0x67c240891f0596 0x399c4bf819d100a 0x1094514448190e6) (w 0x2b606580ad0216 0x42c01388771451 0x13d405683610232 0x12040c588bb09ee))) (q (q (w 0x34044bf40ad9a9a 0x2b448f845b033e 0x2b60ca882910e6 0x67448f8d4d12fd) (w 0x20a405688050336 0x2faa056c873032a 0xac459541958696 0x116e66488b08337)) (q (w 0x1206544862d1981 0x123e7228b5d1bf9 0x2fdc72284811915 0x123e2478bf6892b) (w 0x65c4bc8dbd1045 0x21b466386fd033e 0xc43af44a79232 0x70408d811f018a))))) (q (q (q (q (w 0x20e04183ea895b 0x24646b28cc3198e 0x35413d44b391fe 0x11c26044bb8692) (w 0x121c5fa851e898f 0x25a44a1818501a2 0x1b8c3ea8303174e 0x2d4447f8ae30e76)) (q (w 0x1b425687fe8993 0x61406881db0082 0x18bc2634041913a 0xe0403f89890bce) (w 0x10438087370f62 0xd041a3834b0dae 0x2d4416c889d1312 0xe541c984bb1046))) (q (q (w 0x13241cc83df1aca 0x1602020c8ff0bce 0x1db43c684e9189e 0xcca1c0c7430e92) (w 0x161421c80130a6a 0x1e3408481070b02 0x2d2402287310dea 0x11606a81990652)) (q (w 0x1614009813503a5 0x1e3408481850b02 0x3540cc86f50dc6 0x14d43288b3e8027) (w 0xad40c782e1026a 0x30c37686ef0e4a 0x10f400a809b09aa 0xbf40cc8109020e)))) (q (q (q (w 0x10dc16d80a0802b 0x161409a80190a6a 0x1bfc3c881850b02 0xbf400a86f30dee) (w 0x1cc455a86a30656 0x35402280130f96 0x3122009c5110332 0x56081857907b6)) (q (w 0x5400cc3cf15f5 0x540d88a7d0332 0x1162d28886802b 0x1fca00cc3cd0031) (w 0xbc3188019033a 0xa2c017409b879a 0xf6c4f840a186f6 0x333424f89be8187))) (q (q (w 0x1fca081c5910b2a 0x26c061802f0c62 0x2f1c4f840c38af2 0x15e404d80c30366) (w 0x18c402c88388187 0x3a607483db005e 0x2ed2083cc77110d 0x22d44a38d371556)) (q (w 0x365c3748d668213 0x14c41c886c10212 0x42425083228213 0x3c422188ef1292) (w 0x5bc0b883d501a2 0x4f402f8ac5112e 0xbc06986311072 0x41c0c583db07b2))))))))) (q (q (q (q (q (q (q (q (w 0x1a074cd9901d2 0xc416482c30fd2 0x3a407680310122 0x546cc8bc70356) (w 0x3a60c580c30af2 0x682076c5951921 0x126c43640e981d2 0x38c24481028213)) (q (w 0x38c402f808e82e3 0x42415e8ba50316 0x18c401780c30c46 0x24f407485791a76) (w 0x188c0178109057a 0x30c0c58d3b0c62 0x3a42bc80151b32 0x23ac0cf88568357))) (q (q (w 0x21cc0cf891e8363 0x18c1e181788367 0x24f402f8e3082f3 0x2e94712818b011e) (w 0x27c20e9c57913e2 0x62c712857902c6 0x9544aa4163856e 0xad64f488e284ab)) (q (w 0xe6409b846d1211 0xb2606a8b488587 0x2f946fe862d1c0d 0x14dc1c18be485b7) (w 0xd3c16442e1996a 0x27f41d942fd85b2 0x76c1cf433395c6 0x1e3403b8b4f069f)))) (q (q (q (w 0xe0e29b88a91326 0x12424e850d08cd 0x2acc2c0858308c6 0x14e45d3878d172e) (w 0xf0e3c6842c8093 0x1f2c1f6859b0d3d 0x24121ecc3c30e92 0x10b6298853717f6)) (q (w 0x10e61e082b30401 0x39a21ec71104a5 0x1dc4e2807b05ba 0x3cc01887e881cf) (w 0x74e15e81d285bb 0x110e00a8e551029 0xc2618a83090cc9 0xba0dfc1bf1035))) (q (q (w 0x37146f943158df2 0x110c4ca446387f6 0x119e01e8c8c8887 0x2072221cd010885) (w 0x1276028849b89de 0x692250c5950e5d 0xf3c0c584430b1e 0x34fc6858b3a834b)) (q (w 0x211a0d2c3cf034a 0x18944a84443994a 0x3cc01e81f0895b 0x7c46f3811683e3) (w 0x73401b836d0a5e 0x45e0c581a5058a 0x544048c1150121 0x5e400641f187f6))))) (q (q (q (q (w 0xfec1b381f1018a 0xeec4554179877e 0x2a40f8436d876e 0xd9c45580a980c6) (w 0x45c0bc836d07f6 0x223a0bcc18b034a 0x37241fd83670152 0xfdc1dd80a8898f)) (q (w 0x131c29b846306ce 0x62c0d28e6702f2 0x2dc2054c531022e 0x1d7c3c2804f0a46) (w 0xf3401786250c56 0x6941b389910aaa 0x7ca0bcc1430282 0x50c0bc8463989a))) (q (q (w 0xfec05481170282 0x33a20bcc1a50316 0x6941fd81790122 0x308a048c5310316) (w 0xd342f5863704c6 0x1a8434e86b7068a 0x1b943e087d306f6 0x1ddc36887b7153a)) (q (w 0x1a5435582d91a32 0x29bc5f841798932 0x1d5a1a2c3cd1192 0x19542e385af0b82) (w 0xd1468c87770d3a 0x2b8c39c89c90f66 0xfbc0bc85290246 0x33c16c81d90af6)))) (q (q (q (w 0x1c26583f70a86 0x15bc1b6899110fe 0xefc1db83bb0ad2 0x14c405480910722) (w 0x399c0d283cb01a6 0xf340504091822e 0x5f439986e5065a 0x2865da84090fba)) (q (w 0x1e14711856b0425 0xdc401786ab0c56 0x3462054c007079a 0x33c16c80a90142) (w 0x15bc1b6899110fe 0xedc1dd88530ad2 0x34c0d28391077e 0x24604881170796))) (q (q (w 0xf3401786311a79 0x2441fd8367022e 0x1d3a050c1a50316 0x28403184630286) (w 0x62c04883fb034a 0x31468186208143 0x69404880a101d6 0x2dc27a40918316)) (q (w 0x31400680631c56 0x194046400d81d6 0x13dc1b084d70216 0x24a046c15109ea) (w 0x23408a81f102d6 0x2361fd8367001a 0x13c0f98b911905 0x3404680f3007a)))))) (q (q (q (q (q (w 0x62c0d283fb06ce 0x221a006c091022e 0x1c1e6802f00fa 0xeec42985690ade) (w 0xf2408b800d076e 0x13e0798b58801b 0x23606480eb0235 0x2340fa803d0235)) (q (w 0x13e1b380c9009e 0x69402786251111 0x3415c802f0316 0x13e24c8666801b) (w 0x108c07581110609 0x23625b89b50ae6 0xbc3188d6f0629 0x36733800d079a))) (q (q (w 0x2460ac81e10ca9 0x2b72049c0f319b9 0x341e6802f0136 0x108c085400d9cce) (w 0x361e7800c8143 0x2a607d83e31cd5 0x42c0038425154d 0x27c207dc06500c6)) (q (w 0x62c42f81158b1e 0x105208bc0a9001a 0x16f40d685890066 0x2a4006818b022e) (w 0x62c2c785bc8067 0x566054800d022f 0x162420a816b0125 0x46406580fa8127)))) (q (q (q (w 0x27c401882dd023e 0xcc0ac80f30126 0xce054800d0316 0x62c019858f10c9) (w 0x25d2019c0a9001a 0x6c447a40939c5e 0x12e40a085268153 0x3ec67a843281f7)) (q (w 0x46600688650066 0x25e42e88423088d 0x16f401c86231bf6 0x5660068d3b13e2) (w 0x18c408481d3005d 0x34ec4f881590c46 0x219408c80e5001a 0xd840724159801a))) (q (q (w 0x4640ac80eb018a 0x344f888650b7a 0x50403580ac8233 0x16f400480eb0972) (w 0x25fa035c00d10ca 0xd419240ad8366 0x3d4069807d05b2 0xbc08f824901a2)) (q (w 0xe404482af0472 0x108408583910016 0x32c69d8b051d0e 0x11540ba84570192) (w 0x17c029814308b2 0x1ac05684330aba 0x21942de80330316 0x46400680a913e2))))) (q (q (q (q (w 0x2eec5a3810a806b 0x16f40c5805f08aa 0x14e00689f110ca 0x1ae07280391ced) (w 0x1ac0b9830b14fd 0x10cc06284b90176 0x16f4019818b00a6 0x1ac400689f110ca)) (q (w 0x50c0a0843280a7 0x219408c803500a6 0x2df201ac033001a 0x1ae01a80538aa6) (w 0x2261de8b69118d 0xd601a806b001a 0x1212035c0f704e5 0x5437c40bb8316))) (q (q (w 0xbc07bcd9901eb 0x399c00680bb07b6 0xc6455e40bb806a 0x399c05d8149027e) (w 0xcc006803500d6 0xbc006805a806b 0x164449405b87b6 0x3c41fa893480d7)) (q (w 0x18c444340bb801a 0xf6c0178bb3095e 0x16444141198066 0x3405d811907ea) (w 0x4660ff805b0066 0x2b1407880151b31 0x7fc02d800d0232 0x23c11d803e802b)))) (q (q (q (w 0x4f4066403f8116 0x31c10f803e8117 0x3c405d805f0116 0x41a01fc0330316) (w 0xfc562803300b2 0x5602d8035002a 0x540198ac500d5 0x3c407b401580b6)) (q (w 0x341ed802f002a 0xcc6058892802b 0x340d780f11932 0x302c6d240358316) (w 0xcc0c58c99006a 0x5400681af01e2 0x135c085401580b6 0x567338014806b))) (q (q (w 0x25e201fc3d71531 0x246202cc6230212 0x6ac73a405b8c46 0xbc1eb80d280d7) (w 0x24e31680928117 0x2dc5b140bb9a76 0x31443b84f50216 0x63404740cd81d6)) (q (w 0x46c05b816f0622 0x314075818b09ea 0xacc0858065001a 0x62c1b080cd10ee) (w 0x39da032c0c501d6 0x27c411f84f70ec2 0xcc006818b00ca 0x3464e80eb002a))))))) (q (q (q (q (q (q (w 0x30f40174065802a 0x23c15e8a98816f 0x10cc02f8d3b0316 0x27c4432803300ca) (w 0x16400680151cce 0x3400a8e671a76 0x16615e802e8067 0x3400a8033022d)) (q (w 0x5414e8d3a802b 0x541ea8e67001a 0x15e474a8e86801b 0x261c1628166802b) (w 0xdc00a83bb076e 0x541db83bb130e 0xae41658a8c8067 0x261c1b3806587f6))) (q (q (w 0xcc0e6818b00c6 0x62c0324063802a 0x11ca032c0150066 0xd9c4c382bf00c6) (w 0x5401981cd00ca 0x20840cc8cd68067 0x335a019c0150066 0x5401987fd033a)) (q (w 0xcc1e78dd28067 0x10c42c24033802a 0x150c18e833b09d6 0x38c0a98da080c7) (w 0x1b241c883b280cb 0x27543c886690e96 0x2f544d3408f8b0a 0xc1a078c6690cd6)))) (q (q (q (w 0x7bc1d58b790926 0x99416a82870446 0x1ccc2af83290656 0x1a844ea87cd0e96) (w 0x226447e80f11462 0x1a64298831f130a 0x2d9448b80331396 0x2cc42af40f1908a)) (q (w 0x54c07bc7430f82 0x268434c831f1a6e 0x2d9448b80331396 0x2d9401980f6820f) (w 0x28d419540f78d32 0x45e18f80f702a6 0x16c40d3879f0b99 0x27243518437044a))) (q (q (w 0xcac08b83ed0e8e 0x269c04780f702a6 0x3c45ba85410a8a 0xc7c4c2810711fa) (w 0xcc4e589a10a62 0xba047cb65122e 0x3c611082b70b26 0x329c11285b10b99)) (q (w 0x3c44c38a8f11fa 0x69c097879f0c9a 0x171c21b8469134e 0x19b42c286690cd6) (w 0x27243c686a10d46 0x1d0c3a3874902a6 0x272c4d08531130a 0x3c65b289170066))))) (q (q (q (q (w 0x3da083c15301ed 0x7ec33485b30f5e 0x88c36b87150d92 0x226416c8ca7050e) (w 0x272c4d08107130a 0xc7c5b289170066 0x35443540f785ee 0x47401783db1042)) (q (w 0x19342e884451a8a 0x2a3c4b282010636 0x272c4d080f711fa 0x3445b289170066) (w 0x373c55440f78536 0x29e421781451736 0x14c40fe80f719ca 0xe4404789cb1342))) (q (q (w 0x157c48b83b304ca 0xcc34c831f01e2 0xb441c740f796ca 0x2e6c31780910b52) (w 0xf4c3e0802f153a 0x19ac1d181450d42 0x269c6728a79085e 0x261444c8987025e)) (q (w 0x157c1d982650722 0x2684083869901e2 0x2d9448b80331396 0x34b2048c0f7063e) (w 0x339453c842f0bc6 0x14c45b289170066 0x1b24270811c81ef 0x35441080f705ea)))) (q (q (q (w 0x351401783db10d6 0xec42ee82430482 0xa6c06885310c9a 0xe4434c831f0abe) (w 0x2d9448b80330766 0x23c4e589a10122 0x2d9448b803301e2 0x24631682ac811f)) (q (w 0xba078c5d50221 0x26448740f78422 0x41e2ca821c8133 0x45e2988c0f030d) (w 0x1c0c05a89c915d1 0x287208cc9c5026e 0x2ee4227411d840a 0x1dc40ca84e8823f))) (q (q (w 0x29f209ec9c90dc2 0x8a209fc02f15b2 0x1bdc1a48b1b026a 0x21f447b874b0e0e) (w 0x28f43ba88cd11d6 0x8a209ac0d71802 0x4cc37a86e30e86 0x34dc5a4873102a6)) (q (w 0x235c479834905b2 0x4d44468961121a 0x2dec6f140d781ae 0x15ac3118c82826b) (w 0x127c47941439a7a 0x51632a865305b2 0x12a0acc9cf12bd 0x59e69b804b87c2)))))) (q (q (q (q (q (w 0x5ae70a811f11dd 0xfb4437808506a1 0x1e2c00d81310266 0x4f43e88b490e8e) (w 0x47c4428947116a 0x6e16c804301c6 0x2165dc848310dd 0x20c3a1806505cd)) (q (w 0xe6416c8bbf1482 0x49e0938a8080cb 0x1ccc37281671481 0x2fec667413d8e96) (w 0x5be0718a2082cf 0x23820bac0e31479 0x34344d880e30c4e 0x235c39f883082f3))) (q (q (w 0x38c093417d80e6 0x49e473884b1a4a 0x2e9c0be848907e5 0x19ac32987b50ee6) (w 0x20c20bec49f024e 0x14f46f5806f02ea 0x32fc543418d8a76 0x16741018795031a)) (q (w 0x49c0be83fd078e 0x1cc4184127893e 0x5f61cc8b330666 0x6361cc82f30e01) (w 0x161421880210145 0x1e342758cbb0656 0x19e42a1813302a6 0xf9411a87430e92)))) (q (q (q (w 0x861a5839917c6 0x192a0cac40d0855 0x8b40724199857a 0x24ec4428020833b) (w 0x30d473980e3023e 0x1b341ae8e75074a 0x38c06e88d2834b 0x86280802081bb)) (q (w 0xb1a060c0c103f5 0x2b844c841ad8c12 0xe6457141af94be 0x6c648e88e71366) (w 0x385a0d9c22f06dd 0x152c18141cd9a02 0x8bc40c41d393ca 0x24340bd80fd032e))) (q (q (w 0x25f41ce846c81fb 0x2afc672846c83b3 0x1d2421683c283c3 0x4bc65c84e710fe) (w 0x18a447e8631005e 0xe9c28683d883df 0x14dc55189d30746 0x2d140f789050cd6)) (q (w 0x21f44758903119a 0x7be31a85ad11ea 0x32e40978cfb1a31 0x25f41d288e708da) (w 0x20c20f8c631005e 0x2fec0d78c75025e 0x182423685310a72 0x20fc60f8438835f))))) (q (q (q (q (w 0x5c41cb89910606 0x6bc46c8333025e 0x18c4017821d1972 0x1dc0ed4171826e) (w 0x2d24047850d073e 0x30d423682d90696 0x5c455f8899130a 0x2b82047c1370c52)) (q (w 0x182465c8cd10a62 0x243c73a812f08da 0xbc0f8808f119e 0xfc0f781370c62) (w 0x329c11180c0811f 0xe0c3a4873107da 0xccc5a483950726 0x264c47482d90696))) (q (q (w 0x18c423685371152 0xe6419940c1826e 0x3044bf88d902e3 0x14dc23640c1826e) (w 0x76e487891f035f 0x4dc04781d90182 0x23e2d6803f03de 0x34c34d84870a3d)) (q (w 0x5b424f813707ae 0x23c006861b0152 0x23e318802f02f6 0x4bc4c8847917f5) (w 0x36b2060c21d1972 0x24140e688331bd6 0x240c47e88cd0182 0x18c4017862911d6)))) (q (q (q (w 0x239a0e6c03f011e 0x33aa0f7c3a50182 0x312c57f82711a0e 0x1cc23c8bfb0d96) (w 0x182410e8cb90182 0x162c11788208183 0x30461a8abb05fa 0x18c4017862903de)) (q (w 0x8bc6928c048183 0xc0439d8827174e 0x247447389b30362 0x1c1c07341ef826e) (w 0x5f468884a30fba 0x21e44748831024e 0x18a41ab834b00e6 0x27c41840e7826e))) (q (q (w 0xccc1f4887911d2 0x2d22093c137078e 0x49c03982d90366 0x4dc314863501ce) (w 0x8bc41a407383de 0x247c17e83b51022 0x3040f78073119e 0x16b401f81cd026e)) (q (w 0xfe0478e67011e 0x1ce47a816b0605 0x1fb402b805f112d 0xa407580711b8e) (w 0x203c039802b00a2 0x100409183fd0026 0x41c482853708da 0x240c47e88cd168a)))))))) (q (q (q (q (q (q (w 0x18a447a88f710fa 0x4e318803f1c02 0x15e4c383ad0761 0x26a455f846d022e) (w 0xfc0178629020e 0x17e00981370c62 0x23e46c81af11d1 0x814028849b1ad1)) (q (w 0x165405a8a3b12ba 0xc0a05ac99312fe 0x30606880e300a2 0x4dc06083170169) (w 0x18a40f040b58696 0x39c05a81da81cf 0x4dc02f81d9011e 0x18c401f8e010026))) (q (q (w 0x1d0c37f81d28027 0x303c02b405f9562 0x4bc02f88450ace 0x8bc42240579ce6) (w 0xe6418b836f013e 0x4dc02b8c39085e 0x39cc44c8c351576 0x380400980031cea)) (q (w 0x18c401786290c6a 0x163c4bb4013807e 0x560c58107002a 0x31ac26580b30fd1) (w 0x5fc01c8169097e 0x1654679840f0ba2 0xc4059810080af 0x3241b481210236)))) (q (q (q (w 0x2e142e9841904a2 0x3a1c2ca8cf300ae 0x3274006818b0b7a 0x23e41eb80150b1e) (w 0x5ec01f80130316 0x4e318802f0c52 0x81441e82eb0871 0x329c4fb80d11296)) (q (w 0x1d0c0a989db1a6e 0x4bc65c84e71322 0x235c1a582d9043a 0xb9c18e83c4802b) (w 0x10ec2668a4d02ae 0x2a8c3a280df0666 0x2e341cc875b1462 0x544b7866b17c6))) (q (q (w 0x22341eb88d70696 0x564b688f312c2 0xfe0bd80fd18e1 0xe1c102849b01d9) (w 0xc0c19580510052 0x3043a1802102a6 0xe6446b83b30696 0x41c4af896f07ae)) (q (w 0x25b401f80150006 0x2584479890d162a 0x18c40178013111a 0x5608685868027) (w 0x251c4698be31291 0x280a010c90911de 0x8746db847f0b6e 0x20e41c881ac807f))))) (q (q (q (q (w 0xa2414682ff1916 0x15e01789391212 0x15c280803f0605 0x5ec56588ef07ae) (w 0xfe0098939128e 0xfc02bcd631c01 0x358c23c8586807f 0xfe01f83d7005e)) (q (w 0xacc36484390d25 0x3440d68421184e 0x2d241c88c7b0606 0x22d416c83330cba) (w 0x23bc565894711a6 0x17e009817b1212 0x17a047c50102e9 0xccc469403f807e))) (q (q (w 0x252409f839907ae 0x24244778acb128e 0xfe009803f02f6 0x17e52f8c0f1321) (w 0x822012c4230049 0x20e45608ab10bde 0x34f205ac941030e 0x32660783ad0762)) (q (w 0x250463f8939016a 0x152c015812f020e 0x158414d8c1a816b 0x1d0c1c883ed05a6) (w 0x75c37f82351072 0x2d418189e501c6 0x358c70088d3116a 0x24244778acb020e)))) (q (q (q (w 0x2d601f801302f6 0x39e4848e991291 0x20e45f2822f1271 0x29344a085ed15da) (w 0x205406089db143e 0x196c18b87430e8a 0x39c46988b50042 0x23bc56589490732)) (q (w 0xfc009817b1212 0xfe0098937016a 0x209469d822f08c9 0x4c01f80b582f6) (w 0xfe54189388027 0x542073c01306e9 0x307c06684c309b6 0x1ffc075c1c109ea))) (q (q (w 0xc0c236853100e2 0x208c1c881b701a2 0x12ec199827b0cba 0x5ec4718bcd056a) (w 0x188c0098e47026e 0xc3c036834e80e3 0xacc07587f30552 0x252428680d1183e)) (q (w 0x20541c88c7b0606 0x107c0b889cb1692 0x22d416c82fd0666 0x24ec442894711a6) (w 0x4dc0bd80711286 0xa1400980e71b96 0x1b60098cb50026 0x250a038ca8311dd)))))) (q (q (q (q (w 0x3f654180eb98be 0x208c0db8d9b1359 0x238c25d833302e2 0x1b40738dcb026e) (w 0x4c72386230026 0x20546cd89488203 0xccc17e817118f6 0x4dc080894711a6)) (q (w 0x1b400980e71b96 0x129a036c013196a 0x39e036801302f6 0x34ea01fc19f007d) (w 0x39c036817b0c46 0x20945b48e7e8203 0x39c080817b0c46 0x1b60098a5b00da))) (q (q (w 0x28ec70982050939 0x187c06080ed0232 0x25e454188e3179a 0x26ac4b488ff1286) (w 0x1b40098b5100ba 0x176036801302b6 0x81440e40e78c46 0x1446b48a3b09de)) (q (w 0xc0c30f825f0182 0x24e446988b5083e 0x5ec0738acb128e 0x4c036805d18be) (w 0x176036801302b6 0x296a073c41f0605 0x34ea02ec01300ba 0x4c0bd8003133e)))) (q (w 0x67c30f805d00da 0x296a02ec01300ba 0x332a009c05d0026 0x160a02ec17b07ae) (w 0x2c02036c48b0a86 0x31e44c141018382 0x2b9c0888bfb0d96 0x1178c12))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,1058472921126355058),(3,98967590600839),(5,98967590600843),(6,1761313),(7,9335137991967364071457),(9,9150625511933514039327),(10,16980385992),(12,1581086),(13,22655661819732338073735397391267656818873543688223),(15,846849518089030855946956030024),(16,792357796619728951528634564640),(17,1121525515335147634),(18,1085494518219350198),(20,1058472920454586482),(21,121510666362994),(23,1425454),(25,128649974784033),(26,121510196510920),(29,8670956121169920614514),(30,869281600038428811),(31,1008906926207279135),(32,326710122738502948880034163708071736770591),(33,14362787926),(34,131951194357894),(36,39187862002565851698234421603996783075202728869894),(37,52174531574135881825906638357912756270),(38,19109802617489906538005272892369387551),(39,124256760250451),(40,1058472920454709362),(41,123709756252193),(42,16108011567),(43,1917111),(44,132503030603822),(45,131954280882240),(46,12282101791),(47,76473450443706896271777906),(48,7626810007714493832351594782195768),(49,67797768039999964398932169738355474454),(50,37361029557394780168056576227783341733437218488351),(51,8892389102153331114141),(52,1139532212364083233),(53,8523260533453126893601),(54,12987070831176561827872),(55,14942407690241203429452),(56,102266862780447),(57,614085967227491200551656620063),(63,4125806661722910743014263376384913609589063714),(65,284745856294081232413839851546),(66,299610809205206494857937551391),(67,58337017197027276717432967),(68,1013415479879106593),(69,3624255521),(70,5132021624218644024554702972854386),(71,2454456317570696583682623694700575),(72,8486511197880870182991),(73,8486511185786644848673),(74,1787947744971800582),(75,309515236545769524621889232925),(76,5030619481231008661753662960197696),(77,106112536551457),(79,436943330585811472800078864689718490275866),(80,1040449725651321031),(81,2028471242300489109506482273075206),(82,916177787583101432530488442964),(84,8265006138415519318049),(85,9187577554025263587538),(86,9298167925029865488417),(87,1823976541990764550),(88,1841990940500246534),(90,105558351028255),(91,475423383278327734429534240801),(92,13651694059682269716535),(93,1035951072483721249),(94,1085496717980836020),(95,1139544862318485692),(96,71032915135853724371771415),(97,9664471073),(99,139103053217825),(100,42041724006838206502151399992084807758),(102,544758604427789899019886682257),(103,8338914727845095194738),(105,12214255649),(107,36225357568351563639451569706118668313),(110,581898014015761143380039688215),(112,9335137998015349612658),(114,121510733349021),(115,529894556329375863839729836064),(116,8671010151721199214625),(117,16107626574),(118,71032915243979706371031154),(119,131956093378672),(120,9335174025712856965339),(122,123148456697881),(123,1121523314097201198),(124,284745856257174233466464870422),(125,8117553798961654112403),(126,16107626527),(128,1085462628489437329),(129,4766938253766190357717882698653718),(130,8892371075658583056529),(131,9335137998015349604466),(132,8855301933377975492641),(133,14228750536),(134,139103322218696),(135,9335169526510470668403),(136,139103053766856),(137,72846303995929545283813511),(138,864779099989737505),(139,76473450479741744027148335),(142,1058472913676066855),(143,29319698144468332349489183),(149,136905372827849),(151,139104395567159),(154,9187564043222757023858),(156,7932964726946336424000),(157,123709823656093),(158,589389831027239135962893374267281216110614),(159,76170370280931170084716575),(161,1121523312889266344),(162,916141522391061676920597569591),(163,8671010164365583343730),(165,7140254997666629847310661516386326),(166,986406528108871734),(167,66499000662538279307149450),(168,4462669911486872350414054800654482),(169,3383607),(170,1008911880117485601),(172,8265123232001669980187),(173,131956496613490),(174,7859141724053636825224),(175,131956831862838),(177,72844864969728566370246689),(178,41210936123061253803760776063729524762),(179,626470506329994801637519245342),(180,76171477279255118197964914),(182,9150593972440189042721),(183,93695994163116321102151711),(184,309521584070432314625576140826),(187,1787984033285242952),(188,8634112154476527411223),(191,127008761258150),(192,309521584070576445756839034909),(196,9335137989215363416119),(198,710615365687965782955581202463),(199,1805998431794724936),(202,117661503119494),(204,132506990272657),(205,136905372786863),(206,76171219020334487240925341),(208,1966239),(209,1139543211574140983),(210,2765610946135513833142482915157016336120078368),(211,1824012830304206920),(212,128658296979510),(213,8671010151720326799393),(214,9335137998015349358749),(216,6369300612286909530330409959120922),(218,1035948325248606408),(219,8855301932278463569979),(220,8855446079355464384624),(221,15100797081),(222,581898015048859899945064489075),(223,118207701319704),(226,118207768846450),(227,594258977182804472331392925718),(232,29318849468124207614500886),(234,9298280541963484373107),(235,26296534919090934823247901),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(249,95117554827398),(253,767611684168065468537604784168),(257,194620672491619),(259,9335174026812368273522),(261,126456051654710),(263,1053965470993203233),(266,8892398125847945208020),(267,75264155572101810371231896),(270,1139543212648317146),(276,29233222134314316329594321042099601097795785900042),(278,1135039612953878729),(279,15100780697),(280,1139547609553887346),(282,19647258430245742634549270),(283,511804786755282129721090455014657052999714),(286,139104396075177),(290,542278793642921171429886263318),(293,10994736874783114616842),(295,1085496717980688557),(296,9150643533480057020530),(297,1747451636638908488),(298,1062978719373975691),(300,1121531011081502901),(304,549957784193497929607120731413282958934050),(307,15101075601),(309,1414190210337841178),(310,1966273),(314,4192877687674215211631825992392432482469347382),(315,1837523629186318408),(316,136905372786861),(317,39881261899389527615064919489227513878),(318,9335174030111171895410),(319,767580859659285786415587442710),(320,76473265746556739791331473),(322,16107962464),(328,986406530055766216),(329,968390481808662663),(330,9335174027361318961352),(332,120960977133715),(335,124252666609715),(336,963853890725093465),(338,1139547609620979900),(341,1823983689890258962),(344,1121528813869998255),(345,139103053611165),(346,8855274924974552252467),(349,98968060395688),(352,986406529585971350),(353,3894532158230787802892022227140639),(356,16926990841650492131721241),(358,71946777681972486200700469567958466566),(359,98967590625448),(365,1135033564565086301),(367,11289920813158069854226),(368,1135039062123225181),(369,36272091640008665385730100),(370,102816485367922),(371,15089702383366206349318),(372,1117015867252736089),(373,1040449724912812182),(374,986399382491603098),(375,837769598330101906),(376,963870386419859479),(377,1032479775902164654429017956383),(380,16711991465),(381,33853944816845430664527916),(382,299616248301339463385859964953),(384,37783174906860529969782809),(385,14362820694),(386,66499000698567076326113426),(387,14942425704640249831496),(388,115461137539186),(390,2535600816705977789725482202652727),(393,1085466478256726161),(395,309512515282083774287235506198),(398,15053106169082507141192),(401,8671010163816297185394),(407,1008923974476439630),(408,15052993577442286829597),(409,299616248522722925113529073690),(410,9187564045425672831090),(411,76171477279255116050219122),(412,1414162721943183386),(413,15052993577442018517068),(414,16912449583),(415,118211594100883),(428,6752323570481717518472),(429,9187564043223428407410),(430,1117021365481447511),(431,139104932995265),(433,136905372393641),(439,1013393482733314071),(443,126458938450120),(448,794823699591872109683300106262),(450,1010265462141132823407404638240),(452,6490995069910590485377454237941792),(454,136905372827879),(464,1135043453391888462),(466,16644915320),(468,8892389116448727556210),(473,11806461178467179749408),(476,76171514199764864320847987),(482,517249969361716922252418954640481151582236),(483,1135012671697158205),(497,127008022642823),(499,11806479192865622130736),(504,123709890977992),(507,1008905284121591904),(508,8523409193480435769459),(510,981886983817388059),(511,9335137998014275797193),(513,581898317464849823625718743178),(514,623997044324473765218188083315),(515,139104932995150),(517,527426234951974958342899630214),(520,126458670014677),(523,1139531116678127770),(526,3579060206902842753046),(527,36574175444400187866800160),(528,15705333875),(537,67706930159792552986853409),(538,11437499269896189689875),(542,1472732059369308232),(543,46848273857044879218393120),(544,15089792455358753685510),(545,16107405340),(549,9335110967620351402099),(550,10670948406),(552,1032495794575179479080858001434),(555,990912328974418034),(557,105565398483008),(559,1053963273782313164),(560,9298240006267967611082),(563,7121249443657142165638),(565,1085496716571451537),(566,3579082731498452025370),(573,1072108970797933207916078432278),(574,1121528812528042168),(576,1035930179481075739),(583,623991300118846952941665255456),(584,128658297323616),(586,4665429634035850269335508341833760),(587,66497856869815823421882521),(592,71032952232041246404968562),(594,7505328435577908255056601729613842),(596,846853145309220564801958363154),(598,16107421743),(600,120410819158130),(601,4868253730072366973605221719531568),(602,117112149532786),(603,120410953375858),(606,120410684416114),(608,262473513392659557448776220682),(610,98967926169768),(612,4868318102952823195200553453092895),(613,98967590600871),(616,136904701452472),(617,9187564045425672822929),(623,8043492068447883051041),(627,792358098593123057195991621664),(633,9150296712870456139806),(636,1040449725516537879),(642,72844901912760708811284618),(643,7121289988699447361689),(650,995413179554685074),(652,1558366973212639306),(653,1932094823784398874),(679,1139547611097555175),(692,869298643206905995),(693,9187564043223227007144),(694,9335174030110500823154),(696,8892168412026620747834),(697,120410952876146),(698,1040455773166362759),(702,1085496717980950733),(714,129208120270962),(715,15705358563),(716,15436898419),(723,9187446934790850691186),(733,702640713217220636),(734,1008911880251703329),(741,1017933924591100018),(742,13282160193960348811304),(751,15436283928),(752,12953534522),(761,96768768655403),(763,1121528813869924466),(765,1139539913509404845),(766,95668115750942),(768,777502511240898437642916806682),(777,1058458625931321514),(780,123709823328401),(781,14362001441),(782,1135039063399170220),(783,1966314),(793,14905473672996545216558),(797,37783101264017565484982304),(800,38386042735230309766337391595998986354),(813,2398346975798534291481),(814,26296202859679909463449626),(818,134154512908402),(819,124258908258418),(830,136905641074802),(838,8301904116411758010391),(840,132503030833198),(850,711654509138894875),(852,123154966773791),(855,2398324453952576544793),(870,10604134430),(872,13651153631026661179442),(875,14315123789751604543522),(879,67964488909673283996701188193312374818),(881,3514655),(882,3547451),(888,9298280541963484291187),(891,3547417),(892,15033172015),(895,3383583),(899,3547423),(900,131953878229050),(901,14794739135668052885538),(903,3187043),(906,3186983),(908,6494033124652764766344),(912,18611220377559431438428876180721778719),(913,9298167939323516395550),(917,36574286156372784414244886),(919,8560329705972183711912),(921,3547447),(922,12483747898),(923,3416379),(928,711649014735487006),(933,3547457),(937,1884207),(939,1035926881885814886),(941,36574286156377732552253472),(943,1080944184179867760),(946,3187027),(950,3383639),(952,3449175),(953,3514711),(966,3514721),(967,128108541436114),(973,1531950),(974,9187523489386238115992),(977,71032730754029767500349595),(979,127008023060630),(981,136347495292959),(982,6937292252650342671580691286982687),(984,3416435),(985,3449203),(994,837771247731761298),(999,11806208973589243494429),(1000,284752808613717738307371589654),(1002,10551929453568162258970),(1003,9003029041347177382002),(1008,94905288935630121780789279),(1009,37781108803955435071840278),(1013,15201202613993601466400),(1018,100066161770543),(1021,1035907085978165279),(1027,16980426977),(1035,1116998272919207993),(1038,1058472919313989746),(1046,614076294640027436117242904608),(1047,1135044010866090099),(1060,12987052816778924843040),(1074,1008911880251736097),(1079,12987052816778589241376),(1082,1135044011469906035),(1083,118211795427475),(1087,837768498281513018),(1089,864771402066083904),(1091,80273610948686),(1093,1117025214578606280),(1095,981883686357368922),(1097,1008886590141939808),(1103,3579064714900919287830),(1105,139104932503705),(1107,86446239720557494717898774),(1109,1135006073687965820),(1111,940931153109499728499986358304),(1112,12281446446),(1114,1116998272918601785),(1116,1139539913106604205),(1119,12618117929806504124441),(1124,136904768495769),(1125,11806479192865622130720),(1130,8670987648570161209459),(1165,36574286124867380379582496),(1182,792721505616273543),(1186,1139535512979595432),(1190,1966127),(1196,7084369466306188484638),(1197,9335137998015349203089),(1201,284752505349182113926925770781),(1221,139104932823221),(1224,124806650757288),(1226,15033966688),(1227,1917158),(1228,1966310),(1230,16644882552),(1231,131956428505167),(1239,76171182131347190468673708),(1243,16644964472),(1245,16108011694),(1246,792352958149339777467081490464),(1248,11437373169657520209951),(1250,10551947470165694996502),(1252,3449209),(1253,36574175444400737622622240),(1254,72846488039983529633185824),(1256,1058473471284658290),(1261,3383611),(1266,86441553801713007995387935),(1267,708131022280062442320593084447),(1271,16108011627),(1272,1008911880251637793),(1274,11437526296992653131814),(1275,11584848044704326213661),(1277,105557411676206),(1279,309514328670813196232205615135),(1280,8154325639884241059904),(1281,139104396075240),(1283,1044962122311065775),(1285,990912325082046578),(1288,1058472916629209118),(1291,1445708812874547232),(1292,9150593972441799458873),(1297,86742604520875811462660118),(1298,2580767),(1302,29319845722916825407553568),(1304,36574286084320138514333728),(1305,2629943),(1307,15436824666),(1311,26599578080272879938953242),(1312,11806479192865622065184),(1313,9664061471),(1318,3416445),(1322,16107421726),(1323,124259646742642),(1324,12885827648),(1325,16107700288),(1326,15906644173),(1327,1139543211641249949),(1328,1062978720179241074),(1331,1139547611097522345),(1332,12550004767),(1334,1085494517078286505),(1336,15436333086),(1337,15704768542),(1339,1139547610493149365),(1341,12885426223),(1342,12886327360),(1343,5111711971772808855189187672096916),(1344,27808651527870649867649046),(1345,12281569311),(1346,124259109585010),(1349,105563720646720),(1352,128657894260832),(1353,10603585566),(1354,1085494517279801480),(1357,284755830743754298146871984154),(1358,3383667),(1359,1445719259778662450),(1360,37783211994006760236449824),(1361,37783211921949166198521888),(1362,3039543),(1367,16980386011),(1371,9298275992726473170974),(1375,15705309280),(1376,19647221536763092773609498),(1379,16712081577),(1381,981886983951990811),(1382,129207784136843),(1384,1139543212648317098),(1385,1139544862318485724),(1389,1139539913106366621),(1391,139102986403957),(1392,139104060407989),(1393,11585073225236054728730),(1395,132506990731465),(1399,215421213946507966182341214239),(1413,1135044010866016371),(1415,1017933926604423282),(1423,1099007517198532722),(1425,73752592532275843088703636),(1426,616566985867709920896671506464),(1429,136905372786864),(1431,7859263322892843270280),(1434,29319698112917294823981078),(1441,139104597278893),(1442,9150449853955188408377),(1444,16926990841650492131721238),(1447,12987052816778052313120),(1449,1062978720179503218),(1450,1017931725836279922),(1454,37782916774043986778521632),(1455,9187537018878160076914),(1456,130306826453197),(1458,1917121),(1459,123709756276893),(1460,15100747921),(1461,1053963273782313099),(1462,136904701657257),(1464,8670987639222433071242),(1467,14430126215),(1468,2271877479334687806636249575604240),(1471,126035128903319903525101618),(1472,100065222246431),(1474,8671014676764995158130),(1475,623978001565770236149292228686),(1476,136905574195431),(1477,1085496717511073962),(1478,309519768837001462063827255318),(1479,1139547610761887858),(1481,1711502556964552764),(1482,921139219441970303187357958226),(1484,9298276030116244635762),(1485,72846488039968136470396960),(1486,8265123232005697019962),(1494,1062978719844090060),(1498,14020088512500852293692),(1502,15101173963),(1504,596758430023459518457370312736),(1505,9150449851754554531870),(1507,12886204480),(1509,4612122915974116933661),(1510,9150666030035837517881),(1511,9187577556224219463794),(1512,1540340479806816278),(1521,96718677800160054364004384),(1522,1135026959375114318),(1526,1878069771875745852),(1527,136904701190297),(1528,986374640459890766),(1529,1085494518957547689),(1531,15436611648),(1533,1139543212648267957),(1534,9335169523761758765171),(1536,12618090910408166268950),(1542,309521584070535900715876286496),(1544,139104932528309),(1545,132506654679185),(1546,1884353),(1548,1666456664415027250),(1549,132506654941360),(1550,981902930495455347),(1551,1040451375120064627),(1555,1085494518957662409),(1556,127008022667399),(1559,1058472916428152946),(1561,1058466873409249419),(1562,15704965174),(1564,16913350780),(1568,14020088505352482938909),(1569,113643491624268673533354039),(1571,11806479223652350337056),(1573,819754099772031030),(1576,15436529718),(1577,16107618358),(1579,114852565094406981989965883),(1582,1085497268340605103),(1584,57128423418805974448898184),(1585,120960977551507),(1586,1139544860908757149),(1588,1121528814138876109),(1590,309521584070535900715809177632),(1597,864776895597092923),(1599,1425515),(1602,616564261504849560192244039702),(1604,132506990272685),(1609,1017933926738837618),(1611,8523413684433464967302),(1614,105563720744993),(1617,544759813427198308464242081834),(1618,10469908508),(1619,11437499272096421175334),(1622,1121528813870399654),(1623,9335174026812032729202),(1624,129207784546474),(1626,16107913306),(1627,10604380207),(1628,9335137998015349252265),(1632,837756402579128347),(1633,8855274911783164182555),(1636,105563719991343),(1639,810742502202261534),(1640,864790096045736000),(1642,1040455773099180166),(1644,1058473471284396146),(1649,1139539913509036205),(1654,1139547610761625714),(1657,1085496717980590253),(1659,8707921672960638042284),(1666,1121528814205984944),(1668,1139543211641364653),(1669,15101075613),(1673,139104932765865),(1675,9298240006267967209642),(1676,1116991675178483832),(1677,9187500967539676381337),(1678,1121523315976298665),(1685,120410952753266),(1687,1044962121572728967),(1690,1040418382992457758),(1691,11437499272096421175318),(1692,986406527370879090),(1693,1008911880251097121),(1694,98967590600782),(1696,136905372475561),(1698,15705358383),(1699,217903744039531901117022855194),(1700,75264524642109965081100456),(1702,15101075609),(1704,11437373169657520111647),(1706,16107372568),(1707,11806208974138932191257),(1708,777516413555760094553181634604),(1709,10201473048),(1710,126456119361560),(1713,1916975),(1718,16913399932),(1723,1058470171944280203),(1724,10847144909444330348550),(1725,136905372786872),(1727,123617129618052973334986786),(1729,1666447868389384290),(1730,132506721837223),(1732,1139535513248047272),(1733,10551974491763392094230),(1736,1843293),(1737,1134993977180651599),(1738,139104396075184),(1742,68006689561794613394997280),(1743,128658297012282),(1745,9187537021625127215218),(1747,8338910223695174844530),(1748,9335137998015349260457),(1754,9335137998015349399721),(1755,1116976276981882958),(1756,9298275989428407902297),(1757,1134992874514653262),(1758,123705595469969),(1759,626472622171535567917967384691),(1760,626472622171607639805522198643),(1761,105557411618847),(1763,74962293205176722878677106),(1764,8043649714780571410522),(1765,16107651130),(1766,76473450479738993033724076),(1771,136349106503711),(1772,8670960626972396986483),(1776,7896044216647773003834),(1780,11585046203638290464813),(1782,131956831895610),(1788,138554170458236),(1789,15436873824),(1790,16913318012),(1791,126453501517855),(1792,1499182),(1802,9150593984536695742522),(1804,102264245534751),(1806,981871590654828571),(1808,136355549855864),(1809,9298240006262598221958),(1814,1139531116342124698),(1818,15705358519),(1819,1884334),(1820,1884343),(1826,15436562490),(1827,136355548954703),(1828,1302574),(1829,7084401006901038776476),(1831,11879669806),(1834,1581135),(1835,136355147202680),(1839,990912328639283339),(1840,1581102),(1843,1843233),(1846,309521584070553915114385768480),(1848,1085494517279613073),(1849,15704997946),(1850,15705047104),(1855,864777999538044961),(1865,1917102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c08cc2030149 0x60c17387970ed6 0x14fc03c828d06fe 0x2a74526878d0d72) (w 0x1d143a489db0eda 0x179c28b83eb0e86 0xe844a482890732 0x24ec4428939022e)) (q (w 0x1741eb802f0c62 0x17600985ad0e6a 0x1e62e683070f3d 0x20c42dd8a1709cd) (w 0xe5c36585310aba 0xca208bc6090722 0xb641a583330306 0x37c05741219702))) (q (q (w 0x1d0c0a98120824f 0x1aa46eb811707d6 0x192c14d8e1900ba 0x49a090c0130c12) (w 0x2bc38e41278262 0x5ae06f81578496 0x1c5c1308aa503f5 0x5c40c18b8c82eb)) (q (w 0x5ec5c08d930696 0x17470c81211bae 0x18cc099812682fb 0x22d44a48171171a) (w 0x375c0be888511a6 0x17431a85e70b5a 0xf12090c1211c32 0x1d14266843b149a)))) (q (q (q (w 0x4865218120824f 0x2fec2b88da910fd 0x18240d18ae70222 0x1e543b2811882fb) (w 0x2d3c28481a704a6 0x27243c686a100da 0x1d1c3a484e5153a 0x16b41f680730e86)) (q (w 0x23bc47b80130a2e 0x60e481866b11ea 0x1d6c286822b00f1 0x1e63358c0d1546) (w 0x2c40c3c31d0b05 0x37c5a780770906 0x2724395878b01b6 0x2de411582230d3e))) (q (q (w 0x21f447b80810c6a 0x18c448283a70746 0x2414335818300f2 0x23345a288f502fa) (w 0x16b447b88ef1206 0x17431a80130bce 0x32e468c417d8242 0x1f40d1802f0307)) (q (w 0x36520d3c94711ce 0x234c03e802f057a 0x14a409181a70666 0x2fec36584d90722) (w 0x2b9c088810b15a6 0x2ba0d3c10f0c12 0x1964101879500f6 0x179c29885290932))))) (q (q (q (q (w 0x98c24682fa835f 0x1ae45ae8583099e 0xdec03681af145a 0x276c54e8a4d0f1a) (w 0x1d2409181330262 0x290404187430e8a 0x6ce1cc82d90bce 0x1f4c13481af0d75)) (q (w 0x1ce44ed8b790f66 0x179c113804b0686 0x4cc091839905b2 0x9740b5404b8262) (w 0x4c402589ff171a 0x6cc16c85e70266 0x14fc10184a48097 0x2c42c187970ed6))) (q (q (w 0x1dc03d848301b6 0x1e343d981850faa 0x6c439d87390dc6 0x263c2f385170096) (w 0x239c16c89b3114a 0x462025c94700fa 0x63c28087950ece 0x2d3c29f8275060e)) (q (w 0x27243c68bb500da 0x1d1c3a48a9d149a 0x19ac46d87430e8a 0x120c17381868233) (w 0xdfc5a7816b80f6 0x1f743ed86e50f1a 0x2de4134825d0d6e 0x311c52088cb044e)))) (q (q (q (w 0x23a41cc866b0232 0x145c2d688db10f2 0x100c17641198bce 0x17cc30041879866) (w 0xbac07281870246 0x8140688303109a 0x27d469b89c113ee 0xfb43a1815313b6)) (q (w 0x125a0c7c34b05b2 0x4042c188ab0a62 0x8dc6dc81c10906 0x54c3c687c1169e) (w 0x8841118ca70e62 0xe441ca839316f2 0xd2c04086350b5a 0x213409189931152))) (q (q (w 0x2bc0ba4101824a 0xdec00e822304ba 0x54c4ed89f51a6e 0x4c408083b30e86) (w 0xb642f385ad0266 0x4064c988a90696 0x1cdc300807702ad 0x2de41118ca70e5a)) (q (w 0xe541c980db01be 0x63c08083331692 0x18d42f388a91326 0xb6401782bd0102) (w 0x2c418e40778696 0x37c286859f0163 0x2a8c099813103ba 0x27fc5c68c0d0eb6)))))) (q (q (q (q (q (w 0x4061cc866b02e2 0x46416c834b00ee 0x5f40d3804b00fa 0x18d402e81210102) (w 0x28a03bc5ad0026 0x37c368850d0a86 0x2a746068aa30266 0xb641cc8171171a)) (q (w 0x22d41d089490e86 0x24ec442802111a6 0x18d42d6804b00ee 0x4840be81a70102) (w 0x49a025c01300ba 0x30343ad8aa3024a 0xe64335817117c6 0x25f44bf88d91432))) (q (q (w 0x5f40d3804b12e2 0x4c28b805d0242 0xc0a02ecdcb0097 0x34dc4e080d107c6) (w 0x30cc3a1875f02a6 0x5ec25983ed0aba 0x25346bc407781de 0x19643db873313ea)) (q (w 0x2bc3cb87170406 0x12643af801105ce 0x330c716855d1866 0x5ec09181330262) (w 0x46077889d0bce 0x15746198c290ebd 0x19740db88230606 0x1dc008833305fa)))) (q (q (q (w 0x3bc15a88e3179a 0x188c2d68e470026 0x4602e804b1506 0xbac2ae8bf1030d) (w 0x814068883907c6 0x276c6538d3713ee 0x29203bc2d902a6 0x7ec39687b115be)) (q (w 0x1c3c38a87650406 0xe4c63d86d70aba 0xecc15182a70722 0x142403b874307da) (w 0xb6420f89cb0606 0xbc1eb88d3116a 0x24ec4428947129a 0x145c2d680111286))) (q (q (w 0x17402580130bce 0x6cc1cc80788023 0x26244718bcd135a 0x2a0c3118e47113a) (w 0x17402580130b5a 0x18dc5f640778022 0xf5c010882d0e8a 0x25244a68399005e)) (q (w 0x4403b89430742 0x12c142805d0096 0x1c403988cc8023 0x1c2400880130752) (w 0x1e340b587d48097 0x29043a187490dfe 0xb8c36f405d883a 0x1b411383430676))))) (q (q (q (q (w 0x29343a1878707d2 0x1ce27d87010dfe 0x1de3b5876d0951 0x4c40b582e70f0e) (w 0x1cc3ea807b0912 0x26cc1cc805d113e 0x10744c788a511ce 0x1ce280889e80bb)) (q (w 0xc0c54180dd00ba 0x4c28b80e10752 0x391a02ec04b0022 0x33c18180dd00e6) (w 0x1654009805d1506 0xb9c03b405d8022 0x1d0c03d84890262 0x286406e8be3046a))) (q (q (w 0x1f401783d711b2 0xea44bf83030732 0x44009851701c2 0x1744be88910096) (w 0xe02025c05d133e 0xa241f5828d087e 0x9c0ae810a80bb 0x221c10d881d02fe)) (q (w 0x28b441c85311866 0xa242ca85cb1796 0xd5c40a805d01a2 0x252428083990682) (w 0x10f400f4027928e 0x212424c843708d2 0x1e3458f86a310de 0x19a4338876d1392)))) (q (q (q (w 0x28c43a187470e92 0x14041cc85ad1196 0x22d40138e00803f 0xea44a48303003e) (w 0x1654009857d01c2 0x7e4a388ef1276 0x44025893901d6 0x234c06780e6804f)) (q (w 0x24e400f8943004e 0x442ca804b128e 0x182462e40118026 0x1edc399827e803f) (w 0x170c32a80d1040a 0x309c211859109ee 0x25c41a80e50ba2 0x220400f891f0cd6))) (q (q (w 0x23ac46782d91222 0x9e3048bfc803f 0x30cc5c582931105 0x25c6518835048e) (w 0x12ac013891f0cd6 0x4c00f8c630a4a 0xb6448e89111102 0x2cd200fc8eb119e)) (q (w 0x38c12281231a8e 0x26400f83030a02 0x370c01788b1119e 0x243c48e801302f6) (w 0x220a00fc0111212 0x4e408984f50972 0xc0c2808084804f 0x22c44678099004e))))))) (q (q (q (q (q (q (w 0x7c22984591b86 0x243c48e801302f6 0x233a00fc0111212 0x14046e188b1010a) (w 0x4c00f83a90606 0x44484890f123a 0x9e0bd845a803f 0x44484801f00b5)) (q (w 0xa6c5ae833c8023 0x2b9c2e886030c9a 0x161c29883f10aa2 0x4c1eb802f00e2) (w 0xfc200fc0fd0022 0x375a012c587004a 0xcca025c3f11ce2 0x2414474884d024a))) (q (q (w 0xfac3a28a4d176a 0x17441e3864d0536 0x14c41f885530aa2 0x68c5fd818280bb) (w 0x209c117884a80e3 0x1c44d983010fc6 0x38c16c802f0096 0xc0c48188e70f56)) (q (w 0x12c02e85868097 0x7c0098011004a 0x314a02ecdcb0097 0x110c1e381250666) (w 0x161c00985530aa2 0x12c4db801100ba 0x14540b4404b803e 0x1762ca854d08c2)))) (q (q (q (w 0xfc42e88d8502fd 0x12c461780ec80e3 0xf72039c595161e 0x1c62ca858700e2) (w 0xf1c3118cc302c9 0x1db45e8407782f6 0xe2410c8743103a 0x388c4a68623005e)) (q (w 0x12f402e80771866 0x1c455781690932 0x33c18180dd00e6 0x4c025801f0b2a) (w 0x13b203bc01102f6 0x54c3b68d51023a 0x234c45a80210e86 0x2abc0b4849900ee))) (q (q (w 0x33c18180dd00e6 0x440258595003e 0x12e6e1801f8026 0x4c008802500b5) (w 0x1f8c41a4025803e 0x15e428b85531402 0x23ac46782d90b0e 0x233c012830301c6)) (q (w 0x44009804b1162 0x9a012c01f1212 0x1c402d4027803e 0x444848025004e) (w 0x4600f817b0026 0x14c40078c570159 0x9601f8010803f 0x2fec52f8cb907ed))))) (q (q (q (q (w 0x5d4237806e804f 0xdec35b86a104ba 0x19ac1f3822b176a 0x9c05680610732) (w 0x29343a187c1003e 0x54c4bc802f0e6e 0x270431186310e5a 0x940698a1905b2)) (q (w 0x186c2f385ad1a76 0x34432816d0152 0x5ec0cf89711122 0x35dc219401f8022) (w 0x27443188427005e 0x14845a98461042a 0x155c2ae8169097a 0x962ca886501ca))) (q (q (w 0xcdc1fb83130e31 0x9e018810506b2 0x1cc08584271529 0x1654070857d004e) (w 0x282c449899f0062 0x4c69d80251866 0x27c443285bd0316 0x7c008819f02f6)) (q (w 0x5ec0298088803f 0x7c012c0130022 0x9e31888b0803f 0x1f6c3b6878d0295) (w 0x192430186b50fa6 0x1ac53e8141057a 0x174401380d301c6 0x188c48f81090cd6)))) (q (q (q (w 0x27c429880e50aba 0x186c487850102f6 0x3342013c909001a 0xc65fd8a5f12b6) (w 0x5cc059803918c1 0x31429481bd14fe 0x62c018806b0282 0x243c4f885bd001a)) (q (w 0x24740bd8c9d004e 0x16c0098011003e 0x1aa013c01f1212 0x155c2ae8169097a) (w 0xc4505806a8063 0x243c0bd8c9d0026 0x94013801f0022 0x6a00fc0570023))) (q (q (w 0x30d455f8d6306ba 0x39b2013c303004b 0x30d41d28c390696 0x9c6138111078e) (w 0x14c400884211ce6 0x4430f801f0026 0x17445038e92804f 0x9473940318842)) (q (w 0x108461380310606 0x9c072861f0022 0x5ec10780110026 0xa4422f40258022) (w 0x9e2108c27021e 0x6e18185010035 0xc64c288990161 0x6c01381011871)))))) (q (q (q (q (q (w 0x15c61a82d90696 0xe9455f8e731ac6 0x9400880130c3e 0x6e008817b041e) (w 0x2d3c13b85090709 0x6c73a402580da 0x35fc198401b8022 0x1e1c57188490736)) (q (w 0x1c0437f84310e6e 0x258c6c58a3f166a 0x9e0718501024a 0x17a01cc0110749) (w 0xfe2ae83dd14da 0x2dac0f381e91925 0x12e25b855d1416 0x2082029c0111ce5))) (q (q (w 0x4941cb865b011a 0x15e314817b108a 0x33c0258429007d 0x196c0468814807f) (w 0x15c0bd8cc118f6 0xfe0a6817b007e 0x8d406f80db0881 0x261444c802502d6)) (q (w 0xe641a58629169e 0x965f187490f1a 0x36ec62085eb1581 0x12e0bd88391982) (w 0x8d202bc19d08ad 0x15c0918bf109f2 0x293401289410096 0x30e41cc8be30e8a)))) (q (q (q (w 0x53425b834b007e 0x20e42ae80c8804b 0x38c0c481d7113e 0xc0c2808c350696) (w 0x6c00f8053004a 0xfe01c80130022 0xc0c01f81a51871 0x4c0bd8053004a)) (q (w 0x7c01c801b0022 0x2afc00f817b07ba 0x83c008861f0022 0x39d200dc01102f6) (w 0x32da00dc01b0022 0xfc42c3401f96d2 0x6c0088aaf045a 0x4e008861f0026))) (q (q (w 0x4c2cc83d71b81 0x4c4cb801318a2 0x960098e448037 0x375c6fd81170929) (w 0x5ec6ca829b057a 0x8746e0801b063e 0x4c2cc8ad1048e 0xadc6ca4039804a)) (q (w 0xe42ae8bfb059e 0x16646e08ad1043a 0x265c00d812f0026 0x2e7428e401b8026) (w 0x395a01cc8f307fa 0x4c4cc403f8026 0x8200dc01b0097 0xd2c3a583d70416))))) (q (q (q (q (w 0xbc5da8aa30fba 0xe644ce866b0ea6 0x1e2029ce451bfa 0x225446f81b30696) (w 0x15e1cc862d1302 0xb642d8815313e9 0x24fc469882d0e86 0xb6c71c80570042)) (q (w 0x37ec335839900a6 0x4c7228dfd133a 0x14e02586350036 0x6e009801b1bf2) (w 0x15e00980531cad 0x10ec06f8b7f0061 0x2a8c3a281330262 0x5c43ad8c6d171a))) (q (q (w 0x6a416c834b17c6 0xe6402b866b1c6a 0x4c0298d9f0036 0x6e00980530922) (w 0x207a018c013100e 0x37f2029c843045e 0x2672018c0130062 0x180c55040578026)) (q (w 0xd5c6ae881680b7 0x17e1cc866b1b3a 0x1d145268d910d71 0x1861cc866b1482) (w 0x11c12e893b0981 0x1d4c240837f1bfe 0x73c3ee86e502f6 0x192c301858f0d6e)))) (q (q (q (w 0xd4c1cc866b0bce 0x17c030829b06aa 0x4c00d8031004a 0x17c1178d9d00ae) (w 0x15c33580250732 0x15e018801b0026 0xf5c0d4403f807e 0x161c2988aa30696)) (q (w 0x367c1cc8d45005e 0x4c02b803f0cd6 0x57a01fc0310036 0x26ec710834b07ae) (w 0x4dc092854880af 0xbec0bb826b0f06 0x272434f86370876 0x1d1c2d0846f13b6))) (q (q (w 0x2a8c55084cd0e86 0x27bc02b8c6d1196 0x38843358ded0732 0x6c2bc8031007e) (w 0x6e0098bf70026 0xc630483ff1115 0x1ada01fc199005d 0x264202bc5a30b42)) (q (w 0xac5fd805f847a 0x22d2030c997043a 0x2e6c035c34b0416 0x322403083030a02) (w 0x1d4c6fd8609005e 0x4c00d8e39132e 0x26740258013100e 0x12e0098dfd0026)))))))) (q (q (q (q (q (q (q (w 0xe02018c4b70061 0x2f0418140618246 0x18244038dfb0062 0x26744cb8e3900d6) (w 0x266400d804b0026 0x12e0098dfd0026 0xf5c17987450041 0x11b400d813f0732)) (q (w 0xb6c0128a37026e 0x1b602586b10026 0x14c117862d1071 0x7b416f865b06de) (w 0x438d87270496 0x274023809f012a 0x276c3f0837f03be 0x232c18b8743002e))) (q (q (w 0x1b46fd83d700d6 0x4fc2f38a37026e 0x4c4cb899d0ea6 0x12c1cc86b10036) (w 0x4c4cc8635004a 0x2e2c20885768003 0x2469c803b060a 0x14c45c94017896e)) (q (w 0x48c16884570cca 0xee25b82350652 0x53401d80d10ae5 0x29343a181530732) (w 0x8d201dc8cb0e8a 0x374280804780c2 0x1ac465803b0606 0x26741cc8dfb07ae)))) (q (q (q (w 0x6c012804b0002 0x48c122406d8026 0x1b471b406f830a 0x5e4023406d8026) (w 0x2f8c1a583030a02 0x124471a81a9019e 0x5ec4ce806d0b2e 0x9402583990026)) (q (w 0x2052023c01b0002 0x14a46ff8499117e 0x2d9c11785530392 0x37411a81230902) (w 0xec3a183030eda 0xbc1eb806b1196 0xe64009899d0ea6 0x6c00080250096))) (q (q (w 0x4c4cb804702f6 0x2a2c664803e8003 0x4c5fb401b8c12 0x4c6fd40018002) (w 0x14a012c001033e 0x65c0c880b50c5a 0x2fdc0008013004a 0x29dc6a440018026)) (q (w 0x2cac609856b057a 0x132a009c5cf04f2 0x2f45d68b6d0c1a 0x173c011859519b2) (w 0xee56385f6804b 0x169a023c6870215 0x192c326860b0bb2 0x1ae3048b8e8097))))) (q (q (q (q (w 0x1b60ea86f10a51 0x1b45f8821b1a5d 0x118429540718b9e 0x48c0c38cc080ef) (w 0x37341378d9480f3 0x1084009408195a2 0x312a009c5cf1406 0x1e741b58d050c2e)) (q (w 0x173c5338d7b0562 0x19a402d8d04810b 0x2e2415883990682 0x1e3a02dc8e91af6) (w 0x3212044c6ad08fa 0x13c406882050932 0x175421187a70b86 0x1aac0b08e4a811b))) (q (q (w 0x105c25584e30c22 0x42c14a8687054a 0x397c0f440958222 0x13d45bb84dd0532) (w 0x42a04cc4ab0156 0x26604c8b0b0baa 0x163a04ecd2b03d1 0x99c5c0409f8d1a)) (q (w 0x2960e58b668147 0x13d427b84ab0141 0x2a633e86aa8143 0x1cc437187730f59) (w 0xb2c60d832d01ca 0x140441c8cb7051e 0x251c01380e305b2 0x253449d888511a6)))) (q (q (q (w 0x39840bd83cb0c62 0x385408f40278606 0x15e401388ef119a 0x2362013c3030796) (w 0x3302051c3cb0146 0x353440a82fd014a 0x5ec31889471272 0x9c2f080a31cc2)) (q (w 0x17445f984a0804f 0x1cc2be810b0147 0xf340178d630b2a 0x221a052c3cb04da) (w 0x328a01ec03d01e6 0x2d945c58453048e 0x25240c088390ab6 0x344050810f0742))) (q (q (w 0xf2c46982d9128e 0x284066803c815b 0x306c07281c308d6 0x1e40c2403d8596) (w 0x306c39880e50dc6 0x32dc14782cb065a 0x251c4a481811072 0x2b41e588d305b2)) (q (w 0x5ec052802704da 0x36fa03cc02f1ac6 0x36d469e8d8915ce 0x2b609786091b82) (w 0x2940178d6300f2 0xf341e588d304da 0x20e401e8cb680f3 0x24ec0bd8949012e)))))) (q (q (q (q (q (w 0xf2c46982d9110a 0x9b40178d63015a 0xf2c46980791b6e 0x23bc1e680a5004e) (w 0xfe409d403d9caa 0x6fc17e8cc100f3 0x234c4a389391a9a 0x294013803d0796)) (q (w 0x9e2f08e5502f6 0xfbc3e28c2f02e5 0x70c065811b0796 0xf62ca8a57150a) (w 0x2b2c4778a23114d 0x15a2052c17b0c62 0x135c4438151006e 0x21dc065840b165e))) (q (q (w 0x13d40e180670216 0x12439d8338806f 0x307c1f180371072 0x29406880db01be) (w 0x23c17e8303102a 0x251c49b8acb05b2 0x24ec477888511a6 0xbc318894d1ac6)) (q (w 0xf34013817b0796 0xb440278a80806f 0x30408380a517ca 0x234c49b8acb0b2a) (w 0x5ec318894d1ac6 0x9c1e580371cc2 0x234a024c995006f 0x292027c3cb1caa)))) (q (q (q (w 0x13c16c8e61013e 0x1262f080270092 0x2d92027c15b0509 0xdc02489950006) (w 0x17c41c64027804e 0x19543598580806f 0x1cdc3d8878715c6 0x1bc09187010dfe)) (q (w 0x24e41978037048a 0xb641af89490b22 0x342c1e588d301c6 0x38c3f188391192) (w 0x35042e7872f0606 0x9b41af89491ac6 0xf2c46982d9004e 0x126017863111de))) (q (q (w 0x42c59585051715 0x149441c84ab1866 0x24ec49c8037012e 0x234c16c8949110a) (w 0x21d40ea88ef0796 0x1e45c3406786be 0x358c02480671a9a 0xf2c017872f0c62)) (q (w 0x35042e7835f02f6 0x1261e6802704da 0x29406a88c91029 0x18c447788d305b2) (w 0x173c0248e610796 0x358a024c02704da 0xf34033c02f066a 0x9e013804904da))))) (q (q (q (q (w 0x12b2024c55d00d1 0x1be730806982f6 0xce63f80331521 0x5cc44383bb010d) (w 0x30cc006818b037a 0x1cdc19c40798196 0xa3c0b7408f8e5a 0x1e4091808f811e)) (q (w 0x306c0728dd90216 0x26c0c982cb1072 0x186c07a8939102a 0xf2c06982d9001a) (w 0x1bc019802f0c62 0x141c26f4079804e 0x4dc0ac888f1b92 0x186a04bc18b02f6))) (q (q (w 0x34c16c800d011e 0x25c1fe408f8796 0xb2c325860d011e 0x1bc019802f1826) (w 0x23a037c079004e 0xbc01380c302b2 0x1be1e6806f00f2 0x178203cc63111dd)) (q (w 0x399c013406f80de 0x28a037c06f011f 0x15f408540978b2a 0x119a04fc59500e6) (w 0x32c01e860d010e 0x11ac0858bad150a 0x64c04d88151072 0x25c04f899501ea)))) (q (q (q (w 0xbc01986310b2a 0x9c0c5817b0796 0x23c1e6826d00de 0x12e419f4027982a) (w 0x126460c8acc8067 0x1d0422c85250a56 0xa6427a403d8066 0x9c00c406f8972)) (q (w 0x251c5f288488033 0xf6614803c804f 0xba043c091065d 0xadc017408f849a) (w 0x26e14183dc8123 0xcd2051c297005d 0xa0c39740a58506 0x2c614187a2815b))) (q (q (w 0x325a059c28316e1 0x33cc01740bd8506 0x3161418cf68187 0x202064cda3005d) (w 0x35dc01740818506 0x33623d802e8197 0xba06acd1d005d 0x338c01740dd8aea)) (q (w 0x39e141864081bf 0x17f2075c2b1005d 0x66c01740ef8506 0x3d6141813e81e7) (w 0x128207ec255005d 0x58c01741018506 0x43e65c802e8213 0x25a033c28300cd))))))) (q (q (q (q (q (q (w 0x21401740978506 0xbe02d802e810b 0x42a02dc00d0c35 0x11c35541118bb2) (w 0x65422e40478baa 0x29c2089c0b3017a 0x16a08bc0190002 0x21843918aa3061a)) (q (w 0x45a08cc8730732 0x26a08bc7531c92 0x18ec041411b8032 0x47e00c8cc8823b) (w 0x37a2090c3490591 0x1f82092c2fb13b6 0x22ba093c9e5144a 0x4ce4ed87430fa6))) (q (q (w 0x2a605481110d59 0x4461c88689017d 0x36541bd8091098a 0x42a09ccad1048e) (w 0x1fea09dc875036a 0x1824203862d007e 0x176c3458d3c807f 0x1aac43a86ad0216)) (q (w 0x176c3458756827f 0x1aac43a86ad0216 0x2e341a0813f0c5a 0x4ec6fe804301c6) (w 0x39145fb8a71007e 0xc7c06181170032 0x2ec4cc85990afa 0x645fb403f8032)))) (q (q (q (w 0x37f409987e08187 0x37ec5388a3705b6 0x45c72282d90186 0x26642cc803f043a) (w 0x2fa01fc0190176 0x4441f5413b8722 0x1d0c14d8091098a 0x2b4409c89db1b2a)) (q (w 0xd2406c8b8c8123 0xfe724803e8223 0x33c00b81c50139 0x28cc4e0401784fa) (w 0xb9c3b5409d87d2 0x35442da820d0952 0x8d43a181530eda 0x192a09cc0e307d2))) (q (q (w 0x4fe5c5860b1c9e 0x15c27f816b127d 0x29343c683810272 0x1d24091813103be) (w 0xfa411a809d0e8a 0x38c09f80a90682 0x29c46fd80170086 0x37f41cc85171c92)) (q (w 0xfc18f899904fa 0x391400c8bf7022e 0x2e2c1848088802f 0x12c3488e4f1322) (w 0x15e06784b705f2 0x20546ab80610cb5 0x10c04382f1113e 0x37f41cc801700ae))))) (q (q (q (q (w 0x2fdc6fd831f04fa 0x39245388e450032 0x5e08b8999007e 0x279c1c886ff0fd5) (w 0x8c4304804319da 0xc840c24057863e 0xdf43a287011196 0xb6c1cc813305e6)) (q (w 0x28dc09b80571bfa 0x2fdc7228a71002e 0xfc72480191bf6 0x392405d81171332) (w 0xdda00bc7530032 0x166416c809110ea 0x20e41178814807f 0x1f8a029c0530c5a))) (q (q (w 0x6ec538805781c6 0x444030c5df00a6 0x2446fe803f0086 0xc7c0618e4505b2) (w 0x166400b8999022e 0x15b4035403f8ea6 0xa6c301848e80d7 0xddc02585310256)) (q (w 0x12e03580190b0e 0xe6403083490139 0x210c0e487fa80c3 0x21e09c81d7127e) (w 0xb5c04383410151 0x163c09f806103be 0x1ac6fe83990a2e 0x14a030ce490d9a)))) (q (q (q (w 0xb44380865b08a2 0x28dc09389e5026e 0xe64025804300c2 0x39245fb86cd1bfa) (w 0xfc035831f0032 0x391408b8999002e 0x5e00b8e670ea6 0x6400b801114a9)) (q (w 0x2adc08c403f9c92 0xf04667404b90e2 0x14e097810f035a 0x13cc54e85310079) (w 0xe6463687431546 0x21cc55b804b17c6 0xc7c438895900a6 0xf643182d910b2))) (q (q (w 0x31b443986091781 0x2e2c16040538a02 0xdec102824705d6 0x38740a989db13ea) (w 0x3e4199874301a2 0xf441583970f9e 0x21c44ac80530086 0x218c16c8859063e)) (q (w 0x4bc0078166807b 0x50460d81bc801f 0x1640d5800f0096 0x344f888650212) (w 0x21c44ac8863007a 0x59a007c859063e 0xf60978567021e 0x1334289846f0249)))))) (q (q (q (q (q (w 0x31b45508aa30e86 0x21cc55b8be30732 0x179c1178809007a 0xf616c88710c6a) (w 0x1c740fd81eb1ab1 0x27d400e80af0e2e 0x4b4094815313b6 0x1f3c07c83330e86)) (q (w 0x179c01e882b072e 0xb6442788710b5a 0x215c42c800f1cce 0x4418f887112b2) (w 0x392401f8019002e 0x3a00ec94d001f 0xdea01ec01914f6 0x195414586690276))) (q (q (w 0x54c4ed8a9d13ea 0x251c16c84e70e86 0x23bc01e80810b22 0x76007801d0c62) (w 0x276c1bd828b13e9 0x25243a1839902a6 0x18c418f80190042 0x744a3800f05b2)) (q (w 0x3c318803d11de 0x34ec0748938803b 0x7400780218c62 0x747338019002e) (w 0x447248a10801f 0x7600780170032 0xa4028814701cd 0x2044a6403d8b2a)))) (q (q (q (w 0x5c007801d0b2a 0x3c0d08a10803b 0xfe00c80170022 0x2b40fc82ef066d) (w 0x27c0b485d1097a 0x2844724859500e6 0x2842025c0190022 0x14e00c8011178e)) (q (w 0x2c7c0fc84b505dd 0x1a842e38669015a 0x10c280834b1886 0x640088a11007a) (w 0x5c2ca8a85063e 0xa1c1934059801e 0x1f343a5873307da 0x165454282d100b2))) (q (q (w 0x3c0088a111c92 0x1661a58019002e 0x1f5c3348be51235 0xf4021859500b2) (w 0x7472486310096 0x3c0088a11063e 0x24e41a58019002e 0x2844724863100a6)) (q (w 0x3c01f80190022 0x18c44a3403f802e 0x445088e49007e 0xfe00b800f0032) (w 0x5a425e805d0b0d 0xfc00180730096 0x284400e8e49007a 0xc7c00b80190022))))) (q (q (q (q (w 0xa7c350403d801e 0x1e2c39989c9064e 0x3a437c403f8f22 0x640088a111c92) (w 0x4600b800f007a 0x5a425e805d0b19 0x4400180730096 0xf40c5800d003a)) (q (w 0x3e00b831f001e 0x3072008c01914b1 0x1aac35686870b6e 0x640088918803b) (w 0x262c078879c8023 0x3540a188a3007b 0x3c00b809b01be 0x3552025c31f0032))) (q (q (w 0x228c09b82d90242 0x3c0a18cb51b96 0x35c4074053802e 0x16602180191bc2) (w 0x5c00780d500a5 0x440258a5501be 0x12e18f80190136 0x5c0078c110285)) (q (w 0x64046809480a7 0x3da02ec017001e 0x22e40f489910852 0x3f4570814f01f6) (w 0x174307855908a6 0x6400780170136 0x372a02ec591063e 0x17543db86a70172)))) (q (q (q (w 0x18440478295019a 0x5c00788a30286 0x1754308829480c3 0x18401e879d0286) (w 0x10c071844b0b22 0x26c008804b00ba 0xc7c00c800f002e 0x6e415087d0807b)) (q (w 0x106c35683731b96 0x38c01e85d701ee 0x26c025805d0086 0xc7c00c800f002e) (w 0x18442688294807b 0x14c2eb86ac80c3 0x5c01e834100c2 0x12c02e844b001e))) (q (q (w 0xd4055403d94aa 0xd63448c1f1316 0xff4264865b1ab5 0x2b8436382b30722) (w 0x228c01a840d0c1e 0xd600b800f0d12 0x1a1c5a184d70155 0x2a7a029cc1f0216)) (q (w 0x2d0c4de82d90cd2 0x14c23884751b96 0x3c308808f0bfe 0x42a02ec591002e) (w 0x2fbc6aa40619a26 0x372c09b82d90242 0x1ae0078017196a 0x264402e83410039))))))))) (q (q (q (q (q (q (q (w 0x5c007803500d6 0xd6565865c803b 0xd202cc8a300b1 0xd6071827b0c46) (w 0xb6401a83411821 0xf400e804300b2 0x3c04d80110096 0x2b6a02cc31f0032)) (q (w 0x23cc01c849f0a32 0xe416c80348073 0x10c07180cd0f02 0x23c30885ff0892) (w 0x4401e804b003a 0xd618f80190136 0x2e5460084cf0ca5 0x1df43dc87710f66))) (q (q (w 0x23cc01c870b093e 0x96c358887d11ee 0x11e02386ac8073 0x11c2388adb1071) (w 0x188c01c82d903a2 0xd041a383430082 0x23c2ff8449006a 0x38c2c886990c22)) (q (w 0x12c01e801d0086 0x3c00b809b0022 0x1fa01ac31f0032 0x22341ca83930f62) (w 0x40c04e872d12c2 0x179c6e582d91a6e 0x38c35886990b5a 0x88418f801d0086)))) (q (q (q (w 0x5c00780f70836 0x741a086ac803b 0x16401a89910bae 0x6400780170136) (w 0xf40258011063e 0x3c2a7828514aa 0x18200ec1a1002e 0x153c00e4035983e)) (q (w 0x26a00ec017001e 0x67c667403981d2 0x37c2de88a319a2 0xe201ece4901aa) (w 0xf400b8019063e 0x7400b800f0032 0x11c56d8d1a807b 0x228c006844b0092))) (q (q (w 0x184404782808083 0x228c05b8bef1322 0x39244f885bd10ca 0x7400b800f0032) (w 0x5540638c64808f 0x11a024c6891146 0xc7c00c803d0072 0x37a01cc01d002e)) (q (w 0x1245b683f70c4a 0x6400e8017001e 0x219201ec03912f2 0x3c0d085bd0082) (w 0xf400c801d002e 0x392402688628083 0x257c24f86250c46 0xb6401e85910082))))) (q (q (q (q (w 0x179c01c88f512f2 0x3c2a7801d00b6 0x5fc00a401d802e 0x175408640158996) (w 0x1a244c586a70073 0x2b200acb6d002a 0x7dc06f85fb0072 0x2abc00e4015802a)) (q (w 0x43445182168073 0x40a01ec9911316 0x32d46e58d5501b2 0x10c11985c30836) (w 0xd43568a6717de 0xe418f801d002a 0xd600b800f0bae 0x7401a85630b0d))) (q (q (w 0x5c0078015007a 0xd600e8019063e 0x146a01ec5870039 0x1ed4724849f0d4a) (w 0x5144a68cb51b96 0x4342ea86a70cd2 0x10c01e85310ace 0x7400a859100a6)) (q (w 0xe418f8017001e 0x22e200ac035025e 0xd400a8563177a 0x24f466a4015803a) (w 0x62c00689f10b7a 0x3944ff8834803b 0x29c59183410fc6 0x2843558e2301a2)))) (q (q (q (w 0xd608580cb01ba 0xdac3e885031aa9 0x10c07186ab0682 0x372c52a82d9006a) (w 0x1a2c00e82851ada 0x17140bf841b0216 0x3540518e4f059e 0x187412380c51c92)) (q (w 0x3c18f80191a2e 0x78a00ec017002a 0x754036806f159a 0x32b42df83b9005a) (w 0x54007801d0b9e 0x3740f2401d802e 0x11846318acd0162 0x114c65888d500ee))) (q (q (w 0x5400b801d0afa 0xcc61481e8803b 0x26442ea8258805b 0xd045f786ad0d56) (w 0x67c180809d1aaa 0x296c52a82d90732 0x39241428d6d1b96 0x7404c80430032)) (q (w 0xc7c00b800f002a 0x7542924035929a 0xd41c685f10de2 0x7400b8015001e) (w 0xc040168d54806b 0x35b46e58a5b14aa 0x5400b80191c92 0x15c65281c6805b)))))) (q (q (q (q (q (w 0x295416c803981c6 0x39244328d6d1b96 0xb40218dd90ab6 0x5418f801901fa) (w 0x2a6a016c035003a 0x372c52d82d90732 0x126429581231ada 0x640168b6108ee)) (q (w 0x114c00e8591002a 0xd4634894d006a 0x47200ec017001e 0xb8416184c9026e) (w 0xa146b68a5b14aa 0x546e58019196a 0x67c52a402d9c92 0xb47248011050a))) (q (q (w 0x5a01ac94d003a 0xf601a800f01e6 0x35ec5f7836b0ad5 0xf400a833c8083) (w 0x24e45f28b24808f 0x11c53d80790c62 0x5400780170032 0x8401e8035003a)) (q (w 0x7600b8019007a 0x32c22c86130131 0x35540198c2903e6 0x23c7248a550602) (w 0x372c6b6894d14b6 0x5c0078015003a 0x18e435d40218032 0x1e443ee80630b06)))) (q (q (q (w 0x221409e80650eea 0xd0c07186231276 0xd616c8399013a 0x26244a187210365) (w 0xd0c1a38035113a 0xe6416c85e7013a 0xf67248a54806b 0x84021825b006a)) (q (w 0x296c1428d6d063e 0x5400e85ad1b96 0x864a68019002e 0x9e4010894d0059) (w 0x8600e8017001e 0xa144a6819f0079 0x3c13c80210022 0x161a00ec01d002e))) (q (q (w 0x297404c40218aa6 0x30a402280cb01fa 0xb62bc81bf0066 0xc0401680390085) (w 0xb640108d6d14aa 0x3c00b831f1b96 0x86008801d002a 0x22bc3f985310c31)) (q (w 0x20c3a187d30552 0x4dc3118d5513b6 0xe6426483010fc2 0xb6465a8d6d14aa) (w 0x3c00e80151b96 0x6404d80210022 0x161a010c1a1063e 0x5c2e78015105e))))) (q (q (q (q (w 0x5600e8021001e 0x5600a8e670039 0x762e7882f0b19 0x180c35683411541) (w 0x23c0858a610baa 0x2d7c0a1866908a6 0x3242ca8023179e 0x296c0398d6d0732)) (q (w 0x5400782071b96 0x8600c831f002e 0x32d46b6818d1389 0x6452d8021009e) (w 0x30418f800f040e 0x542f38d351b96 0x2534724894d002e 0x8e30e80c48043))) (q (q (w 0x34d4008819f0509 0x8400b80150bce 0x2d9c64e40119c92 0x6400880031c92) (w 0x5c00a80210316 0x11640a480768023 0x4040fb8022805b 0x2cc229810b0baa)) (q (w 0x16541038073005a 0x104c0fe89ae8047 0x3b46d384bf05de 0x24089402d8b2a) (w 0x162ca802d000a 0x4400280230135 0x81c00c8021001a 0x5418f8017001e)))) (q (q (q (w 0x5c00780150076 0x29ca004c61f000b 0x392400280190002 0x340028d62801b) (w 0x3e0028996801b 0x2400780f30019 0x2152002c0051ac6 0x6400080051c02)) (q (w 0x36002808a8013 0x2534700800518a5 0x21743188008801f 0x27ea000c0190002) (w 0x3142004c0050032 0x463a98e01000a 0x560028e011199 0x1400c8e010109))) (q (q (w 0x38040174017801e 0x1400a8009002e 0x4408f8009801e 0x4c65b40158002) (w 0x40088009001e 0xee401b8404802f 0x2c946dd853100e2 0x18c446989391292)) (q (w 0x5400b8d6301ea 0x1400c800900f2 0x5600780110002 0x3c59580eb001d) (w 0x4007801500ce 0x46c00440158022 0xe3430b856a802f 0x862e78a7706c6))))))) (q (q (q (q (q (q (w 0x5c01081d50b0d 0x3c0008011002a 0x3c00880010076 0x443188008802b) (w 0x2600a885d0002 0x1f405a400d801a 0x3400c80090023 0xd946bd400d94e2)) (q (w 0x2406980190b7a 0x4007800d000a 0x240c58013003a 0x36007800d0002) (w 0x4e0c580190229 0xd6c09a81050ad5 0x163c69d85bd0126 0x62c0698013001a))) (q (q (w 0x1400c80010012 0x267248001801e 0x1400486310899 0x161bc80018002) (w 0x2004c2e50001 0x95c000400d875e 0x4e1e88000801f 0x200ac79b0001)) (q (w 0xe2c000401787aa 0x761e480008033 0x2010c9450001 0x2d540004023849e) (w 0xbe6848000805b 0x2002c0050599 0x1ec45a400194d2 0x38c3998d51000a)))) (q (q (q (w 0xce6648014800b 0x273201ac7530029 0xde30480bf0cd2 0x5201cc0db0869) (w 0x2a4c00a403b9ac6 0x344ad8d3c807b 0x32dc4a388b5006e 0x7400a807d1992)) (q (w 0xec097803d006a 0xd401d8609071a 0x52006c015129a 0x1fd400a4037929a) (w 0x102006c00d008b 0xa24357881509a6 0x74484894d051e 0x5403e8cb7006a))) (q (q (w 0x13d41018d828083 0xcac15580d10f2a 0x1d0c0a98a9d0072 0x7448488b507da) (w 0x1f444285e70b5a 0x242445a8aee8073 0xa2401c8043003a 0x1f402083a1051e)) (q (w 0x2a4c00a800d006a 0x74664400d802a 0x540068d628073 0x52006c013008a) (w 0xf7c00840398072 0xf400680150072 0xb407f400d802e 0x1fd2008c59500a2))))) (q (q (q (q (w 0x106c2758775000a 0x284419180bd040a 0x10c00680150b2a 0x2fec017805e800b) (w 0x34018821d0056 0x4601480108057 0x1d4c00680e1020d 0xda017c015006e)) (q (w 0xc60068015014a 0x103c00385d31709 0x16540118b9904a2 0x22141148814800f) (w 0x1d2c38386f71276 0x13a43ba807500fa 0x253401980070932 0xc440b82e9000a))) (q (q (w 0x284401780150b7a 0x3400882f10086 0x28440348014800b 0x2415d4007801a) (w 0x2e1408585d3150a 0x1c011857d012e 0x165400880050006 0x4c01a800d002a)) (q (w 0xe00b80151ac6 0x18244318bc110e1 0x60008946800b 0x2a12001c01d0005) (w 0x42a004cb0f0032 0x2400a857d012e 0x4c003800d0b2a 0x1c02a4009806a)))) (q (q (q (w 0x8f40104007802a 0x18240068caf19da 0x6600681068023 0x200dc01b000d) (w 0x2f0449c40018022 0x1fd4304834b00fa 0x5401580430002 0x2400d80110032)) (q (w 0xac0214001800e 0x442c8bc3000a 0x1c00480110032 0xd400680248003) (w 0x1ad2002c009000e 0x1f449c894917ca 0x814196872d149a 0xb4430185d319b2))) (q (q (w 0x199c53086690016 0x13bc0078b1f04a2 0xb406880bd1b8e 0x8c00a80510052) (w 0xfa005c00d0b2a 0x251c2808027051e 0x10c03e8939116a 0x1c00480150016)) (q (w 0x342ca80050002 0xf401a80150fea 0x7c00140018026 0x52000c001002a) (w 0x1be400a400594f6 0x3bc0008005033e 0x39fa002c00d002a 0xc00a807d1b7a)))))) (q (w 0x3bc0008c9d000a 0x5c01d800d002a 0x3a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h7 h55 h59 h61 h95 h97 h103 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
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
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3915,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z914 82),(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z353,Z3987,Z353,Z353⟩,Z1126,(R u55 Z1964 55),Z2997⟩,⟨⟨Z564,Z4062,Z564,Z564⟩,(R u18 Z1302 18),Z2229,Z3462⟩,⟨⟨(R u7 Z729 7),Z4141,(R u7 Z729 7),(R u7 Z729 7)⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,Z1769,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u1 Z423 1),Z4011,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1192,Z2080,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z617 u108 108),(R Z4079 u103 103),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1344,Z2307,Z3546⟩,⟨⟨Z788,Z4158,Z788,Z788⟩,Z1512,(R u34 (R u18 Z2560 18) 34),Z3800⟩⟩,⟨⟨⟨Z194,Z3954,Z194,Z194⟩,(R u82 Z1011 82),(R u98 Z1828 98),(R u55 Z2869 55)⟩,⟨⟨(R Z483 u2 2),Z4028,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1223,(R Z2114 u97 97),Z3222⟩,⟨⟨Z651,(R Z4109 u103 103),Z651,Z651⟩,Z1394,Z2342,Z3613⟩,⟨Z814,Z1545,(R (R Z2642 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨Z281,Z3971,Z281,Z281⟩,(R u18 Z1082 18),Z1905,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z530,Z4045,Z530,Z530⟩,Z1260,(R u98 Z2163 98),Z3333⟩,⟨⟨Z703,Z4125,Z703,Z703⟩,Z1428,Z2368,Z3670⟩,⟨(R u18 (R u1 Z840 1) 18),Z1617,Z2696,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3919,(R u65 Z28 65),(R u65 Z28 65)⟩,Z926,(R u34 Z1723 34),Z2781⟩,⟨⟨(R Z400 u71 71),Z3995,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1977 7) 55),Z3004⟩,⟨⟨Z590,(R Z4067 u103 103),Z590,Z590⟩,(R u82 Z1316 82),Z2235,Z3488⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z4145,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,(R u95 Z1484 95),(R (R (R Z2483 u104 104) u108 108) u111 111),Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3939,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z982 18),Z1792,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u65 Z437 65),Z4015,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1202,Z2089,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z624,Z4087,Z624,Z624⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3560⟩,⟨⟨Z792,Z4162,Z792,Z792⟩,Z1516,(R u98 (R u82 Z2586 82) 98),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3958,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1038,Z1852,(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,Z1227,(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z659,(R Z4113 u103 103),Z659,Z659⟩,Z1400,Z2351,Z3618⟩,⟨Z818,(R u127 (R u95 Z1583 95) 127),Z2652,Z3862⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3975,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1089 18),(R u34 Z1916 34),Z2965⟩,⟨⟨Z539,Z4049,Z539,Z539⟩,Z1274,(R (R Z2193 u47 47) u59 59),Z3384⟩,⟨⟨Z714,Z4129,Z714,Z714⟩,Z1433,Z2374,Z3704⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1629 u31 31) u64 64),(R u55 Z2703 55),Z3900⟩⟩⟩,⟨⟨⟨⟨Z88,Z3925,Z88,Z88⟩,Z950,(R u98 Z1737 98),Z2788⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3999,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,Z1156,Z2020,Z3013⟩,⟨⟨Z597,Z4071,Z597,Z597⟩,(R u82 Z1325 82),Z2242,Z3495⟩,⟨⟨Z780,Z4150,Z780,Z780⟩,Z1500,Z2488,Z3764⟩⟩,⟨⟨⟨Z172,Z3944,Z172,Z172⟩,(R u82 Z997 82),(R u34 Z1800 34),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R u65 Z446 65),Z4019,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1212,Z2096,Z3177⟩,⟨⟨Z630,Z4099,Z630,Z630⟩,Z1369,Z2329,Z3578⟩,⟨⟨Z796,Z4166,Z796,Z796⟩,Z1534,(R u55 Z2601 55),Z3835⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3962,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1059,Z1875,Z2922⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,Z1235,(R u34 Z2132 34),Z3318⟩,⟨⟨Z667,Z4117,Z667,Z667⟩,Z1406,Z2358,Z3633⟩,⟨Z822,(R u127 (R u95 Z1592 95) 127),Z2679,Z3868⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3979,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1107 82),(R u98 Z1936 98),Z2977⟩,⟨⟨Z545,Z4054,Z545,Z545⟩,Z1283,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3424⟩,⟨⟨Z719,Z4133,Z719,Z719⟩,Z1439,Z2378,Z3719⟩,⟨(R u82 Z901 82),(R u95 Z1637 95),Z2732,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3930,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z962,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2795⟩,⟨⟨(R u1 Z411 1),Z4007,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1178 u71 71) u119 119),Z2064,Z3071⟩,⟨⟨(R Z613 u108 108),Z4075,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u82 Z1332 82),(R (R Z2297 u47 47) u61 61),Z3510⟩,⟨⟨Z784,Z4154,Z784,Z784⟩,Z1504,(R Z2538 u97 97),Z3793⟩⟩,⟨⟨⟨Z185,(R Z3949 u103 103),Z185,Z185⟩,(R u82 Z1007 82),(R u34 Z1812 34),(R u55 Z2862 55)⟩,⟨⟨(R u65 Z452 65),Z4024,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1216,Z2103,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z643,(R Z4105 u103 103),Z643,Z643⟩,(R u95 Z1379 95),Z2333,Z3593⟩,⟨Z808,Z1539,Z2624,Z3847⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3966,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1070,Z1898,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,Z1248,(R u98 Z2151 98),Z3324⟩,⟨⟨Z694,Z4121,Z694,Z694⟩,Z1423,Z2363,Z3641⟩,⟨Z830,(R u127 (R u95 Z1598 95) 127),Z2690,Z3876⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3983,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u82 Z1115 82),(R u98 Z1949 98),Z2991⟩,⟨⟨Z554,Z4058,Z554,Z554⟩,(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨⟨Z723,Z4137,Z723,Z723⟩,Z1447,Z2435,Z3733⟩,⟨(R u82 Z907 82),Z1644,(R (R Z2747 u119 119) u125 125),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3916,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1669 1) 34),Z2753⟩,⟨⟨(R u7 Z354 7),Z3988,(R u7 Z354 7),(R u7 Z354 7)⟩,Z1129,(R u55 (R u7 Z1968 7) 55),Z2998⟩,⟨⟨Z565,Z4063,Z565,Z565⟩,(R u18 Z1303 18),Z2230,Z3463⟩,⟨⟨(R u7 Z735 7),Z4142,(R u7 Z735 7),(R u7 Z735 7)⟩,(R u95 Z1475 95),(R (R Z2459 u47 47) u64 64),Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3936,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z971 18),Z1780,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R u1 Z424 1),Z4012,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1197,Z2083,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z618,Z4081,Z618,Z618⟩,Z1355,Z2320,Z3547⟩,⟨⟨Z789,Z4159,Z789,Z789⟩,Z1513,(R u34 (R u18 Z2561 18) 34),Z3813⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3955,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z1012 82),(R u98 Z1829 98),Z2898⟩,⟨⟨(R Z484 u2 2),Z4029,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1224,(R Z2115 u97 97),Z3223⟩,⟨⟨Z653,(R Z4110 u103 103),Z653,Z653⟩,Z1395,Z2343,Z3614⟩,⟨Z815,Z1546,(R (R Z2645 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨Z287,Z3972,Z287,Z287⟩,(R u18 Z1083 18),(R u34 Z1906 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z531,Z4046,Z531,Z531⟩,Z1265,(R Z2166 u108 108),Z3337⟩,⟨⟨Z705,Z4126,Z705,Z705⟩,Z1429,Z2369,Z3690⟩,⟨(R u82 (R u65 Z859 65) 82),Z1618,Z2697,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3922,(R u65 Z29 65),(R u65 Z29 65)⟩,Z935,(R u34 (R Z1729 u2 2) 34),Z2782⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3996,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,(R u55 Z1142 55),Z2013,Z3007⟩,⟨⟨Z593,Z4068,Z593,Z593⟩,(R u82 Z1319 82),Z2236,Z3489⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,(R u95 Z1485 95),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3940,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R (R Z1794 u97 97) u103 103),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u65 Z440 65),Z4016,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1205,Z2091,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z625,Z4091,Z625,Z625⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3572⟩,⟨⟨Z793,Z4163,Z793,Z793⟩,Z1525,(R u98 (R u82 Z2587 82) 98),Z3824⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3959,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1046,Z1854,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z498,Z4033,Z498,Z498⟩,Z1228,(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z663,Z4114,Z663,Z663⟩,Z1401,Z2354,Z3619⟩,⟨Z819,(R u127 (R u95 Z1586 95) 127),Z2668,Z3863⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3976,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1094 18),(R u34 Z1917 34),Z2966⟩,⟨⟨Z542,Z4050,Z542,Z542⟩,Z1277,(R (R Z2195 u47 47) u59 59),Z3385⟩,⟨⟨Z715,Z4130,Z715,Z715⟩,Z1436,Z2375,Z3706⟩,⟨(R u18 Z890 18),(R (R Z1630 u31 31) u64 64),(R u55 Z2704 55),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3926,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,(R u98 Z1739 98),Z2789⟩,⟨⟨(R Z405 u104 104),Z4000,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u95 Z1157 95),Z2029,Z3015⟩,⟨⟨Z599,Z4072,Z599,Z599⟩,(R u82 Z1328 82),Z2243,Z3496⟩,⟨⟨Z781,Z4151,Z781,Z781⟩,Z1501,Z2511,Z3765⟩⟩,⟨⟨⟨Z174,Z3945,Z174,Z174⟩,(R u82 Z998 82),(R u34 Z1802 34),(R u55 Z2829 55)⟩,⟨⟨(R u65 Z447 65),Z4020,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1213,Z2097,Z3196⟩,⟨⟨Z632,Z4101,Z632,Z632⟩,Z1370,Z2330,Z3579⟩,⟨⟨Z797,Z4167,Z797,Z797⟩,Z1535,(R u55 Z2607 55),Z3837⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3963,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1064,Z1886,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z513,(R Z4038 u103 103),Z513,Z513⟩,Z1236,(R u34 Z2135 34),Z3319⟩,⟨⟨Z668,Z4118,Z668,Z668⟩,Z1407,Z2359,Z3635⟩,⟨Z823,(R u127 (R u95 Z1594 95) 127),Z2680,Z3873⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3980,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u82 Z1109 82),(R u98 Z1937 98),Z2978⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,Z1286,(R (R Z2218 u108 108) u111 111),Z3432⟩,⟨⟨Z720,Z4134,Z720,Z720⟩,Z1440,Z2379,Z3722⟩,⟨(R u82 Z902 82),(R u95 Z1638 95),Z2733,(R Z3906 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z963,Z1746,Z2804⟩,⟨⟨(R u1 Z414 1),Z4008,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1182,Z2067,Z3087⟩,⟨⟨(R Z614 u108 108),Z4076,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u82 Z1334 82),(R (R Z2299 u47 47) u61 61),Z3521⟩,⟨⟨Z785,Z4155,Z785,Z785⟩,Z1508,(R Z2539 u97 97),Z3794⟩⟩,⟨⟨⟨Z187,Z3950,Z187,Z187⟩,(R u82 Z1008 82),(R u34 Z1813 34),(R u55 Z2863 55)⟩,⟨⟨Z455,Z4025,Z455,Z455⟩,Z1217,Z2106,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z645,(R Z4106 u103 103),Z645,Z645⟩,Z1381,Z2337,Z3595⟩,⟨Z810,Z1540,Z2630,Z3848⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3967,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1076,(R (R Z1899 u97 97) u103 103),Z2946⟩,⟨⟨Z524,Z4042,Z524,Z524⟩,Z1251,(R u98 Z2152 98),Z3325⟩,⟨⟨Z695,Z4122,Z695,Z695⟩,Z1424,Z2364,Z3642⟩,⟨(R u18 (R u1 Z833 1) 18),(R u127 (R u95 Z1599 95) 127),Z2691,Z3878⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3984,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u82 Z1119 82),(R u98 Z1950 98),Z2992⟩,⟨⟨Z556,Z4059,Z556,Z556⟩,(R u18 Z1293 18),Z2224,Z3452⟩,⟨⟨Z724,Z4138,Z724,Z724⟩,(R (R Z1469 u31 31) u61 61),Z2448,Z3735⟩,⟨(R u82 Z909 82),(R Z1658 u128 128),(R (R Z2748 u119 119) u125 125),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3917,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u34 Z1719 34),Z2773⟩,⟨⟨(R u7 Z363 7),(R Z3993 u103 103),(R u7 Z363 7),(R u7 Z363 7)⟩,(R u55 Z1133 55),(R u55 Z1970 55),Z3001⟩,⟨⟨Z571,Z4064,Z571,Z571⟩,(R u18 Z1305 18),Z2231,Z3465⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4143,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1478,(R (R Z2460 u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3937,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z974 18),Z1781,(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u1 Z426 1),Z4013,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1199,Z2086,Z3112⟩,⟨⟨Z621,Z4083,Z621,Z621⟩,(R Z1362 u31 31),(R (R Z2323 u111 111) u125 125),Z3553⟩,⟨⟨Z790,Z4160,Z790,Z790⟩,Z1514,(R u98 (R u82 Z2577 82) 98),Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3956,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1021,(R u98 Z1841 98),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z486,Z4030,Z486,Z486⟩,Z1225,Z2117,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z654,(R Z4111 u103 103),Z654,Z654⟩,Z1398,Z2344,Z3615⟩,⟨Z816,Z1547,(R (R Z2646 u119 119) u123 123),Z3860⟩⟩,⟨⟨⟨Z288,Z3973,Z288,Z288⟩,(R u18 Z1087 18),(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z532,Z4047,Z532,Z532⟩,Z1268,Z2170,Z3339⟩,⟨⟨Z706,Z4127,Z706,Z706⟩,Z1430,Z2370,Z3697⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1627 u31 31),Z2699,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,Z937,(R u98 Z1735 98),Z2783⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3997,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,(R u55 (R u7 Z1145 7) 55),Z2016,Z3010⟩,⟨⟨Z594,Z4069,Z594,Z594⟩,(R u82 Z1322 82),Z2240,Z3491⟩,⟨⟨Z778,Z4148,Z778,Z778⟩,Z1490,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3942,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R (R Z1795 u97 97) u103 103),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u65 Z441 65),Z4017,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1210,Z2093,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z626,Z4093,Z626,Z626⟩,(R (R Z1367 u31 31) u59 59),(R Z2327 u125 125),Z3574⟩,⟨⟨Z794,Z4164,Z794,Z794⟩,Z1532,Z2594,Z3830⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3960,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1053,Z1866,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4034,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1229,(R u34 Z2128 34),(R Z3229 u128 128)⟩,⟨⟨Z664,Z4115,Z664,Z664⟩,Z1403,Z2356,Z3620⟩,⟨Z820,(R u127 (R u95 Z1588 95) 127),Z2670,Z3864⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3977,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u18 Z1095 18),(R u34 Z1918 34),Z2968⟩,⟨⟨Z543,Z4051,Z543,Z543⟩,Z1280,(R (R Z2196 u47 47) u59 59),Z3412⟩,⟨⟨Z716,Z4131,Z716,Z716⟩,Z1437,Z2376,Z3716⟩,⟨(R u18 Z894 18),(R (R Z1631 u31 31) u64 64),Z2710,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3928 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,Z953,(R u98 Z1740 98),Z2793⟩,⟨⟨Z406,Z4005,Z406,Z406⟩,(R u95 Z1160 95),Z2031,Z3016⟩,⟨⟨Z605,Z4073,Z605,Z605⟩,(R u82 Z1329 82),Z2247,Z3498⟩,⟨⟨Z782,Z4152,Z782,Z782⟩,Z1502,Z2525,Z3773⟩⟩,⟨⟨⟨Z176,Z3946,Z176,Z176⟩,(R u82 Z999 82),(R u34 Z1810 34),Z2859⟩,⟨⟨(R u65 Z449 65),(R Z4022 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,Z2100,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z633,(R Z4103 u103 103),Z633,Z633⟩,(R u95 Z1372 95),Z2331,Z3589⟩,⟨Z805,Z1536,(R u55 Z2613 55),Z3840⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3964,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1065,Z1887,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z518,Z4039,Z518,Z518⟩,Z1239,(R u34 Z2137 34),Z3321⟩,⟨⟨Z670,Z4119,Z670,Z670⟩,Z1412,Z2361,Z3637⟩,⟨Z824,(R u127 (R u95 Z1595 95) 127),Z2681,Z3874⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3981,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u82 Z1113 82),(R u98 Z1938 98),Z2989⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,Z1287,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3437⟩,⟨⟨Z721,Z4135,Z721,Z721⟩,Z1441,Z2380,Z3724⟩,⟨(R u82 Z903 82),(R u95 Z1640 95),Z2736,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3933,(R u1 Z102 1),(R u1 Z102 1)⟩,Z964,Z1751,Z2805⟩,⟨⟨(R u1 Z420 1),Z4009,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1190,Z2070,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z615 u108 108),Z4077,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1337,(R (R Z2300 u47 47) u61 61),Z3524⟩,⟨⟨Z786,Z4156,Z786,Z786⟩,Z1509,(R u34 (R u18 Z2551 18) 34),Z3795⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3951,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),(R u34 Z1815 34),(R u55 Z2865 55)⟩,⟨⟨Z460,Z4026,Z460,Z460⟩,Z1218,Z2109,Z3220⟩,⟨⟨Z646,(R Z4107 u103 103),Z646,Z646⟩,(R u95 Z1384 95),Z2339,Z3596⟩,⟨Z812,Z1541,Z2636,Z3849⟩⟩,⟨⟨⟨Z247,(R Z3969 u103 103),Z247,Z247⟩,(R u18 Z1077 18),(R (R Z1900 u97 97) u103 103),Z2947⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,Z1256,(R u98 Z2160 98),Z3327⟩,⟨⟨Z701,Z4123,Z701,Z701⟩,Z1426,Z2365,Z3644⟩,⟨(R u18 (R u1 Z836 1) 18),(R u95 Z1600 95),Z2692,Z3879⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3985,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u82 Z1120 82),(R Z1955 u104 104),Z2994⟩,⟨⟨Z558,Z4060,Z558,Z558⟩,(R u18 Z1297 18),Z2226,Z3456⟩,⟨⟨Z725,Z4139,Z725,Z725⟩,(R (R Z1470 u31 31) u61 61),Z2450,Z3737⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1663 1) 34),(R Z2749 u119 119),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3918,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u34 Z1720 34),Z2776⟩,⟨⟨Z391,(R Z3994 u103 103),Z391,Z391⟩,(R u55 Z1136 55),(R u55 (R u7 Z1974 7) 55),Z3003⟩,⟨⟨Z588,Z4065,Z588,Z588⟩,(R u18 Z1306 18),Z2233,Z3467⟩,⟨⟨(R u95 Z756 95),Z4144,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1481,(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3938,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),Z1782,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u65 Z434 65),Z4014,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1200,Z2088,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z622,Z4085,Z622,Z622⟩,(R (R Z1363 u31 31) u59 59),(R Z2324 u111 111),Z3559⟩,⟨⟨Z791,Z4161,Z791,Z791⟩,Z1515,(R u98 (R u82 Z2583 82) 98),Z3817⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3957,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1023,(R (R Z1850 u104 104) u108 108),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z489,Z4031,Z489,Z489⟩,Z1226,(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z657,(R Z4112 u103 103),Z657,Z657⟩,Z1399,Z2345,Z3616⟩,⟨Z817,Z1548,Z2647,Z3861⟩⟩,⟨⟨⟨Z293,Z3974,Z293,Z293⟩,(R u18 Z1088 18),(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z536,Z4048,Z536,Z536⟩,Z1271,(R (R Z2191 u47 47) u59 59),Z3341⟩,⟨⟨Z711,Z4128,Z711,Z711⟩,Z1432,Z2371,Z3703⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1628 u31 31) u64 64),Z2700,Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3924,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z940,(R u98 Z1736 98),Z2787⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3998,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,(R u55 (R u7 Z1148 7) 55),Z2019,Z3012⟩,⟨⟨Z596,Z4070,Z596,Z596⟩,(R u82 Z1323 82),Z2241,Z3493⟩,⟨⟨Z779,Z4149,Z779,Z779⟩,(R Z1498 u125 125),(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨Z141,Z3943,Z141,Z141⟩,Z995,Z1799,(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u65 Z443 65),Z4018,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1211,Z2094,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z628,Z4095,Z628,Z628⟩,(R u95 Z1368 95),(R (R Z2328 u111 111) u125 125),Z3575⟩,⟨⟨Z795,Z4165,Z795,Z795⟩,Z1533,(R u55 Z2595 55),Z3833⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3961,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z1867,Z2912⟩,⟨⟨(R Z510 u66 66),Z4035,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1231,(R u34 Z2131 34),Z3317⟩,⟨⟨Z665,Z4116,Z665,Z665⟩,Z1404,Z2357,Z3632⟩,⟨Z821,(R u127 (R u95 Z1589 95) 127),Z2678,Z3866⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3978,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1103 82),(R u34 Z1922 34),Z2969⟩,⟨⟨Z544,(R Z4053 u103 103),Z544,Z544⟩,Z1282,Z2211,Z3417⟩,⟨⟨Z718,Z4132,Z718,Z718⟩,Z1438,Z2377,Z3718⟩,⟨(R u18 (R Z900 u2 2) 18),(R u95 Z1633 95),(R u55 Z2716 55),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3929,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z961,(R u98 Z1742 98),Z2794⟩,⟨⟨(R u1 Z408 1),Z4006,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u95 Z1166 95),Z2034,Z3017⟩,⟨⟨Z612,Z4074,Z612,Z612⟩,(R u82 Z1331 82),Z2276,Z3505⟩,⟨⟨Z783,Z4153,Z783,Z783⟩,Z1503,(R Z2537 u97 97),Z3774⟩⟩,⟨⟨⟨Z184,Z3947,Z184,Z184⟩,(R u82 Z1000 82),(R u34 Z1811 34),(R u55 Z2860 55)⟩,⟨⟨(R u65 Z450 65),Z4023,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,Z2102,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z634,(R Z4104 u103 103),Z634,Z634⟩,(R u95 Z1378 95),Z2332,Z3591⟩,⟨Z807,Z1538,Z2623,Z3841⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3965,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1069,Z1888,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z519,Z4040,Z519,Z519⟩,Z1247,(R u98 Z2148 98),Z3323⟩,⟨⟨Z671,Z4120,Z671,Z671⟩,Z1413,Z2362,Z3639⟩,⟨Z826,(R u127 (R u95 Z1597 95) 127),Z2682,Z3875⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3982,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u82 Z1114 82),(R u98 Z1948 98),Z2990⟩,⟨⟨Z551,Z4057,Z551,Z551⟩,Z1288,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3439⟩,⟨⟨Z722,Z4136,Z722,Z722⟩,Z1442,Z2381,Z3730⟩,⟨(R u82 Z906 82),Z1643,Z2745,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,Z967,Z1763,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u1 Z421 1),Z4010,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1191,Z2076,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z616 u108 108),Z4078,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1341,(R (R Z2302 u47 47) u61 61),Z3525⟩,⟨⟨Z787,Z4157,Z787,Z787⟩,Z1510,(R u34 (R u18 Z2557 18) 34),Z3799⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3952,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),Z1824,(R u55 Z2866 55)⟩,⟨⟨Z472,Z4027,Z472,Z472⟩,Z1222,(R Z2112 u97 97),Z3221⟩,⟨⟨Z648,(R Z4108 u103 103),Z648,Z648⟩,(R Z1391 u123 123),Z2341,Z3602⟩,⟨Z813,Z1542,(R (R Z2641 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨Z275,Z3970,Z275,Z275⟩,(R u18 Z1081 18),(R (R Z1901 u97 97) u103 103),Z2948⟩,⟨⟨Z529,Z4044,Z529,Z529⟩,Z1259,(R u98 Z2161 98),Z3328⟩,⟨⟨Z702,Z4124,Z702,Z702⟩,Z1427,Z2367,Z3656⟩,⟨(R u18 (R u1 Z838 1) 18),Z1606,Z2693,Z3881⟩⟩,⟨⟨⟨(R u7 Z323 7),Z3986,(R u7 Z323 7),(R u7 Z323 7)⟩,(R u82 Z1121 82),(R u55 Z1961 55),Z2995⟩,⟨⟨Z559,Z4061,Z559,Z559⟩,(R u18 Z1299 18),Z2228,Z3460⟩,⟨⟨(R u7 Z726 7),Z4140,(R u7 Z726 7),(R u7 Z726 7)⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3739⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
