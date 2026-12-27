import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2568098 : Store4 := (node (node (node (node (node (lf 155655) (lf 1360112928808026126) (lf 133056209641634) (lf 16643981347)) (node (lf 86871016292486) (lf 35738222026805) (lf 1693419988130267224) (lf 14630600794)) (node (lf 102815008792731) (lf 50033081278475) (lf 3260743) (lf 102815008792731)) (node (lf 106113677910161) (lf 5839151127) (lf 136349106503696) (lf 106113677910161))) (node (node (lf 10134610055) (lf 1466419) (lf 127558517047462) (lf 12482797626)) (node (lf 14161436819) (lf 12953559197) (lf 3293443) (lf 16644874360)) (node (lf 8043618172539944263818) (lf 14027432077) (lf 3375457) (lf 8043618172539944263818)) (node (lf 10773348927599370633250) (lf 53332287332377) (lf 136349643374616) (lf 10773348927599370633250))) (node (node (lf 10403045515) (lf 16443154611) (lf 62129722712109) (lf 15369502784)) (node (lf 118208171548823) (lf 696393) (lf 3162407) (lf 118208171548823)) (node (lf 88521357615247) (lf 62128917192777) (lf 3375473) (lf 88521357615247)) (node (lf 1384489) (lf 1558296054712647754) (lf 10603487262) (lf 1384489))) (node (node (lf 25840603766799) (lf 2039977) (lf 134156727894194) (lf 827470)) (node (lf 14563942553) (lf 7047028807) (lf 3506491) (lf 14563942553)) (node (lf 53328528793617) (lf 1089990970819895442) (lf 3383707) (lf 53328528793617)) (node (lf 94569476931722) (lf 121510733455517) (lf 1335342) (lf 94569476931722)))) (node (node (node (lf 1204359) (lf 35737416622121) (lf 1876195) (lf 548910)) (node (lf 7674638256168252850316) (lf 106115557187765) (lf 16712016089) (lf 827488)) (node (lf 102814874558603) (lf 13691871370) (lf 3408207) (lf 102814874558603)) (node (lf 864779649745649816) (lf 119311441649815) (lf 10200924184) (lf 864779649745649816))) (node (node (lf 13355901063) (lf 12550840499) (lf 16712016073) (lf 12483035194)) (node (lf 99516339658901) (lf 1581121) (lf 3547567) (lf 16241279088)) (node (lf 121506840682651) (lf 8707854109071898132620) (lf 3514795) (lf 121506840682651)) (node (lf 1417385) (lf 136903762043093) (lf 102265050841116) (lf 1417385))) (node (node (lf 13624369291) (lf 16443220149) (lf 1657386792527921232) (lf 136352327729216)) (node (lf 10671546515) (lf 1876169) (lf 3309867) (lf 10671546515)) (node (lf 87971601793166) (lf 63228026183699) (lf 3539313) (lf 87971601793166)) (node (lf 11342766217) (lf 121510733439179) (lf 105563719991326) (lf 11342766217))) (node (node (lf 43432789794827) (lf 1116998272785121432) (lf 16712114419) (lf 16241279054)) (node (lf 32437673631771) (lf 15638012103) (lf 3375425) (lf 32437673631771)) (node (lf 35736342732817) (lf 14564368595) (lf 10939924496) (lf 35736342732817)) (node (lf 11611234445) (lf 14832803997) (lf 639011) (lf 11611234445)))) (node (node (node (lf 1335443) (lf 62125695688721) (lf 1908963) (lf 786478)) (node (lf 3422773267) (lf 103916399665309) (lf 16376365244) (lf 16241279072)) (node (lf 120407194820755) (lf 7315497035) (lf 3277139) (lf 120407194820755)) (node (lf 417827) (lf 972895731106496662) (lf 10201186328) (lf 417827))) (node (node (lf 92919001391241) (lf 16308986035) (lf 59930564976683) (lf 12483166266)) (node (lf 17044108140563) (lf 175926222913568) (lf 3408159) (lf 17044108140563)) (node (lf 8117414157133615939724) (lf 1504245711217672206) (lf 3211625) (lf 8117414157133615939724)) (node (lf 1876141) (lf 136903762043033) (lf 117658213859356) (lf 1876141))) (node (node (lf 95117487743115) (lf 11946737814) (lf 7718330451) (lf 786499)) (node (lf 118208171532423) (lf 125358554317000) (lf 3457327) (lf 118208171532423)) (node (lf 18144022470681) (lf 118211795902611) (lf 3277175) (lf 18144022470681)) (node (lf 1908905) (lf 120960977551514) (lf 119857371365406) (lf 1908905))) (node (node (lf 43433863536647) (lf 1414163272302936090) (lf 16712114357) (lf 14362124374)) (node (lf 50029859659795) (lf 15638143177) (lf 3178821) (lf 50029859659795)) (node (lf 53328528744465) (lf 14832836821) (lf 9664225296) (lf 53328528744465)) (node (lf 12684992653) (lf 53332555800609) (lf 14631067738) (lf 12684992653)))) (node (node (node (lf 4764852231) (lf 106114751766673) (lf 1859783) (lf 917550)) (node (lf 12013723795) (lf 12685107357) (lf 3162371) (lf 1876080)) (node (lf 120409073868947) (lf 15906480331) (lf 3473755) (lf 120409073868947)) (node (lf 1466531) (lf 66526963769431) (lf 15369175064) (lf 1466531))) (node (node (lf 1812062219) (lf 4094074931) (lf 1630362445917274154) (lf 12885540928)) (node (lf 10268893331) (lf 581699) (lf 3522847) (lf 10268893331)) (node (lf 1288047087694594070) (lf 62128917192783) (lf 3506539) (lf 1288047087694594070)) (node (lf 1324080283297005574) (lf 977398781112287384) (lf 10469851164) (lf 1324080283297005574))) (node (node (lf 95118293082253) (lf 1581225) (lf 134706483716307) (lf 16643981379)) (node (lf 1253401) (lf 118210990497927) (lf 3309875) (lf 1253401)) (node (lf 18144022437905) (lf 133605092909203) (lf 3449251) (lf 18144022437905)) (node (lf 58827831861259) (lf 53332555817037) (lf 10604118046) (lf 58827831861259))) (node (node (lf 87420906365063) (lf 103366643826842) (lf 942167) (lf 133055269191766)) (node (lf 50031738707987) (lf 1663051) (lf 3293509) (lf 50031738707987)) (node (lf 88521357631633) (lf 5973401683) (lf 9664462864) (lf 88521357631633)) (node (lf 26941189349391) (lf 1585320401323032608) (lf 917539) (lf 26941189349391))))) (node (node (node (node (lf 548871) (lf 1450033) (lf 827491) (lf 16644333688)) (node (lf 6493974569610265067656) (lf 35738222026781) (lf 136905641238745) (lf 14630649946)) (node (lf 120407194837147) (lf 58829174300683) (lf 3293511) (lf 120407194837147)) (node (lf 88521223381137) (lf 5839052823) (lf 85772107743256) (lf 88521223381137))) (node (node (lf 11208351879) (lf 63225878454323) (lf 1908841) (lf 12482887738)) (node (lf 7748434236364146507923) (lf 12685058205) (lf 3326211) (lf 917610)) (node (lf 8043618171440365453450) (lf 15906611405) (lf 3408225) (lf 8043618171440365453450)) (node (lf 1384611) (lf 66526963769417) (lf 86871887822876) (lf 1384611))) (node (node (lf 11476787339) (lf 1548469) (lf 13429720636300764741676) (lf 12885770304)) (node (lf 10268893319) (lf 11953940565911115726914) (lf 3211559) (lf 10268893319)) (node (lf 720663361889681550) (lf 62128917192721) (lf 3457393) (lf 720663361889681550)) (node (lf 3288670247) (lf 1558296054712647706) (lf 10940039198) (lf 3288670247))) (node (node (lf 43432789811215) (lf 2039961) (lf 134156727763122) (lf 1876046)) (node (lf 14563877001) (lf 7047159881) (lf 3522875) (lf 14563877001)) (node (lf 53330676293663) (lf 1744981) (lf 83572547584016) (lf 53330676293663)) (node (lf 4094042157) (lf 14832853197) (lf 12483584058) (lf 4094042157)))) (node (node (node (lf 1335431) (lf 62125695688745) (lf 1908965) (lf 639022)) (node (lf 7674638256168252850312) (lf 106115557187757) (lf 136905574121688) (lf 1876064)) (node (lf 120407060603019) (lf 14631395466) (lf 3457359) (lf 120407060603019)) (node (lf 864779649611399312) (lf 118211661586583) (lf 102264782405656) (lf 864779649611399312))) (node (node (lf 13356032135) (lf 16308936883) (lf 16712016041) (lf 12483076154)) (node (lf 117108525703317) (lf 175926223011888) (lf 3162383) (lf 16643981424)) (node (lf 6936696433977169445004) (lf 1504246261309063238) (lf 3539297) (lf 6936696433977169445004)) (node (lf 1482921) (lf 119311441764505) (lf 105563585773596) (lf 1482921))) (node (node (lf 13624500363) (lf 1466535) (lf 1657386792527724592) (lf 639043)) (node (lf 118208171532435) (lf 1745101) (lf 3326251) (lf 118208171532435)) (node (lf 87971601760398) (lf 102158438002440724053245970) (lf 3539315) (lf 87971601760398)) (node (lf 1450153) (lf 121510733439131) (lf 10603749406) (lf 1450153))) (node (node (lf 43433863536651) (lf 1531963) (lf 16443662549) (lf 16643981390)) (node (lf 50029859676187) (lf 13490512009) (lf 3473729) (lf 50029859676187)) (node (lf 53328528777233) (lf 14832804051) (lf 9664053264) (lf 53328528777233)) (node (lf 15906218155) (lf 14832738461) (lf 1335374) (lf 15906218155)))) (node (node (node (lf 89070240874630) (lf 62126769446957) (lf 15638225095) (lf 827438)) (node (lf 5570256915) (lf 12685107381) (lf 15839494332) (lf 16643981408)) (node (lf 102815008776331) (lf 7315628109) (lf 3342675) (lf 102815008776331)) (node (lf 811043) (lf 118761685827734) (lf 117657945423896) (lf 811043))) (node (node (lf 110511187435657) (lf 16308920467) (lf 58830516477995) (lf 133053390143546)) (node (lf 17044108140551) (lf 12953559201) (lf 3440927) (lf 17044108140551)) (node (lf 8117414155484147122316) (lf 1712209) (lf 3359083) (lf 8117414155484147122316)) (node (lf 1876149) (lf 136903762026649) (lf 119857237147676) (lf 1876149))) (node (node (lf 112709673787531) (lf 1581237) (lf 7718330419) (lf 868419)) (node (lf 14429708439) (lf 1630279) (lf 3506479) (lf 14429708439)) (node (lf 18144022470673) (lf 133605361361107) (lf 3309943) (lf 18144022470673)) (node (lf 15637749897) (lf 120410617757850) (lf 10603986974) (lf 15637749897))) (node (node (lf 43433863667727) (lf 1414162721943142426) (lf 9150688575524852891828) (lf 15369683030)) (node (lf 32437673615371) (lf 14564270217) (lf 3195205) (lf 32437673615371)) (node (lf 53330676293657) (lf 16443449557) (lf 9664315408) (lf 53330676293657)) (node (lf 15906349229) (lf 1585320401323098192) (lf 786467) (lf 15906349229)))) (node (node (node (lf 9597689991) (lf 106114751733905) (lf 1859751) (lf 16241279022)) (node (lf 14161207443) (lf 12953559221) (lf 3187075) (lf 16241279077)) (node (lf 120409073868939) (lf 13758980237) (lf 3490139) (lf 120409073868939)) (node (lf 1859747) (lf 53332287348761) (lf 10201415704) (lf 1859747))) (node (node (lf 10403029131) (lf 4094074901) (lf 1630361895557480490) (lf 117660629778496)) (node (lf 118207768879251) (lf 614467) (lf 3178789) (lf 118207768879251)) (node (lf 1288047087694594062) (lf 53331750412305) (lf 3539307) (lf 1288047087694594062)) (node (lf 11342766215) (lf 1117012018828214424) (lf 10469900316) (lf 11342766215))) (node (node (lf 112710479126669) (lf 1581209) (lf 134706483585203) (lf 14362001486)) (node (lf 10330573015638421454868) (lf 14430036103) (lf 3359035) (lf 10330573015638421454868)) (node (lf 35736342749209) (lf 133605361344659) (lf 3187075) (lf 35736342749209)) (node (lf 90067113590792198824411146) (lf 53332555816989) (lf 133051511095326) (lf 90067113590792198824411146))) (node (node (lf 79174434898054) (lf 103366643761306) (lf 205616728391766) (lf 136353804124246)) (node (lf 50031738707979) (lf 50033081294923) (lf 3342661) (lf 50031738707979)) (node (lf 106113677910173) (lf 5973401671) (lf 9664544784) (lf 106113677910173)) (node (lf 1360113478899417126) (lf 1585320401054597152) (lf 1335408) (lf 1360113478899417126))))) (node (node (node (node (lf 9518817198302440800262) (lf 35737416622125) (lf 860261) (lf 12482723886)) (node (lf 7674566190327676371080) (lf 33539064504349) (lf 16712114409) (lf 133055537627226)) (node (lf 102814874558611) (lf 120410282221707) (lf 3342663) (lf 102814874558611)) (node (lf 106113677893777) (lf 119311441748167) (lf 86871619387416) (lf 106113677893777))) (node (node (lf 13355835527) (lf 63225878437907) (lf 66528037642313) (lf 117660227125306)) (node (lf 86321931657363) (lf 12684992669) (lf 3482023) (lf 16241279082)) (node (lf 8043618172539877081226) (lf 14832738445) (lf 3473761) (lf 8043618172539877081226)) (node (lf 1417379) (lf 53332287234073) (lf 10940022812) (lf 1417379))) (node (node (lf 13624270987) (lf 1482901) (lf 15906480301) (lf 12885819456)) (node (lf 118207768879239) (lf 1679561) (lf 3309863) (lf 118207768879239)) (node (lf 720663361889681550) (lf 1728595) (lf 3482023) (lf 720663361889681550)) (node (lf 7046766631) (lf 1558296054712582170) (lf 10603577374) (lf 7046766631))) (node (node (lf 43433863553039) (lf 12953493657) (lf 133605831098546) (lf 868430)) (node (lf 7969714099905612644488) (lf 14027399367) (lf 3326269) (lf 7969714099905612644488)) (node (lf 35736342732825) (lf 6241853525) (lf 85771570872336) (lf 35736342732825)) (node (lf 11879686315) (lf 121510733389981) (lf 12886237248) (lf 11879686315)))) (node (node (node (lf 1204363) (lf 35737416622097) (lf 1941733) (lf 14362001454)) (node (lf 7674638256168252833928) (lf 106115557187741) (lf 16376496348) (lf 868448)) (node (lf 120409073885339) (lf 1679437) (lf 3490127) (lf 120409073885339)) (node (lf 319523) (lf 118761685926086) (lf 105563317338136) (lf 319523))) (node (node (lf 7305658333200028598407) (lf 102816485367955) (lf 1117020815994978472) (lf 15369453626)) (node (lf 954862087250813074) (lf 175926223011872) (lf 3424537) (lf 136355683172466)) (node (lf 8117288054694580748428) (lf 1504246261309063182) (lf 3309923) (lf 8117288054694580748428)) (node (lf 1876137) (lf 136903762043081) (lf 10469531676) (lf 1876137))) (node (node (lf 7453250302387237781643) (lf 1466519) (lf 1657386792259289136) (lf 14362001475)) (node (lf 14429642899) (lf 1876173) (lf 3359023) (lf 14429642899)) (node (lf 87421510402190) (lf 120410953392339) (lf 3162487) (lf 87421510402190)) (node (lf 11879653513) (lf 120960977617098) (lf 10603839518) (lf 11879653513))) (node (node (lf 25840603750407) (lf 33539064422427) (lf 16443662517) (lf 119861129461846)) (node (lf 50031738724379) (lf 14564335817) (lf 3506497) (lf 50031738724379)) (node (lf 53330676293661) (lf 16443416787) (lf 102264245534736) (lf 53330676293661)) (node (lf 12685025453) (lf 995415378645057692) (lf 14362001443) (lf 12685025453)))) (node (node (node (lf 1543626759) (lf 62126769446953) (lf 1908935) (lf 1876014)) (node (lf 10403094675) (lf 103916399599773) (lf 134156258083004) (lf 1876074)) (node (lf 120407194820747) (lf 14027432139) (lf 3359067) (lf 120407194820747)) (node (lf 1368227) (lf 118211594469526) (lf 119856968712216) (lf 1368227))) (node (node (lf 900812294652502150) (lf 133603213598867) (lf 1630362445917470794) (lf 136351925076026)) (node (lf 47830836387863) (lf 12953460897) (lf 3473695) (lf 47830836387863)) (node (lf 8117414157133615890572) (lf 53331750412365) (lf 3391851) (lf 8117414157133615890572)) (node (lf 1026919682631073954) (lf 136903761928345) (lf 10469769244) (lf 1026919682631073954))) (node (node (lf 95118293049483) (lf 1482905) (lf 7718199347) (lf 917571)) (node (lf 14429642887) (lf 12027664485213765386246) (lf 3522863) (lf 14429642887)) (node (lf 35736342749213) (lf 133605361377491) (lf 3342711) (lf 35736342749213)) (node (lf 1400875) (lf 1810525) (lf 15369224222) (lf 1400875))) (node (node (lf 81605370723237347941498886) (lf 103916399648939) (lf 991347) (lf 14362165334)) (node (lf 50029859659787) (lf 15638012041) (lf 3227973) (lf 50029859659787)) (node (lf 53330676293649) (lf 16443482325) (lf 117657408552976) (lf 53330676293649)) (node (lf 15906218125) (lf 12986944727638820388896) (lf 1335392) (lf 15906218125)))) (node (node (node (lf 11208302727) (lf 105564995944616) (lf 15235342503) (lf 16643981358)) (node (lf 12013756563) (lf 106115557073053) (lf 3195139) (lf 16242221170)) (node (lf 8043492070650799079562) (lf 14832771277) (lf 3539291) (lf 8043492070650799079562)) (node (lf 434211) (lf 66526426882073) (lf 10201464856) (lf 434211))) (node (node (lf 11476770955) (lf 1482931) (lf 1941613) (lf 119859653066816)) (node (lf 87421443301511) (lf 680003) (lf 3195173) (lf 87421443301511)) (node (lf 1288047087694561294) (lf 62127843434513) (lf 3244397) (lf 1288047087694561294)) (node (lf 1384615) (lf 1794139) (lf 133051376877596) (lf 1384615))) (node (node (lf 112711552868493) (lf 2040001) (lf 133605898215603) (lf 14630469710)) (node (lf 119307280490633) (lf 1646665) (lf 3391803) (lf 119307280490633)) (node (lf 53328528793625) (lf 981902380739747986) (lf 3219847) (lf 53328528793625)) (node (lf 90068884532266470469812234) (lf 53332555702301) (lf 136350046027806) (lf 90068884532266470469812234))) (node (node (lf 86871083442314) (lf 102816283967642) (lf 2039929) (lf 14630518874)) (node (lf 87421711769747) (lf 58829174317131) (lf 3162439) (lf 87421711769747)) (node (lf 88521357598865) (lf 5973401623) (lf 9664593936) (lf 88521357598865)) (node (lf 1360113478899417102) (lf 1859683) (lf 16241279011) (lf 1360113478899417102))))) (node (node (node (node (lf 1138823) (lf 62125695688749) (lf 893029) (lf 12885426222)) (node (lf 7674638247921714299016) (lf 11658617006051033448476) (lf 16712114393) (lf 136354072559706)) (node (lf 120407060603027) (lf 14631403723) (lf 3359055) (lf 120407060603027)) (node (lf 725166411895472272) (lf 119311441748119) (lf 10939990040) (lf 725166411895472272))) (node (node (lf 11208417415) (lf 11289920812058490978322) (lf 13282196222757233557544) (lf 119859250413626)) (node (lf 117108257235091) (lf 7084401006900703232156) (lf 3514795) (lf 16643981418)) (node (lf 1286173) (lf 15906480269) (lf 3490145) (lf 1286173)) (node (lf 1482915) (lf 66526963769369) (lf 10469359644) (lf 1482915))) (node (node (lf 11476885643) (lf 2007221) (lf 130307430383788) (lf 133053792796736)) (node (lf 14429659287) (lf 1745097) (lf 3326247) (lf 14429659287)) (node (lf 87971601793174) (lf 63228026200147) (lf 3506545) (lf 87971601793174)) (node (lf 1384615) (lf 1558295504352788506) (lf 102265185058846) (lf 1384615))) (node (node (lf 25840603750411) (lf 12953395353) (lf 2007157) (lf 917582)) (node (lf 1269787) (lf 14564270279) (lf 3350935) (lf 1269787)) (node (lf 53328528777241) (lf 6241820693) (lf 86871082516496) (lf 53328528777241)) (node (lf 12684992683) (lf 14832853149) (lf 1335363) (lf 12684992683)))) (node (node (node (lf 1335435) (lf 62126769446959) (lf 2007269) (lf 14630469678)) (node (lf 3422740499) (lf 12953559227) (lf 16376496316) (lf 917600)) (node (lf 102815008776339) (lf 6241755211) (lf 3539279) (lf 102815008776339)) (node (lf 352291) (lf 118761685926038) (lf 10201096216) (lf 352291))) (node (node (lf 84122371432583) (lf 12550824083) (lf 59930565173323) (lf 12483117114)) (node (lf 1237015) (lf 1441187618913386528) (lf 3359007) (lf 1237015)) (node (lf 8117414157133615939732) (lf 1504246261309030414) (lf 3178857) (lf 8117414157133615939732)) (node (lf 1482925) (lf 119311441666201) (lf 10469621788) (lf 1482925))) (node (node (lf 86321394720907) (lf 1368215) (lf 1990771) (lf 14630469699)) (node (lf 10671546503) (lf 1876181) (lf 3408175) (lf 10671546503)) (node (lf 1318945) (lf 133605092925651) (lf 3252619) (lf 1318945)) (node (lf 1384585) (lf 120960977617050) (lf 117658348077086) (lf 1384585))) (node (node (lf 43432789794823) (lf 1414163272303001642) (lf 16712114389) (lf 14362083414)) (node (lf 32437673615379) (lf 14027399305) (lf 3522881) (lf 32437673615379)) (node (lf 35736342700049) (lf 14295916693) (lf 105562780467216) (lf 35736342700049)) (node (lf 15906250925) (lf 53332555800657) (lf 14362632278) (lf 15906250925)))) (node (node (node (lf 2617368583) (lf 62126769446929) (lf 1908903) (lf 868398)) (node (lf 10403111059) (lf 12685107373) (lf 134156258083004) (lf 917605)) (node (lf 120409073901723) (lf 14832738507) (lf 3391835) (lf 120409073901723)) (node (lf 1400995) (lf 1777753) (lf 10201333784) (lf 1400995))) (node (node (lf 1138699) (lf 8929061900174174208146) (lf 1630362445917470762) (lf 12885450816)) (node (lf 87421443301523) (lf 106115489988768) (lf 3490079) (lf 87421443301523)) (node (lf 1302559) (lf 53331750412361) (lf 3457387) (lf 1302559)) (node (lf 1368103) (lf 1117012018962530504) (lf 15369207836) (lf 1368103))) (node (node (lf 112710479093899) (lf 2039989) (lf 13651113095330339110962) (lf 16241279043)) (node (lf 7895918115861830975622) (lf 14430052551) (lf 3162419) (lf 7895918115861830975622)) (node (lf 53328528793629) (lf 120410953375891) (lf 3424633) (lf 53328528793629)) (node (lf 58827831894059) (lf 53332555817045) (lf 10604068894) (lf 58827831894059))) (node (node (lf 87420906365067) (lf 103366643826858) (lf 991319) (lf 14362214486)) (node (lf 50031738740763) (lf 8560262142083443769480) (lf 3260741) (lf 50031738740763)) (node (lf 88521357631641) (lf 1761367) (lf 119856431841296) (lf 88521357631641)) (node (lf 8707709976289488486540) (lf 1585320401323098144) (lf 1335402) (lf 8707709976289488486540)))) (node (node (node (lf 13355786375) (lf 97318323159184) (lf 1630375) (lf 105565599039546)) (node (lf 14161240211) (lf 12953559213) (lf 3260675) (lf 16643981413)) (node (lf 8043618172539944263826) (lf 15906513101) (lf 3318163) (lf 8043618172539944263826)) (node (lf 434217) (lf 66526963769429) (lf 133051108442136) (lf 434217))) (node (node (lf 13624254603) (lf 12685058227) (lf 62129722712141) (lf 12885688384)) (node (lf 10671562903) (lf 811075) (lf 3309861) (lf 10671562903)) (node (lf 88521357615255) (lf 62128917192781) (lf 3285391) (lf 88521357615255)) (node (lf 1368199) (lf 51133398212635) (lf 136349911810076) (lf 1368199))) (node (node (lf 1171471) (lf 1384601) (lf 134156727894226) (lf 786510)) (node (lf 14563877013) (lf 5973286983) (lf 3473723) (lf 14563877013)) (node (lf 35736342749201) (lf 1089988771796639890) (lf 3416479) (lf 35736342749201)) (node (lf 102815948431499) (lf 14832853205) (lf 376867) (lf 102815948431499))) (node (node (lf 86871083442310) (lf 1548349) (lf 8121032793) (lf 15369715802)) (node (lf 87421711769739) (lf 58829979639883) (lf 3211591) (lf 87421711769739)) (node (lf 106113677910169) (lf 5839151175) (lf 133050571571216) (lf 106113677910169)) (node (lf 1360113478899384334) (lf 13060808269526108487714) (lf 16241680498) (lf 1360113478899384334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1842357c3550719 0x181a358c5790422 0x15ba359c211042e 0x1ace359856b041e) (w 0xb4235ac3390655 0x158425746b785da 0x13a235cc4e9095f 0xe9c2ce46bb8ac2)) (q (w 0x4e235ec6ab0d1e 0x25c13c46bf81ee 0x13be25484ee8d83 0x129c27646c38562) (w 0x155a362c4b70562 0x3dc31445578ab2 0x1b2617683ba8d8f 0x1332365c3af05a1))) (q (q (w 0x58c1fd46cd8ac2 0x1b4625785208d9f 0x158426d46d3827a 0x133635d84cc89b7) (w 0x1ada35dc3550799 0x15842a046d5862a 0x12e625484b88daf 0x110c27a854f0a79)) (q (w 0x8c413b44438586 0x14f610782b089eb 0x153e34183db0b75 0x1b6626885450969) (w 0x1aaa36dc2830b75 0x11dc34946dd88ee 0x1b8623b86488dbf 0x4ea371c0c50725)))) (q (q (q (w 0x11dc30646e581ee 0x75c0fe46e78c3a 0x1bae2e285c70dd3 0x57e0b1815f0af1) (w 0x4a376c4e90561 0x135a377c199046a 0x68411384bb0ab6 0x1bc6069814c89af)) (q (w 0xe4a00ec01d0069 0xe4a379c2e505da 0x1b6409d46f5883e 0x79c0f5848e8def) (w 0x1bee26d84e88df3 0x4f237ec46908c5 0x187a37fc2af0d72 0x51a380c2a10532))) (q (q (w 0x1c0e2e2860d0182 0x4a382c0bf028d 0x14a429347078bde 0xfe4385c4ed0e13) (w 0x1514285470d855e 0x134c294850c8a17 0x1c3e36883f88a1b 0x148428ac5610a29)) (q (w 0x1c4e25384e08e23 0x146a26ec55f09b9 0x17c400947138e26 0x17962f280128be3) (w 0x4a2fac5f50025 0x7bc15b45e38bc6 0x1b2a38ac29f0926 0x1c2c15746cb8756))))) (q (q (q (q (w 0x134625284d08e2f 0x47a38cc4eb03fe 0x123208fc121001a 0x1352090c40d081e) (w 0xf8c16844d58952 0x12de25384b68e37 0xfe236fc6df0cdd 0x6d2253c4a70a4e)) (q (w 0xb0a2f7c6730bde 0x103c247471d89e2 0x11dc31a471f881a 0x11dc2ee47218c4a) (w 0x2dc0a347238b9e 0x103c2304725821e 0x1ca6021827c8e4f 0x942395c6cd0a41))) (q (q (w 0x1182396c1950332 0x1c64157472f88d2 0x1cce08881468e63 0x148439ac5610a0d) (w 0x145a39cc32f0e6f 0x11a4245473b8abe 0x1cfe28584b48e7b 0x4f23a0c13d065e)) (q (w 0x178400947438d8a 0x1cb639680128e8b 0x4a3a3c50b065d 0x103c22f45eb8bd6) (w 0xd441c747498812 0x8a413b474b8756 0x12942a1474d8512 0x18341cc861c8e9f)))) (q (q (q (w 0x14ce2b085328ea3 0x20a2b0c7190561 0x51a01ec03d0086 0x1d56060875382ee) (w 0xf3c1e983170611 0x1d6611782788eaf 0x4a17bc1d105ed 0x9e23adc0d10196)) (q (w 0x1d7e11e875d8486 0x12ec3b0c55b0931 0xaba3b1c1a1000a 0x123b2c1fd099a) (w 0x17d224cc49b0932 0x157c267449b8222 0x1da637d82ac8ecf 0x187237dc6fb04e1))) (q (q (w 0x138a3b5c63503ae 0x1b5c28344a98952 0x150c25284ea89c7 0x141e1ef871a894b) (w 0x14da2a1c37308e5 0x10e226fc4df0a8a 0x137c138453783ae 0x157c29a44df8872)) (q (w 0x1b5e21e84928a8b 0x9f229ac7670a69 0x8342be471b822e 0x1db610787678c32) (w 0xf4a3b3c6b30ecd 0xac1ca476f86aa 0xdc41684027804e 0xc74379838f0ee3)))))) (q (q (q (q (q (w 0xdcc17982d08de7 0x1dd60f682a68ee7 0x9a23bbc22104a1 0x75c30f47798352) (w 0x161e2c380128ef7 0xb0c002876109e1 0x68e0d1801289e3 0x9423b0c0770291)) (q (w 0x8c413e477d8462 0x1e0613f84928eff 0xfea3c1c71707ed 0x14a42a347858686) (w 0x1e261aa838e8f0f 0x117a371c6cb0dc5 0x744245478b86ea 0x4e436883f68f1b))) (q (q (w 0x1e3e1e680e707aa 0xf3a3c8c3550ede 0x11923c9c3d3062e 0x157c25847958462) (w 0xbec18084f08abf 0xf3402483088f2f 0x116c2394799879e 0x1cdc1f9479b8482)) (q (w 0xd23cec339065a 0x73c00fc01f05d6 0x145e2af851685d7 0x157e07b83c50d7e) (w 0x1e7e17f80eb0789 0x4ec3d0c6d107f5 0x1e96031833b0f47 0xd23d3c0e90271)))) (q (q (q (w 0x6e04680890036 0x1ea61e1871107ed 0x1182293c7870a4d 0x5f40a147878462) (w 0x1cdc19547ab80ee 0x9fc13d47ad87f6 0x1ec619c84488f5f 0x16223d9c3390c31)) (q (w 0xa642d347b582ba 0x13ee27d82c28f6f 0x4e23dcc33307f1 0xa41c747bb8da2) (w 0x149c1f947bd871a 0x138c22447bf8892 0x1f0e19c86b50f83 0xfe23e2c3390895))) (q (q (w 0x98c2c447c78e22 0x1f2e13d86048f93 0x12323e6c39b0f91 0x1ed42e247cf88d2) (w 0x1f4607b82728f6b 0xeea3e9c0f70789 0x1f561c68395018e 0x4a27cc4f90585)) (q (w 0x1d6c0a580fd00f2 0x17142d3856b01fe 0x58c0b681750e06 0x17861bb85e1029e) (w 0xcb4381c73707f1 0x3ac3db86048eb7 0x1ce41fd47b781ee 0x146e294851a8e73))))) (q (q (q (q (w 0x52a294c3d50919 0x4ea3ebc1470082 0xb4c19747d980c6 0x760e4801c8fb7) (w 0x11ca0e4c199046d 0x66c2004237881e 0x7860cb81e08803 0x10b2223c40d088d)) (q (w 0xaa43b3442d8816 0x1d9e207877288e7 0x1e6a2a1c40f0a85 0xae416a4773881e) (w 0x7760c781dc85ab 0x89a213c405084d 0xaf41a542278322 0x63e0c781da8697))) (q (q (w 0xffa0c6c18d0371 0x2ec3a541938326 0x76e0c884d68373 0x121ffc2bb0f2d) (w 0x128c00244a18942 0x127624e80048947 0x682002c49f0009 0x12f40d0449f8976)) (q (w 0x68625f81a08977 0xb0a25ec4f30585 0x154423d42c389ee 0x135e2a9847a897f) (w 0x11ea279c55508f5 0x1564256447b8a9a 0x13de2ad84fc895b 0x1302255c55b0955)))) (q (q (q (w 0x156c23d44c18ab6 0x12762ae849c88f7 0x12f225dc55d0975 0x14fc28044bd8aba) (w 0x1629f800489fb 0x140a161c53f0585 0x147c25045018a3e 0x13e628f84f88943)) (q (w 0x132a263c4e7098d 0x139c27244cb89ce 0x128e27384a289cb 0x4a0cac1950025) (w 0x66c00941a7834e 0x65e0cb80128337 0x4a0ccc1990025 0x179c00941a5834a))) (q (q (w 0x140e2e1801289cf 0x4a28fc5ff0025 0x1694009453f8bf6 0x154630180128a9b) (w 0x4a2a9c5f70025 0x2c0da40138ad2 0x3e00781b48017 0x64a008c0110369)) (q (w 0x10020c9c403057e 0xdb43b941b58812 0x15560b087a48803 0x2840cc82db06b9) (w 0x3c00581988ab3 0x157614182ac8ab7 0x7822b4c04703c1 0x169613e827903ce))))))) (q (q (q (q (q (q (w 0x1e2a2e1c00d013e 0xdb423245e786d6 0x1cfc09d45f788c2 0xf1a2ffc3310bf7) (w 0x7cc22346038a2e 0x40413c474b8922 0x1e2e0df81948ee7 0x10d23cbc29d056d)) (q (w 0xd723cdc53307fa 0x2841ae47a58136 0x1f7e1fe84648fbb 0x144a3f0c04303c1) (w 0x2c3a247e38946 0xcb23f2c00f0022 0x18c19e85fb8bf6 0x8841a287de8fcf))) (q (q (w 0x1f7e2a284348443 0xe523f4c28f0925 0xb6c1ca47eb86b2 0xffe1a483fe8fdb) (w 0xab23f7c2d30655 0x1f7c28447f189de 0x1fce28b83c28fbf 0xcc23fac0d30b89)) (q (w 0x1ae415647f78a16 0x1124271832a8ff3 0x1fee057839289c7 0x1ff6246843d0891) (w 0x1d123ffc0790295 0x20061c787bd012e 0xf3c04b80490e89 0x200e1c787bd079a)))) (q (q (q (w 0x4443a24805869a 0x1d2c2464807822a 0xf42405c46f1013 0xf32406c2f901ce) (w 0xd141c7480f85f2 0xac4252844c9023 0x205612c821e9027 0x14a240bc0250729)) (q (w 0xb4423583d50e96 0x643f1474b8c2a 0xcb40ec80930696 0xcac30283c1078a) (w 0xff411882ff0876 0xd3c22f84630c2e 0x145429986e708ee 0x1d2c1f985210e6a))) (q (q (w 0x1854168836308d6 0x186c30e85df0c12 0x16220ecc6190672 0x58c0ae860704b6) (w 0x34c3da87ac8fc7 0xe341c782d3018e 0x156412847b58672 0x34c3eb86f50726)) (q (w 0x1edc02b81308ab3 0x3541e3874501ce 0xb4c29083930a2a 0x17143f187ad07f6) (w 0x1ed41a283590ab2 0xce41ea83db0b4e 0x183c17f82cb0c32 0xb54160834a80af))))) (q (q (q (q (w 0x24c25185050a26 0xf041e280190072 0x1cd428a85138d6a 0x15c1f9879d0a42) (w 0x186c2ef860905fe 0x183c0ec86190672 0x182c373861706ee 0x1ed630a87e480af)) (q (w 0x1e0a3f2c1730fe1 0xbfc1e0481982da 0x207600c82d49037 0x207e19c832d0d6a) (w 0x1874308847500ad 0x208623a861c80af 0x208e00c84a30a09 0xcb440f83490072))) (q (q (w 0xce41e083c50d6a 0x209e060838e904b 0x20a61f483eb05a1 0x181c150882b8926) (w 0x18540ab81630b4e 0x1edc41585a6905b 0x17123dbc61501d6 0xf141a287b7104e)) (q (w 0xd141e047b78782 0x150416985150722 0x11fc22484e3018e 0x162421e861705fe) (w 0x1eda1c8c339074e 0x1562271c61705fe 0x20b42e28827069e 0x138c39d852307f2)))) (q (q (q (w 0x162430783390722 0x1d443058619074e 0x1566410861b0c3a 0xbfc23f87c1103d) (w 0xe641d1843d0c2e 0xab4277850e8f6f 0x181c30b82ff103e 0x1edc249827f0542)) (q (w 0xfc41ea83990c32 0x13fc1ed85a707de 0x182430983d9097a 0xcaa1cfc3a3073e) (w 0x15621d1c32d103a 0x18743088057073e 0xe5202bc60f0c16 0x1ad41e082d3068a))) (q (q (w 0xeec063861705fe 0x1cd437381d90596 0xfcc23a85210a2a 0x186430883970672) (w 0x64c3ef41d98c3a 0x13e427f852d103e 0x52c2e24193897a 0xcb41fd805f0fc6)) (q (w 0x15042a387350e12 0x31c0c984250892 0x184c21e861705fe 0x186419c861d0c12) (w 0x97c3da43ef86ee 0x14a4249846d054a 0xb2c1dd83b707de 0x169c410861b0e96)))))) (q (q (q (q (q (w 0xf541ec83d707b6 0xe5c305861103b2 0xab202bc60f00ae 0x17842c441d982e6) (w 0xb4c1a2838c876f 0xd821f7c6b50782 0x26e1c9838d0136 0xe4a1dbc173076d)) (q (w 0x14b616b83f1818e 0x1f1a1c8c3970721 0xef402b84e3029e 0xe9c2c48751072e) (w 0xb5c1c944e38c3a 0xe4406384e30ab3 0xe9c2c48751072e 0xe4630c83390c3a))) (q (q (w 0x185c17f85130f39 0x11dc29087350a2a 0x177c304833907e6 0xe461c888210c3a) (w 0xe8a271c14f00ad 0x144427f834b0582 0x640498005093a 0xcb41e283c10072)) (q (w 0x148439a85150656 0xe4430c400587e6 0xb0617f86168127 0xd2e049839f0c39) (w 0xe46235834f08bd 0x182430981930c2d 0x12762368460873f 0xb041cf422b8456)))) (q (q (q (w 0xfea1cfc43d05ba 0x11242a3870909c6 0x185c17f8193084a 0x1824309843d073e) (w 0xf5c1ec8821077a 0x187423b834b0126 0xe8a0c9c6190672 0xedc17f83fb0e6e)) (q (w 0xb7415086070c2e 0xb7425e84ff0926 0x186419c86090c26 0xede3f8852a873f) (w 0x9fc15083fb0c0e 0xef402b8493029e 0xe7c1ed85a707aa 0x11dc30c83390326))) (q (q (w 0xf6c2d3834b0dce 0x24c1ea83d907ae 0x42c3a240578c3a 0x24e1e683d106ae) (w 0x1fb20c9c31b0109 0x38c042434b81aa 0x1e641dd831b01c2 0xdcc173856b0daa)) (q (w 0x20423183950aaa 0x201c04e80cd0b8a 0x124400834b0e8a 0xd541e683cf01ce) (w 0x187430a84750c36 0x15c30786e707aa 0x38e1aa88028103 0xe5c07184750c35))))) (q (q (q (q (w 0x18741ea86e70102 0xe32040c0570c1e 0x1c2c1fb40e385ae 0x1fbc3ea431b855a) (w 0xf3416282cb05f2 0x12c3bf439f8f32 0x1e9c3c880e70c0a 0x17143a2815d0272)) (q (w 0x2bc06980cd0b12 0x169c1c683950d96 0x141c1f183e705ae 0x148425c8735073e) (w 0x186419c83f30a56 0x11d430d83550696 0x183c30e86150dce 0x1e22040c08100ae))) (q (q (w 0x162423a861b018e 0x2041cb8751074e 0x15e30e80570c1e 0x9ea040c1bf0ef9) (w 0xa0c40c439f851e 0x138e16d8392884b 0x26a288c0a10b85 0xf42289c2c705ae)) (q (w 0x1cfc19643098612 0x15563f981388a8f 0xb4202bc0570c21 0x138a1f0c3e507c2) (w 0xb641c9456b81a2 0x94411e81c88b87 0x178606781bf047b 0x138c292839707f5)))) (q (q (q (w 0x11419687450a16 0x5341ab82f900be 0x178230ec3cf07a2 0x1b9e08b88070222) (w 0x11e430680d30c3a 0x18763d9860f0c36 0x183406986e7028d 0x53c2e2861b08f2)) (q (w 0x183c2e286110c3a 0xb5c1d683928c3b 0x11e430680d30dcf 0x185430e850700ae) (w 0x187630785c50c36 0x5341c9805f0fb5 0xeb41d482d08e97 0x1d4606a84e28753))) (q (q (w 0xece1da83b305a1 0xed61b8831d0d6d 0x1f2235bc4790c19 0x41c1e7479182ba) (w 0xc143a283570f6f 0x203c3d640938126 0x1f061cb82d3070a 0x5742c483b10d6d)) (q (w 0x93c21046b780ae 0xc1440047c78726 0x1d8a3e4c3cd079e 0x1bc22b8223044a) (w 0xce435a832f085e 0xd4041406f8882 0xb4c1c980c70312 0x1fc4287854b00de)))))))) (q (q (q (q (q (q (q (w 0x181c3598605042a 0x1ed414f81f1052e 0x124c233847104fe 0x113421e8203091a) (w 0x177c30486130892 0x184419c8057026e 0x7c620a839280df 0x181425c87a7015e)) (q (w 0x104037811b0a92 0x1d1401b830507a2 0x169c3e4834506ae 0x10a421582d10126) (w 0x1d4440286150846 0x1be02b86110f22 0x124c12882970391 0x1f2422283570716))) (q (q (w 0x1ed416b841f05a2 0x122c12387c704c2 0x1834402861900de 0x187430d861508f2) (w 0x183c02b81b50c2e 0xe5c35b83fa80df 0x120c3fe40938672 0x1fc430342238846)) (q (w 0x1114249827f053e 0x10840de82570f6a 0x16240ae87c10446 0x11e430683a90762) (w 0x24c29585250e9e 0x15c30a86190672 0x1844307861b00de 0x1f1a037c1b50c3a)))) (q (q (q (w 0xea4214809385ae 0x141c1f184790c1a 0x15c30a81b500de 0x942037c60f0c36) (w 0x9843da4223845e 0xccc253422584ae 0xa8c15287b4882b 0x171407b818e885f)) (q (w 0x4cc02a8446831f 0xdbc1a882cb0e8a 0x39c1c6809b0ea2 0x14cc21a8451078e) (w 0x112416985410a2a 0xbfc1de843d0f86 0x186c23c860d0c2e 0x10bc24986190672))) (q (q (w 0x108c1ea83db0b4e 0x1454412436f8856 0x1efc2a082df0e6a 0xce417f87c30892) (w 0x1e443fa838e88af 0x14941e083f9068a 0x129e284850b0e76 0x13fc25e83630135)) (q (w 0x148c1f982df0746 0x1ad416983ef0e76 0xdbc22b843f094e 0x11e430686190672) (w 0x177c30486130846 0x185c17f861b077a 0xb7e02b861100de 0xb441b1c4450925))))) (q (q (q (q (w 0x98421787b50a26 0x122c306846f08e2 0xf541ed85a708f2 0x1bc1de861b0c2a) (w 0xb7e16f80570c22 0x14841b7c51507dd 0x186419c83f9094e 0x9742c4860702e6)) (q (w 0x186c23c860d04c6 0x1844037861705fe 0xffa16fc2df00ae 0x34c0c74347868e) (w 0x12841ca843b0992 0xe41a2834908a2 0xf141e082d30032 0x1cd428a85330656))) (q (q (w 0x1efc1f984410a42 0x18342ef86090f3a 0x124200cc33908f2 0xf541ed85a7085e) (w 0x186430b8019031f 0x1bc21184830856 0x15c30d8611072e 0xb84412434985be)) (q (w 0x148439a85150656 0x177c30483f30032 0xb4c3d6401988f2 0x181c0de81730842) (w 0x1242170c2a1085e 0xf6c2d382e1090e 0xec42c4839707aa 0xb8400c861885c3)))) (q (q (q (w 0x1ecc23c860d072e 0x1bc1a48617036a 0x15c16f861b0c22 0x122a00cc06f0582) (w 0x1ecc002406f8852 0x14aa002c5df0c12 0x113c00242c18d86 0x1c2c1fd40058032)) (q (w 0xce43038173055a 0x169c30c827f0542 0x141ea83db0922 0xbfc1bb83b10b12) (w 0x15c23483970c2e 0xdfc1e040058032 0x148439a85150d6a 0x63c16fc33907e6))) (q (q (w 0x1862170c42b0c32 0x185c17f839705be 0x1630880050c1a 0x14a416fc1f30921) (w 0x9843da800507aa 0x15c00c846904ae 0xd2639a836e800b 0x5b4303436f8a42)) (q (w 0x10bc3da85a7053e 0x1e6c2f3437f8486 0xc8c22482d10a82 0xdfc248848f087a) (w 0xce4214836f07f2 0x108c3c682ff0c2a 0x15c00c84690916 0xb821b7c6170c32)))))) (q (q (q (q (q (w 0x63c1b7860d0f9a 0x14234848b0f1a 0x184402b801905fe 0xc641e640058c2e) (w 0xf8c3e7418f8646 0x63e1aa83a9031e 0xa0c0c481410f95 0x169c2398087011a)) (q (w 0xf9c1da81f505e6 0x9fc248848f0a0e 0x13bc15882ad0406 0x5cc37c83f70a56) (w 0x9842c486070f6a 0x11a412b826304ba 0x183c30880570c2a 0x5061cb8019000a))) (q (q (w 0x1f3c24881f30449 0x15c0a083d508d2 0x8c413c41418032 0x141c16f87ce844b) (w 0x1e3412b84290f6a 0x183c0a084690916 0x15c00c8615000a 0x6608b827a800b)) (q (w 0x15e22f87dd08c1 0xf420a0c80b05a1 0x29c05142e187c2 0x29e16383ec8147) (w 0xe3a18cc28f04ed 0xe3a1b7c359019a 0xd6c3db437f86b2 0xfbe1b4836087c7)))) (q (q (q (w 0x11321ffc2cb088d 0x14305442f8a4e 0x11060648146800b 0xfea224c71304e1) (w 0x3b41e1442f885e 0x115e1d3831a88a3 0x128a241c4cd03f9 0x1282077c0ef01e6)) (q (w 0x1092078c0f101ea 0x8240d040f387b6 0x8fc13e41a1840a 0x43413d420984f6) (w 0x10961b4835c847f 0x1e92243c2a30921 0x1c441e044a786d2 0xf5424844c987ee))) (q (q (w 0x13fe39b832c899b 0x9e2291c2190f2d 0x73400f4525846a 0x4d200fc0850112) (w 0x6a04ac131012a 0x73604681d305ea 0xf3a294c0eb0275 0x840cc45418a0e)) (q (w 0xb9c2a0454b8132 0xaba2c4c395071e 0xfbc1c945a78df6 0x177e04c81988b8b) (w 0x1192302c0cb0e65 0x3840c5460b86aa 0x18460b985948c1f 0x16d224dc1150935))))) (q (q (q (q (w 0x14d421c461387ce 0x14d606581468873 0x18562c980cb0b0d 0xfb230bc1150291) (w 0x1866248848f0646 0xba617882e90725 0x18760f581f50099 0xf4235bc3bb071d)) (q (w 0x1cce081871387ce 0x1cde06780c90e0d 0x15023a2c27f0eb1 0x1dda3acc2d106a6) (w 0x11a43c34763836e 0x19403985668f1b 0x173403085728f23 0x13fc1fd47918f22))) (q (q (w 0x5842b747978672 0x16ba3cdc63f0b92 0x1e9631185cd01d2 0x18c42ec80e90b75) (w 0x1ece19c832c8f4f 0x1ed631c80730b91 0x1a74007800b0a3d 0x3c00585e28f6f)) (q (w 0x124a2f1c0110c5a 0xdac1b047bf87aa 0x3c28147c18796 0x175400885d50016) (w 0x123c1ba82368f87 0x442f247c98926 0x1f2e320800b001e 0x1f3608781130bc9)))) (q (q (q (w 0xd723edc17d0ffd 0x1be40f047dd86d6 0x124c0f584468fbf 0x1f8e3ef82cb06ea) (w 0x94216fc2df0919 0x6d421047ed813a 0xcec1a186668fdf 0x44c08785f48fe3)) (q (w 0xe9c2c147f38c52 0xe9c2ca47f58b7e 0x10f43df47fd8d0e 0x200639a832c8f7f) (w 0xcb2195c2ff0655 0x3f429a480385fe 0x14d60878534900b 0xf0416987f70a31))) (q (q (w 0x201e069872c8fef 0x34c03b80790e59 0x203e03d814c9017 0xd8435b45df8bbe) (w 0x9ea35bc2c50596 0xdc4248481983be 0x524021827a903b 0x152c13c481f8226)) (q (w 0x11a4247454b8292 0x152e40f854a9043 0x123c2488323088d 0x20ae19c83f8904b) (w 0x8fa416c03301c9 0x90c248423f8532 0xbfc1e2482f88e2 0x744178842c9063))))))) (q (q (q (q (q (q (w 0x67c11341d18912 0x128426284d9031a 0x9bc13880170122 0x1b3426d81fb03fa) (w 0x67e0eb82ab09d2 0x136c0fe803904e1 0xaac0cf84e90d9a 0x75c21b403983ae)) (q (w 0xbc60248124833f 0x10b641482a5092d 0xe761cc839d0b2d 0xe742d0839b0d25) (w 0x19bc1d38592873b 0x20ce1d38584886f 0x1fb606487ed0881 0x90422d80a10391))) (q (q (w 0xe7421b867a8483 0x16441cd865a886f 0x167c1cd8690906b 0x44c087872c906f) (w 0x63241cc0d30de2 0x14c426084bd0006 0x10140e284270a5e 0x159c0ba85d28007)) (q (w 0x5b4386415f82be 0xa9c24944c18506 0xee2193c32700b6 0x129a297c2c50596) (w 0x27c3e044a7870e 0x1cde06987368e1b 0x156a0afc15f0f35 0x2f43ed455b8022)))) (q (q (q (w 0x178600485e0817b 0xc9a216c1b10859 0x1c03f405d80ba 0x5cc22b407d80fa) (w 0x176192805c80ff 0x205a193c62d0bc5 0x3f422044578042 0x1e6e0b385aa8bc7)) (q (w 0x197a3e0c29f0bdd 0x15423edc579067a 0x1a84005800f0022 0x20ee1b6838e902f) (w 0xd22a3c2ff0a8d 0x15a413c42f585ea 0xa240d7874d0ad3 0x3c008819a8513))) (q (q (w 0x156a3a6c4090016 0x440ca483d8452 0x19a2420c00f107f 0x1ef219ec57f067a) (w 0x1c34248484386aa 0xb9c3b848458802 0x8da3b8c38f072a 0xffe41287c907fe)) (q (w 0x211e1ff81ef0f91 0x1d32424c2110acd 0x782425c25704c2 0x12c3b7484d83d6) (w 0x34430a404b808e 0x442c3461586ee 0x16640058599001e 0x213e1c1813c8edf))))) (q (q (q (q (w 0x154a428c51108c5 0x1a54008800f0016 0x4400581968aa7 0x3c00585ea90a7) (w 0xfd242ac6630022 0xfd603282ff09fe 0x4ec37280e90b65 0x75c21c86e889ff)) (q (w 0x137e0eb84de8873 0x15b431183db07e9 0x18bc2d486290c4e 0x197c17f867c87eb) (w 0x157e17f855e90af 0x17c242cc0650cd1 0x2c2a685f507b6 0x17d242dc00f0022))) (q (q (w 0x217600780110016 0x217e0b581670ac5 0x218607680f70b45 0x5660ac815d0af1) (w 0x1a14431c4750d0d 0x7f436c86e48d0b 0x2176345885c90cb 0x1eda433c72b03f9)) (q (w 0x143419647b78022 0x184432450d83fa 0x188c19d83f490cb 0xfd62d4856d02d6) (w 0x1aba2b6c3550b11 0x1b4a172c2e505da 0xada176c82b00e6 0x83c15748698302)))) (q (q (q (w 0x21b6039865e90d7 0x21be207840b0915 0x1ace3b686b30c89 0x21c614581df09e9) (w 0xada439c23108c5 0x6bc3bc48758432 0x112622483c48ef3 0x21de23a82810071)) (q (w 0x4ea43cc3d50261 0x219243dc0f700c2 0x152c0a3486583ae 0x5c0c6454b8202) (w 0x1b3a00bc1fb03fa 0xc4c221487d872e 0x110e07f87608627 0x14cc138880d0875))) (q (q (w 0x17dc1ae480d89b6 0x1efc1fc435d88ca 0x13b43a787090896 0x145c3cf45f789d6) (w 0x11461ed84508f7f 0x124243fc16d0cdd 0xedc415488188d2 0x221621e819e9107)) (q (w 0x7f23e0c29b0f81 0xbfc3e948878db2 0xb0e16184be8fa7 0x19e2444c1d704dd) (w 0xce42fb488b88ea 0x11c441245f78562 0x39c3bb827288e3 0x2f402087068eef)))))) (q (q (q (q (q (w 0x2fc2f187050296 0x196c10785f6911b 0xd9427845f78cee 0xfec04882e3087e) (w 0x9c4226844b1056 0x136c3a7870904de 0x13ac276806b00e2 0xce4157876509d2)) (q (w 0x9fc33b865b041e 0x75c2f686710c9a 0x19bc33a86250c1a 0x19bc30685f70c76) (w 0x22342ba406b8c76 0x5d42e785b10b26 0x53c0b1816d02e6 0x1ae31d866f00d6))) (q (q (w 0x14da048c0730dc9 0x1f0443a426f85fe 0x1ac12982590bde 0xd9603281fc85c7) (w 0x13c623b84790d59 0x80229bc6d307f5 0x1eea2fbc13d0db2 0xe063d483f70702)) (q (w 0xe041bc837d0aa9 0x1cd4427832e86f3 0xe0629585210972 0xfec1be837b0e81) (w 0xc3416843818702 0x15cc19c857c8aab 0x1cc09e460d8fe2 0x214a05ac0b50ce3)))) (q (q (q (w 0x11a402b46d3801e 0xa5c149885c8db3 0x15a62b482768e83 0x1f123b2c69d0f6d) (w 0x1942b747b7841e 0x11d434847bb8c72 0x20aa3e2c6930f83 0x1ed2293c7b70a4e)) (q (w 0x3ac34147f1841e 0x1c2c29e484f8b76 0x1efa446c82b10a7 0x1a8c039813b07b6) (w 0x16ec2ec884f0d06 0x213e1ea83f88f7f 0x176a447c4b90a51 0x3dc1bc489188ea))) (q (q (w 0x197407685ae86f3 0x225623b85809127 0x225e07487f90275 0x138415781f904e1) (w 0xa0c3fc41f989da 0x225644a8574855f 0x12bc44cc4e90a79 0x2276277853c9137)) (q (w 0x19ea44fc85307ed 0x4c2445c4f11116 0x2408e48a180b2 0x20f43ae411d800e) (w 0xa5440c475d801e 0x228615288a09033 0x256194809505e1 0xbc605482a3025d))))) (q (q (q (q (w 0x1a9a44bc283112d 0x11d4334476b8ed6 0xae415d85fe9147 0x77617f81dc8bff) (w 0x1a4a452c4291051 0x25409848a788ea 0x5b40ba8564812b 0x22ae0df819a9153)) (q (w 0xd1e1e283470785 0xc9e15282a3064d 0x14fa3d5c0ff0f55 0x22b6007800b0022) (w 0x149a457c16d0b5d 0x1d1a458c3d5087a 0x55c2d5474785a6 0x1f460eb87d09167))) (q (q (w 0x18ea45ac3db0b55 0xf6c3cf48b788ee 0x22e608485e48f3f 0x22ee0ab80e90275) (w 0x1e7c0ab888f0a39 0xbfc07587e6911f 0x175c43d857a81d7 0x21ec2b9457b8c5e)) (q (w 0x1cc45d45738b9a 0x18bc33285d70b72 0x1cc0ab84fe8fcf 0x189c32e85d10b66) (w 0x18d40eb86a690f7 0xf6c38785289177 0xa7c14d88168e1f 0x212642485d8917b)))) (q (q (q (w 0x135425c81ff0276 0x23062ad835c917f 0x1a8a294c52910f5 0x171a461c63103ae) (w 0x16a2462c62300e6 0x13fe27f85298a52 0x21d22bdc57b0d01 0x5cc322428b8516)) (q (w 0x5742c646818b3a 0x5cc2c2487582c6 0x2442c248c782c6 0x23262c885950b16) (w 0x2302465c1010ebd 0x17c2460c0110e9a 0x17c6008800f0016 0x23360ae81570b05))) (q (q (w 0x23342c281670b45 0x22b634c88ac919f 0x234605a83390f41 0x1cc19c80e90f45) (w 0x160c2ce85910b16 0x16441d3866a91a7 0x21ec17f87e691ab 0x1e5c1fd852b0972)) (q (w 0x1cc3dfc7bf0672 0x19ac23b865a90f7 0x19ec46886aa91af 0x17ba33dc4370b42) (w 0x17c2468c81708ee 0xe9c31a45f18cfe 0x2354464809111b3 0xe9c2b148c98ffa))))))))) (q (q (q (q (q (q (q (q (w 0xfe446a833b0b02 0x11dc2ba48db87ee 0x21a610c886891bb 0x1c7c41e86d30631) (w 0x164c0b8857491bf 0x160c0b8856491c3 0xa7c434485f90be 0x218441887e690d3)) (q (w 0x148428a852b0972 0x171c46285288fcf 0xef429587e70972 0x1f9e46c858a8a53) (w 0xfe446a83390d79 0x5c42c248d987ee 0x1942bb48e382c2 0x8440ff48e58cba))) (q (q (w 0x15de341857711ca 0x16ea36ec6dd0ced 0x632472c59d02ce 0x2bc17648e78386) (w 0x11dc33d85dc91d3 0x19ee1bb88d706ee 0x23ae3c8860d0a6d 0x19ea476c55b0e5d)) (q (w 0x19ee0ae80d904ba 0x2362477c0210ef9 0x39c1ea81390da2 0x1e92368c3d3079a) (w 0x23c609e813900e6 0x14ac02f84b909fd 0xe5c17983f7010e 0xba6174842089ff)))) (q (q (q (w 0x15614e80550265 0xe4a14ec1850a45 0xbae01a82eb05e6 0xbce06680d50335) (w 0x148e3c983050f1d 0x1e3e2bf84750b01 0x15ce31185730cb9 0x1e4e31886e50d05)) (q (w 0x16223cbc0730f2d 0x27411e82510142 0xb52479c23d04a2 0x16fc28283e105ba) (w 0x39c07480ef07a2 0x4ec19780b30d0e 0x12e439a813d0122 0xfec17c852b0a42))) (q (q (w 0x57403983390f2e 0x3be30086a10cb2 0x8f4282c1bf0e59 0x1aac077866a91eb) (w 0xce429b40ef8c6a 0x19dc32d853780e6 0xa26114828891ef 0x138c47cc1d10841)) (q (w 0x92c0ef872d05b6 0x138e13c827b045e 0x1aa447dc4750d55 0x228e451866a91fb) (w 0x2006290833b1001 0x47609483cb0239 0xf2e007800b107d 0x21a41fc2ff0f2d))))) (q (q (q (q (w 0x1143ac876705ca 0x118c10c80510092 0x1d343688523071a 0xd54204841905e6) (w 0x1992172c0af0c16 0xce42498623110a 0xfdc1fd83d50a9e 0x12c425785450a42)) (q (w 0xff43a6829d11e2 0x3dc32e452391d6 0x4f409c8073118a 0x1d9e21187c68eb3) (w 0x119c1c3838b0902 0x155c291849108ca 0x14841fb83d50966 0x119e0578759095e))) (q (q (w 0x119c150829f10b5 0x14841fb83d50242 0x23ac1728759095e 0x94c057824d11ee) (w 0x7f2172c25904ba 0x1354262820111ce 0xfec181852b0942 0x75c03983390f2e)) (q (w 0x19d432d80b10166 0x193433b88f70c4a 0xeea181c15d0bda 0xe5417384190722) (w 0x39c45f4391871e 0x1e441fd80550a56 0x16ba02ac60d030e 0x17c3df865d07b6)))) (q (q (q (w 0x15414e808709fe 0x1c5424982b503ea 0x200c2b94055853e 0x12e439a85770af6) (w 0x1484306879109aa 0xfb41fb829d0a56 0xb14007805507aa 0x11841dd86c9081e)) (q (w 0x106c0ca86f505d6 0x96412881b7037e 0x94c1a780ad06aa 0x15612e839106b2) (w 0x209442a82a110f5 0xb4416b82e8830f 0xa7c248848f0646 0x117412081870362))) (q (q (w 0xd3c1aa80550496 0x3bc17283030722 0x364129825d04b2 0xeea02ac67b02ba) (w 0x61e1c7839505ce 0x140428582fd0745 0x11ec26b84b50e3a 0x155438e424b827a)) (q (w 0xe4c24c834f05ae 0x2bc05880b30722 0xce40d2824b006e 0x205c3a8836f00e6) (w 0x180434f86a711aa 0x1af421b86a10cb2 0x364129825d04b2 0xe841cb844f02ba)))))) (q (q (q (q (q (w 0x19ec02a83a7074a 0x92e19c88a280ab 0x1d94176829f0999 0x8dc47e84751146) (w 0x23e215ac0af069a 0x1242a042e58712 0x23f43cb86630bd6 0xbe4172838d05ae)) (q (w 0x3bc0da82b50da2 0x57405788f701b2 0x148412583fa856b 0xad43ac88fd095e) (w 0x94c12e8259049e 0x57447b80d5019a 0x92e05780550cf6 0xa6c223836b092d))) (q (q (w 0x72435b8361035e 0x154a120c0a10482 0x21542f888ad107e 0x804219819e849f) (w 0x14cc3cb86a50c66 0x228c23a805f09aa 0x1874295852111fa 0x1c341e4843d07ee)) (q (w 0xa7c248848f07aa 0x1bd41dd82c9001e 0x8f447a8237036e 0x23ca14dc357069a) (w 0xe540c3841f059e 0x3dc319429b8536 0xf5434284750f52 0x94437a85430922)))) (q (q (q (w 0x90614f83450482 0xe3c0c385431039 0xa6c127829f0482 0x94c12e825901de) (w 0x19ec0ae80d90606 0x2322077c24b00aa 0x235403987fd0a8e 0x11141b687988483)) (q (w 0x92e2488493046e 0xbb4127c2d70ff5 0x90412583d50a0e 0x22f435086a70672) (w 0x205c35e843711aa 0x364129825d04b2 0x3bc1d3839702ba 0x20ec11b405580aa))) (q (q (w 0x14440c340ef8a86 0x1df432d81bf032a 0x4e409d80af00e6 0xf541fb852b0972) (w 0x21343f187e91042 0x8c413c804701ce 0x1542125c28f09ea 0xe9c21b836f0ea2)) (q (w 0x21341258821072e 0x9e4023815d01b2 0x92e14784f50462 0x1fa415b811d032d) (w 0x15433d824a823b 0x3bc3b884908497 0x934422888b0537 0x11140f58277073e))))) (q (q (q (q (w 0x1c7c12e83ff0f92 0x92c02a8289051e 0x21243c886ea80ab 0x17441ed85288497) (w 0xff444281f6856b 0x140c305804b00a2 0xe441a5824d019a 0x8642d182b506aa)) (q (w 0x1354299824b053a 0xfec29585210e46 0x17741d385c701b2 0x173419c85d704ba) (w 0x9643e1829f0bb2 0x159a0fbc25300aa 0x7dc46788e3053a 0x36412982590f86))) (q (q (w 0x9742ee889100aa 0xbcc1c841f780aa 0x20c42e8860b06aa 0xfdc29087230a2a) (w 0x1fa415b83d5029e 0x9e442681e501ce 0xa3c118887109ea 0x177444885cd0bae)) (q (w 0x7ac04f811c8433 0x13d43ca827903ca 0x476147823110e2 0x17743e183a70431) (w 0x7dc129825d04b2 0x87a02ac0d900aa 0x11d42cf41f783de 0xbe41f386ba8433)))) (q (q (q (w 0x75c432850d0b2a 0x11dc2c9859b0b22 0xd0c23a859f00c2 0xa742b181610422) (w 0x97412c85a10ede 0x16142c5859d04a6 0x1aba125c05504b6 0x4ec12084b50e8e)) (q (w 0x234c0398339072e 0x11dc2c9859b0b22 0x92c2c180e9119a 0x16842ce858b0b0a) (w 0x168410c805504ba 0x90612d805504ba 0x844125c6f703f9 0x9e40ea859d01ce))) (q (q (w 0x184147823109ea 0x9742d081610432 0x18602a825b0482 0xf542c888e90ef9) (w 0x7ac2ce87e90836 0x86414784f5023a 0x1842b1829d119e 0x97412c876f0b42)) (q (w 0x90402a825304b6 0x58623c85ce80c3 0x18402a825b0b09 0x16741cd867680ab) (w 0x86603b861680c3 0x52a120c0cf0ffd 0x16ba15ac80b01a6 0xb962d985b904de))))))) (q (q (q (q (q (q (w 0xd203dc04100f5 0xb9e041808905de 0x34c0a3807b0295 0x1604032866a85d3) (w 0xbb642c857e85d7 0x18520e9c1d305e9 0x42440c42ef8182 0xbf614c832685eb)) (q (w 0x1b02181c1790885 0x8d442840998132 0xc4e2038312864f 0x21da075c15301d5) (w 0x55c3874153833a 0xdac16583088687 0x1f82184c75706be 0x1bc4069827b09c6))) (q (q (w 0x115c01285c486bf 0x10ce0f586d28713 0xd72221c25d1115 0x45c08782510836) (w 0xa3c1188279027e 0xbac03288dc827f 0x84437442eb91ae 0x117633a8677088f)) (q (w 0x11dc35584470d4d 0x1c84175889508ba 0xfec175c52b09aa 0x6040a784478c1a) (w 0x5fc21b8443027e 0x78209fc25d00aa 0x13d415b881f03ca 0x4fc223845d851e)))) (q (q (q (w 0x10da223c0550886 0xbac1f9446784b6 0x87c38a83d50c1a 0x96c42f82a1056e) (w 0x1174233844704b2 0x4fe02a8443027e 0x4fc434825911a1 0x4fe12e825300aa)) (q (w 0xc8c1af870d0ee1 0x3bc3e481b50922 0xa3c38f825301a6 0x11c087850481df) (w 0x8c43be84f504f2 0x3be069828f01de 0x724006809d0bbd 0x7fc03288a28393))) (q (q (w 0x8443c2852b09aa 0x9440db88fd0f1e 0x53c06985e10392 0x4fc077818104a6) (w 0x1bd4128421f80aa 0x87c1cb85e10392 0x3bc0c0825301a6 0x1b5a0e4c055027e)) (q (w 0x114416282e507da 0x6dc37a85770776 0xacc30c840104a2 0x148426a85150a66) (w 0x18341fa83fb0a56 0xe441a28355069e 0x6040bd814f01a6 0x72402a80ef02fe))))) (q (q (q (q (w 0x148446d421f827e 0x1ff422883db0a2a 0x1f9c1c7834506aa 0x72410f83970fea) (w 0x53c09f80d301de 0x1540bf818102f6 0x202c40a417b84ba 0x1f2429a82b703de)) (q (w 0x420bfc253051e 0x96412d8187059e 0x23d403d809f10d2 0x104129817f0bc2) (w 0x1ee06981470296 0xa8424781f7056d 0xd54128812308b6 0x202c39684570046))) (q (q (w 0x34c0a3814b0082 0xd641c8417f84b2 0x34c03d845d02fe 0x5ec12e807b84b6) (w 0x10ca02ac055027e 0x1f2438f839f04b2 0x15436f413f851e 0xc0c2fa417b84ba)) (q (w 0x72614f885c82ff 0x13d415b81e511bd 0x18a20f2c253051e 0x1a3a0fbc6250732) (w 0x1fea10fc1810d62 0x38c168429f85a6 0xace1cb881081c7 0x76c26180010319)))) (q (q (q (w 0x67a000c1910976 0x70c0008403080e 0x9c410081e30472 0x13440eb86e90fa2) (w 0x12c425a84dd0a8a 0x211414d418d81ee 0x11142198319049a 0x4fc1ff87c90352)) (q (w 0x4fe147871f0512 0x20ac0c8c7111061 0x222a0d4c0ed07b6 0x5ec002413f827e) (w 0xbcc22c83948387 0x70c077811d0832 0x9e402381e10fbe 0xa3c09f823109ea))) (q (q (w 0x47603286e881df 0x4fe00280550f89 0x70e03288570a19 0xe442bc87db06aa) (w 0x1a3c0698181043e 0x63404841818cbe 0xa14000418d80e6 0x16d4074827104e6)) (q (w 0x82c3588207030a 0x12d426e84d103fa 0x2bc09e85f70962 0x63433e83550722) (w 0x197c0c085d300e6 0x75c09f844f04b6 0x1a3c34686290d12 0x3bc002805502f6)))))) (q (q (q (q (q (w 0x9640f24001829e 0x94c14782b7108e 0x3be02a87c081d3 0x80c15b82590391) (w 0xd541c8413f84a6 0x63409e867d015e 0x60632f8073089e 0x9642da829d10b9)) (q (w 0x12dc0c0815902a2 0x1cc09f86e909a6 0x3bc12d85970cbe 0x18a4349807b0ba6) (w 0x1402a817b0d1a 0x6000825301d2 0x3342318373030d 0x1ee1ac836f0466))) (q (q (w 0x3a643a88c70b91 0x22c043804f0311 0x4fe0b8856e81df 0x5660fd87f10401) (w 0x5c630f81730b15 0x1c920bdc1790881 0x31c396418182fa 0x944050823c830b)) (q (w 0x9ec14b875c8143 0x61c0ef875c830f 0x16ac08288b8830f 0x55e3e685c902ae) (w 0x65a0e4c2990a95 0x76e13d8279045e 0x78e08781010a99 0x14f20f2c85307f5)))) (q (q (q (w 0x83c23f844d094a 0x82e09f858c840f 0x228409782a30021 0x29401880331052) (w 0x8e645985c8843f 0xe5c1cc838f00d5 0x44439b872c84a7 0x1d4255849e84b3)) (q (w 0x8541098281002a 0x1afc372882b042e 0x12e429082b1055a 0xf0c28e851509de) (w 0xd3c231407581ee 0xa06066822284f3 0x9f20c2c1850b0d 0x3641344285845e))) (q (q (w 0x3660c281a3034e 0x168a0c2c8b50c79 0x8e611c816d02c6 0xa2631c81630b99) (w 0x76a14dc3e7079d 0x58c28141db8532 0x8e40ab8105053b 0xa7614e85e485cb)) (q (w 0x21aa175c28300fd 0x5dc382431989de 0xdce11785a486bf 0x9c21c8c1990b49) (w 0x36438343998506 0xddc08a825881b3 0x27404f846484b3 0x5d40b9856287eb))))) (q (q (q (q (w 0x175c41885cc87ff 0x44c0b681e28803 0x424172415782ae 0x5b42a641e38472) (w 0x16ac0b5856e85cb 0x58c320416b9152 0x3342b644038baa 0x10ce27682ac880f)) (q (w 0x9e21c4c0090711 0xd64232427988d6 0xc141e644438466 0x94405f8268888f) (w 0x69c0d181950332 0x69e04e86f08347 0x116629e820f0e31 0x6d40cd82f30fd5))) (q (q (w 0x111e223879885e7 0x20e411881130e51 0xba615a82e888bb 0x1e62233c0d10ffd) (w 0xdfa1a9c2cb06a6 0x44c29f437f8196 0x1a64168446b821e 0xc1e18b830688f7)) (q (w 0x9601280210725 0x145c18bc0f70785 0xa2432f447f8d7e 0x1a340b186428513) (w 0x123e0b1863c8903 0x174224bc51b0865 0x12042eb448f891e 0x16340a885c88903)))) (q (q (q (w 0x56c2c141518b56 0x12ae308863c893f 0x176225dc2170561 0xf02261c6830fa6) (w 0x75c444843b0442 0x14cc28a84db05fe 0x19440083f88443 0x5bc2bc433b8676)) (q (w 0x17d20b7c3ff0b2e 0x145c41843ff82e6 0x12e40fc86e4899b 0x3dc18b851d0a36) (w 0x135e247867c83f3 0x3dc34684971061 0x38e3a480e2892f 0x17342c8815d11b1))) (q (q (w 0x1f402644e38cbe 0xc7419281cc80fb 0x122c209845e89ff 0x55424f4413871a) (w 0x127e40d85d688bf 0x52a15ac5e30569 0x4a606986f10252 0x140632e83390d05)) (q (w 0x9c2261c4c30d45 0x5940eb85038ed2 0x16bc2c886650506 0x1732282c6391126) (w 0x1b8a23fc65d08fe 0x146c228451785b2 0x209c138834509c2 0x1994282828303ae)))))))) (q (q (q (q (q (q (q (w 0x197431c88930b5e 0x10ca270c0050cbe 0x236431f85b50506 0xf0c28a851b0a42) (w 0x62c03b86f101ce 0xe3c17480d9068a 0x15ac1bf837701a6 0x3b414184488a0b)) (q (w 0x16d442b81d70a47 0x81c0f245298d1a 0x13042df85bb03cb 0x19122a1c5290c1a) (w 0x151e32185ab0352 0x5f435985430c7e 0x15ac282800505d2 0x12282c37f09c2))) (q (q (w 0xce42608543841e 0x18f42d9867d0d06 0xba2260c4e10a0a 0xdfe0a7856b06fe) (w 0xe4a260c3d50982 0x198c41482d701a6 0x1a2c446864089c3 0x1416b882908f6)) (q (w 0xfa41ea80d30726 0x1304270837f07d6 0xd140fc807486ff 0x31c2f5838f006e) (w 0x1fc2c8875106de 0x173414486670506 0x17a431c866b0b5e 0x125a01bc65f0cc2)))) (q (q (q (w 0x18fc2da85d30506 0x1a9c175859a80eb 0x148428a88310b72 0x15742dd407f91b2) (w 0x145427785211056 0xe3c1a283c30a3a 0x1d42a3807f018e 0x5542e9407590c2)) (q (w 0x1fe11c863f0b6a 0xde03f8075006d 0x19f434182831105 0xdc32e863d0b66) (w 0xde1bf83d500fe 0x174c414824f0abd 0xf54345865f0d1a 0x11fc127882880eb))) (q (q (w 0x127a0fcc3d50cc6 0x156423d4239862e 0x148446c882b018e 0x1d40fc82390a2a) (w 0xfac1f480e3068a 0xfc42cb407587aa 0x174c414815b05ae 0x20a2071c68b0c7e)) (q (w 0x38c20180e90a5a 0xde01b837f00ea 0x13bc03ac5430561 0x7e641580e38a56) (w 0x18f433e8683091e 0xf541bf80370cba 0x29405d80e4806f 0x29e16280a6849f))))) (q (q (q (q (w 0xbae2e683390bb1 0x7c218bc0d50b85 0x7c6234848b01a6 0x1d4427f807d0349) (w 0x1be413183250312 0x186412182a703da 0x104c1ac836b07da 0x47c234848b060e)) (q (w 0x2294135803703e2 0xdc234848b10de 0x5bc105863e806f 0x82e000803680fb) (w 0x3e43d988230745 0x100417f832b01f6 0x8e415e85c10bae 0x97410540f98672))) (q (q (w 0x14a431f4037806e 0x82e457863881f7 0x3ee1ea80fb0009 0x82c11cc2830635) (w 0x202a183c6390b5e 0xff437885650886 0x10ec19d80e701da 0xdfe17f883103ae)) (q (w 0x16e4351820f01e5 0x14cc1bf43c38c86 0xdfe1fb85210a2a 0x11241f4c6db0c89) (w 0x1c1402f80e70f3a 0x31c1bf814f0296 0xfda1bfc1d705fe 0xdfc03f88610322)))) (q (q (q (w 0x3ec18380050786 0x29c1dd839707aa 0x8e207dc03706e2 0x18f433e85b302da) (w 0xdc1cb83d501f6 0x202c3ed850c81f7 0x64632f812900be 0x6442e9815b0319)) (q (w 0x1ec002820f03ae 0x197c227868d10ae 0x18fc34786cb0b2e 0x3ec1f580370d16) (w 0x5cc07183f68323 0x38e31c86670b22 0xfcc3c1826d10cd 0x1acc306816f0f52))) (q (q (w 0x1dc402f880b068a 0x8e61ea80d30252 0x145404880f90985 0x14ac29084b90e6a) (w 0xddc11c88c707ee 0x4a43da40f987aa 0x191417f879d00be 0x38c00280f90c86)) (q (w 0xeec16482dd00f6 0x1ee1b8839707aa 0x53c20187d70f15 0xe1417f84c90842) (w 0x1a541a284a706b2 0x102420586630e92 0xe5c1ea807b0d96 0x64407d83eb006e)))))) (q (q (q (q (q (w 0x1b2c25581f880f7 0x197431e867d0d06 0x3ec1f5807b0cfe 0x1ee000803707aa) (w 0x3b422481d70009 0x38e34685b510ae 0x12a4110889304e1 0x3e60eb852b0a42)) (q (w 0x82c07dc3390d01 0xf0a094c3f707e6 0xe5c094800501f2 0x186413f80e30762) (w 0xdc03d846906e2 0x38e03d825d07aa 0x18f41fb87e50a55 0x186413f839707aa))) (q (q (w 0x16cc0b3846906e2 0x38c33e83b10b2a 0x1ec12e803700f6 0x19043f2851c81c7) (w 0xbfc13f82a10782 0x1a542cc871f068a 0x1a2c33f86630e92 0xec41ea80e31052)) (q (w 0xde01b807b075a 0x117c2c281650b45 0x1174396407b82a2 0xbfc19d40e381a6) (w 0x3e631c86430ade 0x782094c4cd0275 0x1fda0a8c04f00b2 0x6461c78393068a)))) (q (q (q (w 0x82e0df80d50ef9 0x8940238105032d 0x4043aa422189ea 0x9b618185868473) (w 0xcbc17f83390d45 0x4142f542718662 0x1c5c07c42a18212 0xdd443940f987f2)) (q (w 0x231444742dd86d6 0x1ba183c6230b8e 0x1be1f588290752 0xcee2dd816d0d1d) (w 0xdd634981630bb9 0x1a3c2bc80eb0ba5 0x3ae33e85b50d1a 0x18343c180f90c79))) (q (q (w 0x23b21bfc6b310be 0xd143ea43bb8e9a 0x1ad41e0837105a6 0x148439a85150692) (w 0xbfc1ea86311056 0x187c314816d0c46 0x18bc31385a9014e 0xfc40b840a7806e)) (q (w 0xd2429083f905ae 0x5c40fc42d78672 0x187c31882d7075e 0x20a431782ff0c52) (w 0x18b43138623014e 0x138a053c03707aa 0x5c631c866710a6 0x11e112804709e9))))) (q (q (q (q (w 0x1acc1bf80f90ff9 0x5c404680eb0c1a 0x73c12f807f0312 0xa4c14b800f0396) (w 0x364002804704fe 0xf541bb820b01c6 0xfb4192831d059a 0xbca06cc0a705ba)) (q (w 0x2400684430832 0x145c3bc40d981b2 0x1c7c02382d103c2 0xfac14c822109ea) (w 0x29e05382dd01b2 0x29a06cc6b910d5 0x9fc18c40a78002 0xfdc30c86310a56))) (q (q (w 0xc1c0f8839706e2 0x29c23483d5000a 0x18a42d4816d0c4e 0xdc31780370c3e) (w 0x18b4053846900de 0xa5c4254037806e 0x1e34105819b008e 0x1be234887306b2)) (q (w 0x29c037825d006d 0x1be17f8438806f 0x1a92053c0ed0891 0x841c440e38862) (w 0x3e644e850e81d7 0x147a0b8c29f065d 0x52c0a3809f0082 0xe841d284fa839f)))) (q (q (q (w 0xbfc0eb850c83e3 0x80c01d82e683f3 0x7f4071832c853f 0x1d3c225866905da) (w 0x13a427586cd0e6a 0x38e2bf8217067a 0x12bc39a81710279 0x154107864682e3)) (q (w 0x1640c442178d22 0x98c41b42cd810e 0x21aa16ec4f105af 0x1cc33442ed8f5e) (w 0x15444c864685e7 0xce433443078d22 0xcba103c2070633 0xf641fc432580e6))) (q (q (w 0x154002433d866a 0x128a1a4c6910c8e 0x3a43a1437f8162 0x2bc06980c70bb6) (w 0xe261a482a90d22 0x35a1e1c8870279 0x167a06bc007001a 0x58c0b985db017e)) (q (w 0xfea1f5c3490d22 0x85c16086910632 0xfac160c61b0692 0x2fc0698679106e) (w 0x19a218cc6a90bb6 0xb7430d80af0a6e 0x1aa434883eb0632 0xbcc18c43ed8cf2))))))) (q (q (q (q (q (q (w 0xe8416142f38c36 0xc3c1d383a50587 0xc3e19683fb07f2 0x682161c3a70585) (w 0x7641c480db0476 0x12b430d83490bfa 0xcd416184e90966 0x12bc290830f066e)) (q (w 0x2bc09e84b50a16 0x19a41f582f30632 0xfb41bb80c70b3e 0x68634d86570d22) (w 0x68427c836701b5 0xcdc19a82c307ee 0x195c34d8669061e 0x31c2cf83770d22))) (q (q (w 0x142c25984ad07da 0x4f42578521096a 0xc641f580af05e6 0x686166808a81b7) (w 0xe5c1a481710dd9 0x186c03982dd0cf2 0x38c15841718bb6 0xd2430d86a9042e)) (q (w 0x8ee16086a881c7 0x1a42160c1b70ac1 0x1aa430d8349040e 0xc441d142078476) (w 0xc1c1ee87350a4e 0x16f42cf83a50586 0x13f40e7817902fa 0xddc2b584bf071e)))) (q (q (q (w 0x36c1a486570d36 0x5c4103839701c6 0xce411d861b042e 0x19e2071c6a90d22) (w 0x1ab411d80e305ae 0x147a071c669040e 0x1eac1af80fd017a 0x176c2cf85bd0afe)) (q (w 0x58c0b9816d02ea 0x1a441a480db01c6 0x3941da808c81b7 0x4b406e808c81c7) (w 0x25c13e417180b6 0xdac2484097845e 0xcb439f87d8839f 0x3dc30186e4840f))) (q (q (w 0x8ee0898186842f 0xb0e00480cf0479 0xb8a166c20f1025 0x59c33742d7829e) (w 0x99e2d882670b26 0x2f418181810e0d 0x60643f863a817b 0x5742d888cb0b9d)) (q (w 0x9942c9866f02ce 0xa34133416785ae 0x59c2f7821b056e 0x59e0a782d70516) (w 0x2f42e741818302 0x19bc0b981630b26 0x1ac31d81810b62 0x96c31d40bd82ce))))) (q (q (q (q (w 0x15d4337817511c2 0x29409640bd817a 0x6060f5882082cf 0x6ae0d581af0439) (w 0x120a10dc42b0e79 0x96e107853d00e6 0xf12132c33907f5 0x6bc238426787b6)) (q (w 0xb6017802c835f 0x99a031c063040d 0xbfc031420781da 0x15f435186670c1a) (w 0x5560aa855c84cf 0xa2e14982971159 0xa3608281090a7d 0x14fa15bc27f0ff1))) (q (q (w 0x19da16bc0cd01aa 0x3dc31842dd88f2 0x21d431f42e38d06 0x7ee10781fa85e7) (w 0x64a183c4a50f6d 0xc1c4354193862a 0xc3e0c1882c860f 0x1dca188c1050255)) (q (w 0x1cc19843158532 0x174c0ad82f28633 0x18ea074c0e90b2e 0x11e432d42f388f2) (w 0x186030868e866b 0xc6219bc36d06c1 0x1a2a1a4c6710e7e 0x1f6c347435f8806)))) (q (q (q (w 0xdec19743678c1a 0xdb617f85fa86d7 0x1d7c369437b8d1a 0x15432f4389838e) (w 0xa43be4055800a 0x8c47740298056 0x25c0f380988747 0x12c078865c878b)) (q (w 0x192c2e680d70272 0x1c9a06bc0af0bd2 0x1dfc0f383890e9a 0x3c612181c70462) (w 0x26627a8099032d 0x3404b83c503c1 0x9440788224812f 0x106c1fa40f18462))) (q (q (w 0x8c404b825101e2 0x8c420d8250812f 0x210414b804683cf 0x71c04b8081032a) (w 0x1184123840f04a2 0x235a040c23103ce 0xa5c0cac85504c2 0x79e040824301a6)) (q (w 0x75406b84c5002d 0x4e403680e70efe 0x56c25786cd0dfe 0x97c155859109d2) (w 0x17342f5820f0382 0x14333863910aa 0x2bc04b80550486 0x79c040829704fe)))))) (q (q (q (q (w 0x3541218194812f 0x25e0408297012e 0x15a206bc77903c1 0x26406180d70302) (w 0x20404b804709ea 0xdca02ac0550462 0xc5a040c00d0232 0x26204bc2d10752)) (q (w 0xa6c03f4099808e 0x4e607e817a81af 0x145a0bdc00708b9 0x341b94181858a) (w 0x70609b8758832b 0x6020b8c18302e1 0xe5c13241818592 0x78608187528307))) (q (q (w 0x79e39980450289 0x89614b82930e99 0xb4424883231041 0x11a42158429044a) (w 0x8961128490848f 0x1f8402180250349 0xa6e07685b48527 0x103434e80370919)) (q (w 0x39c43c42ab881e 0x15f2164c3c70782 0x974000431780ca 0x215c07b80628003) (w 0x4d2031c5790cfa 0x47e092811f0076 0x173432e80f70c45 0xd6411a846484bb)))) (q (q (q (w 0xdce0208124846b 0x197c34680630c51 0x4c403f40638ba6 0xdd43244389829e) (w 0x19f41bd865e86eb 0x96c347437b8ba6 0x92a1e2c5d30cbe 0x1f3a1eec7910d66)) (q (w 0x93a0f9c88103e6 0x21b42e943eb8d96 0x1764039866687db 0x1006236848687eb) (w 0x90208fc11f025d 0x4442f2412f82f2 0x40354403822a 0xfdc07d83f280d7))) (q (q (w 0x18fc0b4857881f7 0x18e20b4c16b0b6a 0x18c20b5c6450672 0xa6403d43f38672) (w 0x294188407b851e 0x91612280e4851f 0xc462d782830c71 0x1a4a205c1d70cc9)) (w 0x5d42c0441382da 0x5e42c044198d26 0x4318b7e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193),(1,4427691501835755520039),(2,46),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,11143157505202449629224),(12,986391685037899935),(13,515043509127709532471063355532),(14,109962371203209),(15,62871485144761566481203340),(18,118761685377159),(19,118211594215559),(20,133604018970759),(22,59847953079089831810809991),(27,133605495619799),(28,2312459633934371870328195140411426),(30,6494024117452704669832),(35,133603280773259),(37,1094495120404078731),(42,16308985934),(43,9003105606939157643476),(46,7564029863616033464461),(48,117657945636953),(49,65893320069440622379532320),(53,14362820694),(55,267427390608980068933149515790),(58,175929444278304),(61,851283144514666529),(62,105563317993505),(63,105563720744993),(64,14698373267),(72,86441553765684210439553055),(73,1044959372861169865),(74,321263112565330333312722423503567937839244),(75,9187505487634125914247),(76,1094478076094636166),(77,8929206035155875692742),(80,1089987120783999126),(81,64383048328715367900954771),(83,27808651491857247890653213),(90,86441406191725022686732313),(94,14362001441),(107,8080619765770252140577),(108,10588940040805330313248),(109,1982578),(113,37887480728195765903539943364824760456),(116,105563720712225),(117,1089990971020664967),(119,4219216619733198953004432920502408),(120,133603213394070),(121,29319808829428677921341469),(124,1508768001938546720),(125,106392556360412147690963023),(142,91277847339953085911261201),(143,4462669911486872350414054800654482),(144,1876188),(148,264946977058585738679398121486),(151,87421711687815),(156,87421711704209),(159,7084198295981418356761),(160,1121521666306441416),(168,94018781454477),(169,299613830707999702000601530415),(170,1441187618846138397),(171,58035339139943329654644769),(172,91280983642259673844105254),(175,105563720646689),(176,117658348314654),(179,66496823744058005826723980),(180,105563586428961),(181,105559626489920),(183,83572547919905),(184,4462667441652123926058495919726737),(189,1094492919501676683),(191,5866771760855215292512),(192,118210990121095),(193,12987485171139580911648),(194,8043645193034236928064),(195,1026923530653221003),(198,282282671080404632231871774751),(199,9187573048775831920855),(200,534855082268526168386226962446),(201,7564079388915934544008),(202,12550619283),(203,94018043199622),(204,98416089710726),(205,124804368777350),(207,13355929156955920621615),(208,4219216619733752382352090463322248),(209,9150449839109366169734),(210,95117554827398),(211,968372336846856334),(212,279806791223248854758038175773),(213,12886384817),(215,16711647413),(218,1982691),(220,118211795427475),(224,86446239720557494717898774),(225,4421830241781642729412984909938705),(228,102815075917981),(230,70427603630808318149271692),(231,134154714505404),(232,1908953),(233,128103306305670),(236,1441205211435073561),(237,842259452316958854),(238,737839769391406242160554893322),(240,986375740105891990),(241,58035339135439730027274273),(242,36574175444396339576037408),(243,66194592298163197122363531),(248,123314123386405014953541657),(249,136905506914477),(251,963872582959571002),(252,264946674421302480245042307086),(253,11142342363015744405542),(259,12765583798203610259485),(260,102816485294234),(261,133605092712583),(267,27506087995559712257204238),(268,986376289995858059),(269,136905506881705),(271,564549020739889268130908872841),(272,1094478076094685318),(273,102815478497427),(274,1099003118413635752),(275,1378164161628233746),(277,16309305525),(282,1094498968694907027),(283,1117027414004367540),(284,968376734893449369),(285,1026923530653261963),(286,1089973375546343570),(287,120409073991837),(288,87971601719431),(290,7969808679346279465096),(291,75264598438094561705885883),(293,14508844018487257410519054),(295,65289927079803932852248712),(297,63475689917244338323857497),(300,986406526565703814),(301,34155069282436737415774239),(302,981886983951990811),(306,12987016787981637378080),(307,43525462013698355010723866),(310,48060594291948071934803992),(311,109411771653779054783848495),(312,12322861940434916655118),(316,133605092925618),(320,118210050703507),(322,102815746965651),(324,105563720106017),(325,103916399558768),(326,842259452384034928),(327,56826413324833400894414988),(329,972895728488824975),(333,702614324535320603),(334,58034269170230913495998497),(335,3407841001077535926276414782881841),(336,842259452384034894),(341,125908712874098),(343,1292568831142920221),(345,118207567044691),(346,968361891486474385),(347,157792602693664),(352,6161505280986202767374),(353,1089973375546417287),(356,856711332602670283501880361034),(358,4169432579004432769056),(362,1468220762355195910),(363,118207634554992),(366,14362239088),(367,16376365229),(368,8412701696994047139994),(369,981886980864598043),(370,47153494035810483368894497),(371,435805674616520401644369838214),(372,968361891486384262),(373,86867928817694),(374,792338148697296961379989053472),(375,968361341193633816),(376,8117382631936224346265),(377,117660630016064),(378,102815948316811),(379,7969930299079226892424),(382,103915124400186),(385,87421711687819),(387,279807093454649707523289243680),(388,8929210537651897254026),(391,65289410557456870878118033),(392,864776895597092923),(393,32947139713123221101887532),(394,102816283877533),(395,648579924294492175),(396,12322780866295170981919),(397,3579082729848245288992),(402,12322785372643577421855),(403,134156727574675),(405,12322906976431257542726),(410,14362239054),(411,1103514964244193426),(413,85769423691809),(414,12986944727088460570656),(417,3579078221848289452046),(419,57491443542417847953778846112267059206),(420,23879015370789649801011222),(421,14430126215),(425,133605428519125),(430,8966135553199758000274),(431,125906967576609),(433,120960037912749),(434,11142189231282564972561),(435,1179729),(437,12322825909438941618190),(438,264946674421302465400494309390),(439,133605160050835),(441,8043618172539877081231),(442,1116998271308333089),(444,29319845736439718850330655),(445,65892286772514129080172558),(447,1012654900665982928595003195398),(448,29319661219454985995280398),(452,66498004475292510776819745),(456,842257802512646278),(460,11584848044703789326362),(462,136349643120727),(463,106115422830746),(465,133603213303943),(468,1121521666105204940),(473,1121521666105114777),(474,125359158403281),(475,194068164870176),(477,9187573048773214306472),(481,14508844018487257410486286),(482,5829603508593728241696),(485,1026919682631073959),(494,475416732968334788916393795610),(496,1026942225773822109),(497,1094495670428213395),(500,864776897878794299),(501,564565645203929936007949082760),(502,86867861430287),(503,1089990971155439762),(504,118761685827737),(505,837722862441324602),(506,86868935172111),(511,5387070839943407607833),(512,133605428207773),(513,8080538682834816122944),(515,8966144560948835467411),(517,42884913291307),(521,1116958682647896093),(522,1932159145617358880),(524,1116971880478679073),(530,981904030141407378),(531,1621361843598065704),(534,1099008064873668765),(535,34155991763778153507848224),(536,9150310227519171952656),(537,235299850911776),(539,136353804386393),(544,87971601793171),(547,120960977617035),(548,27808651491857247890653210),(552,12765583798204147130397),(555,118211594018951),(556,4169256920475211399182),(563,968361891486376071),(565,842260551895662704),(569,9664208945),(576,105563720335393),(588,14351864145614343323654),(589,986375739971518560),(590,133605830860978),(592,14942159955973048975366),(596,3547451),(599,3383583),(603,3514655),(604,3547423),(605,1441214007527866385),(606,14499591248083033849922),(611,3350823),(613,3350827),(616,3481903),(618,3547439),(619,981890282486972449),(621,3383611),(622,3416379),(623,32644945066126123295170586),(626,3350845),(627,80273610948675),(631,3547457),(633,224308426063958),(634,133603280773290),(635,3187015),(640,119853277724753),(641,2398346977998295793690),(643,125359158419656),(645,3481935),(646,24181431311148993462222862),(648,14161502355),(649,1089990971088363721),(653,3514715),(657,27808651491859996669722653),(658,1094478076094660755),(663,119311374590104),(665,3383659),(666,968376734960574611),(670,1441214007527989280),(671,80273610948720),(672,1026941125658214554),(674,3416427),(679,981870488190722141),(685,1026919683100868776),(688,2398292928205429145614),(693,118761685508231),(694,8966144560948835467414),(708,8412701704141543784598),(722,102816283836554),(723,19647258443765338347929626),(752,133053390512263),(753,87971601817747),(754,864771402066083904),(755,133605831188693),(757,80273610948686),(762,80273610948704),(765,24181431311140196295327758),(767,2914887322415409610766),(770,986406526632845459),(773,1094498968963571890),(775,977386683061469328),(777,121510732496924),(824,10551893420373096783894),(832,864774698855833633),(855,1094495120471548102),(856,79172421287985),(857,105562780344367),(858,12322934001327489499206),(861,1094495670428688586),(863,10551947470165694996502),(865,238048629882912),(866,157784281055264),(867,837722313356206107),(869,1026940026482163865),(870,3383599),(871,12986944725439260139551),(874,1026940026280878283),(876,9187573047676253159636),(878,16644751472),(879,16644751456),(880,136352327458880),(882,10551947470165694996494),(883,136903627710614),(884,11142315338119512449038),(886,226503757791264),(887,1094477525801844870),(888,118208171557006),(889,8412710711340798976150),(892,16375980203),(893,1445688469694529562),(894,136905506832562),(895,19647258394216945615552526),(896,103914385440826),(897,1508759207657734176),(898,87971601793177),(900,3514721),(901,2892097),(905,120410080518298),(909,986391134678106271),(910,14315123807345938333762),(911,1876156),(912,136353804664890),(913,136353804435486),(917,2892079),(919,136905506963634),(920,19647258394225192422604814),(922,3383631),(923,87421308977238),(924,29319698112943135964528654),(925,3416411),(926,136905507012824),(928,103916399558752),(929,2398292919958622093326),(930,102814673166397),(933,827009236169709322316370542671),(936,14497276039),(938,968361341596418201),(941,29319845686895725909377038),(944,720663361889640587),(945,10066747431),(947,1017932277471559785),(949,136351925076011),(950,79169199677487),(954,7084401006900703273116),(955,11585302961049959882794),(956,136352328163480),(957,7084387452663326171179),(958,133603213492374),(959,133603213525146),(960,15839494205),(961,29319845722916825407553568),(963,134156727894203),(964,1094495120471548054),(966,136905506963643),(968,86871082655759),(969,86446239720593228845801486),(973,7084252339176946802713),(975,104576031436796394391986205),(976,1292586425275514912),(977,29319698112917294823981070),(978,837756402579128347),(979,837756402579406875),(982,29319698112943136233275424),(983,102815746965565),(984,13577312604388730871887),(986,864777994169081871),(987,111225344855148633803726895),(988,1585381974309830688),(989,864770297587687439),(990,118761685926023),(993,810742502202261534),(997,864790096045736000),(998,7084391984856363483200),(999,136905507045596),(1000,94904624852840169098043423),(1006,995415378779332754),(1008,11544125583),(1014,91270203826323),(1015,133056477839526),(1017,716157561896435770),(1025,12322906976431257542670),(1026,968361891486474387),(1027,968361340858089606),(1028,16376365260),(1029,968361340858146959),(1030,1022604971449958754996294475818),(1031,5866758252255289360518),(1033,4169432579004432777248),(1040,136905507045564),(1043,972895731106177177),(1044,125359158263965),(1045,12987016787981905813536),(1047,16711909557),(1049,5829855740962542395422),(1050,963853889651286094),(1054,1026923531391565992),(1057,1094495120471548039),(1061,16711966892),(1063,1585388571379499040),(1065,1589832795231215648),(1066,98967590600782),(1067,119853948862539),(1070,98967590600800),(1073,136354072518746),(1077,11806425149670160719904),(1079,16711983320),(1086,12987485162342346924063),(1088,136905506914492),(1092,11585037196439035723823),(1093,16644980950),(1094,34155733486838174628306976),(1095,32342344752912628957028366),(1097,981870485908709403),(1099,2398342459554523226126),(1101,1292595219824762912),(1102,1950120765420855328),(1103,34155733486843122430631968),(1104,8117346603139205382289),(1105,16644980814),(1107,16643940448),(1109,124805778129034),(1110,98967590600816),(1112,586850375942205011821372760096),(1115,117660630065216),(1117,1116994970222714923),(1120,73450656238788712510881960),(1121,102262097961003),(1122,837756396002205711),(1123,711652310518341665),(1131,16644751438),(1138,702645112270495777),(1149,16643940464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568098,get4 s2568098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c43782430775 0x1bec0aa421b9102 0x5b42c641558506 0x16d221cc5830b2e) (w 0x6540cb444382ca 0xef422780eb0086 0x6f40c3444b829a 0x190401182850bca)) (q (w 0x11d432441bd8de2 0x8ec22ec261050b 0x191c32080eb0bca 0x20f412f818a88bf) (w 0x9ac3208701052e 0x944405845f0032 0x51c37881bd0446 0x179200cc0d301e2))) (q (q (w 0xf94099418b808a 0xda43bc80ad012e 0xa4c22b80e10c1e 0x9d40f4880b0bca) (w 0x16943f0822f0452 0x64021844b0c7a 0x1bc407881470c8e 0x115a00cc64101a6)) (q (w 0x7cc10d40ad86aa 0x4ce0c2863e81c3 0x12520c2c0f7078d 0x6f6152813503ea) (w 0x9920f4c20f085d 0x36a10dc53d0e16 0xa6427a40e181c2 0x9cc3b182008453)))) (q (q (q (w 0x12c425a84dd09a2 0xf543ad422f8276 0x9ce1e983cf05f2 0xbe4290884f0799) (w 0x39c09d85fb095e 0xdfc0f8427384e6 0x43e6801884eb 0xbe600086068527)) (q (w 0x1c721b4c0ed0b55 0x9b21bfc3d707b2 0x231c0a782410bc6 0x5bc2cb82a90872) (w 0xaa630580da84db 0x70a1e6c50f065d 0x15e4347865f0d62 0x70e00283670d1a))) (q (q (w 0x36a1e9c46501b5 0x9b42c643d78dfa 0xc5e18b8666885f 0x36a21cc8330bb9) (w 0x118c06d435586aa 0x8de22782368897 0x6d222fc6ef01b5 0x113c1b041b5889e)) (q (w 0x118623480da86c3 0x36a1a7c34f01b5 0xd6406d435b86b6 0x116e22d80da86b3) (w 0x36a118c23101b5 0x1f3c06d42338466 0x11963be80da88c7 0x36a04dc44f0135))))) (q (q (q (q (w 0x113c28944698bce 0x11c635780da88db 0x36a23dc44f0bc1 0x15c06d418f831e) (w 0xdbe1b780da80af 0x8f21f1c3e301b5 0x1e3406d423d889e 0x120e29280da88ff)) (q (w 0x36a243c72f01b5 0x1e1c06d448f9086 0x125641080da8923 0x36a24bc49d01b5) (w 0x15b406d404b8096 0xc9e19380da893b 0x36a24fc88101b5 0xd7406d422b8456))) (q (q (w 0x128e227888a86bb 0x36a252c44f1145 0x113c075427984f2 0x28622780a081d7) (w 0x36a203c40701b5 0xdc06d417b82f6 0x82e10580da806f 0x36a1a9c35301b5)) (q (w 0x11c06d44a78d76 0x88611080da808f 0x1fba161c44f0585 0x1dfc06d44ab889e) (w 0xc262278308895b 0x36a259c8c101b5 0x1cf406d44bf8db2 0x15602a80da8983)))) (q (q (q (w 0x36a123c24701b5 0x26406d40f181e2 0xfbe22783ee8133 0xcda1d1c3a301b5) (w 0xa406d4337889e 0x7ce0f980da8053 0x36a1ddc3bb01b5 0x8d406d44018802)) (q (w 0x8a611480da846b 0x36a227c78901b5 0xfa431840ad815a 0x4fe0b9813e81b7) (w 0x5fa136c17304d9 0xce43d6417f88ce 0x37606e80848987 0x2d605a839b0f41))) (q (q (w 0x104e32484130b7d 0x51a20cc4190c91 0x11dc20944c581fe 0xda61b4863c8827) (w 0x2f214dc29b0cf9 0x11dc05e44c988f2 0x134600080e8899b 0x201418184670bc9)) (q (w 0x10bc31f813f09c3 0x4fe264814f01d2 0x3a409f82b502dd 0x4fe0a784c90002) (w 0x18fa0b7c1730885 0x5be217816f0f36 0x3aa09fc001027e 0x11941798019022e)))))) (q (q (q (q (q (w 0x12b200cc0210046 0x10c3e6829305e6 0x1aa00cc0190bca 0xb942f2402188f2) (w 0x17d40ba85e48087 0x20d432f40138026 0xb9613f871e82eb 0xa9c1f382ab00ad)) (q (w 0x10240d9848d0e3e 0x103416781b1081e 0xa9e1ea882a80af 0x98c331813f1119) (w 0x6b43e584750d42 0x1a6434581b10366 0x48402b800507aa 0x166411c85b680af))) (q (q (w 0x1f2c0b9816d06be 0x1a2c0d881b3035a 0xb94435412180ae 0xe5c132852b09de) (w 0x19cc331812110de 0x124423a84790d42 0x15c345840f0812 0x6c40d981ad0f96)) (q (w 0x15e00080050d32 0x169a090c29d0be9 0x124096413f81ce 0x42c389403f807e) (w 0x53c01f807e8093 0x6b61cb80e0807f 0xf940d8c361006d 0x15c16841b38596)))) (q (q (q (w 0xaae02b86d4853b 0x1bca167c0570d95 0x15c28342d180ae 0x4602b801085cb) (w 0x2a007c057001d 0x15c1d4400b80ae 0x50602b814086bf 0xed20c7c057031d)) (q (w 0x15c1f043a980ae 0xece02b83b2876b 0x156a1f0c0571051 0x15c2a043e580ae) (w 0x103602b85888813 0xb82207c0570939 0x15c0c342e180ae 0x101e02b8406830f))) (q (q (w 0x12ca071c05701c5 0x15c11d444380ae 0xf2e02b83ca8477 0x25a123c057048d) (w 0x15c1dd409780ae 0x87e02b821e8777 0x1f202bc05707d5 0xac402f814f0112)) (q (w 0x83c27784d50dd2 0x7d40cf868f0a76 0x212c31f800503de 0xecc25f83fd0002) (w 0x122c1af83710752 0xc8c21e868d08c2 0x11a20cfc49f092a 0x67c214829d0822))))) (q (q (q (q (w 0x127c24a83230c52 0xe7c1768636833f 0x10ec0ea81d70c42 0x12dc274813b01ce) (w 0x133c26986cd0a8a 0x19620fac2bf0576 0xa5c1f2847504c2 0x3c413d827d0412)) (q (w 0x1ebc37f4209815e 0x8261cf86370412 0x82407385ff0c95 0x7f40ea86e90c42) (w 0xaec0c241d583ea 0x1ad43284185857a 0x5b438141f58a16 0x19442d686b50672))) (q (q (w 0xaec15c83d507ce 0x9f614185a68413 0x118a176c3df0281 0xafc21a843d0412) (w 0x14242a280010c6e 0xae415d86510d6a 0x11dc32c864b0ca6 0xdba15fc6550c9a)) (q (w 0x96427385cb10fa 0x18dc10483cf088e 0x1cd429083390002 0xaec32886b50696) (w 0xafc1aa86550572 0x11dc32642098c96 0x9b40d687ac857f 0x98c01b86510672)))) (q (q (q (w 0x431b82bb0572 0x6b610480550caa 0xce4136839b0f59 0x18dc15d82b90ca2) (w 0xc8e2c786550002 0x1540d6864d04c6 0x1ec1a48608835b 0x35406980990b96)) (q (w 0x2bc15d82b9018e 0x192c0d68659057e 0xd2620d846480f7 0x139c1e58297008d) (w 0x6fc1a482350456 0xafc03d8465038e 0x146203dc1ad0cb2 0xaec15c818503ea))) (q (q (w 0x1ec31082090c9e 0x50a0d6c6550c96 0x19341918177017e 0x114407385ad0de2) (w 0x1ad4284873b078e 0xaf415d82b90ca2 0x824327807b0c42 0x6b42e586550c96)) (q (w 0x97c0f984428287 0x11dc0bb82f10cb2 0xf041ea864d0646 0x16b40c285cb01ce) (w 0x188415e83c701da 0x1cec104864f00f6 0x50c02f83310a12 0x6b615d82b90c96))))))) (q (q (q (q (q (q (w 0xe5c1d380e10cb1 0x1d542c7826d0986 0x172c2d68651035a 0x6141ea80e701da) (w 0x142439d83c1078e 0x192c0a1805f0662 0x193c32a807b0c42 0xaf415d82b90412)) (q (w 0x18da03dc0010c6e 0x143c27780010976 0x195415d82b90662 0x17c0a781790ae2) (w 0x3b606986f1028e 0x9c01583ef0725 0x3fc07e823d09ce 0x34c03d81030202))) (q (q (w 0x1932015c64b01da 0xae03d802b08f2 0xaec15c80f90d69 0x195430480010c6e) (w 0xac2d6816d0c96 0xae32880010c6e 0x172c0b1820f03a9 0x194400086370056)) (q (w 0x194c32580730caa 0xae304802b0b96 0x1a603480f50275 0x4e409783030bc9) (w 0x9fc099844880f7 0x75c17f83690926 0x125432440ed877a 0x29c31d827f08ee)))) (q (q (q (w 0xef407683d5006e 0x29e0eb85ab05fe 0x14e428d82070c7d 0xbfc053843d04de) (w 0x7b410e40a78b56 0x984005401b8036 0x3d6362813a81db 0x53207cc34d0539)) (q (w 0x45c06880ff80f2 0x28e1a880a28267 0x203a0a1c1790569 0x3f400680090272) (w 0x95c07641858192 0x6b623b806a81db 0x756287836b07f5 0x14fa0fac39b07f5))) (q (q (w 0x552103c1190236 0x18c42ec80e71186 0x44432281190b76 0x4460008005020e) (w 0x101c22584610db9 0x466088835b0466 0x19dc1ab82d70819 0x444006811908f2)) (q (w 0x4661ad83d68223 0x3ee347806101f5 0x55633388030d45 0x24220817d101d) (w 0xc6a0bec0b7001a 0x16ec2a7816d04a6 0x1aac00080db0c8a 0x27c05b82630d1e))))) (q (q (q (q (w 0x3f4088800908d6 0x23941fb40b782fa 0x53c40240fd8a9e 0x1a3c03080fc82fb) (w 0x13bc23982b080c3 0x125c13442098a56 0xacc228421d890e 0x1a0c347806101fa)) (q (w 0x10cc28d87090b76 0x32432280db02ca 0x9ac05b859d0002 0x36e08881850b76) (w 0x36c318810f0e89 0x132c18081dc82cb 0xcf41cb81f10322 0x1b34384820101fa))) (q (q (w 0x59415684e909da 0x81409c854f0cce 0xa4c0db85610d66 0x53c02f80010502) (w 0x32c29a814d000a 0x44434186970012 0x18c408780b70b3a 0x32e015868f01b6)) (q (w 0x13bc00081d90c89 0x9fc18a80610a56 0x19dc23c845f0906 0x34004868f0196) (w 0x43c05b859d0222 0x76a030c0db0c62 0x2de0068009020a 0x1c72065c02b0941)))) (q (q (q (w 0xac25e40db8056 0x596015849881fb 0x54a01cc02b0071 0xac18941538056) (w 0x76601581f08323 0x9d20edc02b06fd 0xadc338402b8056 0x77605780d50132)) (q (w 0x13a407384af0275 0x7760ee82ad01e2 0x9c11880d504a1 0x12c256402786aa) (w 0x44401382070a7e 0x58c11c85d8804f 0x1a3c322833b0d02 0x153c09485d88097))) (q (q (w 0xa3423586a307ea 0x82c078800501ce 0x1a3c01386830cce 0x772013c0010096) (w 0x17641fa827f02b6 0x34c04c80050b3a 0x9c33380d5018e 0x78a013c0010c8a)) (q (w 0x6c43ee404b82ae 0x1ee000807a8133 0x68a05ac15d0169 0x4dc1ee41298002) (w 0x56e017819282af 0x8f20aec20d06c9 0x1dec321419381aa 0x187c0b185c68347)))))) (q (q (q (q (q (w 0x16415281348363 0x78e19c827283bb 0xac272819d050d 0x67605983d903b2) (w 0xb5417d84f701b5 0x148439a832f065a 0xab4109819d07f2 0x1b9409e80b30562)) (q (w 0xe8427784b900d2 0x1a619c8343074a 0x84c21381910f61 0x4ec25786ed042a) (w 0xfe407e83bf0a62 0x15241968803067a 0xe84034850f0a56 0xcba034c339074a))) (q (q (w 0x187a059c2710a02 0x91206dc63d01ee 0x5fa07ec0c5005e 0x1d842fa413d900a) (w 0x119c13585350fe6 0x2940ee801082ff 0x67618282e08323 0x116c1a780990379)) (q (w 0xb0c01280df0016 0x8e412f82510696 0x24000816903c2 0x53c068802300f2) (w 0xfbc1ca402384aa 0xc8404140798726 0x8c0a5408b8116 0x1f2011c0d1029e)))) (q (q (q (w 0x8c000814f08ce 0x57c0ad82ce8047 0x40a784a701d2 0x266056848f0046) (w 0x2641da83af01d1 0x8c000807f091e 0xec423a83748133 0x401180e90132)) (q (w 0x72c0f6800a8133 0xbda056c08d0262 0x16414e800b05b2 0x9404240d180b6) (w 0x39405580d10263 0x314017809901fa 0x53c074807f02be 0x4c204cc0230002))) (q (q (w 0x40af814f005e 0x8c00080e90046 0x56e01184d08263 0x3f407280ab01a1) (w 0x56c062815f005e 0x8c000814f0262 0x346011800100fe 0x1c1d181250159)) (q (w 0x21404681ab0012 0x57c03f805b029e 0x4c60d88628815b 0x115c07581b30159) (w 0xbc04280990012 0x1fc167805b029e 0x8c068800102be 0x266011800101d2))))) (q (q (q (q (w 0x2b6011800102bd 0x4056802f01d1 0xc7c249402f8046 0x72c00581ed015b) (w 0x60414e808b01fa 0x31407280ab004a 0x26403f80e9005e 0x8c0a7800102be)) (q (w 0x6043de829d0366 0x31407280ab0012 0x1fc074802f029e 0x1232005c0010046) (w 0x2c167831f0752 0x4011809901d2 0x49406f812c804b 0x941248237094e))) (q (q (w 0x1fc0048007029e 0xc8415583b10752 0x3a400583ab059e 0xa6400080230132) (w 0x2b4000802300fe 0x2c04c82cf0752 0x1e000802301d2 0x1fc1ab810701ad)) (q (w 0x124090400b8002 0x403f80070016 0xcc0e580828047 0x2ac450829d001e) (w 0x42c02283050152 0x4841f3804f007e 0x3a4003814f0016 0x8c000815f00fe)))) (q (q (q (w 0x10bc17781e08017 0x42fa85e502e6 0x2c0a78605000e 0x53c06081e68047) (w 0x53c10c807c804b 0x2c0008023004a 0x1dc02185f48047 0x5bc0b480c1028a)) (q (w 0x181400380010046 0x126a011c00b029e 0x8c08a81030086 0x40a7800b0c0a) (w 0x5b42df400b800e 0x209c1d88475050a 0x5bc0058123013e 0x10741e940238002))) (q (q (w 0x8c012c3950fda 0x2740b780c1029e 0x2c0008123013e 0x27c04e80248047) (w 0x209c1d8869308ea 0x53c091809f0046 0x40b780c10016 0x5bc060814f028e)) (q (w 0x1dc0a540238002 0x5bc0b480c10046 0x50c011c001029e 0x1c0be8012804b) (w 0x3040a784c50002 0x8c012800100fa 0xc840b383608027 0x87a011c2cb063a)))))))) (q (q (q (q (q (q (q (w 0x3a012c24f013e 0xb24017c2a50546 0xcac17f85090e76 0x94090804f0902) (w 0x53c1a2838504be 0x135c0af807f0666 0x1c16982890016 0x96000801301d2)) (q (w 0x97c01780df023d 0x3a403f800b029e 0x400380130242 0xfc2008190807f) (w 0x1fc0a7847504be 0xec41ba815f05a2 0x3a40638025071e 0xd82012c0130002))) (q (q (w 0xba011c023013e 0xd64090849304be 0x1c0a783950046 0xc7c1d583a900fe) (w 0x31c00080e9059e 0x4c07480250016 0x3a401283f10002 0xba011c0010026)) (q (w 0xdcc012c0850062 0xc3a01fc12d026a 0x137c0024043875e 0xc2c17f8329087a) (w 0x135c073800d0902 0x4d413f81310512 0xa741f0805b025a 0x2c000814f0086)))) (q (q (q (w 0x6e405d80230026 0x4c000815f014a 0x36009800100fe 0x1fc01b846d07c1) (w 0x10e00980010016 0x2c011814f007d 0x1c0068121009e 0x4009815f00fe)) (q (w 0x72c046403f8086 0x8c0a7802f0062 0x1c0068121009e 0x4c000807f02be) (w 0xa740f78094805f 0x2240188033001e 0xbc1c48373010a 0x10c01f80a90156))) (q (q (w 0x1fc0af8121009e 0x2c0038001029e 0xbe00680230026 0xe2409a837301b9) (w 0xf840af807f029e 0x13c00583af0046 0x1fc003800d0242 0x4009802f02be)) (q (w 0x10f4101806e8067 0xdc19481710902 0xdcc144800508ea 0x4c4011805f008a) (w 0xebc14e800b09ae 0x13c1d883750756 0x1fc003800d0242 0x4009802f02be))))) (q (q (q (q (w 0x4840278033004a 0x53c006807f02be 0x8c00980070002 0x2e000801301d2) (w 0x3605482910255 0xa5414782f50241 0x2c003814f00b2 0x40af807f01d2)) (q (w 0xa6413d800a8027 0x2c000807f0212 0x8c0e5803c8047 0x424006800f0062) (w 0x1fc074800b029e 0x8e009800102be 0x4401881cb01c5 0x2ec052800d025a))) (q (q (w 0x53c0118121020a 0x1fc074800b000e 0x36009800102be 0xa74008822d0145) (w 0x2ec052830f0062 0x4841678057020a 0x4c006804f00b6 0x53c074807f02be)) (q (w 0x3600580070002 0x3040bf804b028d 0x40a7816f02d2 0x1e005800d000e) (w 0x1f409e817309c1 0x340038239085e 0x1e0a780010016 0xb92005c3ed06f5)))) (q (q (q (w 0x46c0c3400d8852 0x38400684c08023 0x4e21181e8801b 0x19f2011c21b0009) (w 0x44429f40258d8e 0xdf41c18738805f 0xce23a86348063 0x7e201ec0070945)) (q (w 0x23ec3538339041e 0x14252807308ea 0xa140198863114e 0xfe0c680048067) (w 0x18c401980438d46 0x12024c6670d06 0x13e19c804b83ca 0x15e31186350c52))) (q (q (w 0x166335803f0d4d 0x12bc02dc4e900e9 0x13c01f868c80df 0x136201fc05700b2) (w 0x54c04782270196 0x1410780670fa2 0x1b9435f80150cca 0x17a402d84af09b6)) (q (w 0x5602b8059007e 0x1a1c33e85010095 0x560248033002a 0x18f417c818d0c85) (w 0x5401986390c3e 0x58c00386de802b 0x133201fc0150067 0xfc3248049800e)))))) (q (q (q (q (q (w 0x1b840354015802a 0xf3c0ce80f8807f 0xe2c050404b8216 0x1aac3b5825a809f) (w 0x11d402bc0050cd6 0x15a01ec285007a 0x1202bc13706ea 0x4dc1aa8273118a)) (q (w 0x18c419c87210c46 0x5401e86230c52 0xce444b85ba80b3 0x169a02dc07304e6) (w 0xc4433381d7041e 0x4dc02d86650f4a 0x6640cd82a880b7 0xd541f383e3088e))) (q (q (w 0x6b41aa834b00b6 0x15c01e8015000a 0x39c207405780b2 0xf0c12586df015e) (w 0x4dc1f681d7041e 0x15c346868f000a 0xcc01e801500b2 0x9cc1aa806a8067)) (q (w 0x5401e816b0dc2 0x4dc3da86390c7e 0x1924024803305f2 0xf6c29140158066) (w 0x39c1e880da8067 0x126157813a807b 0x15e17182670d05 0x15c21184731025)))) (q (q (q (w 0x2bc027838e80b3 0x1e4422c8743036e 0x26c09b800508e6 0x164245846f0042) (w 0xd9c09b806300ae 0x8243674057802a 0x4dc02b839700c6 0x11543e8405786ce)) (q (w 0xbfc258821709ba 0x18c435183f50122 0x10b202cc1370cce 0xc440d081ef090a) (w 0x75c12585a700be 0x188c12e88550cca 0xccc09b8339041e 0x1d440e980050852))) (q (q (w 0x15c12b82630856 0x14040028059002a 0x16e10780f480af 0x4dc031c00507da) (w 0x8402b868f004a 0x20e244801480af 0xfb4012805b0d1d 0x15e041805680b7)) (q (w 0xfda02cc0590a01 0x2c4015816503b6 0x1b425787090d7e 0x3d427484ed00ce) (w 0x188c2f4825d0b22 0xd04107853d0cc2 0x164041c1370672 0x541318501000a))))) (q (q (q (q (w 0x94031868e810b 0xa741868137010a 0x15c245846f08da 0xcfc0414057802a) (w 0x1402d850100b2 0x5402b83b1026e 0x1a410d40578042 0x1cc31586310b16)) (q (w 0x142c166815480b3 0x11f402c8091096a 0x166039826306ee 0x16602c82cd0d05) (w 0x16602c82cd0ccd 0x13bc25c853d0f25 0x16e03983250a1e 0x1c240e0802b0d9d))) (q (q (w 0x13b4033806d095e 0x83c29e80f509d2 0x199c2f4825d0b22 0xa74169830d00b6) (w 0x108c245846f0136 0x11b409b8059080a 0x94005402b84c6 0x4dc002802b0017)) (q (w 0xb8c1fa87a2804b 0x14ac277853d026e 0x2c015c3970d9e 0x8409b8025000a) (w 0x188a005c01500ae 0x10c333402587e6 0x100413083ba8087 0xec4041405783e6)))) (q (q (q (w 0xcfc01b80e1000a 0x16bc20083ba80b3 0xde41ea83db03e6 0xce402c806b00b7) (w 0x98428080250086 0x9fc06c809080b3 0x18e01b849f000a 0x19f4347889b0121)) (q (w 0x127a033c6290cbe 0x14ac17e83f907aa 0x83c1a186c30b52 0x4dc3138631118a) (w 0x10e021868280d3 0x1e8c035850b06d5 0x2440398063096a 0x382031c0f7000a))) (q (q (w 0x16a015c0370056 0x19c202dc26100c6 0x1bb403984af0062 0xac035805b0cba) (w 0x1640348043041e 0x2c130800500ce 0xe5c3b3400b802a 0xc94367844d05a6)) (q (w 0x1b0c287852b0a92 0x6d43118005041e 0x9601080250c62 0x188c00683970045) (w 0x2c00a8631004a 0x80c0c481cc8047 0xb5c1e1804b00a6 0x230c20b823d015e))))))) (q (q (q (q (q (q (w 0xccc1b383390222 0x504002807304c6 0x5409b842905ca 0xec1738156804b) (w 0xf443d381890082 0x230c29f83050096 0xb7c456402b826e 0x12bc27484850a7a)) (q (w 0x8f4057867104ae 0x941398357082e 0x14039842905ca 0x9600a82610016) (w 0xf9c3d380490b75 0x62400d4031826e 0x1742228493054a 0xeb4049401b8282))) (q (q (w 0xce400d88ac8087 0x8ba00dc33306ce 0x1dd43d3802b01aa 0x22b42228493054a) (w 0x95c13080051186 0x4dc02182e50282 0x107c027402b802a 0x1cc422287808093)) (q (w 0x12421081b70796 0x9cc1ab802b041e 0x10c17281410036 0x6d4130802504ae) (w 0x4dc002826300e6 0x8401180150016 0x124c22288548037 0x114c4444025835e)))) (q (q (q (w 0xab427484db101a 0xb940a0802504fe 0xae33281d704c2 0xac021c4290085) (w 0x6c01081b5000a 0x6e011800b002a 0xae00a818f0019 0xb941a982630771)) (q (w 0xc2024c015001a 0xb1440483d5111a 0x118400280730092 0x14ac0ea4031802a) (w 0x6c01580308093 0x1e0a015c00b0046 0xc61ea83e70622 0xc40f9825710a9))) (q (q (w 0x9841cb8005041e 0xac3338031801a 0x2c00a80230036 0x1a340eb83c48017) (w 0x2c3148137000a 0x6e00384c88017 0x2f2011c2d30955 0x2c2e3402b800e)) (q (w 0x18c410d8622809f 0x4027861e80a7 0x8e0db8022809f 0x118a02cc2c705d9) (w 0x13b421e8709054e 0x125202dc86b060e 0x16c13f849f1162 0x176108811c80b7))))) (q (q (q (q (w 0x174c2ec805b0b99 0xb2c02c40638b92 0x19e00081a280b3 0x1f42fa83030b69) (w 0x1b6003872280d3 0x382041c2330231 0xcba042c4250fba 0x78a011c1ff0046)) (q (w 0x10414f408986aa 0xf41e8824b02ae 0x179402583050312 0x19140f1835700ce) (w 0xb9431c863f0f6a 0x172400a8059053a 0x6fc0c9403d8002 0x18e40f18357007a))) (q (q (w 0x10c13182610f6a 0x18fc17c864505e6 0x6d400085c9002a 0x36c1b6863c807b) (w 0xf4020c0010c72 0x190c0b582f90f6a 0xf600085c90c7e 0xe841d280030599)) (q (w 0x504186821b0007 0x12e19c81e505ca 0x10fc21080030025 0x1744195826f05a6) (w 0x16140ac81b70096 0x10c36687350a66 0x17740b086ed04c6 0x140eb81e5041e)))) (q (q (q (w 0x17642e985d70672 0x13c01e800b0b9a 0x1aa001c001036a 0x1ed41c080410112) (w 0x18e431f864302d6 0xc000800b0c8a 0x18c2ee400b800a 0x17642e9833903ca)) (q (w 0x1400585c90b9a 0x942001c0010006 0x6dc02f823d034e 0x1b3445d81fb03fa) (w 0x11d4142820f0dda 0xc06980050002 0xf441ab818a8017 0x100c17286f10812))) (q (q (w 0x1acc3dd850c8027 0x6a417f85ab00f6 0x190c03380130c7a 0x40b586390c3e) (w 0x1423d80d30dce 0x201a009c00b0006 0x10241e88357008a 0x96401ec6f105ca)) (q (w 0x2c373847b0083 0x188a005c00301a6 0x107c03c40458816 0x169a025c0d3047a) (w 0x188c44980450622 0xe5c10d404f8002 0x226069809f071e 0x14ac045c1830e95)))))) (q (q (q (q (q (w 0xce404486c30a1e 0x34c0258185009e 0x1b0c1e6404b841e 0x4c005804a8113) (w 0x2e0108003000a 0x4e40586b30d85 0x21a025c00b11f5 0x153c01d8433082a)) (q (w 0x202c0a186f107d2 0x18432282030eda 0xd9c18b8088810f 0xe941a3408d8cce) (w 0x10cc07980710a36 0x16ec2a780e70e62 0x202c0a186f107d2 0x167400e8087011a))) (q (q (w 0x1a0c03c82d304c6 0x11ec373853f0082 0x14069823d036e 0x432286970bf2) (w 0x199c00180610c62 0x2e010804b0016 0x22200ec49b0079 0x197c1b3857900ca)) (q (w 0x1a3201ec68f041e 0xa6c14185a703ae 0xb4c01e40418b6a 0x1040c2814300f2) (w 0x1a4c23d86e7003a 0xc31480d308ea 0x1a3c000863f041e 0x2e01080050016)))) (q (q (q (w 0x18f41748177014d 0xdbc227856b0b1a 0x34c3218397074e 0x103c1a58258803b) (w 0x29c31e802186aa 0x135402e856f00f6 0x190c00e82650a56 0x187c31c864901a6)) (q (w 0x4fc207401d8002 0xd9c0a1804f0622 0x188c335804503ca 0x74069820f0002) (w 0xf60058003000a 0x5c0fd81c50599 0x22ec37684c70d9a 0xf419c81e509e6))) (q (q (w 0x2c001801d041e 0x8200bc377000a 0x1eec0fc401d81a6 0x86053807b0d66) (w 0x5ac321801d0c7a 0xf6000861f0c72 0x1061078057009d 0xf400e803700b6)) (q (w 0x2c0028003002e 0xf6000803f002f 0x100c01fc0770299 0x1ddc07f40458bca) (w 0x1742b78045037e 0x99429584d50952 0x190c041800d072e 0x14005800300ce))))) (q (q (q (q (w 0xf400086390c3e 0x18e4010861e808b 0x1400586430002 0x86001800102d6) (w 0x1be402883c90099 0x95c12683bb07ae 0x34130852f1012 0x1742b7807708c2)) (q (w 0x16340fa852b09aa 0x32405f85e50806 0x18f40228643019e 0x18e40b5803d0042) (w 0x2c00180010c3e 0x8600b806b000a 0x8431a81f700a5 0xe6201ec005002e))) (q (q (w 0x52c0a6843101ce 0x136c374815d00be 0x22ec35386ed0d9a 0x1ac01e820f08ee) (w 0x5c01088d70006 0xe7410d403d800a 0xc46b803d017e 0x14010801700d6)) (q (w 0xf540ba889e807b 0x188c018804104c6 0x8400b800b0002 0xf402d803d000a) (w 0x5e00580050042 0xd9c359831703f1 0xbfc01985bb0286 0x7434186a31186)))) (q (q (q (w 0x199c31880010c8a 0x5c00586dd0043 0xfa018c0050006 0x1b0c024403d822a) (w 0x19141b386b3062e 0x8403586670002 0xc0058017000a 0x39c1f48502807f)) (q (w 0xf429f80ff025e 0x18c400086451186 0x14001801700c2 0xc0c29f403d807e) (w 0xbfc01985bb025e 0xf434186a31186 0x18c40008645007e 0xc00b866700c2))) (q (q (w 0xedc07d403d800a 0x34297880907aa 0x199c000864508c2 0x140188021017e) (w 0x5c001803d0016 0x5c318800107d2 0x7d4395815c801b 0xc633383670afa)) (q (w 0x3434182ff0065 0x230c01883030b76 0x2fc29f859d0d46 0x84035803d019e) (w 0x18c40308667000a 0xc00080170c8a 0xa6c13e400d8016 0x75c0e181430b6a))))))))) (q (q (q (q (q (q (w 0x1a3c107801d0d1a 0x431f80050dbe 0xc005800d0c52 0xa0c309849e8007) (w 0x17cc346803904fe 0x169c152829a802f 0x98413f824310ba 0x75c000863f033e)) (q (w 0x2c00b86290d1a 0x1a3c002820f0c52 0xc000800d0c7e 0x400a806d0007) (w 0x4e418181288017 0xac0008412801b 0x2c0a78241001a 0x11dc20c400b8006))) (q (q (w 0x2c001802b0002 0x2c13180e88017 0x1a2006c0010006 0x49c09c807b02e6) (w 0x904131842f02de 0x98c03e4015829e 0x2c0068001002a 0xc0c1ff40038006)) (q (w 0x53c03e842f0482 0x3608680028017 0xa00ac1170005 0x40400140178226) (w 0x860878002803b 0xa015c2770005 0xa64001403184f6 0xe611880028067)))) (q (q (q (w 0xa01ec1df0005 0x1194001403f852e 0x11628880028083 0xa024c47f0005) (w 0x8fc001404b8b4a 0x13e1118002809b 0xa028c3270005 0x61c00140538e82)) (q (w 0x16e1c8800280af 0xa02ec2a10005 0x8840014047808e 0x1a6140800280cf) (w 0xa035c1950005 0x154001406d8476 0x1c6123800280ab 0xa03bc0f10005))) (q (q (w 0x204001407b8746 0xa6014800280fb 0xa040c2250005 0xa4c001408382f6) (w 0x2260e48002810f 0xa046c71b0005 0xd2400140198032 0x2461148002811f)) (q (w 0xa049c1330005 0x2dc00140958516 0x9e01380028133 0x5ba001c0110005) (w 0x1cd4011400b8016 0xb3427484230d9a 0x13a008c20f0a7a 0x1792011c0cd0582))))) (q (q (q (q (w 0xe5c03e80030ea2 0x14ac40182650c7a 0x13e00086430a1e 0xb6c3a881d10955) (w 0x15c2f2809d837e 0x12e409d80e700d6 0xbcc22e8001009e 0x18e43da863f02d6)) (q (w 0xce4008404f8002 0x1ae1b180968023 0xc02c82e50bea 0x27e02981af10ba) (w 0xe3404d8337039d 0x93401e802a8137 0xfbc1a58395034a 0x215c18c82d30136))) (q (q (w 0x14c0d7885d013e 0x98428780110d1a 0x83c01181b50086 0x83c361800500e6) (w 0xfc012402b800a 0xb942f5809701da 0x3d201ec00300b2 0x1d442f5805701ce)) (q (w 0x9401985ae80a7 0xd7c1fb83d507b6 0xf432e8053072e 0x83c36180230a56) (w 0x140da804304c2 0xf603e803c8047 0x6241ed87b9003d 0xfc02e809b0b5e)))) (q (q (q (w 0x17ac42a80570076 0x197c000875104ae 0x7b4007401f8cba 0xd4077882f004a) (w 0xd2c19983d50bd6 0xd7c1f783fb07ee 0x98c000801f072e 0x984021803d0cbe)) (q (w 0x107c1ca400f836a 0x7e066804500d2 0x1e4400f8853001d 0xac32f802300be) (w 0x19ba007c005009e 0xcd403984790022 0x3e002804f001e 0x1cc23a80110d25))) (q (q (w 0x14027800f094a 0xb94035802e801f 0x6bc456800300b2 0xd8c1af4003812a) (w 0xb4c2dd809b07c2 0x143c28e80b30f3e 0x8e34186a30cce 0x39c24981eb0061)) (q (w 0x12e42dd813b07c2 0xc3418023111e 0x1a8c333801f0086 0x98404a81af115a) (w 0x141fa82dd036a 0x3c47d800f0d1e 0x124c01f87c28007 0x1edc1ea843d04ae)))))) (q (q (q (q (q (w 0x172429585491056 0x1724002889d0002 0x177413085d90002 0x17342e982eb03ca) (w 0xc2ec80010b92 0x2232001c01b000a 0x24c02d400f87b6 0xc00a807d0612)) (q (w 0x9616d80788047 0x16c2015c01f100e 0x18ec336866f001e 0x8c015865b0cee) (w 0x14130806d0e6e 0x5e4044400f8006 0x42007c003001e 0x18ec337857500ca))) (q (q (w 0x201a008c65b0cee 0x1b4008801f013a 0x3c001800504c2 0x83c030400f88f2) (w 0x3a008c6c30026 0x4e142800f8036 0x14ac34983390115 0x4423a84a50a1e)) (q (w 0x1425180d30de2 0x23ec009800f0006 0x840124011801e 0x4a425180cf002a) (w 0xc00880170042 0x62001c01b001e 0x52422087050016 0x4001400b829e)))) (q (q (q (w 0x174c21c821a8007 0x2bc0738076801f 0x15400286710276 0x15400280730006) (w 0x5ac05a40118006 0x4e31f86390b1a 0xb4c1cb84710c79 0x1419283fb1006)) (q (w 0xf5404040198006 0xc03180048037 0x1cc0b58018803f 0x142c0018055000a) (w 0x442578521096a 0x64009863a8033 0x3a4002863f0c86 0x1c41c3848a8027))) (q (q (w 0x1241eb8461011e 0x8e001803904f2 0x3ea012c003004d 0x12423082610036) (w 0x1d401286dd00aa 0x12bc27485210026 0x4e07480030022 0x1400f800f0bb1)) (q (w 0x1724074800300aa 0x1bc008400f8026 0x5401b81f28023 0x34c043807701da) (w 0x232009c003001e 0x14442580850df2 0xe4024846107ae 0x4c00780158006))))) (q (q (q (q (w 0x6ec455821c8027 0x34c04380410012 0x192445b80390106 0x26001800f0026) (w 0x872009c0230029 0x10401088ab038e 0x3c04180d30096 0x1b7a00ac0030072)) (q (w 0x5421b86dd0436 0x2400780050026 0x2a004c00300aa 0x3c004816f003a) (w 0x30c0cb40098002 0x22005c0090172 0x6431d400f84c6 0x18fc324864308ee))) (q (q (w 0x9436e4013801e 0x4600780130022 0x17742ec82eb03c9 0x17242e9800f000a) (w 0x54402640058022 0x57c01983e70712 0x36002807f001a 0x2c03d80290059)) (q (w 0x11c033835d1156 0x240198099001a 0x24401c815f000e 0x16001800500fe) (w 0x5c01081bf0251 0x2fc020807704c6 0x40048003000a 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h59 h91 h92 h95 h97 h112 h115 h119 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2568098 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1155 u31 31) u55 55),(R (R Z2539 u97 97) u117 117),Z4013⟩,⟨(R (R Z352 u87 87) u103 103),Z1501,(R (R Z3097 u28 28) u64 64),(R Z4128 u117 117)⟩,⟨Z647,Z1867,Z3647,Z647⟩,⟨Z811,(R u59 Z2186 59),Z3916,Z811⟩⟩,⟨⟨(R u65 Z125 65),Z1235,(R (R u115 Z2644 115) u123 123),Z4051⟩,⟨(R u65 Z452 65),(R u126 Z1542 126),Z3325,Z4150⟩,⟨Z668,(R u98 Z1944 98),Z3758,Z668⟩,⟨(R u18 (R Z900 u2 2) 18),Z2236,Z3938,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),Z2757,Z4072⟩,⟨Z545,(R u34 Z1720 34),Z3498,Z545⟩,⟨Z752,Z2028,Z3826,Z752⟩,⟨Z970,(R (R Z2297 u47 47) u61 61),Z3961,Z970⟩⟩,⟨⟨Z308,(R u92 (R u91 Z1429 91) 92),(R (R Z2960 u123 123) u125 125),(R Z4106 u103 103)⟩,⟨(R u92 Z610 92),(R u34 Z1802 34),Z3595,(R u92 Z610 92)⟩,⟨Z786,(R Z2115 u97 97),Z3881,Z786⟩,⟨(R (R Z1072 u87 87) u117 117),Z2362,(R Z3982 u87 87),(R (R Z1072 u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1187,(R u98 (R u82 Z2577 82) 98),(R Z4020 u87 87)⟩,⟨Z403,Z1527,(R u92 Z3117 92),(R Z4133 u112 112)⟩,⟨Z652,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3682,Z652⟩,⟨(R Z826 u112 112),Z2205,(R Z3922 u87 87),(R Z826 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1262 91),(R u115 Z2681 115),(R Z4056 u112 112)⟩,⟨Z497,Z1606,Z3339,(R Z4162 u120 120)⟩,⟨Z701,Z1955,Z3763,Z701⟩,⟨(R u82 Z906 82),Z2252,Z3945,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R (R Z2880 u55 55) u64 64),Z4077⟩,⟨(R u91 Z550 91),(R u98 Z1737 98),Z3524,(R u91 Z550 91)⟩,⟨(R (R Z774 u95 95) u111 111),Z2083,Z3832,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z999 82),Z2307,Z3966,(R u82 Z999 82)⟩⟩,⟨⟨Z315,(R u92 Z1446 92),(R u126 Z2992 126),(R Z4111 u103 103)⟩,⟨Z621,(R u98 Z1828 98),Z3614,Z621⟩,⟨Z791,(R u98 Z2145 98),Z3899,Z791⟩,⟨(R u82 Z1108 82),(R u126 Z2374 126),(R Z3993 u103 103),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1192,(R u119 (R u115 Z2621 115) 119),(R (R Z4025 u87 87) u112 112)⟩,⟨(R u1 Z423 1),Z1532,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R Z4138 u112 112)⟩,⟨Z657,(R u34 Z1911 34),Z3703,Z657⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2220 u123 123),(R Z3928 u103 103),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z184,(R u91 Z1274 91),Z2710,(R Z4061 u120 120)⟩,⟨Z513,(R (R (R Z1631 u28 28) u31 31) u64 64),Z3462,Z513⟩,⟨Z721,(R (R Z1984 u47 47) u55 55),Z3794,Z721⟩,⟨(R u82 Z912 82),Z2259,Z3950,(R u82 Z912 82)⟩⟩,⟨⟨Z276,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u59 Z2926 59),(R Z4085 u112 112)⟩,⟨Z556,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3540,Z556⟩,⟨Z778,Z2094,Z3855,Z778⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z2326 u111 111) u125 125),Z3971,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z319,(R (R Z1471 u31 31) u61 61),(R u126 Z3004 126),Z4116⟩,⟨Z631,(R u98 Z1839 98),Z3632,Z631⟩,⟨Z795,(R u98 Z2154 98),Z3904,Z795⟩,⟨(R u82 Z1119 82),Z2448,Z3998,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1222,(R u119 (R u115 Z2632 115) 119),(R (R Z4030 u87 87) u120 120)⟩,⟨(R u65 Z446 65),(R u126 Z1536 126),Z3317,(R Z4146 u120 120)⟩,⟨Z663,(R u98 Z1937 98),Z3738,Z663⟩,⟨(R u82 (R u65 Z864 65) 82),Z2229,Z3933,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1293 18),(R (R Z2724 u55 55) u61 61),(R Z4067 u103 103)⟩,⟨(R u91 Z541 91),(R u34 (R u1 Z1663 1) 34),Z3467,(R u91 Z541 91)⟩,⟨(R (R Z747 u31 31) u47 47),Z2019,Z3808,(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z941 u27 27) u51 51),(R Z2271 u112 112),(R Z3956 u117 117),(R (R Z941 u27 27) u51 51)⟩⟩,⟨⟨Z287,(R u92 (R u91 Z1425 91) 92),Z2946,Z4099⟩,⟨Z565,Z1781,Z3560,Z565⟩,⟨Z782,Z2106,Z3861,Z782⟩,⟨Z1043,Z2331,(R Z3977 u120 120),Z1043⟩⟩,⟨⟨Z331,(R (R Z1496 u95 95) u125 125),(R u63 (R u59 Z3030 59) 63),Z4121⟩,⟨Z637,Z1852,Z3639,Z637⟩,⟨Z805,(R u59 Z2173 59),(R Z3909 u112 112),Z805⟩,⟨Z1132,(R (R Z2459 u47 47) u64 64),(R Z4009 u120 120),Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1182,(R u34 (R u18 Z2551 18) 34),Z4014⟩,⟨Z400,Z1503,Z3111,(R Z4129 u120 120)⟩,⟨Z648,Z1868,Z3649,Z648⟩,⟨Z814,(R u59 Z2190 59),Z3918,Z814⟩⟩,⟨⟨(R u65 Z126 65),Z1242,Z2647,(R Z4053 u103 103)⟩,⟨Z455,(R u126 Z1545 126),Z3327,(R (R Z4158 u117 117) u120 120)⟩,⟨Z669,(R u98 Z1948 98),Z3759,Z669⟩,⟨(R u82 Z901 82),Z2240,Z3940,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u92 (R u82 Z1325 82) 92),(R Z2778 u62 62),(R Z4074 u117 117)⟩,⟨(R u91 Z546 91),(R u34 (R Z1729 u2 2) 34),Z3500,(R u91 Z546 91)⟩,⟨(R Z771 u95 95),Z2031,Z3829,(R Z771 u95 95)⟩,⟨(R u18 Z971 18),(R (R Z2299 u47 47) u61 61),Z3962,(R u18 Z971 18)⟩⟩,⟨⟨Z309,(R u92 (R u91 Z1430 91) 92),(R (R Z2961 u123 123) u125 125),(R Z4107 u103 103)⟩,⟨(R u92 Z611 92),(R u34 Z1813 34),Z3596,(R u92 Z611 92)⟩,⟨Z787,Z2117,Z3895,Z787⟩,⟨(R u18 Z1087 18),(R u126 Z2363 126),Z3986,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1189,(R u98 (R u82 Z2583 82) 98),(R (R Z4022 u87 87) u103 103)⟩,⟨Z404,Z1528,(R (R Z3118 u123 123) u128 128),(R Z4134 u112 112)⟩,⟨Z653,(R (R (R Z1904 u97 97) u103 103) u117 117),Z3684,Z653⟩,⟨(R Z829 u112 112),Z2211,Z3924,(R Z829 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1265 91),(R u115 Z2682 115),Z4057⟩,⟨Z498,(R (R (R Z1628 u28 28) u31 31) u64 64),Z3382,(R Z4163 u120 120)⟩,⟨Z718,(R (R Z1979 u47 47) u55 55),Z3764,Z718⟩,⟨(R u82 Z907 82),Z2253,Z3946,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 (R u91 Z1369 91) 92),(R (R Z2883 u55 55) u64 64),(R Z4079 u103 103)⟩,⟨Z551,(R u98 Z1739 98),Z3525,Z551⟩,⟨(R (R Z775 u95 95) u111 111),Z2088,Z3841,(R (R Z775 u95 95) u111 111)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2309,Z3967,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨Z316,Z1447,(R u126 Z2997 126),(R Z4112 u103 103)⟩,⟨Z622,(R u98 Z1829 98),Z3617,Z622⟩,⟨Z792,(R u98 Z2148 98),(R Z3900 u87 87),Z792⟩,⟨(R u82 Z1109 82),(R u126 Z2375 126),(R Z3994 u103 103),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1197,(R u115 Z2623 115),(R Z4026 u87 87)⟩,⟨(R u1 Z424 1),(R u126 Z1533 126),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R Z4139 u112 112)⟩,⟨Z658,(R u34 Z1922 34),Z3706,Z658⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2221 u111 111) u123 123),Z3929,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z185,(R u91 Z1277 91),Z2719,Z4062⟩,⟨Z517,(R u92 Z1644 92),Z3463,Z517⟩,⟨Z722,Z2011,Z3801,Z722⟩,⟨(R u82 Z914 82),Z2265,Z3951,(R u82 Z914 82)⟩⟩,⟨⟨Z277,(R u92 (R u91 Z1421 91) 92),(R u59 Z2927 59),(R Z4093 u117 117)⟩,⟨(R u91 Z557 91),Z1746,Z3542,(R u91 Z557 91)⟩,⟨Z779,Z2096,Z3856,Z779⟩,⟨(R u82 Z1012 82),(R (R Z2328 u111 111) u125 125),(R Z3972 u112 112),(R u82 Z1012 82)⟩⟩,⟨⟨Z320,(R (R Z1473 u31 31) u61 61),Z3015,Z4117⟩,⟨Z632,(R u98 Z1840 98),Z3633,Z632⟩,⟨Z796,(R u98 Z2157 98),(R Z3906 u103 103),Z796⟩,⟨(R u82 Z1120 82),(R (R Z2456 u47 47) u64 64),(R Z3999 u112 112),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1225,(R u119 (R u115 Z2633 115) 119),(R Z4031 u87 87)⟩,⟨(R u65 Z447 65),(R u126 Z1539 126),Z3318,Z4147⟩,⟨Z664,(R u98 Z1938 98),Z3739,Z664⟩,⟨(R u82 (R u65 Z866 65) 82),Z2230,(R Z3935 u117 117),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1305 18),(R (R Z2726 u55 55) u61 61),Z4068⟩,⟨Z542,(R u34 (R u1 Z1666 1) 34),Z3488,Z542⟩,⟨(R (R Z748 u31 31) u47 47),Z2020,Z3809,(R (R Z748 u31 31) u47 47)⟩,⟨(R u91 Z951 91),(R Z2275 u112 112),(R Z3957 u120 120),(R u91 Z951 91)⟩⟩,⟨⟨Z288,(R u92 (R u91 Z1426 91) 92),Z2948,(R Z4103 u103 103)⟩,⟨(R Z588 u28 28),(R u115 Z1792 115),Z3589,(R Z588 u28 28)⟩,⟨Z783,Z2109,Z3866,Z783⟩,⟨Z1044,Z2333,Z3978,Z1044⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z1497 u95 95) u125 125),(R u59 (R (R Z3042 u27 27) u51 51) 59),Z4122⟩,⟨Z638,Z1854,Z3641,Z638⟩,⟨Z806,(R u59 Z2178 59),(R Z3913 u117 117),Z806⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2460 u47 47) u64 64),(R Z4010 u120 120),(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1184,(R u34 (R u18 Z2557 18) 34),(R Z4018 u87 87)⟩,⟨Z401,Z1506,(R u92 Z3112 92),Z4130⟩,⟨Z650,Z1887,Z3651,Z650⟩,⟨Z817,Z2198,Z3919,Z817⟩⟩,⟨⟨(R u65 Z127 65),Z1254,Z2664,Z4054⟩,⟨Z486,(R u126 Z1546 126),Z3335,(R Z4159 u117 117)⟩,⟨Z670,(R u98 Z1949 98),Z3761,Z670⟩,⟨(R u82 Z902 82),Z2241,Z3942,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u92 (R u82 Z1328 82) 92),(R u126 Z2799 126),(R Z4075 u120 120)⟩,⟨Z547,(R u98 Z1735 98),Z3505,Z547⟩,⟨(R Z772 u111 111),Z2064,Z3830,(R Z772 u111 111)⟩,⟨(R u18 Z974 18),(R (R Z2300 u47 47) u61 61),(R Z3963 u87 87),(R u18 Z974 18)⟩⟩,⟨⟨Z310,(R u92 Z1432 92),(R (R Z2964 u123 123) u125 125),(R (R Z4109 u103 103) u117 117)⟩,⟨Z613,(R u98 Z1826 98),Z3604,Z613⟩,⟨Z789,(R u34 Z2128 34),Z3896,Z789⟩,⟨(R u82 Z1103 82),Z2364,Z3988,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1190,(R u98 (R u82 Z2586 82) 98),(R Z4023 u87 87)⟩,⟨Z405,Z1529,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R (R Z4136 u112 112) u117 117)⟩,⟨Z654,Z1905,Z3686,Z654⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2217 u111 111) u123 123),Z3925,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z139,Z1267,(R Z2699 u120 120),Z4058⟩,⟨(R Z509 u66 66),(R (R (R Z1629 u28 28) u31 31) u64 64),Z3434,Z4165⟩,⟨Z719,(R (R Z1982 u47 47) u55 55),Z3773,Z719⟩,⟨(R u82 Z909 82),Z2257,Z3947,(R u82 Z909 82)⟩⟩,⟨⟨Z244,(R u92 (R u91 Z1370 91) 92),(R (R Z2884 u55 55) u64 64),Z4081⟩,⟨(R u91 Z554 91),(R u98 Z1740 98),Z3536,(R u91 Z554 91)⟩,⟨(R (R Z776 u95 95) u111 111),Z2091,Z3850,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1008 82),(R (R Z2323 u111 111) u125 125),(R Z3969 u103 103),(R u82 Z1008 82)⟩⟩,⟨⟨Z317,Z1455,(R u126 Z2998 126),Z4114⟩,⟨Z628,(R u98 Z1836 98),Z3618,Z628⟩,⟨Z793,(R u98 Z2151 98),Z3902,Z793⟩,⟨(R u82 Z1113 82),(R Z2377 u112 112),Z3995,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1200,(R u119 (R u115 Z2626 115) 119),(R Z4027 u87 87)⟩,⟨(R u65 Z437 65),Z1534,(R u126 (R Z3228 u125 125) 126),(R Z4144 u117 117)⟩,⟨Z659,(R u98 Z1932 98),Z3733,Z659⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2222 u111 111) u123 123),Z3930,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1280,(R (R Z2721 u55 55) u61 61),Z4063⟩,⟨Z519,(R u92 Z1649 92),Z3464,Z519⟩,⟨Z723,Z2013,Z3803,Z723⟩,⟨(R u82 (R Z916 u66 66) 82),Z2269,(R Z3952 u112 112),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z281,(R u92 (R u91 Z1423 91) 92),(R u59 Z2928 59),(R Z4095 u120 120)⟩,⟨(R u91 Z558 91),(R Z1770 u51 51),Z3543,(R u91 Z558 91)⟩,⟨Z780,Z2102,Z3857,Z780⟩,⟨Z1023,Z2329,Z3974,Z1023⟩⟩,⟨⟨Z323,Z1478,(R u63 (R u59 Z3019 59) 63),(R Z4119 u117 117)⟩,⟨Z633,(R u98 Z1841 98),Z3635,Z633⟩,⟨Z797,(R u98 Z2160 98),Z3907,Z797⟩,⟨(R u82 Z1121 82),(R Z2457 u47 47),(R Z4000 u112 112),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1230 u87 87) u120 120),(R u115 Z2636 115),(R Z4032 u87 87)⟩,⟨(R u65 Z449 65),Z1540,Z3319,Z4148⟩,⟨Z666,(R u98 Z1942 98),Z3741,Z666⟩,⟨(R u18 Z887 18),Z2233,(R Z3936 u120 120),(R u18 Z887 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u92 (R u82 Z1316 82) 92),Z2753,Z4069⟩,⟨Z543,(R u34 (R u1 Z1668 1) 34),Z3489,Z543⟩,⟨(R (R Z749 u31 31) u47 47),Z2021,Z3813,(R (R Z749 u31 31) u47 47)⟩,⟨(R u115 (R u91 Z952 91) 115),Z2276,Z3958,(R u115 (R u91 Z952 91) 115)⟩⟩,⟨⟨Z289,(R u92 (R u91 Z1427 91) 92),Z2958,(R Z4104 u103 103)⟩,⟨Z606,Z1799,Z3591,Z606⟩,⟨Z784,(R Z2112 u97 97),Z3868,Z784⟩,⟨Z1048,Z2344,Z3979,Z1048⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R (R Z1499 u95 95) u125 125),Z3071,(R Z4124 u112 112)⟩,⟨Z645,Z1855,Z3642,Z645⟩,⟨Z808,(R u59 Z2180 59),(R Z3914 u120 120),Z808⟩,⟨(R (R Z1153 u31 31) u55 55),Z2488,Z4011,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1186,(R u34 (R u18 Z2560 18) 34),(R Z4019 u87 87)⟩,⟨Z402,(R Z1525 u62 62),(R u92 Z3113 92),Z4131⟩,⟨Z651,(R (R (R Z1899 u97 97) u103 103) u117 117),Z3680,Z651⟩,⟨(R Z825 u112 112),Z2200,Z3921,(R Z825 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1259 u27 27),(R Z2671 u51 51),Z4055⟩,⟨Z489,Z1547,Z3337,(R Z4160 u117 117)⟩,⟨Z671,(R u98 Z1950 98),Z3762,Z671⟩,⟨(R u82 Z903 82),Z2242,(R Z3943 u87 87),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R u82 Z1329 82) 92),(R (R Z2802 u117 117) u120 120),Z4076⟩,⟨(R u91 Z548 91),(R u98 Z1736 98),Z3506,(R u91 Z548 91)⟩,⟨(R (R Z773 u95 95) u111 111),Z2070,Z3831,(R (R Z773 u95 95) u111 111)⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R Z2302 u47 47) u61 61),Z3965,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨Z314,(R u92 Z1437 92),Z2965,(R (R Z4110 u103 103) u120 120)⟩,⟨Z618,(R u98 Z1827 98),Z3613,Z618⟩,⟨Z790,(R u34 Z2135 34),Z3897,Z790⟩,⟨(R u82 Z1107 82),(R u126 Z2365 126),Z3991,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1191,(R u98 (R u82 Z2587 82) 98),(R Z4024 u87 87)⟩,⟨(R u1 Z420 1),(R u126 Z1530 126),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R (R Z4137 u112 112) u120 120)⟩,⟨Z656,(R u34 Z1910 34),Z3688,Z656⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2219 u111 111) u123 123),Z3926,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z172,(R u91 Z1273 91),Z2706,(R Z4060 u117 117)⟩,⟨Z512,(R (R Z1630 u31 31) u64 64),Z3460,Z512⟩,⟨Z720,(R (R Z1983 u47 47) u55 55),Z3793,Z720⟩,⟨(R u82 Z910 82),Z2258,(R Z3949 u103 103),(R u82 Z910 82)⟩⟩,⟨⟨Z275,(R u92 (R u91 Z1375 91) 92),Z2912,Z4083⟩,⟨(R u91 Z555 91),(R u98 Z1742 98),Z3538,(R u91 Z555 91)⟩,⟨Z777,Z2093,Z3854,Z777⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R Z2325 u111 111) u125 125),Z3970,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨Z318,(R (R Z1469 u31 31) u61 61),(R u126 Z3003 126),(R Z4115 u112 112)⟩,⟨Z630,(R u98 Z1838 98),Z3619,Z630⟩,⟨Z794,(R u98 Z2152 98),Z3903,Z794⟩,⟨(R u82 Z1115 82),Z2446,Z3996,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1202,(R u119 (R u115 Z2627 115) 119),(R (R Z4029 u87 87) u117 117)⟩,⟨(R u65 Z443 65),(R u126 Z1535 126),(R (R u126 Z3229 126) u128 128),(R Z4145 u120 120)⟩,⟨Z660,(R u98 Z1936 98),Z3735,Z660⟩,⟨(R u82 (R u65 Z862 65) 82),Z2223,(R Z3931 u112 112),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z194,Z1286,(R (R Z2722 u55 55) u61 61),Z4065⟩,⟨Z539,(R (R Z1656 u95 95) u128 128),Z3465,Z539⟩,⟨Z724,Z2016,Z3806,Z724⟩,⟨Z917,(R Z2270 u112 112),Z3954,Z917⟩⟩,⟨⟨Z282,(R u92 (R u91 Z1424 91) 92),(R Z2937 u61 61),Z4097⟩,⟨Z560,(R u115 Z1780 115),Z3553,Z560⟩,⟨Z781,Z2103,Z3860,Z781⟩,⟨Z1038,Z2330,(R Z3976 u117 117),Z1038⟩⟩,⟨⟨Z328,(R (R Z1495 u95 95) u125 125),(R u63 (R u59 Z3024 59) 63),(R Z4120 u120 120)⟩,⟨Z634,Z1850,Z3637,Z634⟩,⟨Z804,Z2170,Z3908,Z804⟩,⟨Z1126,(R (R Z2458 u47 47) u64 64),(R Z4008 u117 117),Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1231 u87 87) u120 120),(R u119 (R u115 Z2639 115) 119),Z4050⟩,⟨(R u65 Z450 65),(R u126 Z1541 126),Z3323,Z4149⟩,⟨Z667,(R u98 Z1943 98),Z3756,Z667⟩,⟨(R u18 Z891 18),Z2235,Z3937,(R u18 Z891 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),Z2756,(R Z4070 u112 112)⟩,⟨(R u91 Z544 91),(R u34 (R u1 Z1669 1) 34),Z3495,(R u91 Z544 91)⟩,⟨Z751,Z2025,Z3823,Z751⟩,⟨(R u115 (R u91 Z963 91) 115),Z2285,Z3959,(R u115 (R u91 Z963 91) 115)⟩⟩,⟨⟨Z300,(R u92 (R u91 Z1428 91) 92),(R (R Z2959 u123 123) u125 125),(R (R Z4105 u103 103) u112 112)⟩,⟨(R u92 Z607 92),(R u34 Z1801 34),Z3594,(R u92 Z607 92)⟩,⟨Z785,(R Z2114 u97 97),Z3875,Z785⟩,⟨Z1057,(R u126 Z2361 126),(R Z3981 u87 87),Z1057⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z1500,(R u59 Z3079 59),Z4126⟩,⟨Z646,Z1866,Z3644,Z646⟩,⟨Z809,(R u59 Z2184 59),Z3915,Z809⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2512 u51 51),Z4012,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
