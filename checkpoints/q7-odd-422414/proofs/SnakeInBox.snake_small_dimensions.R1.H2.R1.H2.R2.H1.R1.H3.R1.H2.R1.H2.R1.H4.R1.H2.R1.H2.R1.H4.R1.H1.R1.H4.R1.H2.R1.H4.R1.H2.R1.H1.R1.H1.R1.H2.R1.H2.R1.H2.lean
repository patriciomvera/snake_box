import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2048901 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1548349) (lf 3293443) (lf 141838208024582)) (node (lf 188423) (lf 14027432139) (lf 3539315) (lf 188423)) (node (lf 15637749897) (lf 6241853473) (lf 15637749897) (lf 15637749897)) (node (lf 11289668611578937106450) (lf 876591) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 7305658333200028598407) (lf 106115557138589) (lf 3309861) (lf 7305658333200028598407)) (node (lf 85837127663781805736280084) (lf 12396716465226405969936) (lf 126453501706256) (lf 85837127663781805736280084)) (node (lf 7315365933) (lf 127558852821158) (lf 7315365933) (lf 7315365933)) (node (lf 7852171315) (lf 1666395641519816786) (lf 7852171315) (lf 7852171315))) (node (node (lf 1171471) (lf 106115490054304) (lf 3522881) (lf 1171471)) (node (lf 270365) (lf 7852466261) (lf 126454307012636) (lf 270365)) (node (lf 3154436111) (lf 1117024664621220008) (lf 3154436111) (lf 3154436111)) (node (lf 1396146124410372118) (lf 136905641320629) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 7674638256168252833928) (lf 14564270279) (lf 3539291) (lf 7674638256168252833928)) (node (lf 100616656707719) (lf 729161) (lf 128658296356966) (lf 100616656707719)) (node (lf 132503030849705) (lf 139104396091627) (lf 132503030849705) (lf 132503030849705)) (node (lf 136901614297257) (lf 136905574121656) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 9799024774) (lf 68723570860061) (lf 3514795) (lf 9799024774)) (node (lf 12215050374) (lf 15906513101) (lf 3408249) (lf 12215050374)) (node (lf 102815948431499) (lf 193519952724000) (lf 102815948431499) (lf 102815948431499)) (node (lf 100617462112403) (lf 7584161873) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 5033287691) (lf 139101174472861) (lf 3424567) (lf 5033287691)) (node (lf 121508719763613) (lf 14027399313) (lf 1425454) (lf 121508719763613)) (node (lf 11611234445) (lf 127008761233574) (lf 11611234445) (lf 11611234445)) (node (lf 12685058227) (lf 134706483585203) (lf 12685058227) (lf 12685058227))) (node (node (lf 96216999387271) (lf 178126521466952) (lf 3211591) (lf 96216999387271)) (node (lf 106113677893777) (lf 14295916693) (lf 138548935098396) (lf 106113677893777)) (node (lf 96768768688270) (lf 59930564976683) (lf 96768768688270) (lf 96768768688270)) (node (lf 101167352135846) (lf 139104933028021) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 3422773267) (lf 15638143177) (lf 3440993) (lf 3422773267)) (node (lf 127005338427527) (lf 190221686292506) (lf 131957099724906) (lf 127005338427527)) (node (lf 106114751766673) (lf 139104127639725) (lf 106114751766673) (lf 106114751766673)) (node (lf 1116994424628740264) (lf 1711436585663037532) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 11208302727) (lf 106115557187757) (lf 3522845) (lf 11208302727)) (node (lf 3959660571) (lf 1712327) (lf 3219847) (lf 3959660571)) (node (lf 129204361715851) (lf 16242229475) (lf 129204361715851) (lf 129204361715851)) (node (lf 133603213631667) (lf 132507057856721) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 10403045515) (lf 9298010295745849426076) (lf 3391803) (lf 10403045515)) (node (lf 8117414157133615939732) (lf 1080978823225868432) (lf 1884262) (lf 8117414157133615939732)) (node (lf 12684992653) (lf 132506789404841) (lf 12684992653) (lf 12684992653)) (node (lf 16443187381) (lf 1099011914909499570) (lf 16443187381) (lf 16443187381))) (node (node (lf 11745222791) (lf 14228750536) (lf 3359063) (lf 11745222791)) (node (lf 160532187676712) (lf 14832803989) (lf 138550143057966) (lf 160532187676712)) (node (lf 35737416622125) (lf 130307900137643) (lf 35737416622125) (lf 35737416622125)) (node (lf 1515577) (lf 1135041812513849524) (lf 1515577) (lf 1515577))) (node (node (lf 12013723795) (lf 1486246156249423882) (lf 3539297) (lf 12013723795)) (node (lf 1035927981128999046) (lf 761933) (lf 133057014022256) (lf 1035927981128999046)) (node (lf 132504104607913) (lf 139104127393965) (lf 132504104607913) (lf 132504104607913)) (node (lf 1414163272302936090) (lf 139104597410012) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 13355835527) (lf 139100906021045) (lf 3490079) (lf 13355835527)) (node (lf 102814874558611) (lf 1630351) (lf 3539325) (lf 102814874558611)) (node (lf 1053944578930204810) (lf 6913024071) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1089971177462849682) (lf 132506990739632) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 13624500363) (lf 1441187618644951072) (lf 3375425) (lf 13624500363)) (node (lf 157232310468622) (lf 133604958691475) (lf 2031736) (lf 157232310468622)) (node (lf 3288719403) (lf 136905372803241) (lf 3288719403) (lf 3288719403)) (node (lf 1499191) (lf 13724918087124272185396) (lf 1499191) (lf 1499191))) (node (node (lf 114910844559501) (lf 13490512007) (lf 3359067) (lf 114910844559501)) (node (lf 12081004712) (lf 188022394601494) (lf 126456320278586) (lf 12081004712)) (node (lf 97318524526737) (lf 129758144315562) (lf 97318524526737) (lf 97318524526737)) (node (lf 106115288719541) (lf 1693419987324829752) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 14161436819) (lf 5436448843) (lf 3359091) (lf 14161436819)) (node (lf 15637749927) (lf 8389369885) (lf 15637749927) (lf 15637749927)) (node (lf 8855234388183685070992) (lf 925803) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103366643826858) (lf 1139544861982818492) (lf 103366643826858) (lf 103366643826858))))) (node (node (node (node (lf 1138823) (lf 35738222026797) (lf 3326211) (lf 1138823)) (node (lf 450583) (lf 14832738507) (lf 3309941) (lf 450583)) (node (lf 1400875) (lf 193520221225040) (lf 1400875) (lf 1400875)) (node (lf 11289920813158069854226) (lf 843823) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 109962438189190) (lf 139101174472885) (lf 3162419) (lf 109962438189190)) (node (lf 85837127663781805736280076) (lf 16174948557) (lf 131951059927056) (lf 85837127663781805736280076)) (node (lf 7315234829) (lf 1044962122311188646) (lf 7315234829) (lf 7315234829)) (node (lf 7852204085) (lf 1666395641519685682) (lf 7852204085) (lf 7852204085))) (node (node (lf 3154255887) (lf 106115489988768) (lf 3547567) (lf 3154255887)) (node (lf 270353) (lf 14564368595) (lf 128653330300956) (lf 270353)) (node (lf 97318524510375) (lf 1925227) (lf 97318524510375) (lf 97318524510375)) (node (lf 101717107957927) (lf 139104664576213) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 1543675923) (lf 15638012103) (lf 3318163) (lf 1543675923)) (node (lf 127005875314855) (lf 991321) (lf 131956831289446) (lf 127005875314855)) (node (lf 106114751783057) (lf 132507057873101) (lf 106114751783057) (lf 106114751783057)) (node (lf 136902151184565) (lf 136905573990584) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 1543626759) (lf 68723839311925) (lf 3547567) (lf 1543626759)) (node (lf 1269787) (lf 15906611405) (lf 3424633) (lf 1269787)) (node (lf 129205167038635) (lf 1859683) (lf 129205167038635) (lf 129205167038635)) (node (lf 133602945179827) (lf 7584161841) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 5033385995) (lf 139100905971869) (lf 3506487) (lf 5033385995)) (node (lf 121508719730829) (lf 16174948497) (lf 1490998) (lf 121508719730829)) (node (lf 15906218155) (lf 1908841) (lf 15906218155) (lf 15906218155)) (node (lf 12148170901) (lf 134156727894226) (lf 12148170901) (lf 12148170901))) (node (node (lf 9731956871) (lf 1679561) (lf 3342663) (lf 9731956871)) (node (lf 10805805200) (lf 14832836821) (lf 126455514972206) (lf 10805805200)) (node (lf 96768768655502) (lf 7181459531) (lf 96768768655502) (lf 96768768655502)) (node (lf 101167352135830) (lf 139104664330421) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 10134659219) (lf 14564270217) (lf 3473761) (lf 10134659219)) (node (lf 127005875298439) (lf 190221686226970) (lf 133056611369066) (lf 127005875298439)) (node (lf 132504104607917) (lf 139104396091597) (lf 132504104607917) (lf 132504104607917)) (node (lf 1116998273120764072) (lf 1711436585662906428) (lf 1116998273120764072) (lf 1116998273120764072)))) (node (node (node (lf 13355786375) (lf 106115557187741) (lf 3359007) (lf 13355786375)) (node (lf 221203) (lf 14027382927) (lf 3375485) (lf 221203)) (node (lf 129205167022219) (lf 16242262243) (lf 129205167022219) (lf 129205167022219)) (node (lf 133602945163411) (lf 132507057856689) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 11476787339) (lf 1581121) (lf 3506491) (lf 11476787339)) (node (lf 8117414155484147122316) (lf 1728595) (lf 1917034) (lf 8117414155484147122316)) (node (lf 15906349229) (lf 136904835915977) (lf 15906349229) (lf 15906349229)) (node (lf 16443220149) (lf 133605831098546) (lf 16443220149) (lf 16443220149))) (node (node (lf 44533509398543) (lf 1630279) (lf 3424599) (lf 44533509398543)) (node (lf 1417385) (lf 16443416725) (lf 102266795671606) (lf 1417385)) (node (lf 35737416622121) (lf 129207851638955) (lf 35737416622121) (lf 35737416622121)) (node (lf 66524816023607) (lf 66528305946681) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 14161207443) (lf 15772262603) (lf 3244397) (lf 14161207443)) (node (lf 3825606697) (lf 1024093) (lf 136355548954736) (lf 3825606697)) (node (lf 132503030800529) (lf 1080994218401956012) (lf 132503030800529) (lf 132503030800529)) (node (lf 1414162721943142426) (lf 139104597409980) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 11208417415) (lf 103916399599773) (lf 3522847) (lf 11208417415)) (node (lf 102814874558603) (lf 114362766901390) (lf 3383707) (lf 102814874558603)) (node (lf 1417261) (lf 128108608643239) (lf 1417261) (lf 1417261)) (node (lf 1089973376486105234) (lf 132506990543024) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 95118293082253) (lf 106115557171377) (lf 3408193) (lf 95118293082253)) (node (lf 157232310435854) (lf 14228807826) (lf 2064508) (lf 157232310435854)) (node (lf 26941189316623) (lf 136904835670185) (lf 26941189316623) (lf 26941189316623)) (node (lf 1396146674501828646) (lf 13724936101522781667380) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 114910844690577) (lf 15503777927) (lf 3391835) (lf 114910844690577)) (node (lf 1368103) (lf 188022394503190) (lf 128655343566906) (lf 1368103)) (node (lf 132503030849709) (lf 129207784521898) (lf 132503030849709) (lf 132503030849709)) (node (lf 136901614297269) (lf 136905641238713) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 116558702747794) (lf 7315497035) (lf 3391859) (lf 116558702747794)) (node (lf 12416589993) (lf 139103053717661) (lf 12416589993) (lf 12416589993)) (node (lf 8855301943827363070096) (lf 925799) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 103366643826842) (lf 3162371) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 1204359) (lf 68723839311931) (lf 3449251) (lf 1204359)) (node (lf 10134634630) (lf 15906480331) (lf 3252619) (lf 10134634630)) (node (lf 102816082665643) (lf 193520221224992) (lf 102816082665643) (lf 102816082665643)) (node (lf 11289920815357093109778) (lf 7584194641) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 1138699) (lf 106115557073053) (lf 3309875) (lf 1138699)) (node (lf 121506840682651) (lf 14027432081) (lf 138548129792016) (lf 121506840682651)) (node (lf 11879686315) (lf 1044962122311188646) (lf 11879686315) (lf 11879686315)) (node (lf 7852236853) (lf 1666395090623021106) (lf 7852236853) (lf 7852236853))) (node (node (lf 3154239499) (lf 106115221553312) (lf 3227973) (lf 3154239499)) (node (lf 532513) (lf 14832804051) (lf 131951865233436) (lf 532513)) (node (lf 97318524510351) (lf 7315742795) (lf 97318524510351) (lf 97318524510351)) (node (lf 101717107957911) (lf 139104664576181) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 1812127763) (lf 14564335817) (lf 3375457) (lf 1812127763)) (node (lf 100617059360903) (lf 14564360392) (lf 133056342933606) (lf 100617059360903)) (node (lf 132504104607919) (lf 132507057873069) (lf 132504104607919) (lf 132504104607919)) (node (lf 136902151184553) (lf 136904768684216) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 4764852231) (lf 68723839311901) (lf 3383707) (lf 4764852231)) (node (lf 3959660571) (lf 15906480269) (lf 3449251) (lf 3959660571)) (node (lf 102816082649227) (lf 133606435250403) (lf 102816082649227) (lf 102816082649227)) (node (lf 133603213615283) (lf 7583965233) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 10403029131) (lf 139100905906333) (lf 3522871) (lf 10403029131)) (node (lf 6936696433977169445004) (lf 132505178579089) (lf 1523770) (lf 6936696433977169445004)) (node (lf 12685025453) (lf 136905372803303) (lf 12685025453) (lf 12685025453)) (node (lf 16443154611) (lf 134156727894194) (lf 16443154611) (lf 16443154611))) (node (node (lf 11745239183) (lf 1745097) (lf 3342667) (lf 11745239183)) (node (lf 12886220956) (lf 16443449557) (lf 128654538260526) (lf 12886220956)) (node (lf 96218677297294) (lf 130307900334283) (lf 96218677297294) (lf 96218677297294)) (node (lf 101167352037526) (lf 1135043461982863540) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10403094675) (lf 15638012041) (lf 3490145) (lf 10403094675)) (node (lf 819750800968704134) (lf 1810525) (lf 136355146301546) (lf 819750800968704134)) (node (lf 132503030833297) (lf 139104396091565) (lf 132503030833297) (lf 132503030833297)) (node (lf 1414163272303001642) (lf 1711436585126035516) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 10134610055) (lf 139101174472891) (lf 3408159) (lf 10134610055)) (node (lf 221195) (lf 1712271) (lf 3391869) (lf 221195)) (node (lf 837765199746654346) (lf 1892455) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 133603213598867) (lf 132507057660081) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 11476885643) (lf 1441187618913452064) (lf 3522875) (lf 11476885643)) (node (lf 8117414157133615890572) (lf 696403) (lf 1966192) (lf 8117414157133615890572)) (node (lf 15906218125) (lf 136904835915945) (lf 15906218125) (lf 15906218125)) (node (lf 16443154581) (lf 2007157) (lf 16443154581) (lf 16443154581))) (node (node (lf 97317584773263) (lf 1468229558448218118) (lf 3490135) (lf 97317584773263)) (node (lf 1482921) (lf 5973368855) (lf 105565330604086) (lf 1482921)) (node (lf 62126769446959) (lf 129758144512202) (lf 62126769446959) (lf 62126769446959)) (node (lf 66524816023605) (lf 1693419988130267224) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 12013756563) (lf 15772246155) (lf 3309933) (lf 12013756563)) (node (lf 11879653543) (lf 761885) (lf 138554572243056) (lf 11879653543)) (node (lf 132504104607889) (lf 1135037413930401964) (lf 132504104607889) (lf 132504104607889)) (node (lf 103916399648939) (lf 139104597278908) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 13355901063) (lf 139100906021037) (lf 3178789) (lf 13355901063)) (node (lf 85772310036618) (lf 1712209) (lf 1179664) (lf 85772310036618)) (node (lf 7315234859) (lf 128108608413863) (lf 7315234859) (lf 7315234859)) (node (lf 1482805) (lf 132506722107568) (lf 1482805) (lf 1482805))) (node (node (lf 918828891648401546) (lf 106115557105825) (lf 3440961) (lf 918828891648401546)) (node (lf 1318945) (lf 16242073746) (lf 102265050841116) (lf 1318945)) (node (lf 3288719375) (lf 1080992019110232232) (lf 3288719375) (lf 3288719375)) (node (lf 1396146674501828630) (lf 139104933028083) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 7674638247921714299016) (lf 5436416071) (lf 3440987) (lf 7674638247921714299016)) (node (lf 100617059377319) (lf 1777753) (lf 131953878499386) (lf 100617059377319)) (node (lf 106114751783081) (lf 1941613) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115288719529) (lf 136905641107641) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 1237015) (lf 5167996941) (lf 3424627) (lf 1237015)) (node (lf 15637815465) (lf 139103053652125) (lf 15637815465) (lf 15637815465)) (node (lf 1466419) (lf 925743) (lf 1466419) (lf 1466419)) (node (lf 103366643761306) (lf 3187075) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 1204363) (lf 68723570860077) (lf 3482023) (lf 1204363)) (node (lf 12215050386) (lf 14832771277) (lf 3375481) (lf 12215050386)) (node (lf 129204361732267) (lf 193520221159456) (lf 129204361732267) (lf 129204361732267)) (node (lf 102816619602099) (lf 7584194609) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 1812062219) (lf 139101174472877) (lf 3359031) (lf 1812062219)) (node (lf 121506840682645) (lf 16174948553) (lf 1277980) (lf 121506840682645)) (node (lf 12684992683) (lf 127558852591782) (lf 12684992683) (lf 12684992683)) (node (lf 12416622771) (lf 134706483716275) (lf 12416622771) (lf 12416622771))) (node (node (lf 3154239495) (lf 630857) (lf 3293509) (lf 3154239495)) (node (lf 4362346525) (lf 16443416787) (lf 136349911810076) (lf 4362346525)) (node (lf 96768768688294) (lf 59930565173323) (lf 96768768688294) (lf 96768768688294)) (node (lf 100617327796375) (lf 139104933028053) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 5570224147) (lf 15638077641) (lf 3408225) (lf 5570224147)) (node (lf 127005875364007) (lf 190221686292554) (lf 138553901154406) (lf 127005875364007)) (node (lf 132503030849681) (lf 139104127639757) (lf 132503030849681) (lf 132503030849681)) (node (lf 864792845495992488) (lf 2072701) (lf 864792845495992488) (lf 864792845495992488)))) (node (node (node (lf 4764917767) (lf 106115557187765) (lf 3391773) (lf 4764917767)) (node (lf 237595) (lf 1712331) (lf 3187075) (lf 237595)) (node (lf 129205167055019) (lf 15705358563) (lf 129205167055019) (lf 129205167055019)) (node (lf 102816619585683) (lf 13577312604388730732592) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 13624254603) (lf 7084401006900703232156) (lf 3359035) (lf 13624254603)) (node (lf 8117288054694580748428) (lf 132505178546321) (lf 1572928) (lf 8117288054694580748428)) (node (lf 15906250925) (lf 132506789404873) (lf 15906250925) (lf 15906250925)) (node (lf 12685090997) (lf 134156727763122) (lf 12685090997) (lf 12685090997))) (node (node (lf 11745222795) (lf 1745101) (lf 3244369) (lf 11745222795)) (node (lf 12886220944) (lf 16443482325) (lf 131953073193006) (lf 12886220944)) (node (lf 1450033) (lf 130307900334251) (lf 1450033) (lf 1450033)) (node (lf 100617260679318) (lf 1117027414004367540) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 10403111059) (lf 1663051) (lf 3514795) (lf 10403111059)) (node (lf 1035923583082487942) (lf 761941) (lf 138554169589866) (lf 1035923583082487942)) (node (lf 106114751733905) (lf 132507057627309) (lf 106114751733905) (lf 106114751733905)) (node (lf 1414163272303001626) (lf 139104664527069) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 11208351879) (lf 103916399665309) (lf 3440927) (lf 11208351879)) (node (lf 483355) (lf 1663119) (lf 3416479) (lf 483355)) (node (lf 1053937981860438154) (lf 57731273482311) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 837769598330101906) (lf 132506990739664) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 13624369291) (lf 1441187618913386528) (lf 3350935) (lf 13624369291)) (node (lf 157232310468630) (lf 942163) (lf 1982578) (lf 157232310468630)) (node (lf 1433647) (lf 136905372803273) (lf 1433647) (lf 1433647)) (node (lf 9002857885867424759956) (lf 68727597867123) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 114909770817679) (lf 15503794375) (lf 3539287) (lf 114909770817679)) (node (lf 1482925) (lf 188022394601542) (lf 131953610063926) (lf 1482925)) (node (lf 106114751783085) (lf 129758144512170) (lf 106114751783085) (lf 106114751783085)) (node (lf 66524816023593) (lf 1693419988130136120) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 14161240211) (lf 128656552321162) (lf 3457393) (lf 14161240211)) (node (lf 12416524455) (lf 8389369885) (lf 12416524455) (lf 12416524455)) (node (lf 7084346957107568115856) (lf 1135039063399170220) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 102816351084699) (lf 139104060407996) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 13356032135) (lf 139100906021021) (lf 3227941) (lf 13356032135)) (node (lf 102264984453258) (lf 7583965201) (lf 105562780467216) (lf 102264984453258)) (node (lf 7315267629) (lf 127558852821190) (lf 7315267629) (lf 7315267629)) (node (lf 3825639475) (lf 1990771) (lf 3825639475) (lf 3825639475))) (node (node (lf 918828892453707914) (lf 106115490054320) (lf 3506497) (lf 918828892453707914)) (node (lf 4362346525) (lf 6241820755) (lf 105563585773596) (lf 4362346525)) (node (lf 3154468879) (lf 1117020816129196200) (lf 3154468879) (lf 3154468879)) (node (lf 1396146674501730326) (lf 136905641320661) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 7674638256168252850312) (lf 7047028807) (lf 3490139) (lf 7674638256168252850312)) (node (lf 127005338443943) (lf 729173) (lf 131954281152576) (lf 127005338443943)) (node (lf 97318524493969) (lf 13429734148749316948012) (lf 97318524493969) (lf 97318524493969)) (node (lf 136902151184567) (lf 136905574121688) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 188435) (lf 7315496973) (lf 3506547) (lf 188435)) (node (lf 15637881001) (lf 121510263619740) (lf 15637881001) (lf 15637881001)) (node (lf 63225878470707) (lf 876647) (lf 63225878470707) (lf 63225878470707)) (node (lf 102816283967642) (lf 3195139) (lf 102816283967642) (lf 102816283967642))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132a27bc26504a1 0x133a265c4e306fa 0x132e265837b0706 0x10e427cc49b0825) (w 0x13f604b80b689f7 0x122a220c40b0881 0x10f621e84ff891a 0x11a2280c30d063d)) (q (w 0x122e2458503891a 0xc22282c3d70612 0x13e42324507818a 0x142e24d84868a13) (w 0x1282217c49b085d 0x109a286c4e3053e 0x7440e5450b8a16 0x144613383408a1f))) (q (q (w 0xa9615282a904a1 0x532154c40b0835 0x55411c441b821e 0x144e04184fc82ab) (w 0x72a28ac37b0969 0xdfc271451780fa 0x25c05c44e386f2 0x146e0ca80088a33)) (q (w 0x60c20e848f0845 0xc7419f418381a2 0x69c0cb431d84c6 0x49c09583f2832f) (w 0x123e21784388847 0xeba28ec361072d 0xd841aa451f877a 0x125424b84668a43)))) (q (q (q (w 0x149610f81fa8a47 0x11b2206c40d0925 0xc1c236c43f08de 0x14a60b882448a4f) (w 0x10a2295c22301b1 0x10342094405880a 0x104e2848306881b 0x10a624a84970875)) (q (w 0x14b604c809b0011 0x119422cc49b08b1 0x10c624b84308a5f 0x11642494531882a) (w 0xfdc09782428a67 0x39c0a34535844e 0x109e24d84268a6f 0x10aa29cc17d03dd))) (q (q (w 0x102620c81bf0812 0x105c20cc48d08a5 0x114229ec2db0a77 0x101420b44518936) (w 0x14fe0ab8242880b 0x11922a0c0e7039d 0x125c24a454388a2 0x151607c80d8892b)) (q (w 0x90a2a3c15701b1 0xef41f14549844e 0x151e0ae85468a97 0x84411f812503f1) (w 0xf941e085448a9b 0x8540fd454587c6 0x7ec01a81f88a9f 0x154e08781468aa3))))) (q (q (q (q (w 0x8fa2aac10f06b1 0xe04254455782ca 0x12da2adc4b30ab3 0x63c004455d8322) (w 0x158618683568abf 0x13d22b1c49708b5 0xf7a268c4d102ca 0x151c2a44565877a)) (q (w 0x3e418e454981b2 0x151c0d481c8863b 0x39c193456781ce 0x15ae073814c8ad3) (w 0xe6c1cc8267067d 0xdfc1bd84e88adb 0x83c0c381f88adf 0x994134839c8ae3))) (q (q (w 0x101e20384768ae7 0x11de2748381099d 0x11dc1be83790999 0x49c099835888ef) (w 0x93412782b0899b 0x34c06b81e8899f 0x7f403a819889d3 0x123423e457583f2)) (q (w 0x11e624d847888fb 0xe741cc828906e9 0xa2419f839c891b 0xcfe2b683750496) (w 0x8d21bac18f03f5 0x8c224dc3eb0852 0x6bc0fd4231835e 0x49406c4577834e)))) (q (q (q (w 0x41407d80d88af3 0x45a2bdc14b029a 0x15f60fd81ff024e 0x223dc49708f5) (w 0xf621fdc3fd07f6 0x4621fec1bf0a16 0x15fe0a6814b024a 0x7c20e9c1d30971)) (q (w 0xa9c128448f891e 0x102e20584348b03 0xd6a21ac3b707d5 0x10bc24945838622) (w 0xd401b835a8b0b 0x16261b083568b0f 0x3622c5c10f0291 0x8041fa458d8432))) (q (q (w 0xd841f8458f876a 0x86410e80d88b23 0x49c09681488b27 0x165e07a81488b2b) (w 0x6622ccc17f03dd 0xb3c1fb459b835a 0x167e1b680d88b3b 0x8ba2d0c21507e9)) (q (w 0x98412845a3825a 0x169e06981ea8b4b 0xf7c1f180ff0679 0x446088814c8b53) (w 0xfc41fa813306e5 0x9140d782428b57 0x35406b81790b5b 0x16c607d81e88b5f)))))) (q (q (q (q (q (w 0x73a2d9c2430482 0x6440ff45b58322 0x16e610881fc8b6f 0xc222ddc2cd07e1) (w 0x3dc06c45bd853e 0x170616783aa8b7f 0xc601880170011 0x170e1ef80ff07c5)) (q (w 0x2dc2e2c5090609 0x172610481f08b8f 0x10522e5c1910765 0x101405d45cd892e) (w 0x83411a45cf837a 0x174e0b883988ba3 0x116a2eac32d0739 0xbac27e845b8b9a))) (q (q (w 0x6cc0fc45cd812e 0x142418445d7835a 0x176604680b68a13 0x5322edc2f305d5) (w 0x14bc18245978b2e 0x10dc22645dd85d2 0x9c600082710806 0x362226c4050379)) (q (w 0x140c18245df83ca 0x142405b445388a6 0x142629e80b68a07 0x77406c453d8106) (w 0x178e21483ec8bc3 0x11522f2c39107bd 0x9d4004445588de 0x11c422085d08bcf)))) (q (q (q (w 0x10b6221842c8bd3 0x7240e5801b01dd 0x17b60d183ba8bd7 0x3622f7c083016d) (w 0x118c24145f183c2 0xeee12483bb088e 0x72a2f9c0fb0399 0x3dc1f245f580e6)) (q (w 0xc822fbc3350642 0x62c1d645f981c6 0x111412445fb8782 0x17f612d8328888b) (w 0xcf22ffc32d07bd 0x62c1d7460181f2 0x111c12446038782 0x111e24583d48493))) (q (q (w 0x4521dcc4830771 0xce406c4605824a 0x117e237845e8c0f 0xc12237c0830379) (w 0x5ac06c45e98bd2 0x5cc0b680d88c13 0x183610981fa8c17 0xe5a307c0710011)) (q (w 0x6c0e44611865a 0x77c1f146138396 0x8ee11d85668c2b 0x2200c4010001) (w 0xffc00044038806 0xffe20e80d08003 0x34220ec41f01a1 0x125c20740d18842))))) (q (q (q (q (w 0x10462218410881f 0x1072000c4910001 0x1214222441d890a 0x10062318400883f) (w 0x100a124c4630491 0xd408b4403886e 0x10de20084248843 0x1702221c08f0bdd)) (q (w 0xb1c1d94445858a 0xefc2ff4463875a 0x12461128242890b 0x8da206c40d07d9) (w 0x1cc15d44978bc6 0x170603c82ba8acf 0x10f611c843d07b1 0xe6c1cb814f0656))) (q (q (w 0x185e15983ae8bc7 0x125a287c17d0a1d 0xe5c1ce835d029e 0x8541fb4497865a) (w 0x186e22082348c33 0xfa22efc1e30bbd 0x125417383a1068e 0x13ee27d8234868f)) (q (w 0x36230ec3650735 0x5f428b461f82d2 0x8d42c783d68a2f 0x115c2288441090e) (w 0xd7c1248474890f 0xc6618c83a08c43 0x90a311c27b04e1 0x16aa312c16b0422)))) (q (q (q (w 0xbdc17445ab878e 0x6cc1fb4627811e 0xbec17e82508c53 0x16ee16585ba8c57) (w 0x7ea239c47306bd 0x5d4121462d835a 0xe6c13383988c5f 0x18ce18683548c63)) (q (w 0xf561ea85ed07b1 0x3622f6c0e30399 0x1cc00446358316 0x18e60d680d88c6f) (w 0x98e19482630641 0x2da31dc21503f9 0x9a428e463d8826 0x26c0fe463f84ca))) (q (q (w 0x7f2321c1130c83 0x16fa322c2110216 0x6440e44647835e 0x7441da83e08c93) (w 0x110424a823507d6 0xa74183847108ce 0x8fa24bc32d092e 0x148c1f6464b83be)) (q (w 0x7c076464d860e 0x193e1b583f081db 0x3b619080ed063d 0xd52328c2dd07c5) (w 0xcdc128465386c6 0xb2c14384f68cab 0x195e102823489ef 0xf8232cc205046d))))))) (q (q (q (q (q (q (w 0xfda32dc3c903b6 0xfd232ec369043a 0x2232fc3c90432 0x76c1f1437586ea) (w 0x85c0c381fa8cc3 0x199611683f68cc7 0x3ec1f2466786d2 0x19a61b083390732)) (q (w 0x5da335c3c901b1 0x61c06c466d824a 0x1982338c0e30cdf 0x17dc07646618782) (w 0x125e10284968ce7 0xb9233ac13307e9 0x7ea33bc24b049e 0x6341d746798322))) (q (q (w 0xdb41f9467b8782 0xeac2e083ac8cfb 0x19fe108823e8b83 0x942340c0fd0679) (w 0x91c12a436386c6 0x19420182710896 0xb9c174800f0056 0xfca015c2d905ae)) (q (w 0x5b41cd406586d2 0x16ac128424786ca 0xb5c00782548807 0xadc015400f85b2) (w 0xf641c582388057 0x9ce139865284ab 0x14aa1c5c48b0609 0x20c05d444b844e)))) (q (q (q (w 0x60e0cf81828917 0x13f21dcc2490771 0xb041dc452b8552 0x6961f683e9034a) (w 0x942151c2a30b01 0xb061b0863f0b76 0x174a1dcc0fb0739 0x116401545818662)) (q (w 0xae182846508a2 0x17f2124c2490905 0x96c193448381d6 0x111c18445ab81d6) (w 0x11fe22a847e888f 0xb622e9c24f06e5 0xadc16b45fd856e 0x146e28d81fa85af))) (q (q (w 0xf7a31fc3c907e9 0x177a27bc3f109ee 0x7941f2465386da 0x1a1609783f28d07) (w 0xf42343c20f01b1 0x1a2e1f08689859a 0x17a231bc01b0c6d 0x82c11a42f985f2)) (q (w 0x68c1f545e983aa 0xffa0d1c20b046a 0x1962105c15102a6 0x1002247c205091e) (w 0x342346c093012a 0x7fa068c15102a6 0x17720a9c1fd0352 0xb0c1d5468f85ea))))) (q (q (q (q (w 0x89406c4691859a 0x43c0fe46938442 0x15541ca81488d2b 0xc343484395821e) (w 0x1a660ad81488d2f 0xfd234dc2c30575 0xbcc181469d8352 0x1a7e06f80d88607)) (q (w 0x159a283c5430a0d 0x14bc17345438586 0x6340fc452f860a 0x92612483d48d43) (w 0x7ea1eac1690921 0x8841204491832a 0x1a9607c80f08d47 0x1a1a353c0df028d))) (q (q (w 0x1d40fc46878422 0x4b41cd407583fa 0x2c4098803c8d53 0x23c05c46ab815e) (w 0xcac06d83fc8d5b 0x3621fec31f0652 0x39c0e646af8256 0x1ace13483268d63)) (q (w 0xfd41f9828b05fd 0x1ade0d683e08d6b 0xca21d1c17f0745 0xf8200cc0170032) (w 0x3b433980f7059a 0xdc41fb40ed8642 0xd8e2b9836286e3 0x170235cc337072d)))) (q (q (q (w 0x1af634886bb877a 0x3641b4821d07e5 0xf8c2e18197034e 0xeb41d580790d7a) (w 0xa141ad46bd877a 0x20c16c428586ae 0x1b06061849e8d7f 0x1702361c2f30975)) (q (w 0x3ec1f046c58d22 0x1b261b283568d8f 0x6ea365c5ef09ad 0xdf426b86cb080a) (w 0x12a406d80b5017a 0x96c0a48329013a 0x22c01b80090032 0xd6c0e8817d03fa))) (q (q (w 0xd5c09781350266 0xb2422286c90b52 0x364085828504a2 0xf8c0cb85c3034e) (w 0xeac36283ad00f2 0x65e04185ce8033 0x6600c824d0b81 0xc60a48031028d)) (q (w 0xc20ddc21101b1 0x414018c1fd00ea 0xfcc16783ce875b 0xe2e1c583d6880b) (w 0x7fe0ff812703f5 0xca226bc13303f1 0xc3419045a9861a 0x1b160d781f88b9f)))))) (q (q (q (q (q (w 0x1b2e07d80f7028d 0x8741b484050cb9 0x197610e8574880b 0xf3a366c2c50575) (w 0x41c2bf459d8b3a 0xda41ab46cf829a 0x4142ca81fc8da3 0x1b160d386c48da7)) (q (w 0x13221e6c59d0799 0xe622cec2f305ea 0x6640fd46d586c2 0xef41f941998aee) (w 0x1b6607d85788daf 0x177a229c4530bf9 0xa2c1b946db820a 0xfd41f9810f0517))) (q (q (w 0x1b7e0d886c50dbb 0xd6a2dfc5770b7d 0xed430b46e1821e 0x1b8e08786ca8c2f) (w 0xeba372c1e50489 0xfd2248c49100ee 0x902145c3f30516 0x52a36fc20f0dbe)) (q (w 0x6c0a546e781d2 0x724307c60f002a 0x56c06c46e9839a 0xa1c17f46eb82c2) (w 0x1802143c2cf0c56 0x1bb61f083e304d2 0xb34126860107c9 0x7ea377c6ed07a2)))) (q (q (q (w 0x6b40d985d7006a 0x4ac09781468de3 0x52c01981188de7 0x3dc06986cb0deb) (w 0x85411f46f781f6 0xd8431485908df3 0xfcc14383f68c53 0x1bee1968398850f)) (q (w 0x1bf61e4821907e5 0xf9237fc1e50df1 0xd841f9470183c2 0x1c1615580ca8e07) (w 0xe6a157c2af04a1 0x98428047078e0a 0xcd4190470984d2 0x1c3607480088e17))) (q (q (w 0xfe2387c1df0cfd 0xf921fcc62b045a 0xb8c25c471183be 0x5740ee82448e27) (w 0x1c5e0d681c88e2b 0x3640ab8227047d 0xce01981468e33 0x7340e480710335)) (q (w 0x1c7606e80d88e37 0xf2019c0330295 0xb341b1471f851a 0xb361f2848d07c2) (w 0xadc2fe847f0749 0x3f407c814a86c7 0x1c8619c848c88ff 0x1c8e16e83e50e25))))) (q (q (q (q (w 0x1b0234fc69f061d 0x41c34c46c1818a 0x101606b84048e4b 0x1c8236fc0d70dbd) (w 0x14044472181a6 0x6542484087810e 0x656274823e8113 0x12460ec8223047d)) (q (w 0x51c019812b0231 0x1ca60ec823e8e4f 0x15b607380dd0ad9 0x1bb22f8c1db0be1) (w 0x41c06c472b81ce 0x1cae39581cc8e5b 0x98e19082630681 0x452222c4450b81))) (q (q (w 0x1cbe1ab83550072 0x158431980390c09 0x18160d983e08073 0x1cc61f081ad0395) (w 0xa161ab828506ed 0x272399c04d0195 0x14cc1f5473580de 0x9b401145338c4e)) (q (w 0xa36146803e8e6f 0x2239cc04d00b9 0x5ac387473b8132 0x1cf603781fa8e1f) (w 0x19f239fc42103f5 0x2123a0c36d079a 0x55c33f4743803a 0x13d41db84f08e8b)))) (q (q (q (w 0x15c40a1823e8e8f 0x57411f4571841e 0x2723a5c1e50e93 0xde03a81fd006e) (w 0xd6a03ac10f0061 0x1240a6474d84ea 0x5a40b7866e8093 0x1d460c881f88e9f)) (q (w 0x72a3a9c01d0399 0x1d560c886490036 0x6c070866f0395 0xf361e683f28eaf) (w 0x84408587510809 0xf342e983ce8eb3 0x174e0d883cf8516 0x1d6e00b80150399))) (q (q (w 0x1d76133826507c9 0xf4212cc2590535 0x5323afc191030e 0x4bc1ab476181ca) (w 0x39c0e44763850a 0x1d9e22885fc8ecb 0x19c60e586710399 0x185e174861707d5)) (q (w 0x1c42382c7050739 0xf92345c3390d16 0xcd43b4c3e10d12 0x5fc0de476b83ca) (w 0x86610c81fa8edb 0xcb433980ed0b49 0x16960b8823e81db 0x1382339c1890391)))))))) (q (q (q (q (q (q (q (w 0x12a43b7c3830702 0x136c1bf84d88ee3 0x1dd61c084b28ee7 0x155c1f983610ab5) (w 0x8fc0b585a50cd6 0xf823bbc44b0b4b 0x8a43824779877a 0x1ddc0b883390dca)) (q (w 0x194e32985a58b4a 0x1692382c21503f1 0x8541f947778bbe 0x1df607880328ef7) (w 0x16941cc83db0cf9 0x194c3bb822702d6 0x194e1c184b08b4b 0x2d4058802d0079))) (q (q (w 0x19f604784bc805b 0x9023bbc0830955 0x10c24e477f8446 0x1e0e155839c8f03) (w 0x1b420dfc083037d 0x77c0e446d18216 0x1a0e19a86828f0b 0x6cc378873d0011)) (q (w 0x6c40e481cb0036 0xadc1d146f1835a 0xc141da86508747 0x15c40e4465187d6) (w 0x1d140ae80d90cde 0x58c1214571847e 0x7e40e181468f0f 0x83417b85328f13)))) (q (q (q (w 0x1e2e0c883ae8a67 0x169a3c6c1690485 0x39c37945a781ae 0x25c02180b88f1f) (w 0xd7e23a835e8f23 0x11d60ac815f01b1 0x15fa3c9c2f3060d 0xcb41f0479580a2)) (q (w 0x1c2e06f870a8f2f 0x10742394799861a 0xecc23182ba883b 0xfb41a482ea8767) (w 0x12542b186168693 0x11ce37a86a688c7 0x185e1e081e307c5 0x18f2353c29f0f25))) (q (q (w 0x155a37ac09705e6 0x1b523c9c1a9034e 0x18c431546d58662 0xca23cdc36d07ee) (w 0x1a923cec14b0532 0xed42c846a5802e 0x1e861de83f48f3f 0xc34280827301d9)) (q (w 0x1406154851881db 0x18723d1c1750f05 0x78c120461d82d6 0x1e9e34980d90f4b) (w 0xa8a3d4c2f307d5 0xc3435e47ab878e 0x1ebe1e183f48f5b 0x118a3d8c3610735))))) (q (q (q (q (w 0x25c29c82f3012e 0x14e6083835888c7 0x1ece092812f06b1 0xe6c1ce836f0ca9) (w 0xdbc15682ae86df 0x7b40348182855b 0xcc307418383e2 0x7b607386b10392)) (q (w 0xabe37681ad0ddd 0x10bc27e851703dd 0x25c11b843909f2 0x6c40d783f2885f) (w 0x72c16285668a2f 0x159e0c583c5075e 0x1a02307c0330dd1 0x19562a5877904d2))) (q (q (w 0x7222fcc0ff0bf1 0x1c6a340c1a9035e 0x17143c846e981ba 0xb341cc46ef85e6) (w 0xcb40b285ea859b 0x15bc27047b583be 0x10dc0c244e189c6 0x10de38f80b2830b)) (q (w 0x1902271c0e50c1d 0xcc43c1456f821a 0xe6c146805c8c83 0x7f238fc2ab0096) (w 0x52a3dbc1330256 0x125432847b980a2 0x194627c8465082a 0x36c09d814b0951)))) (q (q (q (w 0x61209dc14f0082 0xce41ce406980d2 0x1b9e02886e6830b 0x20c226c44d0bdd) (w 0x1ef602785968f77 0x1223dfc3390599 0x4b437d4049821e 0x1440a647c18266)) (q (w 0x1efe0b887be8f87 0x19fe33f81250b71 0xc9a2e3c08f0b8d 0x9a417247c5866a) (w 0x1f1e1f183e10596 0x1f2619c83350995 0xaac19c81730739 0x5660ac81488f97))) (q (q (w 0x12ba3e6c1d30955 0x42c36441d383a6 0x57c06e814a8f9f 0x3742f9814a82bf) (w 0x3b619680ec8fa3 0x110e22182f50b89 0xc1423b82ed0ccd 0x9d41ac47d388e2)) (q (w 0x130c17a802a84eb 0x44c13a47d589d6 0x171e17a85c684eb 0x13d239fc73f03f1) (w 0xbcc25247d785e6 0x131410684f4894b 0x1f6604784c4841b 0x8da316c2170c59)))))) (q (q (q (q (q (w 0x10c421c81f10272 0xe6a3edc41509f2 0x18cc01c87dd851e 0x38c38d403986c2) (w 0x1f7e176802a8c67 0x146409e813f091d 0x4f610280970fb6 0x7f2247c32d07c9)) (q (w 0x1404e47db8212 0xb8c3ea47e18006 0x86c3ed44ed89da 0xc002809e8fab) (w 0x132c1868476813f 0x8b417e83708fb7 0x152c07c871a845b 0x113c15042fd87ca))) (q (q (w 0xafc12e82f1083e 0x119416c82db060a 0x140c20b84f90832 0xa8604b82e309fa) (w 0x220b9c1730c81 0xf8a15fc5510c26 0x3dc19043718ebe 0xd3c222441f81fe)) (q (w 0xfca227c3f307ea 0xf82320c3cd035a 0x4cc246475f866a 0xbcc27747e38732) (w 0xd8427b851c8fcb 0xf041f044f7865a 0x1fa606084be8fcf 0xcb427b87ab0a39)))) (q (q (q (w 0x13363ee84cc89ef 0x1ab23d5c2270e81 0xa2a209c2f50826 0xfd2356c0d70446) (w 0x5e22b3c3c50ace 0x13323eec0d501ae 0x110a266c16b06ca 0x154404e44438182)) (q (w 0xb8c377409d83f6 0x132626484bd098e 0x8fa377c0c30ddd 0x1f1c1fa47eb82d6) (w 0x1fbe06284ae8fdb 0x12d425884f70965 0x1d7e0f0875e89ef 0x187e061861f0939))) (q (q (w 0x38c19a87790e35 0x131e2e384c68e37 0x72a2f6c5ed0895 0x1d3c0fd85510e6a) (w 0x154611f82410196 0x16023a7c0c1094d 0x130426184c506c2 0x1f42f684b08983)) (q (w 0xe0c22584c10b8e 0x88c2f0837d0702 0xdf425a44c1844e 0x8fc0ba80ca8b03) (w 0xe43a045ed8482 0x36425884b30eb2 0x16042f681d903ba 0xe041c187130982))))) (q (q (q (q (w 0xe041c184f7026e 0x1d0a01cc74f06fa 0x7340e4832700e2 0x5c407a80fd0996) (w 0x10c28084dc8983 0x5e425187590fa6 0x128e1be813708ee 0x12cc25b87df0c51)) (q (w 0x5ac06c85670e26 0x8fc06484c10946 0x8a41c083830482 0x1e6a251c1370e26) (w 0x160411480d902d6 0xe425181d903ba 0xe041c184f68947 0x187a251c4a306fa))) (q (q (w 0x90412181d903ba 0x8a425184f7817a 0x1e3201cc4af0072 0x36424e84a38192) (w 0x187406c45018f22 0xa7417987e509ea 0xc24182838106fa 0x12b22b3c4f908ca)) (q (w 0x76438985670a02 0x172425d450183be 0x25c28c813f094e 0xaa420584ad027f) (w 0x1674389830508e2 0x90a280c1df0a02 0x76428080bd0c3e 0x12b43c8849c8a03)))) (q (q (q (w 0x187636183048b93 0x172427c862988ca 0xaa42e447418e26 0x18e43da475988e2) (w 0x18e630a871102d6 0x12d425d86a70939 0x1d6430e82dd0c72 0x90405e80c90e82)) (q (w 0x160231cc501047e 0x140628086390bda 0xc1425285bd0fad 0x17b613b8258894b) (w 0x13060ee84c1047d 0x1542280c1370a02 0x26415f45518192 0x5ac06c866f0cc6))) (q (q (w 0xaa405b42bf847e 0x9bc25d85db08c2 0x96c0e6829b00fa 0xcf400480eb0eb6) (w 0x18541e8824d099e 0x63c0c8808b0136 0x19fc16e87230e26 0x1f740bc84a50a9a)) (q (w 0x8fc12080cb057e 0x9042a881370a02 0x1c4c30e42bf8a02 0x21215fc2bf03be) (w 0x61c04c81cb0c26 0x1e0405c44a58cc6 0x18240bc867f0116 0x154409b80cb094a))))))) (q (q (q (q (q (q (w 0x12961548241047e 0x2e404586450ee9 0xe0c1c084ec8aa3 0x13b60fd86450322) (w 0x1cdc1cd813500b9 0x1f842c087a30556 0x1274251816909da 0x3642a880410086)) (q (w 0xaa425281d903be 0x130428082bf08e2 0x11da15fc4f7026e 0xf843cb831b050a) (w 0xa8425e431b826e 0x131c1be85c70992 0x1c08a831b0e26 0x17ac309807d010a))) (q (q (w 0x6a40d986810396 0xafc09b80d70442 0x9143838580822b 0x364112812d0266) (w 0xafc3438115057e 0x4fc26684da822b 0x159c1c085810816 0x1674118830508e2)) (q (w 0x77c0dd87130d26 0x45615f811503b2 0xafc08a86930e9d 0x5bc06486e4822b) (w 0x5bc0648244827f 0x12ec17986508377 0x84c0dd87410b92 0x4540ee82bf0402)))) (q (q (q (w 0x214001871e8463 0x4040e681c900e2 0x91406587a301f2 0x16040ee80d302e2) (w 0x1272118c1150462 0x1d3c0dd80c38186 0x45608a81dd0462 0x12ba118c1dd0a51)) (q (w 0xb9201cc039022a 0x1de42a586910676 0xa8606b87aa822b 0x13f215fc3610e5d) (w 0xc4218dc5fd0a76 0xf5219dc0d50c66 0x35434543d58192 0x89c3f544a383ba))) (q (q (w 0x1306342828a894b 0x1bb2032c22700c9 0xcc424644c7877a 0x12d2264c0d302e2) (w 0x4bc0bc44cd86f2 0xe6119803882f3 0x13b607180fd0641 0xa32080c1010e6d)) (q (w 0x26c3ea4135826a 0xa362d282a08137 0x1cf2150c1db0e61 0x3543b544f780e2) (w 0x14a630f87ee8a03 0xbf2251c5a50945 0x78438d42fd83c2 0x15462d287be8a97))))) (q (q (q (q (w 0x152a17ec0d505f9 0x5b4156454b81aa 0x159e06085c6855b 0x104a063c0c705f1) (w 0x24434740c18182 0xbe609281168123 0xd1a209c1d90efd 0xa121a3c56308f6)) (q (w 0xdec25845c78266 0x1c404245c9896a 0x13bc1bf84e680e3 0x13ac1bf84e48c13) (w 0x18761bf84b089d7 0x16b406c461f8966 0x8c611884a902ca 0x12ca319c2f30609))) (q (q (w 0x191625a863986f2 0x14fe06c82250a7d 0x12a2328c7570011 0x35437446638072) (w 0x8940ab823e8cff 0x82404681ee844b 0x8260ec86a2811b 0x1362032c06501b1)) (q (w 0x13ca26ec4dd06f6 0x374019468585c6 0x1a3e2c084a88d17 0x952349c74d09c1) (w 0x11c4234844109fe 0xe341c4843c84ab 0x1fa212ac2550612 0x23c253443d818a)))) (q (q (q (w 0x2c606780b088d3 0x51a345c1610d15 0x1b4c06c46a381ba 0x1b4e32984a88d4f) (w 0x1a7203cc0790be9 0x66e0cd85f5835a 0x7ba016c0cf0059 0x10fc21982350a1e)) (q (w 0x10fe07287948867 0x12a2287c1170d89 0xb3c1d8469d8086 0x74c26a43b1858a) (w 0x1356393839a83a7 0x116c374c09705d1 0x3fc06c471189fa 0x1c7e0ad84a88e37))) (q (q (w 0x30a393c3c10bfd 0xce4380472f8c5e 0x118e21884628e63 0x52a372c15d0dc9) (w 0x102405b473782ce 0x18c61b086308813 0x1cf605e87870185 0x8e23a0c0c90f0d)) (q (w 0x15bc28d474d8f9a 0x19e401a873a8a37 0x1cec28d47598ea2 0x37c3e2451b8ade) (w 0x26e04d80d88ed7 0x8d40a782010061 0x9042d785b08eeb 0x1dd411c45af8486)))))) (q (q (q (q (q (w 0x1dd607d86548b63 0xd633c80350ea1 0x7be0f785850869 0xb6a21ac0150ec1) (w 0x7c3a9458588aa 0x1d4e39380d8803f 0x3c20cbc1970955 0x158c1744017802e)) (q (w 0x1a940a44761882a 0x13f433e46a5828e 0x83c27b467d816e 0x1e143ab808501b2) (w 0x1c3c251866f0396 0x78c2ba44a383be 0x1be2387c6f9042a 0x1c3e38781050bbe))) (q (q (w 0xf8a3bfc1b103cd 0x33238bc1db0e2e 0x21201dc05d0076 0xc4a066c003000e) (w 0x1e0614d832906a6 0x17a354c36d0d51 0xf1c2ff403b8076 0x184409785d480bf)) (q (w 0x18461b286fa8bab 0x2ea144c28906b1 0x8a3c2c4570552 0xa640a5478d84d6) (w 0x5140a187808f23 0x1e06072841a828b 0x2123cac45105b1 0x3942af479b886a)))) (q (q (q (w 0x191a3d5c1cd0396 0x16dc33c81cb024e 0x1f1a2dbc1910b6a 0x1d741724647835e) (w 0xce41cc80fb07ca 0xce4363839c8ebb 0xf8c0d783f48d8f 0x145c1f147b58792)) (q (w 0x1c9406c47bf8792 0x1f1636285748e4b 0xb623e9c3390771 0x4740f847d58a76) (w 0x1f340e9411d8242 0x74e1b686648243 0x15942fb86690625 0x175406c45658672))) (q (q (w 0x17c2b283c90546 0x1f4c335405f8bfe 0xe5c1f283df06da 0xe5c19c859e872f) (w 0x167e30383968acb 0x16242fbc15b0ee1 0x49435486d70622 0x15962b2839b0b3e)) (q (w 0x66600287e10331 0x13ac2b182b705d1 0x22c02080bb082a 0x7ec0a58777087a) (w 0xec40cc80f10e7e 0xd841c986b5061e 0x197c37e82ed0c56 0x35c1cb8339066e))))) (q (q (q (q (w 0xf8c0ed81af034e 0x1dc20ccc5650792 0x6641b0839309aa 0xf8c0ed833901e2) (w 0x3c61cb85650792 0x76c1cb86a50ee1 0x66408c83c907c6 0x3c4001856501ae)) (q (w 0x15943df83610726 0x14c40f840f1872e 0x17e02f80f08333 0x80414e85270469) (w 0x165434e80c081e3 0x3c406c84bf093e 0xa5415586c1053a 0xa1c1f882ed0c56))) (q (q (w 0xf8c2f281d10a2e 0xa9c15183c70b86 0xd84143405f80be 0xa1e0ad83ac81e3) (w 0x5621c9c0dd0c1d 0x151c0a54159820e 0x6cc0d483ae872f 0xec60ee8748875b)) (q (w 0x1d0221ec20f0ae1 0xaac1cd44bf8426 0x149e0d7860489ab 0x41410881570061) (w 0x158e0f187e68a8f 0x15961ef877f07c9 0x51a143c7c1050d 0x160a00bc149002e)))) (q (q (q (w 0x22c2bb4583873e 0x1f1409583cc8b13 0x4bc36b87c48b3f 0x43c2d845e5824a) (w 0xe7414983228b63 0x145c1e642938296 0xc74148839c8bff 0x1e5c344848e863b)) (q (w 0xf2e1e5877a891f 0x1b142bb83610841 0x1dc15d44218a2e 0xf4c1d14605858a) (w 0x10b404186bf0eda 0x117423e841908c2 0x1b6412043d3856e 0xc5c1d2445d8486))) (q (q (w 0x10942248181001e 0x25c04a868d0002 0xb6403f80810d7e 0x616b825f056e) (w 0x10f2007c5310119 0x8443c4408d83b2 0x6063a28157020a 0xcf2108c2c100bd)) (q (w 0x3d420d425f84d2 0x13418bc10f0292 0x9341348370874b 0x61c0c88769067a) (w 0x13b40b084e086e3 0x138c21a83130af2 0x71c0c381910836 0x106e0e2855f0eb6))))))))) (q (q (q (q (q (q (q (q (w 0x139a212c5a50995 0xe0c25182730422 0x644188841b0996 0x1f3c06c443d8ede) (w 0xf9c3b484cb0f92 0x106c0c3876f087a 0x12a40c88311038a 0xd8c25b443d8836)) (q (w 0x8dc21487a886c7 0xc9c196868e8853 0x740e3841b087a 0x4a408b41c78abe) (w 0xa04144405d80ba 0xa26364876e8503 0x106e26f820d046d 0x63c0e380030109))) (q (q (w 0x5340e18370887b 0x43402787bd0ad6 0x1a6406c414d8d1e 0x61c086804f0d16) (w 0x73424780ee86e3 0x424188828881df 0xc9c14885d48213 0x3bc0e18109065a)) (q (w 0x10f40c3819101b2 0x1da2077c4a90006 0xdc407781e10672 0x3be0c38191029a) (w 0x12a2084c1810cc5 0x1a8a01cc0390ae2 0x198c0c380d902ba 0x1784084803903ea)))) (q (q (q (w 0x1c7201cc109030e 0x13dc004408d811a 0xb942b984ca8213 0x15340468662829b) (w 0x36201cc0390392 0x198c0ee81d90302 0x23625680398072 0x50c188835709c1)) (q (w 0x6b40e487650aae 0xfcc1e285170922 0x7441da838a8303 0x2f42a442898e32) (w 0xbb40c087130512 0x6061d883f307ee 0x57406e81dd0c1d 0x89c11181dd81b2))) (q (q (w 0x13920c0c181044f 0xdec1c781f30002 0x114423c840709ba 0x1194235829d0816) (w 0xc14131825908e2 0x40c1a8834f0c56 0x10d43ad80cb0e26 0x2f40ce83b106ba)) (q (w 0x7342488163029e 0x1ab40c5817d0826 0x6041138557035a 0x7242fa82ed0072) (w 0x13c088400183b2 0x1ab433980010012 0x7241138557035a 0x1a14229400183b2))))) (q (q (q (q (w 0x1f405e800109e2 0x155c0c58413039a 0x7242fa82ed044e 0xfbc21b400183b2) (w 0x32c037806b036e 0x13e00481890396 0x4073836709c1 0xec406c81d90aae)) (q (w 0x32a035c181044e 0xd6c2c3802f0166 0xfd41e281b50622 0x6dc05380ca805f) (w 0x1a4a017c02f07de 0xdcc017818b0622 0x50c02780e700d6 0x58c00080e50aae))) (q (q (w 0x36420981d90922 0x60c082270762 0x1e3c1b6836909c1 0x625c81810002) (w 0x1c543a782090a7d 0x22017c4a9017a 0x7cc18881030d26 0x1e4c0c4818b01ca)) (q (w 0x72c0e686b102fa 0x76404b84fd00fa 0xc14238840b0552 0x12e401781dd05c6) (w 0x12a400086c30952 0x1382027c039095a 0x39c09581070ada 0x55c06b83970292)))) (q (q (q (w 0x146417185c480d7 0x1b0c03584b90082 0xbc027808d0002 0x1cca017c1370952) (w 0x77c2ca8245044a 0x13e01781570c96 0x1bb411881650e0d 0x1382035c04f026e)) (q (w 0xc440008143050a 0x6a40c5872b0e52 0x72c3588793035a 0x60ec804f039a) (w 0x13c415b82f30e21 0x236256837b09a2 0x23430185430cc1 0x59403e81370072))) (q (q (w 0x23601780bd0002 0x1bd2053c3c90fd9 0x23426c84e70a1a 0x5940b1802f014e) (w 0x1f40ec8039047a 0x1ce2046c0bd0002 0xfc376806b0722 0xb9406580cd049e)) (q (w 0x1bb430a83370f1a 0x354027802f0a4e 0x1a0411084e30002 0x764046823f0366) (w 0xd042888258807f 0xb94267814480d7 0xd4c03586150666 0x742bf85690652)))))) (q (q (q (q (q (w 0x214066879b0eb6 0x59433980d50072 0x43b2818b035a 0xfc07381ed02c6) (w 0x1bb4017400183b2 0x90434081b30476 0x7640008231048a 0x772000c04f026e)) (q (w 0x63318001009e 0x18ec2fa80a5006d 0x130200ec2150e0a 0x3c2ec402f877a) (w 0xe621e81cc801f 0x72201fc0d70cb9 0x3840f080398072 0x1ae3ca8438809f))) (q (q (w 0x17a046c3bd0755 0xd4084405f8b4a 0x29e0f28550806b 0x842059c0d70841) (w 0x4b42f240e18b4a 0x44610e859e8213 0x442053c0d3014d 0xcd4187411181ae)) (q (w 0x51624382d88287 0x7ec2d08605075d 0xb8c1c54181842a 0x6762c983f48313) (w 0x1aaa09dc13b037d 0x425741a9819e 0x6d636183068367 0x17e407b83a7039d)))) (q (q (q (w 0x7762fa80d883b3 0x77e174845b0171 0x146a0f9c2b305d1 0x19d41f84209843e) (w 0x89e08380168423 0x1a2118c0f50be5 0xf540614069833e 0xc3c34f8472833f)) (q (w 0x7ca11dc15d01a6 0x22404e41f38116 0x2760c6820f0113 0x6340d881af0111) (w 0xd54357835a8113 0x10ac1298584847b 0x6160b0818484b3 0xa161e085fb0031))) (q (q (w 0xa2616c853b0cf9 0xfb40d1811f07fd 0x8de11b823501e6 0xfda194c635096d) (w 0xd56315825106d6 0x12aa1b3c1610725 0x25c25e43698002 0x1d8405b436b811e)) (q (w 0xdc61de85c286db 0x10c42cc858f0745 0x7640e6437388f6 0x38c01c41d981c6) (w 0x192407f83268717 0x2fc262438f81c6 0x4c40948750817f 0x4c60e981dc8253))))) (q (q (q (q (w 0x1a820e9c2fb0f5d 0x1dd437f420f841e 0x1f1a1c9c20f01b2 0xf4c3744397877a) (w 0x1c2412843ab856e 0x1f1c0cd43b18d2e 0x1fba0cdc0390392 0x1443c043d38002)) (q (w 0x1a04127802c87df 0xaec16282c90112 0x43aa878b0af6 0x3943e1810500a2) (w 0x2240d8857a8113 0x22607280510eaa 0x172162c18703d5 0x99c2f6405d85f2))) (q (q (w 0x1b02125c0030496 0x1ee43b843f58002 0x19bc18984830bee 0xfde02781cf0b6a) (w 0xfdc07280eb0ee1 0x4ac37d876e87ef 0x1cd410d81f905f2 0x3642bd81ff0952)) (q (w 0x6c0e3803903b6 0x13c00183f7002a 0x1cd410d80b48037 0x7fc15d86050592) (w 0x1e2c0c881290b6a 0xe41ed83130be2 0x138407585ab0906 0x14000801b019e)))) (q (q (q (w 0x143c06c401b8006 0xc4c3aa838f0b4e 0xc000825b0906 0x6c254876f016b) (w 0x61c37584e08253 0x1d9c21c41c78c26 0x71411c83b309d6 0x1403e81c703a2)) (q (w 0x716389830f029e 0x1f443d582c5039d 0x52c0018001038a 0x22418941c581ca) (w 0x4a402881c50906 0xfd400281b30036 0x73c07f866e8037 0x22c2814089839a))) (q (q (w 0x407f81eb0aee 0xa7438985ab07ea 0x13cc3a384468253 0x7d433786410662) (w 0x1f41be81290c26 0xd4c14d829d0112 0x12a41fa810b069e 0x1c4c24185ab0656)) (q (w 0x3ac12d85a907de 0xe4415841298036 0xa3c133828106b2 0x184c0be8362838b) (w 0xcc41cd81770b4e 0x1c4c25485810002 0x7342d3808882ef 0xd340bb40898002))))))) (q (q (q (q (q (q (w 0x5409481c50536 0x16ac1f7808900fa 0x6c075825b0b52 0x1602044c4830616) (w 0x16ac0448129865a 0x194c00d83ef0952 0x6e00d83ef0952 0x6c25482ab0b01)) (q (w 0x19bc36281c88113 0x12d40b9824701b2 0xa6c05a835306fa 0x3ac12d84830112) (w 0x6c02584a90da6 0x2d612583408113 0x1cdc05a85ab09c1 0x224072804902be))) (q (q (w 0xda024c01b0096 0x87402e8277045a 0xab414d82af0da2 0xc440258003054a) (w 0xf1c37640378022 0x182c01d405d855e 0x12c01b805d0556 0x7c3ab81870022)) (q (w 0x43aa80390bd6 0x46024804f0036 0x9dc01d80130535 0xab43e7860b049e) (w 0x64418884cb0556 0x6c02580030002 0x13c00881db01b2 0x4ac26b40138092)))) (q (q (q (w 0x4c265816d09aa 0x13c00881db01b2 0x16aa008c01b0092 0x12a402480110252) (w 0xe40ed84748023 0x12400880e50296 0x362008c01b0096 0x39400180110d9e)) (q (w 0x16ac2e4401380a2 0x52c00980fd02c2 0x722009c05101ca 0x39400981db0d6e) (w 0x16c02c80ac8037 0x1c5c241825e806f 0x5ec01b829b06a6 0x1440a587c30002))) (q (q (w 0x6ac00f868101aa 0x7e07281db0392 0x7c39b87c70161 0x6b434086cf0002) (w 0x15fc04f81c90356 0x4c0ed805101ca 0x12b200fc0110006 0x7c25d84a7001e)) (q (w 0x73403e83d30036 0x4c0ed81c902fa 0x6b40cd80e50022 0x4c0ed81c90316) (w 0x16aa002c0e5000a 0x14347400f865a 0x142548653001e 0x127c2de84de800b))))) (q (q (q (q (w 0x4e001843e801f 0xecc03b80730b6d 0x98a00dc1910b96 0xc9a00fc32101fe) (w 0x4ec245403784da 0x12e2e383568093 0x13e1c3838d0c99 0xf9202cc46d0cad)) (q (w 0x1a9202ec3390772 0x5a03bc1270f82 0x13a40698105050e 0x226000848d0e8a) (w 0x1c340a580510a59 0x3fc274833f0132 0x7a43c9860d0ade 0x84c2ab80ff0002))) (q (q (w 0x62204cc3e70112 0x2b617984b7076e 0x155a04cc0990195 0xcb434380170db6) (w 0x22400080990e42 0x189438d409987ce 0x12e2058c2450b5a 0x3640d8809d015a)) (q (w 0x26425f80bd0bbe 0x22407f80b103a2 0xcb4352409d87ce 0x404e810509d2) (w 0x11fa04ec3e70112 0x2742ab8687009a 0xf9c04480b10132 0xcfc07c80328113)))) (q (q (q (w 0xce35281270232 0x4cc1cd80570195 0x155c12282250b2a 0x52402080c080af) (w 0x7c41a481030986 0x119c2058459092a 0x25c183847108ca 0x2661f3859d0402)) (q (w 0x134c1b580830c79 0x20e1f3859d0132 0x40c0a480410a31 0x102c256809703e2) (w 0xd741f684990552 0x804041829d0736 0x8842ce8245017a 0xcc264805701b2))) (q (q (w 0x155c00080890fc6 0xc3be403387ce 0xcb403b80170232 0x155c3f180330e42) (w 0xe044800107ce 0x2243bb86f50ee5 0x1dc0f1845d017a 0x1a94095839b053a)) (q (w 0xc2ef8001065a 0x12c3b180748007 0x1e9422e4033821e 0x37c0b082928097) (w 0x59404440578662 0x20e08785d680ef 0xd6a044c63101e1 0x150204cc149052e)))))) (q (q (q (q (q (w 0x2243d8409d834e 0x3f407a83268113 0x7b40c586ea815b 0x158425b40b18eca) (w 0x12a40b38782816b 0x85c27b40c18702 0xb742b28712820b 0x49e2d484b68233)) (q (w 0x4a631787870d1d 0x4ce09f83d50f4d 0xf3a09dc463096d 0xc4c08881e900ae) (w 0x52605280ca827f 0x85434a80830b42 0x57406c86df02c6 0x12d431c816502ae))) (q (q (w 0x174c145408382ca 0x1b9c011873882c3 0x3042588391065e 0x4440b084b306fe) (w 0x29409a80d500ea 0x15dc12181b10b42 0x1f14086870f0bfe 0x410a8083047e)) (q (w 0x6c42d080a50196 0x20c11f82430aee 0x4fc30e4023842a 0x1d438784b30046) (w 0x8540008083047e 0x3fc151839c8047 0x6040d883c303d2 0x8fc2a385df0002)))) (q (q (q (w 0x191410a803103ee 0x65a03ac21500ea 0x10403a854f02fa 0x8fc12180bd03a2) (w 0x60203ac001042a 0x3dc0fb80d9078a 0x1d40a540838b7e 0x8fc2a380310106)) (q (w 0xea42d04031842a 0xf1436e40758c0a 0x5740ab80d9041e 0x8c10a803102ca) (w 0xfc08584768047 0xc60118001051a 0x108c09283bd0329 0x16ca01fc2150002))) (q (q (w 0x412082430212 0x652041c0d7042a 0x430c87a102f2 0x5a40a480d3042a) (w 0x20c01186f9094a 0x20e018803f0b72 0x1d404680230fb5 0x34c06b81e90b4a)) (q (w 0xfc0fc80830b72 0xc600082150062 0x1eb435e834f0725 0x41de86d70516) (w 0xfe2d28031042a 0xb9413080ad0995 0xb3c01185a507ca 0x36437f80fd01f6))))) (q (q (q (q (w 0xf8203ac3c90062 0x36437f80fb01fa 0x1f1a041c03100ea 0x20e03a8083034e) (w 0x1b6168806d00f5 0x32a03dc1e3036d 0x1ec06c86ff02de 0x7e402580a500da)) (q (w 0x85403a808303f6 0xc84212404b8062 0x1864011873f069e 0x85401f80010aea) (w 0x36437f80f501fa 0x1b6018804b0cbe 0x45c1a783210995 0x3d4036859b000e))) (q (q (w 0x3642ba86ff01fa 0x12c2d086190cbe 0x85400085a5007e 0x16ba025c0310046) (w 0x8c369406d8002 0xf140c6818080eb 0xf3c0d6828a80f7 0x94c19340838e7e)) (q (w 0x6f4215845505b6 0x23636a873f02fa 0xe9c0de82590649 0x1cfc145816102fa) (w 0x22c2f740a583a2 0x10b40de817d03f6 0x94c16d84570552 0x1f142ff834f0646)))) (q (q (q (w 0x3fc04680a50b9e 0x5bc11f81d101ee 0x7a052c001042a 0x22c1a7840901b6) (w 0x7442bb86c50a2e 0x7200fc0d9017a 0x94c14d401d86a2 0xdf43ec40c18a12)) (q (w 0x12c25487130182 0xa0c17f40c18046 0x7600e86190796 0x1be402d80550181) (w 0x1ec041801d003e 0x1ddc05280d9042a 0x1d41b480bd0e26 0xc400080230096))) (q (q (w 0x2cc11f401d8192 0x29406c801d02ea 0x8c10a87130eee 0x1d4000804b0062) (w 0x1e1200ec0bd06d2 0x7e24e85fd0086 0x7405e80230952 0x1ec25b804b0e26)) (q (w 0x74407b808c80ab 0x3640b88331047e 0xc4011821500aa 0x12c389807506d2) (w 0x173a02ac0010eee 0x107c37c80f501fa 0xc403d80d9061a 0xc400f84b68063)))))))) (q (q (q (q (q (q (q (w 0x15405e807508ee 0x43bb804b0e26 0x7600e80230952 0x8c059812900d9) (w 0x90402580010b66 0x12da00ec215003a 0xbb41b9401f805e 0xbe28f84b68047)) (q (w 0x1552018c7ad0ca9 0xc5c353404b852e 0x1d4a02ac10f02a6 0x9fc20e405b8baa) (w 0x6740f3839680db 0x614254403f807e 0x1d3c09980c280eb 0x20e3f7807b817a))) (q (q (w 0x12da046c30d0509 0xf0425b40a58316 0x3061d784b68167 0xf42064c30d096d) (w 0xe7c18940db873e 0x4361de84b68213 0xaf2088c2b9096d 0xefc25b4117873e)) (q (w 0x4d60c984b68267 0xc4209fc545096d 0x180c25b4149873e 0x55e24284b682a7) (w 0x12da0b0c5c1096d 0x1a4425b41638cc2 0x6600c84b682cf 0x12da0b4c39f0809)))) (q (q (q (w 0x1d4425b416d8eaa 0x5de1cf83cc82e3 0x12da0bcc39f0a01 0x1de425b417b8f16) (w 0x61633d84b68303 0x12da0c4c7ad096d 0x1e6425b40ed81da 0x6363ed84b68317)) (q (w 0x12da0c8c44f096d 0x131c25b4115822a 0x6561cf833a8327 0x12da0cbc39f0cfd) (w 0x1c9c25b419b8eb2 0x6ae3ba84b6833b 0x12da0d6c39f0ae9 0x185c25b41b78d76))) (q (q (w 0x71e2b184b6838b 0x12da0e7c679096d 0x111425b41f1875a 0x7de1cf876883eb) (w 0x12da0fcc5b7096d 0x82425b4035806a 0x7660ec84b683f7 0x12da104c371096d)) (q (w 0xec425b41d383a6 0x6e00d84b6841f 0x12da058c0b1096d 0x16c25b40318062) (w 0xfe01f84b680b7 0xca046c08d096d 0x8740bb40338192 0x8ac31f417781ae))))) (q (q (q (q (w 0x1d3c114872e842b 0x1aca10bc7ef017a 0x85c2c0422584c2 0x1fbc114873d0952) (w 0x1f5405d42178e9e 0xf2411187ec8457 0x4f42c884ba8447 0xe0c3b784cb09b2)) (q (w 0x2bc144422d8952 0xf601e80cf0e26 0x74411c871300d5 0x57c06c80a50392) (w 0x52c367814f007a 0x4400a809f045a 0xacc03e8085000a 0x1b340d986370002))) (q (q (w 0xaec16382c9049e 0x140a01ec073022e 0x156438984db012e 0x4c13b829b053a) (w 0xaec08b824f024e 0x540048011000a 0x1cc03e803d0012 0x33400087ef0c6e)) (q (w 0xb62009c0730e86 0x4c04340158a0e 0xf61b285388027 0xdd2035c16702c1) (w 0x7840fb40738c86 0x13ec05b409f866a 0x1bec0bb858c815f 0x2261b086d50112)))) (q (q (q (w 0x33e089810b0ca1 0x324046872d0131 0x34c11340998316 0x45e0cc80b68227) (w 0xcdc34d811104a1 0x6bc29381f107c6 0x9c03441118166 0x17bc24581c1037e)) (q (w 0x30a013c2a9085a 0x2f40f2824502de 0x1e443b540698fde 0x7343bb40df81be) (w 0x83c265412780fa 0x52e05381370cee 0x29c0a586830995 0xd3c0a3414b826e))) (q (q (w 0xc43e384a907e2 0x43408a81890326 0xc605381e50002 0x137408bc097022d) (w 0xd620afc1470206 0x45c0818597052e 0x4fc33b837709ba 0x1a4069877702be)) (q (w 0x8040ae80a703ca 0xc4254818b0e96 0x1cca018c0010296 0x1d2c01883170426) (w 0xc60a584a90dca 0x5bc05380df09c1 0x37e01880a708ee 0x40e01880a708ed)))))) (q (q (q (q (q (w 0x1b943a582130195 0x1382065c0df0206 0x29c06a823b0e16 0xc406580a708ee) (w 0x4540a181808063 0x100c14886c68197 0xc9c11282e50596 0x3fc08682090cee)) (q (w 0x6da065c0cb01ee 0x32c18740df82ce 0x1a3a065c20901be 0xd3c33b82c10d96) (w 0x82406f80cb0b76 0x64c0a3868e8207 0xb0410781ab0206 0x37c2dd834f0cee))) (q (q (w 0xba081c2090196 0x6f4159811582fa 0x1ddc228842705b2 0x12bc0aa84390956) (w 0x8d40074117896a 0x13f2007c43908ca 0x4fe27c84dd0eee 0x2ac0548061001e)) (q (w 0xfcc1f88201045e 0x12a436586e3069e 0x6040e881e1022e 0xb94132826904d6) (w 0xb0410781ab0206 0xb7433b80df0196 0x34c06a8209021a 0x632007c03100d2)))) (q (q (q (w 0x64034813f0dc6 0x6633b83dd041e 0x3040be846f0955 0x642b982e50586) (w 0x109c1ee80fb03a2 0x11443bb82da8033 0x64187832704a6 0x1ac07b80ff05ba)) (q (w 0x3c16e862907ba 0x1dac23b401980d2 0x12c18b406189c2 0x184107813f0996) (w 0xd7413286b904c2 0xed409983e905ca 0x154c09f404b8cee 0x3f407c87c9061e))) (q (q (w 0x1ac1f083350672 0x119423384950096 0x6416e82f30c66 0x6600784bb00d2) (w 0x722025c00f0975 0x38c0ec800500e2 0x532030c1e10ebe 0x3e406e83e10266)) (q (w 0x4d40428231039a 0x64002806103c2 0x37416684ca80d7 0x1ac0e480f901ea) (w 0x1840f0800f01a6 0x13c21440198032 0xbcc25684af040a 0xfa2027c4b50976))))) (q (q (q (q (w 0xa8c02e40618a46 0x170c09983b5009e 0x12c401984a8809f 0x12cc25a837b06fa) (w 0x182019c4b506f2 0xa743ae81b506ba 0xed4179803300ba 0x6402785c30266)) (q (w 0x12c0348031001e 0xbc417783ba801f 0x13bc07684e68033 0xc609b85590706) (w 0x264083812f0169 0x176c1a284b28097 0x13e23284590116 0x12b40e781f302f5))) (q (q (w 0xfa41008205076a 0x1254232845907da 0x4c0bd405d88ce 0x7e410083eb076a) (w 0x119c24a804f039e 0x13e17981b300ba 0x7b40c181390951 0x7440a780f3023e)) (q (w 0x12b410286570cb2 0xbcc0dc805d009e 0x102c22081b3018a 0x16c266404f88e2) (w 0x12cc389829d001e 0x13c182830705ba 0x13e17981b3018a 0x12d41b2815b0735)))) (q (q (q (w 0x16e1c1837b0952 0x12a425a828f0079 0x12c41c1837b00b6 0x58c00780d90c3e) (w 0xe202dc2dd0e26 0x1760f0870101f2 0x8e42d880d10951 0x86c08581ac80c3)) (q (w 0x83420680b880d7 0x1b204cc4f5017e 0x264054c0a30346 0x105424a840f041a) (w 0x131427a85d101e6 0x2e427c84390836 0x106c04c811f0466 0x8cc05c84f90872))) (q (q (w 0x48c200835e8133 0x19c005827b0052 0x189c17580a307da 0x11642078495016e) (w 0xbdc21c843b09f2 0xbac03386228017 0x2a2014c2f70c4e 0x118422c84110926)) (q (w 0x9c2014c2f70052 0x284175806304fa 0x124c20884590146 0xbdc01483ed0932) (w 0x68c03683ec8053 0x105420784950146 0x11c0228029016e 0x53c2c584a902a2))))))) (q (q (q (q (q (q (w 0x2c2e8841b01e6 0x83417b80990082 0x13141a1823309ea 0xa628583d68017) (w 0x62022c0c50279 0xf5c18286330342 0x13e412e84ff08ca 0x14f428187bb082e)) (q (w 0x1f6400540198bde 0x11e06b806a8017 0x15740b680350395 0x81c08e83ec806b) (w 0xe7407f81e880c7 0x19e0b282450b5a 0x1ae092812d03f9 0x168a036c09d0d61))) (q (q (w 0xfe41f98537043a 0x39c37980010846 0x152c0f0838a8133 0x17417e409d813e) (w 0x6c40d380c080bb 0x5fc17981ee813f 0x8a425684bb012e 0x12a2050c2010426)) (q (w 0x1340ac40a38282 0x1f40368776809b 0x2f412087ee8153 0x12a402684b28157) (w 0xa7c24e837d06f2 0xc2c11e84b2809b 0xb9c1d0826f0696 0x119423c8459056e)))) (q (q (q (w 0xbb410b80b5860e 0x43402680d30792 0x1fba05cc3b50e26 0x18e205fc0bd0a6a) (w 0x2d417a84a70cce 0x43402680d30792 0x2e405f83b50e26 0x17c38940b98976)) (q (w 0x12ec05c84b505ba 0x120415485128173 0x1a5425940bf8746 0x12d41be83790952) (w 0x1ddc1b6805f0116 0xb7415b80bf095a 0x2fa065c4ab0e26 0xdb2034c71300d2))) (q (q (w 0x32c3bb821f08d2 0x1a4256801d0fde 0xb74389805d0956 0x43c2594069856e) (w 0x12d41be83790952 0x12b410f81ad00be 0xbd418084a7017e 0x1c4c02e84ab00d2)) (q (w 0xf2405c80d905ba 0x12ec38983b5021a 0x8e41c6830680bb 0x17c2208465096a) (w 0x12ec374846108b2 0x1c4c02e83e303a2 0x1a625787ef05ba 0x403d877706d9))))) (q (q (q (q (w 0x2e63898069012e 0x1b140f3809901b1 0x12cc258810f0666 0xdf41bc837b0952) (w 0x17c25684b5003a 0xf8c1ef84bb0172 0xb74389805d0b86 0x84406c4099856e)) (q (w 0x26205fc5c30f6a 0x12ec02e80bf05da 0x7a04cc2dd0e26 0x1694225824300ca) (w 0x170c05e87ef038a 0x76c3578170803f 0x15dc302818480cb 0x164c1f98065007e))) (q (q (w 0x70c37983f2807f 0x17c0178201031a 0x25c15982d5015e 0x12b417681d100d2) (w 0x17c400f85c3007e 0x12ec05f809903ea 0xb74389805d07c6 0x1132017c001095e)) (q (w 0x2e404b82b3022a 0x12b417681d10eee 0xf8c2e180bf007e 0x12ec02e8099003e) (w 0xbc25582dd0e26 0x117c03e8432803f 0x25c37482050e22 0xfe077855e805f)))) (q (q (q (w 0x14c14e803b0939 0x119411c81b5029e 0x10423084590882 0x7fc04581df05d2) (w 0x4040e881db01b2 0x1fbc1ef83e30b86 0x1401f8001095e 0x26c39d81fe8077)) (q (w 0x180401c405381b2 0x274398870103c2 0x1bc406d824d00a6 0xec1da8533094e) (w 0x12bc01784ad007e 0xb7400080050fde 0x7c17983e70e26 0x151c2ad402f856e))) (q (q (w 0x15dc06c81e7008e 0x1c4c16e83e30b86 0x1edc1cd84b48073 0x36414e804d00d6) (w 0xe431683b5016a 0x129c38884ad0116 0xbcc15b836d011e 0xee0178777003e)) (q (w 0x1c8c10081d10935 0x1c4c3e58339005a 0xe940d4402d81a6 0xddc1be82750952) (w 0x12bc01684b50c8a 0xb3c169824f076a 0x129c01c862d01b6 0xf9c1b6808b011e)))))) (q (q (q (q (q (w 0xbcc3bb8711095a 0x34c01782b7003e 0x1d2c265402d8076 0xb40bc8213014e) (w 0x12b404784a70076 0xf9c389871106da 0x1ddc15b801f05e6 0xb63898083005e)) (q (w 0x12d41be804b0951 0x12bc06c8497009e 0xb74000816300b6 0xb4007801f05e6) (w 0xe14310402f8e26 0x12540d28063068a 0x1bd420a82790862 0x1ddc04b85130b9a))) (q (q (w 0x12ac17982e105be 0xb400f82e3005e 0x16c064804e805f 0x16241b6401b8036) (w 0x61405982b307c6 0xdbc1c1871e8073 0x1c4c19682a30962 0x79c1f181330066)) (q (w 0x1ddc01c80d90232 0xbcc01784ad0036 0x3c16e801f07ce 0x12c2019c02d0e26) (w 0xe0c25984b501da 0x151c254855906fa 0x1ddc01c80d90066 0x1c4c00782f305ba)))) (q (q (q (w 0xb401784ad0036 0x6e3898083003e 0xadc22982ed0289 0xe543368358803f) (w 0xa5414782ab015a 0x2241b085e30522 0x5241478520805b 0xb61b0802d0bc6)) (q (w 0x18ca017c21f0335 0x4c04f403380b2 0x2c437b81eb00da 0x1bdc0f540138002) (w 0x157405280010162 0xee04b80188073 0x96c010803706a9 0x7ec0e9805101d2))) (q (q (w 0x440394021843e 0x13f404584ad043e 0x1f3422b82a9016e 0x129c25c801f0bfa) (w 0x12d201bc01b0ace 0x92419583890a3a 0xb6418282b505e2 0x1064232825d053a)) (q (w 0x13e4284850309fe 0xf9c27e8097082e 0xbe008802e807f 0x6440de83b50051) (w 0x22c29281fd02fa 0xbc25581210032 0xdc01f84ad043e 0x159c25384af0972))))) (q (q (q (q (w 0xd43e640198036 0x8dc030820103a2 0x3425683fb0d1a 0x13f416d80950126) (w 0x12542f480b70176 0x119c22082a908a2 0x18cc229847108ca 0x6c00c84bb05e6)) (q (w 0x1a3a00cc4af0972 0x7740ca8197057e 0x177425382ed0cce 0x6c25680970122) (w 0x33c2c14029856e 0x440c786710bce 0x49c0e5802902d2 0xa63bb807d03a2))) (q (q (w 0x129c28282fb0f3d 0x178c048829d0546 0x12d40168361095a 0x6c15b802904aa) (w 0x12a2014c4af0972 0xca421780dd0416 0x12b41ff811b0406 0x394369402d8aba)) (q (w 0xfec012800901d6 0x49c0e58135005a 0x12e40e881d703aa 0x20403f877700fa) (w 0x11c4100861a8013 0xa74153830901e2 0x95425a83610bc6 0x12e400d80290012)))) (q (q (w 0xc6416b4025895e 0xbcc15b83b70056 0x18cc232847908a2 0x7e4008852c8053) (w 0xcc06384ad094e 0x9425d80290012 0x31400c807d0eee 0x12bc1a184b90036)) (w 0x13 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(1,616566985978876829631472066685),(2,16711606407),(4,16644923584),(5,623994324019820509842872213536),(7,16711491698),(9,614091105900297058034598142066),(10,396361852554584086),(11,8486322025807343861928),(13,89),(14,16980123835),(15,626434234127593251089783455766),(16,626470506182272231908668784754),(17,126039851265291476894408730),(19,1072090530547068366416802660358),(20,4612231017211332591648),(21,4243228574594965897248),(23,1139513522344140914),(24,76171514199737919440044079),(28,614091105900297056385062264946),(29,299615947139813743597979959318),(30,1085496716369977517),(31,626468688734930303140673880086),(34,68723839295535),(36,11438269385983366930464),(37,9187537021625127247986),(39,1053969318679650418),(42,1058448728514576526),(43,1085494518957334697),(51,74962293083605374416052384),(54,1040432131384664214),(56,12013723782),(58,1121528812326428718),(59,8892384591956231446653),(60,116010826260627),(61,16711688225),(65,2039841),(67,1491095),(70,1121525515335147634),(78,9187518980838674210931),(79,115461137539186),(80,7121294479101243842615),(81,11677261839),(84,127005741146135),(85,12617973793),(89,136905640812658),(96,134154512908402),(97,1179681),(102,1237131),(112,1139547611097555148),(130,842272646657925267),(132,15705333875),(136,9187564028380424085618),(137,8671005642625155195053),(144,136352328237113),(148,106115489857681),(152,9335137989765522325661),(153,136905641074802),(157,1878069771741134907),(164,15436898419),(169,1121511768218574962),(171,9187564043225643262066),(177,1121515066753458290),(185,132506654679185),(194,1121511768487010418),(196,9335174026812368273522),(206,9187564043225642999922),(207,106114483200033),(221,869295894494945425),(226,1121515067424546930),(227,1121523863517569138),(266,1139547609687826589),(268,1139513522210095258),(273,1139547607875911861),(277,396361849333006350),(313,132506923581645),(336,1121523862846480534),(337,16174973137),(340,3547423),(385,193522435817552),(397,517962339618914326),(398,1117025212095135911),(419,126035128903324304725999698),(435,1085468677548400809),(469,544998783004926007),(510,571996609764109550677930729494),(534,3547447),(544,3547457),(545,5906030621),(552,3383639),(553,517964540588326934),(638,157234122457110),(649,157234122645536),(650,1966183),(659,136904768463029),(660,98967926145057),(661,238048227098646),(663,414379549733240864),(672,1040432131183337622),(683,1085473625686343855),(684,1425515),(691,5905817622),(702,8633918497494601515146),(715,96218677321870),(722,139104932995265),(746,1121528813870252205),(750,414379549732896794),(772,138554170458236),(776,9187564045425672847533),(793,193522435817504),(796,1917041),(799,1139547609687883957),(802,1966314),(803,1121530462466449589),(807,1139544862318362829),(813,1139547610493149365),(819,1139539913106366621),(824,8523238036351483216022),(827,1777869),(845,14564352146),(856,1040432681274695830),(880,1058470170803527855),(887,562998335892742161),(888,134702725259445),(897,1139544862318485692),(914,8892389088408227872910),(934,11807033199941621514272),(935,1277985),(946,1040432681274720431),(949,1121523314097250473),(955,1490967),(971,1121530463808970936),(974,1040455770549117094),(977,132506721984657),(985,129206173704365),(998,136351656190009),(1015,1572897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2048901,get4 s2048901 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2048901 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xfc1d580230829 0x6c3bb8513012e 0x12b400084ab0972 0x4a2008c009003a) (w 0x2f43a780c30452 0x30a008c0090022 0xa405080bd0252 0x4425d83430972)) (q (w 0x12ac00d8443094e 0x28a00cc0090002 0x22c256802700aa 0x13f416d8041001a) (w 0xaa422880bb016e 0x36319847108ca 0x9140dd82210a51 0x12d2011c0bd0156))) (q (q (w 0x1e8c1ec83030712 0x4ec07f848908ce 0x84c11084ad01b2 0x8c0e881290402) (w 0x3405e80c3033e 0x1ddc22184a70032 0x425580110976 0x2625c801b0012)) (q (w 0x12c41b381310ec9 0xde41bf8559096a 0x7443e684a705da 0x6c00f856708a6) (w 0x31400484b30972 0x2a40f586b08023 0x156425a84b100ae 0x1f43bb837906fe)))) (q (q (q (w 0x42425784b30022 0xd1c23340118012 0x6c15b82f30c66 0x12e41db80090966) (w 0x12bc00884bb018a 0x2401780128023 0xec01084ac8027 0x4c2558121010e)) (q (w 0x12e400d8567094e 0x156425780c50022 0xdfc2588379096a 0x1502009c0090966) (w 0x4c03e87770072 0xdfc2ac84b50962 0x4400484b306f2 0x484024874c8027))) (q (q (w 0x10b4258804f0956 0x11c41bf84410552 0x24259801b0c66 0x4c25d8011095e) (w 0x2842ab40118fde 0x110c1fe84a703a2 0x12c40b2879d063a 0xde41bf8559096a)) (q (w 0x12ac25984b90036 0x43bb80090212 0x74401d40138022 0x7411484ad047e) (w 0x15640b280130972 0x129c3bb8379096a 0x24259801b0886 0x4e00880010956))))) (q (q (q (q (w 0x1dc238852b0959 0x1ddc00984bb0c66 0x6c1bc8559096a 0x4400080090966) (w 0x19c15580c28027 0x12cc1bc8559096a 0x2f400880010012 0x1e434d40098026)) (q (w 0x240b1815303b6 0x1e5c09982a28023 0x1c43b240138baa 0x1e5c005401980da) (w 0x414378857d0432 0x214066806f06fa 0x61c00c86710952 0x2e004800503b6))) (q (q (w 0xc7c08487b30c21 0x165a00fc291051e 0x43c06c876b0532 0x140ed80188043) (w 0x2cc3278110800b 0x191c38140198c7e 0x6600480b30032 0x88a00ec01d0975)) (q (w 0x1912011c00903c6 0x2400085a50312 0x128437784d8804b 0x5d425483830062) (w 0xb0c11f8557030a 0x9a419e82e50222 0x71c0f180230cee 0x3c000801b038a)))) (q (q (q (w 0xc1cc40238012 0x5c089812b0c12 0xe0b585a50002 0x12a425680450975) (w 0x24002800b0cb6 0x18fc25d400581ae 0x1ddc22982ed05e6 0x6c0048527000a)) (q (w 0x12ec10a84a6800b 0xac17682f305ea 0x1419684b506f2 0x1600d83150012) (w 0x8ac021829d00e9 0x5cc3bb849d002a 0x2e004801b013a 0x2c06c801f0ba9))) (q (q (w 0x12b2005c009065a 0x2743bb80210636 0x12ec253866701b2 0xac17682f305ea) (w 0xdf41bc84a90966 0xadc002800b096a 0x1fbc25780090036 0xa843bb4005862a)) (q (w 0x12b2005c00900fa 0x177413780970dc2 0x38425d40158a5e 0x12cc00a827305e6) (w 0x241c1837f0952 0x12c40a4801b056e 0x12c428a87ef000a 0x70c0604005800a)))))) (q (q (q (q (w 0xc9c09981570586 0x17540f382910546 0x2419680d90026 0x9dc12b829a8027) (w 0x1c17282a30082 0xacc34d82c30456 0x2c3cb8677013e 0x4c059808d033a)) (q (w 0x1400787ef0036 0x18e2003c009065a 0x12d40028009011a 0x12c259400b800e) (w 0x3641be83790952 0x24002800f0016 0x12d2003c007096a 0x3425d837b0032))) (q (q (w 0x12ac3bb837f0966 0x143f7801b0022 0xf2005c0070962 0x12d42598725052e) (w 0xe0c1bd837f0952 0x14007800b01b2 0x1600384b10012 0xc6c179801d0959)) (q (w 0x6c03d877708a6 0x1e00280010012 0x144c25a80770959 0x12cc15483790ab2) (w 0x12ec319800d08e2 0x12ac00d8777004a 0x600380050002 0x36425480030969)))) (w 0x12c4011838306f6 0x1c00780050002 0x480830012 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h55 h59 h61 h76 h95 h103 h111 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u47 := (R u111 Z2382 111)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u43 := (R (R (R Z3929 u12 12) u76 76) u107 107)
  have u45 := (R (R (R Z3930 u12 12) u76 76) u109 109)
  have u48 := (R (R (R Z3931 u12 12) u76 76) u112 112)
  have good : Claims4 f s2048901 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1500,Z3325,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u43 (R u15 Z530 15) 43),(R u98 Z1932 98),Z3841,(R u43 (R u15 Z530 15) 43)⟩,⟨(R u82 Z1012 82),(R u48 Z2448 48),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1256 u17 17),(R u63 (R u55 Z2821 55) 63),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨Z139,Z1538,Z3495,Z139⟩,⟨Z694,(R Z2034 u39 39),Z3912,Z694⟩,⟨(R u18 Z1094 18),(R (R Z2642 u119 119) u123 123),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u18 Z1297 18),(R (R Z2933 u59 59) u61 61),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z300,(R (R Z1655 u95 95) u128 128),Z3619,Z300⟩,⟨(R u48 (R u15 Z781 15) 48),(R u34 Z2131 34),Z3955,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u55 Z1148 55),(R Z2699 u114 114),(R u55 Z1148 55),(R u55 Z1148 55)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2995,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z405,(R u98 Z1827 98),Z3741,Z405⟩,⟨Z951,(R u48 (R u43 Z2228 43) 48),Z4153,Z951⟩,⟨Z1215,Z2781,Z1215,Z1215⟩,⟨Z1429,(R (R Z3119 u123 123) u128 128),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1510,Z3337,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),(R u98 Z1943 98),Z3859,(R (R (R Z563 u76 76) u79 79) u107 107)⟩,⟨Z1057,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z1057,Z1057⟩,⟨Z1264,(R u55 Z2865 55),Z1264,Z1264⟩⟩,⟨⟨(R u1 Z207 1),Z1542,Z3575,(R u1 Z207 1)⟩,⟨Z713,(R u103 Z2044 103),(R (R Z3922 u12 12) u76 76),Z713⟩,⟨(R u82 Z1108 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u82 Z1319 82),Z2948,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z332,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3644,Z332⟩,⟨Z817,(R u98 Z2152 98),Z3960,Z817⟩,⟨(R (R Z1179 u95 95) u119 119),Z2710,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3004,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1839 98),Z3760,(R u1 Z423 1)⟩,⟨Z962,(R (R (R u45 Z2299 45) u47 47) u61 61),Z4158,Z962⟩,⟨Z1222,Z2788,Z1222,Z1222⟩,⟨(R Z1444 u76 76),(R (R Z3198 u61 61) u64 64),(R Z1444 u76 76),(R Z1444 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1528,Z3458,(R u65 Z117 65)⟩,⟨(R u45 Z628 45),(R u111 (R u103 Z1989 103) 111),Z3868,(R u45 Z628 45)⟩,⟨Z1065,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1065,Z1065⟩,⟨Z1274,Z2897,Z1274,Z1274⟩⟩,⟨⟨(R u65 Z231 65),Z1551,Z3591,(R u65 Z231 65)⟩,⟨Z720,(R Z2063 u112 112),(R (R Z3934 u12 12) u76 76),Z720⟩,⟨(R u82 Z1119 82),Z2680,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u82 Z1329 82),(R Z2962 u123 123),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u103 Z345 103),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3716,(R u103 Z345 103)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2161 98),Z4033,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1184,Z2736,Z1184,Z1184⟩,⟨Z1394,(R Z3016 u114 114),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1875 u33 33) u39 39),Z3764,(R u65 Z446 65)⟩,⟨(R Z967 u81 81),(R u48 (R u45 Z2331 45) 48),Z4162,(R Z967 u81 81)⟩,⟨Z1226,Z2799,Z1226,Z1226⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3224 u125 125) u128 128),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1533,Z3465,(R u65 Z127 65)⟩,⟨Z650,(R u111 (R u103 Z2002 103) 111),Z3879,Z650⟩,⟨(R Z1074 u81 81),(R u55 Z2606 55),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z1285 u81 81),(R (R Z2907 u119 119) u128 128),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1631 u31 31) u64 64),Z3614,(R u65 Z239 65)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2100,(R (R Z3938 u12 12) u76 76),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u55 Z1133 55),Z2691,(R u55 Z1133 55),(R u55 Z1133 55)⟩,⟨Z1341,(R Z2989 u50 50),Z1341,Z1341⟩⟩,⟨⟨Z395,(R u103 Z1779 103),Z3733,Z395⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R u43 Z2193 43) u47 47) u59 59),Z4059,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1211,(R (R Z2750 u119 119) u125 125),Z1211,Z1211⟩,⟨Z1421,(R (R Z3096 u59 59) u64 64),Z1421,Z1421⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1906 34),Z3833,(R u65 Z452 65)⟩,⟨(R u82 Z1000 82),(R u48 Z2345 48),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1231,(R u63 (R u55 Z2808 55) 63),Z1231,Z1231⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3229 u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1502,Z3327,(R u65 Z24 65)⟩,⟨(R u43 (R u15 Z531 15) 43),(R u98 Z1936 98),Z3848,(R u43 (R u15 Z531 15) 43)⟩,⟨Z1023,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z1023,Z1023⟩,⟨(R Z1259 u17 17),(R u63 (R u55 Z2824 55) 63),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1539,Z3553,(R (R Z191 u66 66) u76 76)⟩,⟨Z695,(R u103 Z2040 103),Z3914,Z695⟩,⟨(R u18 Z1095 18),(R Z2643 u119 119),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u18 Z1303 18),(R (R Z2935 u59 59) u61 61),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1656 u95 95) u128 128),Z3620,(R u15 Z308 15)⟩,⟨(R u48 (R u15 Z786 15) 48),(R u98 Z2145 98),Z3956,(R u48 (R u15 Z786 15) 48)⟩,⟨Z1156,Z2700,Z1156,Z1156⟩,⟨Z1369,Z2997,Z1369,Z1369⟩⟩,⟨⟨(R u1 Z408 1),(R u98 Z1828 98),Z3756,(R u1 Z408 1)⟩,⟨Z952,(R u48 (R u43 Z2229 43) 48),Z4154,Z952⟩,⟨Z1216,Z2782,Z1216,Z1216⟩,⟨Z1433,(R (R Z3120 u123 123) u128 128),Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1513,Z3339,(R u1 Z99 1)⟩,⟨Z618,(R u98 Z1948 98),Z3860,Z618⟩,⟨Z1058,Z2488,Z1058,Z1058⟩,⟨Z1265,(R u55 Z2866 55),Z1265,Z1265⟩⟩,⟨⟨(R u1 Z212 1),Z1545,Z3578,(R u1 Z212 1)⟩,⟨Z717,(R u103 Z2047 103),(R (R Z3923 u12 12) u76 76),Z717⟩,⟨(R u82 Z1109 82),Z2647,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u82 Z1322 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u103 Z333 103),(R u98 Z1735 98),Z3651,(R u103 Z333 103)⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u98 Z2154 98),Z4028,(R (R (R Z825 u76 76) u79 79) u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u55 Z2712 55),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3010,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1840 98),Z3761,(R u65 Z434 65)⟩,⟨Z963,(R (R (R u45 Z2300 45) u47 47) u61 61),Z4159,Z963⟩,⟨Z1223,Z2793,Z1223,Z1223⟩,⟨(R Z1446 u76 76),(R (R Z3200 u61 61) u64 64),(R Z1446 u76 76),(R Z1446 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1529,Z3460,(R u65 Z118 65)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u103 Z1991 103),Z3873,(R u45 (R u15 Z631 15) 45)⟩,⟨Z1069,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1069,Z1069⟩,⟨Z1277,Z2898,Z1277,Z1277⟩⟩,⟨⟨(R u65 Z232 65),Z1606,Z3595,(R u65 Z232 65)⟩,⟨Z722,Z2064,(R (R Z3935 u12 12) u76 76),Z722⟩,⟨(R u82 Z1120 82),Z2681,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u82 Z1332 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z363,Z1746,Z3719,Z363⟩,⟨(R u82 Z906 82),(R u98 Z2163 98),Z4034,(R u82 Z906 82)⟩,⟨Z1187,Z2745,Z1187,Z1187⟩,⟨Z1401,Z3087,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z447 65),(R u103 Z1881 103),Z3813,(R u65 Z447 65)⟩,⟨(R u18 Z981 18),(R u48 (R u45 Z2332 45) 48),Z4163,(R u18 Z981 18)⟩,⟨Z1227,(R Z2802 u114 114),Z1227,Z1227⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z3225 u125 125) u128 128),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1534,Z3467,(R u65 Z128 65)⟩,⟨Z652,(R (R u103 Z2007 103) u119 119),Z3881,Z652⟩,⟨Z1076,Z2624,Z1076,Z1076⟩,⟨(R Z1286 u81 81),(R (R Z2909 u119 119) u128 128),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z287,Z1643,Z3615,Z287⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R Z3939 u12 12) u76 76),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1135,Z2693,Z1135,Z1135⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2990 u50 50),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z399,(R u103 Z1791 103),Z3735,Z399⟩,⟨Z917,(R (R (R u43 Z2195 43) u47 47) u59 59),Z4060,Z917⟩,⟨Z1212,(R (R Z2752 u119 119) u125 125),Z1212,Z1212⟩,⟨Z1424,Z3112,Z1424,Z1424⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R u34 Z1911 34),Z3835,(R (R Z507 u66 66) u76 76)⟩,⟨(R u82 Z1007 82),Z2374,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1234,(R u63 (R u55 Z2811 55) 63),Z1234,Z1234⟩,⟨(R (R Z1496 u95 95) u125 125),Z3317,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1504,Z3333,(R u65 Z25 65)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R u98 Z1937 98),Z3854,(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨Z1051,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z1051,Z1051⟩,⟨(R Z1260 u17 17),(R u55 Z2862 55),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z194,Z1540,Z3560,Z194⟩,⟨Z701,(R u103 Z2041 103),Z3917,Z701⟩,⟨(R u82 Z1103 82),(R Z2644 u123 123),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u18 Z1306 18),(R (R Z2938 u59 59) u61 61),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1657 u95 95) u128 128),Z3635,(R u15 Z314 15)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u98 Z2148 98),Z3957,(R u48 (R u15 Z787 15) 48)⟩,⟨Z1158,(R u55 Z2703 55),Z1158,Z1158⟩,⟨Z1370,Z2998,Z1370,Z1370⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1836 98),Z3758,(R u1 Z417 1)⟩,⟨Z960,(R (R (R Z2271 u76 76) u107 107) u112 112),Z4155,Z960⟩,⟨Z1217,Z2783,Z1217,Z1217⟩,⟨Z1438,(R (R Z3122 u123 123) u128 128),Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1516,Z3341,(R u1 Z101 1)⟩,⟨(R u15 Z621 15),(R u98 Z1950 98),Z3861,(R u15 Z621 15)⟩,⟨Z1063,Z2525,Z1063,Z1063⟩,⟨Z1268,(R u55 Z2869 55),Z1268,Z1268⟩⟩,⟨⟨(R u65 Z225 65),Z1546,Z3579,(R u65 Z225 65)⟩,⟨Z718,Z2053,(R (R Z3924 u12 12) u76 76),Z718⟩,⟨(R u82 Z1113 82),Z2678,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u82 Z1323 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u103 Z336 103),(R u98 Z1736 98),Z3670,(R u103 Z336 103)⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u98 Z2157 98),Z4029,(R (R (R Z826 u76 76) u79 79) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2732,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3013 u114 114),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1841 98),Z3762,(R u65 Z437 65)⟩,⟨(R Z964 u81 81),Z2329,Z4160,(R Z964 u81 81)⟩,⟨Z1224,Z2794,Z1224,Z1224⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3201 u61 61) u64 64),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1530,Z3462,(R u65 Z125 65)⟩,⟨(R u45 (R u15 Z633 15) 45),(R u111 (R u103 Z1993 103) 111),Z3874,(R u45 (R u15 Z633 15) 45)⟩,⟨(R Z1070 u81 81),Z2594,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1280,Z2901,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1629 u31 31) u64 64),Z3596,(R u65 Z237 65)⟩,⟨Z723,(R u45 (R u43 Z2065 43) 45),(R (R Z3936 u12 12) u76 76),Z723⟩,⟨(R u82 Z1121 82),Z2682,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u82 Z1334 82),Z2965,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z387,(R (R Z1769 u33 33) u39 39),Z3722,Z387⟩,⟨(R u82 Z907 82),(R u43 Z2174 43),Z4035,(R u82 Z907 82)⟩,⟨Z1191,(R (R Z2747 u119 119) u125 125),Z1191,Z1191⟩,⟨Z1407,(R (R Z3092 u59 59) u64 64),Z1407,Z1407⟩⟩,⟨⟨(R u65 Z449 65),(R u103 Z1894 103),Z3816,(R u65 Z449 65)⟩,⟨(R u82 Z997 82),(R u48 (R u45 Z2333 45) 48),Z4164,(R u82 Z997 82)⟩,⟨Z1228,(R Z2804 u114 114),Z1228,Z1228⟩,⟨Z1478,(R (R Z3226 u125 125) u128 128),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1535,Z3488,(R u65 Z129 65)⟩,⟨(R (R Z666 u79 79) u109 109),Z2011,(R (R Z3895 u12 12) u76 76),(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z1083 18),Z2630,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1288,(R (R Z2910 u119 119) u128 128),Z1288,Z1288⟩⟩,⟨⟨(R Z296 u66 66),Z1646,Z3616,(R Z296 u66 66)⟩,⟨Z777,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3945,Z777⟩,⟨(R u55 Z1139 55),(R Z2696 u114 114),(R u55 Z1139 55),(R u55 Z1139 55)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2992,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z402,(R u34 Z1800 34),Z3737,Z402⟩,⟨Z948,Z2223,Z4061,Z948⟩,⟨Z1213,Z2753,Z1213,Z1213⟩,⟨Z1425,Z3113,Z1425,Z1425⟩⟩,⟨⟨Z512,(R u34 Z1912 34),Z3837,Z512⟩,⟨(R u82 Z1009 82),Z2375,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1235,(R u63 (R u55 Z2815 55) 63),Z1235,Z1235⟩,⟨(R (R Z1497 u95 95) u125 125),Z3318,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1509,Z3335,(R u65 Z28 65)⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),(R u98 Z1942 98),Z3858,(R (R (R Z561 u76 76) u79 79) u107 107)⟩,⟨Z1053,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z1053,Z1053⟩,⟨Z1262,(R u55 Z2863 55),Z1262,Z1262⟩⟩,⟨⟨(R u1 Z205 1),Z1541,Z3572,(R u1 Z205 1)⟩,⟨Z710,(R u103 Z2043 103),(R (R Z3918 u12 12) u76 76),Z710⟩,⟨(R u82 Z1107 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u82 Z1316 82),Z2947,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u15 Z317 15),(R u34 Z1719 34),Z3639,(R u15 Z317 15)⟩,⟨(R u48 Z793 48),(R u98 Z2151 98),Z3959,(R u48 Z793 48)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2706,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1381,Z3003,Z1381,Z1381⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1837 98),Z3759,(R u1 Z421 1)⟩,⟨Z961,(R (R (R u45 Z2297 45) u47 47) u61 61),Z4157,Z961⟩,⟨Z1218,Z2787,Z1218,Z1218⟩,⟨(R Z1441 u76 76),Z3177,(R Z1441 u76 76),(R Z1441 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1527,Z3452,(R u1 Z103 1)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u111 (R u103 Z1986 103) 111),Z3866,(R u45 (R u15 Z622 15) 45)⟩,⟨Z1064,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1064,Z1064⟩,⟨Z1273,(R Z2885 u64 64),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z227 65),Z1547,Z3589,(R u65 Z227 65)⟩,⟨Z719,Z2056,(R (R Z3925 u12 12) u76 76),Z719⟩,⟨(R u82 Z1115 82),Z2679,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u82 Z1325 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u103 Z342 103),(R u98 Z1739 98),Z3691,(R u103 Z342 103)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u98 Z2160 98),Z4030,(R (R (R Z828 u76 76) u79 79) u112 112)⟩,⟨Z1182,Z2733,Z1182,Z1182⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3015 u114 114),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z1852,Z3763,(R u65 Z443 65)⟩,⟨(R Z966 u81 81),(R u48 (R u45 Z2330 45) 48),Z4161,(R Z966 u81 81)⟩,⟨Z1225,Z2795,Z1225,Z1225⟩,⟨(R (R Z1470 u31 31) u61 61),Z3220,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1532,Z3463,(R u65 Z126 65)⟩,⟨(R u45 (R u15 Z634 15) 45),(R u111 (R u103 Z1999 103) 111),Z3875,(R u45 (R u15 Z634 15) 45)⟩,⟨(R Z1072 u81 81),Z2597,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z1282 u81 81),(R (R Z2906 u119 119) u128 128),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1630 u31 31) u64 64),Z3613,(R u65 Z238 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u45 (R u43 Z2076 43) 45),(R (R Z3937 u12 12) u76 76),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1129,Z2690,Z1129,Z1129⟩,⟨Z1337,Z2966,Z1337,Z1337⟩⟩,⟨⟨Z388,(R u103 Z1778 103),Z3724,Z388⟩,⟨(R u82 Z910 82),(R (R (R u43 Z2191 43) u47 47) u59 59),Z4046,(R u82 Z910 82)⟩,⟨Z1210,(R (R Z2748 u119 119) u125 125),Z1210,Z1210⟩,⟨Z1412,(R (R Z3094 u59 59) u64 64),Z1412,Z1412⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1903 u97 97) u109 109),Z3829,(R u65 Z450 65)⟩,⟨(R u82 Z998 82),(R u45 Z2339 45),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1229,(R Z2805 u114 114),Z1229,Z1229⟩,⟨Z1490,(R (R Z3227 u125 125) u128 128),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1536,Z3491,(R u65 Z130 65)⟩,⟨(R (R Z670 u79 79) u109 109),(R u48 Z2031 48),Z3903,(R (R Z670 u79 79) u109 109)⟩,⟨(R u18 Z1089 18),(R (R Z2641 u119 119) u123 123),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u18 Z1290 18),Z2912,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1654 u95 95) u128 128),Z3618,(R Z298 u66 66)⟩,⟨(R u15 Z780 15),(R u34 Z2122 34),Z3946,(R u15 Z780 15)⟩,⟨(R u55 Z1145 55),(R Z2697 u114 114),(R u55 Z1145 55),(R u55 Z1145 55)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2994,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z404,(R u34 Z1802 34),Z3739,Z404⟩,⟨Z950,(R u48 (R u43 Z2224 43) 48),Z4075,Z950⟩,⟨Z1214,(R Z2776 u50 50),Z1214,Z1214⟩,⟨Z1427,(R (R Z3118 u123 123) u128 128),Z1427,Z1427⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R u34 Z1924 34),Z3840,(R u43 (R u15 Z525 15) 43)⟩,⟨(R u82 Z1011 82),(R (R Z2377 u109 109) u112 112),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1248,(R u63 (R u55 Z2817 55) 63),Z1248,Z1248⟩,⟨(R (R Z1499 u95 95) u125 125),Z3319,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
