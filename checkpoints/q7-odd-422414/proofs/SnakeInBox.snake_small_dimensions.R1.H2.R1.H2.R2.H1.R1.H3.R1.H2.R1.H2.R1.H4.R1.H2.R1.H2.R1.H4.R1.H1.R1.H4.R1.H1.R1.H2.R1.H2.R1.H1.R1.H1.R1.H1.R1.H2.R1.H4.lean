import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1295951 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8707709976289488486540) (lf 120960977551514) (lf 113259361976336)) (node (lf 113810124972175) (lf 1515671) (lf 129758144315562) (lf 1335382)) (node (lf 32437539397643) (lf 1876173) (lf 3326211) (lf 128657491050586)) (node (lf 1400995) (lf 1712209) (lf 3408215) (lf 1400995))) (node (node (lf 10134610055) (lf 1450033) (lf 6376087639) (lf 10201096216)) (node (lf 82209907429036952849055752) (lf 11584834534455804051498) (lf 62129722695761) (lf 11677646894)) (node (lf 120409073868947) (lf 7047159881) (lf 3473695) (lf 983141)) (node (lf 10846892702916925472774) (lf 132505178595473) (lf 3359079) (lf 10846892702916925472774))) (node (node (lf 5033385995) (lf 11879686289) (lf 106994141370980030466244642) (lf 113260167282716)) (node (lf 14161207443) (lf 12685107357) (lf 2007157) (lf 15369453626)) (node (lf 86441664369572614550798350) (lf 129207314800843) (lf 3522863) (lf 86441664369572614550798350)) (node (lf 11879653513) (lf 7852499029) (lf 3457393) (lf 11879653513))) (node (node (lf 17043571204107) (lf 1482805) (lf 66527500755017) (lf 10603905054)) (node (lf 10671562903) (lf 12685090977) (lf 16376496348) (lf 128656685744206)) (node (lf 53328528777241) (lf 14832771277) (lf 3195205) (lf 53328528777241)) (node (lf 6862972516324592599178) (lf 66526426882073) (lf 3187075) (lf 6862972516324592599178)))) (node (node (node (lf 1204363) (lf 11142112670088899674150) (lf 53332555817037) (lf 15369109520)) (node (lf 113811198697611) (lf 1515577) (lf 62129722712109) (lf 1335392)) (node (lf 50031738740763) (lf 56630151028807) (lf 3482023) (lf 827488)) (node (lf 1384611) (lf 62127843434513) (lf 3359067) (lf 1384611))) (node (node (lf 13355901063) (lf 62125695688721) (lf 6376054815) (lf 10201333784)) (node (lf 114909770817679) (lf 11584834533905444192282) (lf 13577380161131920359472) (lf 15369355310)) (node (lf 33537051025421) (lf 15638077641) (lf 3195173) (lf 933990)) (node (lf 11342766215) (lf 1080978823225868432) (lf 3506535) (lf 11342766215))) (node (node (lf 13624270987) (lf 16174686377) (lf 893029) (lf 15369207836)) (node (lf 15944596496403) (lf 12685107357) (lf 16443416757) (lf 12483182650)) (node (lf 88521357582479) (lf 981897982156300426) (lf 3326259) (lf 88521357582479)) (node (lf 8560118009301034123400) (lf 48934106587159) (lf 3359091) (lf 8560118009301034123400))) (node (node (lf 43431850270727) (lf 7852204085) (lf 108807751488355205353373736) (lf 15369224222)) (node (lf 711652314142883974) (lf 12617973920) (lf 1056863) (lf 14630469718)) (node (lf 10805829789) (lf 1695823) (lf 3211591) (lf 10805829789)) (node (lf 8633913991695749628042) (lf 14564360344) (lf 3383707) (lf 8633913991695749628042)))) (node (node (node (lf 1105927) (lf 97318524510375) (lf 14832853205) (lf 9664610320)) (node (lf 113811198828687) (lf 1515701) (lf 132507057873069) (lf 16107044899)) (node (lf 120407194837147) (lf 56630687883271) (lf 3375377) (lf 16107044960)) (node (lf 1876137) (lf 62128917192777) (lf 3318163) (lf 1876137))) (node (node (lf 22541666230281) (lf 11216124826914660876304) (lf 53332555735073) (lf 128653061865496)) (node (lf 1812127763) (lf 103366643826858) (lf 132506990543024) (lf 11677876270)) (node (lf 121506840682651) (lf 43435877294091) (lf 3162407) (lf 16107061360)) (node (lf 3288670247) (lf 50033618214931) (lf 3391851) (lf 3288670247))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 1941733) (lf 10469916700)) (node (lf 47830433718291) (lf 1548461) (lf 66528306077753) (lf 786499)) (node (lf 87971601760398) (lf 7315497035) (lf 3440955) (lf 87971601760398)) (node (lf 90067113590792198824411146) (lf 12617996333166656897046) (lf 3178869) (lf 90067113590792198824411146))) (node (node (lf 25840603750411) (lf 12685090997) (lf 1925227) (lf 10604134430)) (node (lf 6789122479188201341064) (lf 614467) (lf 8658034801) (lf 835670)) (node (lf 10805813393) (lf 114912858300615) (lf 3359055) (lf 10805813393)) (node (lf 7315365933) (lf 12765570287955625001034) (lf 3506559) (lf 7315365933)))) (node (node (node (lf 2617434119) (lf 96768768688294) (lf 6510338139) (lf 10200834072)) (node (lf 82208726765350394861289480) (lf 12416524441) (lf 16175177901) (lf 1335416)) (node (lf 120407194820755) (lf 13826056326) (lf 3522845) (lf 15705350250)) (node (lf 1026919682631073954) (lf 132505178595533) (lf 3490145) (lf 1026919682631073954))) (node (node (lf 900812294115631238) (lf 97318524493969) (lf 106390194929471084095471648) (lf 86871887822876)) (node (lf 10134659219) (lf 1548349) (lf 64329148555315) (lf 12482953274)) (node (lf 8117414157133615890572) (lf 99739700883462732043010058) (lf 3408175) (lf 8117414157133615890572)) (node (lf 7046766601) (lf 120410819158163) (lf 3244397) (lf 7046766601))) (node (node (lf 918828891648401546) (lf 12550840499) (lf 1612345848116068390) (lf 95668115193886)) (node (lf 47830836371463) (lf 4228341807) (lf 13872528070710125068344) (lf 119860592590926)) (node (lf 53328528793629) (lf 7315496973) (lf 3162431) (lf 53328528793629)) (node (lf 102816082649227) (lf 53332287348809) (lf 3424633) (lf 102816082649227))) (node (node (lf 113809185431691) (lf 12416606375) (lf 1630361895557480490) (lf 12482723875)) (node (lf 17044376608779) (lf 1679561) (lf 3187075) (lf 983126)) (node (lf 352291) (lf 114363102478534) (lf 3490127) (lf 352291)) (node (lf 15906218155) (lf 121510733373595) (lf 86871082516496) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 1433647) (lf 120410617757850) (lf 9664380944)) (node (lf 113811198713999) (lf 1466519) (lf 129207784521898) (lf 14630469667)) (node (lf 50031738724379) (lf 1876181) (lf 3350935) (lf 131956025983066)) (node (lf 1466531) (lf 62127843434573) (lf 3424599) (lf 1466531))) (node (node (lf 11208351879) (lf 26941189365777) (lf 6376087631) (lf 113259898847256)) (node (lf 114908697059469) (lf 11584834534455804051482) (lf 13577380161132188991568) (lf 119858445107246)) (node (lf 8043492070650799079562) (lf 99135754527527676485877768) (lf 3490079) (lf 1876088)) (node (lf 10847144904496058220550) (lf 941365585509941392) (lf 3408231) (lf 10847144904496058220550))) (node (node (lf 5033517067) (lf 16174686381) (lf 15302680738) (lf 10469687324)) (node (lf 12013756563) (lf 1548475) (lf 66528306159701) (lf 12483084346)) (node (lf 86441664369572614550765582) (lf 120410416439435) (lf 3211569) (lf 86441664369572614550765582)) (node (lf 15637815465) (lf 16443416787) (lf 3482023) (lf 15637815465))) (node (node (lf 25839664226315) (lf 3825639475) (lf 66527500754985) (lf 119857371365406)) (node (lf 10268893319) (lf 12685025441) (lf 16376496316) (lf 131955220676686)) (node (lf 53328528777233) (lf 15906513101) (lf 3227973) (lf 53328528777233)) (node (lf 8633913991695816810658) (lf 66526963769429) (lf 3219847) (lf 8633913991695816810658)))) (node (node (node (lf 1335435) (lf 11142112670088899674126) (lf 53332555816989) (lf 9664512016)) (node (lf 96217938911367) (lf 66524279119897) (lf 13429720636300764741676) (lf 1876131)) (node (lf 85232590957988797898440714) (lf 56630687899719) (lf 3514795) (lf 1876064)) (node (lf 1482915) (lf 62128917192781) (lf 3391835) (lf 1482915))) (node (node (lf 13356032135) (lf 62125695672337) (lf 6375989279) (lf 10201374744)) (node (lf 114910844690577) (lf 103916399648939) (lf 132507057660081) (lf 11677777966)) (node (lf 85835946946058649289785356) (lf 8560262142083443769480) (lf 3227941) (lf 983142)) (node (lf 11745419399) (lf 1728595) (lf 3211625) (lf 11745419399))) (node (node (lf 11476885643) (lf 132503030800529) (lf 958565) (lf 10469818396)) (node (lf 117108525670547) (lf 12685058205) (lf 134705476960436) (lf 12483231802)) (node (lf 87421577519247) (lf 1053955576194228362) (lf 3211577) (lf 87421577519247)) (node (lf 1400875) (lf 48934106488855) (lf 3391859) (lf 1400875))) (node (node (lf 25840603766799) (lf 12416622771) (lf 132506789159081) (lf 10604036126)) (node (lf 1253401) (lf 12617908384) (lf 1056831) (lf 786518)) (node (lf 10805829785) (lf 12322848423588720623686) (lf 3490121) (lf 10805829785)) (node (lf 1417261) (lf 14564262040) (lf 3408255) (lf 1417261)))) (node (node (node (lf 1543626759) (lf 97318524510351) (lf 14832853197) (lf 9664659472)) (node (lf 6420178585566483398790) (lf 1515689) (lf 15906726093) (lf 16107462768)) (node (lf 120407060603027) (lf 98530627489893313900199942) (lf 3490065) (lf 933984)) (node (lf 1482925) (lf 53331750363153) (lf 3375457) (lf 1482925))) (node (node (lf 92918464454791) (lf 11879702701) (lf 106390194929471084095537232) (lf 131951596797976)) (node (lf 3422740499) (lf 103366643826842) (lf 132506722107568) (lf 11677925422)) (node (lf 103914386186389) (lf 58829979639883) (lf 3211559) (lf 16107110512)) (node (lf 3825541159) (lf 63227757748243) (lf 3441003) (lf 3825541159))) (node (node (lf 15944059559947) (lf 63225878454323) (lf 2007269) (lf 10469965852)) (node (lf 47830836387863) (lf 1548445) (lf 70926621024345) (lf 16107044931)) (node (lf 87421510402190) (lf 6241787981) (lf 3473723) (lf 87421510402190)) (node (lf 102816082665643) (lf 12617996333166656798742) (lf 3252619) (lf 102816082665643))) (node (node (lf 25840603750407) (lf 12685058197) (lf 1630362445917470794) (lf 10604183582)) (node (lf 7969822190145161576596) (lf 680003) (lf 8658034785) (lf 15704342614)) (node (lf 10805780625) (lf 114912858300559) (lf 3408207) (lf 10805780625)) (node (lf 11879686315) (lf 12765570287955625000986) (lf 3539327) (lf 11879686315)))) (node (node (node (lf 4764917767) (lf 96768768688270) (lf 6510338135) (lf 10939990040)) (node (lf 82209907356971112272592904) (lf 1531963) (lf 15906480301) (lf 102266258800686)) (node (lf 102815008776331) (lf 1646665) (lf 3359007) (lf 16107044965)) (node (lf 1368103) (lf 114912858316945) (lf 3514795) (lf 1368103))) (node (node (lf 1138699) (lf 132503030849705) (lf 106390194929471083827036192) (lf 10940022812)) (node (lf 10403094675) (lf 33539064438813) (lf 1666395641519816786) (lf 119859250413626)) (node (lf 1302559) (lf 99740291233316286277107722) (lf 3440943) (lf 1302559)) (node (lf 11879653543) (lf 14228807826) (lf 3342701) (lf 11879653543))) (node (node (lf 918828892453707914) (lf 12148170899) (lf 1612345298024710182) (lf 102265185058846)) (node (lf 87421443301523) (lf 4228341791) (lf 13872528070709319761976) (lf 13825212494)) (node (lf 53328528793625) (lf 14027432139) (lf 3350935) (lf 53328528793625)) (node (lf 129205167055019) (lf 66526963769431) (lf 3449251) (lf 129205167055019))) (node (node (lf 87420906365063) (lf 1515699) (lf 130307900137643) (lf 12483584058)) (node (lf 32437673631771) (lf 1745097) (lf 3195139) (lf 14630518874)) (node (lf 417827) (lf 114363102478478) (lf 3539279) (lf 417827)) (node (lf 12685025453) (lf 120410684874907) (lf 10939924496) (lf 12685025453))))) (node (node (node (node (lf 1204359) (lf 26941189316623) (lf 1810525) (lf 119856431841296)) (node (lf 96217938911371) (lf 1368215) (lf 1941613) (lf 14631067738)) (node (lf 32437673615379) (lf 125358554317000) (lf 3416479) (lf 14630666330)) (node (lf 1859747) (lf 62128917192783) (lf 3473751) (lf 1859747))) (node (node (lf 13355835527) (lf 62125695688749) (lf 6376087583) (lf 10201251864)) (node (lf 97316511015049) (lf 11584834534455803985946) (lf 13577380161132188991536) (lf 11677728814)) (node (lf 8043618171440365453450) (lf 14027399367) (lf 3522847) (lf 15704342630)) (node (lf 11745435815) (lf 1080978823360118928) (lf 3424615) (lf 11745435815))) (node (node (lf 10403045515) (lf 132503030833297) (lf 827491) (lf 119857237147676)) (node (lf 14161240211) (lf 12685107381) (lf 66528306159669) (lf 128655343566906)) (node (lf 88521357615255) (lf 129206509461643) (lf 3244337) (lf 88521357615255)) (node (lf 15637881001) (lf 16443482325) (lf 3506545) (lf 15637881001))) (node (node (lf 43431850270731) (lf 4094074931) (lf 66528037642313) (lf 10603986974)) (node (lf 10671546515) (lf 12416589985) (lf 16376365244) (lf 13825359950)) (node (lf 53328528744465) (lf 14027432077) (lf 3293509) (lf 53328528744465)) (node (lf 8633859947400709554314) (lf 66526963769417) (lf 3416479) (lf 8633859947400709554314)))) (node (node (node (lf 1335443) (lf 11142112670088899641358) (lf 53332555767837) (lf 128652524994576)) (node (lf 113810124955783) (lf 66524279021593) (lf 16175177963) (lf 1335398)) (node (lf 87421711769747) (lf 56630687948871) (lf 3547567) (lf 835680)) (node (lf 1417385) (lf 53331750395921) (lf 3473755) (lf 1417385))) (node (node (lf 7305658333200028598407) (lf 62125695639569) (lf 53332555800609) (lf 15369175064)) (node (lf 6493974569610265067656) (lf 102816351084699) (lf 132506990739664) (lf 128654538260526)) (node (lf 85837127537679366701088780) (lf 1663051) (lf 3309861) (lf 131957099724906)) (node (lf 783718705347707014) (lf 63227757764691) (lf 3342697) (lf 783718705347707014))) (node (node (lf 13624369291) (lf 16174686353) (lf 1876195) (lf 128653330300956)) (node (lf 954862087519248530) (lf 1548469) (lf 70926621122665) (lf 704579)) (node (lf 87971601793174) (lf 1053962173263995018) (lf 3326265) (lf 87971601793174)) (node (lf 58827831894059) (lf 52232641470535) (lf 3424627) (lf 58827831894059))) (node (node (lf 43432789811215) (lf 12685058227) (lf 131957033566376) (lf 128653464518686)) (node (lf 31337759301641) (lf 12349472928) (lf 778303) (lf 827478)) (node (lf 10805829777) (lf 12322848423588720623630) (lf 3162443) (lf 10805829777)) (node (lf 3288703019) (lf 1794139) (lf 3441023) (lf 3288703019)))) (node (node (node (lf 2617368583) (lf 97318524477583) (lf 14832853149) (lf 85772107743256)) (node (lf 7600770206283894702214) (lf 1515673) (lf 15906726061) (lf 1335410)) (node (lf 120409073885339) (lf 113812943986823) (lf 3522833) (lf 983136)) (node (lf 1876141) (lf 62127843385361) (lf 3440993) (lf 1876141))) (node (node (lf 756688309946753158) (lf 132503030849709) (lf 106389051217826615441096736) (lf 10201481240)) (node (lf 5570224147) (lf 103366643761306) (lf 1085497268139327664) (lf 12482797626)) (node (lf 121506572230805) (lf 58829174300683) (lf 3162411) (lf 983154)) (node (lf 7046766631) (lf 63228026183699) (lf 3457387) (lf 7046766631))) (node (node (lf 24740957921293) (lf 63225878437907) (lf 1612345848116297798) (lf 10603487262)) (node (lf 47830433718279) (lf 12685058205) (lf 13872528070710125199448) (lf 983107)) (node (lf 1318945) (lf 7315529805) (lf 3506491) (lf 1318945)) (node (lf 129204361732267) (lf 1777753) (lf 3375481) (lf 129204361732267))) (node (node (lf 43433863667727) (lf 16443220149) (lf 1630362445917470762) (lf 11677319203)) (node (lf 7969822190145161576584) (lf 811075) (lf 8657969249) (lf 16107044950)) (node (lf 725166411895472272) (lf 114912858267791) (lf 3440975) (lf 725166411895472272)) (node (lf 12684992683) (lf 12765570287955624935450) (lf 83572547584016) (lf 12684992683)))) (node (node (node (lf 4765048839) (lf 96768768655502) (lf 6510338127) (lf 95667712540696)) (node (lf 82209907429036952849072140) (lf 34638576115755) (lf 8855504637150434525356) (lf 11677491246)) (node (lf 120407194820747) (lf 7047028807) (lf 3408159) (lf 16108003440)) (node (lf 56628003282983) (lf 132505178595529) (lf 3539297) (lf 56628003282983))) (node (node (lf 1812062219) (lf 11879702673) (lf 106390194929469984315408416) (lf 95667980976156)) (node (lf 14161191059) (lf 12685107381) (lf 1666395641519816754) (lf 12483035194)) (node (lf 18144022454295) (lf 120410416455883) (lf 3457327) (lf 18144022454295)) (node (lf 15637749927) (lf 1744981) (lf 3375473) (lf 15637749927))) (node (node (lf 918828892453732493) (lf 12550824083) (lf 1908841) (lf 10603749406)) (node (lf 10268893331) (lf 4228243487) (lf 16443613373) (lf 15369617486)) (node (lf 53328528793617) (lf 14832738507) (lf 3547567) (lf 53328528793617)) (node (lf 129204361715851) (lf 53332287348761) (lf 3473785) (lf 129204361715851))) (node (node (lf 113809185431687) (lf 12416508055) (lf 129758144512202) (lf 13825761358)) (node (lf 50029859676187) (lf 1876169) (lf 3227907) (lf 15369715802)) (node (lf 811043) (lf 114363102445710) (lf 3342675) (lf 811043)) (node (lf 15906250925) (lf 120960977617098) (lf 95667175669776) (lf 15906250925))))) (node (node (node (node (lf 1335431) (lf 34637770711055) (lf 53332555817045) (lf 9664462864)) (node (lf 113810124955787) (lf 101167016493206) (lf 62129722712141) (lf 786467)) (node (lf 32437673615371) (lf 1630279) (lf 3449251) (lf 14630715482)) (node (lf 10773348927599370633250) (lf 53331750412305) (lf 3490135) (lf 10773348927599370633250))) (node (node (lf 11208417415) (lf 26941189333009) (lf 6376054863) (lf 119856968712216)) (node (lf 97317584773263) (lf 11584825526706189451290) (lf 13577380161132188794928) (lf 11677769774)) (node (lf 1286173) (lf 15638012103) (lf 3178789) (lf 16107044966)) (node (lf 96218610196615) (lf 1080978823360086160) (lf 3457383) (lf 96218610196615))) (node (node (lf 11476787339) (lf 11879653521) (lf 860261) (lf 10469769244)) (node (lf 14161436819) (lf 12685107373) (lf 13724918087123332661300) (lf 131953878499386)) (node (lf 88521357615247) (lf 129207314768011) (lf 3309875) (lf 88521357615247)) (node (lf 15637749897) (lf 14832803989) (lf 3539313) (lf 15637749897))) (node (node (lf 25839664226311) (lf 7852171315) (lf 66528037642281) (lf 10604027934)) (node (lf 10671546503) (lf 12617973936) (lf 15839494332) (lf 13825409102)) (node (lf 88521357631633) (lf 15906611405) (lf 3342661) (lf 88521357631633)) (node (lf 8633913990596238000266) (lf 66526963769369) (lf 3359103) (lf 8633913990596238000266)))) (node (node (node (lf 89070240874630) (lf 11142112669538808283150) (lf 53332555702301) (lf 131951059927056)) (node (lf 113811198697607) (lf 1405154423310975000) (lf 132507057873101) (lf 15704809578)) (node (lf 87421711769739) (lf 56630151012359) (lf 3383707) (lf 15704342624)) (node (lf 1482921) (lf 62127843418129) (lf 3490139) (lf 1482921))) (node (node (lf 13745036271623) (lf 11215841098488869093392) (lf 70925010313297) (lf 10201382936)) (node (lf 1204243) (lf 846779546229620890) (lf 132506990739632) (lf 131953073193006)) (node (lf 85837127663781805736230924) (lf 58829174317131) (lf 3326245) (lf 15704457322)) (node (lf 1384489) (lf 63228026216531) (lf 3359083) (lf 1384489))) (node (node (lf 13624500363) (lf 8855234388183685070992) (lf 1908965) (lf 131951865233436)) (node (lf 1237015) (lf 12684992669) (lf 70926621122649) (lf 14630469699)) (node (lf 87971601793166) (lf 5436448843) (lf 3391803) (lf 87971601793166)) (node (lf 58827831861259) (lf 12617996333166656897094) (lf 3473779) (lf 58827831861259))) (node (node (lf 43433863553039) (lf 16443154611) (lf 128108407095464) (lf 131951999451166)) (node (lf 31337759285257) (lf 581699) (lf 210015311609918) (lf 1876054)) (node (lf 10805813401) (lf 12322848423588720590862) (lf 3342667) (lf 10805813401)) (node (lf 7315267629) (lf 51133398278171) (lf 3473791) (lf 7315267629)))) (node (node (node (lf 4764852231) (lf 792729753094504590) (lf 995415378645057692) (lf 86871619387416)) (node (lf 1187857) (lf 12416622745) (lf 16175177933) (lf 983075)) (node (lf 102815008776339) (lf 13423403142) (lf 3244315) (lf 1876070)) (node (lf 1876149) (lf 62128917192721) (lf 3473761) (lf 1876149))) (node (node (lf 900803498022609030) (lf 11879702697) (lf 106390194929471084095537184) (lf 10201530392)) (node (lf 5570256915) (lf 102816283967642) (lf 64329148555347) (lf 113262180548666)) (node (lf 8117414155484147122316) (lf 58829979607051) (lf 3359023) (lf 8117414155484147122316)) (node (lf 3825606697) (lf 102158438020455122562727954) (lf 3539307) (lf 3825606697))) (node (node (lf 42333143965709) (lf 11289668610479358230546) (lf 1612345848116297766) (lf 10940039198)) (node (lf 47830836371475) (lf 12684992669) (lf 13872528070710125199416) (lf 13825130574)) (node (lf 18144022470681) (lf 7315628109) (lf 3522875) (lf 18144022470681)) (node (lf 102815948431499) (lf 66526426882133) (lf 3408249) (lf 102815948431499))) (node (node (lf 87420906365067) (lf 9002857885867424759956) (lf 1630362445917274154) (lf 11678277678)) (node (lf 1269787) (lf 11953940565911115726914) (lf 3162371) (lf 933974)) (node (lf 319523) (lf 113813078204559) (lf 3457359) (lf 319523)) (node (lf 11611234445) (lf 12765570287405265141786) (lf 85771570872336) (lf 11611234445)))) (node (node (node (lf 10134560903) (lf 96218677297294) (lf 6510338079) (lf 102264782405656)) (node (lf 82209907429036952849072136) (lf 32439015923739) (lf 1974385) (lf 113261375242286)) (node (lf 120409073901723) (lf 5973352521) (lf 3440927) (lf 1876082)) (node (lf 56628003266567) (lf 114912858284177) (lf 3342691) (lf 56628003266567))) (node (node (lf 5033287691) (lf 16174686383) (lf 63229100089443) (lf 102265050841116)) (node (lf 10403111059) (lf 12685107373) (lf 1666395090623021106) (lf 12483076154)) (node (lf 86441664369572614550798358) (lf 129206509478091) (lf 3506479) (lf 86441664369572614550798358)) (node (lf 12416589993) (lf 5973385299) (lf 3441009) (lf 12416589993))) (node (node (lf 1171471) (lf 837768498751226002) (lf 66528037642343) (lf 113260301500446)) (node (lf 87421443301511) (lf 1432179320012783646) (lf 15906611389) (lf 13825261646)) (node (lf 18143888220177) (lf 15906480331) (lf 3178821) (lf 18143888220177)) (node (lf 129205167022219) (lf 66526426882121) (lf 3506553) (lf 129205167022219))) (node (node (lf 96217938927759) (lf 1515687) (lf 129758144512170) (lf 704547)) (node (lf 32437539397651) (lf 1745101) (lf 3293443) (lf 14630568026)) (node (lf 1368227) (lf 113813011087502) (lf 3359063) (lf 1368227)) (node (lf 15906349229) (lf 120960977617050) (lf 102264245534736) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cde30382290d49 0x1152224c4490915 0x115a39cc2ef05ea 0xdea39dc17702fa) (w 0x82a39ec37f064a 0x17a42d0473f80d6 0x146e2f4851a8e83 0x1d0e386845f0e29)) (q (w 0x16fa3a2c5db0bb1 0x12a43a3c5d90bb6 0x1d2e2f485368e93 0x17662ec85db0b29) (w 0x1d3e26c874d8876 0x13ba3a8c45f09a9 0x164a3a9c50f0bce 0x17a42f347558bd2))) (q (q (w 0x1d6627785930eaf 0x1d042ea475b8876 0x1c9c1cb860a8ebb 0x15942c8852c8ebf) (w 0x169a3b0c2f7030e 0x1d5c2ea47638a12 0x1d443b2c4ef0eaf 0x1da61a083fc8ecf)) (q (w 0x10ea3b5c5e90b79 0x1434292476d8b26 0x158c2e985b88edf 0x144a245c2f70916) (w 0x1d243a845138b36 0x16e63a585bc8ac7 0x1d26381840b0c9d 0x17ca2f8c5f109dd)))) (q (q (q (w 0x149629284ef0a1a 0x1dc629e85c30a41 0xdf23b9c30706fd 0x59421d4775860e) (w 0x106c3744777872e 0x108437d47798832 0x5023bcc7790dd6 0x734105477b8212)) (q (w 0x16863b585a08efb 0x1dfe26d87470949 0x138a3c0c7710281 0x12b23c1c1f503f2) (w 0xa5c0cc4785891a 0x1e26340800e8f0f 0x15da3c5c59b0b31 0x92417645778b86))) (q (q (w 0x15e62cd85788f1b 0x164c2c4c5e90b11 0x4e616981388f1f 0x153a3c8c50b0aa9) (w 0x1e5628e87938bca 0x3a3c8c7910b1d 0x1a2400746858d0a 0x19ee33d800e8f2f)) (q (w 0xbaa2f6c5ed09dd 0x1e6616884e703fa 0x10023c3c2990f0d 0x1b623cdc413067a) (w 0x14f23cec6a30122 0x21c36d453d8a12 0x21c007479f8f2e 0x1e7c20d86810dae))))) (q (q (q (q (w 0x107421386ea8f43 0x36c3d0c7a10f47 0x1e960b5814f029a 0x1e9e36d80910d49) (w 0x106c36b80910d41 0x1a2c00747a98f4e 0x1eae08e800e8d17 0x1eb6228845309c1)) (q (w 0x147c2c1c5db0b05 0x15fa3d7c3d30a3f 0xd8c270457f8bd2 0x17ba3d8c3050996) (w 0x38407847b38b86 0x14342a040f1852a 0xf4c2c185748a83 0x8cc17547b586de))) (q (q (w 0x104c18247b785a2 0x1eee2bf85928f73 0x10e2291c50b0a45 0x662285c50b0b32) (w 0xbda3dec6ef0d02 0x114c27147bf8abe 0xb4417547c188a2 0x1f16142821e8f87)) (q (w 0x140e0c385030a5d 0x1992297c0c107fd 0xac23e3c4290836 0x1f2615f82e703e6) (w 0x1ae2078c16b01e1 0x1e5a3e5c6bd0836 0x8623e6c6a503b2 0x45c00747cf83b6)))) (q (q (q (w 0x2440a947d18236 0x1f5611f82e68fa7 0x10e23ebc119001d 0x17a42b847d98836) (w 0xdbc3eec5930fb7 0x1f862f2858a8fbf 0x1f961f987e38b02 0x1f9e33284f30ce5)) (q (w 0x1fa627884f50e29 0x11643f5c7630b09 0xbaa3f7c3d30fdb 0x50a3f8c2d10486) (w 0xb6c34d47af8f5e 0xb6432d47f38cb2 0x1bfa3f9c7f305ba 0x11623fac729075e))) (q (q (w 0x19ac33787f788be 0x1fe42d084a88ff3 0x1686335866f08be 0x3323fcc677001d) (w 0x4d605d83c7026a 0x19821e3c67d001d 0x19f63e386eb083e 0x1f1e338843f0cd9)) (q (w 0x19ca3fdc43f0e1d 0x3f437d45a18b42 0x13cc39547fd8c8e 0x5fc0d647ff8e1a) (w 0x12bc194846e9003 0x8dc10e48038962 0x3ec3254805834a 0x50a403c6c30cd6)))))) (q (q (q (q (q (w 0x13cc39948098a4a 0xac23f4c7e90e22 0x203615e880b84b2 0x1aca2e0c5090b81) (w 0x1202407c6a107b6 0xea2240c1f503fe 0x16ba408c2fb05fe 0x1d1c26d48138bd2)) (q (w 0x37c06d87aa902b 0x100a3d5c151029e 0x12ec40bc32d0756 0x20662d785c908f2) (w 0x154440dc5db0b99 0x207e08a8174903b 0x1722410c76b0b5d 0x208423b45c98bd2))) (q (q (w 0x5ac3d545e9894e 0x208619687728f57 0xacc15b81f503c9 0x1f46043808d0fa2) (w 0x149c411c5e109ed 0x1362412c1870002 0x17942e548278986 0x12f42e485d49053)) (q (w 0x1ae404887d0897b 0x107433e86810dae 0x9743e8482b8836 0x172c2f285a28fa3) (w 0x13e427b8000905b 0x1bc4293819f09ef 0x1bb437b8253030e 0x89c27cc67f0d9a)))) (q (q (q (w 0xa8407f81010446 0x734152820b041e 0xc9418b422789da 0x20c61bf882f86f6) (w 0x3a419c0030686 0x53a41ac0e701ca 0xb9a41bc11102d2 0x7a40f282bf03e6)) (q (w 0x20e6014837c83d3 0x14be08c852f02a5 0x79a41dc1190f2d 0x179429c483d83e6) (w 0x21064198834907f 0x872421c25f050d 0x87a41ec21f107a 0x20f641e817f0302))) (q (q (w 0x211636581cd0d65 0x155a423c39d0609 0x33c0a9450d8a1a 0x110e22684428aaf) (w 0x1342414849830a 0xd041bf484b8096 0x12c419483a2909b 0x124241484f895e)) (q (w 0x106c36b4851808e 0x1de41a088538db6 0x8a425448558f46 0x21662748857872e) (w 0x11fa42dc45f09b5 0x1dac2b8485d891a 0x1dae26084e08ae3 0x12a242fc02b0439))))) (q (q (q (q (w 0x12a2430c45f072e 0x12342704815902a 0x1c5420d86f890c7 0x2440dd81ac90cb) (w 0x3040638153050e 0x137c1dd82e7000a 0x6b620184010822 0x219e0258047029d)) (q (w 0x21a642a84430905 0x125426f82b303c1 0x31c434844308fa 0x100c20087a1001a) (w 0x51c043808d0122 0x782221c77910aa 0x20cc08f800f10be 0x104405584010a5e))) (q (q (w 0x123424983050752 0x11f40c08451092a 0xdfc1bd83250906 0x1ee620887b88927) (w 0x2124249485f87fa 0x110e3bc88550886 0x110c249c7a310a5 0x106c3cb44438cfa)) (q (w 0x124a429c0290f12 0x47408c885306fe 0x215433e814f02a2 0x532434c4430ef2) (w 0x1e8408c84030182 0x1de442a8493011a 0x110e33e88690886 0x13923d0c23f0cdd)))) (q (q (q (w 0x12143b5485584de 0x130427248698976 0x21b62e185b490d7 0x9d4270486f8aa6) (w 0x7f410d487189ce 0x7ec10d487383f2 0x21d643984e703ea 0x20f443bc04b043d)) (q (w 0x21ee2f285b090f3 0x734152886f08e9 0x21e421f86a110df 0xac37882b9090a) (w 0x1e243e584e509c2 0x3dc08e811f0786 0xff429784010776 0x1bcc37786f70f72))) (q (q (w 0x1de433e844309da 0x124c1bf837b064a 0x1a9421f886e90fb 0xae424288790e1a) (w 0x1f2c27284e10056 0x47408f83c3001e 0x14bc20083bb01ee 0x1c3c3dc871307fa)) (q (w 0x21f420d86890e16 0x13b41bf837b064a 0x124c3bc867d0886 0xa1c17284b2864b) (w 0x11743a182510e22 0x168c2a984550552 0x16c42da85050a12 0xcb4276843f08f2))))))) (q (q (q (q (q (q (w 0x3dc3868151064a 0x1c3c43c86a5039a 0x54c08f87cb0886 0xac38987790cfa) (w 0x3c183837110a6 0xd0c344867d0a5e 0x214e19287790926 0xeec1e182c309c9)) (q (w 0x21be297811f07fe 0x3dc43ec84102a5 0x16d42848553054a 0x86c35281cd08ee) (w 0x7fc0f3849d0956 0x139427082b9090a 0xcf4196867d09da 0x1a243bc83250686))) (q (q (w 0xdf4221870f0e16 0x21fe3e5849310a6 0xb9a440c3c30775 0x12ac0cc88838526) (w 0x1c2c344849909ba 0x71c420802c89bb 0x66412484af037a 0x6340fd8802838f)) (q (w 0x1c2c26e84e7038e 0xdf4437887f0992 0x1a24297800f10a6 0x1de424983250686) (w 0x2b20e3c41b0cfa 0x664019816d048e 0x1c2c19e82d100b6 0x1a2433e852f001e)))) (q (q (q (w 0xc943bc84930686 0x16f43a184a28067 0x73423b85af0a1e 0x121424e88730d4a) (w 0xea4388803309ce 0x13a417d84c9038e 0xe04387870b065a 0x22041ff81110f96)) (q (w 0x214c1be886f10fe 0x106c2218493067a 0x19f43bc83250a5e 0x12740c984ca8067) (w 0x124c3bc8325067a 0x132a02dc4430e16 0xe7402d84e704ea 0x21bc43f8033060a))) (q (q (w 0xcf433e885306fa 0x1c2c3bc8493064a 0xe741be40338836 0xcc1fc887c80b7) (w 0x1de433e841b0d12 0x1272019c3250926 0x47c43e40ad8956 0x1a043bc84930cfa)) (q (w 0x10fc23c41c78066 0x214e21f873489bb 0x210433e486f8e56 0xcc34087790926) (w 0xae424284e69083 0x153c27682a508ee 0x2b443848738b62 0xac0d3837d0332))))) (q (q (q (q (w 0x1a8443c88750436 0x1bbc37981cb039a 0x6a442141a78d02 0x46434087bd05c2) (w 0x9d4168815302a2 0x16d423b848509c2 0xae415285530a12 0x46400781a709da)) (q (w 0x124c19e83430d02 0x54c07b877907f2 0x71c3e5867d1082 0xcb422180330de6) (w 0x2b41be4843864a 0xa1c173802b03fa 0x1bbc1f384d90512 0x9443d5862510ca))) (q (q (w 0x16d428485530552 0x139424284c108ee 0x14142eb884309ce 0xfe400781a710e6) (w 0x21040a980f70232 0x1bcc34081c70f96 0xcf41a180330dd6 0x1de42498325065a)) (q (w 0x19f422184ed09d2 0x17342ed85b28067 0x71e25d8473034f 0x139c19683ab090a) (w 0x11e2192c40107fe 0xa820d3c4bb034e 0x10fc37844778a1a 0x20ac0e681a70baf)))) (q (q (q (w 0xcb41d580c70dee 0x1e8c3d4840107fe 0x46422186f30dd6 0x21c340808d001e) (w 0x19f43bc80330926 0x17742e08858834f 0x117423584d50dea 0x16e410545dd89d2)) (q (w 0x1bd422f822910b2 0xb343de85dd095e 0x1f2c0e682e305a2 0x13b441a87d1029a) (w 0x110c37986eb00be 0x180c3d187a90406 0x23400781190102 0xcc24980870d02))) (q (q (w 0x1bc4432867d0ef2 0x1bbc0d387b909be 0x1bac43283e70ef2 0xd41bb832a834f) (w 0xb9c2568249035a 0xe04144845d0dea 0x10f426c84d50ea2 0x206428785930baa)) (q (w 0x1bc43e5843f039a 0x1ee41f486f70fa2 0x1bcc27484050822 0x1ea410186ef0886) (w 0x23400781190f46 0x5943bc80870d02 0xcc24980810c06 0x3ac43283e70cfa)))))) (q (q (q (q (q (w 0xc920d6c1a70dd6 0x69c0d686f70bae 0x3c08c84430de6 0xcc0438681011a) (w 0x69e24987790cfa 0x13e20d6c7b90801 0x116c0dc805500a6 0x27c04e8859097e)) (q (w 0x14442de85cb0b4a 0x14ec28785050a0e 0x8a410585370a72 0x662029c4ed072e) (w 0x1264172824904ee 0x1bd425684b309be 0xc1c1ba832700a6 0x180c0b280af00be))) (q (q (w 0x2f41d581a70982 0x10fc32186ef0f72 0x3040a686f10dee 0x7340408401082a) (w 0x46420180c71056 0x1a04046800f0ef2 0x1bcc3758493010e 0x1e8c01987a90886)) (q (w 0xf9c43240538cfa 0x14dc2878593087a 0xe7437a82290416 0x73402983790702) (w 0x31c20287b91056 0x13b427484030802 0x1bcc3d187a900be 0x3c08c86ef0886)))) (q (q (q (w 0x1de40438681011a 0x20430186eb02ca 0x14e33e80330926 0x11e4105883f0b61) (w 0xb0c15a405589da 0x72c0e686b9013b 0x110c37987a30f52 0x1a04046800f0232)) (q (w 0x1de40198493010e 0x16f442c409f8cfa 0x14dc437850f08be 0x13b4114820b00aa) (w 0x1bcc21f86f68183 0x89a0d3c6f10886 0x5a417386430572 0x136c0a687cb0512))) (q (q (w 0x21941f388350fa2 0x11742ea85390aa6 0x12cc28785050a12 0x8842d785b10b6a) (w 0x1bd40d3805508f2 0xcb41b9809f0182 0x17c27486f100a6 0x80c22186f30dd6)) (q (w 0x20430187a30f52 0x1a04046800f0232 0x1de40198493010e 0x4643d240538cfa) (w 0x21c340808d001e 0x19f43bc80330926 0x139a029c0530c4a 0x117422a409f878a))))) (q (q (q (q (w 0x1c4428284b30b46 0x11e411082290b62 0x100c196837300aa 0x181c02f83ab079a) (w 0x10fc3bc81190102 0x1f443e581cd0e26 0x21c046800f0406 0x106c38786890926)) (q (w 0x109c01987a90886 0x200a02ac67d00a6 0x121438882e70526 0x11d411082290572) (w 0x15442d9820b0542 0x173428285070a72 0x17c27684bf0b96 0x10fc04086070e16))) (q (q (w 0x1f443e581cd0e26 0x21c046800f0406 0x106c38786890926 0x109c01987a90886) (w 0x30602a867d00a6 0xa4440184990331 0x8a414387110526 0x83c105819b0442)) (q (w 0x181c385805f09da 0x1f2c0e688350102 0x23400782030fa2 0x1c3c3448493010e) (w 0xcc3d484430836 0x94433e8053084e 0x17842b640c18182 0x40417b83390abe)))) (q (q (q (w 0xae4323831b054a 0x100427184150f72 0x12141a884c10986 0x11e423a84bb065a) (w 0x14142a785b10b96 0x73402a80c10a72 0x1f4438987cb087e 0x1b4421084ed10ca)) (q (w 0x110c387870b0e12 0x46421387a90406 0x106c0468689001e 0x1de40198493010e) (w 0x106c386867d00a6 0x1f5c383403380a6 0x23404887f880a7 0x1a7c04583c680ab))) (q (q (w 0x1143ce811900aa 0x136a060c151029a 0x176c2d241a788ba 0x89e048837a8373) (w 0x12b425881c308dd 0xc96434847284ef 0x3a193c09106fd 0x9c417543398c36)) (q (w 0x208c2af437585da 0x3a1e6c2f70002 0x1dc0a741898312 0xbb40fd82e8887b) (w 0x11be1cb843a8887 0x4fa249c59b0b89 0x1472274c42901a6 0x1d5c26c44f98bca)))))))) (q (q (q (q (q (q (q (w 0x1d6421b450589de 0x13a43ca82a48a0f 0x1341a5450981f6 0xaca287c3ff07fa) (w 0xa7c25f4511823e 0x1eec21d429f88f2 0xb6c09f453787a6 0x5bc174454f8212)) (q (w 0x13e627c858a8aa3 0xfc42da85c30b19 0x3ec09f455f88f2 0x1d3426d456d85b6) (w 0x163622f858b87ce 0x168e026804506f5 0x16961f9878f086d 0xdaa249c4930b31))) (q (q (w 0x1a6a2ccc43b0fba 0x149409f45af8566 0x149616982e8827f 0x16c61e8851f0285) (w 0x20022dac3e7086d 0xa5429245b98376 0x172e2f584ee8b87 0x102c2e6c2c90c79)) (q (w 0xb0616085508baf 0x169a2b3c56705ed 0x117c22a84ef0f66 0x1d5421945a78d5e) (w 0x166c2c345db8bce 0x177628685f28b0f 0xbb22f2c4ef0552 0x53432c45e78f0e)))) (q (q (q (w 0x186e40786a48bd7 0x961bd802506f1 0x92425981c505d9 0xde40128316838b) (w 0x1a063c784388cfb 0x1152344c2c30fe5 0x9342f3474d88be 0x5740ad85fd0c3a)) (q (w 0x179e354867702aa 0x10ca33bc32d0cf9 0xbda3aac3d30f76 0x7bc24545658aca) (w 0x1d5e2ec84d48917 0x115422d81b508d1 0x176e2ed84ee836b 0x42407e85cd0d35))) (q (q (w 0x1de63ef843a8b9b 0x13ba2c7c59b0b1d 0x1d9c35745dd8bba 0x169e2d386aa8f0f) (w 0xd223c3c7870d55 0xd2623f847d009e 0x1aba151c5dd0545 0x10e22eec6ab0e9a)) (q (w 0x1b40a0479d8eb2 0x97e0c1825e8f47 0x782265c4530995 0x6040f141e18302) (w 0x79e0c081e683c7 0x12720f2c18103c9 0x113c236449d88a2 0x156043805488db))))) (q (q (q (q (w 0xcea3a8c4f10ea1 0x111c234433b85e2 0x131e22584c688d3 0x6820bdc17b04ad) (w 0xbcc1db41a182ee 0x7460bc81d084af 0xc4a0d1c1770345 0x5f4220431385de)) (q (w 0x2b622880ac876f 0x1dda220c4250a9d 0x6040f4454f89ea 0x14e34c805283d3) (w 0x11ba043c0871065 0x106c29b446f89ea 0x142616d85088a6f 0x1d522ccc41d0b31))) (q (q (w 0x10642d247558836 0x1636279858c8b4b 0x23bbc7ad0f61 0x140400044ff89fe) (w 0x13ee27d80008a03 0x61a000c4fd0001 0x14a40c344fd8a4e 0x14a629581868a4f)) (q (w 0xb7a0c3c52d030d 0x158417b42df8ab2 0xc8e2b5832285ef 0x13ba295c5f309dd) (w 0x166c19144ef8bde 0x14562ae85148647 0x14c228cc55d0a31 0x178429a452d8bc2)))) (q (q (q (w 0xb7e2f082de8a63 0x149a27dc5e309f5 0x178c17b45278bc6 0x62e9800085ef) (w 0x13fa294c5d30a51 0x16442b244ff8b22 0x15262ad85488a6b 0x14022a6c55b0a99)) (q (w 0x5fc00745018ab6 0x62e0c5800e82ff 0x3a0c2c185001d 0x60c00741818302) (w 0x156632b800e8307 0x3a2adc68d001d 0x1a4c007455d8d2a 0x159631d800e8ac3))) (q (q (w 0x3a2b5c699001d 0x17ec00745918d1e 0x1e0038198801f 0x662005c00b0331) (w 0xbd41db400d801a 0xd8c0564199888a 0x55e0ab8508815b 0xde21b1c7eb08a9)) (q (w 0x1c0c143b7860e 0x12c0f241838016 0x151e27f85468a13 0x9da2cdc33d0cf9) (w 0x50432c45d3892e 0xde4024834c8bc3 0xff4351404986fa 0x36406b85008bc7)))))) (q (q (q (q (q (w 0xb3c17545ef8286 0x3400387f88be7 0xa5c12185fb8016 0x1aa417482eb0532) (w 0x195e00281248c77 0xf42346c2c309cd 0xeac1ff468f8756 0xdba349c3d101ee)) (q (w 0x1fe2034c069061e 0x1392187c0e701ca 0x8c0bf46958786 0x1e9641484ba8d33) (w 0x16123d4c48d0691 0xf3c239858590da 0xebc199830d087e 0x1ee03d81508f57))) (q (q (w 0x1dd61e9805f0ee9 0xfec2d180250ff1 0xbb411084a887f7 0x93a268c28909a2) (w 0x1ec617682e903f6 0x16f42ea84d109b5 0x1ece185856689a3 0x13462ea84d109a9)) (q (w 0x1eee08e81190ff1 0x1f2e12182bf05d5 0x132a3e8c27509cd 0xa542a847d784ea) (w 0x1f7e22e84ac8aa3 0x1f5e27087d709cd 0x170e0ad85c30c39 0x139a2fdc6a90bf5)))) (q (q (q (w 0x176a2ebc4050bae 0xc3435545db870a 0xebc40cc3cf0fd7 0x1a7c2f685830d42) (w 0x17ea411c6a30d62 0x20ae16682ed0532 0x208e352880f1045 0x92e12582450bf5)) (q (w 0x208a14fc29f07ed 0x19621f6c3ed06d2 0x93417545e78bce 0x17f431e82d31047) (w 0x20ce0aa816502c2 0x18f241ac2fb0fad 0x170e0aa81590b86 0xa5e14c82970bf5))) (q (q (w 0xca62588329095d 0x20fe24684970a1d 0xeac20286a306d2 0xc342f68583079e) (w 0x12bc12583a29083 0x1f5c17d82ff095a 0x130413a84d508ba 0x92e35984e709c2)) (q (w 0xdac01f80130a01 0x2104125403f86de 0xfb41b485ed0e8a 0x1aac40786a1080a) (w 0x934415863a9083 0x18740aa81630bfa 0xfc2be482b9066 0xf3c1e980b504ae))))) (q (q (q (q (w 0x13841e187d6816b 0xb3412385fa84af 0x1e6417482ed0afb 0x210e0aa81630bfa) (w 0x169c1e784b70169 0x1a74355830d0ea2 0x1a841f686b30cea 0x1d142c18385101e)) (q (w 0x1abc2f885790bda 0xf043c340b59082 0x1acc4078841016a 0x210c14b861c816b) (w 0xd5c24545a782c2 0xd5e22f84a30952 0x125c28783ab1031 0x160c3a2824b091a))) (q (q (w 0xfb435183690bda 0x2d42ed86af0d42 0x20ac12287c28497 0xe1c2fe84150c7a) (w 0x141c3c581550866 0xfb4351824b0be2 0x2d605a85db0d5e 0x2d2122c5030b59)) (q (w 0x121427040b5901e 0x100406283ba8497 0x122e18683ce87db 0x24062834b0801) (w 0x1a921a5c50f0776 0x17c0a740b5816a 0xeac19683248b5b 0x169a192c3ff0802)))) (q (q (q (w 0x123c23e45a78f32 0x176e07d82a4891f 0x139a1f6c3ed07f9 0x7423e1c495058e) (w 0x12ea0e8c4fd0a62 0x139a298c5ed1036 0x1e1240cc49505ae 0xb5c2fd484188ba)) (q (w 0xed428042d585aa 0x159c34d829f039e 0x1a9c20484070bae 0x121423c86750d3a) (w 0x206431e41cf88e6 0xfd214fc4050816 0x122a16bc4370f1e 0x1214271448b875e))) (q (q (w 0x210e3c5843a9033 0xad242cc3610609 0x12642714865823e 0x21b615f82e690d3) (w 0xf3c1f8832d076d 0x53a1dbc57f0b12 0x18f42fe81110102 0x56c0b081650cb2)) (q (w 0x4f42f5486f82aa 0xf441f980cf01ee 0x141c2c3858f02aa 0x17822f5c3af0be2) (w 0xfb2439c05f00aa 0x1eec2f0433d867a 0xf3c1d5840301ee 0xdec012830700be))))))) (q (q (q (q (q (q (w 0x7e40f045e186f2 0x1f403c87f890eb 0x1f6424847c80f3 0x12ec25f8267098d) (w 0x21f624a84e2898f 0x17ba19ec2ff0679 0x129a07cc14101f2 0x36c02a45ef8926)) (q (w 0x120c023837a80ab 0xcb403e40db868a 0xcfe19f848e90ff 0x10041fdc0c507f5) (w 0x1dca247c3410ed2 0x3dc06283cf10e6 0xd043b484010756 0x17662ec84368ee7))) (q (q (w 0x122425281ed08e9 0x115c29a81b3030e 0xe2c26184c509b6 0x1abc3c3845f0722) (w 0x10fc33a869d0d4e 0x6e43a985d50b7a 0x1aac2e5887b0bda 0x15a617b856883db)) (q (w 0x15f23c3c2cd0bf5 0x15f617682e90482 0x7143c3c2d10f0d 0x221617d8416838b) (w 0xac22bec1730af9 0x44c31e48878586 0x19641d581590806 0x1e41838081079e)))) (q (q (q (w 0xe5c1bd83790bfa 0x1a8c21983410702 0x17ac28385930b0e 0x2d434f87530be2) (w 0xede1d783b68bd7 0x1a8435885eb0d5d 0x21022f5c6a5101e 0x175421984d50702)) (q (w 0x3042f348418b26 0xf4c31d80cf0902 0x21bc1bc861d060e 0x55434f86a30682) (w 0x12063a988408183 0x16241d7887f07e1 0xe7406085e08bcf 0x179c35183410f72))) (q (q (w 0x16742c9876f0afe 0x1234358869f0d52 0xb54415863c8183 0x1e1425881c303f6) (w 0x30421b84330702 0x1304246886309c6 0x1acc05a85eb0902 0x306352880f0d42)) (q (w 0x10ca14bc2970af9 0x1ab43a9859303da 0x18740e2863a83db 0x10cc0aa88330702) (w 0x3040f68759086e 0x1a9440786b30d62 0x7160b882e88183 0x19620f6c0cf0d1d))))) (q (q (q (q (w 0x55406781510b86 0x12061cc884685ab 0x18ea2bec76509b5 0x5540b1863d05a6) (w 0x16ba2e1c8330c3a 0x16be07b85cd0212 0x164c3b7857f0ee5 0xe04352843b0b3a)) (q (w 0x1a7c0608405091e 0xee41ff448f816a 0x1a6c12e85ae8b9b 0x20432c81410ef6) (w 0xd140f045af80be 0xa7c2eb847d08fe 0x1d5c21d429f891a 0xdf42d780788baf))) (q (q (w 0xf3c1c085fd060e 0x148c2c3843b08de 0x1abc3a985f10b26 0x2d434f8849053e) (w 0x1a841d786a50182 0x1f5a14fc6a30d62 0x17ea2d7c2ff092e 0xcdc28045e18932)) (q (w 0xc2c0598567039e 0xf441e784bf0036 0x161c2c7887b1052 0x1aac21f85f10b96) (w 0x1a74353829f0d5a 0x30420384090cea 0x1ac435083af0d4a 0x6e352880f0d46)))) (q (q (q (w 0x21cc0a081190cb1 0x1aba0e7c05f01ee 0x115422e84a1095a 0xe041be8485060e) (w 0x6e421d81cf08e6 0x17b42c9852310f6 0x10fc3a985f10b96 0xffc3b4832d0d5a)) (q (w 0x30420286a507fa 0x1aac00d80b50d3e 0xe041fd41cf8d62 0x21ec414843b064a) (w 0x10fc3a985cb0b26 0x123c350429f8d5a 0x1a940e7829f0036 0x1a7c00d80c1080a))) (q (q (w 0x186c35886ab016a 0x73e17f849c8037 0xe5c23784930951 0x20dc02a814c853f) (w 0x5540ae86590222 0xf4202ac86f0c3a 0x1a8416a8111875e 0xa5e3cc829687f7)) (q (w 0xcb432c813d07ed 0xc1c16a83790102 0x1a841d783cf07a2 0xb561d783ce827b) (w 0x6c060842d0279 0x161c05a869f0d4a 0xfea09ec5f10b1e 0x17c42c3801b085a)))))) (q (q (q (q (q (w 0x1a8c35880c10d4a 0x28c065813887f7 0xe7c18283fb00f2 0x554354813d0736) (w 0x102c31e86b10036 0x30420286a50d46 0x12a203cc0b50d3e 0x884051c6b308be)) (q (w 0x1d4c2de82d305d6 0x6c21881550d56 0x304351840b0c7a 0x17f2065c6af0d4a) (w 0x6c06585c300f2 0x55414b40798d4a 0x4e60aa85a68197 0x1a7c43780cb0c39))) (q (q (w 0x101400d8079016a 0x17f2065c6a50182 0x4e431e80cb00aa 0x1a9405a869f00f2) (w 0x6e00d80c1080a 0x15606983af0b61 0xa9203cc0e50299 0x1e1c17440b58f22)) (q (w 0x32e3c382e68183 0x4e635284f30d65 0xa9209ec7a50b01 0x4e400d42978a1a) (w 0x4e606383ba8037 0x11ba1cdc1fd09c5 0x158a1cfc3970bde 0x2040a843fb88be)))) (q (q (q (w 0x119c14684da880f 0x2943d8440989d6 0x29607a81510382 0xada216c10307e5) (w 0x102c2d2443183be 0x124e4248482891f 0x158e16a83af0fc9 0x31620080c507f9)) (q (w 0x1eba1fec1e70431 0x2441be458181a6 0xdfc1ad834c8b4f 0x1f8c1e745b18b4e) (w 0x1f741b643f787ee 0xfa417d83ea8b87 0xa6614c82ec87d3 0x9042f943eb848e))) (q (q (w 0x17ae16582e88bcf 0x11622f7c0830439 0xbb22f9c4db0eba 0x30c158463b82da) (w 0x10940a0468f856a 0xf0c265475781fa 0xdac1a884a28eb3 0x16f42d485790706)) (q (w 0x58c31c436b8e82 0x24e049837a8707 0x12ea3aec7b907fd 0xb0c32d4765905a) (w 0x63411a88028ed3 0x1e461ad83a28ee7 0x1e960c0817f043d 0x11f23d7c11d1075))))) (q (q (q (q (w 0x20923eec48310ea 0x105a3f1c19f033a 0x1f9627284e306ce 0xbbe17785690625) (w 0x822189c3610751 0x111441245698a82 0x90c43642f585ea 0x203e1368854888b)) (q (w 0x20a423c8817097d 0x13143b0481790f6 0x3943c448258986 0x7f424e482b81ce) (w 0x16a416c2e709c6 0x1a543ae405b862a 0x97a18ac2fb0822 0x14cc0d1469584da))) (q (q (w 0x1d42fc44fb89f6 0x1ac300483380de 0xdba419c8330cbe 0xe143004837861a) (w 0x21061c484a89077 0x10ea423c0751011 0x215627a83850b86 0x1adc32f80fb0c81)) (q (w 0x19bc07d864e90df 0x124423f48738d8e 0x21d61c2836c8923 0x1d4a23bc4770a55) (w 0x1d041b78459040e 0xfd2103c30d0fb6 0x13b4275840b0d02 0x2c003855c8d03)))) (q (q (q (w 0x8cc003455d8e3e 0x7d40f3487f846e 0x19ea444c2e70432 0x222e360800b000e) (w 0x37e06f808b02a1 0x1c0c0817f0431 0xf6c2d2488d8016 0x8640228698911f)) (q (w 0xebc2d246998436 0x222e006888a8b4b 0x1562446c00d1119 0x3433480070016) (w 0xf1426548918cd2 0x2256273889389c6 0x12f426b489783fa 0x226613d82b0897b))) (q (q (w 0xabe10c8279055d 0x226e19983870d01 0x176426c489d8206 0x8c048880089b3) (w 0x227e06384028bb3 0xac2285c50b0bbd 0x224c3e1427184e2 0x22623e1c2c7092a)) (q (w 0xebc447489383f2 0x27c265488f89d6 0x228624c8772813f 0x1b8a135c26b04e1) (w 0x1e0a138c387072e 0x1e0e0fc81f5013e 0x13ac237883b0875 0x8a41cf483b89da))))))))) (q (q (q (q (q (q (q (q (w 0x1872451c4ed09d6 0x123a452c63d02c2 0x226c356448f89d6 0x13ac1c387789137) (w 0xe5c2c648a789da 0x1abc455c1651153 0x18742fe86ab0d4a 0x21dc0a948ad8d66)) (q (w 0x102c31f4877810a 0x226c35248af8d7a 0x17f4351869f0c7a 0x13b427584d89137) (w 0x53c02382b489b3 0x1bc3da48b18236 0x1ed6276830d0712 0x1272459c2bd05d1))) (q (q (w 0xc3445348b586ce 0xccc1c485e8916f 0x22d427245e989d6 0x5941cf48b589c6) (w 0x9c10e48b987ce 0x8d444840278042 0xf1442c42358476 0x12460ea849090b3)) (q (w 0xe961d282f9074d 0x12921d3c2ff0745 0x2cc0bd48bb88be 0xb0c173426384c6) (w 0x12343e88862917b 0x138c42c84e68fa3 0x22fe12488bc90b3 0x1f52460c48d09c5)))) (q (q (q (w 0x230e14887f3059a 0xffa462c33307e9 0x1d9422a48c7822a 0x23260e684748ecb) (w 0x3ca465c34106f5 0xf9c37548cd852a 0x1c52467c6250df2 0x234646783dd07c2)) (q (w 0x234431b83db0c51 0x18a2467c8cf11a3 0x1892469c3db07c2 0xbb246ac6eb07ce) (w 0x236611b88d78526 0x236e08c811d02fd 0x237611982d105cd 0x17ea023c0470431))) (q (q (w 0xbb40fd82730382 0x38446680f505d2 0x7ee14a83d502d6 0x2ec09982fb0199) (w 0x3d40a682730072 0x8f406f80e1119a 0x5ac17482ed046e 0xa5416c83d503f6)) (q (w 0xf6c3304039919e 0xb6c33280cd8ce6 0x11c10e40398072 0x9241218890808f) (w 0xfd43c787d881bf 0xc9c1be832d0702 0xaba07ac4210122 0xa4c148888d03a6))))) (q (q (q (q (w 0xc3429b413385ce 0x24e012809283f7 0x9ce2b380710a01 0x2b2157c4c90609) (w 0x5cc1f540ad83fa 0xfae46988d4864f 0x4420c1c00d0305 0x65445041118842)) (q (w 0x1e8e21587a28f1f 0x122a3bdc4250ef5 0x5f417a448b8846 0xbd60c987c282fb) (w 0x2272181c3030629 0x13c43b3431582c6 0x166e17c859a8ecf 0xe7a1fbc42107ed))) (q (q (w 0x109402a439f89ea 0x10960bb87e280ab 0x22b2214c4290b01 0x13cc2eb45818066) (w 0x1f0e27988b88baf 0x1dea268c4f109a1 0x108416a477b85b6 0x1f6620e887485ab)) (q (w 0x1dca20ec41d10a9 0x10842b14773832a 0x16c604885b08ac7 0x81a3d5c4270f55) (w 0x10841db4207884e 0xd5e27883568843 0xdba3f1c1f90939 0x106c186838700de)))) (q (q (q (w 0x5ec020854690ab 0xfc405880d504ce 0x44425f84bb07e6 0x106276843f075e) (w 0xba2058c6c11115 0xebc247417b859a 0x14dc02f855684cf 0x22321f8c4eb114e)) (q (w 0x7c43b04537859a 0x4b4095840d081e 0x1dda064c0ff0192 0x12c40c782ff06c2) (w 0x4ae401884f0652 0x102c096c1030b49 0xe4275812c83e3 0x151e21f8456825b))) (q (q (w 0x155e0a980030cad 0x113c0ff888d0bf5 0xa4c2d2c4b30962 0xb6417682eb06ea) (w 0xa442f046578702 0x11ca2f0c2d90526 0x10dc2c988130cee 0x10fc01c84ed09d6)) (q (w 0x68233bc2d90d56 0x6e422b8455003a 0x19f419684730b66 0x19dc20682f70a66) (w 0x11ac35586b1087e 0x12343c386ad035e 0xe4c34f85e105ce 0x1a9431e8387071a)))))) (q (q (q (q (q (w 0x554353869d0bfa 0x1214259845d02d2 0xb6432b816d0962 0x2141fe401d8702) (w 0xb9a0d0c805034a 0x2234299c291059a 0x126424681a10bc3 0x195e0fc81e68343)) (q (w 0x89c10d847b009e 0x68400e46778122 0xa6c25984b1089e 0x11c32b401d8702) (w 0xa4417346578432 0x2232360c88d0cfb 0x22323bbc2930522 0x12344618657034a))) (q (q (w 0x1fcc33484b10932 0xe0416d829b003a 0x21d624684b0803b 0x122c22d859f0331) (w 0x1f6c2bf8741007e 0x13ac21987550b26 0x7e4401419989da 0x1d5646d81528b3f)) (q (w 0xa160a982850439 0x201410d81950b3d 0xbac1498786832b 0x1fac1f8459f85da) (w 0x5540b685fd0d4a 0xb6414286a1029e 0x1782142c01d0072 0x1a7c36e8805032a)))) (q (q (q (w 0xb9a142c2d9050a 0x169229bc27f0a6e 0x65c17e83010746 0xb6413f82e70a6e) (w 0x9f40a842fd82da 0x20140ca82fd05da 0x136c35942fd843a 0x12bc173845d0512)) (q (w 0x13ac0f081f903ea 0x14de01c82d90536 0xe8c1b282d10401 0x80624c84b10652) (w 0x1aa425781bd1005 0x9fc0d480ca86cb 0xd94246889b0f76 0x5b40aa82d901ee))) (q (q (w 0xd9602585368197 0xe8e14982910bf5 0xa1c13680c304bd 0x32c10083a305ce) (w 0xd940a2816d0536 0x55421d85950e8a 0x13b400e84eb0072 0x167a065c2d90d4a)) (q (w 0xe8a065c0cb05b2 0x5a417682eb059e 0xa1417e80cb0403 0x1d140d340cb85b2) (w 0x10ec24c8595095e 0xe8c45286b3034f 0x13b42758289052a 0xa1616c801d0072))))) (q (q (q (q (w 0x1a8409687b90d45 0xca4358876b080a 0xa1417681550d52 0xb64100863d0d4a) (w 0x1154410847285fb 0x1ac435686ab087e 0x135417e8485091a 0x1d142c988130e82)) (q (w 0xbb40aa843b0b2a 0x13ac01c8201050a 0x32c35284ed003a 0x178a065c2d90d66) (w 0xcb425f83ab075e 0x1a8423a8473053a 0x1ac435686ab087e 0xb64242848d09be))) (q (q (w 0x10ec2c985c91026 0xa7627684eb0072 0xa74257845d0195 0xa1417682e702aa) (w 0xb6400e82010d4a 0x113c22884ae8197 0x20140ca85e106cb 0x68409540cb8196)) (q (w 0x32c14d809100fe 0x11742eb40cb86ca 0x1acc14e84af05fa 0xa1417682e702aa) (w 0x80400e803909da 0x32c35282d90196 0x195c401401d85b2 0x1ddc424827f0922)))) (q (q (q (w 0xb6c33480cb8526 0x4ae14d801d0fe6 0x200a0cac1ff0ee5 0xdcc03e41a1834a) (w 0x1f6023821d012a 0x140108695050d 0x2a40f3807d03ff 0x68410e8219008e)) (q (w 0x1f60ca86690962 0x1f4100c48d0cad 0x1fcc09582ed05ce 0x1f614d82db003a) (w 0x1f40d288c31119 0x19a409582e7032a 0xa6c00e87f305b6 0x1f60868078803b))) (q (q (w 0x20c2095c30d07e1 0x102c0964285809e 0x1ac435086a3025b 0xa7616c863d0d4a) (w 0x10ec41d82710c1d 0x122a17ec4ed09d6 0x1fba227c30d0fda 0x22c345449189da)) (q (w 0xa4414987771122 0xf4c18683c68a6f 0x178e06780e51056 0x1a2e1e784b708a9) (w 0x1d142c181b90ea2 0xe24186836f0aea 0x1e9c38a87130dd6 0xb6427687430c0e))))))) (q (q (q (q (q (q (w 0x4ba2bac05f0072 0xd64320809b01de 0xcb4224828f0fb2 0x11f420285bb0a96) (w 0x7bc27085030a4e 0x130413481b7090a 0x136c25184a90896 0x13ac22f87510e76)) (q (w 0x26e1cb84710072 0x26c37388b70df1 0xe141b7409b8072 0x26c3008603061a) (w 0x1f6c3a085c10e8a 0x165c2ca85150a32 0x15d417e859d0b26 0x17c00e803909da))) (q (q (w 0xcb420186fe8137 0x1c34325841d025a 0x26c39486df0de2 0x1c4204dc05f0072) (w 0x1b8c37a8727116e 0x31c04d80ef8c1e 0x51c143826d04be 0x1fc048814902d2)) (q (w 0x87402f801d0072 0xae417681551092 0x86417381f503ce 0x198a04dc0470536) (w 0x18e423e812d0682 0x170425182d3090a 0x13ac23783970b2e 0x74337803909da)))) (q (q (q (w 0x17e404a866505b6 0x7fc17681551092 0xb9c0fa81e7043a 0x19c4023829b0432) (w 0x19bc339845f0cc2 0xb6c04d866b003a 0xc341c28778818f 0x31c2f7865f0cca)) (q (w 0x26c337866b0cc2 0x13b427582ed02aa 0x17c00e803905b6 0x1e0c448409b843a) (w 0x184a097c2db018f 0x216c37386f9116e 0x15d417e85950e8a 0x7401c84eb02aa))) (q (q (w 0x4641a4426d80be 0x79c29b830108a2 0xbac0a681f50eee 0x6b437f43498122) (w 0x192c20e812d065a 0x1ca436f86f10e1a 0x17c01c826d0e2e 0x3bc0a3816902aa)) (q (w 0x5541d283e90656 0x24401a83190692 0x11b4097807f0116 0xa5414982910502) (w 0x17c424809b0512 0xa6c10e8219008e 0x1fe00e803905b6 0xe40a2812b0de9))))) (q (q (q (q (w 0x7ea04dc38702aa 0x4be1c280ef89d6 0xa3a0fdc3850cc9 0x1ef2136c5270a96) (w 0x20dc37a434985a2 0xbb220ec4ed0dc6 0x17ca29bc07f04fe 0xb5437d45f389d6)) (q (w 0x1c4c3e981190dd6 0x5fc2d480e50b0e 0x86c183804f08b2 0x1b6c3d385a7044e) (w 0x1d0c38686070712 0x6ac0cd803905b2 0xe0429b816d00fe 0x1a8e20586048d2b))) (q (q (w 0x1e2c3e984370232 0x11640bf85a901ca 0x89c10d8307009e 0x17dc22f80910b4e) (w 0xe141cb86130c02 0x13b427586950ebe 0x6ac0cd801d0072 0x5b40b4815500fe)) (q (w 0x1cc234ac3810a6e 0x46437a8703025a 0x13c2b080e50fa6 0x9c404882270436) (w 0x1a5432787110c1e 0x1fc0d5801d0702 0x14dc0b6816902aa 0x3d4196882e8d2b)))) (q (q (q (w 0x1bd4381840b0d02 0x2443e980f70232 0x66207ac0e509d6 0xc5420586f5061a) (w 0x1b4c348819b0072 0x17c20e41998e4e 0x664381811902a6 0x2bc07280f50dc6)) (q (w 0x193c03f87270356 0x1f6c0b6860f02d2 0x74388843b0b26 0x14dc0aa84eb0072) (w 0x54a07ac69509da 0x1bd218ac8db0136 0x40c24781990762 0xe437183150e06))) (q (q (w 0x1c4439381550356 0xa1410d41998c1e 0x3d42b080850332 0x1fc0d5801d0c9e) (w 0x1a5429b816d02d2 0xc5620b87d681eb 0xc5c33b82f905f6 0x14dc0b4829b06e2)) (q (w 0x3940a988310232 0x24410d828502fe 0xc5218bc07f0356 0x16c41ad881108f6) (w 0x46441883170b4e 0xa140bf80e502a6 0x6ac00e80910436 0x14dc0b6816900fe)))))) (q (q (q (q (q (w 0xf3c1d6856682ff 0x161c1918713007e 0x16a41b580ed0af2 0xc342f984590922) (w 0x1c3431486db0dd6 0x1d0c34386d10e12 0xe427684eb0e2a 0xfc436f40ed815e)) (q (w 0x1fdc30587f50232 0x164c3a0857f079e 0xa1627684eb0876 0x17c1b6832d0359) (w 0x4b437f811902a6 0x39438b86df0e52 0xe421d85930fb6 0x13820d6c4ed09d6))) (q (q (w 0x121409686d90f72 0x130425186dd0dca 0x6b43a8845f061a 0x1d142cb85c1050a) (w 0x13ac01c843b0b2a 0x14c1f841ad89da 0x184c39a830d0916 0x240d6872b0dce)) (q (w 0x11b41d283190656 0x6940b68035003a 0x10ec2c9857f07d2 0x3d40bf81ab01da) (w 0xe403f819b02d6 0x13b429b815509d6 0xcc422441ad8d2a 0x1942dd843f06da)))) (q (q (q (w 0x7bc0be85030dee 0x115c25484a30516 0x102422f858d00d2 0x1bc436b86f90c06) (w 0x6b433f86ed0c4a 0x1f6c3a085c10e8a 0x10ec2c985970b2a 0x13b427580af01da)) (q (w 0x55403f819b0072 0x1a5429b816d02d6 0x322057c17f01ea 0x130c27f856706b2) (w 0x112c3c486f70076 0xa3c36b830900d2 0x149c2a1854b045e 0x6dc13481870a06))) (q (q (w 0x12a425184db03de 0x1d143fb87390e76 0x14643ed87410b82 0x164c2cb85950896) (w 0x13ac21d85d70b3a 0x66c01c82d909da 0x1bc437c845f0356 0x14dc0aa807f0dd6)) (q (w 0x2bc0bf80f50d2a 0x33c3aa870680d3 0x1cd404280ef025a 0x1cac2b586e70e2a) (w 0xf42064c1ab0072 0x12dc01d84ff01a2 0x188c37283c7030e 0x112c0f781b704d2))))) (q (q (q (q (w 0x1ce439d830d0622 0x115c25484a309b6 0x13ac22f87f70ea2 0x164c3a0857f09da) (w 0x16543a285970b82 0x54c0f6875c8077 0x21409686ff11b6 0xec38b855b0e52)) (q (w 0x13ac21d85930afe 0x6ac0cd803909da 0x33c3d781528077 0xc3422784910df6) (w 0x1c3436d87130aea 0xcac064803b0e86 0xe4034831907d2 0xd40aa846d0336))) (q (q (w 0x1fc0d2816b0356 0x5fc1d280f50d2a 0x2bc29b801d02da 0x1fdc18686428077) (w 0x191c21d85930e82 0xec329864b0c82 0x5a434a80f502fe 0x66c01c84ed09d6)) (q (w 0xee29b815500fe 0x237417382cd1121 0x1d1426d80698512 0x13b4275843b0b2a) (w 0x117c0aa81a50072 0x7ec03f866b0ce6 0xec00e866f0a6e 0xec32f866505b6)))) (q (q (q (w 0x20c1be40af85b6 0x10ec23783810bf2 0x17cc2ef83070f16 0xb6c27684eb09b6) (w 0x1a422f81550072 0x14dc0d2819b0cca 0x19bc03f866b0ce6 0x2bc16d801d0076)) (q (w 0x1a626185668077 0x167c0b5816d0b01 0xec00e829b0fe6 0x1ecc2ee407f85b2) (w 0x1a9c357843f090e 0x782057c6ab0d3a 0x32623f847d009e 0x7bc28180af0d5a))) (q (q (w 0x130c25184a9090a 0x1ac4350845f0ea2 0x17043a288490d56 0x164c2cb85950e82) (w 0x6bc14583970a9e 0x1e1c352861d0bfa 0xb9c0b5816d05a2 0xe427684eb0b3e)) (q (w 0x74357829b0fe6 0xec35986a70cea 0x7603f828905b2 0xba201dc1690a49) (w 0x9043c3807f8746 0x17aa057c16d048e 0x92406040ed82d2 0xb6400e82430746)))))))) (q (q (q (q (q (q (q (w 0x3d6046805a8183 0x62c0bfc25b050d 0x21c18780f51002 0x1f7419786ac835b) (w 0xeb4196811d0ace 0x16641f880d1007e 0xe1c18680ef079e 0x1ee418d81ad0d3e)) (q (w 0x212435886a1053a 0x10dc2c987db0afe 0xe427684eb080a 0x1a7435386750d52) (w 0x18f435281630d56 0xe8c12485fb01da 0x7412685fd0486 0x1fcc060816b0c3a))) (q (q (w 0xc1201fc2d90536 0x132424b834b035a 0xe8c35484e509ce 0x90c12485fb0fa2) (w 0x18f43528163053a 0xe8c12485fb01da 0xb8c12685fd0486 0xa6c3f980c1003a)) (q (w 0x160201fc03f05b2 0x30616c8289052a 0x11bc2cb85c10145 0x30401d863d02c6) (w 0x1a9405785fd072e 0x88401c84ed09d6 0x1aac14d87f3003a 0xfe16c803f0d5e)))) (q (q (q (w 0x1e92051c40b05ad 0xd0429788790356 0x39c3d240af87f2 0x1f143e940c181ca) (w 0x89c04885a3009e 0x4b40578604809f 0x1f4c0aa81690bee 0x180c02780c102a2)) (q (w 0x89c048829b0c22 0xb6c00e823d0bf2 0x3040a840af807e 0x8f40578600835b) (w 0xfc00e8397070a 0xe2436d40af8702 0x13c11e81b78c0e 0x2bc1c0803f003a))) (q (q (w 0x7b61488286809f 0x21e20f7c3af07ed 0x1bec1a087af0356 0xcb43e980f703de) (w 0x169c11380c1060e 0x1c4c2ba86eb036e 0xe414d823d0e1a 0x2bc1c0803f003a)) (q (w 0x97c143404f809e 0x23c0448558845f 0x23e04788388113 0xb6c057804f0cc9) (w 0x19940aa846e809f 0x17143c582cd05d2 0x19ac339845f0952 0x8dc2fc88910522))))) (q (q (q (q (w 0x13b4275823d0466 0x74110803905b6 0x1cf2057c04f007e 0x105c05683a90682) (w 0xe9427284e306c2 0xe9404882699022 0x2bc24f803f003a 0x170440c84a6850b)) (q (w 0x13b4275843b0b2e 0x13c00e82210072 0xd041db86fa853b 0xc343454227844e) (w 0x20b426a82270db6 0xd9c2bf87410e8a 0x138c2de85bf080a 0x1c4c37584a909ca))) (q (q (w 0xa743a187150e1a 0x13ac0aa82e3050a 0x127c110803909da 0x7411e80af009e) (w 0x7740d64227807e 0x89c0bd41dd8426 0xa1a109c0af01da 0x22c04882150bc6)) (q (w 0x7401c84ed010a 0x343d24285807e 0x8cc11b887f0016 0xa2e14588aa853b) (w 0x89e0578169044d 0xa1422f857f09a1 0x3414e855b0ad6 0xe443f800b0306)))) (q (q (q (w 0x89c10980af009e 0x7401f82370466 0x1014219870a8427 0x12a42e2878b0f5a) (w 0x84c38b872308be 0x88401c84ed09d6 0xfea109c04f003a 0x74110803909d6)) (q (w 0x342ad4227809e 0x8dc119887f0016 0x6ac0738286850b 0xc641d2832a85af) (w 0x54a16cc0870f72 0x39408c8287042a 0xb5c01a82d90ab6 0x4b424286ff09ce))) (q (q (w 0x5ac386839f07d2 0x3b4174864b02aa 0x1bc4142826f04ea 0x13b4113860b0e52) (w 0x114c05782210072 0x130411b846d047a 0x127c00e803f0426 0x1c540968052806b)) (q (w 0x194c10a815502a6 0x9d4076828705d2 0x24072800d04de 0x8dc1198453000a) (w 0x1be439a801d007e 0x21fc13782d6844f 0x4ac373426f88a6 0x4b43838087023a)))))) (q (q (q (q (q (w 0xba432981550e2a 0x15ac005827501da 0x1cd437c822704de 0x8dc01a86130e56) (w 0x84c229823d0466 0x13c01f801d0072 0x117c40a4035815e 0xe4275855b0ad6)) (q (w 0xa24027801d0442 0x9fc01f828110ee 0x542095c0af006a 0x74095808b05ca) (w 0x2bc01a803f0502 0xe42758814815f 0x13e027801d0442 0x4ae38b82910509))) (q (q (w 0x4ac144845f009d 0x13e00e803f006a 0x1c8c11982910019 0xd40df80af009e) (w 0x15aa01ac03f003a 0x1c8c003800b001a 0xc1a28830809f 0x4ae0728152815f)) (q (w 0x1c4c37d81110dd5 0x84e1998478837f 0x28e27684eb0145 0x89e24683f908f9) (w 0x9213ac1310fa1 0xb8c41e834104d2 0x15840a881ab04de 0x8f408e81190182)))) (q (q (q (w 0x1c74048829d0522 0x223c37a4269847e 0x55420587310e66 0x24406081510e22) (w 0x7401f8035047e 0xc026883084df 0x193c134870304de 0xd411f80910536)) (q (w 0x9a607b801d007e 0x9a40b4810f0359 0x28a0d6c03f0122 0xcb41a187030206) (w 0x5a441887110c9e 0x53c07380c102aa 0xe404881ad02a6 0x7401f823f006a))) (q (q (w 0x53c04d87108147 0x1c9c11e860f02a6 0xfc11f80a30dc6 0x21404dc035003a) (w 0x96c0f641ad807e 0x158407281ed801a 0x6b404d808b042a 0x8fc38e82370466)) (q (w 0x26e01a801d007e 0x8540a581ed0ac1 0x1c7411b82330116 0x102c2b1408b847e) (w 0x193c3988711061a 0x46408686f50e06 0x1b8c39380390ac2 0x8fc04d80f70146))))) (q (q (q (q (w 0x43600e803f006a 0x61c02b80310141 0xa9c2b782bb0676 0x1454286850109fe) (w 0x16642ce806501a2 0x4b4453863301de 0xe1c327830d05fa 0x3b437a815502d6)) (q (w 0x77423887110e62 0x87c41e82510396 0x43400881ab05ae 0x22c14e82610522) (w 0x88401c829b09d6 0x1b4c348823d0c1e 0x1b8c393871b0e3a 0x7401f823f0146))) (q (q (w 0x4604d80f7006a 0x1c441c3819902a1 0x28c371823d0c1e 0x193c042804b043e) (w 0x8fc04d8011021e 0x15e01a801d007e 0x15fc2c982fd0e21 0x1bd40af830d07a6)) (q (w 0x15c06780e10c66 0x26c008810f0c9e 0x183c39380a30dc6 0xe4276823d047e) (w 0x1e8401a803f003a 0xb6c00e803f006a 0xd9416181328023 0x694058401d847e)))) (q (q (q (w 0xb8416582cf1112 0x142c26d40358022 0x4dc22e8381080a 0x195c0fb84af0962) (w 0xa243bb827d0432 0x13ac01a87d50d96 0x2411f836509da 0xf740aa80b9017e)) (q (w 0x4406e861f0d72 0x9f40ea82188013 0xd611f83650eee 0x2401a82d30fa9) (w 0x1b0a004c0bf003a 0xe041d086b701de 0x169201ac1550022 0x69413e87d5059a))) (q (q (w 0x12c4100823f0406 0xf740048175006a 0x187c35c823f0d7a 0x37406780bf003a) (w 0x6543bb40098022 0x8fc1b282ed05d6 0x11c0e9867a803b 0x443bb827d0432)) (q (w 0xd611f802706ca 0xe600e800911ba 0xfe0d282cd0161 0x9c008867b008e) (w 0x2401a87d5047e 0xd445e8039003a 0x2600e8009047e 0x13b427583870b15))))))) (q (q (w 0xd60228094804f 0x6843ea84990eed 0xe611f821906ca 0x15e15f82bd1119) (w 0xd9410c81a50072 0x6941434039847e 0x1ddc3ea82ab00ae 0x8fc1b2803903a6)) (w 0x4401f40098012 0xe63ea88dd0012 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(4,1085470326278832191),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,516155),(13,95663820357678),(14,16174669984),(18,114363102478471),(19,2454429082889389475370765016834065),(25,95),(26,7600770212331275804806),(28,8892159402077915955263),(29,12349333661),(32,2268352339660451890939053325606752926706107787283620184089),(35,96768768655499),(36,8634058125577939419334),(39,98967590600824),(41,5866762749257175728218),(42,2332702436106670082195404007612430),(45,1085481323139809415),(52,1010195646379969729036085166146),(60,87971601793171),(61,720663361621205127),(62,87971601817747),(63,846772399001305134),(67,120410416078987),(68,7637740263321761865758),(71,936862533691826311),(73,62871780481830025683927178),(78,12550750362),(79,134706013634740),(82,4868313150590490819415438712316054),(86,130307833077937),(87,129206508961931),(88,837768498281513018),(90,12802319643320634392602),(96,788217356098846858),(98,120960977551507),(99,810741952446447646),(100,8707921672960638042284),(101,8892357566510042316975),(102,86867928883230),(109,1058470171206344843),(111,1085466478122352670),(119,2089328376143321542761969745133590),(120,87421443276936),(122,1085481323139948679),(124,556749474090266561228193417926154849067022),(136,12618090910408166268950),(149,87421510377614),(151,2292167330180429690711001501270038),(154,121508115734677),(156,14228807859),(158,1544798451580813394),(159,38689094494794762149904406),(171,26296350451642499535708185),(189,12349513888),(190,29922832695026112912244742),(191,828761848379785363),(192,94018043199622),(193,1026919683100868776),(194,124804368777350),(195,14905419600110310195234),(196,92918531571846),(197,99515601338502),(209,1324114368224616454),(211,328061448236865757583278181092380413198368),(218,7302553858654636807934968194465862),(219,927820695659610193),(220,3449191),(223,1540350925771309078),(226,103366442328209),(227,35063092006408789468790858),(231,1080994218402029740),(232,2028384577127457100133599765872650),(238,8670766947996278194335),(240,837765199746654346),(241,1053944579064430763),(242,1053937981860438154),(243,1053944578930204810),(244,1053943479552794762),(247,34759975017706604842237978),(248,2596433184796258281169247512297501),(253,711630868967972894),(255,6973707030559112421511),(259,1022577161913338461127598268463),(265,13355924648408021327914),(275,8892389113700082737307),(279,6863017556718577172626),(282,8892141388779454971934),(290,13318999609771288756258),(293,16376365165),(299,15839494355),(303,102266662445202),(305,1378133375638200343),(307,2332717292293872877564855278870554),(309,102816753819818),(310,30225248653401504820248600),(312,1080977166776803345),(313,136126905203972540194209550650157849239558),(314,8892389088957044072603),(315,1085497267870892232),(322,1026919682966675558),(325,299615645461932319828399562769),(331,15975159623998677270554),(332,96768365953177),(335,2596428235151942711924780267995153),(337,38689094494810157191938074),(343,1103507266723184821),(352,102816686514329),(362,12618090910408166268998),(367,1751934893556088862),(375,247614002861602096447494873094),(378,15772115117),(379,14499591248083033849922),(385,120410818969754),(393,1080985420631179408),(402,916185044975410292786373419106),(403,11342651537),(404,132506990485680),(412,684627416971264024),(414,120960977592525),(415,1085496717980852429),(420,103915929796694),(421,8634067138824843673804),(427,500915750973232424705161973518060919259202),(433,1544791853705740358),(434,16175112368),(442,12148146336),(449,5829873742162616893457),(461,134153036505261),(463,279807093454717274161278091281),(465,101716503920686),(467,959381633421082768),(483,927821796849270862),(486,2028448957264014187361744988487686),(501,10201538649),(502,120960977633482),(510,70729023428980979902234762),(515,932333094467453073),(526,827016489392373919539916169230),(528,1022601344229814078840305811543),(530,2089335797133173826439968242941962),(532,217903743633626957657296543758),(534,104575551798932480008347677),(536,1058448728715903115),(542,720663361889640587),(544,10551947470165694996502),(545,12349448352),(546,132503702012077),(564,13282196226605859799080),(567,106389641527148872540094481),(571,38689094494810157191938090),(576,1085492868750647503),(581,103367400792108542938767439),(585,15772237994),(590,1080994218401956012),(606,316949224343263289145656016946),(611,112443752355270242096283730),(613,16443408564),(620,299616551934913580619765579808),(622,13355960682153647882282),(628,86441406115155582617075737),(631,233105055793214),(635,14351864145614343323654),(636,2842911),(637,252559716766156402435941285894),(638,14315123789751604543522),(640,15089733908562725388294),(642,38690090862203211029659704),(643,38689205319407381657403424),(644,1053937981860438171),(646,3547451),(647,8634067138824709456076),(648,986391685037965471),(649,3514641),(653,3383583),(655,2810143),(657,3514655),(658,12349341853),(660,14647165183078376472610),(661,237503102304318),(662,3186983),(664,38689906390261073732845630),(665,1482928),(666,14942313105852063088706),(670,3481903),(672,3547439),(675,13208386729564038815782),(676,3350835),(678,3350841),(680,12617752729),(683,65893320073950822701056135),(684,711649014735487006),(685,80273610948710),(686,810742502202163314),(687,264948790558054204299589271594),(688,1080944184179867760),(690,702641815480746012),(691,15052993570294320398402),(692,15975159617400802197542),(693,80273610948728),(694,86441664356061815668711446),(696,3023183),(699,3481935),(700,3514703),(702,38690090808160015501213752),(703,3383639),(705,3449175),(706,2974039),(707,3514711),(708,3383643),(711,3514715),(712,1053922586415644778),(717,120410483581133),(720,594258976149584119129943883806),(721,114363102093451),(723,936862535235526815),(726,87971601793039),(727,16175038669),(730,871548477747684348347361263641),(732,97318457368710),(736,3481969),(737,13023824698389683585038),(740,3383667),(741,228707009282110),(742,990912328840200339),(745,1085492868482179272),(747,299616552193190518950048956448),(748,932337493050908815),(749,94902964506261946252910621),(752,1026917483809177768),(754,38689094494809606832078874),(755,95118494507153),(756,2292179712603247737977171568050193),(758,230906032537662),(759,932341891634348177),(760,235304079048766),(765,810743601982406702),(781,11677671470),(797,101166882218129),(829,837749804301860922),(830,12617949360),(834,981864992377716826),(836,103915527061567),(838,15839494331),(839,103366643761299),(841,846817485871376203669716557846),(844,792729753094414482),(849,8043428987816261165072),(864,8412562071110269894824),(923,783705507583754289),(924,196819561537603),(925,196819561537571),(926,113813011112078),(927,91276186993368266130579473),(928,3383655),(929,7584161888),(930,3449209),(931,3088753),(932,8855419025868775497821),(933,3383599),(934,13208413754460270772294),(935,2596448045819348736853068325781536),(936,13872496542763753201752),(937,227057741840446),(939,86441553689108172293513230),(940,16443400372),(941,38689205319405182097276960),(943,1080943082252017745),(944,2028448957264014187371642338213922),(945,3481959),(946,35063091988392191936053318),(947,36574286196931022201487422),(948,103914452500510),(950,124524082223690521447628832),(951,3547423),(952,2482463),(954,846813858651195502013163159567),(955,1026922431678636204),(957,10551947470165694996494),(958,91277847263391892245962766),(959,316949224232551299505336025136),(960,91579599102934788543299598),(962,132506923630800),(964,80273610948694),(965,3514721),(966,132503500562592),(967,16174669997),(968,941365585442832528),(969,3416379),(970,2580767),(971,80273610948704),(972,14765367456),(973,120410416455834),(974,38689205319407381120532512),(975,5866722219609308266574),(977,86441110967250403264249873),(979,716150962276384814),(980,8892389113699881304268),(981,284758853980834210783664201807),(982,1876188),(984,8855265913380808163472),(986,2292167327460309667052344253267985),(987,11745468576),(988,125359158419656),(990,98967590600790),(991,14315123807345938333762),(992,1876156),(993,299615645646399760565159534609),(995,1053929181136314398),(996,102816686686381),(997,132503701921952),(998,6899852479376994861102),(999,1058448728581857446),(1000,132506923532469),(1002,132503769120943),(1005,3383631),(1006,8670987639222433071242),(1007,132506990542953),(1008,3416411),(1009,1080994218401956011),(1010,1098998170074448028),(1011,10604257310),(1012,1966209),(1016,16174653600),(1017,102266259619903),(1019,13208413754460270542886),(1020,783706608773414958),(1021,1053905541636317280),(1022,981870487116439579),(1023,1056870),(1024,95668787273862),(1026,11745435790),(1027,837756402579324955),(1028,38689094494794762149871630),(1029,103366643851434),(1030,12550840490),(1031,14765433011),(1032,131955691233424),(1033,3383659),(1035,1032508187134746197703323435050),(1036,16376103021),(1037,3449203),(1038,3039547),(1039,66195588431350926515830928),(1041,132503768924305),(1042,20106946762926914808466907235166257186),(1043,113643749955256794804297784),(1044,3416435),(1048,113813010628742),(1049,927828394320977935),(1050,15839494345),(1051,100949106390486919353589774),(1054,8633913992245169733770),(1055,8892398117600668303566),(1056,111225898279992691517685777),(1057,129662016957052695440130080),(1058,837765196256469035),(1059,316941062728683106823458512918),(1060,227),(1061,129207784136843),(1062,1058466322848465038),(1063,8892393606303452627088),(1064,129207784038539),(1065,65977879158883),(1066,100949106403997718168330257),(1067,111225898279992692725637137),(1068,1062974870412394684),(1070,132506923581610),(1071,1026941125658230984),(1072,911162559004888579686309167121),(1073,134156593750236),(1074,986391685037899935),(1075,94018982895755),(1076,134156593365165),(1077,14765490293),(1078,102816686669997),(1079,7600896314770914394139),(1080,15839494325),(1081,8855274911783164182555),(1082,132506923434160),(1085,3416427),(1086,134156190711981),(1088,16443400338),(1089,12617908393),(1090,995415378108162204),(1091,12550815914),(1094,8412526042313250930856),(1095,2454456317570733495200563322945562),(1096,810742502202261534),(1097,1067456478330691757),(1098,15839232180),(1099,103366174056621),(1100,103366643884202),(1103,986399381082292371),(1105,279807093454690238819551412241),(1108,2454451367624149564035898955472913),(1109,299615645461932319828600889361),(1111,837755298839748666),(1112,846779545021571211),(1113,102816686710944),(1114,1099010266178748588),(1115,2089328376143321538249571944243214),(1117,111225898316026438285582384),(1118,12550865072),(1119,132503702012073),(1120,134156593750204),(1122,104576031423286146071388186),(1123,990912328639144093),(1124,13355929156955920621615),(1125,1058466322915647630),(1127,1245273),(1128,10201276503),(1131,11812544672),(1132,11745435808),(1133,986380138286637190),(1134,12349464749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1295951,get4 s1295951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1295951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe401fc78f0eed 0x32a01cc23f06ca 0x11f202bc23f06ca 0x1234032c4b106e6) (w 0x7d442481e7010b 0x87410c80570faa 0x21d202bc23f008e 0x7fc0f380950152)) (q (w 0x87410c87d503ea 0xe402b823f008e 0x1af2045c01d0012 0x117405485ff004e) (w 0x187c0fc84af0962 0x22c14482950eee 0x4436580570d6e 0x2400e815506ca))) (q (q (w 0x8fc01c821d0432 0x37c16e85fa8013 0x9e16e8558803b 0x203401cc5090565) (w 0x1fe202bc2bd0326 0x20041434027804e 0x25600280bf0117 0x198406688b70cbd)) (q (w 0x20cc33585f90cca 0x1b445b409b85ba 0x17f435286a10d3e 0x26c30d86590d56) (w 0xa1c011802b109a 0x9340b7812301c6 0x15c174815505ce 0x63c1488095004e)))) (q (q (q (w 0x96415e82b30096 0x8e00487f3101a 0xb9c126881f05d1 0x1fcc12c82bd0566) (w 0x8e01180090522 0x25401182750245 0x203415980570096 0xaf4148825905d2)) (q (w 0x8e00487f3031e 0x220a013c48d0d19 0x92400e406d8492 0x7601180090486) (w 0xe8c04dc2dd1121 0xbb43e582930143 0x7401180090fe6 0x8c00480a08147))) (q (q (w 0x2e624c84b08143 0xf9c05c8381034d 0x55427684eb0d4a 0xb7430e86b30512) (w 0x7405180a1052a 0x130443440b98012 0x32e051815509b2 0x32c202849909cd)) (q (w 0x185c339866507ce 0xa5417080a10172 0x17ea050c0a30512 0x1fcc050886d0136) (w 0x8e00e80230012 0x8c04dc2931179 0x2600e80090fe6 0x21a200ec3db0cc9))))) (q (q (q (q (w 0xdba011c499013e 0x9e415840a18ae2 0x340c240a3842e 0x2e622680070016) (w 0xb9a065c2590305 0x37615e880d0422 0x48a06fc23705cd 0x3b634782b5009a)) (q (w 0xaca086c45f09ad 0x2242090c121113e 0xafc15e812d848e 0xa1a099c2e905da) (w 0x91c065414b8352 0x1142ac415f8482 0x65626584e4830b 0x31e1498291018d))) (q (q (w 0xa4c0ccc2bf1121 0x9ec06382b104d6 0x12f2063c0110cb6 0x13ac2da41a189d6) (w 0x73c26541a789da 0x1d3a0d6c8b5112a 0x13b427583e7072e 0x74e1fc80ec839f)) (q (w 0x6620eac2350431 0xa1c0ccc1a5058a 0x31c34782b7017e 0x7b6008865b04ba) (w 0x196c0f686890d1d 0x66434441ed8022 0xd20ccc0110cb6 0x224411c80890042)))) (q (q (q (w 0xb141638699043e 0x7b4008865b0d12 0x860108184806b 0x31c0cc8035050d) (w 0xd6008865b056e 0x210418683890141 0x8e422f865f0bf2 0x198402f80890442)) (q (w 0x19bc10f82190cd6 0xb1c06581a503aa 0x19cc27684eb0cd2 0x196c01a825903da) (w 0x196a01ac6890022 0x22601a80111016 0x117c050c0090cdd 0x225c0d641858ce6))) (q (q (w 0x19820eac8bd0333 0x16fc3a28751003a 0x88444a8485094a 0x19cc06384eb117a) (w 0x224008865b006a 0x2260c280090cde 0x19aa0c2c2290bf1 0x74c24940898112)) (q (w 0xad426084e50262 0x4432d80350112 0x31c45e819905d2 0x196c01a82b104b2) (w 0xd6050849f0022 0xc34196837f0cbd 0x15fc40983d308f2 0x22601a81cb09da)))))) (q (q (q (q (q (w 0x1682050c0110ed1 0x213432f830d03f6 0x200433081230056 0x5c4159866b012a) (w 0x6ec0f2824f014e 0xba411081f30422 0x4432d84eb05ce 0x243378035018e)) (q (w 0x4432d82c30336 0xdfc23d889483a7 0x7942fc87b50cbe 0x63c11b82470cb2) (w 0x33c004866f006a 0x84173866b0f92 0x38c30b83e10052 0x28415980bf0ab2))) (q (q (w 0x198414380110cb6 0x7b606381d30ce6 0xdf432f81fb01dd 0x19bc12780ab0cca) (w 0x1d42077c1550012 0x1f1c04484c10baa 0x3bc0ed866d116a 0x38c30b83e103da)) (q (w 0x2fc01085590052 0x28415982e705d2 0x1f2433586730cc2 0x196c0e98287019e) (w 0x19bc01a80c70022 0x31c45e40218012 0x1992014c0110cb6 0x55400e845f053e)))) (q (q (q (w 0xba433586730cc2 0xa4110815f0bf2 0x13ac33480210556 0x31c008865b09da) (w 0x76004866f006a 0x1a2415982590359 0x76402581d703be 0x4432d8035003a)) (q (w 0xb1415940098012 0x3940738338803b 0x2c00683388043 0xa631680070c5a) (w 0x3400580070b21 0x1c0c040358e32 0x1c1e34089801a 0x28636e800d0016))) (q (q (w 0x1bc19985c30869 0x3be15d8424818f 0x60600d80110d35 0x5043bd80fb0c89) (w 0x1adc20580c683a7 0x18fc35e86bb0bfe 0x1bea063c0330d8a 0x22320ebc6db0666)) (q (w 0x13cc3ce41ed86ca 0x1e5c205868483ef 0x2c00680070aca 0x34003879683ff) (w 0x5842fa42018016 0x13cc3ad421182c6 0x40c0848638842b 0x196c06986b8842f))))) (q (q (q (q (w 0x1dc43bd421f8c3e 0x80211ac0110416 0x1c2ad42018e16 0x96e38b800b001a) (w 0x8d2134c00d0ab9 0x15a4295423580d6 0x1adc1c380c684d7 0x31e31f85ff02c6)) (q (w 0xa8a0b1c16d05d5 0xb74004426f8022 0x9e612082ea84eb 0x50205ac0b507e9) (w 0x73411a427b80d6 0x82c00a81a284fb 0x17c46540158412 0x13f429680148347))) (q (q (w 0xa7603a8140802b 0x190a087c10f0879 0xa5c29542a381f6 0xa9e24084b0852f) (w 0x180a155c2cf0f79 0xb2c15542b790c2 0xb1600887528557 0x1412163c3290f71)) (q (w 0x102c21642cb919e 0xb2e01982ca859f 0x141a16bc397094d 0xc4c1bd42d98022) (w 0x5ac14c42db8e7a 0x116c18e84688533 0x73423b42fd88ae 0xb341a443098022)))) (q (q (q (w 0x560e68014861f 0xff2188c1cd0541 0x141a189c1a5008e 0x17c0a84315880a) (w 0xc5e2a080110efa 0x10fc2e5887b08f1 0xc7603a877a8633 0x1ef2191c87b1191)) (q (w 0xa4414982ab04f2 0xbb412382aa8657 0x9e2155c32b05d2 0xa4414987bd061e) (w 0xbb4123830e84f3 0x1db213cc27905d2 0x145c085430f870e 0x87400d40018002))) (q (q (w 0x88402f819b040a 0x18041c2860e8217 0xf2c1b7420584e2 0x17c43ad88090af2) (w 0xe5c1ed873284e3 0x2195c439086e 0xf4c05b803d002e 0x15fc274814307a2)) (q (w 0x34c2ce85930ede 0x8e40d2821c8003 0xf60058088802f 0x2262c783c907e5) (w 0xefc1a7807304e5 0xfcc1fa8757076a 0x141c3f0831f0ede 0x102c2e5879d0a56))))))) (q (q (q (q (q (q (w 0x194c39a807381fa 0x2de36a87210d2e 0x3f6308839f0e61 0x141c2f88089027d) (w 0x161c1f783d08113 0x50e2f88507027e 0x9a201cc0390561 0x8143ad42398e3e)) (q (w 0x3e607c856684d3 0x9ce207840d0acd 0x22218fc19b041d 0xa5a044c1090816) (w 0x111c26a4109839a 0x1cc32143318896 0x1b34376867f0dd2 0x1274273433b8dee))) (q (q (w 0xd26422872e868b 0x2c003800d0ac9 0x1c0068560869f 0x1b4c3b043598016) (w 0xf321adc6910e36 0x2074154436b875a 0x19aa1b7c4eb097e 0x21ba1b8c65f106e)) (q (w 0x8141b8814104e2 0x5540b781731066 0x13bc2bb852b0ede 0x6b4124818284e3) (w 0x8a1b8c2c30f82 0x3ec0a0437f85a2 0xf6c282438982b2 0x193403a83888743)))) (q (q (q (w 0xe2636286e10cda 0x191403a815903a5 0xe9635d86d90cc6 0xea636188550bfd) (w 0x1c94396810d0e5d 0xb4416680b8821b 0x5640ae85f6875b 0xb44166804e8763)) (q (w 0x6160c2866e876b 0x93a1d2c7570749 0x17e21dbc18f0326 0x1e8a1c1c3b10706) (w 0x5ac323866501f6 0x15b21dfc15502de 0xe9431f43c782b2 0xa8c35c43a583a6))) (q (q (w 0xd1e1a381888547 0x198433983db053d 0x6160c2866f0bf2 0x192c1e4c43f1191) (w 0xfbe12182e687d3 0x50e1ee80d30285 0x3400580070d09 0x192c04486fe87e3)) (q (w 0x56430a40898d86 0x58431c43f382b6 0x5d21fbc3f30c2e 0xfee17482e7049a) (w 0xa721acc71d06b1 0xe9214ec6d70546 0xe143ad43a584ea 0x119c0bb84fa87fb))))) (q (q (q (q (w 0x5de11484a9041a 0x58a1f8c6fd07e1 0xf444341638482 0x103e3e084098196) (w 0x84430a81650bed 0xa40b0834e8423 0x58e1688162885b 0x10ce311886f09d1)) (q (w 0x9ee301827b0cc1 0x192221ac2930f19 0x10b6216802902c2 0x90e12082430409) (w 0x17b409f85830d25 0x160c3ba443981a6 0x1f7221ec5ed1012 0x10f2224c0db0682))) (q (q (w 0x11363ad844b8702 0x10e20e2c2d30389 0xf740ad8507080a 0x64c1bf443984ea) (w 0x113e24680c886ff 0x1102229c37f1092 0x1b6437281110a3e 0x9d421c88470d6e)) (q (w 0x110606983dd02b6 0x113222cc851015d 0x9d406983dd02b6 0x2ac46544418882) (w 0x19f4174824f014e 0xbd4241803d0522 0xb0c3e083411092 0x32c02b81ac814f)))) (q (q (q (w 0xfea055c2c30f82 0x15c3e882e90262 0xac4159803d0522 0xb0c3e0837f0196) (w 0x93c0b8812288b7 0x19f40ef82e9012a 0xfc415882b30522 0xb0c3e082f50196)) (q (w 0x32c24d87e288d3 0x101404e82b30d1a 0x11a409f850701ee 0x1f0421c845b0286) (w 0x9d410184410586 0x34c1ee815b01d6 0xacc18181388873 0x45608a8415118e))) (q (q (w 0x1b3c381800108dd 0x50c08a86050d06 0x91c1248175024e 0xa6c16188bd05d2) (w 0xf7421c82930882 0x60ad80eb04ea 0x179a093c1710555 0xe1c308413982e2)) (q (w 0x96402b41438dca 0x32c0af886c80af 0xf7616883ee8557 0x1b2c1a485db0ca5) (w 0x8d611a861287df 0x22fa21cc80f04bd 0x116e22d84418526 0x11d4242883504ed)))))) (q (q (q (q (q (w 0x10fc202887b0702 0x141c2e5875b039a 0x116c22786b90de6 0x21241bf86ef0de2) (w 0x3ac13a82030dee 0x1be2234c00102b6 0x4234846d87ce 0xe6e1cd88b488d3)) (q (w 0x15f223bc2d110f9 0x1bd437c848f88be 0x22ac2ff44918de2 0x124e36586c30d8e) (w 0x126e37a83fd0dad 0x11da18ac31509c9 0x27e1688495013e 0xff605083fd06b1))) (q (q (w 0x56c23682750935 0xbba23bc4690002 0x1154321819f081a 0x180c250812708ae) (w 0x6e41cb838b1192 0x141c21f839110f6 0x1bcc2e585ed0eb6 0x1bdc37886f50d72)) (q (w 0x22bc35d419f8dda 0x49c1a0833a85df 0xe5c06d86030fba 0x1bd40cf875b0702) (w 0xda4101884902b6 0x413a847708da 0x29c19d412788d2 0xa7c30181c5048e)))) (q (q (q (w 0x1bd410188bd0442 0xa4414987bc8677 0x22f219dc2f50676 0x15c24881990512) (w 0x1bc437a845f0676 0x80c16182750df2 0x11a4093847708da 0xfda000c15b0002)) (q (w 0x2242093c1550a4a 0x12c219dc3dd10e2 0x2324242833b0492 0x80c229866d0f8e) (w 0x22ea19dc66b0cb6 0x14d40c382250496 0x130426184c5051a 0x117c3b383910afa))) (q (q (w 0x10141a9833b0cde 0x197410a85070702 0x16f41f386670caa 0x19c42e5887b0ea6) (w 0x4339866b04ea 0x19ba093c0eb024e 0x117c26082d110d2 0xa4c2be85051122)) (q (w 0x19ac09382890522 0x413a867307ce 0x10ec1038592824f 0x1984053865f070a) (w 0xacc0ef80950246 0x91c15580ab110e 0xa7c2fc81c50482 0x884334867308be))))) (q (q (q (q (w 0xb0c1748155117a 0x3ac093845b0cde 0x334000866b0406 0x123c33740ab8002) (w 0x19cc1f3866b08b6 0x409380ab0512 0x613a820301d6 0x9ea055c1fd049d)) (q (w 0xe92093c2750546 0x640bb42079066 0x5de22f88568033 0x83408381050031) (w 0x8a41cb88090282 0x17c4291815d00d6 0x88439f85f48033 0x41616982e7038a))) (q (q (w 0xa44149837f0051 0x14ac2a08105020f 0x187c2298631039a 0x413a82030c2e) (w 0x18bc2de8176820b 0x17d40aec6370ea6 0x4143198275038a 0x85600082d30aa2)) (q (w 0x16f42a081770031 0x4e42fa87530a56 0xa4414986370052 0x187c0828633042a) (w 0xb4c2a886210c2e 0x18c200cc00104ea 0xfec15c84530212 0x185407d82750406)))) (q (q (q (w 0x64083861f0c2e 0x2bc3ee41058002 0x94c07740af8682 0x179414b84570166) (w 0x2bc31881cd087e 0x188c317884908be 0x50402f807500e2 0x17b431385230372)) (q (w 0x18dc039813f0be2 0x18ac13a82030c6a 0x3ec1f986210c32 0x187c30b80190c2a) (w 0x2ce00081050c66 0x19241668247069d 0xec417482ed0886 0x9e2077c15502b2))) (q (q (w 0x2bc373410582e6 0x148c0a0805f00ea 0x2dc07d87070be2 0x9d400c86cb0ca6) (w 0x184a05bc2031092 0xba4083c06b02e6 0xfbc07d82b90282 0x148c28686cb0ca6)) (q (w 0x80c05b85f10a56 0x2cc14a801904ea 0xb3412383fc816f 0xba417682050486) (w 0xa741ed82710eb6 0x4e613a85f10a46 0xf0439d87390799 0x1d441c8807108be)))))))) (q (q (q (q (q (q (q (w 0xd043a481d30112 0x36406b80db0fba 0xcc4226838106a6 0x17541ed85070eb6) (w 0x6e42f885230ea6 0x49a038c2030bda 0x112435d4089820a 0x141c3ad88af0702)) (q (w 0x4e404483db00e2 0x212413a85f10a46 0x6410184530406 0x1c605b80b3052a) (w 0x201c06dc43f0649 0x81c0a1814101ee 0x41613a83891066 0x3ec32880db0c99))) (q (q (w 0x1372093c0f7100e 0x182c308832d039a 0x17c035837b0c1a 0x74c09381408273) (w 0x3e209cc2750272 0x17fc206806b0726 0x4e433c86b50c7e 0xe042028275020a)) (q (w 0x49c08440f986a6 0xb340ff80350162 0xc9c17487990572 0x10143d680f902e6) (w 0xf6c283875b0662 0x148c43d88290112 0x1d4c2f885cb0baa 0x6413a80b700e2)))) (q (q (q (w 0x6407780b3052a 0xcea038c0b3052a 0x141c3ad84050702 0x172c43d8295019a) (w 0x22603882750166 0xbb416882cd0259 0x19ca05bc17305d2 0x19bc3a985bd02ee)) (q (w 0x17e41c180890cd6 0x2cc14a8071016e 0x1c0a00cc2750032 0x1c6c398864f00e6) (w 0x82a038c6d30d22 0x19241a740738f02 0x1a34098809c8113 0x116c12780ab03e6))) (q (q (w 0xb0c1748175117a 0x9240ae86328167 0x9d410185f50166 0x2ce00c88bd0002) (w 0x15c3e882270245 0xacc01e80950096 0x1f0422280cb110e 0x2ac44a40b78586)) (q (w 0x80c42480b7076e 0x2cc16082c3117a 0xb5c39940cd8032 0x20cc0a040ef8c26) (w 0x120c07b80ed0682 0x3e61618275013a 0x15043b7820b0396 0x184c077806b0b8e))))) (q (q (q (q (w 0x55445e822104ea 0x1bd2082c2c305d2 0x42621d84a707b6 0x146c10285c10b26) (w 0x3e407683410a42 0x55445e82210906 0x422076c2c305d2 0x14fc3a5878b0b7a)) (q (w 0x9d410288330416 0x14fc1c0884281f3 0xf6c2b0820b004a 0x183c37a812100d6) (w 0x94007407180e2 0x180a012c381072e 0x82c21d806b07b6 0x171c2e285410f16))) (q (q (w 0xe040494109894e 0x77c07c80710212 0x41407681cb08f6 0x212444a8199090a) (w 0xb04066818f0492 0x88413a82030166 0xb0c1748155117a 0x29c31140718032)) (q (w 0x1cc04a80750246 0x15c0e581df01ee 0x57c01488870566 0x5cc1268241048e) (w 0x8840aa8071038a 0x9d410188bd05d2 0x6416187c10002 0xa4449889480e3)))) (q (q (q (w 0x1c414882950526 0x1c600c80010586 0x24e14a81730265 0x22f41248849016d) (w 0x19cc22f81848167 0xe0c059866f0cd6 0x185c14a80930582 0x80c000801900e2)) (q (w 0x17dc1cb864e8003 0xe041be82048033 0x1ae41d486b680e3 0x2de43381e08127) (w 0x187a03dc0e700f5 0x442be40cd8926 0x19ec2b080ed88be 0x1b9a07cc55b0ad6))) (q (q (w 0x82082c61300de 0x44152402181c2 0x48600882a88213 0xb7a093c0110541) (w 0x443be412d8022 0x4e638b82848267 0xb3a0a1c427106d 0x107c1e341598832)) (q (w 0x27e0c9809e82bb 0x22ea087c167021d 0x13c40bb416789e2 0x8e0c9802282ef) (w 0x2520bcc17903a1 0x4405a40958186 0x30e0b281ce816b 0x211a0c2c4f5053d)))))) (q (q (q (q (q (w 0x4414b41938856 0x74620d832a839f 0x4520e9c011077d 0x4402041158592) (w 0x78621188c48083 0x3720ffc0110621 0xb740c940dd8522 0x81e1c3836c8327)) (q (w 0x11fc15884510305 0xbec1d34183901a 0x129c20e8726842b 0x840b08564844b) (w 0x53c0a6807900ee 0x1f0c2b0402180f6 0x1de19c800f0ad6 0x1f6c2e082250415))) (q (q (w 0x16742c985970a82 0x1dc04682050876 0x1214141815300be 0x32c44a81df0492) (w 0x7cc12c825d06e2 0x1f0404e82b30396 0x8840b681550586 0x1e6000816b119e)) (q (w 0x7f40f283710561 0x5861618057112a 0x3bc37f81670e05 0x165c2c485c107ea) (w 0x1812077c4370b26 0x1d241cf860303de 0x120c183832d01de 0x3f403b82ad005a)))) (q (q (q (w 0x6ec0e08485050e 0x8841db824f112a 0xb642480f7119e 0x138c1ae84c9082d) (w 0x1234013803d08fa 0x2124016885d0492 0x45c0a3816105ea 0x1e40a2811f0236)) (q (w 0x55416187c10406 0x40b5816d02d2 0x7e401e402d917a 0x1814447861280ef) (w 0x193a03cc6110c06 0x1cc438186f504ce 0x17dc205807881df 0x1e607788a30c0a))) (q (q (w 0x1d2400c83970d45 0x1e400cc5070eb6 0xad406580f70932 0x121403b82b110ca) (w 0xa4c1488895119e 0x5a40b6816b005a 0xb0c3e0800102aa 0xa4417a8408805b)) (q (w 0xba417581610526 0xb0c3e0802d1162 0x662016c0010406 0x7c40584079876e) (w 0xfc43de82390112 0xbe41b0827681df 0x139c27183c5082e 0x108406340fd832e))))) (q (q (q (q (w 0x4435c86c90d76 0x31e21b85070b26 0x45e32883e90c99 0x1bfc38283c90e01) (w 0x21ec08bc1170816 0x31c17780110b96 0x3bc07e8485015a 0xc52063c20300f2)) (q (w 0x46e05884cb0022 0x24c26a84810fbd 0x443ed87450d96 0x10dc28385930b2a) (w 0x139c27184050982 0x3940bf4161832e 0x3d433d880103cb 0x443ed8093010e))) (q (q (w 0x80c21b85070b26 0x3d4072808a83df 0xffc407834b0776 0x125c18281ef080a) (w 0xc0c08d819702c2 0x1e41ee8249018e 0x5b40b481550406 0xb9c000816b119e)) (q (w 0xe7c2ff408b805a 0x10140ca41618d8e 0x65600c85070606 0x32424281610022) (w 0x27c22983b71092 0x80c17382210116 0x5b40b48155005a 0x22e000816b119e)))) (q (q (q (w 0x8a40b0c45f0309 0x1b1c36186cb0bfe 0x640f8c01103df 0x1b2c0bb85fe83e7) (w 0x442e086c70d86 0x5de21b85070b2e 0x8143cd849d04ad 0xffc0f780110eb6)) (q (w 0x2c20bbc177080a 0x7ca0fec3fd0022 0x1724020417782ee 0x69c2c9857f0b12) (w 0x1b2c30f86bb05de 0x1ad436186c90cf2 0x233c00886c50d72 0x12c424281168083))) (q (q (w 0x1d6c177887b0702 0x233c02085070b96 0x104426f82a6822f 0x204c2e48093064a) (w 0x69e361843f0fb6 0x206c1e88263097d 0x11742d984db0b06 0x1214259854908e6)) (q (w 0x12c4139832d0756 0xe041c9840107fe 0x175421b843b080a 0x17fc21f81a70b26) (w 0x1b2435f86cb0c7e 0x1b1435c86b50d86 0x36c37841a78322 0x33c1e886f70de6))))))) (q (q (q (q (q (q (w 0xc141dc825f050e 0xeac25981bd08d6 0x21ec1c085af07fe 0x1d6c20285831036) (w 0x4428385ed0b96 0xb8c0c88117034e 0x22c16682d102ee 0x5a40b6816b119e)) (q (w 0x36e01681550002 0x2c003843f0ab5 0x21ec3d68325001a 0x17b42e584051036) (w 0x8e401a80110a0e 0xb406d80ef0162 0x5ac467816902aa 0x22c16882cd0002))) (q (q (w 0x10041a082688117 0x4400c82d9080a 0x36e101845303de 0x121c23284671049) (w 0x228c0c280c303d6 0x17fc30f80b10452 0x1b2433c86bf0d96 0x4436286c70d6a)) (q (w 0x2c20c8c1950187 0xc0c08d41958046 0xb840c8802301de 0x22c14482930522) (w 0x5a40aa802d01b6 0x40b588cf02da 0x97c0a581888117 0x7cc08dc11d0232)))) (q (q (q (w 0xac038414b831e 0x101421c82871002 0x64283875b0232 0xb4101814b03e2) (w 0x233c0b6816902aa 0x22c0a3814502d6 0xd1c241402b8002 0x212412f82870352)) (q (w 0x2bc0fe4071831e 0x43442988c88323 0x1d7c26084850742 0x1394273819f03de) (w 0x1d1443d820506d2 0x17b42e5875b080a 0x55401680c30a0e 0x40b588cf02da))) (q (q (w 0xb8414882930512 0x64400c410d8056 0x27c05880b90022 0xac1498291021a) (w 0x5a40aa802d0406 0x51c0b588cf02da 0x45a015c0010116 0x5540c782490236)) (q (w 0x22c0a2816b02d2 0xb401584530002 0x31c33e40b98406 0x5a40aa80ef059a) (w 0x40b588cf02da 0xf74016820308a6 0x1a063c0b90056 0x141c40084050f5a))))) (q (q (q (q (w 0x2c412f8011050e 0x13942d782ae821b 0xc3a08bc1970f72 0x3d404986b70fb6) (w 0x24e2ff867b022e 0x45c26480f50695 0x101427285af0316 0xb3404980110a0e)) (q (w 0x31c08e8119021a 0x5ac467816d02aa 0x114c000808b028a 0xac1ee802d0406) (w 0x21ac1d0408b8172 0x1014011804f0f7a 0xb840ca80110a0e 0x22c14482930522))) (q (q (w 0x5540b588cf0056 0x3ba015c02d0002 0xec01681f3048e 0xb4416682ed0002) (w 0x492045c02b05d2 0x54407980450176 0xf5446780e1029a 0xec015802d0116)) (q (w 0x39c0c4408b8002 0x5dc08e81190296 0x401d802d048e 0xac17482d105da) (w 0x3dc0e7408b8116 0xd404081cd029e 0x22c3d881fd0162 0xae4101802d0002)))) (q (q (q (w 0xac17482d1059a 0x233c07080a48117 0x10e2049c2ed07aa 0x53414380bb026a) (w 0x70410880f101c2 0xbb401d82470376 0x14aa052c2e9059a 0xd40708011062e)) (q (w 0x22c052842d0162 0xb3416882210126 0x401d82e905da 0x22e101802d0056) (w 0x2c0038397001d 0x1e643d68359001a 0x30c283875b080a 0x3dc25c81208173))) (q (q (w 0x53c286887b1192 0x14ac2e5875b0942 0xe842be81cd0102 0x8e401a81fd0022) (w 0x58c1ac80b1009e 0x2e646780b904f2 0x844169807905d5 0xb4c26088b48177)) (q (w 0x13c21680110742 0x2ec13c81630162 0xa4c14882950172 0x4101808b0512) (w 0x1c2045c02b005a 0x1f7408c834701ce 0x7bc42580110032 0x80c424824701b6)))))) (q (q (q (q (q (w 0x2ba038c0010076 0xeb40fe80ef0102 0x27c05b80710f62 0xbb401d802d0116) (w 0xb3410180010126 0xa1a038c02b05d2 0x17c128820d0336 0x14ac0a8826f0a82)) (q (w 0x8400880e101ee 0x2943d880b1085a 0xae4166822100e2 0x80c01d82e905da) (w 0x27c015802d0002 0x101c3af40218116 0x440fe875b0502 0x43c07c40718162))) (q (q (w 0x1f4175824f00f6 0x117c038842d05a6 0x13c46780110afa 0xa4414a83590162) (w 0x27c01082890526 0xb400082030116 0x16b409940218056 0x14ac0e7854101ee)) (q (w 0x2c401a8011039a 0xae416682210492 0x1c617483dd05da 0x1c24283c90ab5) (w 0x1eb4270800d0016 0x141c260887b080a 0xd400883a10b96 0x2c402787bd0472)))) (q (q (q (w 0x233c14882930512 0x80c2298071052a 0x4016802b0042 0x182c24283c8800f) (w 0x59416984e31046 0x1c260887b085a 0xa400883a10b96 0x13c3de8239006a)) (q (w 0xa4414a87f10162 0x114c03882890526 0x4101802b0042 0xedc33e4001805a) (w 0x91c46b4007859a 0x36148817a8017 0x39414184310f2d 0x802010c14501ce))) (q (q (w 0xb0c01180570882 0xe0422e84b48057 0x4cc0a184550442 0x1b6a016c06f061a) (w 0x1f9424588110842 0x1394202857f0df6 0xeec23d840280e3 0x1c408f830310ca)) (q (w 0x1304010828704ba 0x1d4403c80ab0376 0x16fc1448745117a 0x12140b3877f0b7a) (w 0x1c540b482c3112a 0x1c4c375816b11a2 0x5b439b80070e1a 0x1c3a003c7110e86))))) (q (q (q (q (w 0xb440c380c90912 0xe3c1ca84e30a6a 0xa340b384a9090a 0x16f426084c50986) (w 0x4416287670afa 0x1cdc3a180070d7a 0x1b440b686070e22 0x1c2434386290e2a)) (q (w 0x1c4c375816b11a2 0x3f2003c70d1092 0x123444a82590a22 0x1a2010c2c30056) (w 0x354298830b0a02 0xebc16a833701a2 0x1a1c36886fb037e 0x1c4c21f86eb0e12))) (q (q (w 0xb1a034c5ed0b06 0x138c270807185c6 0x12b41ce885e80f3 0x1354298845d0756) (w 0x1b6c03480790982 0x12141968351005a 0x21ec2bc84750632 0x10fc0e685410372)) (q (w 0x17b42e585f10baa 0x44162870f0a56 0x1c01086bd08a6 0x5a410187130e1a) (w 0x18a438a816d0c0e 0x1bac0b588d10e16 0x5bc32340078002 0x8606980fb0c52)))) (q (q (q (w 0xb600380010cc9 0xb0c015805703a9 0x5bc32380fb0d7a 0x5040698629052a) (w 0x17c429181551012 0x2743f1889480d3 0x1e6c161802b00ae 0x3ec0df80f70d7a)) (q (w 0x18a432380d309d2 0x181c0b98171119e 0x1a403a806b0db6 0x1bac2f885230b0e) (w 0xae0aa80010406 0x1dc0fc83710135 0x22543e0809d0566 0x9d401540698586))) (q (q (w 0x1bea015c02d000e 0x18a40ba8055022a 0x1c4c3758155119e 0x72c07b809c80ab) (w 0x15043b7820b0282 0x1d0c24284a50b8e 0x8841db8711112a 0xa540b788bd0166)) (q (w 0x80c303806b00aa 0x1c13a81550002 0xc1c42640558586 0x17c36d87fd07a6) (w 0x20240c9813f0b0e 0x233c31480d30be2 0x15403cc17302e2 0xb4003827502aa))))))))) (q (q (q (q (q (q (q (q (w 0x15600086eb0056 0x55440480210281 0x181a010c5f10a46 0x1af4010806b00f2) (w 0x55400086eb00aa 0xac016800704ea 0xae069856c800f 0x322016c2911165)) (q (w 0x109202ac18d1092 0x9ac12a825300c6 0x73418481330912 0x59c24280550e1e) (w 0x181c38685bd0a7a 0x44005875309de 0x1c4c38886bd0402 0x80c36887150e12))) (q (q (w 0x88417482b90002 0xba416182d105da 0x221a005c007001a 0x66424a80770196) (w 0x5202ac7c1112a 0x131429e846708be 0xb2c277857d0e1e 0x233c00881eb013e)) (q (w 0x1c4c38886bd0402 0x15438a86870e12 0xa4c14a82eb0442 0x34000800b0512) (w 0xb441004015800e 0x40058293002a 0x802005c007001a 0x400587f1086a)))) (q (q (q (w 0x15f2003c007001a 0x1d42005c3eb0e86 0x1f3a00ac1670e8e 0x10435e4079834a) (w 0x76c0c140418022 0x17fc0b086bc80f7 0x1f600886c70d86 0x20635c83db0d79)) (q (w 0x193a03ec01100fa 0x22e319866f0056 0x60415e82bf0bf5 0x26e0a482868127) (w 0x7b203fc09300fd 0x10d403f823f06ea 0x192c015866a80ff 0x24e37886c30c5e))) (q (q (w 0x22e37a808b0d8d 0x1b2c329802b0ce5 0x112a015c6f90c6e 0xe5429a409d81a6) (w 0x1af423785fe814b 0x6c402181788157 0x182c3e1870c8087 0x2be0b781710c5e)) (q (w 0x2960c3838f0149 0x115c239804308e9 0x13142ea87411026 0xf840d084db0efe) (w 0xa54443861d04a2 0x21b424280770512 0x66421f818d03d6 0x15c35681ad112a))))) (q (q (q (q (w 0x1a9c16187c10536 0x1acc357845f0d62 0x186c09786a48087 0x29c34f40b38d42) (w 0x77c04a80b30246 0x18740c182b301a6 0x5cc123815f0012 0x6142fe81c502da)) (q (w 0x55442482c30d4a 0x1aac22f801b0d42 0x27c1d186b30d5e 0xe8c173861b0442) (w 0x6c3558043013e 0xb0c3e080070d42 0xba414980548087 0xb0c02182eb005a))) (q (q (w 0xfe41ae84168087 0x4c4271847d0992 0x7402b8027091a 0x8c20780cb001a) (w 0xb0c03687c11092 0x51c05140438086 0xa4c44a806900ee 0xb0c3e088bd0cfa)) (q (w 0x3740a2828680ab 0x8dc0cc80cb003a 0x1f0402a82e50466 0x243b340558586) (w 0x2633786730cd6 0x1cb437187ab0e05 0x17a437340698dea 0x5439787070c26)))) (q (q (q (w 0x540348730802b 0x1cac0578726802b 0x23c004813f002a 0x4c42738485015a) (w 0x3a44678175022a 0x130411e822102aa 0x33c07b82c30736 0xf6c0b04009817e)) (q (w 0x15842ad856b001e 0x2407187890f9a 0x88402a81550406 0x20340ec81cb047a) (w 0xb9406e8287017e 0x8cc0658199003a 0xb0c3e08043046e 0x225403b88988013))) (q (q (w 0x2445e867d0526 0x1e2004c2c30f82 0xb0c04f807b046e 0xbac0168198801f) (w 0x212400782c30012 0x1e3c36040098086 0x10c004806d047e 0x602004c2c30f82)) (q (w 0x151a003c009000e 0x1c4c386870f0e86 0x1f4365400f8e22 0x88429940158022) (w 0xb600880150162 0x8ac116828b09f9 0x1b0c30f86bd0bfe 0x1b2c36386bf0cf2)))))) (q (q (q (q (q (w 0x10e008812d002a 0x3040a981ab11b5 0x8140438091107a 0x87202ac0190eb6) (w 0x22d418682e30f4e 0x10fc0cd84c10e9a 0x1c54387800f0ece 0x1bac38887130e1a)) (q (w 0x10c2f681b900aa 0x5540b6816b119e 0x1c46e813b0406 0x282034c0090076) (w 0x1d34183830d0b4e 0x17b425481b90702 0xb14008845f0b7a 0x2c41ac804f087e))) (q (q (w 0x8dc11c87bd006a 0x3417681390442 0x1c46e800900d2 0xb6c40883ec80d3) (w 0x9a404883411196 0x233c034803b0032 0x5540b6816b0086 0x2400382030276)) (q (w 0xb8c40c81668077 0x6dc0a140778442 0x201402f80910f4e 0x1dc17382cd0402) (w 0x1d9c2de85790982 0x1c3438a82c50be2 0xec35e86eb0e22 0x5ac02188cf11ba)))) (q (q (q (w 0x80c09d815502da 0x11fa01dc009000e 0x17040b3848503ba 0xd64027801109de) (w 0x4e411082370162 0x1a401d800d05da 0x1c46e80091092 0x1c4400587148077)) (q (w 0x233c0b4828900aa 0xec14a816d0086 0x1c101813b02aa 0x22a430440438012) (w 0x13c446825b0402 0x10c04f802906b2 0xa541488289000e 0xb940b681550526))) (q (q (w 0xf8407640438076 0x2c41ac804f04b6 0x10c3db80290f7a 0xa2414882950526) (w 0xee00380090076 0x5d401682d301bd 0x33414488dd02aa 0x79a021c0110d7a)) (q (w 0x9fc41888dd0686 0x10410e821b0356 0x10c11e81710106 0x55410f812f0d6e) (w 0x1af436186c70d72 0x10600886cb0102 0x1f401682210625 0x10414a817311ba))))) (q (q (q (q (w 0x10600886cb02aa 0x10202ac2370625 0x10601d80070012 0x7f2034c0ab0d8d) (w 0x804014875b013a 0x10f203cc8910f7a 0x180c2fc85f501a6 0x1d6c2378381040a)) (q (w 0x29203dc5f10f16 0x12a4261807d8912 0x1d0c3b38167051a 0x1c3c314800b0c0e) (w 0x1c5438486d10d0e 0x170403d87130e1a 0x812047c8cf09de 0x18cc3ad80d3089a))) (q (q (w 0x24637a87110cde 0xb4c1738221011e 0x233c03c826102ea 0x55402088dd00aa) (w 0x23e00480070076 0x23c166823d05cd 0x55401d88cf00f2 0x1c46e80550082)) (q (w 0x1534139408f8012 0x115c0d9828f0722 0x1d6c21b84c50e72 0xcc43a8845f091e) (w 0x13c12d8201087e 0x22411c803506b2 0x6e43a285f10f16 0x166c1a240358bda)))) (q (q (q (w 0x641c08205080a 0x17c43c5875b086e 0x130c0d9807c8113 0x1d9c24781670952) (w 0x1c3427785c10e86 0x1a1c36887090e2a 0x1c3c00786070e22 0xb9c11080890e26)) (q (w 0x6e401a8261059a 0x1c46e80550bda 0xf6c100400f8012 0x1bc203ec7bd009e) (w 0x1402044c3db056e 0x36406b827300c2 0x3ec0ae81d10282 0x194c339861307b2))) (q (q (w 0x1a5c36a87210d96 0x22437a40958df2 0x1152044c09507b6 0x1d0c21f856d0796) (w 0x1c3438786470cca 0x1af437587110e26 0xb3417382210112 0x5cc0b7800f00fa)) (q (w 0x55401d808f01d6 0x6e42f8878b0a46 0x10427785c10bda 0x2400388dd00aa) (w 0xac2478092801f 0x11bc305402b8116 0x17c43c5800b091e 0xe341ad400b919e))))))) (q (q (q (q (q (q (w 0x118c41384c50eb6 0x1cc4388860f08c2 0xb2c2be800b0e4e 0x2e46785ed0e8a) (w 0x1ccc38a846f0c25 0x7ac01581710016 0x148c0aa88cf00f2 0xa5414985f10f16)) (q (w 0x10400782890522 0x2c2005c03b0012 0x1adc1668083002e 0x87c11e812f05ce) (w 0x1ae436386c30d7a 0x233c0aa80110086 0x5e219865e801f 0xc340a1842903f5))) (q (q (w 0x1baa015c155002e 0xe1431440418936 0x10400b802b0286 0x15e42f7805f0126) (w 0x17c40d288050a46 0x8f4467815500f2 0x148c045401782ea 0xb9c16685f1002e)) (q (w 0x3c0aa8175047a 0x1c01d800b013e 0x130403b40178012 0x1ec38687150ece) (w 0x13bc2e088cf02aa 0xb9c46781550122 0x3c00b81c505a6 0x1c01d800b013e)))) (q (q (q (w 0x3b412d400f8012 0xa4c0588359009e 0x233c00782890522 0x3e005809f0012) (w 0x1d14262826d09b5 0x117c1cb85950bae 0x2040d7822b0156 0x19e436186bd0bfe)) (q (w 0x1b2c36486c70d7e 0x56008802d002a 0xd0422c80c50049 0x141c00c8205080a) (w 0x223200bc8490eb6 0xb9c02f82cd100a 0x130403b86eb0042 0x1c54332870d0ece))) (q (q (w 0x1c01d80170e16 0x13bc2e0816f052a 0x542f8878b00d2 0x5cc005809f01d6) (w 0x960048155001e 0x5041c081a30409 0x21cc337875b0032 0x17c429180250e22)) (q (w 0x5cc00a816f0076 0x2c04f800f01d6 0x7da00cc00902aa 0x1bc4301839706ae) (w 0xf941ed86cd0dda 0x1e2c291809507c6 0x9627785c10be2 0x1efc085838f0951))))) (q (q (q (q (w 0xf2c06b84f70fee 0xf5c2b6801300c2 0x181c3a1802107be 0x1b4434386470cca) (w 0x1bac38687150e12 0x148c0aa80250d7a 0x17042f681b90be2 0xf6c388401389de)) (q (w 0x6400987330dea 0x3ac0b9816f002a 0x55401d8009001e 0x2e005809f08e2) (w 0x804014815b00f1 0x3e05880111122 0xb4c11e83830069 0xa2407582e905da))) (q (q (w 0x96c008848f001e 0x15410080b1009e 0x1edc006803b0012 0x5a007c0070016) (w 0xbb4169823d0706 0x3c247828905d2 0x2c4008804f0076 0x8041ac825b0012)) (q (w 0x3400387b711b2 0x1edc006807d0016 0x2e003800b11b2 0x11f419480a90f21) (w 0x123443a8065001f 0x1fc424880500aa 0x1e3c1b28533111a 0x2c0038203047e)))) (q (q (q (w 0x69402340078012 0x2e1d781588013 0xc12009c39900b9 0x8ec00440158ba6) (w 0x21740fa80228013 0xd7c13b4017889e 0x1241bc82f90602 0xbfc1cc80148033)) (q (w 0x8ec0d28218802b 0x9626f82c68043 0xa643187d10eb1 0xae02680451061) (w 0x1732016c3b306d5 0x168c20040358232 0x1434084403b8686 0x13e40f040418b6e))) (q (q (w 0xd841b382768087 0x11e17c8884808b 0x12636d84f30dcd 0x13610084f3009d) (w 0x7341a484f30e1d 0x176019829b0302 0x10e01980430281 0x1f04246885904ed)) (q (w 0x19627986bc80c3 0x502034c033079d 0xcc1fa40778066 0x1ee01983d280f3) (w 0x6a03ec03306d9 0xcc2af401b8066 0x206019818080ff 0x1ca041c0330169)))))) (q (q (q (q (q (w 0xcc00040738066 0x22601982068003 0x1a2003c033000d 0x40c041403386c6) (w 0x22e05e81368107 0x1cd2047c0fb00ed 0x4c028409189e6 0x9f4332401386f6)) (q (w 0xffa028c6070e1e 0x13da045c1130116 0x1744031806701a2 0x160c263820b0222) (w 0x16dc2d983c10a82 0xebc25d847900fe 0x19e09e806880c7 0xbdc3b185ab0369))) (q (q (w 0xc84178832f0b9e 0x71c25d844709a6 0x10fc186876500ce 0x1fe3ca810880d3) (w 0xd618287b90069 0x24e0c48831069a 0x1da03cc40b00f1 0xb9c0aa82b900fe)) (q (w 0x216203bc01105da 0x40c03c407f815a 0x2563f4800680f3 0x1a04ec37f0fd1) (w 0x274003409f89d6 0x21d40e18784813b 0x28e03580728143 0x2052c7fb0e19)))) (q (q (q (w 0x80402783a309e6 0x2053c2930522 0x8d2055c6650fce 0x13cc36587070692) (w 0x1bea056c0810002 0x2ac05686bd00a2 0x14cc0aa8221049a 0x192028c081001a)) (q (w 0xaa032c34900ba 0x1fc1bd40038006 0xc4c446402b8e7a 0x144056820080ff) (w 0x181c2798612815b 0xffc07b807300d6 0xec02c808b1102 0xcf427284e70956))) (q (q (w 0xb9c11080ad082a 0xdfc00b80a700ca 0x5c40b480ab1092 0x1b4003801b02aa) (w 0x29c174401785a6 0x5e16980170fe2 0x10d43f8800d0099 0xd24424885c801b)) (q (w 0x3ec051403b8396 0xac2ec809a809b 0x1ffc21f8479065a 0x1c00682e7000e) (w 0xc40be881680b3 0x40404c8707005e 0x4a407b810301fe 0x9440ff81210576))))) (q (q (q (q (w 0x1e4c43d851300b2 0x1c8c10585390a7e 0x1f9c0b586370e5e 0x8841268613009a) (w 0x340aa83b505ce 0x14c095402f800e 0x21c08b805b0316 0x16cc40d80630e0e)) (q (w 0xcb421f88cf08f2 0x1c8c01587ff0df2 0x88439786d50d2e 0x5ac31b824d0c26) (w 0xbc02f8007001a 0x934309804d0fce 0x13c17382610442 0x13cc0068155076a))) (q (q (w 0x912015c0070122 0x49c17e822304a6 0x150428681b90412 0x121446485b70b66) (w 0x127c0cd81bd095e 0x8ba017c43f035e 0xe7401b8005003e 0x9240c784b30392)) (q (w 0x1c1c2c7800a803f 0x97c0ff80350aaa 0x2e39186cb04a2 0xcb4383840b0105) (w 0x39c0498831010e 0x5400582870292 0x184c017801f08d6 0x1b2c048863b0532)))) (q (q (q (w 0x1cbc34b87210e46 0x1b415c8249031e 0x2e00384f30df2 0x55c03b81070c6d) (w 0x1be400580ab01f6 0x1b412487ff0572 0x1b2c329803b0056 0x5c229801b09e6)) (q (w 0x2e0538007001a 0x18a403581730c0d 0x5607d815700ee 0x140d480e7045d) (w 0x21c0c44005831e 0x40c0a986fb01ca 0x16dc286810901ee 0x7e418832d08f2))) (q (q (w 0x6424b846b0069 0xdcc1bb84b10966 0xae01280c48033 0x94429e831f050d) (w 0xebc084836f0aa6 0x6401586fb0206 0x7c3cf805f0292 0x1bac00a87e7000a)) (q (w 0x1b412482b9014a 0x1c2c003800d013e 0x1c3c04a87130d7a 0x5240bf879e800b) (w 0xe0018152802b 0xd0c23c8585037d 0x51400988cf065a 0x7940c58003019e)))))))) (q (q (q (q (q (w 0x155a001c5b9002a 0x23407a80e7022e 0x2940014013859a 0x5ac009870f0e26) (w 0x934303804d0fce 0x1410085330442 0x78c00586bd0c8e 0x27c00b801b014e)) (q (w 0x114c032800d02aa 0x2541bf8095000e 0x1b6c02480008007 0x604f801b0006) (w 0xfa001c049000d 0x1782002c23f06ca 0x8fc002836511ba 0x1fc4248084800b))) (q (q (w 0x140c7818d100a 0x1fa002c23f06ca 0x8fc1b2818f091a 0x400280028017) (w 0xfe420b4001812a 0x123423e8131078a 0x7a4013833f1182 0xf402582910faa)) (q (w 0x212406588870566 0xb0c1bf806d0f82 0x1c04a80010092 0x604a8007001a) (w 0x143c001c3c30695 0x104c2d740058b5e 0x46008808e8027 0x1ca00ac18d00a9)))) (q (q (q (w 0xbe4022401785ba 0x2e0c6800a8033 0x6200fc2f30059 0x1427240198602) (w 0x1c32013c2d3082a 0xef424286eb00d2 0x141a583ab09c2 0x4c1b4849f0a1e)) (q (w 0x32015c001000e 0xac26f870b00e2 0x7a016c713000e 0x50c1aa833501aa) (w 0x18a4464847900f6 0x5ac43d85830af2 0x199429c853b0a7e 0x181c037804d0416))) (q (q (w 0x884126808100ca 0x19f418d80670faa 0x5543dc830d0522 0x1bac38680a50402) (w 0x191c3848687001a 0x1f0403687130056 0x9c1bf84eb005a 0x400386bd06d2)) (q (w 0x133c019401f8e1e 0xef42428069099a 0x141a580a509c2 0xc341b4849f0e1e) (w 0x1c4c00986eb0e1a 0x1b4100400589e6 0x41d58004804f 0x84a002c0070052))))) (q (q (q (q (w 0x5402e81030082 0xb4c10086bd0c8e 0x415c82cd0586 0x233c24540158e1e) (w 0x144375858302d6 0x11cc3ea85b30072 0x8042428291101e 0x75c00a806d09ce)) (q (w 0x1c4c3d480a50e1e 0x1bec42485af06fe 0x1c006800106d2 0x125c00140158e1a) (w 0x139c272848d107e 0x143a001c00106d2 0x41b48013000a 0x2a410a40058fd2))) (q (q (w 0x114c43a84cb100a 0xb8c100800510c6 0xc16682c305a2 0xda43f484f3001a) (w 0x52001c0070002 0xc00387e909e6 0x19cc0b486528007 0x1dbc3f0831d00f2)) (q (w 0x160aa857b0ae6 0x5c433982170085 0x1f4309842f02da 0x13cc0aa84eb0112) (w 0x5b433940158666 0x1400a8075020a 0x1619984f306d2 0x79c005800f0141)))) (w 0x20140048021117a 0x2124299888d0526 0x41b4823f0f1e 0x4c007001a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,78),(1,1802361),(2,398655684455615151279182405679),(3,128),(4,16175104175),(6,16174547073),(8,10551803340134145040398),(9,16175030477),(11,14508844018487257410519054),(12,16175046861),(13,11677450286),(14,102816485359770),(15,72846414694398484607139928),(17,16174776493),(18,8892357585753777610928),(19,1085470876370305120),(35,121510666248348),(39,98967590600824),(43,128655411290286),(46,1053937978973839403),(48,132506923368636),(50,1053944579064078379),(54,16174776489),(65,27808651491857247890653213),(74,240),(78,173),(101,1026923531391565992),(130,927820696128970767),(132,1414163272302936090),(144,1414162721943142426),(233,86444136643141245315014673),(235,981897975645864011),(256,98967590600800),(265,13355924648408021327914),(401,15385071005063971299375),(553,132506923253934),(657,3514655),(660,14647165183078376472610),(665,1482928),(670,3481903),(700,3514703),(969,3416379),(980,8892389113699881304268),(1000,132506923532469),(1060,227),(1063,8892393606303452627088),(1066,100949106403997718168330257),(1085,3416427),(1124,13355929156955920621615),(1127,1245273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1295951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x215424283230ae5 0x4c37c843f109e 0x1c1c39583690e6a 0x1acc229872f000a) (w 0x1c5436587230012 0x184c0008007001a 0x15e442a86f8800b 0x14110820b0a7e)) (q (w 0x41b481050c26 0x1acc39584eb0e2a 0x114c00386cb00ba 0x8c2002c7230012) (w 0xaec0ce85290a8a 0x424090820f04ca 0x147429087930a7a 0x3ec03a8011002e))) (q (q (w 0x5b40b886730ca6 0x114c02e8005012e 0x1c8434b80010d96 0x55439584eb093e) (w 0x243598007001a 0xb0c01140058e46 0x4c41fc80468017 0x1f44246806108fa)) (q (w 0x32c02b801d1092 0xb0c036800b009e 0x1c0068009000a 0x7a002c0950e46) (w 0x121427184c1119e 0x84c46481d30df6 0x14fc21f887b0a46 0x1c3c10587130a72)))) (q (q (q (w 0x3414d845300ca 0x1bc11082cd0e1a 0x4299824d0c0e 0x13cc38580090036) (w 0x25400384eb000a 0x11f41fc87a8801b 0x7424680191092 0x3435e825900ae)) (q (w 0x24001800106d2 0x1400384f30e16 0x2c013400d812a 0x25400384f30586) (w 0x802005c00d000a 0x1c279800d013a 0x75c041400d800a 0xb4c32380250df6))) (q (w 0x3403682490572 0x114c35e80650e1e 0x13cc38580090016 0xc2028095000e) (w 0x8369000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h61 h91 h95 h96 h97 h112 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s1295951 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1126,(R (R Z2326 u111 111) u125 125),Z3906⟩,⟨Z335,(R u123 (R u91 Z1377 91) 123),(R (R Z2750 u119 119) u125 125),(R Z3996 u107 107)⟩,⟨Z626,(R u98 Z1740 98),Z3327,Z4128⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,Z3718,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1182,(R u63 Z2394 63),Z3926⟩,⟨Z379,(R Z1469 u61 61),Z2871,(R Z4023 u107 107)⟩,⟨Z663,(R u34 Z1813 34),Z3464,(R Z4149 u124 124)⟩,⟨(R Z938 u27 27),Z2047,Z3784,(R Z938 u27 27)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1222 96),Z2513,Z3949⟩,⟨(R u65 Z447 65),(R u96 Z1529 96),Z2965,Z4058⟩,⟨Z748,Z1892,Z3543,Z748⟩,⟨(R u82 Z1008 82),(R u34 Z2134 34),Z3829,(R u82 Z1008 82)⟩⟩,⟨⟨Z302,Z1288,Z2655,(R Z3970 u107 107)⟩,⟨(R u91 Z544 91),(R u96 Z1644 96),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4109⟩,⟨Z790,(R u98 Z1942 98),Z3633,Z790⟩,⟨Z1070,Z2233,Z3866,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1151 u55 55),Z2331,Z3911⟩,⟨Z342,Z1394,Z2757,(R Z4000 u112 112)⟩,⟨Z634,Z1752,Z3335,(R Z4133 u112 112)⟩,⟨(R u82 Z901 82),Z2021,Z3733,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1192,(R u63 Z2401 63),(R Z3931 u112 112)⟩,⟨Z388,(R Z1473 u61 61),(R Z2884 u55 55),Z4027⟩,⟨Z679,(R u98 Z1837 98),Z3489,(R (R Z4155 u115 115) u121 121)⟩,⟨(R u91 Z951 91),(R Z2063 u112 112),Z3791,(R u91 Z951 91)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1226 96),(R u34 (R u18 Z2560 18) 34),Z3954⟩,⟨Z460,(R u126 Z1536 126),(R u126 Z3010 126),(R Z4062 u121 121)⟩,⟨Z755,(R Z1900 u97 97),Z3561,Z755⟩,⟨Z1021,Z2174,Z3833,Z1021⟩⟩,⟨⟨Z307,(R u18 Z1303 18),Z2673,Z3974⟩,⟨(R Z560 u107 107),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u63 Z3235 63),(R Z4114 u107 107)⟩,⟨(R u96 Z806 96),Z1958,Z3644,(R u96 Z806 96)⟩,⟨Z1075,(R (R (R Z2272 u107 107) u112 112) u124 124),Z3881,Z1075⟩⟩⟩,⟨⟨⟨Z88,Z1156,(R u126 Z2361 126),(R Z3915 u121 121)⟩,⟨Z346,(R u96 (R u91 Z1421 91) 96),Z2783,Z4009⟩,⟨Z648,Z1766,Z3392,(R Z4137 u112 112)⟩,⟨(R u82 Z909 82),Z2028,Z3756,(R u82 Z909 82)⟩⟩,⟨⟨Z158,(R Z1208 u32 32),Z2450,Z3935⟩,⟨(R u1 Z417 1),(R (R Z1495 u95 95) u125 125),(R (R Z2909 u119 119) u128 128),(R Z4031 u121 121)⟩,⟨Z701,Z1856,Z3498,(R Z4162 u121 121)⟩,⟨(R u18 Z971 18),Z2077,Z3803,(R u18 Z971 18)⟩⟩,⟨⟨Z244,Z1235,(R u98 (R u82 Z2586 82) 98),(R Z3958 u121 121)⟩,⟨Z516,(R u126 (R u96 Z1541 96) 126),Z3086,(R Z4085 u112 112)⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1911 34),Z3593,(R (R Z775 u95 95) u111 111)⟩,⟨Z1044,(R Z2193 u59 59),Z3842,Z1044⟩⟩,⟨⟨Z314,(R u82 Z1325 82),Z2700,(R Z3978 u121 121)⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),(R u63 Z3269 63),(R (R Z4118 u107 107) u115 115)⟩,⟨(R u96 Z817 96),Z1985,Z3680,(R u96 Z817 96)⟩,⟨(R u18 Z1094 18),(R Z2297 u61 61),Z3885,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1177 u95 95) u119 119),(R u63 Z2385 63),Z3920⟩,⟨Z374,(R u96 Z1437 96),(R u126 Z2794 126),(R Z4014 u124 124)⟩,⟨Z657,(R (R (R Z1798 u97 97) u107 107) u115 115),Z3458,Z4144⟩,⟨(R u82 (R Z916 u66 66) 82),Z2040,Z3762,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1214,Z2459,Z3940⟩,⟨(R u65 Z434 65),Z1500,Z2921,(R Z4054 u107 107)⟩,⟨Z723,Z1874,Z3538,Z723⟩,⟨(R u18 Z986 18),Z2097,Z3813,(R u18 Z986 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u91 Z1262 91),(R (R Z2619 u55 55) u59 59),Z3963⟩,⟨Z530,(R u63 Z1568 63),(R Z3094 u59 59),Z4104⟩,⟨Z781,(R u34 Z1924 34),Z3606,Z781⟩,⟨Z1063,Z2228,Z3860,Z1063⟩⟩,⟨⟨Z330,(R u91 Z1369 91),(R (R Z2726 u55 55) u61 61),Z3985⟩,⟨Z620,(R u98 Z1735 98),Z3318,(R (R Z4122 u107 107) u124 124)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2005 u111 111) u119 119),Z3686,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1109 82),Z2311,Z3897,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1129,(R (R Z2328 u111 111) u125 125),(R Z3907 u107 107)⟩,⟨Z336,(R u123 (R u91 Z1383 91) 123),(R (R Z2752 u119 119) u125 125),Z3997⟩,⟨Z628,(R u98 Z1742 98),Z3328,Z4129⟩,⟨(R u82 (R u65 Z864 65) 82),Z2014,Z3719,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1185,(R u63 Z2396 63),Z3928⟩,⟨Z383,(R Z1470 u61 61),(R Z2880 u55 55),Z4024⟩,⟨Z666,Z1824,Z3465,(R Z4150 u124 124)⟩,⟨(R Z941 u27 27),(R Z2059 u112 112),Z3786,(R Z941 u27 27)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1223 96),(R (R (R Z2538 u97 97) u115 115) u121 121),(R Z3950 u107 107)⟩,⟨(R u65 Z449 65),(R u126 (R u96 Z1530 96) 126),Z2968,(R Z4059 u115 115)⟩,⟨Z749,Z1893,Z3546,Z749⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3830,(R u82 Z1009 82)⟩⟩,⟨⟨Z303,(R u18 Z1290 18),Z2656,Z3971⟩,⟨(R u91 Z546 91),(R u96 Z1646 96),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4110⟩,⟨Z792,(R u98 Z1943 98),Z3635,Z792⟩,⟨Z1071,Z2235,Z3868,Z1071⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1153 u55 55),Z2333,(R Z3912 u115 115)⟩,⟨Z343,Z1410,(R Z2778 u62 62),Z4004⟩,⟨Z643,Z1754,Z3337,(R Z4134 u112 112)⟩,⟨(R u82 Z903 82),Z2025,Z3735,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1198,(R u63 Z2402 63),Z3932⟩,⟨Z399,Z1478,Z2901,(R Z4028 u115 115)⟩,⟨Z692,Z1850,Z3491,(R (R Z4156 u115 115) u124 124)⟩,⟨(R u91 Z960 91),Z2064,Z3794,(R u91 Z960 91)⟩⟩,⟨⟨(R u65 Z237 65),Z1227,(R u34 (R u18 Z2561 18) 34),(R Z3955 u115 115)⟩,⟨Z492,(R u96 Z1538 96),(R (R Z3015 u121 121) u124 124),(R Z4063 u124 124)⟩,⟨Z761,(R Z1901 u97 97),Z3582,Z761⟩,⟨Z1023,Z2179,Z3835,Z1023⟩⟩,⟨⟨Z308,(R u82 Z1316 82),Z2692,(R Z3975 u115 115)⟩,⟨Z565,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u63 Z3236 63),(R (R Z4115 u107 107) u112 112)⟩,⟨(R u96 Z809 96),(R Z1979 u55 55),Z3658,(R u96 Z809 96)⟩,⟨Z1076,(R (R (R Z2274 u107 107) u112 112) u124 124),Z3882,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1158,(R u126 Z2363 126),(R Z3916 u124 124)⟩,⟨Z347,(R u96 (R u91 Z1425 91) 96),(R u126 Z2787 126),Z4010⟩,⟨Z651,Z1768,Z3397,(R (R Z4138 u112 112) u121 121)⟩,⟨(R u82 Z910 82),Z2029,Z3758,(R u82 Z910 82)⟩⟩,⟨⟨Z173,(R u96 Z1210 96),Z2456,Z3936⟩,⟨(R u1 Z420 1),(R (R Z1496 u95 95) u125 125),(R (R Z2910 u119 119) u128 128),(R Z4032 u124 124)⟩,⟨Z703,Z1866,Z3500,(R Z4163 u124 124)⟩,⟨(R u18 Z972 18),Z2080,Z3805,(R u18 Z972 18)⟩⟩,⟨⟨Z249,Z1242,(R u98 (R u82 Z2587 82) 98),(R Z3959 u124 124)⟩,⟨Z519,(R u126 (R u96 Z1542 96) 126),Z3088,Z4095⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1916 34),Z3594,(R (R Z776 u95 95) u111 111)⟩,⟨Z1051,(R Z2195 u59 59),Z3854,Z1051⟩⟩,⟨⟨Z317,(R u82 Z1331 82),(R (R Z2721 u55 55) u61 61),(R Z3979 u124 124)⟩,⟨Z614,(R u34 (R u1 Z1668 1) 34),(R u63 Z3270 63),(R Z4119 u107 107)⟩,⟨(R u96 Z820 96),Z1988,Z3682,(R u96 Z820 96)⟩,⟨(R u82 Z1103 82),(R Z2299 u61 61),Z3886,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1179 u95 95) u119 119),(R u63 Z2388 63),Z3921⟩,⟨Z375,Z1447,(R u126 Z2799 126),Z4018⟩,⟨Z658,Z1799,Z3460,Z4145⟩,⟨Z917,Z2041,Z3763,Z917⟩⟩,⟨⟨Z194,Z1215,Z2460,Z3942⟩,⟨(R u65 Z437 65),Z1508,(R (R Z2933 u59 59) u61 61),Z4055⟩,⟨Z724,Z1877,Z3539,Z724⟩,⟨(R u82 Z997 82),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3817,(R u82 Z997 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u91 Z1264 91),(R (R Z2620 u55 55) u59 59),Z3965⟩,⟨Z539,(R u63 Z1569 63),(R Z3096 u59 59),(R Z4105 u112 112)⟩,⟨Z784,(R u98 Z1932 98),Z3613,Z784⟩,⟨Z1064,Z2229,Z3861,Z1064⟩⟩,⟨⟨Z331,(R u123 (R u91 Z1371 91) 123),Z2736,Z3986⟩,⟨Z621,(R u98 Z1736 98),Z3319,(R Z4124 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2008 u111 111) u119 119),Z3688,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1113 82),Z2320,Z3899,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1135,Z2329,Z3908⟩,⟨Z340,(R u123 (R u91 Z1387 91) 123),Z2753,Z3998⟩,⟨Z630,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3331,(R Z4130 u121 121)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2019,Z3721,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1186,(R u63 Z2398 63),(R Z3929 u107 107)⟩,⟨Z385,(R Z1471 u61 61),(R Z2881 u55 55),(R Z4025 u112 112)⟩,⟨Z669,(R u98 Z1826 98),Z3467,(R Z4153 u115 115)⟩,⟨(R u91 Z948 91),(R Z2061 u112 112),Z3787,(R u91 Z948 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1224,(R u34 (R u18 Z2551 18) 34),Z3951⟩,⟨(R u65 Z450 65),(R u126 Z1533 126),Z2969,Z4060⟩,⟨Z751,Z1894,Z3547,Z751⟩,⟨(R u82 Z1011 82),(R u98 Z2160 98),Z3831,(R u82 Z1011 82)⟩⟩,⟨⟨Z304,(R u18 Z1293 18),Z2664,(R Z3972 u112 112)⟩,⟨(R u91 Z550 91),(R u96 Z1649 96),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R Z4111 u121 121)⟩,⟨Z795,(R u98 Z1944 98),Z3639,Z795⟩,⟨Z1072,Z2240,Z3875,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1154 u55 55),Z2342,Z3913⟩,⟨Z344,Z1414,(R u126 Z2781 126),(R Z4006 u115 115)⟩,⟨Z645,Z1763,Z3339,(R (R Z4135 u112 112) u115 115)⟩,⟨(R u82 Z906 82),Z2026,Z3738,(R u82 Z906 82)⟩⟩,⟨⟨Z139,Z1201,Z2448,Z3933⟩,⟨Z400,Z1490,(R (R Z2906 u119 119) u128 128),Z4029⟩,⟨Z693,Z1852,Z3495,Z4158⟩,⟨(R Z966 u115 115),Z2067,Z3800,(R Z966 u115 115)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1228 96),(R u98 (R u82 Z2577 82) 98),Z3956⟩,⟨(R Z510 u66 66),(R u126 (R u96 Z1539 96) 126),Z3082,(R Z4081 u107 107)⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1903 u97 97),Z3587,(R (R Z773 u95 95) u111 111)⟩,⟨Z1038,Z2181,Z3837,Z1038⟩⟩,⟨⟨Z309,(R u82 Z1319 82),(R (R Z2695 u115 115) u124 124),Z3976⟩,⟨Z573,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u63 Z3246 63),(R Z4116 u107 107)⟩,⟨(R u96 Z811 96),(R Z1982 u55 55),Z3661,(R u96 Z811 96)⟩,⟨(R u18 Z1077 18),Z2276,Z3883,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1161,(R u126 Z2365 126),Z3918⟩,⟨Z348,(R u96 (R u91 Z1426 91) 96),(R u126 Z2788 126),(R Z4012 u121 121)⟩,⟨Z654,Z1779,Z3399,(R (R Z4139 u112 112) u124 124)⟩,⟨(R u82 Z912 82),Z2030,Z3760,(R u82 Z912 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1212,Z2457,(R Z3937 u121 121)⟩,⟨(R u1 Z421 1),(R (R Z1497 u95 95) u125 125),(R Z2911 u128 128),Z4051⟩,⟨Z704,Z1868,Z3517,(R (R Z4165 u121 121) u124 124)⟩,⟨(R u18 Z974 18),Z2083,Z3806,(R u18 Z974 18)⟩⟩,⟨⟨Z261,Z1254,(R (R Z2615 u55 55) u59 59),Z3961⟩,⟨Z521,(R u126 Z1545 126),(R Z3092 u59 59),(R Z4099 u124 124)⟩,⟨Z777,(R u34 Z1917 34),Z3595,Z777⟩,⟨Z1053,Z2223,Z3858,Z1053⟩⟩,⟨⟨Z320,(R u82 Z1332 82),(R (R Z2722 u55 55) u61 61),Z3981⟩,⟨Z616,(R u34 (R u1 Z1669 1) 34),(R u63 Z3272 63),(R Z4120 u107 107)⟩,⟨(R Z825 u112 112),Z1991,Z3683,(R Z825 u112 112)⟩,⟨(R u82 Z1107 82),(R Z2300 u61 61),Z3895,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1180 u95 95) u119 119),(R u63 Z2390 63),Z3922⟩,⟨Z377,Z1458,Z2802,Z4020⟩,⟨Z659,(R u34 Z1802 34),Z3462,Z4146⟩,⟨Z924,Z2043,Z3764,Z924⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1216 96),Z2461,Z3943⟩,⟨(R u65 Z441 65),(R u96 Z1527 96),(R (R Z2934 u59 59) u61 61),(R Z4056 u112 112)⟩,⟨Z725,Z1880,Z3540,Z725⟩,⟨(R u82 Z1000 82),Z2117,Z3826,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z299 u66 66),(R u91 Z1273 91),Z2647,Z3967⟩,⟨(R u91 Z541 91),(R u63 Z1573 63),(R u126 Z3221 126),Z4107⟩,⟨Z786,(R u98 Z1936 98),Z3620,Z786⟩,⟨Z1065,Z2230,Z3862,Z1065⟩⟩,⟨⟨Z333,(R u91 Z1375 91),(R (R Z2747 u119 119) u125 125),Z3994⟩,⟨Z622,(R u98 Z1737 98),Z3321,Z4126⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2009 u111 111) u119 119),Z3706,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1115 82),(R (R Z2323 u111 111) u125 125),Z3900,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1146,Z2330,(R Z3909 u112 112)⟩,⟨Z341,(R (R u91 Z1388 91) u95 95),Z2756,(R Z3999 u112 112)⟩,⟨Z632,Z1746,Z3333,(R Z4131 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2020,Z3722,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1188,(R u63 Z2399 63),Z3930⟩,⟨Z387,(R Z1472 u61 61),(R Z2883 u55 55),Z4026⟩,⟨Z671,(R u98 Z1828 98),Z3488,(R Z4154 u115 115)⟩,⟨Z949,(R Z2062 u112 112),Z3789,Z949⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1225 96),(R u34 (R u18 Z2557 18) 34),(R Z3952 u112 112)⟩,⟨(R u65 Z452 65),(R u126 Z1535 126),(R Z2991 u62 62),Z4061⟩,⟨Z752,Z1898,Z3560,Z752⟩,⟨(R u82 Z1012 82),(R u98 Z2161 98),Z3832,(R u82 Z1012 82)⟩⟩,⟨⟨Z306,(R u18 Z1297 18),Z2665,Z3973⟩,⟨(R u91 Z555 91),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R Z4112 u124 124)⟩,⟨Z805,(R u98 Z1948 98),Z3641,Z805⟩,⟨Z1074,Z2242,Z3880,Z1074⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1155 u55 55),Z2344,Z3914⟩,⟨Z345,(R (R Z1415 u27 27) u32 32),Z2782,Z4008⟩,⟨Z646,Z1765,Z3341,(R Z4136 u112 112)⟩,⟨(R u82 Z907 82),Z2027,Z3739,(R u82 Z907 82)⟩⟩,⟨⟨Z146,(R Z1203 u32 32),Z2449,(R Z3934 u115 115)⟩,⟨Z406,(R Z1494 u95 95),(R (R Z2907 u119 119) u128 128),Z4030⟩,⟨Z697,Z1855,Z3496,(R Z4160 u124 124)⟩,⟨Z970,Z2076,Z3801,Z970⟩⟩,⟨⟨(R u65 Z239 65),Z1231,(R u98 (R u82 Z2583 82) 98),Z3957⟩,⟨Z512,(R u96 Z1540 96),Z3083,Z4083⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1906 34),Z3591,(R (R Z774 u95 95) u111 111)⟩,⟨Z1043,(R Z2191 u59 59),Z3839,Z1043⟩⟩,⟨⟨Z310,(R u82 Z1323 82),(R (R Z2697 u115 115) u124 124),Z3977⟩,⟨Z579,(R u34 (R u1 Z1663 1) 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4117 u107 107)⟩,⟨(R u96 Z815 96),(R Z1983 u55 55),Z3670,(R u96 Z815 96)⟩,⟨(R u18 Z1089 18),Z2283,Z3884,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1176 u95 95),(R Z2377 u112 112),Z3919⟩,⟨Z353,(R u96 Z1432 96),(R u126 Z2793 126),(R Z4013 u124 124)⟩,⟨Z656,(R (R (R Z1796 u97 97) u107 107) u115 115),Z3445,(R Z4142 u115 115)⟩,⟨(R u82 Z914 82),Z2031,Z3761,(R u82 Z914 82)⟩⟩,⟨⟨(R Z189 u66 66),(R u96 Z1213 96),Z2458,(R Z3938 u124 124)⟩,⟨(R u1 Z424 1),(R (R Z1499 u95 95) u125 125),Z2920,Z4053⟩,⟨Z722,Z1872,Z3536,Z722⟩,⟨(R u18 Z981 18),Z2089,Z3809,(R u18 Z981 18)⟩⟩,⟨⟨Z262,(R Z1256 u27 27),(R (R Z2616 u55 55) u59 59),Z3962⟩,⟨Z525,(R u126 Z1546 126),(R Z3093 u59 59),(R Z4103 u107 107)⟩,⟨Z778,(R u34 Z1922 34),Z3596,Z778⟩,⟨Z1057,Z2226,Z3859,Z1057⟩⟩,⟨⟨Z328,Z1337,(R (R Z2724 u55 55) u61 61),Z3982⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),Z3317,(R (R Z4121 u107 107) u121 121)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1997,Z3684,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1108 82),(R Z2302 u61 61),Z3896,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1181 u95 95) u119 119),(R u63 Z2392 63),Z3924⟩,⟨Z378,Z1464,Z2859,Z4022⟩,⟨Z660,(R u34 Z1810 34),Z3463,(R Z4148 u121 121)⟩,⟨Z936,Z2044,Z3774,Z936⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1217 96),Z2499,Z3945⟩,⟨(R u65 Z443 65),(R u96 Z1528 96),(R (R Z2938 u59 59) u61 61),Z4057⟩,⟨Z747,Z1881,Z3542,Z747⟩,⟨(R u82 Z1007 82),(R u34 Z2119 34),Z3828,(R u82 Z1007 82)⟩⟩,⟨⟨Z300,(R Z1286 u121 121),Z2652,Z3969⟩,⟨Z543,(R (R Z1574 u27 27) u32 32),(R u126 Z3223 126),(R Z4108 u115 115)⟩,⟨Z788,(R u98 Z1937 98),Z3632,Z788⟩,⟨Z1069,Z2231,Z3863,Z1069⟩⟩,⟨⟨Z334,(R u123 (R u91 Z1376 91) 123),(R (R Z2748 u119 119) u125 125),(R Z3995 u107 107)⟩,⟨Z624,(R u98 Z1739 98),Z3325,(R Z4127 u115 115)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2010 u111 111) u119 119),Z3716,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),(R (R Z2325 u111 111) u125 125),Z3902,(R u82 Z1120 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
