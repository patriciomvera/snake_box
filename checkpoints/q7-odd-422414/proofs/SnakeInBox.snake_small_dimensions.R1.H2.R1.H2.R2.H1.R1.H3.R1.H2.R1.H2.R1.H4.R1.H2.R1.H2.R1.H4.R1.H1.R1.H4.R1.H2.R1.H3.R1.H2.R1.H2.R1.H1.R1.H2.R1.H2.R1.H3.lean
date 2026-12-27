import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2209313 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14630469690) (lf 155655) (lf 155655)) (lf 62125695688721) (lf 12765570287405265141786) (lf 3424537)) (node (node (lf 5301985295) (lf 133056611369066) (lf 5301985295) (lf 5301985295)) (lf 1414163272303001626) (lf 133056343859362) (lf 3440975)) (node (lf 6107389979) (lf 15638012103) (lf 68727060930637) (lf 3252619)) (node (lf 56628540203047) (lf 1728595) (lf 66528306077785) (lf 123155772080156))) (node (node (node (lf 4764917767) (lf 16643981379) (lf 4764917767) (lf 4764917767)) (lf 63225878470707) (lf 51133398294557) (lf 3211559)) (node (lf 10403094675) (lf 139100905971869) (lf 127558852821158) (lf 3539291)) (node (lf 8117288054694580748428) (lf 129206509478091) (lf 1135037413930401964) (lf 3473791)) (node (lf 7046766601) (lf 133055269986450) (lf 70926889558077) (lf 13825761358))) (node (node (node (lf 2885902347) (lf 128657222615126) (lf 2885902347) (lf 2885902347)) (lf 12685058227) (lf 1135030266232520908) (lf 3408183)) (node (lf 3691192343) (lf 630851) (lf 136905372803303) (lf 3457383)) (node (lf 2214830105) (lf 14832738507) (lf 132506990739632) (lf 126453501706256)) (node (lf 90068884478223274941366282) (lf 119311441748119) (lf 1056863) (lf 16912449571))) (node (node (node (lf 86321394720907) (lf 131956428636256) (lf 86321394720907) (lf 86321394720907)) (lf 31339772813337) (lf 12987084341976450695256) (lf 3277117)) (node (lf 48932092911641) (lf 127008023060679) (lf 1630362445917470762) (lf 3285391)) (node (lf 811043) (lf 13893214353) (lf 66528306159669) (lf 15033171992)) (node (lf 15906250925) (lf 66526963769417) (lf 3350935) (lf 475190)))) (node (node (node (node (lf 1204359) (lf 15704342586) (lf 1204359) (lf 1204359)) (lf 11879686289) (lf 120960977617098) (lf 3359007)) (node (node (lf 113259295359110) (lf 136355548954736) (lf 113259295359110) (lf 113259295359110)) (lf 33539064504349) (lf 893029) (lf 3162451)) (node (lf 85772310036618) (lf 1663051) (lf 110016824881924623227781164) (lf 3506553)) (node (lf 88859811084653856798556166) (lf 63228026216531) (lf 13872528070710125199416) (lf 131951865233436))) (node (node (node (lf 13355835527) (lf 123159127523406) (lf 13355835527) (lf 13355835527)) (lf 92487031319405306755432466) (lf 68725987057693) (lf 3326251)) (node (lf 12013723795) (lf 1548465) (lf 127008761233574) (lf 3408225)) (node (lf 2214813719) (lf 129207314800843) (lf 62129722695729) (lf 9663873040)) (node (lf 12416589993) (lf 7852433491) (lf 14020102025498824900700) (lf 15033172003))) (node (node (node (lf 10403045515) (lf 138552827412566) (lf 10403045515) (lf 10403045515)) (lf 16443187381) (lf 6510338139) (lf 3522871)) (node (lf 3691175955) (lf 1671368) (lf 136904835915945) (lf 3309929)) (node (lf 6509830169) (lf 1679501) (lf 1666395641519816754) (lf 136349106503696)) (node (lf 3288703019) (lf 972895731106496662) (lf 8658067553) (lf 548910))) (node (node (node (lf 918828891648401546) (lf 15435874405) (lf 918828891648401546) (lf 918828891648401546)) (lf 66524279136281) (lf 12987084341976316444704) (lf 3178821)) (node (lf 1946378259) (lf 127007486173319) (lf 130307900137643) (lf 3482023)) (node (lf 1859747) (lf 16175079631) (lf 68727597867061) (lf 16107044888)) (node (lf 26941189349391) (lf 136904298930391) (lf 3547567) (lf 14630469686)))) (node (node (node (node (lf 1335443) (lf 16912449594) (lf 1335443) (lf 1335443)) (lf 16174686353) (lf 990912328639266970) (lf 3490079)) (node (node (lf 1204243) (lf 138555109113976) (lf 1204243) (lf 1204243)) (lf 68723570860061) (lf 57731273482279) (lf 3408215)) (node (lf 1286173) (lf 58829040082955) (lf 139104127639757) (lf 3391869)) (node (lf 1384489) (lf 102157552558725185994768402) (lf 136905641238713) (lf 376867))) (node (node (node (lf 13745036271623) (lf 131955220676686) (lf 13745036271623) (lf 13745036271623)) (lf 1482805) (lf 123709890977949) (lf 3457327)) (node (lf 14161436819) (lf 1450145) (lf 62129454243881) (lf 3539297)) (node (lf 6375563279) (lf 981897982156300426) (lf 13577380161132188991536) (lf 9664118800)) (node (lf 32438747504683) (lf 48934106587207) (lf 139104664527069) (lf 15704342563))) (node (node (node (lf 13624369291) (lf 128657491050586) (lf 13624369291) (lf 13624369291)) (lf 31339772796951) (lf 6376087639) (lf 3309881)) (node (lf 5838659591) (lf 56630687948871) (lf 136904835670185) (lf 3441003)) (node (lf 53328528744465) (lf 1504253957890457670) (lf 134706483716275) (lf 1335320)) (node (lf 7315267629) (lf 53332287348821) (lf 14167680481138641338464) (lf 15033172014))) (node (node (node (lf 5301739535) (lf 16643981413) (lf 5301739535) (lf 5301739535)) (lf 16711622837) (lf 123709823844512) (lf 3342661)) (node (lf 50029725442067) (lf 1035945575462789254) (lf 1062978719843958954) (lf 3391859)) (node (lf 1482921) (lf 15101173905) (lf 136905641320629) (lf 10469269532)) (node (lf 1360113478899417102) (lf 136354006221000) (lf 3244301) (lf 15704342582)))) (node (node (node (node (lf 1543626759) (lf 15435874371) (lf 1543626759) (lf 1543626759)) (lf 63225610018867) (lf 53332555817037) (lf 3227941)) (node (lf 3422773267) (lf 16980091061) (lf 1612345848116068390) (lf 3359067)) (node (lf 85835946946058649289785356) (lf 99739700883462732043010058) (lf 139104396091565) (lf 3359103)) (node (lf 7046766631) (lf 120410953375891) (lf 136905573990584) (lf 475171))) (node (node (node (lf 1812045835) (lf 119861129461846) (lf 1812045835) (lf 1812045835)) (lf 4094107701) (lf 139103322218701) (lf 3244337)) (node (lf 12080816274) (lf 614467) (lf 66528037642313) (lf 3342691)) (node (lf 1288081172622163982) (lf 6241755211) (lf 16175177961) (lf 117657408552976)) (node (lf 58827831894059) (lf 12617996333166656897046) (lf 139104597410012) (lf 16241279011))) (node (node (node (lf 15944059559947) (lf 138553095848026) (lf 15944059559947) (lf 15944059559947)) (lf 1396146674501828630) (lf 778327) (lf 3473723)) (node (lf 14362534034) (lf 98531217785703672605851654) (lf 1925227) (lf 3178861)) (node (lf 15100813457) (lf 13893198023) (lf 133605831098546) (lf 548888)) (node (lf 12684992683) (lf 66526426882121) (lf 3227907) (lf 16107044910))) (node (node (node (lf 43433863536651) (lf 133056342933606) (lf 43433863536651) (lf 43433863536651)) (lf 33539064487963) (lf 106994141352965631956762658) (lf 3162443)) (node (lf 3959644179) (lf 7047159881) (lf 62129722712141) (lf 3539315)) (node (lf 30239724216359) (lf 16174882961) (lf 136355885498548) (lf 10469531676)) (node (lf 26941189365777) (lf 50033349713947) (lf 3522833) (lf 16912449590))))) (node (node (node (node (node (lf 548871) (lf 15033172026) (lf 548871) (lf 548871)) (lf 62125695672337) (lf 121510733439179) (lf 3391773)) (node (node (lf 113809185431691) (lf 136355146301546) (lf 113809185431691) (lf 113809185431691)) (lf 1414163272302936090) (lf 133056612294818) (lf 3457359)) (node (lf 50031738707979) (lf 1777865) (lf 68727060930605) (lf 3375481)) (node (lf 56628003266567) (lf 50033618231379) (lf 66528306077753) (lf 10469810204))) (node (node (node (lf 4765048839) (lf 16912449603) (lf 4765048839) (lf 4765048839)) (lf 63225610002451) (lf 68725718605853) (lf 3227943)) (node (lf 12013707411) (lf 139100905906333) (lf 1044962122311188646) (lf 3342685)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 1135039063399170220) (lf 3506559)) (node (lf 11879653543) (lf 133055538421906) (lf 70926889492541) (lf 14362001443))) (node (node (node (lf 5033385995) (lf 131955757547606) (lf 5033385995) (lf 5033385995)) (lf 16443154611) (lf 1008927827197264028) (lf 3424567)) (node (lf 5838675991) (lf 630857) (lf 132506789404873) (lf 3506535)) (node (lf 2214830097) (lf 15906480331) (lf 1990771) (lf 128652524994576)) (node (lf 94569476931722) (lf 118211661586583) (lf 25636634718) (lf 16912769148))) (node (node (node (lf 95118293082253) (lf 133055940280416) (lf 95118293082253) (lf 95118293082253)) (lf 66524279136309) (lf 106390194929471084095537184) (lf 3309885)) (node (lf 84628054252200188107210772) (lf 118210990497927) (lf 1630362445917274154) (lf 3375473)) (node (lf 1368227) (lf 15101190345) (lf 68727329415253) (lf 827416)) (node (lf 15906349229) (lf 53332287234073) (lf 3449251) (lf 548918)))) (node (node (node (node (lf 1335431) (lf 16107044922) (lf 1335431) (lf 1335431)) (lf 16174686381) (lf 990912328639266970) (lf 3408159)) (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 68723570860085) (lf 958565) (lf 3277139)) (node (lf 119857237680274) (lf 50033081294923) (lf 139104396091627) (lf 3187075)) (node (lf 88859811120682653817520134) (lf 50033618214931) (lf 13872528070710125068344) (lf 133051376877596))) (node (node (node (lf 11208417415) (lf 13825253454) (lf 11208417415) (lf 11208417415)) (lf 133602810945683) (lf 105181121517887267174711324) (lf 3359023)) (node (lf 14161207443) (lf 1548449) (lf 1908841) (lf 3473761)) (node (lf 2214813711) (lf 120410416439435) (lf 70926084186161) (lf 85771570872336)) (node (lf 15637815465) (lf 6241853525) (lf 14020102025498824900668) (lf 15033720928))) (node (node (node (lf 11476787339) (lf 123159932829786) (lf 11476787339) (lf 11476787339)) (lf 16443220149) (lf 6510338135) (lf 3178809)) (node (lf 5838659603) (lf 1630279) (lf 136905372803273) (lf 3342697)) (node (lf 6509830161) (lf 15906611405) (lf 1666395641519685682) (lf 138548129792016)) (node (lf 4094009387) (lf 118761685827734) (lf 8658034801) (lf 13825065006))) (node (node (node (lf 1171471) (lf 15704342629) (lf 1171471) (lf 1171471)) (lf 66524279119897) (lf 15101305049) (lf 3227973)) (node (lf 3959660571) (lf 127008023044231) (lf 129758144512202) (lf 3506545)) (node (lf 434221) (lf 15101190289) (lf 112434676543674628493180980) (lf 16241279000)) (node (lf 26941189316623) (lf 136903762043081) (lf 3383707) (lf 15033172022)))) (node (node (node (node (lf 89070240874630) (lf 13825065027) (lf 89070240874630) (lf 89070240874630)) (lf 1080961228892078224) (lf 120410617757850) (lf 3522847)) (node (lf 1812127763) (lf 11658900734477227950124) (lf 57731273252903) (lf 3424599)) (node (lf 33537319477275) (lf 58829979639883) (lf 139104127639725) (lf 3416479)) (node (lf 3288670247) (lf 102158438002440724053245970) (lf 136905641107641) (lf 1335342))) (node (node (node (lf 40133852274697) (lf 133054732320846) (lf 40133852274697) (lf 40133852274697)) (lf 3825639475) (lf 139103053766861) (lf 3506479)) (node (lf 15944596496403) (lf 12685090977) (lf 66527500755017) (lf 3162467)) (node (lf 6375530511) (lf 1053955576194228362) (lf 1657386792527921200) (lf 9664151568)) (node (lf 58827026571307) (lf 48934106587159) (lf 139104664527037) (lf 15704809578))) (node (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (lf 31339772698647) (lf 6376087631) (lf 3359035)) (node (lf 5838921751) (lf 47834057990151) (lf 1080992019110232232) (lf 3457387)) (node (lf 10805813393) (lf 1504253957890457614) (lf 134156727894226) (lf 376856)) (node (lf 7315365933) (lf 53332287348809) (lf 3162371) (lf 827438))) (node (node (node (lf 43433863553039) (lf 16912449637) (lf 43433863553039) (lf 43433863553039)) (lf 16711622825) (lf 1859683) (lf 3162439)) (node (lf 32437539397643) (lf 1646665) (lf 129207784521898) (lf 3424627)) (node (lf 1482925) (lf 16174915729) (lf 139104664576181) (lf 10469359644)) (node (lf 1360113478899384334) (lf 136354476007624) (lf 3326221) (lf 16107044918)))) (node (node (node (node (lf 2617368583) (lf 15704342595) (lf 2617368583) (lf 2617368583)) (lf 63225878454323) (lf 68725987057755) (lf 3260709)) (node (lf 5570256915) (lf 12684992669) (lf 1612345298024710182) (lf 3391835)) (node (lf 85837127663781805736280084) (lf 99740291179273090748661770) (lf 132507057627309) (lf 3383707)) (node (lf 3825606697) (lf 133605092909203) (lf 1121530463204868280) (lf 1335354))) (node (node (node (lf 1812062219) (lf 123159664394326) (lf 1812062219) (lf 1812062219)) (lf 7852204085) (lf 123709890863261) (lf 3162419)) (node (lf 1237015) (lf 680003) (lf 66528037642281) (lf 3359079)) (node (lf 1288081172622131214) (lf 7315497035) (lf 132507057856689) (lf 119856431841296)) (node (lf 58827026554891) (lf 12617996333166656798742) (lf 139104597409980) (lf 16241680498))) (node (node (node (lf 24740957921293) (lf 15033213024) (lf 24740957921293) (lf 24740957921293)) (lf 1396146674501730326) (lf 778319) (lf 3506491)) (node (lf 14362534022) (lf 98531217821732469624815622) (lf 59930565173323) (lf 3244397)) (node (lf 319523) (lf 113813011087502) (lf 2007157) (lf 13825064984)) (node (lf 11611234445) (lf 66526426882073) (lf 3260675) (lf 16241279022))) (node (node (node (lf 3154239495) (lf 136354877866086) (lf 3154239495) (lf 3154239495)) (lf 33539064422427) (lf 106994141370980030466244642) (lf 3244363)) (node (lf 6107127827) (lf 5973286921) (lf 62129722712109) (lf 3228021)) (node (lf 56628003282983) (lf 16175079569) (lf 138554908754100) (lf 113260167282716)) (node (lf 62125695688749) (lf 12765570287955625001034) (lf 3391763) (lf 548922))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 827450) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695639569) (lf 121510733439131) (lf 3490077)) (node (node (lf 113809185431687) (lf 138554169589866) (lf 113809185431687) (lf 113809185431687)) (lf 1414162721943142426) (lf 827491) (lf 3490127)) (node (lf 120407060603027) (lf 1908937) (lf 68726792233005) (lf 3424633)) (node (lf 56628540137479) (lf 63228026200147) (lf 70926620893241) (lf 126454307012636))) (node (node (node (lf 10134610055) (lf 117661569302606) (lf 10134610055) (lf 10134610055)) (lf 63225878437907) (lf 68725987057749) (lf 3309863)) (node (lf 14161191059) (lf 1135011022027194524) (lf 1044962122311188646) (lf 3318163)) (node (lf 8117414157133615939724) (lf 120410282221707) (lf 1974385) (lf 3539327)) (node (lf 12416524455) (lf 5973385299) (lf 68727329366109) (lf 14362632278))) (node (node (node (lf 5033517067) (lf 133055269191766) (lf 5033517067) (lf 5033517067)) (lf 12685090997) (lf 1135028616763637916) (lf 3473719)) (node (lf 47830433718279) (lf 11953940565911115726914) (lf 132506789404841) (lf 3539303)) (node (lf 6509830173) (lf 1810637) (lf 64329148424243) (lf 131951059927056)) (node (lf 1053936882281627786) (lf 118761685926086) (lf 8658067577) (lf 442414))) (node (node (node (lf 112710479126669) (lf 136354475212896) (lf 112710479126669) (lf 112710479126669)) (lf 31339772715033) (lf 12987084341976450695200) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 127008023109831) (lf 1630361895557480490) (lf 3408241)) (node (lf 1400995) (lf 16174932169) (lf 68727329415221) (lf 15435874328)) (node (lf 15906218125) (lf 66526963769369) (lf 3482023) (lf 13825065014)))) (node (node (node (node (lf 1204363) (lf 16241279034) (lf 1204363) (lf 1204363)) (lf 11879653521) (lf 120960977617050) (lf 3440927)) (node (node (lf 10035244966473436872716) (lf 136355683172466) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 33539064438813) (lf 1892455) (lf 3293523)) (node (lf 119857237680266) (lf 58829174317131) (lf 132507057873101) (lf 3219847)) (node (lf 127004935774343) (lf 63227757748243) (lf 13872528070709319761976) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 126457662455886) (lf 13355901063) (lf 13355901063)) (lf 98968060313746) (lf 123709890977997) (lf 3408175)) (node (lf 12013756563) (lf 1515697) (lf 66528037642343) (lf 3490145)) (node (lf 2214780943) (lf 129206509461643) (lf 70926084153393) (lf 9663963152)) (node (lf 15637881001) (lf 7852466261) (lf 14020102025498824769596) (lf 1335397))) (node (node (node (lf 13624270987) (lf 14630559834) (lf 13624270987) (lf 13624270987)) (lf 16443154581) (lf 6510338127) (lf 3211577)) (node (lf 47832446984211) (lf 47834058006599) (lf 136905372803241) (lf 3359083)) (node (lf 18143888220177) (lf 1695823) (lf 1666395090623021106) (lf 10469212184)) (node (lf 7315234859) (lf 118211594469526) (lf 8658034785) (lf 14362001454))) (node (node (node (lf 25839664226315) (lf 16107044965) (lf 25839664226315) (lf 25839664226315)) (lf 66524279021593) (lf 123709890961569) (lf 3260741)) (node (lf 6107144219) (lf 963883583378350214) (lf 129758144512170) (lf 3539313)) (node (lf 10773348927599370633250) (lf 16174932113) (lf 112434676557187076642734132) (lf 16643981336)) (node (lf 25841409253391) (lf 136904298930377) (lf 3211529) (lf 827446)))) (node (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 1810525) (lf 3178789)) (node (lf 3422740499) (lf 11658900734476825231388) (lf 1612345848116297798) (lf 3490135)) (node (lf 51129237069837) (lf 50033081278475) (lf 130307900154029) (lf 3441021)) (node (lf 3825541159) (lf 102158438020455122562727954) (lf 136905574121688) (lf 442403))) (node (node (node (lf 9740205152083657170950) (lf 136353267253326) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094074931) (lf 121510733389981) (lf 3522863)) (node (lf 29139004497941) (lf 103366442483872) (lf 66527500754985) (lf 3228003)) (node (lf 1288047087359016974) (lf 1053962173263995018) (lf 1657395039200706608) (lf 9664225296)) (node (lf 58827831877675) (lf 48934106488855) (lf 139104664395965) (lf 16107044899))) (node (node (node (lf 7453250302387237781643) (lf 133055537627226) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 30239992635415) (lf 778331) (lf 3391803)) (node (lf 84023517546404981246148614) (lf 56630151012359) (lf 1117020816129196200) (lf 3506539)) (node (lf 123705863938193) (lf 1504253957890424846) (lf 134156727894194) (lf 442392)) (node (lf 7315234829) (lf 66526963769431) (lf 3187075) (lf 15435874350))) (node (node (node (lf 3154239499) (lf 128658296356966) (lf 3154239499) (lf 3154239499)) (lf 136351858458792) (lf 63229100089443) (lf 3211591)) (node (lf 50029725442059) (lf 5973286983) (lf 1941613) (lf 3473779)) (node (lf 98967590600866) (lf 16175079625) (lf 139104933028021) (lf 10469425180)) (node (lf 1360112928808026126) (lf 1794139) (lf 3457297) (lf 16241279030)))) (node (node (node (node (lf 4764852231) (lf 16107044931) (lf 4764852231) (lf 4764852231)) (lf 63225475784723) (lf 53332555816989) (lf 3309861)) (node (lf 5570453523) (lf 16980091053) (lf 128108608643271) (lf 3473755)) (node (lf 85837127663781805736280076) (lf 99740291233316286277107722) (lf 139104127393965) (lf 3408255)) (node (lf 7046832169) (lf 133605361344659) (lf 136904768684216) (lf 1335363))) (node (node (node (lf 2885804043) (lf 14362124374) (lf 2885804043) (lf 2885804043)) (lf 7852236853) (lf 139103322218653) (lf 3309875)) (node (lf 1677910035) (lf 811075) (lf 108807751456828358694338600) (lf 3408231)) (node (lf 1288081172219478030) (lf 7315628109) (lf 16175177905) (lf 123154966773776)) (node (lf 58827831861259) (lf 12617996332616565440534) (lf 139104597278908) (lf 16643981347))) (node (node (node (lf 42333143965709) (lf 126458870415456) (lf 42333143965709) (lf 42333143965709)) (lf 1396146124410372118) (lf 1843297) (lf 3522875)) (node (lf 31338296188951) (lf 118211393167559) (lf 59930565173291) (lf 3309933)) (node (lf 352291) (lf 15101190349) (lf 68727597867123) (lf 14362001432)) (node (lf 15906218155) (lf 66526963769429) (lf 3293443) (lf 16643981358))) (node (node (node (lf 5301723143) (lf 138553901154406) (lf 5301723143) (lf 5301723143)) (lf 32439015923739) (lf 133606435250403) (lf 3342667)) (node (lf 3959644171) (lf 1646791) (lf 68726792478797) (lf 3309941)) (node (lf 56628540153895) (lf 1008919579920498832) (lf 138555110105268) (lf 117658213859356)) (node (lf 26941189333009) (lf 12765570287955625000986) (lf 3424531) (lf 13825065018))))) (node (node (node (node (node (lf 1138823) (lf 15435874362) (lf 1138823) (lf 1138823)) (lf 11216124826914660876304) (lf 120410684874907) (lf 3522845)) (node (node (lf 79174434898054) (lf 133057014022256) (lf 79174434898054) (lf 79174434898054)) (lf 1548349) (lf 860261) (lf 3539279)) (node (lf 120407060603019) (lf 15638143177) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 63227623530515) (lf 13872528070710125199448) (lf 128653330300956))) (node (node (node (lf 11208351879) (lf 119860592590926) (lf 11208351879) (lf 11208351879)) (lf 92487031301390908245950482) (lf 68725987057741) (lf 3326247)) (node (lf 10403111059) (lf 1548473) (lf 127558852591782) (lf 3375457)) (node (lf 8117414157133615890572) (lf 129206375243915) (lf 70926084186217) (lf 3244417)) (node (lf 15637749927) (lf 6241820755) (lf 68727329366077) (lf 14630469667))) (node (node (node (lf 10403029131) (lf 136353804124246) (lf 10403029131) (lf 10403029131)) (lf 12416622741) (lf 1135030266232406172) (lf 3506487)) (node (lf 47832447000599) (lf 1679561) (lf 136904835915977) (lf 3178857)) (node (lf 2214797329) (lf 1941709) (lf 1666395641519816786) (lf 133050571571216)) (node (lf 1417261) (lf 118761685926038) (lf 8658067569) (lf 475182))) (node (node (node (lf 112711552966797) (lf 138553498501216) (lf 112711552966797) (lf 112711552966797)) (lf 66524279136297) (lf 12987084341976450662432) (lf 3547567)) (node (lf 1269787) (lf 118211393151111) (lf 130307900334283) (lf 3457393)) (node (lf 1466531) (lf 13893181585) (lf 68727597867093) (lf 15704342552)) (node (lf 26941189349415) (lf 123709622509769) (lf 3514795) (lf 14362001462)))) (node (node (node (node (lf 1335435) (lf 16643981370) (lf 1335435) (lf 1335435)) (lf 16174686377) (lf 120960977551514) (lf 3473695)) (node (node (lf 10035244966473436872712) (lf 138554706460786) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 68723570860077) (lf 57731273482311) (lf 3342675)) (node (lf 119857170497674) (lf 58829979623499) (lf 132507057873069) (lf 3375485)) (node (lf 92370185240710) (lf 63228026183699) (lf 136905641238745) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 128656685744206) (lf 13356032135) (lf 13356032135)) (lf 133052988022946) (lf 139103322218715) (lf 3440943)) (node (lf 14161240211) (lf 1515681) (lf 62129454243913) (lf 3514795)) (node (lf 1812127759) (lf 129207314768011) (lf 1657395039200706664) (lf 9664053264)) (node (lf 1400875) (lf 1761367) (lf 14020102025498287898684) (lf 15436374118))) (node (node (node (lf 11476885643) (lf 126458467762266) (lf 11476885643) (lf 11476885643)) (lf 31339772796967) (lf 794719) (lf 3277113)) (node (lf 3691175943) (lf 56630151028807) (lf 132506789159081) (lf 3391851)) (node (lf 53328528777241) (lf 43435743043599) (lf 134706483716307) (lf 286744)) (node (lf 4094042157) (lf 1777753) (lf 8657969249) (lf 14630469678))) (node (node (node (lf 3154255887) (lf 16241279077) (lf 3154255887) (lf 3154255887)) (lf 11511308765289616048152) (lf 15101304993) (lf 3293509)) (node (lf 32437539397651) (lf 1035941177416278150) (lf 129758144315562) (lf 3359091)) (node (lf 1417385) (lf 16175079629) (lf 139104933028083) (lf 16912449560)) (node (lf 1360113478899417126) (lf 123159866687688) (lf 3227913) (lf 15435874358)))) (node (node (node (node (lf 2617319431) (lf 14630469699) (lf 2617319431) (lf 2617319431)) (lf 32439284441139) (lf 53332555817045) (lf 3195173)) (node (lf 5570224147) (lf 12685058205) (lf 1612345848116297766) (lf 3539287)) (node (lf 51131384569877) (lf 58829174300683) (lf 139104396091597) (lf 3539325)) (node (lf 2751782921) (lf 133605361377491) (lf 136905574121656) (lf 1335350))) (node (node (node (lf 1138699) (lf 138552290541646) (lf 1138699) (lf 1138699)) (lf 7852171315) (lf 139103053766813) (lf 3178801)) (node (lf 46731190542357) (lf 581699) (lf 57731273269289) (lf 3309923)) (node (lf 1288081172622163990) (lf 1679437) (lf 1657395039200673840) (lf 113259361976336)) (node (lf 32438747488267) (lf 12617996333166656897094) (lf 139104127525053) (lf 16107462768))) (node (node (node (lf 1155085) (lf 136354072559706) (lf 1155085) (lf 1155085)) (lf 1396146674501828646) (lf 6376054863) (lf 3440955)) (node (lf 10134634630) (lf 98530627489893313900199942) (lf 1117024664621220008) (lf 3539307)) (node (lf 15100813469) (lf 12322848423038629232654) (lf 134156727763122) (lf 475160)) (node (lf 11879686315) (lf 53332287348761) (lf 3195139) (lf 15704342574))) (node (node (node (lf 5301723147) (lf 131956831289446) (lf 5301723147) (lf 5301723147)) (lf 33539064487979) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 50031738724379) (lf 7047028807) (lf 68727060930667) (lf 3506547)) (node (lf 1368103) (lf 15101141137) (lf 138555110105330) (lf 10469457948)) (node (lf 1450033) (lf 51133398278219) (lf 3490065) (lf 16643981366)))) (node (node (node (node (lf 2617434119) (lf 16241279043) (lf 2617434119) (lf 2617434119)) (lf 32439284424723) (lf 68725718605909) (lf 3326245)) (node (lf 82814444134824463330082835) (lf 16980091037) (lf 127558852821190) (lf 3490139)) (node (lf 6936696433977169445004) (lf 120410416455883) (lf 1080994218401956012) (lf 3441023)) (node (lf 7046897705) (lf 119861130453138) (lf 2072701) (lf 13825064995))) (node (node (node (lf 5033287691) (lf 126458199326806) (lf 5033287691) (lf 5033287691)) (lf 12416622771) (lf 139103053652125) (lf 3359031)) (node (lf 30238247673875) (lf 598083) (lf 108807751488355205353373736) (lf 3424615)) (node (lf 1318945) (lf 1679563) (lf 16175145137) (lf 9664503824)) (node (lf 90067113590792198824411146) (lf 119311441748167) (lf 139104060407996) (lf 16644333688))) (node (node (node (lf 9887797121271134789642) (lf 128657893703776) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1515577) (lf 53332555800609) (lf 3178813)) (node (lf 48929945346057) (lf 127007486189767) (lf 1630362445917470794) (lf 3342701)) (node (lf 417827) (lf 16174932173) (lf 66528306159701) (lf 14630469656)) (node (lf 12685025453) (lf 53332287332377) (lf 3326211) (lf 16912449582))) (node (node (node (lf 43433863536647) (lf 131957099724906) (lf 43433863536647) (lf 43433863536647)) (lf 1414163272303001642) (lf 128658297348258) (lf 3359055)) (node (lf 6107127819) (lf 14564270279) (lf 68726792478765) (lf 3342709)) (node (lf 30239724199943) (lf 1080977173958426768) (lf 2039929) (lf 119857237147676)) (node (lf 62125695688745) (lf 12765570287955624935450) (lf 3211543) (lf 14362001466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f42449c3970789 0x141a44ac73d0402 0x74428348978912 0xd4244cc52f0a6e) (w 0x122444c489b889a 0x227618182c89133 0x7c244fc2fd06b5 0x1c6c35d48a180de)) (q (w 0x182638d86089147 0x1afc452c7070c5d 0x21742568864914f 0x22ae08081369153) (w 0x1c12456c04b010d 0x40440147058e0e 0x22c623e849e915f 0x1c0a315c71b0c55))) (q (q (w 0x12b42c348b38c12 0x213c0808806916b 0x22e630486a6916f 0x1c642e148bb8276) (w 0x1c6c38c48bd8bd6 0x23062e186a7117f 0x1c6c32948c388ce 0x23162f286c08ca7)) (q (w 0x22fc38148c78936 0x22d4464c5c3117f 0x23361f2875c9197 0x135a467c3290811) (w 0xcfc44e48d1834e 0x235638d86e291a7 0xd8446bc3670591 0x236e2f4861291b3)))) (q (q (q (w 0x1c0436d48dd8272 0x141e16285070cd6 0x1bac2fbc6af0bed 0x23860c081ee91bf) (w 0x170a471c3db0ec1 0x17a439248e58e46 0x183a309c6130b86 0x4e2473c6310dd2)) (q (w 0x234c1ad48e98202 0x23b6024840e91d7 0x23be22784551095 0x18ea478c1b903e1) (w 0x5b411386150e16 0x23ce124857c8c77 0x17142b4828b0b55 0xbf418183ca91eb))) (q (q (w 0x14bc46a86ba91ef 0x23561af82c88d77 0x4ea47cc8e70271 0x8b247dc1490182) (w 0xa7c09248fd847e 0x103c469847091ff 0x240e2b785569203 0x1ab22f5c5eb0e1d)) (q (w 0x1ba434149058d5e 0x1a12484c721120f 0x242e31986858d5e 0x11922f1c5e30c85) (w 0x41c009490d9172 0x1c6c34c490f820a 0x24462f3865a8d33 0x182c489c7130ca9))))) (q (q (q (q (w 0x2446488869e922b 0x243e3cd890f1001 0x4a48bc6990e1d 0x1e6c00949198f56) (w 0x246e2f086708f37 0xb2248ec61f058a 0x11c421c891f86c6 0x247e216891e9243)) (q (w 0xb22491c71f0b85 0xc7c20749258872 0x10bc48049278866 0x24ae2f286309253) (w 0x42a496c25f04b5 0xb22085c10d001a 0x1164412410d86ba 0x1c6c31f492f88b6))) (q (q (w 0x24c610a82808c7f 0x184412d85e70c8d 0x24d638386929267 0x24e61dd89378c1a) (w 0x1bb249dc5e30c19 0x4a49ec5370bd2 0x1ba439047978f2e 0x7cc318c5c30c62)) (q (w 0x25062f48634927f 0x1c424a1c4330591 0x179c30849458e26 0x193438686168bcf) (w 0x1e940ba464d82da 0x251e33482c48f4b 0x187a3e1c7c302e9 0x103a2f0c16d0bc2)))) (q (q (q (w 0x15bc2cc461f8656 0x252e48986409293 0x15524a6c25d0502 0x11f4276494f8ade) (w 0x254e225846492a3 0x1a9c33fc71b0cfd 0x255e389869a92ab 0x24ec09a46918d22)) (q (w 0x256e1ba892492b3 0x183a4aec56f0b29 0x25861aa895f920e 0x258e42184c1107d) (w 0x25962e485c510c9 0x259e2e585cf10c9 0x25a63f585cd0fed 0x7cc321c8a50c85))) (q (q (w 0x1dbc2e38768914b 0x25b622c87cc92d7 0x1a0249cc9390275 0x116c3e546818e0e) (w 0x116422a883892df 0x25ce195840892e3 0x4a4bac45b1069 0x1e8400949778f26)) (q (w 0x1164227883a8f43 0x25ee227885c92f3 0x113c431847510bd 0x1eae22787aa92fb) (w 0x25fe42e85cd10f5 0x26060f988e70275 0x13562a0830509a9 0x260e40380eb0f09)))))) (q (q (q (q (q (w 0x1844391c6af0e45 0x2616309813a8c23 0x259c43085cd1111 0x17962f286e692cf) (w 0x261e3e683d50fb9 0x26260ec81e309dd 0x1b324c5c3470a45 0x6e414146cd8e36)) (q (w 0x5cc13a498d8522 0x1c1c379498f82de 0xcd24c9c6571323 0x1bba19ac35b067e) (w 0x13d42a049958e36 0x104c1a08332932f 0x6044274999881a 0x1c4c320499b8fd2))) (q (q (w 0x17ac377499d8de2 0x1bbe381858c8bd7 0x267e0fa864304ad 0x174a4d0c64303e9) (w 0x1430a89a38e16 0x6cc0dd89a582da 0x26a62558588934f 0x1bc24d5c3e50b15)) (q (w 0x265438149ad8e26 0x26c64ce8258935f 0x6e40fa49b38a92 0x26de1348760936b) (w 0x174e2ea85d30009 0x11a2178c2fd05e1 0x244c35e446987ca 0x1af64a286e48bab)))) (q (q (q (w 0x152a372c55b0b55 0xbc41ad49b98aba 0x26ee389862c85e3 0x6e43ee46558caa) (w 0x12c0e149bd901e 0x27061b282c8937f 0x7d24e1c2210509 0x17a432e49c58302)) (q (w 0x26ae13489aa8bd3 0x12024e3c1810935 0x194c387448182d2 0x272e194835a9393) (w 0x13ca4e6c99d0a95 0x1bba4e7c04b009a 0x12b42c646ef895a 0x274e28584ec93a3))) (q (q (w 0x2756227845b1051 0x16e24ebc8ef0652 0x9a43ad49d98ab6 0x156c14385bc93b7) (w 0x277e28585b893bb 0x1d824f0c2690eb9 0x113c3f549e3889e 0x279e110854c93cb)) (q (w 0x4a4f4c9430811 0x256412c47ab8f56 0x18524acc2690182 0x27ae0b686890e16) (w 0x2762378c9bb0de1 0x1f424f6c54709ea 0x113c42f49ef889e 0x27ce37486d293e3))))) (q (q (q (q (w 0x88414049f58cb2 0x27e60dc84e293ef 0x19044fdc7130d9d 0xa0c4fa84e093fb) (w 0x280627a85be93ff 0x1bce37987070da1 0x128a501c5e904fd 0x26ec3674a0582ee)) (q (w 0x19a438586888d9f 0x19e638586788d13 0x26ee16283190cd2 0x2742503c3290825) (w 0x13dc2d749d18b82 0x282e1cb84129413 0x1afa506c4f70a69 0xb941ad4a0f8e0e))) (q (q (w 0x284e216840e9423 0x102250ac42d0591 0x23dc1644a17885a 0x286e17f83c69433) (w 0xf2a50ec3410819 0xf9c1644a1f91a6 0x288e17383cc9443 0xb22512c3ed0591)) (q (w 0x26bc2a54a2785fe 0x15ea4d7c55d0b16 0x28a62ca859d0492 0x16524f6c9ed09bd) (w 0x134a515c4ab0ab6 0x28b62ca8599035a 0x18d2086c3630219 0x1d440094635927a)))) (q (q (q (w 0x190e321825a8ea3 0xb1400289a30cd1 0x2cc01980310cd3 0x53407180e5016e) (w 0x85c10f89a48063 0x16d4125857c816f 0x3961ba82c881c7 0xfc449ec34508e1)) (q (w 0x12ac2cb49a3858e 0x270e32a89c2945f 0x11c248ec91d02d9 0x115c3e64a318606) (w 0x11443e74a338f96 0x11343e84a358f9a 0xbfc1764a378f96 0x28ee35786ea9473))) (q (q (w 0x1f2a51ec397078d 0x1f541688a3f821a 0x10bc2de4a4188fa 0x13441f585949487) (w 0x16540d68598948b 0x286e50d83cc948f 0x29263e2806f0e61 0x4da50eca1d0825)) (q (w 0x182a525c4590186 0x22fc2c54a4d8e26 0x29462ae8a4f8b86 0x1c72529c8c108c5) (w 0x170c1fd8a5592ae 0xc2c18a866894af 0xc1417e84a694b3 0x297623e855294b7))))))) (q (q (q (q (q (q (w 0x292c52fc9150505 0xfa41e34a6181d6 0x1024028833294c7 0x24ec09d4a65881a) (w 0xd2c2904a6784b2 0x139413e854c94d3 0x29b6107854094d7 0x4ea537c4f709bd)) (q (w 0x293434d4a719492 0xe2c1c186688d37 0x293639085c28cd3 0x1b063608a738dd2) (w 0xffa072c36f01c9 0x239253ac31301da 0x1a7253bc69f0d5e 0xb22369c6d30dd2))) (q (q (w 0x146e18185410a36 0x4e445cc8b908cd 0x3ac09b4a7980e2 0x1ca40a1874c94f7) (w 0x29fe17283cc94fb 0x4e2540c41b07fd 0x1d4a308c5c30c22 0x14442754a839496)) (q (w 0x28ee51d86ac950b 0x1d4a543c4af0a5d 0x25541a84a898292 0x24ec12c4a8b88ce) (w 0x1d4a546c1371277 0x24dc09d4a8f818e 0x22e409b49378772 0x2a4620e8a529173)))) (q (q (q (w 0x54639781510ea5 0xeec2e187230d29 0x2a4e30988aa8e47 0x294a54ac71d0b85) (w 0x30c3a94a978836 0x2a6e1f287529533 0x1c4638887130e39 0x2a762d4871d8b86)) (q (w 0x16aa338c6710589 0xf6c3a94a9f8e1e 0x2a8e30981369543 0x12b4360c6c10929) (w 0x1b8c2974aa58fb2 0x2aa635d8494954f 0x1d4a555c0a901ad 0x1b9a556c7c504d2))) (q (q (w 0x29ce29786e794e6 0x1d4a557caab0aad 0x1abc34a4ab187ae 0x1c8e06987228d2b) (w 0x1c462e187110b5d 0x1c92552caa50fa9 0x170c1428ab38bd2 0x19263338648956b)) (q (w 0x2ade2e182590e4a 0x1c4255cc0c704d2 0xb41e34abb8522 0x2304230402d878a) (w 0x1f3255fc41b157b 0x941ad4ac19562 0x1f12561ca2305ce 0x1c0844ac584d2))))) (q (q (q (q (w 0xa441404ac78012 0x14bc51d84609593 0x2b36324825c9597 0x2b3e01682ef0789) (w 0xb22568c3cf0789 0xfa45164ad3868e 0x2b5e22a85c295ab 0x4da56cc50d0591)) (q (w 0x12b424a4adb81a6 0x12840d2859c95bb 0x14441644adf8992 0x1554058839e95c3) (w 0x19ae33582c495c7 0xbb6250802f05d9 0x23442544ae5893e 0x13042ca48d1893e))) (q (q (w 0x2ba6080828495cf 0x1f7a575c56f0b71 0x11241a28aeb157e 0x2bbe5448a5295db) (w 0x1a9c578ca8908c9 0x2bce2e187190e36 0x2bde2248af58836 0x2bdc3ef856f1459)) (q (w 0x2bb65698aed079e 0x2bde0d7830909dd 0x1022576caed0591 0x1f3c1918af9868a) (w 0x2bb61648aed15f7 0x1f441f4810d159d 0x24945754aed95da 0x171c2e787df0fa2)))) (q (q (q (w 0x296406683bc95fb 0x11ec24d81850cd2 0xb1433786a50d6e 0x226c1e983d1062a) (w 0x1a4c35f868308c2 0x1c6c38386e90d4e 0x112c38c871f0e42 0x5444a94aff85a2)) (q (w 0x1c6c3e586a706c2 0x106c2e1871915fe 0x13643e987910f92 0x1f143ea82c9066e) (w 0x11820a8c7cd0896 0x1c6438d86a71562 0x2bea225c5c30896 0xef20a8c2c902a2))) (q (q (w 0x12bc0c28669151e 0x13ac23984950936 0x1a0c1a88309062a 0x1c1c37486930d7e) (w 0x1f242e1871f0e42 0xb2419b87d30f22 0x1f2c1688a330f8a 0x150c0a887d1021a)) (q (w 0x1f6457e8aed0f9a 0x285a349c7d515a6 0x285e3e789538646 0x150c0a887d10d26) (w 0x1f6457e8aed0592 0xd14575415195a6 0xb240a887df0d27 0x4041ff415195a6)))))) (q (q (q (q (q (w 0xb2c1f983c4951f 0x1c7c38386bf092a 0x172c2248aed8b86 0x11cc3e887dd095a) (w 0x2b4c164832109d6 0x155c0b9857c95ff 0x13c00980ad0386 0x13bc57f87cf143a)) (q (w 0x2b4c3c983211586 0xb123c9c59f0592 0x1a941678aff8cde 0x5b4239861d092a) (w 0x159c2b4819b0aa6 0x22d42c685370ab6 0x1abc38486c30dd6 0x2b2c23085030d5a))) (q (q (w 0x1022356c4ad0b96 0x105420d87cf0646 0x28dc56783cf0d5a 0x1f243e887930f96) (w 0xcdc3ea87d30f22 0x5443ee87d90592 0x2b5c45f858c8d5b 0x11cc2a946eb84d2)) (q (w 0x22d424a855b0e13 0x1c6c38387030d7e 0x12b42e587190e3e 0x1564121857c8f27) (w 0x1e4c2e148bf8aa6 0x2b2e3ee87938b96 0x189a580c7d50fb2 0x9b40c382c51236)))) (q (q (q (w 0x22d42c684970ace 0x1c6c38387030d7e 0x1bac56b87190e3e 0x172c3e987910f92) (w 0x22fc23987dd095a 0x23242c646eb8b3e 0xb3c16a86ea916b 0x1f543ec84531602)) (q (w 0x2b3c1e78753142e 0xcdc356835d0f96 0x2afa356c1510592 0x11443ee85cb130e) (w 0xb4436046eb8f9a 0x1bac3e8810d0f96 0x1f7425685cb08a2 0x22fc23987d50fb2))) (q (q (w 0x1ab43e681510b3e 0x2bb2356c2c915f6 0x2b4c19084eb08e6 0x1b063e884490592) (w 0x1f6422487930fa9 0x1e4e1f98ace8dd7 0x1f7425685cb0d82 0x1b063ea87d902a2)) (q (w 0x114c1e788c90b0d 0x156c1ae87cb159e 0x2b4c36089250b72 0x1f7425685cb0592) (w 0x1f7c3ea87d902a2 0xc8c4f446c18d5a 0x52c54887729193 0xd1439785bf053e))))) (q (q (q (q (w 0x1baa48dc5cb06c2 0x261c48d87cb05a2 0x1f743ec87d515a6 0x232451a87cd0f9e) (w 0x2a8456546eb8fbe 0x1f2c16887cd0fba 0x28d437587d1021a 0x23243e786c10f9a)) (q (w 0xb243ea86ad0fbe 0x141a0a8c7d902a2 0xf3c577450783a2 0x1f2c2298acf0d5b) (w 0x1182360c41b0b92 0x1a9c20d85c908a6 0x12fa375c7190e36 0x11ec24a849b0332))) (q (q (w 0x19bc35286b70d92 0x1bac1e983d1058a 0x170c38f87070d7e 0x172436087cd05a2) (w 0x150c3e987910f92 0x15fc292833709b2 0xd7c3e584530faa 0x2b3a0ccc2c902a2)) (q (w 0xdbc3e8466f87d2 0x6660a882c90332 0x2af2360c8d502a1 0x106c3608793130e) (w 0x1f742e287d10892 0x544164836f0332 0x197408082828333 0x1f1c2e187250cce)))) (q (q (q (w 0x16fc0d785cd050e 0xd1427787d1146e 0x1f741af833f01ca 0x2b4c0cc87df0d26) (w 0x1f1a0a8c1510592 0x1a2416241998202 0xb240a88afa8cbb 0x1a26357869e82a3)) (q (w 0x962349cab30b85 0x5641bf469f81a6 0x1bae22a87ce8d83 0x1c663a981491185) (w 0x3dc3e3471b8fa2 0x1a4e34982808e3f 0x13b427580530661 0x1f5456e87d88f27))) (q (q (w 0x1a0634086be9193 0x1afe2e18a5507f9 0xd4246ac9250b71 0xb4444d491b85a2) (w 0x28de19f82c8942f 0x54452ac47d09d6 0xb941e2415195a6 0x2ace03889849523)) (q (w 0x1cba484c9090b85 0x1c409c4acb82b2 0xd52576c0ed15af 0x1ba41e586830596) (w 0x170c4c287210176 0x258409c468380e2 0x172c3ee472180e2 0x1c43974aef95fa)))))))) (q (q (q (q (q (q (q (w 0x5a423f4afb86aa 0x63e0b1818e88ff 0x70a241c1690905 0x5940e241c382ca) (w 0x8be0b3822e838b 0x23f2116c1670459 0x5740e048fd82ce 0x15ae245856a8383)) (q (w 0xc7216dc2b705b5 0xae418d431d8572 0xc6615c83188637 0x12fa25ec4870979) (w 0x122c2b644bf890e 0x8a60af82288adb 0x61a113c15f044d 0x1224284418782b6))) (q (q (w 0xe5615d83948a13 0xe4a1c8c2bb0721 0x5740df43938576 0x62e0ad818a837f) (w 0xb620c4c15b0311 0xadc16b42d9856e 0x11e60b0847885af 0x11ea23bc16108ed)) (q (w 0x113c47d447b82c2 0x26ae2e689aa91f7 0x2a02455c4551155 0x27844234a818892) (w 0x2c062e7846695fb 0x26fa31dc15f0c75 0x5744d349bf82ca 0x296615c8a58934f)))) (q (q (q (w 0x29e2545c44d1515 0x112454b4a7988b6 0x19a615d8668952f 0x1c8245cc44f1171) (w 0x51c455472188b6 0x17762ee80049607 0x122efc5df0009 0x176400245d78bae)) (q (w 0x162ed80048bb3 0x27a2edc5fb013d 0x18540b6409f8bfa 0x17f630b816c8bf7) (w 0x5b230ac61902d9 0x18740b646178c36 0xb1633682c482db 0x17422e1c7250b85))) (q (q (w 0x1c4c30145d18e4e 0x176e38985da8c07 0x27a300c7070c01 0x1ba42fa409f8e0e) (w 0x181635786048beb 0x181a2fcc6670bf1 0x1c2c35946078cce 0x186e38586728c33)) (q (w 0x17f22ebc70d0bad 0x1c0435a45fd8e1a 0x17be38085ee8c3b 0x1bea311c7010c45) (w 0x1c042ec46678e02 0x185638086148bb3 0x12335c7010cd5 0x1b8430b40058dc2))))) (q (q (q (q (w 0xb1637082c48c2f 0x1772336c6a50d19 0x1a9457f45dd8d4a 0x17ce33285f28ce7) (w 0x18a2313c6650c4d 0x19942ef46298cca 0x58e0b180128bbf 0x4a0b4c1690025)) (q (w 0x59c009416582ca 0x19963ce801282cf 0x4a346c7ad0025 0x1eec00946a58f5e) (w 0x1ace3db80128d5f 0x4a35ac7bf0025 0x2c0ba40138f66 0x3e00781748017))) (q (q (w 0x11e2008c01102e9 0xaf423b4175857a 0x11e615e847a88ef 0x11da0bac48502e9) (w 0x121423c4477890a 0x11ee22c8ada88f3 0x29e2370c14114c1 0x172454b46e98296)) (q (w 0x1c0622c87228df7 0x16543ee836f1191 0xedc24a83cf0956 0x11cc4918935141e) (w 0x54416483810aaa 0xcfc27547078faa 0x2b4c383854f0e17 0x1f62383c1510592)))) (q (q (q (w 0x1c4e577870d86de 0x2c43e582d10e0e 0x28d43e6839f021a 0xb243ea815115a6) (w 0x1c8e38f86be8e0f 0x1c9620a843b0ee6 0x4fc393c6830e5d 0x1c96392847106e2)) (q (w 0x1c323cecac50b19 0x248c382879d095a 0xf3c1f487dd0ea6 0xd743e5470d8faa) (w 0xe0438687250f3b 0x1c4c22a81510592 0x1f3c1648ad30e0e 0x241c1b88afa8e0f))) (q (q (w 0x28cc3e58713149a 0x1f3408684eb1482 0x2b4c38383970646 0x1662383c2c902a2) (w 0x2b4c52a470d91fa 0x3dc56447078e0e 0x3c00581668e4b 0x1ebe07b87728f5b)) (q (w 0x12ce25984b51239 0x14d23d9c2910f8d 0x9ec27147b78dce 0x1c0c556858a8f77) (w 0xee22c5c3cf117a 0x1efe47286950186 0x292a464c5dd0c79 0x1022519c8e50bce)))))) (q (q (q (q (q (w 0xd1c3894a35867e 0x290632482588e27 0x4e252ac0ed08f5 0x29e61ab8a6192be) (w 0x2394344871f07fd 0xb406b4a978626 0x27cc5264ac5878e 0x1f5c3ec8a6f1593)) (q (w 0x2bbe0ab810895b7 0x177a57dc2410459 0x2bfe09d80d10196 0x2b2a384c3810e11) (w 0x1ae2565c13900e2 0x16aa582c1750bbe 0x1c41a946bd8d7a 0xdc43978909160f))) (q (q (w 0x1c1c3eb82c90626 0x492383c2c90f3a 0x2c4bb479d81ce 0x155a484c00f0022) (w 0x5dc2534b098702 0xd4a585c2cb0956 0x293a530c07114c2 0x16fa586c7c504d2)) (q (w 0x3b45254b0f8556 0x4fc0ab87530ee6 0x1f6427b87109623 0x51c53047118fae) (w 0x2c5654c83b89627 0x2c523dbc4f70f6d 0x2a0a58ac93d079e 0x236c34a8b15027e)))) (q (q (q (w 0xe0407385c311ca 0x10b419f8409081e 0x2c5e1c0840c962b 0x28d621683971469) (w 0x1f3c51a8b150f99 0x25ba383c2c90e0e 0x25b41cb8409063e 0xb2438386eb085a)) (q (w 0x1bac38982c88dd7 0x1c1e1c487228dd7 0x2962389c1430e41 0xb2c1a84723871e) (w 0x2c5638e85ac92db 0x1e4a58cc91707f9 0x9cc4844b1b89ea 0x2c642d64b1d84e2))) (q (q (w 0x2c7e14880f71633 0x1dcc590c15708e1 0x3b45194b238846 0x55c3b9813f0ea6) (w 0x29641ec83b69467 0x4e406580d1069e 0x239434a85e71546 0xd3e54a89570802)) (q (w 0x2a321ecc4f509d5 0x2ab43e380c10442 0x1c7c09f87530f8a 0x2a360ee85228e3f) (w 0x2c962758aad89e6 0x151a593c0bb0795 0x2cae2398b298ab6 0x24da364c6730d91))))) (q (q (q (q (w 0x2cb61ed80c3028e 0x1dca36ec6730db9 0x25da38fc1570e3e 0x2cbe1e3802d014e) (w 0x2cc6204840d00a2 0x2cce3a980711659 0x2692586c55d1619 0x86c0e4803d003a)) (q (w 0xd4c1a884bb044a 0x14bc29a82810506 0x239437185e90d0a 0x13d43e388bd0b86) (w 0x1f7c52185b9050e 0x1e443e487d3161a 0x102418487cb0fb2 0x292a586c40d01ce))) (q (q (w 0xdac3978a4b828e 0x39c58685c311b6 0x3ac56b4b0d881a 0x5640ab872f0ee6) (w 0x108c58f4b35827e 0x140c280891c963f 0x2ce627b852e966f 0xb6259dc2451211)) (q (w 0x103a59ec5df0cee 0x102259fc30901ce 0x2d0e1c08b418612 0x24d434283bd06a2) (w 0x2c925a2c92311ca 0xe041e34b258652 0x3b421183fc968f 0x2d2e49e82c89693)))) (q (q (q (w 0x236c576caed0e5d 0x1dcc09f85c302b2 0x2ccc3974b4d82ae 0xff25a7c1551667) (w 0x2a541a789570842 0x92c2bc434f81da 0x2d2c5a687ca8497 0x28405c44218f9e)) (q (w 0xf32050c127024a 0x15742c54b4b8052 0x1f7437587db0b17 0x16e412585be969b) (w 0x1bac5a8cad30497 0x2d343ef82c90872 0xe041e244218842 0x226c1fd82cb169b))) (q (q (w 0x1e4a33fc67f0d32 0xa7c2df470b8e16 0x2d5614c890896a7 0x295a1c9c65d0725) (w 0x7416d465d8626 0x127a52bc3531136 0x177c33b4b5792da 0x295c1c7803b003a)) (q (w 0xfec1ff889b06a6 0x2d6621f82c894af 0xfea5adc38107f5 0xe045aec4eb0612) (w 0x1b7a5afc15108fa 0x29ac2004b618bc2 0x2d8e27b85a894d7 0xf2c1e280ab0745))))))) (q (q (q (q (q (q (w 0xb84261849e96cb 0x2a6e54d87dc96cf 0x119a5b4c2e116c9 0x1c625b5c7530292) (w 0xb8424f4b6d9536 0x2dc6163879296df 0x2d7a5b9c3050a81 0x2d7e1fa847d16e2)) (q (w 0x13aa45fc47d117d 0xce41a84b7588fa 0xfc00c85de96ef 0xe525bcc35506a2) (w 0x2dee1db83bb012e 0x25c1ca8b790d1d 0x103a5bec3b70776 0x2e060838b7f865e))) (q (q (w 0x1a2c0a882f30589 0x1f4c1db8b7b0702 0x24225bdc7db0f92 0xe042a94b838542) (w 0x143419184ea970b 0xe640838976970f 0xc725c4c409081e 0x2e2e1aa8351007e)) (q (w 0x141a5c6c2ff07e5 0x2e3e2978537067a 0x2e4619e833909bd 0xad2598c3971661) (w 0xc8c1644b938422 0x2e5e015818e972b 0x2dba5ccc2e10789 0x144429782c90956)))) (q (q (q (w 0x2d8a5cdc4eb09ea 0x250c5a04b638aba 0xf1416582e11136 0x77416385229683) (w 0x11f45ba84f315a6 0x12a418084a0973b 0x2dd41a08792973f 0xbac1e54ba188fa)) (q (w 0x2e9616383f29747 0x4da5d3c2fd0789 0xc0c5d34ba9921a 0x1e4c2a785ba9757) (w 0x103c05783a0975b 0x10b41918953175f 0x39458687529763 0x1f745b687d10f9a))) (q (q (w 0x2a863ee87cd1542 0x10c43b982911629 0x1f443ee855d082a 0x5645994b0d96da) (w 0x1f443e687dd1202 0xe041d080af16da 0x1f6c2bb8b0d1542 0xd3421045778fbe)) (q (w 0x2d3c5188b6d0fa2 0x1f443e687cf0712 0x2c7c3b987dd16da 0x1f3c1c487df0aba) (w 0x16b2550c7dd0f9a 0x25142a583fd04f2 0x248c54a899112ae 0x1f3c1c48aa1082a))))) (q (q (q (q (w 0x1f6c2ae87cd0aee 0x15de3e387dd0fbe 0x2a865b68b350fa1 0x28c2586c5290b11) (w 0x1bac2e188db1542 0x1f4258acb6d0fa2 0x70258fcb6d01ca 0x3ac09e828300ee)) (q (w 0xb445524b339532 0x18a45994b358faa 0x140c28085670ce2 0x17a44a285af0b5a) (w 0x13642e18a9511b6 0xa4458f87d90e22 0x2c5420a84310ee6 0x1f7c3ee87c90fa6))) (q (q (w 0x1bac17987c70f9a 0x2c565b687d10aee 0x22fc599c30916b5 0x64c2f04b4f973a) (w 0x148c47a8531038e 0x126435c879309ea 0xb44256847308f2 0x13645a787d5166a)) (q (w 0x1f741a687910fa6 0x150c3e387cd0fbe 0x1f442bb86eb058e 0x283c58a87cf16da) (w 0x2a544a289571246 0x2c7c3ec8a4d0bca 0x13dc3dd83fe969f 0x2d3c3eb87110626)))) (q (q (q (w 0x2c543e787c70fbe 0x1f6454a89fb12ae 0x10545184711963e 0x170c46d8aa10e22) (w 0x1f443e385770dd6 0x34452c457796da 0x1c406189848e23 0x1cba52cc7530f77)) (q (w 0x1d4c3ddc1590f76 0x4fc3e68b6d0fa2 0x2c5630c81749543 0x1f5c5a7c8b10fa9) (w 0xd4c1aa831305a2 0xc1417e872f00e2 0x14042974b5b86ee 0x2ed617e8b649767))) (q (q (w 0x152a5a3c0bb168d 0x11c25dbc40d0702 0xc24207458b8b16 0x2b5c59f83529773) (w 0x1f442c5813f00e2 0x239434285e716da 0x162e3ef87db0fba 0xd341b8872f0842)) (q (w 0x2cfe5b687d10592 0xb2459f842d0841 0x10865b687d1069a 0x2b5c2c580ed0f9d) (w 0x55c0ac87730e5e 0x2db43e88a31027e 0x162e21088e50bce 0x1dca59fc4770a8d)))))) (q (q (q (q (q (w 0x1f443d9c4310f66 0x162c20a85ad16da 0x1f742ae8a95128a 0xf9c5da87df0fb6) (w 0x2db43e885770842 0x255c0cc83fc8843 0x6663e78415152a 0xbf41e28381072e)) (q (w 0x108437583e708e2 0x162e5b687d10aee 0xe0430589571691 0xbf407683c515ae) (w 0x1bac1f38b310f9e 0xf1c05d89849777 0x1c45dd8445072e 0x55c0ac87730e5e))) (q (q (w 0xb1c1f3858b027e 0x1f7c2bb84210dd6 0x92a210cb6d0fa2 0x28c45a84577868e) (w 0x1f341f38bb48b17 0x10bc3b987cf0e0e 0x162c20a8925087a 0x1f6c5b687d10842)) (q (w 0x39c2f38aca8b17 0x92c1a1840f11ca 0x4fc5b687d10842 0x56457647078b16) (w 0x23942f381570ee6 0x1f4416487070f9e 0x1c1e2c5813f16da 0x2966397813f14b1)))) (q (q (q (w 0x340578333081d 0x1f42199ca650742 0x1d4c09f8b6d0f76 0x1a0a3ddc7cd0b16) (w 0x1cbc2c58acb827e 0x1c1c3dd83e706ee 0x1f3a383cb6d0fa2 0x162c383842f0e3e)) (q (w 0x1f6c5b687d10842 0x2a5c3eb458b8fba 0xc2c36c88968e0f 0xb4423c83510c32) (w 0x10842cf87dd166a 0x1c7e3ea858b0a86 0x1c7c3e68b4d0331 0x12b4297853703a2))) (q (q (w 0x2a5c3eb88b10faa 0x10543ee830505fa 0x10bc3e7843d0ee6 0x1f442c586eb1462) (w 0x1794483842116da 0x66658f87d9149a 0x9a40628627030d 0x12641dd86b904da)) (q (w 0x12b416884790b1a 0x136445887d5166a 0x24d42c585430fba 0x1f644918705141e) (w 0xc1c3e687530e0e 0x6641e783e705fe 0x1f3c21e8773082a 0x162c3758a31085e))))) (q (q (q (q (w 0x2c7c2108b6d0fa2 0x6665ad86ea818b 0xddc136ca590f99 0x3142c586eb1662) (w 0x2a82313cb6d0fa2 0x162c375862707ce 0x189e0628b6d0fa2 0x3143138a330f9d)) (q (w 0x1c9a383cb6d0fa2 0x1bac38387cd06ee 0x4fc5b687d10b16 0x28cc3e64707818a) (w 0x189c3e7870707ce 0x162c5b687d10dd6 0x1c441ff4627818a 0x3b41c1838b1546))) (q (q (w 0x1f4c54a8957069e 0x4fc17987dd0f22 0x1f3c21e8773082a 0x1bac0628627085e) (w 0x10845b687d10b16 0x2a8c5a383fc869f 0x4fc54a895701da 0x10f43b9846d082a)) (q (w 0x314313842f0f9e 0x1f342108b6d0fa2 0x10d416440c5869e 0x13cc1a58a8c869f) (w 0xfac164438389d6 0x10d62ad85968843 0x29b2236c8c108c9 0x76416489090996)))) (q (q (q (w 0x13ac27685750646 0x162e28589df0b7e 0xce45c58679128d 0xeac50b83d305a2) (w 0x1c1e0a284648c4f 0x109c25ec6c90979 0x119c0ce82f9084a 0x2414297853508ca)) (q (w 0x1c4652688e50bca 0x27b238fc02f031d 0x103420783810612 0x128438f849e8f77) (w 0x23061e784668e3f 0x27b647289050e0d 0x119250bc3cf0b31 0x28ce4728905082a))) (q (q (w 0x234c52cc4c11451 0x2b7c38f4a8d881e 0x2a865ca8408952f 0x2a5c51c82ff077e) (w 0xbe24f84a1005e 0x139c51cc2110a81 0x2bc21083a095db 0x1cbc1b98aed0812)) (q (w 0xbc07383cf0dd2 0xd342608a8d14b2 0x13aa374c7d1018a 0x131c29784f5172a) (w 0x2bc2546ca970956 0x2a841c085470b4a 0x31425584c70a5e 0x29342f289231322))))))))) (q (q (q (q (q (q (q (q (w 0x28a423988e5120a 0x1f7c3ed80c5151a 0x2daa546ca4d0bca 0x1f645468aa1879e) (w 0x239448287d10dd2 0x2a3628684ea8dd3 0x28a4576c4cb0591 0x2c7e2408b8715e3)) (q (w 0xb4448d8b43076d 0x2c7c1e784210f9a 0x246e24087d5170e 0x4b4233862708c9) (w 0x13641688b4506aa 0x23944828a4d120e 0x152c11185d2963f 0xf7c2d287c5128e))) (q (q (w 0xe04544846708ca 0xb3c03b83c50ea6 0x226c1a982cb05aa 0x2ecc27a84eb0612) (w 0x1f4c51484ab0a5e 0x1f7c3ed87910f92 0x1f6458f87cd1542 0x1ba43ea84811236)) (q (w 0x264448385e5120a 0x248c52688e5126a 0x1f4406287c90fa6 0x13c0e146e98f9e) (w 0x13ac27985151237 0x2a86263849e8a2b 0xf1259ac4c716dd 0xb244bb82e10732)))) (q (q (q (w 0x11825a1c323065e 0x1f1a5a2c42507a2 0x2b925a8c7c50442 0x2272572c49f05fe) (w 0x132c5144b5b868a 0x2dbe2638a2896db 0x1f425ddc0eb0505 0x1ba420a8bbd95e6)) (q (w 0x77c0d489088dd3 0x16fc2a085750b3a 0x277e28589df0982 0x131c0178b2b0b29) (w 0xc8c1a882c90762 0x1022017c34d0612 0xbc5b543b1975e 0xbe3ed87cd0762))) (q (q (w 0xbac263802b094d 0xc8c5a182c91746 0x291c4c48b3a9657 0x151c2ad85bd0b32) (w 0xe045958b9b08e6 0x1f643ed802f1682 0x26242df402f93be 0x241401749df8a26)) (q (w 0x23944c889070bca 0xbe0628923149a 0xbc38cc3cf0e31 0x123c5948594805f) (w 0x11941ef8b8f0956 0x1d4c1c08a8908ce 0xd4416582cf078a 0x13643e487d30612))))) (q (q (q (q (w 0x277c48d84f2891f 0xbe444c8a869237 0x19ec33c866b0db2 0xf2c1658b771716) (w 0x4dc23280bb0756 0x103c0738a8908ce 0x1f4c58f87cd091e 0x26442cf84d90f92)) (q (w 0x29342f289071246 0x1f6447289050bce 0x1c6406287cf0b16 0x1f6c01787d50902) (w 0xbe37487cf0fa2 0x2dcc0d4820b1211 0x1dcc0a28a32891f 0x1ba4017858b886e))) (q (q (w 0x2a5a017c7d10f9e 0x2a2438846798982 0x12342bf87c90fa6 0x23c06f813a8dd3) (w 0x12f60ce84bc9133 0x1f7c33c86e90fb1 0x4142064a33818a 0xc944bb8399163f)) (q (w 0x13dc51943259712 0x3143ef86790fb2 0x10a419287729467 0x127c17587df14a6) (w 0x52406284830982 0x130457284210ea6 0x28cc1e780c5069a 0x1c42519c7d70906)))) (q (q (q (w 0x1f7c2bf87c90fa6 0x13dc54480c5091a 0x1f7c3eb8a330fb2 0x26403b85d28e23) (w 0x251c54489851546 0x151c2a683370ac6 0xf2c1c082c90176 0xb5416787cd078a)) (q (w 0x12ac24a82cb05a2 0x1f243e98b6d1452 0x11d43ef80c50f22 0x1f544918991141e) (w 0x1f5c3ed87d10e22 0x159410d85489467 0x1f4c31485e1037e 0x158c2d441bf8f22))) (q (q (w 0x12c40df8671084a 0x138429785350392 0x13dc18b830d150e 0x1f243e987d915b6) (w 0x22f438786e308ea 0x2a544fd89231322 0x1c6451941bf8fae 0x1f7c38887d5037e)) (q (w 0xbc3e887cf0fb6 0x158e34283508393 0x39c541456585a2 0xe042b283090822) (w 0x12ac2ca855b0a8e 0x10462f382d1092a 0xb2c2a38a2b0929 0x2ec1e383cb0702)))))) (q (q (q (q (q (w 0x1f343dd80e71546 0x283c47280c50822 0x2a544fd89231322 0x10463ea8a8908ea) (w 0x1f422b2c0c50cf2 0x22f435384671582 0x1f1a519c7d10e23 0x137415187731776)) (q (w 0x15d414385471212 0x13d42dc85bf0ab6 0x137625584c90a5e 0x129401581a5031d) (w 0x137454b4a838796 0x1b8c5198b410702 0x26444728685117a 0x1f6454a89131246))) (q (q (w 0x1f5c24181c90aca 0x1f443ed87cf005e 0x10443e88a89018a 0xbc3eb87d10fb6) (w 0x18920e4c7cf0392 0x722208c1870bba 0x1ba20e4c7d10e32 0x31433c87d909ee)) (q (w 0x13763ef87d70906 0x2db41a787070ee5 0x1f540df88bd0d4e 0x10543ed80c509ba) (w 0x162c20a86ad0fbe 0x1f443e7802f0392 0x6fe1918a84805f 0x103a0e4c02b01ad)))) (q (q (q (w 0x14bc3ec44dd9236 0x28a22b2c4ab0996 0xdc4393458b860a 0x162c16486ad9762) (w 0xbc3e78471027e 0x12ac5394707818a 0x1f5c27b80c51452 0x3943ec87df0e0e)) (q (w 0x162c1644707805e 0xbc3e78707085a 0x4fc3564707818a 0x1f3c383842f08e2) (w 0x9b423846ad805e 0x1ab4164826d86ee 0xbc3e78707085e 0xb241bb872f0d06))) (q (q (w 0x10bc238813f0d5a 0x1ab601787cf0e0e 0xcfc39786830761 0x10bc238813f06e2) (w 0x1a0e01787cf0e0e 0x1c9e49189910a8d 0x156c54187d508ea 0xe0419985950b3a)) (q (w 0xb24532830505fa 0x1ab43eb84830d06 0x1f6c1a68707085e 0xcce3e7802f018a) (w 0x10b4341c8d30761 0xccc1f487cf144a 0x112a017c02f018a 0x2bd43ef43338836))))) (q (q (q (q (w 0x14ba225c02f0fa2 0x1aac2f285a91456 0x2422354c6a9128a 0xa8c2df46ab95be) (w 0x11cc56f46ad8a26 0x156c2ba85471212 0x16f45238b828e0f 0x28ae58e859c9237)) (q (w 0x246c2ba89090992 0x105420e87730d5a 0x112c062802f15e6 0x6a42ce4a338fa2) (w 0x6a628584cd0a82 0x12ac560c2730b39 0x6a43ec84f50a5e 0x246c2ba890916a6))) (q (q (w 0x105420e87730d5a 0x1b8c22580c50fa2 0x1c2a0d4c02f117a 0x12ac515491b8a16) (w 0x2bce27a85130a5e 0x225c1ef83e30db9 0xb240e88753066e 0x12ac26885370a5e)) (q (w 0x1b8c2cf87c90fa6 0x28ac45e8abd018a 0x1b7606285751212 0x2bd62408b7109a5) (w 0x1dcc356843f0f25 0x2bcc26c86dd13da 0xfd4240891b0fb2 0x22f437181a9069a)))) (q (q (q (w 0x1f442258a33005e 0x291c57a41a9818a 0x1f6457981a90b2a 0x120445e86e31236) (w 0x3141a6844b1466 0x3940d4c02f07ea 0xef404a8b788d5b 0x1adc35c8673059a)) (q (w 0x95418a84108dbb 0xd4404a8193003e 0x11dc16883bd0932 0x16942a3854b0dba) (w 0x1f4c20f85370a5e 0x2ecc1c487910f92 0x11cc5a8854c8823 0xe241fd830909d6))) (q (q (w 0x1a245b782c9068e 0x248c50789910822 0x1b8c47286850d2a 0x1f6451484ab117a) (w 0x136406287df0d5a 0x14ba36ec7db005e 0xc2436e848107b2 0x283c4c8841107f6)) (q (w 0x1b8c34286950d12 0x12ac45e88e51246 0x13643568a290fb2 0x1f6c1c487df018a) (w 0x127427543d9805e 0xc041648347067e 0x28a401783f516ca 0x104606283d90f9a))))))) (q (q (q (q (q (q (w 0x1ab626981710af5 0xc04072841115aa 0xf643e68a2916ca 0x6a4062802f07ea) (w 0x76423984ec87b3 0x16e42ad87070a8e 0xb2449285110b7e 0x144c23987928823)) (q (w 0x16542ad87070a8e 0x264420882c7098e 0x6a41fa834d1246 0x1f6c1c483d9018a) (w 0x2a641de4411805e 0x1f5416888e50d2a 0x1f6c01783890822 0x1cbc565893c8823))) (q (q (w 0x2d9418082c906e2 0x1f340d4802f07ea 0xacc2df46dd8822 0xb244928511127a) (w 0x167401783f5176a 0x1b7406284110f9a 0x24220d4c1a907b2 0x16fc150c2a10546)) (q (w 0xf6620a841d0ee6 0x2af41c482f514ad 0x14bc27a83d90cba 0x130426487d91136) (w 0x3143c887c9091a 0x12ac22587d10626 0x1a2434288bd0dc6 0xbc0d487d711ca)))) (q (q (q (w 0xe3c2ef44118fb6 0x19c43e38a6b037a 0x1f243e98419082e 0x197236ec4e50f22) (w 0xb3c3e686dd169a 0x125416582d105aa 0x27ec20887d508ea 0x2a543448a0f1322)) (q (w 0xc4c3ed88e51246 0x1f4401781a90fae 0x146435542cf8956 0x14bc17b84bc85ab) (w 0xb543ec889b0a6a 0x15fc3e487d309ea 0x69425242d5891a 0xb5444d82cb07b2))) (q (q (w 0x10642ca859d0aea 0x8843e242d5882e 0x1f1c2ca855b0a92 0x264416a87d508ea) (w 0x239449186e30d0a 0xc4c24187db117a 0x1f4401781a90fae 0xb5616780c50896)) (q (w 0x2d5a1ecc51d0b7d 0xc4c24188e50d0a 0xb3c01781a90fae 0x152413e87c68823) (w 0xffc27285950ab6 0x2a54344899113f6 0x1f5423a88e51246 0x31416782d50822))))) (q (q (q (q (w 0x6a43eb83130fb6 0x13dc53942cf805e 0x6a43eb87d905ab 0x31451484ab0982) (w 0x2d943e644118fbe 0x2b6a225c2cb05a2 0x10443ea847501ca 0x1f5c18987db0fbe)) (q (w 0x1046167802f0352 0x24940178b1108e1 0x2d92167c2cf0822 0x1a1416787cd12da) (w 0xc4c1fa88e50bce 0x131c01781a90fae 0x6a42418a97018a 0x158c47242cf818a))) (q (q (w 0xc4c16787d50896 0xbc1fa81a90fae 0xb3e1c287228353 0x10743b982a10b79) (w 0x1c640d442a1882a 0xf3c3df44118fa2 0xfa43e683890ea6 0x1f6c0d480c50822)) (q (w 0xc041e4402f805e 0x2e545ce41a982a2 0x11f454b43c9898e 0x112e0f185bc8823) (w 0x2422252c4f50b75 0x4da25ec245053a 0xd0c20445638182 0x10cc57546ab8696)))) (q (q (q (w 0xe5c35584208e0f 0x1c8e1a282c88e33 0x2df238dc3cf0e35 0x2af43428695084a) (w 0x2df23dfc2d111ca 0x1c64383491b968a 0x2afc3e847078842 0x1f5c27a8b5e8e33)) (q (w 0x1b8c3448b390a5e 0x130445e88e50fb2 0xbc062834d0956 0xd424b6c7d10836) (w 0xe9404d839305ea 0xc4c32e84fd1502 0x16a427a8b5f0fae 0x1a1434485950ab6))) (q (q (w 0x1f4c45e88e50e1e 0xbc2a1834d0f92 0x1f4420d871b018a 0x197238cc96d0e32) (w 0x25b63eb847f170a 0x85405d8ab70f89 0x97c38d85570352 0x4943d741a9805e)) (q (w 0x13bc4c481db0f8e 0xc2458e87af81ce 0xe044f6c3fd07f6 0x110427a813f0352) (w 0xb1c2b284650fae 0xfd43ec84d31672 0x1a9c3e687d10836 0x239434488bd0dc6)))))) (q (q (q (q (q (w 0x166425587df0e32 0x6a6062871b148e 0x4fc58e83450f5d 0xfec164830908ca) (w 0x544569838107fa 0x16640d484cb12da 0x106c38d80c5005e 0x1a2445e86a70fa2)) (q (w 0x6a63ef871911ca 0x11940fb813f0569 0x2d722b2c2870a6e 0x5443d7c3810a9e) (w 0x28ce1c08ace92db 0x132c4b687d70cba 0x16b427a85650fb2 0x6a42ad85910b52))) (q (q (w 0x1c6c062802f069a 0x1a9c3e687d10836 0x1a2445e870f0dc6 0x1f7c255871911ca) (w 0x239434487ae8353 0x16a427b87d709ea 0x106c45e870f0ab6 0x2ada2b2c02f0fa2)) (q (w 0xe941c9809d012e 0xb1c179844113da 0x4fc3e2856502a2 0x13dc28084650fae) (w 0x150c3e487d3157a 0x97c472868907ea 0x156c2d484f50b3a 0xbc38d81a90b2a)))) (q (q (q (w 0x1f4420d80c50d4e 0x5463ef88bd0e1e 0x15c420d848f12d9 0xe4a247c02f018a) (w 0x11841a883a505ea 0x197427e8a810136 0x1f6424787d70626 0x156c2d484f502a2)) (q (w 0x1a240d485950b3a 0x2394353870f0d0a 0x150c3e487d3117a 0x106c38d80c5005e) (w 0x1f4204dc7d10fbe 0x26e3ef809b0666 0x54616582d1169d 0xf243ea86270f7d))) (q (q (w 0x1f4c2928b390fae 0x1f442a187910f92 0x1a1445e86e30fbe 0x105459887cd11ca) (w 0x26c3e780c5177a 0x6a6255871b005e 0x1e443e48ab116f9 0x1f443ef84250a86)) (q (w 0x1f3426087d505a2 0x1a545de84151662 0x26c3e788e50d0a 0x6a43ec802f0e36) (w 0xf4c33541a9818a 0x5445c58b7b0cf6 0x150c3e487d309b2 0x102419f8a648667))))) (q (q (q (q (w 0x5bc38f854f0793 0x246c1688b1d0faa 0x150c1a687910f92 0x22f43538ab10f9e) (w 0x6a4199859d0b2a 0x109c20a8b310f9a 0x1a1434a87df084a 0x1c6c3e78bbd11ca)) (q (w 0xbc3e8809b018a 0x14bc25e84a48137 0x166452388bd0dc6 0x1c6c2b785950956) (w 0x6a6062809b005e 0x12f4199c5190b75 0x291c0d487d9163a 0x1c6c04d856f0b32))) (q (q (w 0x154a04dc0c5005e 0xc1437541a995c6 0x1e4a247c02f0136 0xb1c1a683c50a9e) (w 0x13d406286eb07da 0x156c45e870f0b52 0x1f5c17e809b005e 0x22f438785a909ee)) (q (w 0xfb424785950ab6 0x31404d802f0dd6 0x6643e644a58fbe 0x1f3c4728685094a) (w 0x2cc20ccc02f0136 0x33455b44a58f66 0x18540c385df046a 0x125424d84b10036)))) (q (q (q (w 0x187431187d508f2 0xfc33d867d173a 0xd441aa8b8b0612 0x1f5c25287cd02a2) (w 0x16b4280850309ee 0x1c3c3428a0f0b52 0xfd445e88e51246 0x1e443e487d30332)) (q (w 0x156c29287df0a86 0x123c2ce825f0b2a 0xbc04d86eb07da 0x3943ec4151818a) (w 0x54604d8151030f 0x10543ef8b230f9d 0x26c37583ed02a2 0x9b20ccc0c5005e))) (q (q (w 0x54420a81991662 0x26c01786eb07da 0xc142ca4151818a 0x1bac1f6856f0333) (w 0x54404d80c5005e 0x26e00380d6805f 0x127a062c3830761 0x1144dd415185ca)) (q (w 0x9b60358138808b 0xb621a8c31f0761 0x7740e142c38586 0x123e0c287c485b3) (w 0x2d9416483591509 0x8dc2b64359976a 0x16ea252c5470a9a 0xd4416444bd8a26)))))))) (q (q (q (q (q (q (q (w 0x120c54b84c71286 0x9b6073826c86a3 0x92a27ec34f081d 0x2a32280c2c90a22) (w 0x9b420745658642 0x15742d646238652 0x1c6614e8b548c4f 0x5f625a817d092d)) (q (w 0x129a38dc0d30275 0xd7c4e047918956 0x104626084108f27 0x4f23d7c4c514d9) (w 0xd0416447b38d36 0x246e26385948f7f 0x25b62978a3b08cd 0x1124ddc1510956))) (q (q (w 0x27ec2f284e1150e 0x11d454a8a4d15b6 0x13dc01787c90fa6 0x188a022c7d70fb2) (w 0xb9c358835b11b6 0x10541948b8908ce 0x106c3e784290ee6 0xbc3e587d1177a)) (q (w 0x13dc4dd87d493db 0x27b43eb8483008a 0x109c212802f0f96 0x1f6c3e88bbd0836) (w 0x145459249bb8fb2 0xd6c0128ba30902 0xca42078b8905ce 0xac19282c885cf)))) (q (q (q (w 0x5441e584a9060a 0x120c02287d505ca 0x10544dd83cf05ce 0x10a43b98427084a) (w 0x2ef43ef841b0f9e 0x1f6c01787cb0fa2 0xc9619483b085cf 0x22f435384670fa1)) (q (w 0x145437489868a2b 0x1f5c02284f70faa 0x1f2c3ec82e7064a 0x109c2128415005e) (w 0x1f445de841b0f9e 0x1f2a022c7df0fb6 0x116022802f0f26 0x22e20dec1bd09c9))) (q (q (w 0x25dc51182e78176 0x25cc20680e7020a 0x10545988397079e 0xbc3e584290ee6) (w 0x1f7c20d87cf008a 0x2c7a022c7d1177a 0x2ac428a4425873a 0x1f4402287108dd3)) (q (w 0xf2c0558a90808b 0x29c53f48b985ca 0xb945b249bb815e 0xd6252bc3cf13db) (w 0xbc3e58a570902 0x69c5cb4359879e 0x12a452bc49f0796 0x1b72535c3cf05ca))))) (q (q (q (q (w 0x156c2a383f7091e 0x1f7425582f90b2a 0x1f4455284950936 0x1a2423a83cf177a) (w 0x2a544d689fb11ca 0xfde3ea8923141e 0x125c2568b4d0949 0x186c37e82d70046)) (q (w 0xb2c17a89470ce6 0x1f243e987d907ee 0x105c20c80450b3e 0xbc3e687d1177a) (w 0x2a544d68475079e 0x1e4c3ea8923141e 0xd643eb848314d6 0xbc3e587cd0a2a))) (q (q (w 0x8e3e787db008a 0xbd624f830711a1 0x8a1acc6950ded 0x2e8a011c7d10dd2) (w 0x182401286a71182 0xd6c024862312ee 0x233c1948399081e 0xb945de84150fa2)) (q (w 0xd6a1fbc02f0f96 0xb2418f892704da 0x1241ad441785ca 0xac18f892712ee) (w 0xf3c45c83cb0592 0x105c30486a708ce 0x120c0a884a9060a 0x8c3e882e507ee)))) (q (q (q (w 0x54601787cb008a 0x1f2c5de84150649 0xc960a88023005e 0x261a1fbc2df1541) (w 0xc9428a83cf06a2 0x8c02287d102a2 0x13720a8c02f0f96 0xbc3e584150652)) (q (w 0x54424080450046 0x25cc5974325977a 0xbf456985b886a3 0x101c2a3835b0ab6) (w 0x2a8a1a8c3510702 0x19cc37e84a50766 0xd443e683d507a6 0x167c3e887c90fa6))) (q (q (w 0x2e4428a83ab079e 0x27ec3dd826d01ce 0x2a544d6804508ea 0x23942f38bbd082a) (w 0x5443ea83250fae 0xbc3e580230fb6 0x15bc52382a08047 0x1f3c01180451536)) (q (w 0x14541e787d1177a 0x39c1738a7e82a3 0x4dc45989aa84db 0xb741e680bb0f8a) (w 0x11fc2a983f30ab6 0x1f74073875304da 0xf3c383840d119e 0x10543e88b31072e)))))) (q (q (q (q (q (w 0x5440228023177a 0x14da011c02f0f96 0x8c38840459476 0x8e3e88a890fa2) (w 0x24da0a8c3890771 0x1bba136c0c30712 0x244414142a1917a 0xc962a18b6c85cf)) (q (w 0xd461cb82dd0789 0x28fa1d9c9250a01 0x1662011c023005e 0x145c164402f8aea) (w 0x133438c85bf07e7 0x29b438c44178996 0x105c1f9848f8b7e 0x17343ee830316b6))) (q (q (w 0x17243ef85cf0fb2 0xc143918416892b 0x24242ba85ba882f 0x1504536820b0e32) (w 0x137628c8a2a894b 0x1f7424a8417094a 0x1f7c2e787d90b9a 0x61a252c7d10b92)) (q (w 0x12943ef85018b8e 0xabc2ce45158046 0x534038826c8c37 0x1cbc2df829f0ee6) (w 0xdc43e687530fb6 0xfa45ad86eb068e 0x1f2c1e78303144a 0xdfc1a38b0e8c47)))) (q (q (q (w 0x249423881590dbb 0x1f642e587dd0c46 0x30453346e98046 0x1f143ed82210ddf) (w 0x1f1c12f87530ade 0x16742ca80710286 0x11c421e87730def 0xc141bb872f0c36)) (q (w 0x172c3ee86230dd2 0x12943e587cf0fb2 0x16f2311c5150046 0x15cc2dd46e98ae6) (w 0x1b5634286d48e23 0x8c25280e50c45 0x188e2f48282894b 0x1f6238cc64904b5))) (q (q (w 0x2c723ddc5cf0f26 0x1eec01147c78a32 0xd7451247cf894a 0x1f4408684a48fa7) (w 0x125401144a58f9e 0x1bac1f9824a892b 0xcfc1d843f3885e 0x1f623e7ca2507d2)) (q (w 0x1f3c3ee83f30b96 0x1f7c21783030dd6 0x8c24a87d10a02 0x61c3e843f3894a) (w 0x105c26e848e830f 0x105c37b87ca891f 0xde439784370ee6 0x14541f9848f1286))))) (q (q (q (q (w 0x8c2e787d9094a 0xc1436e44178fa2 0x1bdc217847102b2 0x1cbc3e581570ee6) (w 0x1454217847102b2 0x39420b83f3094a 0x172c0c343f3882e 0x8c1f987dd0b9a)) (q (w 0x1eec08687d0830f 0x16ea011c023030e 0x15ec2cb418783c2 0x105e239849687e7) (w 0x123e2b48567166d 0x234224ac0f707f9 0x2ac0b144a588fa 0xf943aa44dd8056))) (q (q (w 0x13bc3f845018fee 0x15ee23e84f28a2b 0xf2a36ec2910b5d 0x12ec59b46f791d6) (w 0x3f42ef44bb8972 0x10ec164472f81f2 0x4400787968ee7 0x30c3aa47bb8016)) (q (w 0x1f3e1a384ee8f97 0x10223e8c2410b79 0x24e23eac40f015e 0xa5c3dd47d78186) (w 0x7842df47d98536 0x11f455647db83be 0xc1c16447dd96ea 0x22ce23e8ae50fbf)))) (q (q (q (w 0x4e2384c70914dd 0x290245cc0ed08aa 0x23dc56948c18176 0x29c3d548d189d6) (w 0x272450449118816 0x103249bc291131a 0x5dc25449399286 0x25e4561891092e7)) (q (w 0x102a488c8ef13aa 0xcac1ad8b5b0092 0x24465ad891092ef 0x28b24c3c2210a91) (w 0x166a356ca290d5a 0xb745694a2b8ab6 0x275c4ea84eb12f2 0xd1c4e0898a947f))) (q (q (w 0x120427584f303ba 0x23bc4ea8979072e 0x2d6c1e24a4193ae 0xb744f44a6b919e) (w 0x12c3d54a6b94d6 0x28fc468835b004a 0xe641cb848109e6 0x27544bc89d714d6)) (q (w 0x185433d4a6b91de 0x13ec539c319046e 0x151c2a6817b09f2 0x26540f784e109ca) (w 0x1bb437189410d9a 0x2a1e27a8534950b 0x26762a3899d04b5 0x16542ce855b04be))))))) (q (q (q (q (q (w 0x13bc3718a869513 0x13741e54a878c56 0x2a1c0f94a8d878a 0x25dc48883cc950f) (w 0x27544778979078a 0x24464bc83c511a6 0x27ba4bbc31f15f1 0x25dc1644a978372)) (q (w 0x23bc4bc891105ba 0x27642a3491193aa 0x218c1c0862d135a 0x25e44778911072e) (w 0x6044f24977889e 0x27bc433897703e6 0x29ca4bbc44f112a 0x151c0bd81bb0366))) (q (q (w 0x7cc0f88a6f0a9a 0x1b8c4a086cd132a 0x25f44bb8a0d0dda 0x123424088d113e2) (w 0x216c1fa834d0b82 0xe5c43183810f52 0xd1c19b806b0782 0x27bc20383030592)) (q (w 0x1243d58085112a 0xefc47788eb0732 0x113c4ea891112f2 0x6bc4a081f08d9b) (w 0x120c29b84ef0dda 0x217425384a90956 0xd1c4f788950d9a 0x1eac1648027010a)))) (q (q (q (w 0x23ac03580490606 0x113c4ea85c1080e 0xefc47783970732 0x7ca366c91112f2) (w 0x234c20746358c6a 0x200a366c6cd11de 0x1e4c43048d18372 0x1b3622789d50d9a)) (q (w 0xd6c01288ed0f55 0x24441cc88ed8796 0x2754366897911de 0x12ac51488a892ef) (w 0x17042cf84f71552 0x25e44778911072e 0xa0a514c97b089e 0x151c37c85e9152e))) (q (q (w 0x16e42df855b050e 0x24441cb88630702 0x219c227897911de 0x103c07388031452) (w 0x120451f89f112fa 0x25dc16582e512f6 0x27541af834710c2 0x244416486cd072e)) (q (w 0xd7e22788ef12f2 0x27541af82dd11d9 0x23bc4bc89110732 0x1674432435f8d9a) (w 0x192412c825f04d2 0x200c110854d0df2 0x2ec4f188630702 0x25f418283cb13ca))))) (q (q (q (q (w 0xb745468a5b12f6 0x2754195831f0592 0x24441cb844f0d9a 0xd7c4eb897911de) (w 0x1b365358a4086bf 0x296c2418177150d 0x2a12476c305093e 0x216c1fa834d11a2)) (q (w 0xdc43183810f52 0x25f44f883990f56 0x22b4476897b0d9a 0x1cf403788f7004a) (w 0x21844f78367112a 0xb244ea82dd06ca 0xe5c1af8403068a 0x113c4bc88ef1222))) (q (q (w 0x60454447ab8b82 0x1eac29b88a913ca 0x23b44bd86cd12fa 0xe042e08025115a) (w 0x2d6c201839710c6 0x23dc05d830505ba 0x1bc1b28861112a 0xb241b3873d13de)) (q (w 0x25e4488835f068a 0xd6c22789d511de 0xd1416482dd0806 0x23bc4bc891106be) (w 0xcfc1be435f93aa 0x1eae05481668d9b 0x8b2454c723081d 0x22b62ac85530486)))) (w 0x468c3970ab1 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(17,770094),(22,118761685926023),(23,1139547609419415733),(24,3122240455364105195389349438561857214248787978),(34,1589841044790116400),(77,10134634635),(79,127242468005662085500534803),(80,8117414168128933568652),(91,16616688732438838669006218255830958086),(98,623994928667413969166757707978),(113,136355885326525),(114,1974497),(133,14631010459),(134,1843407),(168,103367400751576146292432918),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(182,14905419600110310195234),(186,194621209362531),(190,13208413748962376736809),(195,1139544858761240749),(196,10847144907794660253702),(197,10847144912192706764806),(199,11275657350),(204,136905573990601),(212,1099011914909565142),(222,13355924648406880313355),(223,1139539913509396685),(224,10994736874783114616842),(225,11544125578),(226,128654404575370),(228,11208417426),(275,11289920813158069854226),(276,11289920815357093109778),(278,12081062034),(279,16241819827),(293,1139547061408858332),(310,284754622150102193025654661134),(336,38690090848697360352739384),(353,12027736546106740891654),(354,14794739153262386675778),(359,2332724719933924086383570313297926),(362,4722929494952654995550),(363,12027664488512367419398),(364,15906201738),(365,12027736550504451858438),(371,1562782060006162458),(374,70126220951341723301773511),(376,8486466158039661658246),(378,9150666051479267909830),(396,12175256455500821782538),(397,12175328513094859710474),(398,12175328519691929477130),(402,9298280541962477576307),(409,1139544862318100653),(410,8634058125027579117706),(423,121510733349021),(424,8966104026902922125513),(428,3039575),(431,1835103),(449,9298240006267967611082),(456,12470404365078758055954),(457,2312442308819152052944432278290450),(458,12470512453668838203410),(472,1089992070801309898),(473,9335169527061300388040),(484,1053963273782313166),(492,1139531665762648237),(505,9298280542513306992820),(507,1121523315976560841),(520,9187573055923731357912),(523,1612413468148555814),(528,136903762043084),(530,1094495670428213395),(538,136904768422005),(549,1139544862049927341),(564,106390195037559124419411993),(566,576514084926357536),(571,194620672491619),(572,194621209395299),(573,1288077325875019802),(575,15705358563),(576,16242229475),(577,16242262243),(583,20771641895413477735266988153133924386),(586,104575551798932480008347677),(594,74962367014719950362837190),(601,20106703344301110340738612848971055138),(605,20771641885508748347590385332159676450),(606,1139544861915447469),(607,13282196226605859799080),(618,9150670557827942449320),(622,116009685147786),(638,986399382491603098),(640,136345952133174),(643,2515288693821595292415957181939761),(644,13429788193594314162220),(650,1062960574143217718),(653,1085495068109177005),(689,10551960978765553811481),(690,1085496717980852429),(693,13724936101522781667380),(694,13724936103172250435636),(699,1139547061408727245),(701,1094503917571096746),(709,1135044011537137865),(737,28992077918),(744,14610402338907670577248),(745,14351864145614343323654),(746,2941243),(747,14499438098204019736582),(748,14647012050793696149510),(749,126033542186047456325828627),(750,14942159955973048975366),(751,15089733908562725388294),(752,15089887040847405711394),(753,3449143),(754,3481969),(755,3514655),(756,3547451),(757,3121523),(759,3252489),(761,3350797),(762,3481873),(763,3514641),(764,3547409),(765,14315123789751604543522),(766,14499591230488700059682),(768,3449113),(769,3416349),(770,3514653),(771,3547421),(772,3383583),(776,576512431497625614),(777,19261292638),(778,14647165183078376472610),(779,14794739135668052885538),(780,3187043),(781,136904768684193),(782,3252579),(783,990912328437547147),(785,1950091627960025114),(787,114852675792889122835365948),(788,3350827),(789,3383599),(792,20335034462),(794,38689795660229544629288974),(797,282280554095039643588122443794),(799,3383607),(801,1364621477110136854),(804,3547447),(806,11548112178695171801122),(809,3383611),(810,2580783),(814,38689574254288856049926223),(818,80273610948675),(819,3252597),(820,2028466291749516060052333485178886),(821,14647165200672710262850),(822,3318099),(823,75264118786712700272099528),(824,15052993570294320398402),(825,14942313105852063088706),(828,1121528813870399704),(831,8377170021388453065394537611518026),(832,2941263),(833,1089992070801334486),(834,3514703),(836,3514715),(838,80273610948709),(840,2842967),(841,4722789854223926706202),(842,3514711),(844,3383643),(845,2842911),(847,1396163716999209010),(850,1035908187906162790),(852,874060931337319454066797805660),(853,130306826453197),(854,76171514204273412018995400),(855,1089951383434608754),(857,1080944184179867760),(858,1116972981198831736),(861,1616862642554372200),(862,13614273655877214765116),(863,4722789871818260496410),(864,8855450578560132645025),(868,13318999627365622546498),(870,1008919579853389968),(871,2973999),(873,2974043),(874,2974031),(878,114852675792881974466011165),(880,3210003717241516040217),(882,14020628948305098670140),(883,24764219486),(884,1139544311153000629),(885,133605763907630),(887,28411823044005510519136270),(888,3039535),(889,3039595),(891,968387732626915470),(893,563003285842886688),(896,576509136654090295),(898,3449209),(899,9335174031209609765079),(900,896342341883292443312474710090),(901,1062978719844090062),(902,1121530462130823314),(904,1139544312226742453),(905,355822855415611409),(908,1950089428668301334),(909,10551960996359283408910),(910,25569525854),(911,127558852821160),(912,355822855616938001),(913,1810632),(914,11585118278274758623261),(915,4722888963654916227154),(919,15089733922307694616582),(936,80273610948632),(953,123709890822301),(968,127006881923177),(969,1974479),(971,80273610948662),(973,80273610948666),(974,8117414157133615824923),(976,927821796849270862),(978,963869287847886934),(981,98416425255046),(982,810746350761476242),(983,132506990731433),(985,1562800749489078286),(987,4722929494952654913584),(989,98967590600758),(991,14832722120),(993,1135006073687965820),(995,9335174030111305834542),(997,5838913559),(999,129206375235754),(1000,1139544860908757171),(1001,136904298930383),(1002,120960977551507),(1003,28413003779752411122573326),(1004,103915124400182),(1005,139102986313901),(1006,76171292834334579537576138),(1007,15638143180),(1097,1094495120471548102),(1098,1008885488952279089),(1099,13429788191944845393964),(1100,5801442614438789485697740874850318),(1101,1504255607157899334),(1102,1777868),(1103,113813011112078),(1104,1360113478899417105),(1105,3383655),(1106,1400645875545718798),(1107,2941231),(1108,120410080870554),(1109,1288079525166710806),(1110,133605831098514),(1111,123151745507355),(1112,1094503917638443206),(1113,73450914551754191149842636),(1114,4722911475605470642232),(1115,126458467762203),(1116,1288079523354746894),(1117,1589822347655954446),(1118,27717009502),(1119,9298276039463637147858),(1120,1950141655537868850),(1121,576514084926324768),(1122,3481959),(1123,1914086473058533414),(1124,11326598117525976858630),(1125,38690090862213657397018712),(1126,963836847221055574),(1127,1058466873409683663),(1128,1094498968963571890),(1129,1777867),(1130,1139544861982859464),(1131,13893206161),(1132,1695889),(1133,3547423),(1134,1950110317845626894),(1135,3023121),(1136,11142297321521979711530),(1137,1008872843427651671),(1138,28723642462),(1139,2482463),(1140,10551960998558575099918),(1141,119310904770702),(1144,11142315338119512449038),(1145,138555110105273),(1146,14020088512500382261301),(1147,14430052502),(1148,1364642366287462414),(1149,1288082823433101326),(1150,12416606354),(1151,9335043381186522202252),(1152,1013430877135569050),(1153,1139547611231568050),(1154,3514721),(1155,3481935),(1156,98967590600750),(1157,2744623),(1158,10589007612394208985120),(1159,707150362641645626),(1161,3416379),(1162,2580767),(1163,3121499),(1164,1008886590141939808),(1165,1121530463137759433),(1166,2028448957264014187371642338213922),(1167,123709890977999),(1168,1139534415280070816),(1169,28186771550),(1170,139103322218696),(1171,1139531116141191322),(1172,1139534415481012378),(1173,3481903),(1174,1396217593001721878),(1175,14362984543),(1176,1414228693312036890),(1177,1292563883072208918),(1178,3449175),(1179,2596457948433337581042625440620570),(1180,1139531116342476954),(1181,1292563883072307222),(1182,123709555318944),(1183,4722789847626051534862),(1184,3547439),(1185,139103053766856),(1186,3416445),(1187,14315123807345938333762),(1188,1139547611231617208),(1189,2580791),(1190,18136064257745605194104854),(1191,1139547611231699122),(1192,1094504467595583658),(1193,1058469622188753101),(1194,2892111),(1195,3416411),(1196,36572035410388215885144078),(1197,139104395993309),(1198,1139547611231748312),(1199,2744607),(1200,1292584775404011534),(1201,9187528005075795230806),(1202,136354475286653),(1203,136355549806721),(1204,136354475286582),(1205,138554572283928),(1206,316946806196426611263493832736),(1207,13825204270),(1208,14631485535),(1209,127008761233447),(1210,136353267253343),(1215,1117019166458519654),(1216,28411527860064937077555214),(1217,126454307012635),(1218,576512431497592846),(1219,13651113095330338922551),(1220,129206173802669),(1221,138554573168812),(1222,94905289007684416478355482),(1223,16644513965),(1224,3449203),(1225,3039547),(1226,3383667),(1227,132506721845357),(1228,8634062630277010899082),(1229,1035947767102824487),(1230,287236849347453308771902996502),(1231,16926990841658739207225358),(1232,1400645325454360590),(1233,1117016417008984224),(1234,2028404384168011861222355525255174),(1235,2170465435547780508135207559380998),(1236,13873000952519625441336),(1237,13872496542762679066649),(1238,3416435),(1239,316950433453550335714759475250),(1240,1670866251771428886),(1241,35063091961344752762634262),(1242,11142315338119445266446),(1243,1008872843427389495),(1244,13651153631026661179442),(1245,1040449725315375251),(1246,136347495784491),(1247,11544125583),(1248,16174932172),(1249,11179244855064420237338),(1250,11142297321521912561678),(1251,13208332681418425950255),(1252,3121467),(1253,1058466322848465038),(1254,1400683263504826418),(1255,129207784038539),(1256,113643491664804369251631160),(1257,1139543212648317098),(1260,139104060407925),(1261,927808048926761015),(1262,139102985822269),(1263,1139539913106604205),(1264,963836846482595895),(1267,13651108582383788974135),(1268,1139531116342493384),(1269,12507342870528068485154),(1270,8929264583050610270415),(1273,3481963),(1274,2974011),(1275,11585073225236054728730),(1276,13355929156954310008879),(1277,3416427),(1278,2974007),(1279,32644945174212514352021530),(1280,139102986403949),(1281,1950091627960090666),(1282,1044962122311188519),(1283,1058466323049865370),(1284,114852675792884724251983932),(1285,1094495120404332698),(1286,13577380167729594327088),(1287,3449191),(1288,1040449725315760270),(1289,1013430326440575130),(1290,123709890977992),(1291,136905573728345),(1292,14430077078),(1293,118211594494102),(1294,120410617782426),(1295,118211124707478),(1296,123709622509772),(1297,968389382498336903),(1298,136904298930380),(1299,14564294855),(1301,1121523865061097589),(1302,9187577558973267247304),(1303,136905573728361),(1304,123709823721632),(1305,8486475169637231820883),(1306,1094498419207758029),(1307,1663176),(1308,132506990739601),(1309,3023201),(1310,1094495120471548054),(1313,1139544861244612796),(1314,1121530462063894697),(1315,136905573990569),(1316,9664118799),(1317,1288077323928805393),(1318,28455207006),(1319,4722911482202540408888),(1320,38690238458685344117882936),(1321,4722803383716721393696),(1322,10551947485560401297437),(1323,8523413694331284406439),(1324,9298280542513911357656),(1325,15503794342),(1326,1099011915513651410),(1327,1292566082363932698),(1328,3468343710912035897361),(1329,1121520016703504534),(1330,8634067138824709456076),(1331,28411823044005510519111694),(1332,1135037413930541228),(1334,132506990739625),(1335,13356005721448725102666),(1336,10552186180188875522070),(1338,104576031423286146071388189),(1339,23287824478),(1340,28412671679812289194835982),(1341,10551960980964577091606),(1342,85771570913304),(1343,1040449725517127830),(1344,12765709902292852490266),(1345,70126220951342823417364665),(1349,38689205292378636128141344),(1350,972895730300936330),(1351,12765570287955624935483),(1352,1040450275608510671),(1353,4722789871266356789270),(1354,27918336094),(1358,4722929496601989464156),(1359,15200693646216236204092),(1361,576512431497625622),(1363,1855553422805008488),(1365,12013723782),(1367,1099011913835274374),(1369,4722789864667475001361),(1370,4722789853673566847002),(1371,4722789852024635015190),(1372,38690090763120168722120729),(1373,38690238400127003955519517),(1374,576514084926357592),(1376,136904768684201),(1378,118761685926034),(1379,10470252679),(1380,24361566302),(1382,1950088878576943126),(1383,8486475169637500305608),(1384,118211594469465),(1385,1941704),(1386,75264635363109005894017224),(1387,10551960991959693344785),(1388,132507057873096),(1390,13208413754460270772294),(1391,1121523315976634537),(1392,139104127639752),(1395,1121530463808970968),(1396,1414180314733232170),(1397,1139547611231781084),(1398,136905372803276),(1399,1013398437247467658),(1400,9298280542513911234764),(1403,129758143275051),(1405,12685041810),(1406,1117010361103884343),(1407,8296213658008971232580548394336266),(1408,12987016787982040104992),(1409,10551947470165225160721),(1410,282281160218219458583758716934),(1411,1504253957890457617),(1412,134156727500883),(1413,127000640020519),(1414,930969599633468180381940777009),(1417,3468343710911633235985),(1418,213862662848611),(1419,120960977158227),(1420,2596457949339552330425275408416794),(1421,8670987648019868516461),(1424,123709823844509),(1427,118761685827607),(1430,36573474423086639166398478),(1433,12766097270135124099163),(1434,1121523315976626377),(1435,20771479616325677961960456857401491490),(1438,2068998919981883390543564107759622),(1439,111838699131638170830815314),(1443,118761684885527),(1444,12765709900643585114141),(1445,968389378673074311),(1449,139104060407965),(1452,139103053611165),(1453,1810649),(1456,13466573562360965169186),(1457,940873120095347694268727517276),(1458,1089990971088363718),(1459,1085494518957662409),(1460,8929264583050610270409),(1465,132506990485680),(1466,1094504467595583690),(1468,8296332500252447499213750187253778),(1471,1058466873409224843),(1472,1058466873409249419),(1474,134156727894099),(1475,1085496717980950733),(1478,136354476007623),(1481,1085470876638642321),(1483,11275657367),(1484,1040450275608510665),(1487,127008761258150),(1488,73450951463264434129682638),(1489,1040450275608019079),(1490,136354476007629),(1491,118761685926089),(1492,38689205319407377899012118),(1493,14430126281),(1494,5132051339918259620950751416254652),(1496,8929282601297611768013),(1497,13577380167729594302541),(1498,1089990971088363721),(1499,111833755868118619438080050),(1500,120960977158219)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209313,get4 s2209313 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209313 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5c2a982430ab1 0x72e0e589a491db 0xe5c476822d0ab1 0x23be50e82c891db) (w 0x127c25481a7031d 0x25de32a82829223 0x25e640181b910bd 0x9fa477ca1b11dd)) (q (w 0x25ee0f886558caa 0x13aa4bec9c303e1 0x129a16cc4f305b2 0x8843cd49c3860e) (w 0x275e17284a893ab 0x22a24f1c2cb0935 0xb224f2c35b05fa 0xb9448849ef85c2))) (q (q (w 0x60c0bd89a493e3 0x28fe1a584429453 0x151a520c5bd0b76 0x264c2a54a6b88ea) (w 0x2a16100873294e7 0x13ba543c2210a95 0x1af42984a8989ea 0x16742cc84ab0ab6)) (q (w 0x2a5e4d6854a8d7b 0x95a54cc94103dd 0x287c5084a9b8442 0x12144d24a1f85ca) (w 0xb942534aa1857a 0xc1c18083ca954b 0x2ab60c084769553 0x13c2159c2b30b31)))) (q (q (q (w 0x2ac6191840f0696 0x12a232ac65503e9 0x14c255fc0270052 0xb841e54ac38956) (w 0x2b6e0c0885c9597 0x2b8e10b828b04fd 0x24824e1c2df1385 0xc0c56c4ae58fa6)) (q (w 0xd7c3e9847095b3 0x16402d89a495e7 0x3c4059811a80b3 0x23f43ef859680b7) (w 0x154c058870d01e3 0x16ea3efc56f0aaa 0x2c43ef851115f6 0x1f7e2b785550aa6))) (q (q (w 0x15542a980b101e1 0x13b41a184f281e3 0x2be619381c295eb 0x8b40b9834709d6) (w 0x154c05880f115ea 0x1bc39b40f18aaa 0x25bc0114b0f8102 0x25b62e7896c92df)) (q (w 0x1faa588c0811309 0x34c1dc4adb95b6 0x284e1918a12963b 0x2c7e3fe80eb0ef5) (w 0x2c8e40580eb0f11 0x1c32592c50f09d9 0x15542a980b101e2 0x1c360698a6681e3))))) (q (q (q (q (w 0x170a594c5cf0a5d 0x2c3574a039406 0x2c3cd4b2b801e 0xe8a3cdc011001e) (w 0x23cc2aa4405880a 0x15041a3852091e7 0x2cbe23e84a88a43 0x16e2598c47d0941)) (q (w 0x143c26a444b8896 0x215c1f2875e89ab 0x2cee28585409673 0x17845a0c6b902e9) (w 0x10ec1a481269687 0x9c4139800a968b 0x2d3e1a18a20969b 0x2d46238893d0889))) (q (q (w 0x1f925aac56f0b75 0x11d43f74b5785a2 0xc54185866896bb 0x2d7e1a5851e8cd3) (w 0x1112584c55b1611 0x2d7c2de4b6b858e 0xddc1644b5f8b76 0x250c2214b6d86e2)) (q (w 0x2dbe5ac8345124a 0x2dc617d80170069 0x127a5bbc4ad0a61 0xad2267c4cf05fa) (w 0x16fa5bdc1a50346 0x13042a04b6f96de 0x2e0e028810896fb 0x2b025c4c9910a99)))) (q (q (q (w 0x142c2dd4b8b899a 0x2e461388598971f 0x6e454a89fb09c1 0x2e6e1398596972b) (w 0xb225cec31307fd 0x241774baf86f2 0xb525ddc3a316ca 0x11f407842d58b8e)) (q (w 0x2efe21985b8977b 0x22c25e0c1b909c1 0x1c7a5e1c30705fe 0x70a5e2c16f09ae) (w 0x341164bc780a6 0x2f2e0d1871e9793 0x1f7a5e6c0b10459 0x1c4884bcf88fa))) (q (q (w 0x2f4e37f856a97a3 0x22425eac4c70591 0x25964b288670b9a 0x231e23a88c71499) (w 0x2f5e40783db0ead 0x2192471c3d511c5 0x238e471876d07ae 0x238c42388cd1075)) (q (w 0x238e1898884919b 0x2f663ad83d71049 0x2c3a2f5c5eb0b55 0x14825edc36906f6) (w 0x153256cc59d15b2 0xd661c4815106b2 0x158a5eec4cd0a41 0x4400945638282)))))) (q (q (q (q (q (w 0x9cc1388b4d001e 0xf14180859c97bf 0x124e24981f297c3 0x2f8e107820b0f75) (w 0x1fe45f2c5110b7d 0x6e420a84290fe2 0x24ac35381f108c6 0xf3c09c860f0c12)) (q (w 0x1f9a214c14501d6 0x118e1af845907d2 0x1fc45f3c1af09dd 0x24ac50681f117d3) (w 0x1fe430785c70bca 0x1fcc2df814714e2 0xcfc1a387310186 0xdc43aa8b0f06de))) (q (q (w 0x118c3e287d3144a 0xc0c1f74a0d96b6 0x7dc15487e7141a 0x2fae0758774941b) (w 0x20452483610fc9 0x1e743ba4bed8f8a 0x236c5f684290272 0x1fe42e484670d62)) (q (w 0xd1c3f581490b7e 0x10841f487550692 0xf3c2318b5b141a 0x1f1415482b103ee) (w 0x6e428a44298fc2 0x1bb44a081f1035e 0xd1c3f585cf0a6e 0x1f145f6893d067e)))) (q (q (q (w 0xc1429f87f30592 0x12ac3f082b103ee 0x10a615684290b3a 0x3ac231c1250ee9) (w 0x1054231451581ce 0x119402b80e701d6 0x179c482808d0272 0x118e47280578bee)) (q (w 0x14fe2e58a490e62 0x1e76104820d0f75 0x2f8c3f981f70a7d 0x10c4480453f8f3a) (w 0x3ac3f48775141b 0x2fbe09c88e901ce 0xac429f87eb0c26 0x1fcc2e587e10552))) (q (q (w 0x292421487f717c6 0x51c3aa453f8f3a 0x1e74398853f17c7 0x116c08687e48a7f) (w 0x2db4109479d86be 0x5cc0b88bf181ca 0x1f9a5f9c79d0a7e 0x2fd605d80c311ee)) (q (w 0xd9c5fbc0810fc9 0x236c5fa8a710276 0x1d540a484690d62 0x1e743fb87c50592) (w 0x2fcc4b487eb082a 0x1f9a234c3450852 0xc245f447cb8f96 0x7c41a984f50372))))) (q (q (q (q (w 0x179449589070a6a 0x8443f985cb149a 0x10a43fb87e103ee 0x29c63e280810f3a) (w 0x1fa41a48b7f00d1 0x184407381010a2a 0x2fbc3f540698f3a 0x7c431985e700ae)) (q (w 0x2f8c03487f10372 0x14f42df87f90b8a 0x20453887310426 0x1f843e282a903ee) (w 0x5cc0b884290fee 0x11a4158879d0a7e 0x1fac4b4846280af 0x1cc41098be306d2))) (q (q (w 0x10a43f082a903ee 0x1e7429f817302e2 0x236402b87e50562 0x235a034c0570fca) (w 0x1a4214ca4917da 0x2dba02bc0570fca 0x2852034c30315a6 0x2bc202446387ce)) (q (w 0x65e0cb8b70880b 0x1eb2234c455151d 0x171431345158022 0x18462e38a088a7f) (w 0x542313c4591639 0x114c53a415188a2 0x1eb622a8b488f3b 0x2ed246bc45b15ad)))) (q (q (q (w 0x11544744a098606 0x1c6e22c871a91d3 0x2a824b6c44d12d9 0x173c2324a7182c2) (w 0x2a3e1f58be094eb 0x24da1c9c2bb0725 0x5bc26a49378b8e 0x2a860b78bdc89ab)) (q (w 0x2942465c5cb1195 0x173c55e4a518b8a 0x298622d8a60957b 0x2cda56bc4591659) (w 0x121c25d4b1d8912 0x123e244848e8977 0x28a2136c45504d9 0x121c2594a2982b6))) (q (q (w 0x1f5e22c87d68967 0x1aa257fc45915fd 0x171c35e46a98b8e 0x36400480da8d7b) (w 0x36e2e38bb281b3 0x29d2596c44d06a5 0x172c5b14a75889a 0x2af62268abc966f)) (q (w 0x2c4a32ec4530cb9 0x15f42aa4b1388b6 0x2d2e0128b4a9693 0x1f845b1c0c10ead) (w 0x2dfe20a840c96e3 0xbb6458847d05d9 0x27925d9c475092d 0x7740e24bb58652))))))) (q (q (q (q (q (q (w 0x12620e2c4e900a6 0x1ae423c4bdd85a2 0x1a06340835497c3 0x2f8e2508b9f09ad) (w 0x2f1e2768bc709d5 0x2dd402981d70385 0x2c542704be992a2 0xa4429f4b158bf6)) (q (w 0x13b457a852297db 0x3c00886b497df 0xcb417846b58016 0x54441d432d800e) (w 0x21225f9c8631096 0x35a5fac8450aba 0x1b4c2724bf9814e 0x2fee1c485468da7))) (q (q (w 0x23a5fec43b1441 0x440b448df91be 0x1625ffc00b001e 0x47408d80b3016a) (w 0x4761cb802c80b3 0x1672600c3db02a1 0x13b2601c3050606 0x2dfa0f0cbef03c2)) (q (w 0x1c7429f4b7f8702 0x2c242d64c058b8a 0x1a243878b0987fa 0xfca603c8e5117a) (w 0x962604c2730992 0x17ac2a44c0b8442 0x30361388bfe8bd7 0x1d7a5cdc5971736)))) (q (q (q (w 0x303e1af891f08aa 0x303c608c45b0eb5 0x304e2798766981f 0x2c00780110ea1) (w 0xe045398284982b 0x29ce207840901ce 0x44007800b0025 0x440058164982f)) (q (w 0x3c00587a09833 0x6043f24c1b8022 0x16cc2a04c1d905a 0x1a42ce4c1f8b2e) (w 0x308e28b8b6e9843 0x30842658c258592 0x309e075877e9843 0x1522614c13911d2))) (q (q (w 0x88423a8bc10de6 0x30ae260871e8de7 0x1bc62a486f103dd 0x125c2a484ab0869) (w 0x11d40c088c51322 0x9fc35286590cae 0x242411081b91856 0x1e6c14389d3182e)) (q (w 0x14544a78b2b02ca 0x44007800b17fe 0x1eec6108299053a 0x10d66108299053a) (w 0x1524616c9910c19 0x30c60758786985f 0x244c13f82810372 0x165a619cc290c16))))) (q (q (q (q (w 0xc4c4254c358ade 0xdcc1644c379052 0x309e0808c269873 0x10d410784cd183d) (w 0xab42a044359842 0x2f044fe8256983f 0x1f1c21a49fd8302 0x88423a89fc8f8f)) (q (w 0x1c7c352879b13fb 0x253c35785390f8e 0x1454008800b182e 0x14643dd8bff001e) (w 0x9c412f84f50a16 0x1b22357c43504e6 0x67425f833b0752 0x13942a6854905ee))) (q (q (w 0x27f40f784970936 0x231449584750372 0x19044d6864513e6 0x1b260c0822104ae) (w 0x1e6c36489d317bd 0x1994352894f1656 0x14940b381650d1a 0x2ffc3dd825f0afe)) (q (w 0x2c21a827104e6 0x3c21a827304e2 0x4421a827104e6 0x30ac21a827304e2) (w 0x10d4138827317fe 0x10d413982711212 0x15042c8833282cf 0x59c14e820b086a)))) (q (q (q (w 0x3043ae41678d5e 0x6e43f8433381a6 0xf9452944358fc2 0xd7c40187570b9a) (w 0x4400589188ccb 0x3b43bb468d801e 0x1d5c06187fe8d5f 0xcce19987ca8f37)) (q (w 0x1cf23e3c0c10ec9 0x26023e5c1470292 0x201c060806f0302 0xd4a484c7570e66) (w 0x138a48cc1f11216 0x170a4fec4f50612 0xe5c4774a999532 0xc0418388929657))) (q (q (w 0xbf4181889297bf 0x28745ef82c8982f 0x20445d4bdf872e 0x116c53c48bb94ea) (w 0x30862e38a4c94f3 0x72a61dc0d304b5 0xf60f981ef007a 0x95c0e5c25f0569)) (q (w 0x248c09c85e3027e 0x158a61ec28704f6 0x87c12e4c3f81d6 0x5b2621c0931883) (w 0x311624581950476 0x20a2560c4c91581 0x1942204c478102 0x2fca624c123023e)))))) (q (q (q (q (q (w 0xe245434bf38d2a 0x16242488a9a950f 0x22f42e187030c92 0x285e2ad8a168923) (w 0xd4c168831310e9 0x60443a4c4b86aa 0x31360f988f10fe2 0xf1a627c4f71781)) (q (w 0xb441aa4c518152 0x1ede2e387b698a7 0x4e2173c2e707fd 0x209262ac10100de) (w 0x169c2c44c578652 0x3166466858c8b4f 0x119a259c4270965 0x15a45a14c5b87c2))) (q (q (w 0x98c2f04b438aba 0x2e7c1644c5d84ce 0x21145fa898698bf 0x318e080839098c3) (w 0x13824d5c9ab0eb9 0x27ac1c84c6593e6 0x319e07e85d293d7 0x3082634c4c10b2d)) (q (w 0x170a635c4f718ca 0x40454046238c46 0x31b618483291072 0x13ba4cbc4ab132d) (w 0xca44b84c6f8642 0xccc6054c71925e 0x25c4080869298e7 0x5dc12e4c759072)))) (q (q (q (w 0xccc12d4c778176 0xe042ad8b1898f3 0x25144ab8b089633 0x10c40ab89009613) (w 0x39c075877d18f7 0xa0c48a813c98fb 0x40463e883898ff 0x2e462b88b9098fb)) (q (w 0x2ea2640c0cf0ba5 0x172422781010836 0x26a62ad89a89907 0x2ada642c69b0f39) (w 0x2f941644c8784f2 0x322e0ce85889913 0x11c2646c41d0929 0xea42b64c8f80d2))) (q (q (w 0x26b40738bb68adb 0x2ede63a8a950d26 0x32461af842f12e1 0x1622649c1031569) (w 0x2ddc25684f513b2 0x32562b785bc96ef 0x235a64bc61311ad 0xa743d24c9991b6)) (q (w 0x2b6428d859c9937 0x20fc421896316fa 0x327607288428a37 0x254407884f50dc9) (w 0x126c17b84be8dcb 0x310c34944bf892e 0x310e2e18649043e 0x1c7a372c47d0dc9))))) (q (q (q (q (w 0x14ee23e8be90a76 0x32406782671349 0x328647d875c993f 0x7444d24ca38bce) (w 0x7d42d7817f02f2 0x103c035841503e2 0x40407e883913ca 0x2b8c141821f01ce)) (q (w 0x1e8c41e881504fe 0x125c2b384b2994b 0x6042d585af11ea 0x13cc41f84f508e6) (w 0x6bc0d8857b09de 0x1e8c40a8c6d194a 0x20465044b38b92 0x1f9c25988f5904a))) (q (q (w 0x1a242f388470f9a 0x170c2f4894111ca 0x248c50788bd0e1e 0x212441d85c906be) (w 0x11cc56e88428967 0xd6c16c836d0596 0x1ac0378739065a 0x1f9c41f818103ea)) (q (w 0x27941cf432d8f9a 0x344e7804f115a 0x329e23e857b05b2 0x9dc12e8c9f04ad) (w 0x20fc1968181036e 0x20f440a8c6d194e 0xa3c3e687e70f46 0xcb63ff88490516)))) (q (q (q (w 0x327e133817904ad 0x1f9c259832d11e9 0x1a242f388470f9a 0x170c324894111ca) (w 0x17241af8923141e 0xcb63ff88491076 0x97c15a82971691 0x4bc39c825b02a6)) (q (w 0x7bc0fa81f700de 0x12ce41f847f0302 0x138c27b87931085 0x6e44248ca50612) (w 0x7445e04ca59082 0x174c35c85fb02ea 0x7d40bf81790e5e 0x3294412808111e2))) (q (q (w 0x8543be84b3091a 0x9fc07c80eb01fa 0x1e8c41e88150506 0x21040dc8ae30a86) (w 0x328c47244b39092 0x169a654c5c91947 0x11cc2fd8bc1033a 0x85410f88f30ba6)) (q (w 0x7dc15a825f04ae 0xa3c14381b903de 0x3e410f8ab48b4f 0x169e0bc85a69957) (w 0x174c39c85fb02a6 0x32a403a807b00de 0xa44147877d1956 0x21040dc8ae30966)))))))) (q (q (q (q (q (q (q (w 0x1e8c41e8815065a 0x250442387cd0fce 0x1c0c2e185e90c92 0x2a544fd88bd0e1e) (w 0xd7c424883b0b92 0x4bc12e432d8ffe 0x5e453844b383ea 0x3f414784b302fe)) (q (w 0x2b8c6558ab504fe 0x170c2f486491282 0x301420a8bb69953 0x3240678a70976f) (w 0x604248825d04ce 0x124611085c30c92 0x31742f081791535 0xa2c24884770d72))) (q (q (w 0x1e8c41e84d9176e 0x6c40db85c30c92 0x2102248c2211952 0x88465484910372) (w 0xcb44228bf518c2 0x1f9c42389231322 0x17241af87ff0f9a 0x2792196c8491076)) (q (w 0x1ac040882518da 0x2ede080883901ce 0x32b64248ca99942 0x17ec23c819d092d) (w 0x1ec2ef85d30d72 0x6040f781f500ea 0x1ffc6368ca6995f 0x32c612a813c994f)))) (q (q (q (w 0x20940408cb383ea 0xa3c657883f194e 0x13646568ab50506 0x1f343d1883d102a) (w 0x1a242f38cab0a86 0x248c507894111ca 0x17242e185e915c6 0x32b63ff88490fce)) (q (w 0x21242e48ca511e9 0x17ec0cd8c7891eb 0x7d403a807b0ba6 0x1e8c41e881503de) (w 0x32c455a4ca58fce 0x17ec2e980fd00ea 0xa3c652817f02f2 0x27ec5718cad11ea))) (q (q (w 0x250432485e90e1e 0x22f454a8cab0bce 0x20f440a88e50b86 0x1ffc3e687e70f46) (w 0x319a47ac8490b92 0xd7c6514c6781f2 0xb5a651c83b0b92 0x11e424b849b096e)) (q (w 0xa0435b8675016e 0x2045db85dd0bae 0x6046218ca300f6 0x20f440a86e5107e) (w 0x6bc2a187e70f46 0x6e442081b1036e 0x170c2f488e50d12 0x248c50788bd0e1e))))) (q (q (q (q (w 0x12de41d85c906be 0xf4239819f092d 0x31b4064883f09e6 0x209412e8257194e) (w 0x7a403d808103da 0x12dc14582771942 0x1a244a08649141e 0x23942e189230bce)) (q (w 0x1f9c3d1883d102a 0x21040d788490b92 0xd7c41d88f50372 0x17ea25bc7cd0ffe) (w 0xa3c0bf817918ce 0x2ad413f8ae30966 0x170c2f486491282 0x179c65489f68dcb))) (q (q (w 0x170c2f488e50d12 0x88437281b91082 0x205441e87a30b92 0xd8429184ee91eb) (w 0x97c15a82110412 0x1ce454d8c6d02a6 0x20403781ed104a 0xa1c148877d1942)) (q (w 0x6bc0dc884111ea 0x179c34486490dca 0x211411088e50b86 0x20ec2e4832d096e) (w 0x1e8c41e881506be 0x1ffc42487cd0fce 0x2e7c5e2898a865b 0x5dc23e836916ea)))) (q (q (q (w 0x1f9c4e281f5107e 0x31c432c892b0f9a 0x17144898a95125e 0xd861968849108e) (w 0x1bc25bc36b0e71 0x24bc3e6836111eb 0x211c2e28913152a 0x210a1b0c32d1092)) (q (w 0x32725dbc4f706d2 0x27fc2d58b4303f6 0x7c40fa8179176e 0x17143d1883d138a) (w 0x194c38786591256 0xd8442088f50506 0xa0c4898a95125e 0xcb463e87cd0fce))) (q (q (w 0x212442385c50ffe 0x2d1429d852286c3 0x9340b8817317d2 0x23cc2aa8b49056a) (w 0x1364657883f08fa 0x1f343d1883d102a 0xa2c14782870a86 0xd84148877d02ae)) (q (w 0x170c4a087e71956 0x2ad410a8923141e 0x31f442488470b8a 0x2da126c7ff065a) (w 0x32cc03a807b0b4e 0x1c0c4fd824d1082 0x2ad42f389410c92 0x23942e188bd152a)))))) (q (q (q (q (q (w 0x1f9c3d1883d102a 0x211c2e28c7d0f9a 0x1df40ab828b051e 0x1ffc42483610522) (w 0x434497424d865a 0x936196824d06c3 0x2dc0f981fd0e71 0x4f4067825516da)) (q (w 0x6dc3d1883d102a 0x250447285e70362 0x14ee2e286930b86 0x7b405b826718f1) (w 0x2054349853b00f6 0x31f43f387a3107a 0x170c32481b1036e 0x324640453b8b8a))) (q (q (w 0x4f40f6825c8b4f 0x9dc64f85fb0b4e 0x179c324853b0516 0x20f440a88e50b86) (w 0x171463e87e70f46 0x125a29dc1b1036e 0xda442184ad0d76 0x20fc23984f50302)) (q (w 0x31c42bd84f309de 0x6e4420853b125e 0x211c2e2824d035e 0xcb442487cd0fce) (w 0x171c64e424d8ffe 0x1aee4898a950a77 0x170c2f389411965 0xccc09e48f391ca)))) (q (q (q (w 0x23ca4e2c5e711eb 0x2892479c7e70a76 0x12dc41249ff86e2 0x2ede040806f168b) (w 0x31f435d828511e6 0x23ce2168a248d77 0x2f160f882011939 0x2fa60ab843115e5)) (q (w 0x1df45e2829112ed 0xdac39c8be900de 0x31f435d892f12e2 0x2f1623c84968d77) (w 0x2da4e2c9c511c9 0x6c40db817f02f2 0x31f429d89c498db 0x14ee3ff8849065a))) (q (q (w 0x7cc12f83330c85 0xda442182010d7a 0x13d41488181144a 0x1ce43be883f06ba) (w 0xdac5f4857b09de 0x14ec497897118e2 0x6bc0dc8841176e 0x1f343f3824d0d76)) (q (w 0x9363ff832d1092 0x20542e283610dc9 0x88442487a3107a 0x97c639453b908a) (w 0x7d40fb81810a36 0x195c49585e303e2 0xa145ed87e70cb2 0x1f9c110884318fa))))) (q (q (q (q (w 0x1bc100897a8a37 0xdac3be87390522 0x1b94497897117d2 0x14ec423851b0b8e) (w 0x21243d1883d102a 0x146e3f388450442 0x248c248899118c1 0x2fd442485c5108a)) (q (w 0x1df421883b08923 0x13d423985eb0522 0x25c463884ef09e6 0x21242e28bf50922) (w 0x1a4a248c8450442 0x9ec47a453b98fa 0x88447285e70a76 0x20fa29dc7e7108a))) (q (q (w 0xccc12e81810cf2 0x190e3f382210f9a 0x11cc3218af51449 0x178c14085a10a92) (w 0x182c3068913135a 0x171c4218c7d11ea 0x211411088490a76 0x6bc2488847176e)) (q (w 0x146c0dc88410fce 0x804298453b8f9a 0x16542f284ab12c6 0x12344fb855b0cb2) (w 0x11cc24082910bd6 0x13cc3be873909ea 0xdac2778a2518fa 0x25c46388bb117d2)))) (q (q (q (w 0x211c29d85c1125e 0x6bc0dc88410922 0x93442282210a36 0x1f343f387ff065a) (w 0xf84230424d9092 0xf864f0825a865b 0x5f2248c1b91405 0x87c05b85df17c2)) (q (w 0x17ec30c847682fb 0x210410a84908a37 0x125c23987df129e 0x6042b785970956) (w 0x14ee3f38923141e 0x15322d0cb3b1085 0x11dc2b6c5490ada 0x1864321c6ff0bd7))) (q (q (w 0x128233cc5fb0bc2 0x1aee23e85551352 0xe442ee81b71925 0x15242a6855f012e) (w 0x157e3368a95135a 0x20e427184371401 0xf82081c1030086 0xf8614181f5025e)) (q (w 0x12b42d0466d8302 0x7cc24c81f70956 0x2cea2d0c0190042 0x7442181f303ee) (w 0x125c24d84ab095a 0x96c62e86b908f2 0x6dc0d8817d0b42 0x20f440a88410cda))))))) (q (q (q (q (q (q (w 0xf820bec1810f46 0x16844d243e18372 0x9740db81b104c6 0x205413f8c9f04ae) (w 0x16860c087a3107a 0x21042d0822102f9 0x25043248a0f07c2 0x170c4918c431226)) (q (w 0x326a2d0c181152a 0x156c4d5466d8532 0x248c38282150aaa 0x25041f0884108fa) (w 0x170c3248a951226 0xf862e685a1107e 0x19241f089e104ad 0x1df21f0c5cd0b86))) (q (q (w 0x296c5ac46bd81d6 0x5d45e084f50b7e 0xa7c08185dd0d6e 0x1aec14188410d7a) (w 0x85410f824f18da 0x150c3d1883d102a 0x1af60bf8177107e 0x13d425585311085)) (q (w 0x11f44a884a113a6 0x21040d781e70a63 0x5dc35e849104fe 0x244c2d0883f07c2) (w 0x248c3828a9513f6 0xf862e688bd0dc6 0x1522424c9e11535 0x1adc0b684770ac2)))) (q (q (q (w 0x23d407c85dc91eb 0x6dc0d8884902fe 0x27dc248827f193e 0x19241f088450442) (w 0x2a542e18913135a 0x1e8c41e88150b42 0x9343e687e70ffe 0x20ec42385cd06be)) (q (w 0x142c5b98c3887c3 0x7ec0fc88430e72 0x83c59d45a183ee 0x212625584ad1086) (w 0x19b43d2850b0e21 0x212625688491086 0x2124421820b1675 0x2092424c4ab095a))) (q (q (w 0x5403f891105be 0x315c16c407f8f9a 0x1fc05b803700f2 0x20540fa81ef0b42) (w 0x1f9c3ff87a3107a 0x9340df82c90f9a 0x144c23f407988fa 0x1e9410a8b55129e)) (q (w 0x9c413982570cda 0x604246853b04be 0x1fe3f385c30c92 0xc241948b2d1049) (w 0x6bc63a84f30a77 0x9fc12e812f1082 0x120411089f70922 0x244c324807f108a))))) (q (q (q (q (w 0x239454a85c30d0a 0x173c3f3848d0302 0x2e6a03fc1671086 0xa7433685a18992) (w 0x2f0427a8b5492c7 0x25ee2b7847312c6 0xa6426389430b79 0x6a447e822d186a)) (q (w 0x27cc4bd85530162 0x15bc10a827f0cb2 0x9345e788410372 0x25ea4d2c7cd0ffe) (w 0x21044d2894f1592 0x59c42185cf179e 0xd7c41d807f107e 0xf843ff87cd049a))) (q (q (w 0x8ec1d489ea934b 0x13cc23985490a9a 0x7fc63a83f50a76 0x310c12e812f03e6) (w 0x1a4c3d1883d1536 0x25044d688e50d0a 0x124442085c30c92 0x244c13f81b1035e)) (q (w 0x14ee11085cf152a 0x144c29b84ab1735 0x15242ad89630b76 0x59c42185cf08e6) (w 0x13d456149639082 0x79c4b184ed0942 0x9fc0d7853b02ee 0x244c4d686e31082)))) (q (q (q (w 0x88454a88bd0922 0x1fc41f89a5108a 0x1f341af87e70ffe 0xf840b388430b9e) (w 0x177203fc83b049a 0x5b41f0c07b00ea 0x73c0d881ee8a77 0x211c2e68c5892c7)) (q (w 0x1b410349a59076 0x12d430a80b70c72 0x96c00c89a5095a 0x6043d1883d102a) (w 0x14ea25ac217108e 0x1e8c41e881504ce 0x7d40f784b504cf 0x211c10b821f04ee))) (q (q (w 0x12d60c089630e0a 0x150c26c88491789 0x2ad409781f48a77 0x14ec42081b90c73) (w 0x95c12e8c5d0d72 0x19245078963096a 0x17342e189231282 0xd7c3d1883d108e)) (q (w 0x1e9225ac1811076 0x12ac61a827104e6 0x1f7c2898473092e 0x154c0b98bcc8a77) (w 0x11fc4d2c51f129e 0x173c4918a0f0a76 0x2d5464a88430696 0x1ffc25a81670ade)))))) (q (q (q (q (q (w 0xa1c41d835f049a 0x1f9c0c0848d00fe 0x250431c44b58f9a 0x2bf454d453b8b86) (w 0x211c2e685c30c92 0x26a62e785368c73 0xf432780bf04dd 0x644d484b10c2e)) (q (w 0x26a611c818103e6 0x26a40fb81e91879 0x258c54d825d0a76 0x179c4a086490dc6) (w 0x173c47285c3117a 0x18e42bf81671086 0x60425a88450442 0x1ffc3d1883d102a))) (q (q (w 0xd7c12687cd0fce 0x100225ac07f1076 0x1e405b8839007e 0x156c1c08589033a) (w 0x205423e85550ab2 0x239434487a3107a 0x7bc10a89230e0a 0x1f9c324825b0032)) (q (w 0x170c4a087cd03ea 0x156c64540798ffe 0x13d401f85bb016e 0x1ada4d4cbc109ca) (w 0x26a44d5c17507c2 0x96c00c80791082 0x9dc0fa81ef04ce 0x205410b821f04f2)))) (q (q (q (w 0x27ec14387a3107a 0x248c3828649152a 0x17342e1894112c6 0x20fc31c8845108e) (w 0xd7c41d807f096a 0x9343ff87e70f9a 0x1e457e825680f3 0x17342e186490fce)) (q (w 0x1e61af883b108e 0x138c5e0803f1609 0x99e0e781d311e2 0x1424478855b1619) (w 0x13d419d803f0b76 0x1b7c0ba8bc109ca 0x2dc2fd85e10c32 0x93c35d884104ce))) (q (q (w 0x85410b821f04ee 0x167c3d1883d102a 0x5fc0bb883f050e 0xb2213bc54302f2) (w 0x2e7c0808839037e 0x14a4284463988fa 0x177c2ad86df0b12 0x13d419d80430b76)) (q (w 0x1b7e2cf8bc109ca 0x3ce07981030ef9 0x99c2ef8b410dbd 0x964097809311e2) (w 0xa1c07987a3102a 0x198407782948207 0x21044f0810281df 0x27ec41f8ab50c72))))) (q (q (q (q (w 0x170c3248941152a 0x40e2a189230e0a 0x6e40f385311081 0x20fc13b8103035e) (w 0x170c4a08a9513f6 0x22f437189230e0a 0x1772081c17f02ee 0x7c40e788f501fa)) (q (w 0x20f440a812f0126 0x250454a89ad0f46 0x17341108ab50b86 0x99c4f08c8684cf) (w 0x17341108ab509b2 0x152c1ee8c6284cf 0x1a3c2fd823d149e 0x23c42ef85d3039e))) (q (q (w 0x2054605812f0126 0x2a544d687a3107a 0x17342e186491282 0x210407989e10442) (w 0x27ec1438ab504ce 0x211411085cd152a 0x1ae42b085e084cf 0x157c04b84770a96)) (q (w 0x9de54a89ad11ea 0x177413b8afd156d 0x6e40db81b111ea 0x40c422822104ce) (w 0x26b403c817f02f2 0x205442385cd152a 0x1f9c3ff87a3107a 0x20ec1af824d0f9a)))) (q (q (q (w 0x210203cc4b500fe 0x21145e7894f12f6 0x99e3f382150442 0x21041a5897b1349) (w 0x2f3c2b78b55192a 0x1fc14387cd0ffe 0x20fc03c824d02ce 0x1ae43214277896a)) (q (w 0x66c0cf85368a63 0x14ec0dc85310bc2 0x258c12b825d0472 0x2a544d687a3107a) (w 0x1b8c2e186491282 0x1cba29dc5cf117a 0x14d22afc7a3102a 0x29c231cc1cf03a6))) (q (q (w 0x3cc31c861701de 0x157c37f85310ada 0x2ad41998c870472 0x167c3f387a3107a) (w 0x59c421857f050e 0x99c45e86e3135a 0x3be41f8a9513f6 0x177c11c80971815)) (q (w 0x15242a584770d72 0x6dc0d88679047a 0x5fc0bc80ef0372 0x99c13b88450a76) (w 0x170c4fd89ad0c92 0x1e8c41e8815152a 0xd7c2cf87e70ffe 0x12d42bf883f00fe))))))))) (q (q (q (q (q (q (q (q (w 0x59c42185cf0f9a 0x1e641d824d00f2 0x1fe3d1881507c1 0xa0a077c47d18bd) (w 0x3ce316891318fa 0x1924141812f04b5 0x99e54a85c31226 0x7ec0ff807f02d9)) (q (w 0x7d40f780e51086 0x85c3d1883d01e6 0x6fc4b8407f843e 0x2e7c38182c9117a) (w 0x60441f847d0d76 0x31e213bc84502ee 0x9dc2e184b58c92 0x1c0c5bb45318fce))) (q (q (w 0x228c0be453b8dc6 0x884315863f0ca6 0x5f4648853a82fb 0x15ea29dc0e51086) (w 0x157e422883f18e2 0x16242f083ad17a5 0x14ec38181ff13a2 0x210c2af884902fa)) (q (w 0x6bc0d8853101ca 0x20f4420827700fe 0x85c10a859f0f46 0x1fe3f38221108a) (w 0x4cc141894b04b5 0x3cc0fa82670262 0x1c1435e40f38372 0x2a54491891313f6)))) (q (q (q (w 0x4c60c08221108a 0x1ce403781470269 0x1d7432d85e706d6 0x4c44978c7d0506) (w 0x1fc0dc80f304aa 0x172c64e407f8fce 0x1f9a03fc07f01e7 0xd842e14131896a)) (q (w 0x4d2098c1310267 0xd84081417d80de 0x1fc42281310302 0x211c07987e70442) (w 0x40e309813c80ff 0x278403f4131925e 0x9343e687e70ffe 0x96203fc84700f2))) (q (q (w 0x192409942678666 0x4cc13387e68267 0x1e43f389e101e6 0x17ea03fc07f108e) (w 0x4c40db81b10b4e 0x1e8c41e8815156a 0x3ce4128081125e 0x11fa098c43d1201)) (q (w 0x24940d48a251236 0x325452185130a3a 0x9cc33687a516aa 0x8b2099c56f04e2) (w 0x253c0d48553073a 0xa6433684c908fe 0x10e446a8c950a22 0x252461a8a2507da))))) (q (q (q (q (w 0x1e4126856f0266 0x300c492413380fe 0x2edc09a426788e2 0x324457985e7027e) (w 0x302c55b8647125e 0x31f43f382210666 0xccc0be873884ef 0x196c1b5813f0bce)) (q (w 0x27dc217892f15e6 0x1f9c1108c750d26 0x60433c417d98fa 0x178c0dc81b104ba) (w 0x182c306897d135a 0x1bc0a38201026a 0x99407984b70442 0x5f411c875d0666))) (q (q (w 0x167c3d1883d04ee 0x8840b388430afe 0x2d12079cc7d0fce 0x4dc09e81470102) (w 0x196c2f3875d0666 0x170463e87e713ee 0x2edc09e413581e6 0x19e20bec6470bce)) (q (w 0xa344d6892b11e2 0x182c307806f0402 0x55c09b87390efa 0x1e8c41e813f02b2) (w 0x9dc034826684ef 0x97c11c82650302 0xccc0be8c0b04ba 0x170409a82870eba)))) (q (q (q (w 0x15fc2cf8c7d01e6 0x1f9c11081671086 0x1ffc03f8133108a 0x1e603c824d0f9a) (w 0x2c2203fc8e703e1 0x2792079c41b0202 0x4ce27989cf009e 0x3ca09ac32905b2)) (q (w 0x11a2079c1011262 0xdcc5d7417d8626 0x99e0dc827e849b 0x30d464a830716b1) (w 0x144407742779292 0x16341d6856a81df 0x2d8428443738b12 0x12d62ba8b5e875b))) (q (q (w 0x23a25bc08111d1 0xc4c4fc40338066 0x14c651284708a3b 0x23c229dc3771249) (w 0x15022afc1b912ee 0x2324114456b95b2 0x4ec47381f48453 0xadc15d83bc8adb)) (q (w 0x57c04c82288b1b 0x34c49d847a8453 0x78c0ef8b7c8c7f 0x190e50b854a83bf) (w 0x2182329c06f0e55 0xc1c1f7466d8b8e 0x4ea35dc5990b2e 0x3c60c46bd8102)))))) (q (q (q (q (q (w 0x1bfe2b781a88dbf 0x14da3aec51118dd 0x60449f46e78dce 0xb242688c1a8f47) (w 0x1160228a7489a3 0x206a3d2cc851171 0x1f3615d88170cba 0x1a4a3f3c8db1171)) (q (w 0x121c2c34825842a 0x17bc2f8483b8916 0x20fe13d81f08bdf 0x7d2421c4c10b39) (w 0x10642364847835e 0x49603181249093 0x43a464cbff09e5 0x1f82498c0070012))) (q (q (w 0xa8c092493f8202 0xa8e4de8882824b 0x97206ac5ff01a9 0x88434945ff9342) (w 0x252e61b885e8d27 0xb3e1ff82cf07f9 0x20c21ffc18117b9 0x1aca4b1c82f09ee)) (q (w 0x2e007800b0022 0x3e11083890a99 0x21343d388171239 0x155405888fc8023) (w 0x2bd416446b38aa6 0x25c65408294923b 0x165a326c64d04dd 0x264c14249778ae2)))) (q (q (q (w 0x6e4574497b8a9a 0x1e7620e879c92fb 0x1b4e0dc86d308d1 0x1b7a2d4c9170b51) (w 0x5143bb41d783ae 0x26860c08bb2922f 0x1e740a287e70d41 0x21fc0b388828f3b)) (q (w 0x3b453047e7910a 0x51461449a58626 0x2004413877f0102 0x26f61058bfe9353) (w 0x271614e829917fd 0x52c39549d18992 0xa645af49e1828a 0x63c5f149eb82e6))) (q (q (w 0x28060a5873293f3 0x280e2e785c91115 0x285e40581b910fd 0x84a561c8e91021) (w 0x1ff2109c17102e6 0x6e432a4ac98102 0x2a16542880a8cab 0x2b6641882010e6d)) (q (w 0x1e02574c14514f5 0x3ac3954af38286 0x2bf659182010e66 0x2c160a481450e99) (w 0x2a8a584c50b0f5d 0x4044074b0d963e 0x17e444c4b3b90ae 0x7745ba489991b6))))) (q (q (q (q (w 0x1bc3994b458af6 0x52c0a4872896c3 0x1da40a7878896ef 0x20dc4b185ae975f) (w 0x47e05c811e976f 0x2f160a982090569 0x2c325e6c515129d 0x142c5e34b0d9622)) (q (w 0x2f761f584d297a7 0x19c0f2833109e1 0x2b0c42c41db83b6 0x2b0e14d8bc489e3) (w 0x21625e2c1491905 0x11025f0c8110202 0x4043994be9868a 0x4ec09b806f0e76))) (q (q (w 0x24de49b877a97eb 0x306640881b91109 0x209a61cc2e50795 0x4dc0408ac90202) (w 0x61c5af4c3d8276 0x12f614e84bc830f 0x2e361e38b8d0799 0x16f2621c2e511d5)) (q (w 0x15e425e4c578af2 0x31760a9812298b3 0x2af445e85a5154d 0x14822d2c4ad1196) (w 0x5bc1078521898a 0x317e0768800954f 0x12b43734c618eee 0x29ec455877e8dcf)))) (q (q (q (w 0x31be27b8a9c98c7 0x31247cc8f903e1 0x184442940c58646 0x1d5c1eb87fe98e3) (w 0x1996332880e98e7 0x314a622c15b1889 0x1124646445788ae 0x2ba62278ae898a7)) (q (w 0x302262cc17318b1 0x113462d4c0982e2 0xcb62e6832c98b7 0x1c325a1c1611685) (w 0x57c636470d88b2 0x26960a189a498db 0x2ea21d6c4890759 0x1144625444f889e))) (q (q (w 0x22ee22688ba9753 0x2c4205bc15f016d 0x116c64b4b1188b6 0x22660a388989897) (w 0x3ca02cc14d00b1 0x173462d40f38892 0xcb6226832c8893 0x162a226c4531739)) (q (w 0x122c5a1458b8606 0x2e7622a8c549687 0xd62022c5cf0089 0x2e1c062435988a2) (w 0xb3e22982ce818b 0x1b7a079c5c901e5 0x16cc2aa41dd83ba 0x114e27b885e88a3))))))) (q (q (q (q (q (q (w 0x1b7e3a483db0e51 0x12522bcc5791485 0xa442af4c558d36 0x285c10087428abf) (w 0x3dc3c74c5b8372 0x1cec0a3875e98eb 0x31f60a3872a98f3 0x1e3c03781431171)) (q (w 0x1e2245cc74b10b2 0xa5c3464c818282 0x32160a08a7a9907 0x29f653e814118f9) (w 0x31f647285e71851 0x2fba2c6c58d1029 0xf544014bef83c6 0x236c61447ff8ffe))) (q (q (w 0x322e2ae876e990f 0x27864f08af30e79 0x1e02579cc810ed1 0x51c3a44c818282) (w 0x2c9e1658b26991b 0x1d1216bc67705ad 0x2b3a33bcb2311ae 0x32461cb89531442)) (q (w 0x19de09f81590ced 0xa02649c3970811 0xb2264bc29101d6 0x24f44f74b999732) (w 0x108c5f64c9b8796 0x1884000818a97db 0x60af85fd0c76 0x424284891781)))) (q (q (q (w 0x7d40e782350326 0x6e4478897d0506 0x183c48989fb1256 0x16fa2fec1010c16) (w 0x8544be463b924a 0x2ffc28a8554993b 0x1ffc4074515897a 0x19de0ab86768fff)) (q (w 0x328604085fd096d 0x209a0f0c1e10569 0x1532651c7fd1526 0x2f4a652c15f02c2) (w 0x1f42653c9d303b2 0x12417847d18486 0x2bc2ac4ca980a2 0xc7c20540af815a))) (q (q (w 0xc619b80308817 0xb24356834716dd 0x22a2356c35f01ca 0x116c4134cab8652) (w 0xba4240445588aa 0x1c19489cb05b2 0x32b622d882c85d3 0x288a657c45b1061)) (q (w 0x2352658c0090746 0x1e8246ac2c70a22 0x116c41b47a188b6 0xb2c1c08ad09967) (w 0x1c1456e8a6b0b0e 0x1c3c38a88a3132a 0x265625684750b82 0x147c0b981e318ad))))) (q (q (q (q (w 0x29ae1af842f0496 0x20ca4cac995166d 0x116c4174ad188b6 0x26562ae899498af) (w 0xdfa65ac10d06bd 0xc041774cb78b16 0x1ff421186dc85df 0x1ff2180c8270ef6)) (q (w 0x2c7c3bd8ad90abe 0x32cc5878c5708b6 0x157e22d87fc8847 0x1cda180c9630601) (w 0xcbc20446dd88b6 0x15dc5104cb994ca 0x116c3f2457787d2 0x28162558a0488b7))) (q (q (w 0x32ca65dc2210abd 0x10241258381135e 0x3044469834704d2 0xf3c1f48a2112ea) (w 0x2b44497835f0b82 0x108c4b749af88b6 0x2db4072859f02ae 0xd1c535442386be)) (q (w 0x264c4fb496f8496 0x39c2ad82870a96 0xd1c2078bbf0b7e 0x88459a82c9067e) (w 0xa1c07389f69327 0xb1c19f86ad081e 0x2ec12f8c0a8d5b 0x1ab416488f71806)))) (q (q (q (w 0x153437c86490bd2 0x25bc4c98cad08ea 0x26bc23884231966 0x315c22d8ad10442) (w 0xf2407283810906 0x108e2af835f125e 0x116c5688cbb135d 0x32e405387a08d5b)) (q (w 0x3941af47a1881a 0xf1c4a987a092df 0x1e86497835f005a 0xcfc1a38be714e5) (w 0x116c1348c109327 0x1be446088f6935f 0x8844c989b90592 0x25d44d7855f0aba))) (q (q (w 0x1e841c0845b15a2 0x230649784230d5a 0x284c277804f15dd 0x230465b833f068e) (w 0x25bc3d0839916da 0x24bc1af86ad08e2 0x146a356c59f0846 0x121c256856102c2)) (q (w 0x152c2a6819d0406 0x17944d685350a5e 0x2ec60586450c82 0xecc4d784f511ee) (w 0x13642e089750496 0xd7c5b686dd125e 0x80e568845b0442 0x146e1a389d91325)))))) (q (q (q (q (q (w 0x97c605855b1399 0xc1460180bb0b2a 0x80c28d82c911ee 0x32bc22d8ad10442) (w 0x15dc3d0838112de 0x108c1af86ad1966 0x2882101c55f125e 0x29c5624423863e)) (q (w 0x1e228dc40d078e 0x32d4101445988b2 0x14be01280d68407 0x80c22accb508a9) (w 0xf24211851a8407 0x80c1af83970812 0x1e4324869e8793 0xf2422c451b8dae))) (q (q (w 0x254c51087a08793 0x80c1af8397119e 0x11541af83610792 0x96c50285888407) (w 0x1c5c38a86490e0a 0x32bc1e58b370176 0xd7c2e080e505c2 0x315c22d8203082a)) (q (w 0x303a1b0ccb30aba 0x120c1b043c984d2 0x11cc4ce436195a2 0xd84253838302ee) (w 0xf141c0845b0406 0xd865688cb30aba 0x12044ca838318ad 0x100c1e48361195a)))) (q (q (q (w 0x162c1e280bb12ea 0x2b44235841511ee 0x32bc2178cb308b6 0xb2417e830501ca) (w 0xd861af8203085a 0x80c1b0891f06bd 0xd8460b82c886c3 0x11641af8203085a)) (q (w 0x1efc1c1420388aa 0xd864f7889286bf 0x1fc43ba898d0fc1 0x12840d18aa08793) (w 0x3252201cc2b0982 0x2e2159c56f0566 0x2c5c4dc40b9814a 0x11662c582c888ab))) (q (q (w 0x116e2e585c51115 0x221441b844d10b1 0x158663a88588abf 0x21422c5ca770899) (w 0x941e545c198e2 0x171c44440298052 0x171c41846ad8b8a 0x80c356871d0602)) (q (w 0x2614038873a8603 0x80c65182031526 0x80c08083fc8dbb 0x1c56455869b0e0b) (w 0x1c765bb87cb0ec1 0x1d7a3d0c1490eb5 0x5243b748c18292 0x3dc14882e6925f))))) (q (q (q (q (w 0x2aea173c3130406 0x1ab4429877f09ee 0x9ec308496f8406 0x1a2438784e3089a) (w 0x308447288bd13e6 0x25d610184f70b8e 0x214a4c9c20314a5 0x29dc24a417d82fa)) (q (w 0x80c4128c06932b 0x2e841a58444904b 0x209607b8824888b 0x2044c689151851) (w 0x11024cec203184e 0x1a6c22649af858e 0x60431881f4939b 0x4042c546318406))) (q (q (w 0x2e841a584408b17 0x27be0728be893b3 0x2a544ab8a330e09 0x27644d78415140b) (w 0x2040dc86309427 0x80c2364a338fd2 0x25d6189897488db 0xff2535c7890f0e)) (q (w 0x160c55b838104f2 0xbf416a80bb078a 0x1f943b98a9d11ee 0x20bc41a8bb70602) (w 0x255c20a89631062 0x80c3568a95128a 0x160e14888248603 0xbf41e283810e09)))) (q (q (q (w 0x10ec5b6837f104b 0x255c180858314d6 0x27bc3568415152a 0x2f0401143018406) (w 0x1c141c0855308e6 0x258c4178a9d0ab6 0x1ab454a89fb12ae 0x25d40be45838406)) (q (w 0x4f404081c082fb 0x27404b8629156a 0xc2c14783930ce2 0x1c1407983dd062a) (w 0x2af4196810108d2 0x217c435887f1106 0x24142c187cd02fa 0x239446d85e912ae))) (q (q (w 0x150c1d785c3152a 0x147204bc2030d5a 0xc0404b409d93e6 0x29ba04bc9ef082a) (w 0x12b40088b43061a 0xa3c16a87b7040a 0xbcc1bb85c10e76 0x27ec4a285690ace)) (q (w 0x25bc54a8c6f0ee6 0x215c42986ad082a 0xb52008c20310a2 0x80c55e8c6f0b02) (w 0x215c42880111096 0x105404b882710a6 0x1f72008c9ef0d5a 0x25e10188bf1666)))))))) (q (q (q (q (q (q (q (w 0x5f654a89570e09 0x111450241c18702 0x27bc356841516d6 0x2e5a102c2030022) (w 0xd7c5cf8c9b02de 0x10ec5d0847d0a46 0xe6c11642d582ae 0x255c41287728603)) (q (w 0x1ab420a8205152a 0x1112102c20313de 0x81450942d585aa 0x80c4f786ad0022) (w 0xc2e16a89d8840b 0x1dfc18acc3f0ebd 0x804011435f8406 0x1dcc1bb873b0a6e))) (q (q (w 0x213c25687e906be 0x170c46d88570616 0x27bc42988bd0dc6 0x8e42c4435f8406) (w 0x64c2478b1d0b5a 0x251c30c8479092e 0x2ca4196853707ba 0x36c1af884b0b4a)) (q (w 0x24143718703141e 0x239445e8923128a 0x13642a18415152a 0x209c3d3884d102e) (w 0x44185884f095a 0x215c4f788530d5a 0x1652008c203040a 0x20ba06dc43b17aa)))) (q (q (q (w 0xb9a102c831126e 0xb9e43f8789142e 0x1564185c0a911f9 0x28b21afc3c7151e) (w 0x2dac080866f1632 0x11321c9c203082a 0x23da247c4f70b52 0x2a0a291c13d0176)) (q (w 0x131c1708c030a9e 0x16641578b508acf 0x1c5c09f8c868ad3 0x15a42ad85ad16a2) (w 0x105401182050102 0x1a722b4c2030202 0x1e1c22684f7013a 0x15a4102829105ce))) (q (q (w 0x27bc20a84450202 0x27610180110046 0x1dcc06d85671731 0x274102c43b01b7) (w 0x244c079409d8022 0x1f940608bc481e7 0x15522b3c8290eb6 0x1a8423985e9193a)) (q (w 0x404189844d0da6 0x1606101858a8ad3 0x160e0a480c11175 0x21fc42f87f10ece) (w 0x105401185670b02 0x27bc04e89d90406 0x15541388300813b 0x1e1a180c5990aa6))))) (q (q (q (q (w 0xa443bd8789091e 0x123e20a81010726 0xd7a2b3c0810045 0x156c24787730382) (w 0x4420a847f0602 0x70610189ef013a 0x1dd21afc19915a9 0xe0438a874d0182)) (q (w 0x2d445678291027e 0x27420a8b6b0726 0x47a1c9c9ef0022 0x24c45a681db0536) (w 0xe6c2a780d7000e 0x300c17e88f7078a 0x15c41c981570ee6 0x444f781c106be))) (q (q (w 0x80c0be411f813a 0x26bc56783810383 0x27620a809d023e 0x8c102844505cd) (w 0x21844188011082a 0x27bc04e85c90b8e 0xe0462a411f8406 0x2d443c4866f0cee)) (q (w 0x27bc418841516d6 0x51c38a41db8406 0xf1405d87690702 0x2db417e88f70e8a) (w 0x218408f81db0ee6 0x105404e85c90b8e 0x267204ec01113de 0x2d440118851027e)))) (q (q (q (w 0x209c102877f088a 0x47e1018011013a 0x1cec38b8c271931 0xa4409f81590b5a) (w 0x209c20a877f16a2 0x2a7458d885083b7 0xbf41e2854f18de 0x156c0ed843b0ee6)) (q (w 0x171c20a811f06be 0x444f7809d10a6 0x230453a411f8406 0x276442884f70d52) (w 0x47c4258011082a 0x27bc04e8853104e 0xe0c637885083b7 0x171c20a8acf0a9e))) (q (q (w 0x28b42ad809d10a6 0x76c220834113de 0x80c08f8011135e 0x255c04b88848023) (w 0x25e1018a950cba 0x22e204ec2030cfd 0x1a8446d8b5102b2 0x105422285610abe)) (q (w 0x25a08fc2030046 0x2e6444883810b96 0x105408f843b040a 0x20dc4f7888b10b2) (w 0x24bc53a40978022 0xc4c04e811f8d4e 0x25c43389d9110a 0x27bc4458859082a)))))) (q (q (q (q (q (w 0x1d2a04bc011106e 0x4fc0ac88db11ae 0xe0424a8b510d42 0x2dac3c78561159e) (w 0x80c42c8837082a 0x76e22d8890813b 0x40403887b30e09 0x1d2c1e280bb0702)) (q (w 0x1dcc5b682fd11ee 0x216441b8415013a 0x27610180970022 0xe043828699023d) (w 0x2744d78867159e 0x222c42c8415012e 0x11ac008883713de 0x25e22988608023))) (q (q (w 0x1e8a04ecb850cb9 0x445f4411f80e6 0x197424a87868023 0x80c54a89570406) (w 0xb9e10188bc840b 0x3dc165889b0f01 0x1a141c0844d078a 0x2a54472820512ae)) (q (w 0x1dea1afc2030626 0xe4e414882718a6 0x11a2220c20308c9 0x1562222c85f186e) (w 0x114e1e388ad0152 0x255c48284650889 0x11161018a9511ca 0x24cc09b445b882a)))) (q (q (q (w 0x142c5b944658406 0x157e51f8ba0891f 0x110a2b0c2c70885 0x1e022c0c925068a) (w 0x14da2c4c203132a 0x12b41ee8b290a0e 0x1e243c2832d157a 0xe4c3c687830ef2)) (q (w 0x1a9c3718689092a 0x80c22e88bd11ca 0x212c2b488288a0f 0x15a443f458b90be) (w 0x184a2d2c8531062 0x80c42b89a90b9a 0x11162c584450b53 0x173441a85690fcd))) (q (q (w 0x111658284448b83 0x10542c585a90b82 0x80c01185250b3e 0x215a309c01112b6) (w 0x17062c585cd0b82 0x20a2314c9150509 0x19be4b3885f06be 0x8c20a84450b15)) (q (w 0x44309892512ce 0x172c41844458406 0x172c43f458b906a 0x172c42946779106) (w 0xb4557467f90ae 0x2040814699878e 0x80c0e08827184e 0x19dc2b488568207))))) (q (q (q (q (w 0x2ec08185cb0b16 0x155423f82e10796 0x1a641c0839b045a 0x80c4f580230b4a) (w 0x15a65cc847e8207 0x11122d2c2c70aa6 0x4420a86130206 0x23dc0e48a5a8207)) (q (w 0x28cc42741c988fe 0x1a24382882710a2 0x2d9c222c20311ca 0x149401185c10392) (w 0xe0421e859f082a 0x445ac85a50736 0xad20e4c2030206 0x2d7c22d813f131e))) (q (q (w 0x10f44b3829f030e 0x116e00881c90206 0x11cc22d8b9510a1 0x259c11680230aaa) (w 0x16941cd81c913d6 0xa7c2dd84f516b2 0x80c0088103087a 0x20a42e688348207)) (q (w 0x1a342e686b48393 0x1696107820b08b7 0x40c07185b116dd 0x3942b040e38022) (w 0x29dc1c940e381c6 0x51458643938406 0x1e1a2e0c2030ef6 0x23941af85e715d2)))) (q (q (q (w 0x259c33785c10406 0xd7c2d4884a86bf 0x80c1e380bb0046 0x8164b3820486bf) (w 0x1dfc429814514e9 0xb9c35382051096 0x259c1af83810726 0x38c0088415124a)) (q (w 0xd7e2b48452840b 0x1fa447285e70629 0xc5610181c10efe 0x1a74483856706a5) (w 0x19dc33f87050626 0xd7c1c083150b16 0x38c1028203058e 0x173442f40e3882a))) (q (q (w 0x80c01181b90546 0x215c2e6884a840b 0x18b44ab8705062b 0x2040c0820503ea) (w 0x11144bf81c912d2 0xe4e1018b670046 0x1116101817d104d 0x5f6101896702f9)) (q (w 0x212c4298b391579 0xe4c4b3844502fa 0x10541af83810a9e 0x38c5ac843f087a) (w 0x1602071c1030022 0x15842c0410386ea 0x295c5cf41038206 0x31f21c9c47d05c2))))))) (q (q (q (w 0x2043bf873b0286 0xe040e08203104e 0x21da0e0c377174e 0x4f2222c87b0b96) (w 0xf1405d82cb12c2 0x148a2b3c203078e 0xe0438286a111b6 0x162c33f81010ace)) (q (w 0x24941bb8b0f0382 0x440818023082a 0x141c2c441c18406 0x514486450792ce) (w 0x141c425877f1352 0x2b3c1c08443066e 0x7042b0855f12ce 0x13642cf84150206))) (q (q (w 0x80c00880e30046 0x2eb45d582c88383 0x2b7441644438a16 0x4f404088351062) (w 0x248c2f38a0f0202 0x2b72283c20311ca 0x214c42780810d02 0x11cc283882710ae)) (q (w 0xf1422980bb0596 0x110c4b38023078e 0xa7c1648393087a 0x38c00881c1087e) (w 0x5078406 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(2,14794586003383372562438),(5,1080962878159519856),(7,111829881506892948957519927),(8,76171292748756839694975035),(9,1053922586415644778),(17,770094),(20,118761685377159),(22,118761685926023),(23,1139547609419415733),(24,3122383375952297372136621685297776514333548554),(25,82209649174619921452245006),(30,3367548648892260790728930442054176270729756678),(34,34155991763780352463994912),(43,1450038),(44,3166841946425577600608726120151796729356886022),(45,703177750965524787600633831443),(52,16980320444),(60,1753174),(63,1292559484488859662),(75,8855491120847081283680),(77,10134634635),(78,604188189753312003772203622479),(79,127242468005662085500534803),(80,8117414168128933568652),(87,133605830647955),(91,2028404386284037923462673126735878),(92,14161445013),(98,76171255918323485374070989),(106,118477903405421912725274630),(108,1753239),(109,5050921699992126743368750016856221),(113,5030639291295021850192386088091707),(114,1974497),(119,9335147006314384515238),(120,1121530463943221474),(121,126039482375448200147861563),(129,1139543211708727452),(133,14631010459),(134,1843407),(142,1094495120471548039),(143,316943783365256127543173832721),(146,76472675437228434505547921),(152,9335065931620453425306),(153,8670987648569691422859),(154,129207784661199),(168,12618090910408166268950),(177,91819019944070),(178,94018043199622),(179,16980582641),(180,124804368777350),(182,14905419600110310195234),(186,194621209362531),(190,74962256262119289590005819),(195,9335151511563211866289),(196,10847144907794660253702),(197,10847144912192706764806),(199,11275657350),(203,1188999232510689289),(204,136905573990601),(212,1099011914909565142),(222,13355924648406880313355),(223,1139539913509396685),(224,5030639287365902246972649398042683),(225,11544125578),(226,15906463915),(228,1117015866715676750),(229,103365905481785),(235,98967926169768),(237,1135043461646393468),(238,130304208887976),(239,1121528813870096557),(240,623994324019996167825358405792),(257,95),(258,9150639026026702135339),(265,131953543487632),(275,11289920813158069854226),(276,282270278373146871828672757766),(278,12081062034),(279,16241819827),(293,1139547061408858332),(294,1974417),(307,11585037196439035723823),(310,34759975017706602023297038),(315,9335174031207529119901),(336,38690090848697360352739384),(337,136355146301483),(345,9335174031209676865697),(353,12027736546106740891654),(354,14794739153262386675778),(359,57491443542417847953778846112267059206),(362,343045006025038144509354200900604320735438),(363,15052930516600733884422),(364,129207784521866),(365,12027736550504451858438),(371,3383424),(372,8929282597998270988423),(374,73450914556265487358607560),(375,1049465170840576134),(376,8486466158039661658246),(378,9150666051479267909830),(384,9187577560622266253527),(389,12416606359),(394,1117015867520983130),(396,12175256455500821782538),(397,12175328513094859710474),(398,12175328519691929477130),(402,9298280541962477576307),(406,12987052816778924777545),(409,1753111),(410,8634058125027579117706),(423,121510733349021),(424,8966104026902922125513),(428,34760233285634986286137366),(431,8966171580897332707532),(432,8966158071747785187532),(441,7627107077052457967525339045756980),(449,9298240006267967611082),(456,12470404365078758055954),(457,8966176092743364436169),(458,12470512453668838203410),(470,307042983687456028022492430370),(472,1089992070801309898),(473,9335169527061300388040),(484,94909310618605151255388186),(492,1139531665762648237),(496,14942159963120948363279),(505,9298280542513306992820),(507,1121523315976560841),(511,108202698242195238399959087),(513,9298280541963685781730),(514,133055739748507),(517,8117553796213210980506),(520,9187573055923731357912),(523,1612413468148555814),(528,136903762043084),(529,8302021240799134081227),(530,1094495670428213395),(532,13891977231),(538,128646484713515),(544,1585337444088905760),(545,5132051341429416895471236907892924),(546,1117024664419311718),(548,12987052816778052313120),(549,139104597278893),(550,12765628834750780792858),(551,4722803382613182726166),(552,9335147006313780191410),(553,1094498968762245330),(554,916142128071627735384957280306),(555,1504258906229694478),(556,138555177189580),(557,9150593965844059193473),(561,1013431426891849943),(562,2066283055127843782678),(564,1558296054712582203),(566,70375254491168),(571,194620672491619),(572,194621209395299),(573,1288077325875019802),(575,15705358563),(576,16242229475),(577,16242262243),(583,1139543212648112304),(584,38689574254271261716135983),(585,91277773661069779199713294),(586,104575551798932480008347677),(594,74962367014719950362837190),(601,767614100285683728870908674075),(602,76473745650166568704188588),(603,10551947481162623344672),(605,2535600816102142132265419658395682),(606,139104597401773),(607,891425031574052344718489354278),(615,1085494518957547689),(616,75264229381602700281872462),(618,9150670557278186635437),(622,116009685147786),(632,10552672637123050078222),(638,986399382491603098),(640,136345952133174),(643,5030639287365902246972649666887739),(644,13429788193594314162220),(650,9335151513212546351272),(653,1634924316238209074),(654,109411771653779054783848495),(656,76171219020334484220641449),(663,10134634639),(664,1121520017038999712),(669,139103322218641),(671,14020088512500852293692),(688,1008927827197239452),(689,10551960978765352484889),(690,1085496717980852429),(693,76171514199765411257778348),(694,28411490944058791521599502),(699,9335142496116680630487),(700,76473708765680674817933492),(701,1094503917571096746),(705,34155733486838173957218329),(709,1117024662808698958),(710,1540348726613663766),(720,9187577554025263235241),(722,9150670551227517247617),(723,14351864157160289263626),(737,28992077918),(744,14610402338907670577248),(745,14351864145614343323654),(746,2941243),(747,14499438098204019736582),(748,14647012050793696149510),(749,126033542186047456325828627),(750,14942159955973048975366),(751,15089733908562725388294),(752,15089887040847405711394),(753,3449143),(754,3481969),(755,3514655),(756,3547451),(757,61816607172050968150277726847409487922),(759,2203913),(761,3350797),(762,3481873),(763,3514641),(764,3547409),(765,14315123789751604543522),(766,5821333838919515698717910599327758),(767,16624574905800796888285198),(768,3449113),(769,3416349),(770,3514653),(771,3547421),(772,3383583),(776,14020088508102268911676),(778,14647165183078376472610),(779,14794739135668052885538),(780,3187043),(781,136904768684193),(782,3252579),(783,990912328437547147),(785,4722789854223926640666),(787,1540279456911474743),(788,1292565532004139034),(789,3383599),(792,4722830383870988599310),(794,38689795660229544629288974),(796,1657395039200321581),(797,1139540463197946044),(799,3209985700644520198170),(801,111834825621627465345155122),(804,3547447),(806,297135834677144667480610062360),(809,702640709861343247),(810,32340979549720044529565710),(814,4722848418613416312911),(818,1117015859064684576),(819,3252597),(820,2028466291749516073564784185065478),(821,14647165200672710262850),(822,1080987064529297504),(824,15052993570294320398402),(825,14942313105852063088706),(827,1117024664687747178),(828,4125806661722910743014263376384913609589063714),(831,1117024663614005338),(833,1089992070801334486),(834,3514703),(836,3514715),(838,1008905284121591904),(840,2842967),(841,38689869402176441069002778),(842,3514711),(845,2842911),(847,1396163716999209010),(850,1035908187906162790),(853,130306826453197),(854,136355549028477),(855,85768014348315),(857,134156727894201),(858,1116991675178483832),(861,1121530462667980984),(862,10551960991960700026902),(863,4722789871818260496410),(864,8855450578560132645025),(868,163354646046384696539016463816118745096239),(870,1008919579853389968),(871,2973999),(874,2974031),(878,65894057876144377401966614),(879,1116971878398484496),(880,3210003717241516040217),(882,174245343079428345645767602044337928880162),(883,4722911480553876996144),(884,1139544311153000629),(885,133605763907630),(887,28411823044005510519136270),(888,287236849347309189185243791398),(889,287236849716500806075570118703),(891,968387732626915470),(893,563003285842886688),(895,9335174031210079535318),(896,576509136654090295),(898,1558296054712647739),(899,9335174031209609765079),(900,896342341883292443312474710090),(901,1062978719844090062),(902,3209985700644520198158),(904,1139544312226742453),(905,355822855415611409),(906,3394610782212584636438),(908,1950089428668301334),(909,1288077325875019790),(910,15033565217),(911,127558852821160),(912,355822855616938001),(913,1810632),(914,11585118278274758623261),(915,4722888963654916227154),(919,15089733922307694616582),(936,80273610948632),(942,1139539912234213546),(953,123709890822301),(968,127006881923177),(969,1974479),(971,80273610948662),(973,14361772055),(974,3948040130970779885582),(976,113256207859745),(977,38689426680315922522431502),(978,32342160285471891928621070),(981,98416425255046),(982,1558314196654506013),(983,132506990731433),(987,563012083009699888),(989,98967590600758),(991,14832722120),(993,1135006073687965820),(995,126450682748951),(997,123154966257689),(999,129206375235754),(1000,139102986346675),(1001,136904298930383),(1002,120960977551507),(1003,3247018808625516978190),(1004,103915124400182),(1005,139102986313901),(1006,76171292834334579537576138),(1007,1139547611231772898),(1011,1053910490579599466),(1023,1117015867252219962),(1053,1693423836756484184),(1055,91276150149420264703877134),(1057,1121528813870317752),(1059,1360181098864492558),(1060,4722803383716654194720),(1097,1094495120471548102),(1098,1008885488952279089),(1099,13429788191944845393964),(1100,130869688362016222350549006),(1102,1777868),(1103,113813011112078),(1104,1360113478899417105),(1105,3383655),(1106,1400645875545718798),(1107,2941231),(1108,120410080870554),(1109,1288079525166710806),(1110,133605831098514),(1111,123151745507355),(1112,1094503917638443206),(1113,73450914551754191149842636),(1114,4722911475605470642232),(1115,126458467762203),(1119,9298276039463637147858),(1120,119853277724705),(1121,576514084926324768),(1122,3481959),(1123,38689869460746878073749542),(1124,8670879540735808716968),(1125,4464634545523806421080),(1126,136354475982937),(1127,1058466873409683663),(1128,1094498968963571890),(1129,1777867),(1130,1139544861915750605),(1131,1288072926284955665),(1132,1695889),(1133,3547423),(1134,1950110317845626894),(1135,13613913316773089886216),(1136,11142297321521979711530),(1137,9298212923638247186507),(1138,28723642462),(1139,2482463),(1140,1288079525166710798),(1141,119310904770702),(1142,1094498968963571858),(1143,986406529988247702),(1144,11142315338119512449038),(1145,1121520017106231513),(1146,549957784193497929607120731413282958934050),(1147,14430052502),(1148,28411527860067136100843534),(1149,1288082823433101326),(1150,12416606354),(1151,9335043381186522202252),(1152,1013430877135569050),(1153,1139547611231568050),(1154,3514721),(1155,3481935),(1156,569495942869030177979461132320),(1157,2744623),(1159,707150362641645626),(1160,127008761233542),(1161,3416379),(1162,2580767),(1163,85768417001505),(1164,28412671679800195573694478),(1165,1121530463137759433),(1166,129207784505514),(1167,123709890977999),(1168,1139534415280070816),(1169,28186771550),(1170,139103322218696),(1171,1139531116141191322),(1172,1139534415481012378),(1173,3481903),(1174,1396217593001721878),(1178,3449175),(1180,1139531116342476954),(1181,1292563883072307222),(1182,123709555318944),(1183,6107349019),(1184,3547439),(1185,139103053766856),(1187,14315123807345938333762),(1188,1139547611231617208),(1189,8634085152673193787467),(1190,18136064257745605194104854),(1191,1139547611231699122),(1192,1094504467595583658),(1193,1058469622188753101),(1194,2892111),(1195,3416411),(1196,36572035410388215885144078),(1197,139104395993309),(1198,1139547611231748312),(1199,2744607),(1201,8855491110951476633678),(1202,138555109933185),(1203,136355549806721),(1204,136354475286582),(1205,138554572283928),(1206,34156139369260888915304480),(1208,57495520299320238845096499909224529946),(1209,127008761233447),(1211,1121529913448792245),(1212,1053965464549842987),(1213,34760233245086644238106650),(1214,11585037213481465954351),(1215,1117019166458519654),(1216,28411527860064937077555214),(1217,126454307012635),(1218,576512431497592846),(1219,13651113095330338922551),(1220,129206173802669),(1221,138554573168812),(1222,94905289007684416478355482),(1223,16644513965),(1224,3449203),(1225,576514084792107040),(1227,132502963200105),(1228,8634062630277010899082),(1229,1035947767102824487),(1231,16926990841658739207225358),(1232,108203104088588605979025455),(1233,1117016417008984224),(1234,481935193209544721),(1235,2170465435547780508135207559380998),(1237,282281160218219465731658104847),(1238,3416435),(1240,1670866251771428886),(1241,35063091961344752762634262),(1242,11142315338119445266446),(1243,1008872843427389495),(1244,13651153631026661179442),(1245,1040449725315375251),(1246,1085492316847087784),(1247,11544125583),(1248,16174932172),(1249,1040450824827379878),(1250,139103456174248),(1251,13208332681418425950255),(1252,3121467),(1253,1058466322848465038),(1254,10588913034053053702170),(1255,129207784038539),(1256,9335174025712857014461),(1257,1139543212648317098),(1258,5387070839946763231283),(1259,1040455773166624934),(1261,927808048926761015),(1262,139102985822269),(1263,1139539913106604205),(1264,123155772473377),(1265,1612398074918617126),(1266,986402131404865678),(1267,13651108582383788974135),(1268,1139531116342493384),(1269,1139544862251368629),(1270,8929264583050610270415),(1271,138554640146650),(1272,1040455773166624902),(1273,3481963),(1274,2974011),(1275,11585073225236054728730),(1276,9150666051479267508358),(1277,3416427),(1278,1630433370859986986),(1279,136904298930321),(1280,79171347234849),(1281,138554572284001),(1283,1058466323049865370),(1284,133055538454729),(1285,1094495120404332698),(1286,1013430323420307610),(1287,3449191),(1288,1040449725315760270),(1290,123709890977992),(1291,1080992560945946667),(1292,14430077078),(1293,118211594494102),(1294,120410617782426),(1295,1040449725315334286),(1296,123709622509772),(1297,968389382498336903),(1298,136904298930380),(1299,14564294855),(1300,2089335797133173826439968242941962),(1301,1121523865061097589),(1302,9187577558973267247304),(1303,136905573728361),(1304,123709823721632),(1306,1094498419207758029),(1307,1663176),(1308,132506990739601),(1309,3023201),(1310,1094495120471548054),(1312,9335151502766045102236),(1313,1139544861244612796),(1314,1121530462063894697),(1315,136905573990569),(1316,9664118799),(1317,1288077323928805393),(1318,28455207006),(1319,4722911482202540408888),(1320,4612231017210527285304),(1321,4722803383716721393696),(1322,10551947485560401297437),(1324,9298280542513911357656),(1325,15503794342),(1326,1099011915513651410),(1327,1292566082363932698),(1328,355825054640193553),(1329,1121520016703504534),(1330,8634067138824709456076),(1331,28411823044005510519111694),(1332,1135037413930541228),(1334,132506990739625),(1336,29922832695026112912244742),(1337,544759813427198308464242081834),(1338,12987016787981905813536),(1340,2914918868503589240846),(1341,10551960980964577091606),(1342,10470162465),(1343,1040449725517127830),(1344,12765709902292852490266),(1346,1080943079298834479),(1347,111829918476942290041921591),(1348,129206173646957),(1349,38689205292378636128141344),(1350,972895730300936330),(1352,1040450275608510671),(1353,4722789871266356789270),(1354,27918336094),(1355,1878064824006098994),(1356,4722789847626051567654),(1357,11437499272096421175334),(1358,4722929496601989464156),(1359,15200693646216236204092),(1360,9298280541963685331113),(1361,576512431497625622),(1362,1044962121573064870),(1363,1135039612953878697),(1364,128107534688406),(1365,12013723782),(1366,13060772240176380764199),(1368,8670987648569556943002),(1369,4722789864667475001361),(1370,4722789853673566847002),(1371,4722789852024635015190),(1372,38690090763120168722120729),(1375,127008760782983),(1376,136904701575337),(1377,101166680875153),(1378,118761685926034),(1379,10470252679),(1380,113253590360079),(1381,1040450275608436886),(1382,1950088878576943126),(1383,8486475169637500305608),(1385,1941704),(1387,4464503924086947323918),(1388,8855364976073895190575),(1389,1035951066040360999),(1391,1121523315976634537),(1392,139104127639752),(1393,11585118260682304167978),(1394,1139547610023583904),(1395,1121530463808970968),(1396,1288082823701569558),(1397,1139547611231781084),(1398,136905372803276),(1400,9298280542513911234764),(1401,131951865233441),(1402,129207784546474),(1403,129758143275051),(1404,1058458625998422187),(1405,12685041810),(1406,8855139796090580492315),(1407,1012721393541574235948188811274),(1408,12987016787982040104992),(1409,10551947470165225160721),(1410,10469777441),(1411,1504253957890457617),(1412,1139543212648358057),(1413,127000640020519),(1414,62265435670816832381779990),(1415,113259361722383),(1416,576504186167099414),(1417,355825054237532177),(1418,492747810991224017340240771176099479879714),(1423,113260167282715),(1424,123709823844509),(1425,131951865233435),(1426,1085496717980573866),(1427,118761684787223),(1428,1657386792527921249),(1429,1094495120403939478),(1430,1504255607157899278),(1431,1094503917571063974),(1432,1094503917638443174),(1437,136354072559643),(1438,2068998919981883390543564107759622),(1439,111838699131638170830815314),(1440,224308023312483),(1442,1094503917571096749),(1443,118761684885527),(1444,9298276039463032750258),(1445,118211594018951),(1447,1067476821309317323),(1449,139104060407965),(1450,1139547611231781052),(1451,927798153926205494),(1452,139103053611165),(1453,1810649),(1454,1035891143395270710),(1456,79168729899023),(1457,3892764695),(1458,1089990971088363718),(1459,1085494518957662409),(1460,8929264583050610270409),(1461,1135028616763613340),(1462,1843345),(1463,139104060244156),(1464,475159),(1465,132506990485680),(1466,1094504467595583690),(1468,8296332500252447499213750187253778),(1469,103365435777184),(1470,1121528814205984944),(1471,120406858768467),(1472,1058466873409249419),(1473,111610900471954),(1475,1085496717980950733),(1476,1896078671618916402),(1477,136905372663977),(1478,1117015867320320150),(1479,1139544862318485692),(1480,136905506881717),(1481,1085470876638642321),(1485,1121530463204958380),(1486,10551947470166701637649),(1487,127008761258150),(1488,73450951463264434129682638),(1489,1040450275608019079),(1490,136354476007629),(1491,118761685926089),(1492,100953940049925980071518222),(1495,1080949679992872993),(1496,8929282601297611768013),(1497,13208386729564038815782),(1498,1058466322848104590),(1500,120960977158219),(1501,599232500292505206097259905224),(1502,1121530463943221479),(1504,13355929156955920621615),(1505,1094503917571219657),(1507,129758144512172),(1508,12081062027),(1509,1044962122311016615),(1510,76473745663672969002844328),(1511,1139547611231772903),(1512,127008761233547),(1513,1139543212648317100),(1514,136904835915980),(1515,136345415245882),(1516,963883576465236046),(1517,132506251026447),(1518,75264487757631218289139880),(1519,1094502817254269082),(1520,138553095847963),(1521,9150666051479267508390),(1522,1139539913106628796),(1524,138553499295962),(1525,85765866831899),(1526,114852565094406981922807837),(1527,76171182140359338062487722),(1528,123706937802920),(1529,1062225701984066208323351543830),(1530,86446239531432149898231830),(1531,113253321924623),(1532,10403111046),(1533,13651113095330339184727),(1534,1013431426757615773),(1535,124806650757288),(1536,103367622207080622914215958),(1537,16711753912),(1538,4612231017210527318076),(1540,1135044011537260713),(1541,11437499272096421175318),(1542,1121521114201555112),(1545,1017924577869512728),(1546,98967590600728),(1547,133605361377481),(1548,1135035757279698987),(1549,927840490828922958),(1550,1035941169227751463),(1551,132506990739641),(1552,233104854622302),(1553,1139543210634838204),(1554,139104395788476),(1555,119857236893723),(1556,86446239585475346231984142),(1558,3039519),(1559,1292596872448065586),(1560,1053928081825685531),(1561,38884340828268089574263395282218909710),(1562,1139547611231748280),(1564,1040450275608486038),(1565,1396163716999208998),(1566,86446239810655326795202582),(1567,10551960980966120595481),(1568,11437247068317056942099),(1569,1040450825364299918),(1570,1819518574713471015),(1571,1008919572671488015),(1572,5111721883151214662629129322659985),(1573,576504185160417297),(1574,91282533492991351870316558),(1575,109412398870107956040917039),(1576,972895731106341011),(1577,12765583798204147130397),(1580,1139547061408850093),(1581,72544182901655031775617067),(1582,8117414155484147122321),(1583,119850659979291),(1584,119857236885531),(1585,86446239585475346231984150),(1586,1914089222441812010),(1587,14351864159359312551942),(1588,1121530463808970936),(1589,4612194984015730294826),(1590,247607957310063223079140941863),(1591,38690238436166247341867100),(1593,117654254460986),(1595,1396207703839662130),(1596,119856431841313),(1597,123709756252314),(1599,28411970635968100255842318),(1600,1008892084880678937),(1601,8264992619920727711840),(1602,10551960980964375732246),(1604,1139539913106587836),(1605,1134973634403524632),(1606,1116971880478416921),(1607,1139534415548350624),(1608,601709891971112877298493800648),(1609,1094495670428688586),(1610,1139547611231649980),(1611,1414199006430904349),(1615,11437526291494759424041),(1616,2312459644815663563120083932143648),(1618,203417369329699),(1619,1139543212648317117),(1620,8486466158036507517062),(1621,1058466322848481434),(1624,8929206034605582499975),(1627,76171514204273410408284304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209313 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214c3f485830ebd 0xe040be88271096 0x10fc14f84430a0e 0x8c20a81c1087a) (w 0x38e101801101c6 0x2f520bec1010501 0x12f45aa847f0696 0xc041388bff138a)) (q (w 0x15bc4a48595148e 0x2492008c01101c6 0x2d6c00840e387ce 0x70610184608023) (w 0x1c22180c5a108fd 0x31bc32e89fb0ab6 0x141e1018313152a 0x1d6a0edc6ad03b5))) (q (q (w 0x1c8a291c77b0282 0x604398455f96d6 0x314456245678e82 0x14860b785208ad3) (w 0x160610189cd0271 0x162641485c9106d 0x36e21d83e901b5 0x20dc417896309c1)) (q (w 0x170606087288b53 0x141a2c1c5830ead 0x1ff440484150b8e 0x27bc00888111016) (w 0xb62283c0111002 0x47c403461388e6 0xb543f08733150a 0x2ff43b9837706ea)))) (q (q (q (w 0x17143fe85070abe 0x8c0088811101e 0x23ec3ab42d58406 0x1f8440180231592) (w 0xb5447285e70406 0x44408880f0b8a 0x2a1408f42d58406 0x1ccc40585c70046)) (q (w 0x201c3f0837701ca 0x36c00887fd1022 0xb54101855f0ee6 0x21dc0c087f281b7) (w 0x36e06d8be8823f 0xb56501866d10cd 0x1cca283c1490ead 0x241c1bb8203160e))) (q (q (w 0xe0418983fb0d3a 0x200420a835f1012 0x80c07189250872 0x172c256863487f7) (w 0x203c081880b150a 0x443fe873300e6 0x40e10180db0046 0x252452284bd1819)) (q (w 0x604081856f0fbe 0xddc0118393100e 0x10f449280e307f6 0x443f087fd01b6) (w 0x11fc04e41038406 0x2b243ce409d9012 0x53c3ab43938ffa 0x10543bb88030cca))))) (q (q (q (q (w 0x294a1fdc1030022 0xe041af83cf0a0e 0x203c2e688090cba 0x10541fd843f0406) (w 0x1ff440081031006 0x8a1afc0db0022 0x1ddc40088090726 0x2721c9c2030022)) (q (w 0x10fc5ac84211236 0x59c40585cf0726 0x36c20a835f0ade 0x40c40187fd1002) (w 0x160c405409d8022 0x1ff420a84430046 0x40c401809d0fc2 0xfec14f8011087e))) (q (q (w 0x46a1afc20301b6 0x174c30a80f5016a 0x225c0c286d90db6 0x1144b6849703a2) (w 0x6441398c350956 0x53c30388a300b6 0x1ac43538287138a 0x11845208757066e)) (q (w 0x1ddc51683cf0842 0x1e642cf84150ac2 0x15bc3fd88051002 0x202c2e7880708e6) (w 0x116101880302ce 0x291413b82710a29 0x2f3c0228b59053e 0x13641af856f0fbe)))) (q (q (q (w 0x1ff43f08103013a 0x18d2008c0db0022 0x236c36b404580e6 0x27610186be80b7) (w 0x2b3a05acbff1799 0x1c9206dc0111776 0x14fa07acbed1392 0x4da081c2811392)) (q (w 0x80c09d41378406 0x61610183b68277 0x4e21afc20308cd 0x80c09e41398406) (w 0xe4e10183fc827b 0xef21dbc2030775 0x80c1dc43bb8406 0xef610184008773))) (q (q (w 0xd521a9c20306a5 0x80c1ab43558406 0xfee101898486af 0x299a1fec2031301) (w 0x80c58044018406 0x110e1018a50887f 0x2ada230c20314f5 0x80c55c44678406)) (q (w 0x157e1018a4e8a2b 0x248a2b0c2030b85 0x80c54a45838406 0x181e10188e48b87) (w 0x2de231ac2031499 0x80c55a465d8406 0x19b61018aa28ccb 0x230a011c2030045)))))) (q (q (q (q (q (w 0x80c24a466f8406 0x1a0610188c6892b 0x232a34cc2030e4d 0x80c2b1469d8406) (w 0x1aa610189188ac7 0x30a235fc2031539 0x80c48446d38406 0x1c961018c048e13)) (q (w 0x1eda393c203187d 0x80c61047798406 0x1ece1018c328f3b 0x12423dbc20318d5) (w 0x80c37244918406 0x1f361018c7e8dcb 0x1e8a412c2031531 0x80c42447a38406))) (q (q (w 0x188e10186229093 0x226243dc2031565 0x80c46e48978406 0x1bbe10186ee9133) (w 0x23e2349c2030d25 0x80c150489b8406 0x15b6101856c8543 0x2fd2451c20318c5)) (q (w 0x80c64248b98406 0x22d610188b49177 0x30f245ec2031619 0x80c2c648c38406) (w 0x1b9e10186e68b1b 0x1af2463c2031525 0x59c44742038406 0x1af62e785c9110e)))) (q (q (q (w 0x36a465c18107f9 0x9cc1f940db942a 0xfce0b38171099a 0x1f82266c695076d) (w 0x6042ff48dd8e12 0x20243d2877691cb 0x21023d2c8010ffa 0x1aba47cc3131752)) (q (w 0x1ce2357c1371156 0x1c409d473980de 0x242659383549157 0x19c2486c42f1411) (w 0x1aa21efc3df07c6 0xb221f1c3130372 0x39c42a84fd0686 0x14d248cc13911d2))) (q (q (w 0x1a9c3718441067a 0x246e576859c867b 0x1102491c08106a9 0x257c1aa44198832) (w 0x24c655484d2925f 0x177a499c0eb0271 0x1fc09d4937817a 0x7ba4a2c06f00ff)) (q (w 0xe6453f4961832a 0x25b62878b7c92c7 0x15824b7c1490ed5 0x260609e897591b6) (w 0x25be4b78b6d10c5 0x1dac4b781470e8d 0x261663681f292df 0x135a4cac43d191d))))) (q (q (q (q (w 0x6e4332499d82e2 0xd7c4aa83549353 0x228610088a092ab 0x22324d7c0c10ed5) (w 0x18ea35ec5cd0d7a 0x18fa31dc50b091e 0xef231fc22101d6 0x9142de49c98712)) (q (w 0x276634d83bc939b 0x24be038892f1155 0x29524f7c5910b75 0x1bc24ecc0ed13b2) (w 0x7d2378c1810442 0x734141490b9216 0x19a41a941cd83a6 0xb3449a89070772))) (q (q (w 0x24bc306860f05a6 0xd4a501c0710276 0x88412e495f92be 0x284e1848356940b) (w 0x4e2516c2210ddd 0x1e8c3f04a3380de 0xeea51fcc4d100e 0x1abc4004a418712)) (q (w 0x142c5b746af9146 0xf6c06183b8948b 0x293e2e38836949b 0xd4a528c6950775) (w 0x2a5c2e148f991f2 0x5740b084e494a7 0x295e040813c94ab 0x25da533c1431895)))) (q (q (q (w 0x27cc31a497784e2 0x171c1738a9e94d7 0x28c41644a6f89ee 0x12d253bc15906e2) (w 0x1a1430344b582e6 0x2a0e184835294f7 0x2a12547c92b0c69 0x2a4e0f981f518b6)) (q (w 0x2a561e883d30ce1 0x181a54bc0e30495 0x482266c2d1099a 0x157435f41218692) (w 0x10245c1840c8693 0x2a6619d83ac8d7f 0x202a535ca6b09c9 0x29a254ec8530202))) (q (q (w 0x15822dbc1e30b6e 0x8843324a69959a 0x2a7e46d813a8ccb 0x1c9c551c915192d) (w 0x245409e4aa98442 0x2ace64b80eb155f 0xedc1dd83a50729 0x16fc0ec84ec872b)) (q (w 0x2ad64ba88e883b3 0x16fa4bac9750271 0xa1c447834f1232 0x2e7c13386e50f16) (w 0x5dc12a885501d6 0x21e40fa84b70272 0x18c44a088db0bd2 0x21bc40f8b110ac2))))))) (q (q (q (q (q (q (w 0x6e4040896f0f72 0x265243cc4d90906 0x2ade14f891982ae 0x2dc27a831709c5) (w 0xa340bc817f0b7e 0xa0c14281f5050e 0x183c48989fb1256 0x1e2c07581390c16)) (q (w 0x25bc437881f156e 0x1af443181b90102 0x207e3fa802310f2 0x2ae62e380e5110d) (w 0x10bc075858110a9 0x2adc40f878b082a 0x1af44318ab9111e 0x2043fa896f10f2))) (q (q (w 0x19a442245818046 0xb2c0f9801716ca 0x1d1c3898201011e 0x172c44683ed06ee) (w 0x11a4382895b110e 0x249421782f310aa 0x255c3dc886f082a 0x183c49585f50c16)) (q (w 0x2adc3c580eb0272 0x5e4b780230102 0xbce51882af1805 0xaac0ac8be506fd) (w 0x280c42a466988e2 0xccc1b88bb10e8e 0xf3c1f48a25108a 0x172c44682f30cd2)))) (q (q (q (w 0x25bc3dc886f110e 0x142c1254669869a 0x181c00b866902ce 0x1e2c07581390bce) (w 0x8c040896f156e 0x2c4200bc5811102 0x218c35e824b935e 0x8c3fa896f002e)) (q (w 0x25bc2e4824a802f 0x5c44780230fea 0x218c55c824a8b03 0x25bc00b888f0b02) (w 0x20ca00bc0230fea 0x92e4068017021a 0x236c3fa88fb0ed5 0x1d1a2c0c6bd0ac2))) (q (q (w 0x8c2c0806f11b2 0x218c40680171066 0xca409940178496 0x92e06088c68267) (w 0x227a2c0c0811659 0x6bc35446698652 0x1c4e037889a8d7b 0x16723a3c48f1489)) (q (w 0x2041ab476b944e 0x1fd603783fc8f73 0x203642e81490ec9 0x24d44c98b7f0771) (w 0x554298481f8b06 0x29020aac77306e2 0xcfc3e7453185a2 0x30e061813a8f9f))))) (q (q (q (q (w 0x1cf444a871d0fe9 0x8142e688029067 0x59c2c442058546 0x17f409c41c98392) (w 0x3941f745fd8202 0x1b82422c8430606 0x1c65446e1835e 0x218e19f835a90ab)) (q (w 0x4fc3c484611015 0x218444a83fc90f3 0x221e2b781869103 0x30a446caa308c1) (w 0x1cac3a6877d00de 0x2c2e586b48187 0x23ee5278830911f 0x1ad635a85c50f85))) (q (q (w 0x1ce24b7c9330185 0x1e6a36fc06f0dbe 0x1d2239cc13b12de 0x1c4a3cdc73d0b9a) (w 0x171441a471381d6 0x10ce2198a1892df 0x1a0e23885770d05 0x29924d7c1af0ad9)) (q (w 0x15bc2a94a278702 0x29162e784409483 0x31219ec5cf0679 0x172c37340c5837e) (w 0x30e53e80c28dcf 0xa8222cc33f08b1 0x173c4aa42a18b96 0xd262e2834892ab)))) (q (q (q (w 0x15da527c5cf0cdd 0xd2c5aa457788d6 0x310c5464a658b7a 0x275c55f82e5000e) (w 0x227c5694aa393e2 0x2ae62a783c4913f 0x10bc54b8b4f081d 0x138c36781f4952f)) (q (w 0x1e34075880e9577 0x1d1255ecb230b96 0x1d22568c7490b96 0x4ea56ac74b0b8a) (w 0xa643744add8176 0x203c2e288108dd3 0x20e422b884e95db 0x1e342e587889073))) (q (q (w 0x2c066138c5e95df 0x2c1e40585cb101d 0x5f60808aaf02f9 0x1e3e3c785c70f11) (w 0x22a2557ca7b08ad 0x155a026c049009a 0x32043b048a98616 0x1a6c09c4b0d960a)) (q (w 0x3043ad469b8726 0x1d7c06087e8962f 0x9a406084669633 0x49a58dc76110ca) (w 0x11e087810b008e 0x157a085cb1b0fd5 0x4043fe410f84d2 0x297c3694127904e)))))) (q (q (q (q (q (w 0x9a442b4b1b984e 0x1d841258802963b 0x70a593c84b0fd6 0x318409c4b339792) (w 0x3b43ba46d38da6 0x21664718858966b 0x72442c85c91295 0x304336485985aa)) (q (w 0x11b2471c7eb0ec2 0xbf41be441d883a 0xdf62a08517049a 0x78e64a81e315d5) (w 0x137c36ac6d506a5 0x1ff4125875a89bf 0x2cb24a5c8270fca 0x106c41b4a7b94f6))) (q (q (w 0x2ce60408830966f 0x48a3d6c3810f59 0x2cdc4134047808e 0xe861d08412966f) (w 0x77627581dd09e5 0x2d0e3f780c70ec9 0x7725a6ca250b39 0x3c256fc47d15be)) (q (w 0x5a42ac45718ae2 0xf1c20687ab014e 0x324c1cb802d065e 0x1eae2b881dc805b) (w 0x6143138b571685 0xddc0aa41858772 0x3d611080f49687 0x124e587849306a9)))) (q (q (q (w 0x1fc25a7c43d14f9 0x26963ba8731134a 0x31c11089b1150d 0x26c63a6877f0eea) (w 0x1c525a8c63f0fd1 0x26c64d88b510712 0x31825a8c31306a5 0x50c3c34b57984e)) (q (w 0x131c4924b5f8e86 0x2dde2b78a4696d7 0x248a5bcc1b90c45 0x27745434b7f8596) (w 0x27764d6891313ee 0x2d249fc93f0fd1 0x8044444a8796ee 0x2e16072878e9707))) (q (q (w 0x31024e6c2491399 0x65424b40cd819a 0x144c0ec4b95833e 0x2e5e1a38b7c83b3) (w 0xbe417d88df0a6d 0x2ddc12280b485f3 0x2ba122cc951292 0x2a345cf42fb88fa)) (q (w 0x237e23e82e11786 0x16624decaa71379 0x2d743f846b38d66 0x2d761ea866e951b) (w 0xd5a5bbc1b911c1 0xe5c5a543578d0a 0x78e0f182449733 0x15bc4a48a250d75))))) (q (q (q (q (w 0x1aee5e182c8848b 0x20f25d4c1010779 0x1214426886f17f6 0x1bc3a2483d8916) (w 0x181c3378bf290df 0x29962b78a649757 0x1f9a5d6c6950771 0x2f8a3f3c5cd0b92)) (q (w 0x23d25dbc4a1035a 0x2fbc27648f58466 0x23c447089aa9777 0x18c40ba49ab8372) (w 0x17ec0b6861907c2 0x313c4d581fb03fe 0x27445cd49ab8372 0x23542de844b08fe))) (q (q (w 0x28942b784390dfe 0x1a5c46d8b028897 0x1e2c1d8877f02a2 0xd1c4698aeb0eee) (w 0x1dd43a680c7079e 0xdc439583e90efa 0x3945778a250872 0x6bc5cf891c8dff)) (q (w 0x2ae45b3477d82ee 0x108457382c905fa 0x2f2c250477f972e 0x247643182c88f17) (w 0x24724e8cba7159d 0x22a42cd491d85ca 0xf1424e84528b37 0x127405483cc88a7)))) (q (q (q (w 0x114a454c5530aae 0x2512229c8a90b1e 0x9a449d48a98182 0x28ca49dc0c10ac6) (w 0x27fc2384ab98286 0x17b62eb85ec93ff 0x183c49589850e25 0x30410149859266)) (q (w 0x10641ef866e959f 0x2cb220cc607120a 0x15b2573c4151772 0x6bc03f4b0381a6) (w 0x2e9e134825a9737 0x22aa1efc93707bd 0x40409e4937828e 0x8d40ff80009773))) (q (q (w 0x24ac14288f103ea 0x1f34305860f1226 0x175a000c1b9027a 0x431080fd01f2) (w 0x15b40ff81fb0316 0x1532000c1b900fe 0x174c335821d070e 0x14241d686d90db6)) (q (w 0x740e8819d0a52 0x7d441282f7007e 0x23142b089411766 0xcec2e189ad0c6a) (w 0x1a720c5c47514d6 0x1d6a10ec3b31916 0x80402242f7821a 0x1d5437587290302)))))))) (q (q (q (q (q (q (q (w 0xbdc51083e706e2 0xfa43b684ad0b96 0x87400b40458eca 0xf9c1e780450eda) (w 0x1da2022c3e90eca 0x116022821d81ca 0x5c39282910ead 0xd2c3b7874d1742)) (q (w 0x10544928773142a 0xe1430c8b3e8697 0x15740e984bb0bf6 0x5b4147875683a7) (w 0x74c1a4841f0ce6 0x1d8c3ac874f0472 0x67c2e585831322 0x19cc47a41d38972))) (q (q (w 0x16ac20f85030976 0x1d643a781d30b5a 0xb9c387855d0ec6 0x67c2e585831322) (w 0x11cc17a419f8972 0x254c1c083bf0a8e 0x26442c3819f0ebe 0x110c17385830e06)) (q (w 0xcdc1e780170aba 0x11424684d91442 0x1da41f4876d0b96 0xefc45f419f81ca) (w 0xfa42cf819f094a 0x67e072804507ce 0x13ac4a881d915f1 0x1dbc1d9851108fa)))) (q (q (q (w 0xd34022834b033e 0x28841f4876d05ee 0x8043bc404587ce 0x1da401183710e52) (w 0x1143b38a2101ca 0x2a5c1cb8938833f 0x324a0e9c3e707d2 0xa1c00b85bf0686)) (q (w 0x1d4c0dc8b790cca 0x1dbc0e980e70eaa 0x1d5c3b38a21033e 0x67e1f38a15008a) (w 0x1db40cf85cb0439 0x8041f1419f87d2 0x1d4c03980e50ed2 0x1d5c022876705ee))) (q (q (w 0xdc4394819f0ebe 0x2dac4ae40459442 0x305c50a419f83c6 0x87620a870483a7) (w 0x1d7a17ac3a31589 0x74c00842f78f5a 0x1c448488aa83a7 0xe5c076875e8687)) (q (w 0x3b63ad89d114ce 0x255c1e2889305ed 0x235c390860b0596 0x1d343b7872901d6) (w 0x2c84159813f02b2 0x1d5c02281d308e2 0x2b1c06b42b38eb6 0xf145b280ab081e))))) (q (q (q (q (w 0x298416583090796 0x1d3439480eb0e42 0x11c4590813f02b2 0x1d5c159875b008a) (w 0x32dc486837e85ef 0xacc17b8b6d068a 0x12f423f42b381ca 0x67c2b78a870d66)) (q (w 0x434159419f9722 0x23dc63b84a68567 0xd0a17bc2fd060a 0xbdc1bf893d027e) (w 0x19243428b6d0e52 0x8842b0860711b6 0x172c3ab8045002e 0x1d6c3aa82b30eda))) (q (q (w 0xbde0728769021a 0x4fc0ac83430e51 0x181c23888db0d0a 0x1d6c17b81d30ac2) (w 0x1da42e58045021a 0xbde159876d01ca 0x1d34394810d01d9 0xbdc022815702b2)) (q (w 0x1da4159876d0b96 0x4340e940ed81ca 0x3b602280ed08e2 0x1dbc3af80f50e99) (w 0xd8c490891f0ee6 0xacc3b687570eaa 0x11423880ed002e 0x10bc4dc876e81eb)))) (q (q (q (w 0x36c4e88a090702 0x26443ab80170442 0x172c3aa80ed0b06 0x1da417b82b30eda) (w 0x3d4022847101ca 0x1ca4100802281b7 0x1b8c29b80db02b2 0xbdc3b284ad05ce)) (q (w 0x1db407287690b96 0x2cbc00b40db8566 0x3d621b88fe81db 0x1b920e9c1b90dc9) (w 0x1d9c1978055035e 0x1d3c3ac876303a6 0x11cc5c4858280ab 0x74c3b38055139e))) (q (q (w 0x88407a876f0b92 0x2cac47780170702 0x34030810701ae 0x1d8c3ac874f000e) (w 0x1563ab87530eaa 0x1db42398ab10841 0xa41c089b90a9a 0xe6450340299696)) (q (w 0xa601487510112 0x2261cc8a830825 0xace20988d31589 0x1db4239845905b1) (w 0xacc1c089b90a9a 0x2ed43ad80810112 0x1d543ab82210052 0x1543a9876f002e)))))) (q (q (q (q (q (w 0x160c4c886070d0a 0x5c11086e5035e 0x1d643ab87530ec6 0x1d543b785c90e9e) (w 0xb2c50984088053 0x2ec50d83cd069e 0xba43ad80811302 0x1532044c7531696)) (q (w 0x2241c084070c26 0xa407381050ea2 0x181c2c186851322 0x1d5c3aa80170442) (w 0xa63b785c900aa 0x9744c0827d0c61 0xf343ad80bb0102 0x60424d82cb1396))) (q (q (w 0x23b4239847d0eca 0x1d5c3aa80091732 0x23142b08649072e 0x305c1a740898c6a) (w 0x2243a88425020b 0x1d4c014876f0b92 0xd3c649402980aa 0x11cc27283790612)) (q (w 0x854110801711a2 0x6e431a81d313e6 0x85c10f89aa8113 0x74c4a089f30442) (w 0xa2159c5610c6a 0x23b423f84e716a6 0xacc3b442e9884a 0x41608282e885ef)))) (q (q (q (w 0xa42e481d30ecd 0x1d8c3ac874f0ede 0xba63ab87530eaa 0x1da404085cf14f5) (w 0x1d9c19489d30eb6 0x13d40e2855b0de6 0x10dc14f85bf0b7a 0x5c240822105d2)) (q (w 0x1d5c3aa8309020a 0x25ea082c7530eca 0xb643b381b908ea 0x39c00b84810442) (w 0x10242078c930702 0x7163b287570ea6 0x884197c8d1002d 0xa4174847f042a))) (q (q (w 0x1d5408281c5086e 0xbda082c0550eae 0xa42e487670112 0x1d8c3ac874f0ede) (w 0xa63ab87530eaa 0x324c0738665002d 0x27cc2718309081e 0x59c3b440898c6a)) (q (w 0x7162e685cf0eda 0xb2044c1b90111 0x16043ad402d8d76 0x11cc16c81350612) (w 0x160c34289910a92 0x5c11087530c0e 0x2243b38be5005a 0x16f427a855b038a))))) (q (q (q (q (w 0xa421b829f0b7e 0x2c3438e8055020a 0x1d543b087530eae 0x9d415a4029827e) (w 0x17240e2876e805b 0x22611c85fa80ab 0x1f92079c0f3002d 0x20ca082c73100e2)) (q (w 0x71601185cf15b6 0x21bc3f9811f0bfd 0x1faa0e2c023038a 0x1d82174c7f30b9e) (w 0x52c432405580aa 0x173c42542f78e92 0x251439e434b90a6 0xe1e2e6835e870b))) (q (q (w 0x1cf4069806f1101 0x1c4a1ccc7eb15b6 0x1cc43f887e10372 0x2d821d9c0230eea) (w 0x194c33683fb01d6 0x173c4bc43e387f6 0x8c1028167142e 0x32540728676840b)) (q (w 0xa044ee8287002e 0xf9e48980790202 0x325431385850545 0x152435f80170702) (w 0x24414a84770222 0x156c2ee86610d72 0x290c0b686170bc2 0x26b42cf82870472)))) (q (q (q (w 0x57430689350c16 0x55c3c3409190d6 0xa0407380eb1202 0x1e41f388510122) (w 0x6c405b860b1226 0x6dc21a81b910d6 0x2142048c2050046 0x40409f87870262)) (q (w 0x4f409d80e701d6 0x30ec0cd81f28263 0x24ac30685e302f2 0x10bc04842a38c1e) (w 0x8c0dc82051036 0xa5408b84948123 0x1774330838b0bb6 0xa0411c816d0c2e))) (q (q (w 0x60404888510202 0x167c05b825d0d3e 0x21ac0db81b102ba 0xebc01181b91036) (w 0x178c30589571226 0x9943b340918c1a 0x178c04881791876 0x24601181b90c1a)) (q (w 0x1bc417836b0e85 0x38c64a41178102 0x24400b80791292 0x15fc60c8679040a) (w 0xa0414389ad0302 0x7b409e860b1226 0x6c40bc85fb18ce 0x21ac636817f02ba))))))) (q (q (q (q (q (q (w 0x8c21a81b91036 0x217c0728a168123 0x6e404885c90b8e 0x173c3f340918046) (w 0x38c072885e81c7 0x984048438b90fe 0x2db4549409184be 0x206c43587f118da)) (q (w 0x217c1c585251012 0x24412c43e781c6 0x178c49583e704ba 0x304098860d0c1e) (w 0x221440487f1022e 0xe2c29286770b8e 0x2463b380e310be 0x81440185c91831))) (q (q (w 0x202a08bc0910372 0x45c60c85c701ca 0x1dda098c0910372 0x10bc21e87a50282) (w 0xec44004205882a 0xd1c03c8a0315d6 0xf3c1f488d3028e 0x28c4238873306fe)) (q (w 0x2b243fe820513fe 0x20140ae816715ca 0x6e408b87570182 0x4c609884350122) (w 0x45c09880e5160d 0x20da098c0910372 0x171c3a2420592de 0x8644d3438b8e96)))) (q (q (q (w 0x9640bc817f0446 0x171c3f943e784b6 0x17243e144098ff2 0x171c439441f8d1a) (w 0x804465442590da 0x1166037888b10fa 0x12563f985cb0fed 0x1741d380330ce5)) (q (w 0x27c14981190236 0x269c33080b301d2 0x1bbc130816d0c2e 0x171c0d981b902ba) (w 0xff40bf81790c1a 0x183c2fa860b0c06 0xce03780c10276 0x67c1e780311449))) (q (q (w 0xcc12783e7002e 0xff430686010bc6 0x3064060806f0276 0x1d5c3bb8733150a) (w 0x2c1c0ab81590b8e 0x20143fd8117142e 0x6ec0dc815d086a 0xc6098813f0122)) (q (w 0xc601880e5022d 0xce42e85c910f9 0x1763b785c50ed9 0x2463a585c90e79) (w 0x2682071c0e310bd 0x1fe2074c8e1114e 0x3a208bc7eb0b92 0x31c02a4119945e))))) (q (q (q (q (w 0x4c606080548237 0x60431785e304ba 0x31a4019811711c2 0x259420f82710486) (w 0x82c10781f7042a 0x59c0988968849f 0x25a2149c031049e 0xbdc4a2411b8236)) (q (w 0xbde0b380310e92 0xbdc2e6871d0709 0x844018824f0526 0x17143fb424f83ee) (w 0x39412742938ff2 0x48c6018772849f 0x1e438d81430f1e 0x28c3198a630bce))) (q (q (w 0x7c405480ad0162 0xe2c109806f045a 0xac420482d503ee 0x1dba109c1db055a) (w 0x1e3c0a08af30b8e 0xb545b68212855b 0x2b42109c24f0062 0x55c0ac8aef0e26)) (q (w 0x50c38942f7827e 0x2b441068be2870b 0x238455c8177088a 0x196c49585e703de) (w 0x2bbc55e82850cb2 0x15444b38b07132a 0x61c121822f110e 0x93c10982b100ae)))) (q (q (q (w 0x61e10a803103ee 0x5dc0c08bb70889 0xa1432b85e304ae 0xad44ca825f157a) (w 0x2222109c495160e 0x804037876912b2 0x56417b8abd15a2 0x1254109813f02ae)) (q (w 0x15440728213960e 0x27d44be4243842a 0x2c1c33b867f09c2 0x16f423984f512b6) (w 0x90c52185530b76 0xc4117822d0162 0x1b4a121c187042a 0xad2127cb570c52))) (q (q (w 0x90c11f87d108de 0x28940cf4243830e 0x8bc1f3ca650563 0x90e1218167096a) (w 0x11cc12f851b09c1 0x13d450c8553048a 0x29945aa80a90162 0x12d4117822d0ade)) (q (w 0x38c10a896705d2 0x11be1638c22848b 0x23940bb8a5b12fd 0x1e2284c9690bfe) (w 0x142405d811b11ee 0xb241bc8365161e 0x9140b3821508de 0xa4a121c2430062)))))) (q (q (q (q (q (w 0x2b5402e806f0dde 0x242122c159027e 0x204037858906da 0x45c16a86ef08df) (w 0x142412687ca8a13 0xb5410a825f00aa 0x154424145098486 0x239228dc40318d2)) (q (w 0x142428d80330262 0x259416a82150062 0xb542378243022e 0xdac1c541318486) (w 0x2f6c040806f11f6 0x2a14559888a8a13 0xcca28dc07f0402 0x146c2a8c0c101b6))) (q (q (w 0x55c0ac8b850716 0x23ea2a9c409027e 0x43463c8a5b11f2 0x48c50689070ee6) (w 0x1a7c15686451686 0x5dc53180790e1a 0x267c05680b10146 0xad412f88fd0616)) (q (w 0x3940ed84090aa6 0x61c12181310a12 0xb22098c2150062 0x48660187730242) (w 0x61e1c581430a35 0x1e3c5b6838b00de 0x298c03c80d30242 0xa9c15581db0812)))) (q (q (q (w 0x90e5b68b0e8243 0x50c58d430b821a 0x146e5688aef160e 0x146c531844b1291) (w 0xc2c5b6810d1332 0x2c40518121053e 0x8bc00680a9015a 0x85401882a715f6)) (q (w 0x28e0988241050e 0x48643e85c710ed 0x1bc0a1833300fd 0x28e07280a28897) (w 0x103228dc13f0e71 0x50c44d4553885e 0xdb43cd458180de 0x59c040806f0392))) (q (q (w 0x203a2c2c0a308de 0x1e22e2c8030b9a 0x179c3d98b2b0e36 0xa1c018827f0cb6) (w 0x171458682150262 0x8bc4b480a9015a 0x90414f816715f6 0x2b62c280a30262)) (q (w 0xa940c081df0065 0x45c4b282870caa 0x200c2e4881083bf 0xcc553841e854b) (w 0x19540ef81810536 0x16140568117054a 0x4c41208287042a 0x2ffa056c0a301c6))))) (q (q (q (q (w 0x15bc520847f0b42 0xa7457d822f0162 0x2b4120896705aa 0x120a051c1310146) (w 0x2b6260840312ee 0x2c60bb8a5b0591 0x19242f484b30509 0x265c27041319282)) (q (w 0x4c436286d71766 0x5c23a82a50442 0x45c0c080e30062 0x1e446888588263) (w 0x1bc2c4845706a6 0x28c12680910f26 0x7d20efc48d08fe 0x77c343894108de))) (q (q (w 0x4c408b81810062 0x1c7406083fc8263 0x844048806f00aa 0x45c0c0813103ee) (w 0x19240588c3a8123 0x1e442286d704be 0x2e5c27a877f09c2 0x26f42a084730906)) (q (w 0x2c62608403015a 0x259405880910065 0x39408b803101c6 0x50c52f89328123) (w 0x1e2058c06f01d6 0x156400b413188ae 0x3943c981c883bf 0x2ecc2ea827e845f)))) (q (q (q (w 0xa6422d42418442 0x9042e24585853a 0x25fc5b78181050e 0x29b43d78b730956) (w 0x906107816712d2 0x83c2c4cb7316dd 0xc2450583148b43 0xd4c5a880e700f2)) (q (w 0x244c342828308ae 0x1cc0fa862d0c66 0x25a40c0824d0f36 0xa1c2e28241002e) (w 0xc43d7897f0b42 0x38c117809102ce 0xc5446881308483 0x2aec31983130d0a))) (q (q (w 0x28c018808103ea 0x90427a80e3045e 0x2440b389690302 0xc52098c48d08fe) (w 0x59c1848313081e 0x168404084de8b43 0x1b5c2f4828301ce 0x16cc2aa847309c2)) (q (w 0x8bc05180310b6e 0x171412084f501c6 0x138a26fc09102ce 0x4fc2b645a18daa) (w 0x5dc5bd80790236 0xc541648a5b182e 0xc404085a10626 0x145c27a80e3045e))))))))) (q (q (q (q (q (q (q (q (w 0x59c098897f0482 0xa1c26f41318122 0xd341be41318262 0x1b3c270437d841e) (w 0x137e0c0847503ea 0x25fc262837d093d 0x5c241808109be 0xc412084f50262)) (q (w 0x59c4b480e3045e 0x161461241318122 0x884539424182ce 0x1ba42ad80170b8a) (w 0x25fa1bec9690b7a 0x150c26f84830e3e 0x59c071803112d2 0x2c0a262c0910262))) (q (q (w 0x25a452d817713c2 0x115a28bcc1700f2 0x145c4bf81811216 0x131400b8c1700f2) (w 0x146422d837d086e 0xde4184858512d2 0x168418983150482 0x59c071822f0062)) (q (w 0x1712189c0910262 0x1e40bb811b140a 0x137c4bf8b670946 0x15cc2f180170906) (w 0x82c0f8845b0c5e 0xc4c2dd858903ee 0x90417e858512d2 0x4c40b380e30062)))) (q (q (q (w 0x4c412083050122 0x8842e2411b8122 0x16ec2ad82418a92 0x1c4400b86a909b6) (w 0x7c422d862d135a 0x38c01881f70416 0x20408d84f512d2 0x59c11781310b0a)) (q (w 0x46c27a85890122 0x59c09885850102 0x246072822f0122 0xeb208dc37516dd) (w 0x17745e084e50622 0x87c0c0817f02ea 0x2a14110824e8263 0x2440188b571136))) (q (q (w 0x202c2e78802845f 0x1e242e78780849f 0xc4e0a087568623 0xc5644285c710fd) (w 0x1a321bac0b704fd 0x47a005c00b0b9e 0x7d40f885670402 0x2b421bcc0910062)) (q (w 0xc40ac837d8162 0x19fa1d6c09112ce 0x259c07380f71252 0x1bc572838a81ef) (w 0x1bc1c544a3961e 0x136e14c84b4898b 0x1bc39e85cf10dd 0x824106800a89bf))))) (q (q (q (q (w 0x97c2ad81188a2f 0xae429386c90de2 0x121c4fd84e509c2 0x238423a80e90c5a) (w 0x173c43b40e98afe 0x173c418411990ba 0xf6400545199052 0x2e7c2648b590592)) (q (w 0x7142b681770942 0x136c018815309be 0x18a20e2c13f0122 0x714188872701d6) (w 0x88424180310182 0x154048824f002e 0xd2c21b8310838b 0xa144be87db01d6))) (q (q (w 0x18b426489130016 0x137c08c81f10f16 0xc40fb851701d2 0x5c110848309b6) (w 0x16fa1ecc091049e 0xd2c21b80f503ca 0xa144be831101ce 0x19042f389130e4e)) (q (w 0x1540608c0b0c8e 0xad412f82730016 0x5c11081c507b2 0x24412784db0062) (w 0xfac313807881eb 0x1b442ca8935079e 0xe0416484e1098e 0x2994239847f09ea)))) (q (q (q (w 0x253c5aa856f1206 0x3d6051803101ea 0x8ba0ccc3ed0331 0xc1430d84a3169e) (w 0xddc21e842f0122 0x2b4a0e2c92507da 0x5c0e285bf05e6 0x3d607a81c587ce)) (q (w 0x3d607a81c501c5 0x71610081471289 0x7960ac853b13fd 0x80408881430765) (w 0x8be04887f30e62 0x79411789190ee9 0x3d607a809105d2 0xba43ba81e5045d))) (q (q (w 0x8be07a829f0122 0x7c42548b7f15b1 0x5dc495890706f2 0x88413f86550cb2) (w 0x24401880170906 0x15bc18080b4860b 0x2c3c18240b5929e 0xc041558ae48603)) (q (w 0xa6405a822f050e 0xc0605180f5053a 0x2a140a188a90ead 0x24401887770e66) (w 0x50e07a822f053e 0xc043c380b10e85 0xa7c14380310286 0x1b4538414381ea)))))) (q (q (q (q (q (w 0x7e41308019017e 0x2a6c12e81f50a92 0x165c0bb855b03de 0x88401884c90942) (w 0x2a62036c2730322 0x139427081f904c2 0x46423a80e90d92 0x21b440e874500da)) (q (w 0x15fc04880310f6a 0x46205fc19101c6 0x225439e80e900da 0x24401880bf0b9e) (w 0x178c4c8805501c6 0x196432b892b13e6 0x93c005822104fe 0x2d400b84830286))) (q (q (w 0x167c04880a30062 0x3d414c829d050e 0x1c9c02a406d845e 0x88413f865b0bce) (w 0x93c18880b5002e 0xa1c04880a30062 0x3d414f8299053a 0x79403640a3845e)) (q (w 0x2ae4568406d8146 0x2db42f38aef157a 0x238417b8633132a 0x259c58384950062) (w 0x2ae2051c06d0122 0x2b4405ac37911ce 0x26545b6830b15de 0x2fe036809112ce)))) (q (q (q (w 0x2b44577806f0169 0x9e405f815902ae 0x11fc05181f70426 0x259c5838031091a) (w 0x1382051c06d0122 0x5d405ac4e51532 0x182c2fd89fb0c32 0x2ae414487b510da)) (q (w 0x2b4457e8aef0402 0x167c018815902ae 0x259c0c88b070cee 0x2fe0e7806d0122) (w 0x1ed430589fb0169 0xa241008ab908e6 0x2bbc55e8ad1176e 0x26545bd8b6d056a))) (q (q (w 0xc40fb81cf017e 0x64458386770b3e 0x1b4051844512ce 0x160456840a38122) (w 0x26545b68aef157a 0x259c583803105ee 0x2bba05ac06d0122 0x265405fcb6d06fa)) (q (w 0x2444b38b070062 0xeb457740e380da 0x2d405180e302ae 0x1b40488b0712ce) (w 0xa1c14f80be8147 0x2c1c4b380310146 0x27aa051c06d0122 0x82401640b58ae6))))) (q (q (q (q (w 0x7dc01640bf853a 0x2b4414e80310b02 0x3dc05a888f017e 0xb6048806d160e) (w 0x259c016899515dd 0x2d4036888f053a 0x1864098402d8122 0x17ec13486ef03ea)) (q (w 0x1da44fd892b02da 0x1ed4436881d1112 0x7f4100860b0c1e 0x1bc2c08ab90512) (w 0x2b4457783ad157a 0xb409f815902ae 0x167c018888f038e 0x2c1c33b849512ce))) (q (q (w 0x24400b80b500da 0x36c03c402d8146 0x259c24a813d01a6 0x162a051c09100da) (w 0x2b44051808106d6 0x196c2f387271572 0x259c0188abd050a 0x12540168b070442)) (q (w 0xb6048806d15de 0xb2051c29f1329 0x2440368967156e 0xa7414c888e805b) (w 0x263448a856280db 0x222c591880b0ed2 0x3a60a388a881c7 0x14ac0ff81811629)))) (q (q (q (w 0xa3428481f10ada 0xa141418221042e 0x183c48989fb1256 0x204407587270c16) (w 0x38c06085c70f82 0x102401882ad12d6 0x2d0c3c78315084a 0xb404882d503b6)) (q (w 0x8840ba84e081c7 0x319c3e682850b46 0x2b8c2f085fb0d72 0x1b5c0c0817f1226) (w 0x1ed440e888b0c16 0x2a1409d8a9f0ada 0x51c0fe820103f2 0x13144b580e90182))) (q (q (w 0x109418a80e30716 0xc4048802d0812 0x2ef42c88b30805b 0xa1c11082b5002e) (w 0x17ec63387cd050a 0x2b8c0bb817f023e 0x182c489802d0ada 0xc640e87b50276)) (q (w 0x11e423e84bf0241 0xad435c86cb1776 0x85c12f80170bc2 0x79c12e825b0442) (w 0x1ed44458031035e 0x7f410081f9150a 0x15fc01684d903ee 0x178c1c584250812))))))) (q (q (q (q (q (q (w 0x131409d860d141e 0xdfc19b805e8063 0x18540868c030be2 0x325c200825f04c2) (w 0x171c40e8c6d011a 0x17d43058913084a 0x24ac0f9817902ba 0x6c4262813b0c1e)) (q (w 0x51c01880e9036e 0x2461c584090182 0xa0423e828703c1 0x17ec33c8c67002e) (w 0x31b4200825f04c2 0x13640d880911046 0x244c212857f005a 0x6bc0ae860b135a))) (q (q (w 0x4840bf817901d2 0x24ac01881f30302 0x304262813b0c1e 0xc6204838b028e) (w 0x24640585c71021 0xc60488b6d0061 0x38e0bc826504b5 0x26c2018c03112d5)) (q (w 0x2d9400b80790666 0xbf40cf855b04be 0x249423581991806 0x13ba07ac415085e) (w 0x144403c82870dc2 0xfa403488d30dfe 0x3d451884710592 0x1f3c52d837e8263)))) (q (q (q (w 0xff40d78177027b 0x1c2439980c101d2 0x128c09887e1150a 0xc405181e515ca) (w 0x1f3c16440e9805a 0x8042258a31035e 0x36c394874d01ea 0x29f407487570ed2)) (q (w 0xb401881e50146 0x8e433c403181ca 0x2f3c12c8281002e 0x178c07589850362) (w 0x1d5c3b28913135a 0x5e40c0860b0c1a 0x1fc1fe871b0b8e 0x1e4199806f0402))) (q (q (w 0x1ca43a6876912d6 0x1d643b180db0e9e 0x15fc01684d90eaa 0x3940ab8159027e) (w 0x226437c407f8062 0x3a601684d90cf2 0x12142a48c2d0e4d 0x38a07ac2210916)) (q (w 0x3a60748179114a 0x2c3c1b1875d0591 0x15fc0ae81af01d2 0x3d4110859f091a) (w 0x7140168bcf002e 0x4c6100828d0512 0x26b40d882610cf1 0x71403784010546))))) (q (q (q (q (w 0x1dc43c180c30c16 0xccc03c802d09b2 0xbcc64440c38442 0x163402c84150287) (w 0x5e40bf86050d2a 0x27dc4a6865b02b6 0x5c07a82210262 0xb2202cc02d179e)) (q (w 0x10bc5d8813185e6 0x30c07580588333 0x55c0ac813f0afe 0xaac2cf848d00fe) (w 0xccc0168bcf002e 0x277c46440598062 0xc2420a8ac1005e 0x9b44ec8393079e))) (q (q (w 0x66458088010712 0x6bc28d860b12ae 0x1643bb81c500de 0x1fc0ab8159027e) (w 0xabc0168bcf002e 0x166018833300f2 0x8844d682610bd5 0x182c31f861d0cce)) (q (w 0x21e43c485d11016 0x105438a40c3827e 0x1cec305838913ba 0x1cac0cc872701d6) (w 0xccc06180590e66 0x15fc22e84d900f2 0x3940ab8159027e 0x5c2cf848d00fe)))) (q (q (q (w 0x166018802d179e 0x186c26389251911 0xc4155805907d2 0x261c00b4059805a) (w 0xcfc2758b7508e6 0x131c2ad82c9068e 0xabc30d80910b32 0x19e2061c3e901ca)) (q (w 0x27dc3e08261051a 0x3ac1108aa90c7e 0x61c3be825c8333 0x5405b4187805a) (w 0xb2c3e68911036e 0xe0444583bb0522 0x26142ac820103f2 0x5c23e8187042a))) (q (q (w 0x1e42c680eb0332 0x24d407180c30122 0x183448989ad0bc6 0x1e3c060813b0c16) (w 0x164212838b098a 0x15fc01684d9091a 0x3940ab8159027e 0x24202cc07f0062)) (q (w 0x1b2c25f84790442 0x96c11985e10d72 0x7e42f18a0f04ba 0xff430687b503fa) (w 0x11640c0813b0b8e 0xe2c26281210182 0x24601684d9084a 0x612061ca8511b9)))))) (q (q (q (q (q (w 0x226434b86f90c86 0x30c11080790712 0x2417740e3961e 0xfa45b282f50c36) (w 0x1a1c41c88268243 0x309c090889901c6 0x5c15780c302ae 0x16404882ab07ce)) (q (w 0x15fc09f80e500fe 0xc40ac810d161e 0x10bc0df813081c7 0xaac1f3848101c6) (w 0x15fc01680590122 0xc40728159027e 0x2a24299405980fe 0x1f9458984930612))) (q (q (w 0x3ac0168481026a 0x1cc41008385035e 0xac2048c7ef0fc2 0x27a071c56f11aa) (w 0x2f411280b3071e 0x86c140409f81d6 0x27c3f440b38512 0x1f8c2468a290122)) (q (w 0xe140db81b10fda 0x1cc410081f30fc2 0x2d32048c0171492 0x50c21c8925098e) (w 0x2443f782af0556 0x241c07180170166 0x183c48985e51256 0x24cc075860b0c1a)))) (q (q (q (w 0x10243ba8a490fc2 0x4fc01680590fe6 0xc4072815702b2 0x51c3fa403180fe) (w 0x3940ed40598182 0x9a45c1407f8062 0x2b44060846500b2 0x55c3a38495157a)) (q (w 0xb415a813f02b2 0x2bbc0a084648123 0x19fc21e80c10202 0x2e3c52185bd092a) (w 0xb4048825f0492 0x18ec583409f8532 0x27e14c802d013e 0x18ec05ec5cb0ed1))) (q (q (w 0xc4016809f0eda 0x142c08d409f8532 0xc43b685cb0ed2 0x2fc2071c299005a) (w 0x27e03f809f02e6 0x51c1498a2d15d9 0x2b5402e829304d2 0x223208dc03106f6)) (q (w 0x55c122878d04a6 0x4864488293027e 0x13ac27683090d79 0x3d449d86788263) (w 0x244c4d682850362 0x2af40a084610c16 0x5c110891915de 0x2c1c5f1847d0182))))) (q (q (q (q (w 0x38c0bc8181088a 0x76c356849500da 0x27c0bb815b01ca 0xb401884d90462) (w 0x38e0868ba0813f 0x24ac2348af703e9 0x2e7444c860f0d42 0xb45688a7d00de)) (q (w 0x50e24a84450302 0x38c0a18159017d 0x105462c8b07184e 0x16fc217867f087a) (w 0xb404f888f0a26 0x2f4a036c03100da 0x1d1a05fc02d17fe 0x1b405f820b053a))) (q (q (w 0x7d2036c09f005a 0x6bc110811b0242 0xc245a284ef002e 0x183c495890706a6) (w 0xa4c15a813f159e 0x9d457684d500ba 0x82c1b4820500e6 0x1ad4287837b15aa)) (q (w 0x1b40ed802d013e 0x257c56740bf8062 0xa4c4c48a7d0612 0x2b54039802d00ba) (w 0xda410280bf0536 0x1b40ed86b506f6 0x4f202ec031013e 0x35c003818d0386)))) (q (q (q (w 0x1a41e583c50156 0x694048406d82de 0xc402e807f02ee 0xb94497858a8123) (w 0x27b4036409f8596 0x27c59785790aee 0x17403f8b0902e2 0x1b6045802d0062)) (q (w 0xe2434d841513b9 0x5c2bc867f0202 0x11f40778bc6813f 0x2440368079013e) (w 0x3040a3813b0c16 0x2c24583816f02e2 0xc402e807f00de 0x2f43b6406d805a))) (q (q (w 0x1b45b68ad08123 0x1fc58484950122 0x1b6018802d00ba 0x56c0d8828901d1) (w 0x1bc4ac80f502fa 0x29f40608059128a 0x167c48c810115de 0x2b440fb8091091a)) (q (w 0x125458380170442 0x6ac59885790cfe 0x1b410681710346 0x17403f8b090062) (w 0x11444a84059805a 0xa0400b821508fa 0x182c0d7891313ee 0x304037813b0162)))))))) (q (q (q (q (q (q (w 0x2b440a682ab01ee 0xa1c24a8091160e 0xc402c829f15de 0xb402e807f1612) (w 0x14b424b405996da 0x1ec30c83fd08f2 0x6dc0d880b70bf6 0x8840c0802d09b2)) (q (w 0x1d40fd80b680db 0x1b40fa88e100f6 0x222441088710f7a 0x24ac130826904ba) (w 0x183c23285e3141e 0x1c9c0a080eb0c1a 0x12540608b070302 0x1b455b8aee80db))) (q (q (w 0x111403f805d0322 0x39404880590062 0x2f5424040318062 0x75c27784ed0682) (w 0x16c42da82b50356 0xc416a85751292 0x1c8a02cc599005a 0x246a02cc0590996)) (q (w 0x2e44578405d84be 0xc4237406d82ce 0x231420b8b2480ff 0x9744728645035e) (w 0xb22048c181005a 0x107c105850f16e6 0x59c5c5802d00da 0x26bc277406d8062)))) (q (q (q (w 0x93419f807f0f96 0x59c08b80c10302 0x1b4286803100aa 0x104452c406d805a) (w 0xb40b3806d0066 0x11cc4d9406d8062 0x167438f855b04be 0x27ba04fcac10b2a)) (q (w 0x11cc61740b1854e 0xd0409f84eb1146 0x2f9402c8b591286 0xbc2ad800b053a) (w 0xb1c28880b10b32 0x93c110809f1582 0xb540168bcf002e 0x1b417480550182))) (q (q (w 0x88404f8bd50062 0xb540168bcf002e 0x1b417480c1049e 0x2a017c03100aa) (w 0x12f42cc8a4704e2 0x16601882d5005a 0x31446781d909a1 0xe241ff834b086e)) (q (w 0x152c1c083c500f2 0xb2c18887df002e 0x125c24c872708e6 0x190446285e7135a) (w 0xb412e86450c8e 0x60402a80c1049e 0x156c174802f0232 0x1b416a80590aea))))) (q (q (q (q (w 0xd2a04fc4ab0062 0x76420a843708d2 0x77400583110612 0x179c34482730e4e) (w 0x97404f86470b3a 0x15bc00b84810442 0x4640c080590aea 0xb5412780c1005e)) (q (w 0x154016806d05d2 0xa74034402f8062 0xc416a802f0016 0x1661838ae08017) (w 0xa642ba85970b76 0x2d6c017406984e2 0x1be446d88ba80db 0x11cc14f85490622))) (q (q (w 0xb540168bc70b7e 0xba412782210182 0xec41a5409f8062 0xb423984e706b2) (w 0x2c603c80170062 0xb441c088cf0a31 0x5441db86270696 0x60412e86470d2a)) (q (w 0x1e4058849f0232 0x27c28884210ed6 0x163c2b780170442 0x30412783cf0ab6) (w 0x9cc0b7805505d2 0xc416a80690016 0x27e036802d005e 0x27c2cb80590b71)))) (q (q (q (w 0x1a4005827300da 0xbc018802d05aa 0x9c429c85968017 0xc40b383f3083e) (w 0x166016800b0a1e 0x25dc2cb8273083d 0xb428780590a72 0x166018800b02ce)) (q (w 0x1a609f8b930e39 0x1b645c836d1185 0xe5c036824d0e39 0x97410a855707de) (w 0x125c36288db0c92 0x30401784ab060e 0xcc0c0847300aa 0x45c01680f108fa))) (q (q (w 0x1b6018800b02ce 0x24204fcc1f0b2d 0x5c5e3822100fe 0x130403680330902) (w 0xb402c809f0956 0x59c08b80c1054a 0xce01880550016 0x1fc0348b9b09dd)) (q (w 0x15040fb82a911a6 0x15408b80c1005a 0x14f42b540558062 0x164c2c780550a1e) (w 0xbc00581670066 0x2045dc400b805a 0xce0088aea805f 0x241c0f88af706a5)))))) (q (q (q (w 0x7dc37c86f51282 0x1d1c3c981c90102 0xb458485850a16 0xc4005896712ca) (w 0x156c120896880ab 0x116c3888017171e 0x2c242c287470416 0x259c01689650a16)) (q (w 0x15602a80310016 0x20402a84730261 0x1d1c0fb87930392 0x25942858b090b0a) (w 0xc40058967005a 0x1d1c1058bc680ab 0x25944b380598a16 0x329c01680310016))) (q (q (w 0x2c4b28967005a 0x211c277406d8062 0x1e6c0e486cd00e6 0x1b144a0824d0f26) (w 0x29b424784ab092e 0x259428589c5041e 0x25fc0c08967005a 0x11cc018800b12d2)) (q (w 0x169203fc05500da 0x120403f87470e22 0x2594285805500da 0xb4018800b12ce) (w 0x17 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,85315250616272510975353303243905340398944906427613190),(2,14794586003383372562438),(5,1056815),(7,111829881506892948957519927),(8,1094496220117393614),(9,1053922586415644778),(11,1982578),(17,46),(20,1008926727482908696),(23,10551947481162623344662),(25,76473745663678469111472334),(30,3367548648892260790728930442054176270729756678),(34,123709622509592),(35,66498963705985443386523794),(38,120409946185867),(43,1450038),(44,1139543212648317116),(45,2973983),(46,1121528812863586361),(52,1085490668116574241),(60,1753174),(68,117269494126184688160931874),(75,8855491120847081283680),(77,10134634635),(78,576511335945879578),(80,8117414168128933568652),(81,139103321718941),(86,9298280541963685781685),(87,133605830647955),(89,11585073224685896048666),(90,1139544312495554741),(91,2028404386284037923462673126735878),(92,14161445013),(97,8855473062463609888800),(102,11437373171306787553299),(106,118477903405421912725274630),(108,1753239),(109,15101255704),(114,1974497),(118,1058472919313989746),(120,1121530463943221474),(121,126035128894307208792604731),(129,309521584070553912365539541018),(130,113259361779727),(133,1117015861480914994),(134,1843407),(135,4722911482202137485337),(142,1094495120471548039),(143,1080990361922691111),(146,76472675437228434505547921),(147,119860592492571),(153,1058470171944542347),(154,129207784661199),(155,157232310468630),(156,157232310468622),(157,157232310435854),(168,12618090910408166268950),(170,1121520015696437393),(177,91819019944070),(178,94018043199622),(180,124804368777350),(182,14905419600110310195234),(186,194621209362531),(196,10847144907794660253702),(197,11693395901397533929811390012770551132068507861026),(199,11275657350),(203,1188999232510689289),(212,1099011914909565142),(222,13355924648406880313355),(223,1139539913509396685),(224,1585337444088905816),(225,11544125578),(229,103365905481785),(230,1414190210337841178),(233,21270183498708504413061611276277768226),(239,124258908258418),(241,1139547611231650008),(257,1288072927291637782),(270,1558366973212639291),(275,11289920813158069854226),(276,282270278373146871828672757766),(278,12081062034),(289,123708882935823),(293,4722776342875020197913),(307,11585037196439035723823),(315,9335174031207529119901),(336,544997684231733304),(345,21270183513565901759080624585122897954),(353,12027736546106740891654),(354,14794739153262386675778),(359,57491443542417847953778846112267059206),(363,15052930516600733884422),(364,129207784521866),(365,12027736550504451858438),(371,3383424),(374,73450914556265487358607560),(376,8486466158039661658246),(380,316946805495310697931886174222),(381,1094503917570711699),(393,3892584477),(396,12175256455500821782538),(397,12175328513094859710474),(398,12175328519691929477130),(402,9298280541962477576307),(406,12987052816778924777545),(407,1017933926738837618),(409,1753111),(410,8634058125027579117706),(414,15200626076826045120544),(417,100955858448327420265365521),(420,563016481593196636),(423,121510733349021),(424,8966104026902922125513),(425,183623744045070),(426,183623744012302),(427,1932087675817869326),(431,1585337444088872992),(432,8966158071747785187532),(441,7627107077052457967525339045756980),(442,427411269541433626037819477481425268195334),(449,9298240006267967611082),(451,1585333595798175776),(456,12470404365078758055954),(458,846853145309220564801958363154),(460,594280740356400289279742697504),(464,8929210537655118545042),(476,1540279456911474710),(477,1540278906820018198),(478,1558295504352788506),(484,94909310618605151255388186),(495,16617317561419301641822431885672923142),(496,14942159963120948363279),(497,5756032739715620012054),(505,136905439977641),(507,1121523315976560841),(509,70370891841550),(513,9298280541963685781730),(514,133055739748507),(517,8117553796213210980506),(524,1010197761372883686389249736729),(526,576514084724539421),(528,136903762043084),(529,8302021240799134081227),(532,13891977231),(537,1139532216458207382),(538,128646484713515),(543,1585329197751664672),(544,1585337444088905760),(545,563016481593032760),(548,12987052816778052313120),(550,12765628834750780792858),(551,4722803382613182726166),(553,75264598438096210168004755),(554,916142128071627735384957280306),(555,1504258906229694478),(560,1288061931168702486),(561,1013431426891849943),(563,576491542320398358),(566,70375254491168),(571,194620672491619),(572,194621209395299),(573,1288077325875019802),(575,15705358563),(576,16242229475),(577,16242262243),(584,4722848401019082522671),(594,74962367014719950362837190),(601,767614100285683728870908674075),(602,9335174029561348718773),(603,10551947481162623344672),(605,2535600816102142132265419658395682),(607,891425031574052344718489354278),(614,4722830402015615115286),(615,1085494518957547689),(622,116009685147786),(632,10552672637123050078222),(638,986399382491603098),(640,136345952133174),(643,6510034977),(650,4722911466257004249113),(654,109411771653779054783848495),(656,9298244509318174343337),(657,113260167282721),(663,10134634639),(664,103367400792108542871592982),(671,14020088512500852293692),(680,15099944983),(681,1139534415481421978),(687,576527280542253112),(688,3539072),(690,1085496717980852429),(691,1035907082286850064),(692,118761685926067),(693,76171514199765411257778348),(696,1121529913650462901),(699,1139543761732968663),(701,1094503917571096746),(705,3440768),(710,188030850195478),(717,75264635376620903683735703),(723,14351864157160289263626),(724,896344759624742151614636867626),(736,79168528375824),(737,3408000),(745,14351864145614343323654),(747,14499438098204019736582),(748,14647012050793696149510),(750,14942159955973048975366),(751,15089733908562725388294),(753,3449143),(755,3514655),(756,3547451),(758,9777071615334374522886),(759,2203913),(761,3350797),(763,3514641),(764,3547409),(765,14315123789751604543522),(766,2312459644815663473045342135779342),(767,16624574905800796888285198),(771,3506304),(772,3383583),(776,14020088508102268911676),(783,990912328437547147),(785,576493741612023834),(787,1540279456911474743),(789,3383599),(792,4722830383870988599310),(794,3473536),(796,1657395039200321581),(804,3547447),(806,297135834677144667480610062360),(814,1012735900356279738309762277394),(818,4722884429266077171738),(820,1058466322848489614),(822,70370891874326),(823,70375254458400),(824,15052993570294320398402),(832,4722884455657577693222),(833,9335142496116680646816),(834,3514703),(836,3514715),(838,1008905284121591904),(840,2842967),(841,4722884429816101527578),(842,3514711),(844,576524531696156754),(847,1396163716999209010),(850,1035908187906162790),(853,130306826453197),(855,1288149350664634390),(861,1094503917571219660),(864,8855450578560132645025),(873,1288149350664634382),(878,65894057876144377401966614),(879,9150548910051005161487),(882,21270183481367067735327128900281384994),(883,66528037625904),(891,968387732626915470),(893,563003285842886688),(896,576509136654090295),(899,9335174031209609765079),(901,1062978719844090062),(908,1950089428668301334),(909,1288077325875019790),(910,15033565217),(911,127558852821160),(919,15089733922307694616582),(931,1139543212648005808),(942,1139539912234213546),(949,1121523864255914168),(953,123709890822301),(956,68727060914224),(968,127006881923177),(969,1974479),(971,80273610948662),(974,28455182449),(976,113256207859745),(977,4722830383871055749134),(981,9187573052624592257192),(987,563012083009732650),(988,1504245711217672239),(989,98967590600758),(991,14832722120),(995,126450682748951),(999,15772262570),(1001,136904298930383),(1002,120960977551507),(1003,3247018808625516978190),(1004,103915124400182),(1006,76171292834334579537576138),(1018,1771099121151471960081),(1023,1117015867252219962),(1030,126458870415393),(1039,542264285573855104046893105174),(1042,576487143736950822),(1052,100953792421997815033094158),(1053,1693423836756484184),(1054,1666464917665529957),(1055,91276150149420264703877134),(1057,1121528813870317752),(1060,576514084724908064),(1066,1035945575932190859),(1073,113813212414094),(1079,1080943082922696719),(1085,576504185160384529),(1088,4868332945538872244789372994633742),(1097,1094495120471548102),(1099,15975281214589264601102),(1101,1771099123350495248398),(1102,1777868),(1103,130306021081230),(1104,1360149213027319825),(1109,1288072926284922897),(1110,133605831098514),(1111,123151745507355),(1112,1094503917638443206),(1113,73450914551754191149842636),(1114,576527279736946744),(1115,126458467762203),(1116,10552519474048621871126),(1117,1288061930967343126),(1118,7600761190282103619606),(1119,9298276039463637147858),(1120,119853277724705),(1121,10552519508133482332182),(1122,3481959),(1123,576510784042172438),(1126,136354475982937),(1127,1058466873409683663),(1132,1695889),(1133,3547423),(1135,8966176092743297212554),(1136,11142297321521979711530),(1137,1008876691717881882),(1140,1288079525166710798),(1141,119310904770702),(1142,1094498968963571858),(1144,11142315338119512449038),(1145,1121520017106231513),(1147,14430052502),(1152,1013430877135569050),(1154,3514721),(1155,3481935),(1159,707150362641645626),(1160,127008761233542),(1163,85768417001505),(1166,1040449725315743886),(1167,123709890977999),(1169,183623744012335),(1170,139103322218696),(1171,1139531116141191322),(1174,1396217593001721878),(1176,8855486620552029077654),(1177,1288061931168702478),(1178,3449175),(1179,1288072925815160849),(1183,14630174747),(1184,3547439),(1185,139103053766856),(1187,14315123807345938333762),(1189,981897977055002656),(1191,1139547611231699122),(1193,1058469622188753101),(1194,34155733468823776454246414),(1198,1139547611231748312),(1200,11142090152090762821673),(1201,8523382168583599734931),(1206,9187564045425672847533),(1208,57495520299320238845096499909224529946),(1209,127008761233447),(1210,70370891874318),(1211,136905507012789),(1214,11585037213481465954351),(1216,70370489188366),(1217,126454307012635),(1221,138554573168812),(1223,16644513965),(1224,3449203),(1225,576514084792107040),(1229,1035947767102824487),(1230,1117024664621220021),(1232,108203104088588605979025455),(1233,1117016417008984224),(1234,8633778867208884707382),(1235,2170465435547780508135207559380998),(1236,4722848400468722704410),(1238,3416435),(1242,11142315338119445266446),(1243,1008872843427389495),(1245,1040449725315375251),(1246,76171219020334487643259057),(1247,11544125583),(1248,16174932172),(1249,1040450824827379878),(1251,13208332681418425950255),(1252,12765664862997775466522),(1253,1058466322848465038),(1254,139102986379445),(1256,1035946675981140174),(1258,5387070839946763231283),(1259,1040455773166624934),(1261,927808048926761015),(1264,123155772473377),(1265,1612398074918617126),(1266,986402131404865678),(1267,13651108582383788974135),(1268,1139531116342493384),(1272,1040455773166624902),(1273,3481963),(1276,9150666051479267508358),(1277,3416427),(1278,1630433370859986986),(1279,1121520017038639249),(1280,79171347234849),(1282,11437499272096353927190),(1283,1058466323049865370),(1284,133055538454729),(1285,1094495120404332698),(1286,1013430323420307610),(1287,3449191),(1288,1040449725315760270),(1290,123709890977992),(1293,118211594494102),(1294,120410617782426),(1295,1040449725315334286),(1296,123709622509772),(1297,968389382498336903),(1298,136904298930380),(1299,8634067138824441004115),(1300,2089335797133173826439968242941962),(1301,1121523865061097589),(1305,1288055334098911249),(1306,1094498419207758029),(1307,1663176),(1308,132506990739601),(1309,3023201),(1310,1094495120471548054),(1311,91282533493029285021474830),(1312,1139547611231699154),(1314,1585329197751697440),(1316,9664118799),(1317,1288077323928805393),(1318,1540297598853333017),(1319,62128917250080),(1320,1932092074401251350),(1321,576524531696025650),(1322,199018785882147),(1323,1288072927291588630),(1325,15503794342),(1326,1099011915513651410),(1332,576490992228941846),(1333,576519582752784426),(1334,132506990739625),(1335,563013732679901244),(1336,29922832695026112912244742),(1338,12987016787981905813536),(1339,15101296785),(1340,2914918868503589240846),(1342,10470162465),(1343,1040449725517127830),(1344,12765709902292852490266),(1346,1080943079298834479),(1349,38689205292378636128141344),(1350,1053968764360220726),(1351,2482304),(1352,1040450275608510671),(1354,123314123386405015691821122),(1357,11437499272096421175334),(1358,131956025983003),(1359,238046415077390),(1360,9298280541963685331113),(1361,127008761372879),(1362,1044962121573064870),(1365,12013723782),(1366,13060772240176380764199),(1367,576517382991372302),(1370,576510784042172430),(1375,127008760782983),(1377,101166680875153),(1379,10470252679),(1380,113253590360079),(1381,1040450275608436886),(1382,1950088878576943126),(1383,10551893424772149936153),(1385,1941704),(1387,4464503924086947323918),(1389,1035951066040360999),(1390,157240296472590),(1391,75264598447103409489789108),(1393,11585118260682304167978),(1395,100953386305333496042348558),(1396,1288082823701569558),(1401,131951865233441),(1402,129207784546474),(1407,1012721393541574235948188811274),(1410,10469777441),(1413,127000640020519),(1414,15033663521),(1415,113259361722383),(1416,576504186167099414),(1419,113254932602903),(1420,14630469655),(1422,9150566894760553275417),(1423,113260167282715),(1424,123709823844509),(1425,131951865233435),(1427,1008926171889139744),(1428,1657386792527921249),(1429,1094495120403939478),(1430,1504255607157899278),(1432,1094503917638443174),(1433,98968060395691),(1434,85768014315547),(1435,9298140911124588765262),(1436,1080977167783157775),(1437,136354072559643),(1438,2068998919981883390543564107759622),(1440,224308023312483),(1441,136904298438801),(1443,118761684885527),(1444,9298276039463032750258),(1445,118211594018951),(1448,1504261105521385486),(1449,139104060407965),(1451,14631010331),(1454,576527279267176480),(1455,1053928084376207393),(1457,3892764695),(1458,1089990971088363718),(1460,8929264583050610270409),(1462,1843345),(1464,475159),(1466,1094504467595583690),(1467,91277847448039477437923375),(1468,4722848401019082498074),(1470,1121528814205984944),(1472,1058466873409249419),(1475,1085496717980950733),(1478,1117015867320320150),(1480,136905506881717),(1482,1612345298024603689),(1487,127008761258150),(1489,1040450275608019079),(1490,136354476007629),(1491,11437526291493953937430),(1492,1558295504352788539),(1493,599230686903766729117231480854),(1494,1932092624492707862),(1495,1080949679992872993),(1496,8929282601297611768013),(1497,13208386729564038815782),(1498,1058466322848104590),(1504,13355929156955920621615),(1507,129758144512172),(1511,1139547611231772903),(1512,127008761233547),(1515,136345415245882),(1516,963883576465236046),(1518,75264487757631218289139880),(1519,1094502817254269082),(1520,138553095847963),(1525,85765866831899),(1531,113253321924623),(1532,10403111046),(1536,103367622207080622914215958),(1540,1135044011537260713),(1541,11437499272096421175318),(1545,1017924577869512728),(1546,98967590600728),(1547,133605361377481),(1549,927840490828922958),(1550,1035941169227751463),(1560,1053928081825685531),(1564,1040450275608486038),(1569,1040450825364299918),(1570,1819518574713471015),(1571,1008919572671488015),(1572,5111721883151214662629129322659985),(1577,12765583798204147130397),(1582,8117414155484147122321),(1586,1914089222441812010),(1587,14351864159359312551942),(1593,117654254460986),(1596,119856431841313),(1597,123709756252314),(1601,8264992619920727711840),(1606,1116971880478416921),(1608,601709891971112877298493800648),(1609,1094495670428688586),(1615,11437526291494759424041),(1616,2312459644815663563120083932143648),(1618,203417369329699),(1619,1139543212648317117),(1621,1058466322848481434),(1624,8929206034605582499975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209313 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a016c07108ad 0x2044ba400b8016 0x56c2ff40318016 0x29a202ac15d02be) (w 0x2c332822103da 0x1c623e857080db 0x7b42fd863904fd 0x302c12e8c67032a)) (q (w 0x1e7c4188b1700da 0x20403d88131056 0x1b8c5fb82210462 0x160c2f18ac905ce) (w 0x84400585610bd2 0x5a03fcb0f002e 0x8ac00b4091872e 0x2c62b98016813f))) (q (q (w 0x5a05ec555002d 0x11f400b40bf8aae 0x38e2a18482818b 0xd7a074c54f002d) (w 0x2c2c340ef8016 0x3de1ce801681eb 0x14d208bc39b002d 0x2c2d741198016)) (q (w 0x48600585aa8237 0x702098c00b0881 0x2c2d6413d8016 0x59e00585368287) (w 0x5a0bec00b07f5 0x150c24041859416 0x6360058992830f 0x119a0ccc00b1515)))) (q (q (q (w 0x2c28a419f8016 0x6ae00587008347 0x5a0e0ca35002d 0x150c5b241c5917e) (w 0x75e45880168393 0x157a0ecc00b05cd 0x2c2b041db8016 0x786005858283bb)) (q (w 0x181a0f2c00b0b85 0x2c31a41ef8016 0x816005866c83fb 0x2da2105cb75002d) (w 0x224c00b420f8a86 0x89638380168427 0x5a115c5431411 0x150c5d841a98352))) (q (q (w 0x9062528016845f 0x5a122c351002d 0x3c400b424d91da 0x93e005866e81e3) (w 0x5a129c7dd002d 0x150c20242619166 0x9d6005868084db 0x5a142c00b0d31)) (q (w 0x2d2400b4289929e 0xa4e1768016851b 0x11b208ec11d002d 0x2c22742998016) (w 0xa8e2a18c08853b 0x5a152c8ad002d 0x305c00b42a997be 0xab659580168557))))) (q (q (q (q (w 0x5a157c00b0921 0x2f3c00b427784ee 0xb5600583728563 0x5a173c00b0dc9) (w 0x2c41242e98af6 0xbbe005883a85db 0x2c42179c00b0f45 0x2c42442f58016)) (q (w 0xc06005862285ef 0x1a4a182c00b10f5 0x297400b43078016 0xc4664880168617) (w 0x22f218ac00b1169 0x2c46343378016 0xd062a18cb0867f 0x5a1a3c5430aed))) (q (q (w 0x4400b40af815e 0xd2e00586308023 0x5a1a8cc93002d 0x2c04e435986c2) (w 0xd7e00586dc813b 0x28fa1b0c54307e5 0x290400b43738016 0xdf64ae801686f3)) (q (w 0x2a3a1bfcb91002d 0x2c33243858016 0x92e005824a8717 0x13321c7cb31002d) (w 0x25dc00b43938016 0xe6e0058a6a872f 0x207a1cec00b0839 0x2c4c043ad8016)))) (q (q (q (w 0xe8e2a183a28763 0x294a1d9c5430d05 0x2c55743b78016 0xe862a183a087b3) (w 0x5a1f3cadf002d 0x2c4d443ef8ae2 0x43e005810e87e7 0x2ad2085c00b0215)) (q (w 0x2c4a543fb8016 0xffe0058b2687fb 0xbe2200c00b11c5 0x1eac00b42f98016) (w 0x102646f8016880b 0x5a208c00b16f1 0x1aec00b42fb85f6 0x10762a1883c882f))) (q (q (w 0x5a20cc00b0831 0x78c00b441f8b36 0x109651e801683c7 0x10e600585431755) (w 0x2d72220c453002d 0x2c0c544458016 0x74e00581d28317 0xf8a159c00b0565)) (q (w 0x2d400b400b8016 0xce0198016816b 0x1fa00bc071002d 0x11d463240718a86) (w 0xf5442b407f83fa 0x9d440343e39096 0x314c3c6444b9012 0x12b45d9444f90ca)))))) (q (q (q (q (q (w 0x201c4d087e088a3 0x8840cf44539012 0x116611083f288af 0x1a24482832d059d) (w 0xdc439842cf83de 0x36c5108775029a 0xdc45248932829b 0x28840f785e7029a)) (q (w 0x1fca0a6c7e10eea 0xf3c127432d949e 0x5343f5814f08b7 0x8120a6c7550eea) (w 0x764353414f8666 0x5360a6833288cb 0x7bc2f388bb0fc1 0x5360a687750eaa))) (q (q (w 0xa1202bc0570569 0x1fc41d38bc708e6 0x29b43f98a6f0976 0x1f6429f812109ea) (w 0x55c02b82870536 0x3d4255875504d6 0x76412f87030e1e 0x1f8c3ca855d0886)) (q (w 0x1f9207ac14d079e 0x292c49b80e70816 0x1fa41c081550e62 0x179c34a81510772) (w 0xccc21d875503de 0xfa451283ed00f2 0x5341e780f50fee 0x5f43e9810481eb)))) (q (q (q (w 0x51c0a683ed02aa 0xfb40aa83330e62 0x5563aa814d07d2 0x39c102813f0765) (w 0x5441c087e9081a 0xccc0f78695149a 0x1d5421e83cf00f2 0x3d43fc81550fee)) (q (w 0x3d43fc8347029a 0x53649a81e081eb 0xfc4e4415182a2 0x55610a80be807f) (w 0x1d545b681470e61 0x9ac0a487ea84d7 0x30e4199426b8eaa 0xfec3f043478176))) (q (q (w 0x9ac3eb43b984d6 0x1cc3e2440b80f2 0x1cc1dc87e880e7 0x2db4398810d0fca) (w 0x1fbc4a984168773 0x102c56b82d10702 0x102e07a83cf00f2 0x102c510832306a1)) (q (w 0x236c0ee440b81ea 0x39c21ec1390877 0x9ac5108091143a 0xb1c513446781ea) (w 0x119c03c83f115ae 0x1f943fb87550816 0x2db439883b90862 0x2db43988073021a))))) (q (q (q (q (w 0xcca039c10d0fca 0x2db439888ab0686 0x179c3f280f504d6 0xee608681ef0d0a) (w 0xa4c3e280010fe1 0x1f8c3ca87ed0992 0x282000c7ef04d6 0x15c13887bb00ce)) (q (w 0xd5416980010fb2 0xf64455860f120e 0xfa451280790666 0xee4135847107da) (w 0x2db408281570e62 0xfec3f440018fca 0x414000843100af 0x1f8413587f3021a))) (q (q (w 0x10c4008400196da 0x6072800080cf 0xee403380731641 0xc12000c10d0002) (w 0x1cc400080738666 0x4343f2826b16da 0x9ac1d780728003 0x4345b687310fca)) (q (w 0x41603782f280e7 0x125c149c8c503f9 0xc16227885685a7 0x46a1ecc6a70261) (w 0x15c3f0411b8a0a 0x1b603683b080af 0x7ca1f6c64903b9 0x169c2fd817903fe)))) (q (q (q (w 0x73c0f843f1825a 0x102e13d8239052a 0x113e23b8c450a91 0x102c13f82af0362) (w 0x5fc2ee86b70cc6 0x3f409580f90302 0x884036819f04ba 0x7742f486491282)) (q (w 0x1522205c1e11322 0x8e411e8a9b155a 0x6dc2ee83f10d6e 0xfcc183838b0362) (w 0x102c06780c90252 0x7844a086491322 0xab2094c22103ba 0x93419780af0152))) (q (q (w 0xc440cc87ea8153 0xb8c17587e508fe 0x9ac1e68a230596 0xd4418480a90122) (w 0x812057c11d079e 0x39c05780bb04d6 0x1f12057c091081a 0xc7c3f28a7917ee)) (q (w 0x109416582ff0592 0x2bc3cb80a7079a 0x103418480e700a2 0x146048826b06a2) (w 0xa62053c55b02a9 0x118c3f5841504d6 0x39c14e40af80a2 0x285423f87eb140e))))))) (q (q (q (q (q (q (w 0x24413582451522 0x2ec02884150152 0x274208ec0af084a 0x2bc08e80a9018a) (w 0x236c230411d8122 0x105413581430e2e 0x1dd414884250176 0xb844a187f9069e)) (q (w 0x2bc10980a908fe 0x14040c6415580a2 0x1f840aa855b083e 0x109420a809104d6) (w 0xb8450a87eb093a 0x2bc10980a908fe 0xccc028c11d00a2 0xf3c135824e815f))) (q (q (w 0x1faa07ac0f50fd6 0x110a08ec26b065a 0x26440f0415584d2 0x84e5ec88288333) (w 0x7f211ec4f700fd 0x804082424d920e 0xa76037817c820b 0x1d0a171ca5103dd)) (q (w 0xbfe39887411342 0x266c0a582010fe9 0xffc19f873b10a6 0x2ec011871d0186) (w 0x1e4c01580ed11b2 0x36405580d70786 0x3641e083c30392 0x4c454f86b08187)))) (q (q (q (w 0x262c21b89e11102 0x10540bb818f02de 0x8c20784ef14b6 0x124025804d030e) (w 0x272c03583290266 0x5940b484f281af 0x943c988d901ae 0x30c04889cb0652)) (q (w 0x3641e180ab0176 0x11d44ea854c8187 0x9400987970d4a 0x26441ad80ab0702) (w 0x38c26e89d703c2 0x3641e180c30122 0xa1451587488027 0xbfc23a84510956))) (q (q (w 0x78450781050e86 0x52c09d40258302 0x35e3a2886110de 0x19240c0892d0049) (w 0x52c14e402583ba 0x5f2082c74110ba 0x414012826b1492 0x7bc2f3802581ae)) (q (w 0x1c46c802313e2 0xe0405d87930026 0x36404880e30782 0x9401140138186) (w 0x179c1e083810176 0xcac26e89d703de 0x24406180e30026 0x4e46c879301b2))))) (q (q (q (q (w 0x1d2a012c0ab0135 0x1cfc39687430566 0xcd204dc7330e6a 0x2ec38e817d00d6) (w 0x9406180130786 0x14ba009c8d901b2 0x2c8400540258156 0x1efc0118471027e)) (q (w 0x941ad836306d6 0x3641e183c10176 0xc14407400b8026 0x88450088028027) (w 0x22e4135818104ba 0x178c0f785e7020a 0x2c3c1d8402583c2 0x31c5d340ab8046))) (q (q (w 0x4e408a805e8187 0x17e2fb85e7011a 0x13e433885f303de 0xeac08c848909f6) (w 0x65a06bc20105f2 0x56c00f80930bda 0x7cc09d8139011e 0x250446d85f9112e)) (q (w 0x10fc09880d70dda 0x23200fc4650402 0x228401c86330bee 0xe610081bb1136) (w 0x37c02f85ef0069 0x4640b381d50342 0x23c09d843f0262 0x179c48286e3011a)))) (q (q (q (w 0x804319862b0bee 0x65c2f7805e806b 0x4ec21f813101be 0x17dc04785e7120a) (w 0x7cc45081b303de 0xb0400182bf006a 0x1ac01c8201003e 0x7e12687b88007)) (q (w 0x2b44de40359026 0x163201cc40316fa 0xe6a02fc81501a6 0xae4011808d8372) (w 0x30e2047c7fb057a 0x1084049ca910016 0xaec15e89e6815b 0x3142b2841681af))) (q (q (w 0xef4348858c81b3 0x205c40a810101a6 0xae406c81350126 0x23c40d80c50576) (w 0x1f2415c82b7006a 0xaec15c8ba8806b 0x35e0cc80d681b3 0xadc00f4035806a)) (q (w 0xd43fd401f8572 0x35e06b87fa806b 0x1f240c082930935 0xaf415b80351032) (w 0xaf415b89c6806b 0x7e00f87c881bf 0x2a8a082c0c50269 0xc0c1224115818a)))))) (q (q (q (q (q (w 0x205c048832913d2 0x1a243ce80d91046 0x206406f86c3118a 0x53440d805f022a) (w 0x7c409808f01ae 0xd440e87c90ff6 0xd65fc8a1c803f 0x17e17288eb0125)) (q (w 0xa9200fc01f0fc5 0x902047c0c50012 0xe7c20482c906de 0x260038009011e) (w 0x242638a370809 0x3b40eb81a7018a 0x2406289108013 0x341cf82a48013))) (q (q (w 0xb2416f82e10662 0x240628af505d2 0x35e06282a4811f 0x36623882fd0d81) (w 0x3642d880110351 0x36416f82c881b3 0x144420b850b018a 0x43438540098012)) (q (w 0x26062800901b3 0x1c7a06cc0c501b1 0x37e11680c502e2 0x94a099cad301b1) (w 0x13a400482c701ca 0x26099808f01b2 0x1de03b80ff0271 0x23e3b080c10409)))) (q (q (q (w 0x42206cc4c3094d 0x59207fc40f0faa 0x6ac03c4109822e 0x2882099c2cb05ca) (w 0x2db43a5414d86e2 0x10940df8416832f 0x105c5654199818a 0x2e8c08441a18592)) (q (w 0x2bd40298ba5078e 0x144410583210066 0x3140d081990012 0x904286870a8067) (w 0x163c0784109818a 0x75c1e680910212 0x2afc20484171886 0x3140038ba305d6))) (q (q (w 0x42608b81c481e3 0x37e116899d01bd 0x37c146817113f1 0x42406281a1058e) (w 0x82c0d0850d01e2 0x3c4084816500a6 0x14e06281a115ea 0xa941df83ef07cd)) (q (w 0x3c400683271222 0xcc02980c50342 0x63c0b78b3281bf 0x11040ef838f013e) (w 0x14c06f8165022e 0x3140d08af501e2 0x7459e40338066 0xb8c1e9803b01f6))))) (q (q (q (q (w 0xe240a8817d040a 0x2c4185401d803e 0xf5c0774053838a 0x7bc3428352813f) (w 0x75c1e181de8163 0x3b206fc033018a 0xae078802b05d6 0x5f2078c7910629)) (q (w 0xe14478410981a6 0x666143827e82cb 0x269a0d0cb390761 0x7c2ec41a7803e) (w 0x1600f80048353 0x177a0d5c01f0bb9 0x7c57f41b3803e 0x71600f82c48377))) (q (q (w 0x19c20e4c01f128d 0x7c2e941d5803e 0x90600f85d683af 0x1cba122c01f0cb9) (w 0x7c514424d803e 0xf600f803c84a7 0xf82142c01f05cd 0x7c2d34293803e)) (q (w 0x2de00f80b6853b 0x8a215bc01f18cd 0x7c54a4229803e 0xaee00f84188573) (w 0x62a159c01f0565 0x7c1ba418b803e 0xafe00f83de857b 0xfc20e9c01f03a5)))) (q (q (q (w 0x7c09442c1803e 0x4a638c81dc803f 0xb163f98023023e 0x29e0ed80a7033d) (w 0x29fa0edc1450739 0xcac4f242df8746 0xb7418183c485c3 0x1faa136c26d1286)) (q (w 0x1d1216ec7f3148a 0xe64011409b8136 0xb84041871c85cf 0x247c30f42eb821a) (w 0x2c47b804c85f3 0x2e195841305c2 0x1cc43f980030fe1 0xc03581088007))) (q (q (w 0xbac17080830f26 0xe011800b00f2 0x1ac00181090fd5 0x1e417c82eb05c2) (w 0x18241ec40038016 0x28ec08c404d8e36 0x1cc43f982dd0402 0x1e40118793009a)) (q (w 0xc02584ef09ea 0xbe4005840f082a 0xb84035808305d6 0x1e4c173404d8656) (w 0xe8400182e9009a 0xbac17c800b00f2 0x3417080830096 0x227c27740038656)))))))) (q (q (q (q (q (q (q (w 0xc024804f0656 0x159c13a87408017 0x7bc2f38a330e86 0x278417882cb0152) (w 0x1c1b6835b06d2 0x12408380e70656 0x8c005847f0006 0x1d0c22c8732800f)) (q (w 0x179c09c8a331492 0x4e2025c02303de 0x1362f380d31492 0x2c23f80a910a9) (w 0x13e418c404f8006 0x6cc5e0839b0cfa 0x1fc43f984350fc2 0x34c0658795151a))) (q (q (w 0x16fa041c1e513f6 0x1fe427a828704da 0xf243f08bc10506 0x39c54687f1086a) (w 0x27ec0ee85e9020e 0x8c005800303ca 0x12bc16b82748213 0x1e6422981810366)) (q (w 0x80622c880b100e 0x42406480c10ece 0x4e400c808300f2 0x78410285e7141e) (w 0xfd41a6804f03de 0x1c01180e7006e 0x1dda00cc0030016 0x34c03680838626)))) (q (q (q (w 0x39c00c826b00f2 0xc02781070046 0x804111825c8213 0x201c404807b0302) (w 0x774324806d0762 0xb02136c1e1141e 0x20243c381fb0166 0x8041b987b110d6)) (q (w 0x9b406480cf025a 0x17a45078109075e 0x13c0ee81e11282 0x1c00c826b15e6) (w 0x8c01b834d0016 0x1e001810701ce 0x2e00181071619 0x41c005836b14f9))) (q (q (w 0x134102400b8006 0x1e407388d903de 0x12419580071422 0xc02001c00b0006) (w 0x1dd43f087f90522 0x1032003c023086a 0x51c0cb400b8122 0x247c23840198ede)) (q (w 0x7bc2a28bac806f 0x9a4063810f033e 0x1a9c0a4809e8093 0xc5c0de404d83b2) (w 0x9fc0208280809f 0x27e4ed88348083 0x106c0f789050279 0x233a059c76f0ebe))))) (q (q (q (q (w 0x1fa063c381069e 0xd5c0f741078316 0x39c04e410985a2 0xd4c19c8298825b) (w 0x35209ec1ef0d0a 0x37412e40d58482 0x37632482211536 0x28400882ab069d)) (q (w 0xa2c0db82c08317 0x774183838b1282 0x65e135801f00da 0x143c0c3836d0e15) (w 0x1d9c0cb876912da 0x8c3ab810108b2 0x1d8c13581c70412 0x6f6088875f0e9e))) (q (q (w 0x3054138829700d1 0xa3c18341c786c2 0x65e135801f032e 0x80610682730569) (w 0x1d5c136c101032d 0x6f40e387690046 0x1c743af874f0ec6 0xacc3b341bd8222)) (q (w 0x1dbc3b484d3002e 0x1d5c13b806907d6 0x9c414b839706fe 0x1d3c3b1826b02e2) (w 0x5240148b05037a 0x7920e3c02308ba 0xa7c3ab876f01e6 0x305410080f3850e)))) (q (q (q (w 0x1c743af813f038e 0x5240148b05037a 0x23640c541c788ba 0x5cc14d80630317) (w 0xa409f81bd038e 0x524582845d0e3a 0x6f64c78ac282e7 0x1d7c10680f30569)) (q (w 0x2d43bc876e81e7 0x4563b481150ece 0xc2427a820b0ecd 0x204596811916a2) (w 0x1b9c3b281150eb6 0x7640f786e30d0a 0xad401181f70ebe 0x305414b80690ed2))) (q (q (w 0x4fc014876d01e6 0x2c1438e8173037a 0x304a079c14908ba 0x14740e1833101d2) (w 0x13d40328061171a 0x16fc2de80a10176 0x1d6c008802f139a 0xa7c01181bd0ebe)) (q (w 0x179c4f988d90eae 0xa409f81ef03fa 0x5cc582845d0e3a 0x2fa017c0f30292) (w 0x1c72030c249047e 0x4b2032c45d11b2 0x91c03081230702 0x2740738c488143)))))) (q (q (q (q (q (w 0x2fa05cc3810172 0x28405c85690afa 0x19400880b3079e 0x1c745828173027e) (w 0xbc3b7841b01e6 0x11740a480290ebe 0x40a017c0f3054e 0x1dbc08082210836)) (q (w 0x196143829f0eae 0x1d8c16780cf08ad 0x286080876d0e9e 0x141a059c1970045) (w 0x1a43b4802304da 0x44422e874f0ec6 0x1a61358b0500ca 0x4443a787630165))) (q (q (w 0x1d7c080802f160a 0x2ce0a4845d0052 0x106c050836d0eb5 0x11643b387470ede) (w 0x2cc3b482110046 0x2c14032871d0202 0xbc034825f04d6 0xa43af81730eda)) (q (w 0xa6283814908ba 0x17ea017c0db0ec1 0x6dc2a481d70916 0x1960ae82210362) (w 0x1a640781551021 0x2da050ca7100c9 0xa0418081b1036e 0x96a059c1dd0bd2)))) (q (q (q (w 0x87402340b995b6 0xe0408b80911096 0x115c0f780610d12 0x2e2023c2471006) (w 0x11c15a4061818a 0x6f4134868d052e 0x11e01780c110ca 0x2e615a8ac31905)) (q (w 0x1a3403184570315 0x2e412f8271054e 0x30409f8803008e 0x11e1358029005e) (w 0x7c40e882790579 0x311c2708a57009e 0x128455284731052 0x27cc12d8adb02fe))) (q (q (w 0x179c4a086490bd2 0x42c0f781dd03fa 0x30442d88030372 0x9cc011885f005e) (w 0x64412f81ad034a 0xa34290847e809f 0x42c159821510c2 0x217c0b8885b0f52)) (q (w 0xacc430406390ce 0x216c3d4826b1542 0x18a05cc86710be 0xa7c05c810b0442) (w 0x4fc02782b51006 0x11c011802904d6 0x1924030828c809f 0x77413482150442))))) (q (q (q (q (w 0x18606088650216 0x140c179829302d9 0x21842ad81210a52 0x1ea4255856b0b2e) (w 0x482031c86710b6 0x2f1c05e84f50ab6 0x2b6c03184968173 0x2e423980c510ba)) (q (w 0x7640f0870f141e 0x132406f406390ce 0x87c10b80628173 0x6440b782150442) (w 0x2b6c56681dc80c7 0xcc55580b8817b 0x18c05e82a30056 0xbc060802300c2))) (q (q (w 0xa1c0b8826b0052 0x200c09f82b5053e 0x18602780470052 0xe3c031cadb0251) (w 0x6b40d2880308ae 0x11c027806104be 0xa4017826b0182 0x8a023cb6d0046)) (q (w 0xacc433404f80c6 0x18e42f80b500c3 0x216c3d4804f0056 0x8c430880308ae) (w 0x824106868d0422 0x217c25a80608173 0x2fe430885b0f52 0xa1415b81b10bf5)))) (q (q (q (w 0x9ac00f8221032e 0xe5c0158bdc81b7 0x219405f80db06fe 0x5405c826904ca) (w 0x218442d87a90222 0x1a3414b82310182 0x8341048b6d1006 0xbc01180470422)) (q (w 0x2f7200ac26b0052 0x5e1bf8397002e 0x36c0ee817f01b9 0x99443280bf002e) (w 0x1ea4017826b04d2 0x8c4011886110b6 0x217a015c0291006 0x9c400b827700c2))) (q (q (w 0x8c430885b0f52 0x18a00bc803052e 0x200c430885b0f52 0xcc1e180ec80c3) (w 0x5c027806100a6 0x540c7802b08ae 0x1a3406082971006 0x844106820916da)) (q (w 0xbc1358111008e 0x1c7a00ac0230052 0x5342384017818a 0x2045ab83b08057) (w 0xac50a836b0ef6 0x9ac060802306ee 0x54586813f0282 0x8aa00ac029005e))))))) (q (q (q (q (q (q (w 0x43403387730862 0x11e00a871d14fa 0xb6c02182410ce9 0xd4c15084b902fe) (w 0x96412d809906aa 0xec439687370e8a 0x9a418a81470182 0x77432481ef0d0a)) (q (w 0xfa46468b0f075e 0x11c23880e5079e 0x8c00a871d021a 0x9ac09f8029005e) (w 0x1b456483b0802b 0x10e5d788608053 0x11e42f81651005 0x11c4008822b0ee5))) (q (q (w 0x39c1c5404f821a 0x1860a4876680a7 0x18e1028b470139 0x193c147811b0389) (w 0x50a033c26f0c9a 0x19e03382390476 0x3ba04cc07d0499 0x30409d86090d4e)) (q (w 0x2b41e7886300d6 0x1fc4030809305ca 0x92c40440b98ece 0x21443f8876700c2) (w 0x884060825c817f 0x77432488090152 0x11fc43a8181017e 0x8c3b387f10172)))) (q (q (q (w 0x210402687668173 0x10841ac404d8172 0x7bc2f38ace8173 0x20bc3b387f100c2) (w 0xe1a026c023009a 0x1840ec83e50d4e 0x2fe3b3804d1106 0x258206ec0fb0409)) (q (w 0xed412240df8336 0x131c4a140e98196 0x812076c1e306fa 0x3ce00087e9166a) (w 0x1892026c04d10bd 0x212a07dc1890356 0x22ac3994103915e 0x45e0698a04822b))) (q (q (w 0xae406580d10365 0x32e127801d05ee 0x7d208cca4f10ed 0xfea08dc15d02b6) (w 0x1f8449f80cb007e 0x32940f786890fd6 0xfe1c481e5135a 0x34c23d801d0205)) (q (w 0x26b420e8ca5007e 0xe240f781e50bce 0x34c057401d80f2 0x32e11d8120807f) (w 0x1a14074c0e90571 0x11e40d986b88247 0x4b617788708253 0x1fa20a0c2b310a1))))) (q (q (q (q (w 0x5363f5877503b6 0x20aac3cf0685 0xcc03c41658aa2 0x18f20b8c0bb01a6) (w 0x275a0b9c2270526 0x2540b9416382c6 0xb2c1ca4189846a 0x63e5b687328317)) (q (w 0x65e1e780930ffd 0x552098c4270261 0x7bc12788db0d0a 0x4c415c415583ba) (w 0x81403e86a7049a 0x6960be824f03b2 0x6b624384891651 0x11240ea83dd01dd))) (q (q (w 0x25cc08b41b78262 0x1054073800a837b 0x2ec005c18d040a 0x24c04883cf14fe) (w 0x716067813a8387 0xeb20e3c2ad00f1 0xf540eac20501ce 0x8120fec0d303c7)) (q (w 0x6ca04cc17d0132 0x26604c80cf0192 0x1e2104c27d04b9 0x4ea0fec1c303fa) (w 0x4ee0f785e70486 0x82e216846306b1 0xd42106c42f0765 0x846049820b0846)))) (q (q (q (w 0x8760da84ff09c1 0x6d60da81d109c1 0x11520e8c5511815 0xd24090841504f2) (w 0x71a115c0e70aba 0x1fba0e3c0bb01a6 0xf3c03142318f8e 0x482031c41b0df6)) (q (w 0xc42090c48b0912 0xeea11fc0911436 0x426168810907f2 0x90e351813d0855) (w 0x6b60d681d90dc5 0x94a03ec07d0389 0x103a0e2c0fd01f2 0x236c56e42458706))) (q (q (w 0xd541e78687078e 0x894076424792aa 0xb1c1f5835881db 0x108419282c8844b) (w 0x162124c187170e 0xae41274059994e 0x96618487b884a7 0x1f02121c3ab0485)) (q (w 0x5740b087b10f6e 0x69409880e884cb 0x1f843ca87f9023a 0x76435387e50fda) (w 0x1032074c1ef0d0a 0x2c7208ec2a505f6 0x178c02281d10496 0x1544357413183c2)))))) (q (q (q (q (q (w 0x83c49281a59642 0x154449b818e83a3 0x179c0e88131008a 0x55c027418f83de) (w 0x112027c5510d5e 0x13c1e7813100d2 0x1ff2034c1ef0bce 0x1a40e8818f0262)) (q (w 0x8a034c1ef0bce 0x1e406981319186 0x7bc2f3806902af 0x2db41af40698772) (w 0xff45678022831f 0x7bc2f381a5008a 0x4c2008c0690022 0x34c022c1ef0bce))) (q (q (w 0x8a008c01100f2 0x1f943f087f11942 0x2400881318fd2 0x3ea008c48d00d2) (w 0x8a034c19502b6 0x285207dc5510276 0xee209dc47106ee 0x2c3c21e40fb81f6)) (q (w 0x82c2068a7701ce 0x4407d80230122 0xcdc0738c7a834b 0x56409d41d1840a) (w 0x82e06981d08277 0x4401181a500f2 0x1dd407580308023 0x6963f287e10002)))) (q (q (q (w 0x13a008c0230022 0x7bc2f3815707d2 0x55e1dc804f8022 0x55c004804f0261) (w 0x70405c404f891a 0x1e410580728173 0x13c00880230172 0xbd4011401181f6)) (q (w 0x8c25b8b18809f 0x18a039c1ef0bce 0x2c643b0876f0202 0x304039875a8173) (w 0xaec3ab4045808a 0x1e6440280dd0366 0x2d8c0f785e700ee 0x200c40087fd00fa))) (q (q (w 0x7bc2f38011008a 0x1ce0188022808b 0x11403bc93f0fca 0x200c110810a808b) (w 0x10aa07dc01101bb 0xacc5278a750756 0x5e40e78207035a 0xc7415789b511e2)) (q (w 0x19f435186370162 0x24cc12682b701fa 0x20408d8031027a 0x179c4a080b18046) (w 0x7bc0ee81550d4e 0x33c1fa822103b2 0x34c06080790eae 0x3ee02780fb008a))))) (q (q (q (q (w 0x27c0cf410b962e 0x3ec3fe82210216 0xab40738072813f 0x34c03c809f008a) (w 0x1ce060875b0176 0xf3c1ac40fb809e 0x1e4048800b143a 0x20a410280e703c6)) (q (w 0x27c03980fb106a 0x2c2005c0450022 0x76435383f50442 0x179c03e81dd1282) (w 0x1d5c03c815503de 0x4406980c10ec2 0x1a412e4073808a 0x1a61108c0b01f2))) (q (q (w 0x306a039c073009d 0xa1c15a820100e2 0x7b4561815304fe 0x97c00d8069161e) (w 0x302c12e803b163e 0x88458b817d040a 0x178c2f480730ffa 0x2c24681e103ba)) (q (w 0x1d84123876880e3 0xf3435582cb0072 0x24407682250592 0x5c406980c100f2) (w 0x8c04080110176 0x1ce038800b008a 0x200c43380971781 0x204039817c80fb)))) (q (q (q (w 0x16c2d440738046 0x39c01c81b9026e 0x31450e86ab009a 0x3b411282c908e6) (w 0x1ff401180910152 0x1e410981d48073 0x1cc4148b170072 0x114008800b00e2)) (q (w 0xb2c49180228017 0x1a1407a87e50796 0x2c19980bb03de 0xe600587e5009e) (w 0x93c17a813d0245 0x1e40118bf703de 0x1fb43ca803900a2 0x11400587eb0fca))) (q (q (w 0x1574278400b8022 0x11cc62e8547053e 0x63420a8aa3010e 0x1b4c59d810d0206) (w 0x2942f389910272 0x7bc0f0800d1376 0xe041e782df0682 0x287c035809314fe)) (q (w 0x2c05d80d300f2 0xe60b481628023 0x135c3e7816f137d 0x2a944e18793113a) (w 0xe455f802701c6 0x287c008800312c6 0x2ec06980790126 0xf5421c40118016))))))))) (q (q (q (q (q (q (q (q (w 0x43403c82050206 0x8140358b3b00be 0x9e008800b02fa 0xe60be806b00bd) (w 0x4ec36f40458016 0x154c04d405b879e 0x189c1b5838106d2 0x39c5da80dd00b6)) (q (w 0x81434a806b00de 0x1e400581ef02fa 0x8c0088027008a 0x8e4328826e80b7) (w 0x1ef415780df0526 0x88460580f90372 0x1e43ff83d507ae 0x2ed405f824f08ba))) (q (q (w 0x178c4a0806b01ce 0x7840ee817d040a 0x4401380450016 0x1d5a008c05b0046) (w 0x287c0358b1911d2 0x2ec06980c100f2 0x7ac19e82b8804f 0x210c034824d10a6)) (q (w 0x302c08b825f0036 0x40c40087a7079e 0x1074086801d0872 0x1ac01d805f00f2) (w 0x1234013817d040a 0x179c0ec800b069a 0x7844c885e303de 0x93c3b0401d8022)))) (q (q (q (w 0x1e404983cf07d2 0x4400580d30182 0x1bc46c873c808b 0x434005405b8046) (w 0x75c325826e80bf 0xabc0ad81950472 0x88460580f9022e 0x8c03d8c7300d3)) (q (w 0x13402d824f07ae 0xfdc48e807900be 0xec0738bb501c6 0x1140be820500d6) (w 0x15fc0f085e3003a 0xd1a008c00b0022 0x76008800b01ea 0x1fac3aa83d7049d))) (q (q (w 0x7423087750002 0x24c03c81ef0bce 0x2c00887e101ea 0x1ac2fe80228023) (w 0xcc50f87e90fe2 0x123405d833300a2 0x763f080110016 0x74005842902f9)) (q (w 0x7f446c8748803b 0x74005871b00de 0x8c21d80790022 0x217c0ba808c8067) (w 0x9345da83090d72 0x1ac03d80e713ca 0x10ec3d4871b08f6 0x74005848d0046))))) (q (q (q (q (w 0x200c01980790022 0x29a019c03300be 0x740e18865136e 0x2ec04983cf0422) (w 0x2c008809114fe 0x5dc07840338066 0xf6c06182690266 0x215c0f085e30ebe)) (q (w 0x34c019800b067e 0x8a2019c01d00f2 0x43c06182370036 0xec3ab8bd70346) (w 0x7840be82050bc6 0x1e40698033101e 0x24a00dc01d0022 0xce005801b08b6))) (q (q (w 0xe4017c0c1005d 0x2c00d801d0066 0xe6c0d98b408037 0x7944fd81b914aa) (w 0xcc086804c8067 0x1cca01cc30901f2 0x27945da803911b2 0xec03d806f01ce)) (q (w 0x34c0be820500d6 0x8c00e800b091a 0xd201cc0110036 0x24448e8a7f1696) (w 0xe403c8225015a 0x4600d80110016 0xf5c3af810118e5 0x8140868103049e)))) (q (q (q (w 0x74005807901a6 0x179c01340358022 0x218c03581ef02fa 0x7400882e5015a) (w 0x2e005801b006a 0x4626184cf002d 0x5425488cd0265 0x11a00bc00b04d6)) (q (w 0x5a00dc8f100c2 0x178c071811702ee 0x9ac00a807903c2 0x141c40140178016) (w 0x5e0058017003b 0x12a401b83cf0265 0x38c09f811702ee 0x5403c81e10bc6))) (q (q (w 0x9e00b800b04d6 0x15741e7810f0ead 0x9c4078811006e 0x9ac09f8017041a) (w 0xe241f140178016 0x34c165813305c6 0xd607181bc804f 0xe6400819702a1)) (q (w 0x178c0698027006a 0x9ac00a807903c2 0x5e00b810d0016 0x8ec503806500a5) (w 0x5fc0bc8381071a 0x264408b854d0a92 0x8840f0819f0bc6 0x214487403581a6)))))) (q (q (q (q (q (w 0x4cc1b389cb1956 0x200c48b814b0e66 0xee1fa826b032e 0x4fc117889d006d) (w 0xd401d4045802a 0x114135801500f2 0x8c005813508e6 0x178c0de4017802e)) (q (w 0x9ac00a807903c2 0x51406d403b8016 0x1524429884b0476 0x5e401d8473001e) (w 0x45c605815b02fe 0x10742f180d30442 0x5403c81e11322 0xe4007c00b04d6))) (q (q (w 0x1e413580d3004e 0x5c086800b002a 0x38403440178046 0x12a422c813301fa) (w 0x302c2bf80e3009a 0x45c0bf817701a6 0x5403c81e10bc6 0x11cc01a402784d6)) (q (w 0x5403c8027026a 0x74011800b04d6 0x1f4c01b40278016 0xd40138016806b) (w 0x9e00b800b027e 0x117c1e98067003d 0xe24429884b028a 0x5e417183a501c2)))) (q (q (q (w 0x302c165813302b6 0x8c069800f022e 0x178c0ec870f0afe 0x5c0f08991083a) (w 0x9ac00a8079004e 0x434005801d0016 0x1ccc0a38756801f 0x23c423b8064802f)) (q (w 0x25040f0899103e2 0x66415a401f83ba 0x1522013c1f703ce 0x23c400f84770476) (w 0x5e412686b9004e 0x97c02a811702fe 0x178c4c889410bd2 0x7740cf812b01f2))) (q (q (w 0x1234110802903c2 0x1e413580d3027e 0x7e007800b002a 0xd6011800b003a) (w 0x4ec1e780490ead 0xe6135801500f2 0x7cc0b38b0b06a9 0xd401c803b950a)) (q (w 0x7c564880b0ffa 0x7bc34281d90dc6 0x3c00581dd1282 0x200460087568073) (w 0x34c0f786950072 0x2c00a807904d6 0x27fa01cc01f101e 0x202a022c13b11e6))))) (q (q (q (q (w 0x1145ab403b8076 0x1a144a0803b1686 0x7640f781dd0dc6 0x1ff456480390052) (w 0x9ac069813f003e 0x3c005801500f2 0x113a007c023006a 0x9340d881ab0d72)) (q (w 0x99c020827f01f2 0x7844c88221060e 0x5fc0ad81dd0bd2 0x1b4095883e803f) (w 0x8c00fc027003e 0x25042f4825f022e 0x7840ee819f0bc6 0x5403c80d3027e))) (q (q (w 0x2c246826b0442 0x4044608102804f 0xd638e800a8053 0xe600580270039) (w 0x17a44a0813f003d 0x34c0cf825f03ba 0x7842f181170442 0x7e135801500f2)) (q (w 0x1d5c0a3837b0e65 0x9c00780390077 0x18442f400f8016 0xadc044869e804f) (w 0x7ec0bf80b7057a 0x7c44da87830326 0x4ac07580fd00aa 0x25040f085e301a6)))) (q (q (q (w 0x5403c81dd0bd2 0x21340a040398372 0x40454e8be100aa 0x5403c80d30256) (w 0x2dc12f869e8083 0x7fc0fd817f056a 0x26d4426829f03ee 0x3f454e80410036)) (q (w 0x178c09f812b0202 0x1e40ee894103c2 0x11e013826b002a 0x72201ac8d90069) (w 0x189c186848907a2 0x16a403e8bc1059a 0x104c0ba83950702 0x93418486b90d1e))) (q (q (w 0x26d40bf8033056e 0x4ac07e80f900aa 0x9c0dc80d301ce 0x7744a081ef0d2a) (w 0x5403c81e513f6 0xacc41b404987ea 0x68452b82651056 0x9c0698049009b)) (q (w 0x5403c81ef0bce 0x10dc01c80428093 0x5fc0198309081e 0x4ac07e80f9136a) (w 0x10e0ee894101ce 0xec452b87a1188d 0x1234024804300a7 0x8c01a800f01a6))))))) (q (q (q (q (q (q (w 0x1e40f785e7004e 0x126005826b002a 0x179c06980410099 0x13600a807903de) (w 0x14c023c04716ad 0x34c0f785e70092 0x2c00a807904d6 0x7d2024c023006a)) (q (w 0x2e7c0bb825d04fa 0x4ac12283230592 0x7842f180d301ce 0x5403c81dd1282) (w 0x31401180d300a6 0x5403c81ef0bce 0xe04466862680b7 0x5dc12e821503be))) (q (q (w 0xac40df82c9173e 0x78434a85e300b6 0x1e413580d303de 0xd400580c5002a) (w 0xb6202dc00f0092 0x248c18482cb17a2 0x4ac0938103165a 0x3406b405f8046)) (q (w 0x274184838105b2 0x31441b8b371502 0x3641381ef0d12 0x179c342805f00a5) (w 0x1e413580d303de 0x8c01a800b002a 0x16c0078049018a 0x13f41a28446806b)))) (q (q (q (w 0xcc1848365081e 0x3f407c89b502fe 0x9c24680e70256 0xd6a024c1dd1282) (w 0x14184868b0316 0x1d40af821f0066 0xec41f9806b00f6 0x16e0f7869501a6)) (q (w 0x39c02489271381 0x8c24683f500b6 0x1e40138035001e 0x126005826b002a) (w 0x4cc39f82b90e79 0xc24187835b06da 0x57c10f80330366 0x1ac03d807500de))) (q (q (w 0x12341d883f300b6 0x1e4024802901a6 0xd4007826b002a 0x12600580270046) (w 0xd1416580d90591 0xc24347840f072a 0x5dc0bf8033049a 0x3f407c8055136a)) (q (w 0x34c24680e70256 0x25040f78695004e 0xfd400a807903ba 0x3c01180d300a6) (w 0x1e40f785e7006a 0x124005826b002a 0x81c0ba81b480b7 0xadc12686370d72))))) (q (q (q (q (w 0x26d40a5819302fe 0x4ac08180550036 0x7744a0802701a6 0x5403c81e513f6) (w 0x179c024805b00a6 0x9ac069848d03de 0x3c005801500f2 0x6e01180350a4a)) (q (w 0xb22008c0c50021 0xb22013c0c5170e 0x3c06280110aca 0x311a024c01b006a) (w 0xa41d88a57001a 0x9c0f785e70092 0x6c06280590022 0x1e413580d30046))) (q (q (w 0xd4007800b002a 0x434006c00b003a 0x2bcc01c8b5e8023 0x4fc05580e7141a) (w 0x8c00a807901a6 0x295c1598c308037 0x148c096801904ca 0x10bc21883cf15e6)) (q (w 0x6c53b80450276 0x1c0c01180d3027e 0x340f785e703b2 0x2c135801500f2) (w 0x295c41740198022 0x179c0698041009a 0x6e00a807903de 0x765ab8a570a45)))) (q (q (q (w 0x4400c801b0146 0x4fc01181ef0bce 0x5403c826b01a6 0xb6200cc00d0016) (w 0x28345c0811d080e 0x6e00480c50862 0x11409d89a304c1 0x24082801b14fa)) (q (w 0x2c00a813f0032 0x34072800d001e 0x661b580168013 0x10bc08986111021) (w 0x28344808777082a 0x2002013c0e7027e 0x2b2452b802716a2 0x34c01180110ffa))) (q (q (w 0x76438780091012 0x340f786850bce 0x2c135801500f2 0x20a008c0091016) (w 0x2c09f80110036 0xec004800d001e 0x26005800d0012 0x1fcc21a87b70ff1)) (q (w 0x217a005ca8d0fe2 0x74c43e400d817e 0x12cc0ad818110d2 0x6e4005822108b2) (w 0x7744a081e10bc6 0x3e21b8b528017 0x2284008c8d90e61 0x7744a081b90fe6)))))) (q (q (q (q (q (w 0x1d04092851e8037 0x1e144508437001e 0x3ac08f8181124e 0x88422c84b301ce) (w 0x7842f181b90036 0x2400581dd1282 0x2ec21983328037 0x3c3ba80ff15d2)) (q (w 0x1fc27284f50612 0x6e43f78a8d0fd6 0x7944fd81ef0bce 0x3400180090016) (w 0x22840a987408007 0x3ac08f81810f0a 0xc11084590966 0x178c00681b90036))) (q (q (w 0x240ee894103c2 0x13d400787748007 0x1fbc5fb807f1266 0x204121401b8372) (w 0x307404c811914ea 0x56c56d811f0302 0x116425980eb01fa 0x6e4001801b0442)) (q (w 0x7bc2f381d90d4e 0x7744a081e10bc6 0x24006800b0b3e 0x60408b400387ea) (w 0x5403c826b003e 0xa540d586628037 0x1ec03a80950436 0xcfc4be8411039a)))) (q (q (q (w 0x24fc02b807f0222 0x1fbc3ca814d0fd2 0x6c0ee85e90372 0x7e00481e10bc6) (w 0x11644be899b0965 0x6c001801f0442 0x25042f4800b0b3e 0x240f081dd0bc6)) (q (w 0x13f2001c00d0372 0x39c0a7400b86ce 0x2fac003400b8016 0x13dc27183090016) (w 0x2a403c80e90ff2 0x1fac0f289fb0006 0x6e43f988a10e62 0x7744a08023001a))) (q (q (w 0x8b2003c00908fe 0x1fdc1bc828901ee 0x1fac00380b5088a 0x8c00180a900f2) (w 0x21f2003c00908fe 0x21ca005c8690566 0x97413c80b70242 0x2ddc0c081ff03f6)) (q (w 0x7e07e82650016 0x1944013c3d704dd 0xeb40f180df15c6 0x2184162888b0526) (w 0x340dc801f0f6a 0x7842f181d90e1e 0x34c0ee85e91282 0x1ec23d80f901ce))))) (q (q (q (q (w 0x8c0f785e70e36 0x3c4fe840e803f 0x7ec05b400f886e 0x974591802983fe) (w 0x1e143c18b770302 0x3f403d801f001e 0x11ec38d846101ce 0x340dc800701a6)) (q (w 0x8c00180a900f2 0x7842f181ef0bce 0x7944fd81dd1282 0x21da003c00908fe) (w 0xd2c02a801f8016 0x72c12d40358372 0xe65bb818103ee 0x10440af8287003e))) (q (q (w 0x178c01a812b07e6 0x4fc0ee894103c2 0xd2c021401f84d6 0xc6201ac1b90256) (w 0x19d401983950586 0x90401c868b0cf6 0x87c14380050352 0x104403d807502be)) (q (w 0xd452b83b107e6 0x4fc13580d3003e 0x1a542f18941000e 0x7bc0f081dd0bce) (w 0x11fc1fa80a900f2 0x8c001800d0012 0xfcc0c48410800b 0x1fa43ca8057067e)))) (q (q (q (w 0x8c001800d127e 0x21341594007800a 0x40454e8be10f4e 0x121c24284968067) (w 0x784507800b0052 0x2e0dc82ed02be 0x2184445806310a5 0x33c12a80750016)) (q (w 0x8141f9813900f2 0x7bc2f3803308f6 0x12cc03d80288017 0x2ddc0c0834b109a) (w 0x22dc08080fd153a 0x25040f085e30372 0x67405b403383ba 0x44400982d5090e))) (q (q (w 0x1bf41c081cf052a 0xa240ef82ed0cc6 0x95412880750526 0x33c0af8215042e) (w 0xfcc20881390192 0x2c2cf8033040a 0x7bc38185e70d12 0x2423f800703b2)) (q (w 0x8c001800d0372 0x13ec14a4007800a 0x21dc0ba81451782 0xe435b866310ba) (w 0x25044fd859f0526 0x85c10f82870bc6 0x79400f83b102be 0xfcc20881e103ba)))))))) (q (q (q (q (q (q (w 0x1e4135804701a6 0x14003813f002a 0x3400480230006 0x15241d483908007) (w 0x30405c40058a9a 0x19f418e8b2c800f 0x2c5c08d813d049a 0x7bc342812f019e)) (q (w 0x2e07e81dd1282 0x4e17a8c1d04b9 0x4c1fa84d90015 0x8840018187026a) (w 0x2401181e10bc6 0x7e018875a8017 0x4d400980c10016 0x7842f180230006))) (q (q (w 0x2e1108009030e 0x4044cd8b1904b9 0x240f085e30046 0x1dac37b40338442) (w 0x2c5c0c8875d1262 0xc2bf826f000e 0x97c06080bb0012 0x76c18d8970806b)) (q (w 0xee4448857067a 0xd401d8c9f0141 0x192c32f867b0472 0x7a40eb81a91536) (w 0x5740d781b103da 0x33c035807500f2 0x11ec183838b0192 0xcc01882050272)))) (q (q (q (w 0xc26c82210016 0x1a242f381d90046 0x7844c885e303de 0x9f401488e08017) (w 0x20b441588310067 0x1ac03d8bb50026 0x3f40e3817d05ea 0x25040f085e301ce)) (q (w 0x233c3ad403583ba 0x2441e7818d082a 0x2ec0608079084a 0xd4018820508f6) (w 0x2c6201dc1ef0bce 0x1ec01940418202 0x2134020817d04ba 0x3f445b8a9d1336))) (q (q (w 0x25040f085e30202 0x4a2019c00903ba 0x6044f1404182c2 0x10400f82310dee) (w 0x304035807500f2 0x11ec05d80c9019e 0xec01982050272 0x8c00184d90016)) (q (w 0x78450781ef0bce 0xbc05e400b8012 0x2b6c08b80790442 0x240f085e30046) (w 0xd4019401f8016 0x2c00f84010012 0x29d2005c0230006 0x4d43f28bf715ce))))) (q (q (q (q (w 0x7e01180e7127e 0xc451980110fc9 0x1a9c2f38685003e 0x8c0c381d903de) (w 0xb72008c7f30012 0x7e194840f082a 0x7c3f2803f05e9 0x14403c81d90d4e)) (q (w 0x1f9200fc0e7127e 0x8c01883fb0852 0x7c057802f8fd2 0xc3f580110046) (w 0x4400f82050016 0x8c001800b0fd6 0x8c1f6801a8017 0x2b1c06382e28023))) (q (q (w 0x19a44e582f10596 0x203200fc329176a 0x8241a540338012 0x4ac01980358302) (w 0x8c135807901a6 0xce00a81e10bc6 0x12b4137403b8016 0x1043288497172a)) (q (w 0x96c06682170526 0x20b43cf8c1d04ba 0x78450785e30342 0x1ec0f785e714ae) (w 0x7c06983b100ea 0x8c01d83b100d6 0xc26c81490022 0x5403c80d30012)))) (q (q (q (w 0x8a00fc00b04d6 0x4ac01a401b8036 0xee00a807901a6 0x311c02089e31395) (w 0xec4035807b00ea 0x2f456d821f0076 0x178c50780110046 0x136400f885d03c2)) (q (w 0x1e406980090006 0x7e005826b002a 0x2302021c0110015 0x116005801f0202) (w 0x2cc05b81cf0079 0x1041698b95090e 0x96c066815f042e 0x1d4406818104ba))) (q (q (w 0xec4011804780f6 0x283c4a08043008a 0x13640f081dd0bc6 0x1e406980090006) (w 0x116005826b002a 0x1040d88b95016d 0xa410f825b05da 0x2f456d807b00ea)) (q (w 0xec42f18a0f0046 0x218408181e10086 0x7c022885b10ba 0x34c004800309b2) (w 0x2c135801500f2 0x1cec0aa81268007 0x39c06981c700f2 0x74c007887c8017)))))) (q (q (q (w 0x266c0c088691306 0x39c08084b302b6 0x178c0dc84590442 0x27ec0ee894103c2) (w 0x5f200fc00903ca 0x213a005cb0f0016 0x39c09781c70696 0x1d241e7805c8087)) (q (w 0x7540f1831f04b6 0x2a44f2856700f2 0x5f445c806b00de 0x39c080800b0086) (w 0x7bc2f381b908fe 0x7c00481e10bc6 0x1704102400b8046 0x7bc2f3800b1466))) (q (q (w 0x192c013400b8046 0x66c03c81d503c6 0x2a410b825b056e 0x4c60e879f16ee) (w 0x7842f1882d024e 0x179c10181dd1282 0x10c0be807b03de 0x240dc801f0202)) (w 0x2786da 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15100780598),(1,16107962427),(2,916177787546131378791088799762),(3,623989487689478800279475585047),(4,231),(5,596757826409144980026851516448),(6,15705309290),(7,109417121713999877736587306),(8,7718002721),(9,767592345191869895453788340246),(10,1761313),(11,9664151585),(12,123708950134817),(13,170432020308001),(14,86446239810689411655671830),(15,517972784979566639),(17,46),(18,69521499751050090746601494),(19,40047577556625969686112063738297450523),(20,2292159891054181044835429782732806),(21,1013430876867133585),(22,1504258906229694481),(23,981817157983928346),(24,43433863675930),(25,123149262004251),(26,767553956373754371656273543182),(27,1013430327178813600),(28,51513710589879608631645259159558283286),(29,93695551315155562946371611),(30,411077715827796721407849408258558233034758),(31,120404174364695),(32,4206335084793312657414),(33,569486875777795600473642983447),(35,2194765611648238301310898244743355006474552237088001146895),(37,1053921485359677466),(39,5301862422),(40,120410952581174),(42,247723820377620494),(44,139104396075234),(49,7932662954980949622810),(59,119860592295968),(60,1753174),(63,517973337956999210),(71,1008859096780374042),(84,124259512541298),(85,113259361550358),(89,247606143921333798935885725702),(94,69521499201562003577888790),(101,14020088505350335438901),(102,11437373171306787553299),(106,212942008510136900825406062598),(119,193520556769312),(121,1013429766549930006),(129,123159932829723),(131,20605366676720917908702815054700265506),(132,846782120068754462747490697230),(134,1843407),(138,10552186171942806749206),(141,166029410197518),(147,119860592492571),(154,129207784661199),(155,157232310468630),(156,157232310468622),(157,123709756735633),(158,436892599731879950),(161,1711436585662906428),(167,14361559066),(178,15100780567),(182,14905419600110310195234),(185,282266651374322593258453221391),(186,194621209362531),(190,2147663886),(194,986406529451376754),(195,15436898419),(198,53332488683552),(199,8302016731141722341398),(210,1013423169480286240),(211,264949393471234821048244518918),(213,1823976541990764550),(219,1010265462141227400649450840096),(221,123623216985037856403734538),(226,255045873415228716078413963291),(227,986372988440338455),(232,8302021234740544405526),(236,413),(237,6510305309),(238,432),(240,420),(242,416),(247,428),(257,1288072927291637782),(258,2147696662),(265,1008923978100318286),(270,13356005718149585920045),(275,11289920813158069854226),(276,34456525915544701768908806),(277,7708231791210006797421539622346779),(286,4612203994514123972650),(287,581901340000777810079151997042),(292,623997044324491785114255810675),(294,1842004685469474822),(297,15052993577441884209184),(300,1504313881274138671),(309,442401),(322,309515235143798960622326333474),(334,1751930493898776586),(340,1049459124130234482),(343,481918149437308975),(347,1751932692922064902),(351,2028481147634191950828891317288966),(374,26391433527334),(377,463901001410535438),(378,43433863675926),(384,32989308600346),(396,12175256455500821782538),(409,1753111),(421,463901001343385614),(431,8043708236829399711766),(441,11142887389280432676878),(456,12470404365078758055954),(457,463919145969901590),(461,58830449360938),(470,66194370657973198062354454),(472,1745010702),(475,63779392602162),(476,15100436534),(505,481917599077490714),(520,481918149437284378),(549,8634112117636982063142),(550,12765628834750780792858),(553,108207494967626950399967279),(571,194620672491619),(573,1288077325875019802),(575,15705358563),(607,891425031574052344718489354278),(643,6510034977),(664,103367400792108542871592982),(680,15099944983),(691,1035907082286850064),(753,3449143),(755,3514655),(765,14315123789751604543522),(804,3547447),(834,3514703),(836,3514715),(842,3514711),(891,968387732626915470),(969,1974479),(1052,100953792421997815033094158),(1079,1080943082922696719),(1102,1777868),(1115,126458467762203),(1132,1695889),(1183,14630174747),(1184,3547439),(1217,126454307012635),(1224,3449203),(1229,1035947767102824487),(1234,8633778867208884707382),(1242,11142315338119445266446),(1277,3416427),(1287,3449191),(1305,1288055334098911249),(1308,132506990739601),(1316,9664118799),(1323,1288072927291588630),(1350,1053968764360220726),(1357,11437499272096421175334),(1380,113253590360079),(1389,1035951066040360999),(1415,113259361722383),(1419,113254932602903),(1451,14631010331),(1457,3892764695),(1462,1843345),(1464,475159),(1482,1612345298024603689),(1498,1058466322848104590),(1531,113253321924623),(1571,1008919572671488015),(1596,119856431841313),(1597,123709756252314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2209313 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1160ed80630529 0x209c24c82cb0ded 0x81c0ce8045109e 0x2a431b865f039e) (w 0x1ac03a829d05da 0x85c12a80bb00f2 0x81423d813902be 0x9c1f980310822)) (q (w 0x283c00f800b0116 0x14940f781e10bce 0x8c0dc800908fe 0x2fdc1b68a488017) (w 0x352013c023136a 0xbd40778253057e 0x3e4126867d0632 0x1e543f6810101fa))) (q (q (w 0x1fc19d81d90d4e 0x11600481b90fde 0x12c024c36d0fc9 0x9c0c180450062) (w 0x2a340ee839b1282 0x2c3f780230372 0x109c12940278012 0xa2c15782370286)) (q (w 0x26d40dd81f9038a 0x8c3988a4906e6 0x3f43ca87ed0fde 0x7bc2f381d90e1e) (w 0xaba022c1dd1282 0x81c0b5828f044e 0x6ac0bd86370c7a 0x3441b989b5056e)))) (q (q (q (w 0x3f43ca87ef025e 0x2504028807901f2 0x27ec00787f903ba 0x3ac3ba800903ca) (w 0x12e49f81b901ce 0x22c02582030091 0x27ec00787f9008a 0x1e40f781e50bce)) (q (w 0x3ac49f877500a2 0x6e4004852501ce 0x116013800b0046 0x25411a81730271) (w 0xfcc20882050bce 0x1e54013804503de 0xc00680230016 0xe941d3818c8017))) (q (q (w 0x5b411d83b70722 0xbcc54d81b10336 0x121423b81810696 0x6ac35c868f000a) (w 0x33c097811b049a 0x3e407e81010442 0x25040f089910bc6 0x4d44cd400583ba)) (q (w 0x4e011801304ba 0x178c00980d30009 0x8c26c810103c2 0x2c5a002c221030e) (w 0x1e40188007026a 0x61c02c800501a6 0x24001800b0046 0x240058005040a))))) (q (q (q (q (w 0x5b413184be800b 0x178c5078257172a 0x9f40d886c703c2 0x10c14e81ab0082) (w 0x266c3d3884f109a 0x39c08080fd038e 0x1d6a003c0cf0192 0x8c01880c10f26)) (q (w 0x13642928009000e 0x28e458740078046 0x6145da82a909ce 0x1cea009c06b0152) (w 0x4c013c12706da 0x39c17a817d00de 0x2ed410983ac8027 0x5f4035807905ea))) (q (q (w 0x5f403780270087 0x40400980e705ea 0x2c00280070046 0x1400382050006) (w 0x13aa002c00b0006 0x93427a802104b2 0x94a003c1b70456 0x1fdc12480790376)) (q (w 0x2fdc17a813d000e 0x3f449f81350fca 0x1c3c35387950fda 0x61c02c87f903b2) (w 0x26440f786850bce 0x1cc2003c02303c2 0xc451987e506da 0x8c0f785e7000e)))) (q (q (q (w 0x1e401f8042800f 0x8c073893f00a2 0x240018005000e 0x14401740138016) (w 0x240018005000e 0x4c0a780130016 0x3400f8022800b 0x13d406540078fd6)) (q (w 0x2a6c0cd84ed0bf6 0xbcc0d7827b0362 0xa74142870f0bc6 0x219c0ec81e1188e) (w 0x16409a80bd15b6 0x216c07e81030046 0x240c3885d0f52 0x1400387eb0442))) (q (q (w 0x143f5808f0006 0x1bc1b6873c800f 0xc0be8023188e 0x39c0038103038e) (w 0x1fac04780050fd6 0x1e0088005800a 0x1ae410381750439 0xadc126887d0c6e)) (q (w 0x22dc0bc817f001e 0x1540f889b51306 0x34c073812b0076 0x178c0dc826b00f2) (w 0x27ec0ee894103c2 0x2e004801503ca 0xe43a0836d1059 0x2c2088a57050e)))))) (q (q (q (q (q (w 0x7742f385e31282 0x3401181ef03c2 0x2409f80030a4a 0x9ac00a807901a6) (w 0xe00380050296 0x11a005c0330009 0xec42f18a0f1282 0x1e406981e103ba)) (q (w 0x2c007c26b002a 0x1c00184d90046 0xc02001c0050012 0x6e401d8039050e) (w 0x77401185e31282 0x34c09f800d03c2 0x2174135801500f2 0x2f4110800e800f))) (q (q (w 0x1c26c800b0046 0x1e413580d30006 0xe0048005002a 0x8f4083400596e2) (w 0x88c10c81a6800f 0x178c0be825d00f6 0x12c40038b6303c2 0x1e6440284530896)) (q (w 0x6040f08a0f1012 0x1e00488070fc2 0x1ec03a82330451 0x8140be825d04b6) (w 0x604003800b800a 0x178c3f088070046 0xc405800903c2 0x1e00188030a0e)))) (q (q (q (w 0x1f8440381810015 0x2400181e10bc6 0xdb4399400b8046 0x5f40118ac900de) (w 0x141c0038003000a 0x2a003c0031006 0x2e00188030a0e 0x2ed401188d90049)) (q (w 0x1ac073800b000e 0x24002820502fa 0x1c5648022800f 0x141c001800502fa) (w 0x1544001c0031006 0x1e0868002800b 0x1c3fe8b71009d 0x3600282048017))) (q (q (w 0x3e00180050771 0x2ec01f823f00f1 0x4c00280768027 0x240038003001e) (w 0xc0e88022801f 0x4c0c780028027 0x2e0058007001e 0xc00580190022)) (q (w 0xf3c09d8732801f 0x201c3fe8393005a 0x9ac03c80d30006 0x2400a81ef0d0a) (w 0x774324801b0023 0x1ff2009c00b001e 0x6c40388010a62 0x77434a86490026))))) (q (q (q (q (w 0x34c004800f03de 0x2c135801500f2 0xdc1ae889c801f 0x2c00c80028027) (w 0x2e5401e80b28033 0x97402082330052 0x1cb42b380cd04b6 0x1bc43787410e7e)) (q (w 0x4041d8807500f6 0x283c011836b18f2 0x7740f089410c92 0x9ac03c80d309b2) (w 0x6409f80150026 0x24001800b001e 0xa007c00306d2 0x31ec3c2401396da))) (q (q (w 0xec407380eb0076 0x34c0018013161e 0x1924008826b00f2 0x46004801503ba) (w 0x66007800b0046 0x22dc09381091071 0xc5b68b0f0762 0x64135807901a6)) (q (w 0x3c0f786950d0a 0x8c004800b002a 0xc00281d08017 0xc0d280070046) (w 0x1c00880070046 0x59400140058046 0xd7c08a8126801f 0x14009800f026e)))) (q (q (q (w 0x3e0f785e7000e 0x2ac5878035116d 0x5c0ee86490046 0x5403c80d30026) (w 0x140018001001e 0x32000c0070012 0x26002800116ae 0x113420a802b0665)) (q (w 0x1f9407981ef0d12 0xc00487f10fd2 0x45ab80070016 0x26943f2400f800a) (w 0x3c00480118fd2 0x400380050016 0x56400680108013 0x1c00580030012))) (q (w 0xe002800116ae 0x179c003801d0045 0x403c80d303de 0xc1358015000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h15 h55 h59 h61 h76 h95 h96 h97 h104 h106 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2209313 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4055 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1192,(R Z2302 u61 61),Z3434⟩,⟨⟨(R u15 Z320 15),Z4159,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3683⟩,⟨(R u15 Z634 15),(R u98 Z1828 98),Z2767,Z3854⟩,⟨Z935,Z2064,Z3085,Z3952⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1248,Z2336,Z3500⟩,⟨(R u65 Z437 65),Z1545,(R (R Z2642 u119 119) u123 123),Z3741⟩,⟨Z719,Z1881,(R Z2804 u114 114),Z3884⟩,⟨(R u18 Z986 18),(R (R Z2114 u97 97) u106 106),Z3190,Z3994⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4119,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1319 82),(R Z2376 u106 106),Z3574⟩,⟨(R u15 Z518 15),(R u34 Z1715 34),Z2678,Z3789⟩,⟨(R u15 Z778 15),(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128),Z3912⟩,⟨Z1046,Z2200,(R u63 Z3235 63),Z4015⟩⟩,⟨⟨⟨Z275,Z4137,Z275,Z275⟩,Z1397,(R Z2456 u40 40),Z3602⟩,⟨Z584,Z1780,(R (R Z2722 u55 55) u61 61),Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),(R u104 Z2041 104),Z2969,(R Z3931 u76 76)⟩,⟨(R u82 Z1115 82),Z2240,Z3328,(R (R Z4034 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1222 96),(R (R Z2323 u111 111) u125 125),Z3460⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4163,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,Z1506,(R u34 (R u18 Z2560 18) 34),Z3697⟩,⟨(R (R Z665 u79 79) u93 93),Z1852,Z2779,Z3863⟩,⟨Z940,Z2076,(R Z3093 u59 59),Z3957⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4105,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1260,Z2345,Z3525⟩,⟨(R u65 Z446 65),(R u96 (R u95 Z1634 95) 96),(R (R Z2646 u119 119) u123 123),Z3759⟩,⟨(R u15 Z725 15),Z1892,Z2872,(R Z3895 u76 76)⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),(R Z3198 u61 61),Z3999⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4123,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1329 82),(R u63 Z2385 63),Z3579⟩,⟨(R u15 Z524 15),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106) u114 114),Z2682,Z3799⟩,⟨(R u15 Z784 15),(R u104 (R u98 Z1944 98) 104),(R (R Z2934 u59 59) u61 61),Z3916⟩,⟨(R u18 Z1077 18),(R Z2220 u123 123),(R u63 Z3267 63),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4141,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1404,(R Z2461 u40 40),Z3632⟩,⟨(R u15 Z619 15),Z1791,Z2736,Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),(R u104 Z2045 104),Z2978,(R Z3936 u76 76)⟩,⟨Z1132,Z2255,Z3339,(R Z4040 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4064 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1228 96),(R Z2327 u125 125),Z3465⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,Z1510,Z2598,Z3718⟩,⟨Z671,Z1862,Z2787,Z3874⟩,⟨Z970,Z2086,Z3112,(R Z3981 u87 87)⟩⟩,⟨⟨⟨Z146,Z4110,Z146,Z146⟩,Z1288,Z2359,Z3540⟩,⟨(R u65 Z452 65),(R u96 (R u95 Z1640 95) 96),Z2654,Z3764⟩,⟨(R u15 Z739 15),(R Z1900 u97 97),(R Z2881 u55 55),(R Z3901 u91 91)⟩,⟨Z1025,Z2172,Z3220,Z4007⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4128,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1344,(R u63 Z2394 63),Z3586⟩,⟨(R u15 Z530 15),Z1763,Z2693,Z3805⟩,⟨Z795,(R (R Z1979 u40 40) u55 55),Z2947,(R Z3921 u76 76)⟩,⟨(R u18 Z1089 18),Z2224,(R Z3290 u32 32),(R Z4025 u87 87)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4149,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u96 Z1433 96),(R (R Z2484 u111 111) u128 128),Z3641⟩,⟨Z625,(R Z1796 u97 97),(R Z2751 u125 125),Z3835⟩,⟨(R u82 Z907 82),(R u104 Z2052 104),Z2995,Z3941⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2273 u76 76) u106 106),Z3375,(R Z4045 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1239,Z2331,Z3491⟩,⟨(R u1 Z423 1),(R u96 Z1539 96),(R (R Z2619 u55 55) u59 59),Z3733⟩,⟨Z692,Z1874,Z2794,Z3880⟩,⟨(R u18 Z974 18),Z2103,(R (R Z3120 u123 123) u128 128),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4114,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1299 18),Z2369,Z3547⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R u34 (R u1 Z1666 1) 34),Z2664,Z3774⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1910 34),(R u104 Z2897 104),Z3907⟩,⟨Z1038,(R Z2193 u59 59),(R (R Z3224 u125 125) u128 128),Z4011⟩⟩,⟨⟨⟨Z249,Z4132,Z249,Z249⟩,(R (R Z1364 u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z3594⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z1769,Z2700,Z3810⟩,⟨(R u96 Z823 96),(R u104 Z1985 104),(R (R Z2964 u123 123) u125 125),(R Z3926 u76 76)⟩,⟨(R u82 Z1107 82),Z2231,Z3321,(R Z4030 u87 87)⟩⟩,⟨⟨⟨Z316,Z4155,Z316,Z316⟩,Z1453,Z2512,Z3661⟩,⟨(R u15 Z630 15),(R u34 Z1813 34),Z2756,Z3841⟩,⟨Z922,(R u104 Z2056 104),(R (R Z3015 u106 106) u114 114),Z3947⟩,⟨Z1185,Z2294,Z3399,(R Z4049 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4056 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1198,Z2307,Z3452⟩,⟨⟨Z330,Z4160,Z330,Z330⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3684⟩,⟨Z638,(R u104 (R u98 Z1836 98) 104),Z2768,Z3858⟩,⟨Z936,Z2065,Z3086,Z3953⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4101,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1251,Z2339,Z3501⟩,⟨(R u65 Z440 65),Z1546,(R Z2643 u119 119),Z3749⟩,⟨Z720,Z1886,(R Z2805 u114 114),Z3885⟩,⟨(R u82 Z997 82),(R (R Z2115 u97 97) u106 106),Z3192,Z3995⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4120,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1323 82),(R Z2377 u106 106),Z3575⟩,⟨(R u15 Z519 15),(R u34 Z1719 34),Z2679,Z3791⟩,⟨(R u15 Z779 15),(R u98 Z1937 98),Z2912,Z3913⟩,⟨(R (R Z1070 u87 87) u93 93),Z2211,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4016⟩⟩,⟨⟨⟨Z287,Z4138,Z287,Z287⟩,Z1398,Z2458,Z3603⟩,⟨Z588,Z1781,(R (R Z2724 u55 55) u61 61),Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),(R u104 Z2042 104),Z2971,(R Z3932 u76 76)⟩,⟨(R u82 Z1120 82),Z2241,Z3333,(R Z4036 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4061 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1223 96),(R Z2324 u111 111),Z3462⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,Z1507,(R u34 (R u18 Z2561 18) 34),Z3703⟩,⟨(R (R Z667 u79 79) u93 93),Z1854,Z2781,Z3866⟩,⟨Z941,Z2077,(R Z3094 u59 59),Z3958⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4106,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1271,Z2354,Z3536⟩,⟨(R u65 Z447 65),(R u96 (R u95 Z1635 95) 96),Z2647,Z3761⟩,⟨(R u15 Z726 15),Z1893,Z2874,Z3896⟩,⟨(R u82 Z1009 82),(R u34 Z2128 34),(R Z3199 u61 61),Z4000⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4124,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1332 82),(R u63 Z2388 63),Z3581⟩,⟨(R u15 Z525 15),Z1746,Z2690,Z3800⟩,⟨(R u15 Z786 15),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3917⟩,⟨(R u18 Z1081 18),(R (R Z2221 u111 111) u123 123),(R u63 Z3269 63),(R Z4022 u87 87)⟩⟩,⟨⟨⟨Z300,Z4143,Z300,Z300⟩,Z1410,(R u104 Z2472 104),Z3635⟩,⟨(R u15 Z621 15),Z1792,(R (R Z2747 u119 119) u125 125),Z3831⟩,⟨(R u18 Z894 18),(R u104 Z2046 104),Z2990,(R Z3937 u76 76)⟩,⟨Z1135,Z2257,Z3341,(R Z4041 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4079,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1231 u87 87),(R (R Z2328 u111 111) u125 125),Z3467⟩,⟨(R u1 Z417 1),(R Z1522 u32 32),Z2604,Z3719⟩,⟨Z674,Z1866,Z2788,Z3875⟩,⟨(R u18 Z971 18),Z2088,Z3113,(R Z3982 u87 87)⟩⟩,⟨⟨⟨Z159,Z4111,Z159,Z159⟩,(R u18 Z1290 18),Z2363,Z3542⟩,⟨Z460,(R u96 Z1644 96),Z2655,Z3765⟩,⟨(R u15 Z742 15),(R Z1901 u97 97),(R (R Z2882 u40 40) u55 55),(R Z3902 u93 93)⟩,⟨Z1027,Z2174,Z3221,Z4008⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4129,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1349,(R u63 Z2396 63),Z3589⟩,⟨(R u15 Z531 15),Z1764,(R Z2696 u114 114),Z3806⟩,⟨(R u96 Z817 96),(R (R Z1982 u40 40) u55 55),(R (R Z2959 u123 123) u125 125),(R (R Z3922 u76 76) u87 87)⟩,⟨(R u18 Z1094 18),Z2228,Z3317,(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z310,Z4151,Z310,Z310⟩,(R u96 Z1438 96),Z2488,Z3642⟩,⟨Z626,Z1799,(R (R Z2752 u119 119) u125 125),Z3837⟩,⟨(R u82 Z910 82),(R u104 Z2053 104),Z2998,(R Z3943 u87 87)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2275 u76 76) u106 106),Z3380,(R Z4046 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4093,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1242,Z2332,Z3493⟩,⟨(R u1 Z424 1),(R u96 Z1540 96),(R (R Z2620 u55 55) u59 59),Z3735⟩,⟨Z694,Z1875,Z2795,Z3881⟩,⟨(R u18 Z981 18),Z2106,(R Z3121 u123 123),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4115,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1303 18),Z2370,Z3553⟩,⟨Z512,(R u34 (R u1 Z1668 1) 34),Z2665,Z3784⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 Z1911 34),Z2898,Z3908⟩,⟨Z1039,(R Z2195 u59 59),(R (R Z3225 u125 125) u128 128),Z4012⟩⟩,⟨⟨⟨Z261,Z4133,Z261,Z261⟩,(R (R Z1366 u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3595⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z1770,Z2706,Z3813⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2010 u111 111) u119 119),Z2965,(R Z3928 u76 76)⟩,⟨(R u82 Z1108 82),Z2233,Z3323,(R Z4031 u87 87)⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4156,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1455,Z2513,Z3665⟩,⟨(R u15 Z631 15),(R u34 Z1814 34),Z2757,Z3845⟩,⟨Z924,(R u104 Z2057 104),(R (R Z3016 u106 106) u114 114),Z3949⟩,⟨Z1186,(R Z2297 u61 61),Z3403,(R Z4051 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4057 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1201,Z2309,Z3456⟩,⟨⟨Z333,Z4161,Z333,Z333⟩,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3686⟩,⟨Z651,(R u104 (R u98 Z1837 98) 104),Z2773,Z3860⟩,⟨Z937,Z2070,Z3090,Z3955⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4103,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1254,Z2341,Z3505⟩,⟨(R u65 Z441 65),(R Z1551 u93 93),(R Z2644 u123 123),Z3756⟩,⟨Z721,Z1887,Z2859,Z3886⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3194,Z3996⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4121,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1325 82),(R Z2380 u106 106),Z3577⟩,⟨Z521,(R u34 (R Z1729 u2 2) 34),Z2680,Z3792⟩,⟨(R u15 Z781 15),(R u104 (R u98 Z1942 98) 104),Z2922,Z3914⟩,⟨(R Z1074 u93 93),(R (R Z2217 u111 111) u123 123),(R u63 Z3265 63),(R (R Z4017 u87 87) u91 91)⟩⟩,⟨⟨⟨Z288,Z4139,Z288,Z288⟩,Z1402,(R Z2459 u40 40),Z3613⟩,⟨Z590,Z1789,(R (R Z2726 u55 55) u61 61),Z3827⟩,⟨(R u82 (R u65 Z862 65) 82),(R u104 Z2043 104),Z2972,(R Z3934 u76 76)⟩,⟨(R u82 Z1121 82),Z2242,Z3335,(R Z4038 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4062 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1225 96),(R (R Z2325 u111 111) u125 125),Z3463⟩,⟨⟨(R Z377 u40 40),Z4165,(R Z377 u40 40),(R Z377 u40 40)⟩,Z1508,Z2594,Z3704⟩,⟨(R (R Z668 u79 79) u93 93),Z1855,Z2782,Z3868⟩,⟨Z953,Z2080,(R Z3096 u59 59),Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1282 u91 91) u93 93),Z2357,Z3538⟩,⟨(R u65 Z449 65),(R u96 (R u95 Z1637 95) 96),Z2652,Z3762⟩,⟨(R u15 Z729 15),Z1894,Z2877,Z3898⟩,⟨(R u82 Z1011 82),(R u34 Z2131 34),(R Z3200 u61 61),Z4003⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4125,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1334 82),(R u63 Z2390 63),Z3582⟩,⟨Z528,Z1751,Z2691,Z3801⟩,⟨Z788,Z1958,(R (R Z2938 u59 59) u61 61),(R Z3918 u76 76)⟩,⟨(R u18 Z1083 18),(R (R Z2222 u111 111) u123 123),(R u63 Z3270 63),(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z303,Z4145,Z303,Z303⟩,Z1414,Z2474,Z3637⟩,⟨(R u15 Z622 15),(R Z1794 u97 97),(R (R Z2748 u119 119) u125 125),Z3832⟩,⟨(R u18 (R Z900 u2 2) 18),(R u104 Z2047 104),Z2991,(R Z3938 u76 76)⟩,⟨Z1141,Z2266,Z3352,(R Z4042 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4081,Z88,Z88⟩,Z1235,Z2329,Z3488⟩,⟨(R u1 Z420 1),(R Z1526 u32 32),(R (R Z2615 u55 55) u59 59),Z3722⟩,⟨Z680,Z1867,Z2789,Z3876⟩,⟨(R u18 Z972 18),Z2089,(R (R Z3118 u123 123) u128 128),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4112,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1293 18),Z2364,Z3543⟩,⟨Z471,(R (R u96 Z1658 96) u128 128),Z2656,Z3769⟩,⟨(R (R u15 Z745 15) u31 31),(R Z1903 u97 97),(R (R Z2883 u40 40) u55 55),Z3904⟩,⟨Z1032,Z2179,Z3222,Z4009⟩⟩,⟨⟨⟨Z244,Z4130,Z244,Z244⟩,Z1355,(R u63 (R u15 Z2398 15) 63),Z3591⟩,⟨Z536,Z1765,(R Z2697 u114 114),Z3808⟩,⟨Z818,(R (R Z1983 u40 40) u55 55),(R (R Z2960 u123 123) u125 125),(R (R Z3923 u76 76) u91 91)⟩,⟨(R u18 Z1095 18),Z2229,Z3318,(R Z4028 u87 87)⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4153,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1444 u76 76) u91 91),Z2499,Z3644⟩,⟨Z627,(R u34 Z1801 34),Z2753,Z3839⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u104 Z2054 104),Z3004,(R Z3944 u91 91)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2276,Z3395,(R Z4047 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4095,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1245,Z2333,Z3495⟩,⟨(R u1 Z426 1),(R u96 Z1541 96),Z2623,Z3738⟩,⟨Z695,Z1877,Z2799,Z3882⟩,⟨(R u18 Z983 18),Z2109,(R (R Z3122 u123 123) u128 128),Z3991⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4116,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1306 18),Z2371,Z3560⟩,⟨(R u15 Z513 15),(R u34 (R u1 Z1669 1) 34),Z2671,Z3786⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 Z1922 34),(R u104 Z2901 104),Z3909⟩,⟨Z1043,(R Z2196 u59 59),(R (R Z3226 u125 125) u128 128),Z4013⟩⟩,⟨⟨⟨Z262,Z4135,Z262,Z262⟩,(R (R Z1367 u31 31) u59 59),Z2435,Z3596⟩,⟨Z571,Z1777,Z2707,Z3816⟩,⟨(R u18 (R u1 Z836 1) 18),(R u104 Z2039 104),Z2966,(R Z3929 u76 76)⟩,⟨(R u82 Z1109 82),Z2235,Z3325,(R Z4032 u87 87)⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4157,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1464,Z2525,Z3670⟩,⟨(R u15 Z632 15),(R u104 (R u98 Z1826 98) 104),Z2761,Z3848⟩,⟨Z926,(R u104 Z2059 104),(R (R Z3017 u106 106) u114 114),Z3950⟩,⟨Z1188,(R Z2299 u61 61),Z3405,(R Z4053 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4059 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1208 u32 32),Z2320,Z3458⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4162,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,Z1500,(R u34 (R u18 Z2557 18) 34),Z3688⟩,⟨Z653,(R u98 Z1839 98),Z2778,Z3861⟩,⟨Z938,Z2074,(R Z3092 u59 59),Z3956⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1259,Z2343,Z3506⟩,⟨(R u65 Z443 65),(R u96 (R u95 Z1633 95) 96),(R (R Z2645 u119 119) u123 123),Z3758⟩,⟨Z723,Z1888,Z2870,Z3889⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3195,Z3997⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4122,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1328 82),(R Z2381 u106 106),Z3578⟩,⟨Z522,(R u98 Z1735 98),Z2681,Z3793⟩,⟨(R u15 Z782 15),(R u104 (R u98 Z1943 98) 104),(R (R Z2933 u59 59) u61 61),Z3915⟩,⟨Z1076,(R (R Z2219 u111 111) u123 123),(R u63 Z3266 63),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨Z293,Z4140,Z293,Z293⟩,Z1403,(R Z2460 u40 40),Z3620⟩,⟨Z618,Z1790,Z2732,Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 Z2044 104),Z2977,(R Z3935 u76 76)⟩,⟨Z1130,Z2254,Z3337,(R Z4039 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4063 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1226 96),(R (R Z2326 u111 111) u125 125),Z3464⟩,⟨⟨(R Z378 u40 40),Z4166,(R Z378 u40 40),(R Z378 u40 40)⟩,Z1509,Z2597,Z3706⟩,⟨(R (R Z670 u79 79) u93 93),Z1860,Z2783,Z3873⟩,⟨(R (R Z964 u87 87) u91 91),Z2083,Z3111,Z3960⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1283 u91 91) u93 93),Z2358,Z3539⟩,⟨(R u65 Z450 65),(R u96 (R u95 Z1638 95) 96),Z2653,Z3763⟩,⟨(R u15 Z735 15),Z1898,(R (R Z2880 u40 40) u55 55),(R Z3900 u87 87)⟩,⟨Z1023,Z2170,(R Z3201 u61 61),Z4006⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4127,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1343,(R u63 (R u15 Z2392 15) 63),Z3585⟩,⟨(R u15 Z529 15),Z1752,Z2692,Z3803⟩,⟨Z790,Z1971,Z2946,(R Z3920 u76 76)⟩,⟨(R u18 Z1087 18),Z2223,(R u63 Z3272 63),(R Z4024 u87 87)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4147,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1420 u32 32),(R u104 Z2476 104),Z3639⟩,⟨Z624,(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),Z3833⟩,⟨(R u82 Z906 82),(R u104 Z2051 104),Z2992,(R Z3939 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2271 u76 76) u106 106),Z3353,(R Z4044 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1236,Z2330,Z3489⟩,⟨(R u1 Z421 1),(R u96 Z1538 96),(R (R Z2616 u55 55) u59 59),Z3724⟩,⟨Z690,Z1868,Z2793,Z3879⟩,⟨(R u18 Z973 18),Z2102,(R (R Z3119 u123 123) u128 128),(R Z3984 u91 91)⟩⟩,⟨⟨⟨Z194,Z4113,Z194,Z194⟩,(R u18 Z1297 18),Z2365,Z3545⟩,⟨Z472,(R u34 (R u1 Z1663 1) 34),Z2657,Z3773⟩,⟨(R (R u15 Z747 15) u31 31),Z1905,(R (R Z2884 u40 40) u55 55),Z3906⟩,⟨Z1037,(R Z2191 u59 59),Z3223,Z4010⟩⟩,⟨⟨⟨Z247,Z4131,Z247,Z247⟩,(R (R Z1363 u31 31) u59 59),(R u63 Z2399 63),Z3593⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1768,(R Z2699 u114 114),Z3809⟩,⟨(R u96 Z819 96),(R Z1984 u55 55),(R (R Z2961 u123 123) u125 125),(R (R Z3924 u76 76) u93 93)⟩,⟨(R u82 Z1103 82),Z2230,Z3319,(R Z4029 u87 87)⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4154,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1452,Z2511,Z3651⟩,⟨Z628,(R u34 Z1802 34),Z2755,Z3840⟩,⟨Z917,(R u104 Z2055 104),(R (R Z3012 u106 106) u114 114),(R Z3945 u93 93)⟩,⟨Z1182,Z2281,Z3397,(R Z4048 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1247,Z2335,Z3496⟩,⟨Z429,(R u96 Z1542 96),(R (R Z2641 u119 119) u123 123),Z3739⟩,⟨Z718,Z1880,(R Z2802 u114 114),Z3883⟩,⟨(R u18 Z985 18),(R (R Z2112 u97 97) u106 106),Z3177,Z3993⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4118,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1316 82),Z2375,Z3572⟩,⟨Z515,(R u34 Z1714 34),Z2673,Z3787⟩,⟨Z777,(R u104 (R u98 Z1932 98) 104),(R u104 Z2904 104),Z3910⟩,⟨Z1044,Z2198,(R (R Z3227 u125 125) u128 128),Z4014⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4136,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1394,Z2448,Z3598⟩,⟨Z574,Z1778,(R (R Z2721 u55 55) u61 61),Z3817⟩,⟨(R u18 (R u1 Z838 1) 18),(R u104 Z2040 104),Z2968,(R Z3930 u76 76)⟩,⟨(R u82 Z1113 82),Z2236,Z3327,(R Z4033 u87 87)⟩⟩,⟨⟨⟨Z319,Z4158,Z319,Z319⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3680⟩,⟨(R u15 Z633 15),(R u98 Z1827 98),Z2762,Z3849⟩,⟨Z934,(R u104 Z2060 104),Z3071,Z3951⟩,⟨Z1189,(R Z2300 u61 61),Z3424,(R Z4054 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
