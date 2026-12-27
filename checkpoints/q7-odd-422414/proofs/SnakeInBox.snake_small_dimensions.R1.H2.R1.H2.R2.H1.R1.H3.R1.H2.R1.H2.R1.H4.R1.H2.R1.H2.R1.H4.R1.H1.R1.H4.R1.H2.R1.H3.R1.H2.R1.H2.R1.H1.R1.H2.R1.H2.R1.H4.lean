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
private def s2209542 : Store4 := (node (node (node (node (node (lf 155655) (lf 32439284424723) (lf 106994141370980030466244642) (lf 3490139)) (node (lf 10035244966473436872712) (lf 16980091037) (lf 139104396091627) (lf 3539327)) (node (lf 51131384569877) (lf 1504253957890424846) (lf 136905573990584) (lf 15033172003)) (node (lf 3825606697) (lf 16711885015) (lf 3162411) (lf 123159127523406))) (node (node (lf 10134610055) (lf 12416622771) (lf 128108608643271) (lf 3457383)) (node (lf 14161240211) (lf 811075) (lf 16175177961) (lf 133050571571216)) (node (lf 1288081172622163990) (lf 63228026183699) (lf 139104597409980) (lf 548910)) (node (lf 58827026554891) (lf 990912328639266970) (lf 3424567) (lf 138552827412566))) (node (node (lf 5033517067) (lf 1396146124410372118) (lf 108807751456828358694338600) (lf 3441009)) (node (lf 5838659591) (lf 127008023044231) (lf 134156727894194) (lf 15704342552)) (node (lf 15100813469) (lf 1810649) (lf 3260675) (lf 14630469686)) (node (lf 15906218155) (lf 14832853149) (lf 3309885) (lf 15435874405))) (node (node (lf 94567664820362) (lf 1414163272303001642) (lf 130307900334283) (lf 3424633)) (node (lf 50031738724379) (lf 99739700883462732043010058) (lf 16980582645) (lf 131951865233436)) (node (lf 1368103) (lf 118211661586583) (lf 3424537) (lf 15704342586)) (node (lf 26941189333009) (lf 778319) (lf 3440975) (lf 136355548954736)))) (node (node (node (lf 1335431) (lf 92487031301390908245950482) (lf 133056612294818) (lf 3375457)) (node (lf 1812127763) (lf 1548473) (lf 138554573168874) (lf 9664053264)) (node (lf 8117288054694580748428) (lf 16175079631) (lf 70926889558125) (lf 15704342563)) (node (lf 12416524455) (lf 51133398278219) (lf 3359023) (lf 131955220676686))) (node (node (lf 13355901063) (lf 12685090997) (lf 1044962122311188646) (lf 3309929)) (node (lf 12147990677) (lf 47834058006599) (lf 132506990739632) (lf 286744)) (node (lf 1318945) (lf 14698602707) (lf 1056863) (lf 15033172014)) (node (lf 90068884532266470469812234) (lf 68725987057755) (lf 3178809) (lf 128657491050586))) (node (node (lf 10403045515) (lf 31339772715033) (lf 136904835915945) (lf 3539313)) (node (lf 14362534034) (lf 5973286983) (lf 2007157) (lf 16912449560)) (node (lf 417827) (lf 1810581) (lf 3416479) (lf 15704342582)) (node (lf 15906349229) (lf 139103322218653) (lf 3227973) (lf 16643981413))) (node (node (lf 5301739535) (lf 1548349) (lf 129758144315562) (lf 3187075)) (node (lf 6107127819) (lf 120410416439435) (lf 1135043461982863540) (lf 376867)) (node (lf 30239724199943) (lf 118761685827734) (lf 3440927) (lf 16912449594)) (node (lf 11216124826914660876304) (lf 106390194929471084095537184) (lf 3162451) (lf 138555109113976)))) (node (node (node (lf 89070240874630) (lf 133052920774802) (lf 958565) (lf 3514795)) (node (lf 5570256915) (lf 1515681) (lf 1974385) (lf 113259361976336)) (node (lf 8117414157133615890572) (lf 16107962574) (lf 68727329366077) (lf 16241279011)) (node (lf 15637881001) (lf 12765570287955625000986) (lf 3506479) (lf 119861129461846))) (node (node (lf 40133852274697) (lf 9002857885867424759956) (lf 66528037642343) (lf 3457387)) (node (lf 30238247673875) (lf 56630151012359) (lf 1666395641519816754) (lf 475160)) (node (lf 2214797329) (lf 133605361377491) (lf 8658067553) (lf 16107044910)) (node (lf 3288703019) (lf 68725718605853) (lf 3359035) (lf 138553095848026))) (node (node (lf 13624369291) (lf 11511308765289616048152) (lf 136355549880488) (lf 3506547)) (node (lf 84628054252200188107210772) (lf 50033081294923) (lf 13724936101522781798452) (lf 10469457948)) (node (lf 1466531) (lf 48934106587159) (lf 3547567) (lf 16912449590)) (node (lf 25841409253391) (lf 6510338135) (lf 3162439) (lf 133056342933606))) (node (node (lf 3154239495) (lf 68723570860077) (lf 62129722712141) (lf 3416479)) (node (lf 120407060603027) (lf 128656686538890) (lf 13872528070710125199448) (lf 475171)) (node (lf 88859811084653856798556166) (lf 66526963769431) (lf 3178789) (lf 15435874371)) (node (lf 11879653521) (lf 15101305049) (lf 3359063) (lf 11879653521)))) (node (node (node (lf 4764852231) (lf 7852171315) (lf 1612345848116297798) (lf 3342691)) (node (lf 10403111059) (lf 103366442483872) (lf 1657395039200706664) (lf 9664503824)) (node (lf 1812127759) (lf 1728595) (lf 14020102025498287898684) (lf 16912449571)) (node (lf 58827026571307) (lf 120960977617098) (lf 3162419) (lf 128657222615126))) (node (node (lf 2885804043) (lf 30239992635415) (lf 66527500754985) (lf 3342701)) (node (lf 3691175955) (lf 98531217821732469624815622) (lf 134706483716275) (lf 14630469656)) (node (lf 53328528777241) (lf 1777875) (lf 3162371) (lf 475190)) (node (lf 7315267629) (lf 15101305051) (lf 3506491) (lf 131956428636256))) (node (node (lf 15944059559947) (lf 33539064487979) (lf 1630362445917470794) (lf 3342709)) (node (lf 3959660571) (lf 58829979639883) (lf 136905641320629) (lf 123155772080156)) (node (lf 1417385) (lf 12617996333166656897046) (lf 3490065) (lf 14630469690)) (node (lf 1360112928808026126) (lf 6376087631) (lf 3244363) (lf 133056611369066))) (node (node (lf 113809185431687) (lf 12685058205) (lf 68727060930637) (lf 3408255)) (node (lf 119857237680266) (lf 7315628109) (lf 136905641238713) (lf 13825761358)) (node (lf 1384489) (lf 66526963769417) (lf 3309861) (lf 16643981379)) (node (lf 1466419) (lf 1859683) (lf 3490135) (lf 1466419))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225878470707) (lf 133606435250403) (lf 3539291)) (node (lf 11879456909) (lf 139100905971869) (lf 132507057873069) (lf 9663873040)) (node (lf 85835946946058649289785356) (lf 12322848423038629232654) (lf 1121530463204868280) (lf 15033720928)) (node (lf 7046832169) (lf 136904298930391) (lf 3244331) (lf 13825253454))) (node (node (lf 11208351879) (lf 12685058227) (lf 127558852821190) (lf 3506535)) (node (lf 14161436819) (lf 630857) (lf 132507057856689) (lf 136349106503696)) (node (lf 1288081172622163982) (lf 12470404365078690807826) (lf 139104597278908) (lf 13825065006)) (node (lf 58827831861259) (lf 120410617757850) (lf 3473719) (lf 123159932829786))) (node (node (lf 80396297311661228071944203) (lf 1515577) (lf 108807751488355205353373736) (lf 3457393)) (node (lf 5838921751) (lf 117661570228358) (lf 134156727763122) (lf 16107044888)) (node (lf 15100813457) (lf 2007257) (lf 3293443) (lf 15033172022)) (node (lf 12685025453) (lf 139103053766813) (lf 3350935) (lf 15704342629))) (node (node (lf 1171471) (lf 1414163272303001626) (lf 130307900137643) (lf 3449251)) (node (lf 3959644179) (lf 99740291179273090748661770) (lf 139104933028021) (lf 133051376877596)) (node (lf 30239724216359) (lf 118761685926086) (lf 3391773) (lf 16107044922)) (node (lf 62125695688745) (lf 1843297) (lf 3457359) (lf 138554572243056)))) (node (node (node (lf 1204363) (lf 92487031319405306755432466) (lf 827491) (lf 3408225)) (node (lf 3422740499) (lf 1548465) (lf 131957302050988) (lf 9664118800)) (node (lf 8117414157133615939732) (lf 15101190289) (lf 70926889558077) (lf 15704809578)) (node (lf 15637749927) (lf 51133398278171) (lf 3408175) (lf 133054732320846))) (node (node (lf 13356032135) (lf 12416622741) (lf 127558852591782) (lf 3342697)) (node (lf 98966516703378) (lf 56630151028807) (lf 1990771) (lf 1335320)) (node (lf 2214830105) (lf 16309215443) (lf 25636634718) (lf 827438)) (node (lf 94569476931722) (lf 53332555816989) (lf 3211577) (lf 131956025983066))) (node (node (lf 11476787339) (lf 66524279136297) (lf 136905372803241) (lf 3359091)) (node (lf 14362534022) (lf 7047028807) (lf 68727597867123) (lf 10940022812)) (node (lf 811043) (lf 1098999269854691476) (lf 3449251) (lf 16107044918)) (node (lf 26941189349415) (lf 16980353181) (lf 3260741) (lf 16912449637))) (node (node (lf 43433863553039) (lf 33539064504349) (lf 129207784521898) (lf 3219847)) (node (lf 6107389979) (lf 129206509461643) (lf 2039929) (lf 1335342)) (node (lf 56628540203047) (lf 118211594469526) (lf 3473695) (lf 13825065027)) (node (lf 11879686289) (lf 12987084341976450695200) (lf 3277139) (lf 11879686289)))) (node (node (node (lf 1105927) (lf 1482805) (lf 1892455) (lf 3539297)) (node (lf 5570453523) (lf 1450145) (lf 62129722695729) (lf 117657408552976)) (node (lf 2214813719) (lf 15034073232) (lf 14020102025498824900700) (lf 16241680498)) (node (lf 8560118009301034123400) (lf 12765570287955624935450) (lf 3522863) (lf 123159664394326))) (node (node (lf 9664798854) (lf 31339772796967) (lf 62129454243913) (lf 3506539)) (node (lf 3691192343) (lf 56630687883271) (lf 1666395641519685682) (lf 548888)) (node (lf 6509830169) (lf 120410953375891) (lf 8658034801) (lf 16241279022)) (node (lf 4094009387) (lf 68725987057741) (lf 3391803) (lf 15033213024))) (node (node (lf 13624500363) (lf 16711622837) (lf 1925227) (lf 3539315)) (node (lf 84628054252200188107210760) (lf 58829174317131) (lf 13724936103172250566708) (lf 113260167282716)) (node (lf 1859747) (lf 48934106488855) (lf 3383707) (lf 548922)) (node (lf 1360113478899417126) (lf 6510338127) (lf 3211591) (lf 136354877866086))) (node (node (lf 5301723143) (lf 68723570860061) (lf 62129722712109) (lf 3539325)) (node (lf 120407060603019) (lf 128657491845258) (lf 13872528070710125199416) (lf 1335354)) (node (lf 88859811120682653817520134) (lf 53332287348761) (lf 3195173) (lf 15704342595)) (node (lf 16174686377) (lf 15101304993) (lf 3408215) (lf 16174686377)))) (node (node (node (lf 2617434119) (lf 4094107701) (lf 1612345848116297766) (lf 3359079)) (node (lf 12013723795) (lf 581699) (lf 13577380161132188991536) (lf 126453501706256)) (node (lf 6375563279) (lf 63228026216531) (lf 139104664527037) (lf 16912769148)) (node (lf 58827831877675) (lf 990912328639266970) (lf 3309875) (lf 131955757547606))) (node (node (lf 5033287691) (lf 1396146674501828646) (lf 57731273269289) (lf 3285391)) (node (lf 5838659603) (lf 127008023109831) (lf 134706483585203) (lf 15033171992)) (node (lf 53328528744465) (lf 1810643) (lf 3187075) (lf 548918)) (node (lf 7315365933) (lf 139103322218715) (lf 3522875) (lf 133055940280416))) (node (node (lf 42333143965709) (lf 33539064487963) (lf 1630362445917470762) (lf 3252619)) (node (lf 6107144219) (lf 50033081278475) (lf 16980549875) (lf 10469810204)) (node (lf 1482921) (lf 12617996333166656798742) (lf 3391763) (lf 15033172026)) (node (lf 1450033) (lf 778331) (lf 3342667) (lf 136355146301546))) (node (node (lf 1187857) (lf 16980091061) (lf 68727060930605) (lf 3441023)) (node (lf 119857170497674) (lf 1695823) (lf 136904835801273) (lf 14362001443)) (node (lf 3288670247) (lf 53332287234073) (lf 3326245) (lf 16912449603)) (node (lf 32439284441139) (lf 63229100089443) (lf 3359067) (lf 32439284441139))))) (node (node (node (node (lf 1138823) (lf 63225610002451) (lf 128658297348258) (lf 3342685)) (node (lf 11879587985) (lf 139100905906333) (lf 139104127639725) (lf 85771570872336)) (node (lf 88521223397525) (lf 13893198023) (lf 136904768684216) (lf 1335397)) (node (lf 7046897705) (lf 16711950553) (lf 3309867) (lf 126457662455886))) (node (node (lf 13355835527) (lf 12148170901) (lf 127558852821158) (lf 3539303)) (node (lf 15944596496403) (lf 1459221259950293058) (lf 16175177905) (lf 138548129792016)) (node (lf 1288081172622131214) (lf 12470512451469747699730) (lf 139104060407996) (lf 14362001454)) (node (lf 90067113590792198824411146) (lf 1810525) (lf 3506487) (lf 14630559834))) (node (node (lf 10403029131) (lf 31339772813337) (lf 136905372803303) (lf 3482023)) (node (lf 84023517546404981246148614) (lf 126457663250566) (lf 1099011914909499570) (lf 16241279000)) (node (lf 319523) (lf 1777813) (lf 3326211) (lf 827446)) (node (lf 15906250925) (lf 16980386013) (lf 3547567) (lf 16107044965))) (node (node (lf 25839664226315) (lf 1414163272302936090) (lf 129758144512202) (lf 3473785)) (node (lf 6107127827) (lf 99740291233316286277107722) (lf 16712114357) (lf 136349911810076)) (node (lf 56628003282983) (lf 118761685926038) (lf 3359007) (lf 16241279034)) (node (lf 62125695688721) (lf 53332555800609) (lf 3490127) (lf 136355683172466)))) (node (node (node (lf 1335435) (lf 98968060313746) (lf 860261) (lf 3473761)) (node (lf 5570224147) (lf 1548449) (lf 138554371817644) (lf 9664151568)) (node (lf 8117414157133615939724) (lf 16174932113) (lf 70926889492541) (lf 16107044899)) (node (lf 12416589993) (lf 50033349713947) (lf 3440943) (lf 136353267253326))) (node (node (lf 13745036271623) (lf 16443187381) (lf 127008761233574) (lf 3391851)) (node (lf 1237015) (lf 56630687948871) (lf 64329148424243) (lf 376856)) (node (lf 2214830097) (lf 16309248211) (lf 8658067577) (lf 15435874350)) (node (lf 1053936882281627786) (lf 68725718605901) (lf 3277113) (lf 133055537627226))) (node (node (lf 13624270987) (lf 66524279136281) (lf 131957033582760) (lf 3391859)) (node (lf 31338296188951) (lf 7047159881) (lf 66528306159669) (lf 10469359644)) (node (lf 1368227) (lf 1761367) (lf 3482023) (lf 16241279030)) (node (lf 26941189349391) (lf 1135030266232520860) (lf 3293509) (lf 128658296356966))) (node (node (lf 3154239499) (lf 68723570860085) (lf 1941613) (lf 3375485)) (node (lf 50031738707987) (lf 129207314768011) (lf 66528306077785) (lf 442403)) (node (lf 56628003266567) (lf 1777753) (lf 3490079) (lf 14362001475)) (node (lf 16174686381) (lf 12987084341976450662432) (lf 3293523) (lf 16174686381)))) (node (node (node (lf 1543626759) (lf 3825639475) (lf 57731273482279) (lf 3162467)) (node (lf 82814444134824463330082835) (lf 12685090993) (lf 70926084186161) (lf 119856431841296)) (node (lf 2214813711) (lf 16107815056) (lf 14020102025498824900668) (lf 16643981347)) (node (lf 1400875) (lf 12765570287405265141786) (lf 3178801) (lf 14362124374))) (node (node (lf 1138699) (lf 31339772796951) (lf 62129454243881) (lf 3539307)) (node (lf 5838675991) (lf 98530627489893313900199942) (lf 1666395090623021106) (lf 13825064984)) (node (lf 6509830161) (lf 133605092909203) (lf 8658034785) (lf 16643981358)) (node (lf 7315234859) (lf 68725987057693) (lf 3440955) (lf 126458870415456))) (node (node (lf 7453250302387237781643) (lf 16711622825) (lf 59930565173291) (lf 3277173)) (node (lf 1269787) (lf 58829979623499) (lf 139104933028083) (lf 117658213859356)) (node (lf 434221) (lf 47834326425623) (lf 3391755) (lf 13825065018)) (node (lf 1360113478899417102) (lf 794719) (lf 3342663) (lf 138553901154406))) (node (node (lf 5301985295) (lf 11658900734477227950124) (lf 68726792478797) (lf 3359103)) (node (lf 85772310036618) (lf 6241755211) (lf 13872528070710125068344) (lf 1335363)) (node (lf 127004935774343) (lf 48934106505241) (lf 3227941) (lf 16107044931)) (node (lf 16174686353) (lf 15101272225) (lf 3424599) (lf 16174686353)))) (node (node (node (lf 4764917767) (lf 7852204085) (lf 1612345848116068390) (lf 3408231)) (node (lf 14161207443) (lf 614467) (lf 1657395039200706608) (lf 128652524994576)) (node (lf 6375530511) (lf 50033618214931) (lf 139104127525053) (lf 442414)) (node (lf 32438747488267) (lf 120960977617050) (lf 3359031) (lf 133055269191766))) (node (node (lf 2885902347) (lf 1396146674501828630) (lf 66528037642313) (lf 3375473)) (node (lf 47832446984211) (lf 118211393151111) (lf 133605898215603) (lf 827416)) (node (lf 10805813393) (lf 2007251) (lf 3195139) (lf 13825065014)) (node (lf 11879686315) (lf 123709890977949) (lf 3178813) (lf 136354475212896))) (node (node (lf 86321394720907) (lf 33539064422427) (lf 1630362445917274154) (lf 3375481)) (node (lf 32437539397651) (lf 58829174300683) (lf 139104664576181) (lf 126454307012636)) (node (lf 1482925) (lf 12617996332616565440534) (lf 3211543) (lf 827450)) (node (lf 26941189365777) (lf 6376054863) (lf 3359055) (lf 138554169589866))) (node (node (lf 26939175837705) (lf 12684992669) (lf 68726792233005) (lf 3473791)) (node (lf 1286173) (lf 1504253957890457670) (lf 136905574121688) (lf 14362632278)) (node (lf 3825541159) (lf 66526963769369) (lf 3211559) (lf 117661569302606)) (node (lf 63225610018867) (lf 106993846205060452603936802) (lf 3391835) (lf 63225610018867))))) (node (node (node (node (lf 1204359) (lf 63225878437907) (lf 133056343859362) (lf 3318163)) (node (lf 1204243) (lf 1135011022027194524) (lf 139104396091565) (lf 9663963152)) (node (lf 6936696433977169445004) (lf 113813011087502) (lf 2072701) (lf 15436374118)) (node (lf 11879653543) (lf 1794139) (lf 3326251) (lf 128656685744206))) (node (node (lf 11208417415) (lf 16443154611) (lf 1044962122311188646) (lf 3178857)) (node (lf 29139004497941) (lf 1630279) (lf 16175145137) (lf 10469212184)) (node (lf 1288081172219478030) (lf 12470512453668770955282) (lf 1139544861982818492) (lf 14630469678)) (node (lf 90068884478223274941366282) (lf 53332555817037) (lf 3522871) (lf 126458467762266))) (node (node (lf 11476770955) (lf 66524279136309) (lf 132506789404841) (lf 3506545)) (node (lf 10134634630) (lf 126458200121478) (lf 133605831098546) (lf 16643981336)) (node (lf 352291) (lf 2007261) (lf 3350935) (lf 15435874358)) (node (lf 12684992653) (lf 15101304989) (lf 3178821) (lf 16241279077))) (node (node (lf 3154255887) (lf 1414162721943142426) (lf 129758144512170) (lf 3539321)) (node (lf 3959644171) (lf 129207314800843) (lf 16980549813) (lf 138548935098396)) (node (lf 56628540153895) (lf 972895731106496662) (lf 3408159) (lf 16643981370)) (node (lf 62125695672337) (lf 12987084341976450695256) (lf 3539279) (lf 138554706460786)))) (node (node (node (lf 1335443) (lf 133052988022946) (lf 893029) (lf 3490145)) (node (lf 3422773267) (lf 1515697) (lf 138554573168812) (lf 9664225296)) (node (lf 8117414155484147122316) (lf 16175079569) (lf 68727329366109) (lf 16107462768)) (node (lf 15637815465) (lf 12765570287955625001034) (lf 3457327) (lf 138552290541646))) (node (node (lf 22541666230281) (lf 16443220149) (lf 1908841) (lf 3441003)) (node (lf 1677910035) (lf 47834057990151) (lf 1666395641519816786) (lf 442392)) (node (lf 6509830173) (lf 16309182611) (lf 8658067569) (lf 15704342574)) (node (lf 1417261) (lf 51133398229021) (lf 3309881) (lf 136354072559706))) (node (node (lf 11476885643) (lf 66524279119897) (lf 136355080093864) (lf 3424627)) (node (lf 48932092911641) (lf 1663051) (lf 68727597867061) (lf 10469425180)) (node (lf 1400995) (lf 48934106587207) (lf 3514795) (lf 16643981366)) (node (lf 26941189316623) (lf 6510338139) (lf 3342661) (lf 131956831289446))) (node (node (lf 5301723147) (lf 33539064438813) (lf 68727060930667) (lf 3391869)) (node (lf 50031738707979) (lf 119860593516682) (lf 70926620893241) (lf 1335350)) (node (lf 56628540137479) (lf 53332287348809) (lf 3522847) (lf 14630469699)) (node (lf 132503030833297) (lf 12987084341976316444704) (lf 3342675) (lf 132503030833297)))) (node (node (node (lf 2617368583) (lf 4094074931) (lf 57731273252903) (lf 3309923)) (node (lf 12013707411) (lf 12685090977) (lf 70926084153393) (lf 123154966773776)) (node (lf 2214780943) (lf 16107962512) (lf 14020102025498824769596) (lf 16644333688)) (node (lf 32438747504683) (lf 120410684874907) (lf 3244337) (lf 126458199326806))) (node (node (lf 1812062219) (lf 31339772698647) (lf 66527500755017) (lf 3244397)) (node (lf 47832447000599) (lf 98531217785703672605851654) (lf 134706483716307) (lf 14362001432)) (node (lf 18143888220177) (lf 133605361344659) (lf 8657969249) (lf 16912449582)) (node (lf 4094042157) (lf 12839492372788972978204) (lf 3473723) (lf 128657893703776))) (node (node (lf 1155085) (lf 136351858458792) (lf 58830516477995) (lf 3309941)) (node (lf 1946378259) (lf 58829040082955) (lf 16712114419) (lf 119857237147676)) (node (lf 10773348927599370633250) (lf 12617996333166656897094) (lf 3457297) (lf 14362001466)) (node (lf 1360113478899384334) (lf 6376087639) (lf 3162443) (lf 131957099724906))) (node (node (lf 113809185431691) (lf 11658900734476825231388) (lf 68726792478765) (lf 3383707)) (node (lf 119857237680274) (lf 7315497035) (lf 13872528070709319761976) (lf 13825064995)) (node (lf 92370185240710) (lf 66526426882073) (lf 3260709) (lf 16241279043)) (node (lf 1080961228892078224) (lf 123709823844512) (lf 3473751) (lf 1080961228892078224)))) (node (node (node (lf 4765048839) (lf 7852236853) (lf 1612345298024710182) (lf 3424615)) (node (lf 12013756563) (lf 680003) (lf 1657395039200673840) (lf 131951059927056)) (node (lf 1288047087359016974) (lf 63227757748243) (lf 139104597410012) (lf 475182)) (node (lf 58827831894059) (lf 120960977551514) (lf 3408183) (lf 136353804124246))) (node (node (lf 5033385995) (lf 1396146674501730326) (lf 66528037642281) (lf 3408241)) (node (lf 3691175943) (lf 127007486173319) (lf 134156727894226) (lf 15435874328)) (node (lf 123705863938193) (lf 1728661) (lf 3227907) (lf 14362001462)) (node (lf 12684992683) (lf 16980353243) (lf 3277117) (lf 138553498501216))) (node (node (lf 95118293082253) (lf 32439015923739) (lf 1630361895557480490) (lf 3408249)) (node (lf 32437539397643) (lf 58829979607051) (lf 16443662517) (lf 128653330300956)) (node (lf 98967590600866) (lf 119311441748119) (lf 3375385) (lf 15435874362)) (node (lf 62125695688749) (lf 778327) (lf 3408207) (lf 133057014022256))) (node (node (lf 10035244966473436872716) (lf 16980091053) (lf 110016824881924623227781164) (lf 3506559)) (node (lf 33537319477275) (lf 1504253957890457614) (lf 136905574121656) (lf 14630469667)) (node (lf 7046766631) (lf 15101272279) (lf 3309863) (lf 119860592590926)) (node (lf 63225878454323) (lf 106994141352965631956762658) (lf 3473755) (lf 63225878454323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca23f5c33106c5 0xbf23f6c69703ca 0xa9c1b147ef87a6 0x1fce03381d48fe3) (w 0x15923fac6770c35 0x198c2c645658cee 0x4823fcc61f0fef 0x198c33047fb81d6)) (q (w 0x198433186408ffb 0x2006075875a8fff 0x1622401c4030845 0x10c427845898cee) (w 0x1e9c075875e900b 0x20262b28608900f 0x202e2a986750a55 0x1822406c6770cb9))) (q (q (w 0x19dc33a480f8cee 0x14ac409c6091023 0x197240bc3ed102b 0x19dc2d848198fea) (w 0x206e2a686208b63 0x204432e481d883e 0x201440fc52b1023 0x2036406859c9043)) (q (w 0xe62411c37d0d6d 0x62c228482585ce 0x20a633b863c904f 0x48c415c5510add) (w 0x15663088558905b 0x18f2417c16b03a5 0xddc35d48318b12 0x20d633f852a9067)))) (q (q (q (w 0x15bc29585510d01 0x163c322856a906f 0x20ee15383069073 0x1e8a41ec0eb0245) (w 0x75241fc3d507b6 0x19a42cc4841833e 0x16660ab82090ae2 0x14b4267826d0a29)) (q (w 0x1264414861a9087 0x20a641c81228c37 0x211609980b30249 0x1b7a423c2210419) (w 0x212636b86d305ce 0xfda425c2810219 0x130a426c39d0672 0x154c336484f89aa))) (q (q (w 0x2146308860e8aa7 0x1792429c6450bc5 0x21562c885e58c22 0xfaa2a5c54b0b41) (w 0x3cc00848579012 0x19dc2fd485981e2 0x16e242ec60910b7 0x19c42d9485f8a9e)) (q (w 0x1802431c56710c3 0x21643ac485f90be 0x1c0c00848658de6 0x1bce379801090cf) (w 0x15ec15285470b9d 0x21ae1e283f690d3 0x2132436c67b0a55 0x15342c7486f8776))))) (q (q (q (q (w 0x3e400580f690e3 0xf841ef877c81ef 0x21ce33b859c81f3 0x169243ac1f904c5) (w 0x15b411f88778a9e 0x21ee33185f490f3 0x19dc2f8487d8ad2 0x22062a5856890ff)) (q (w 0x220e2b688770481 0x19f2377c6ef0021 0x163e295858f0c8a 0x15442c9488583ae) (w 0x1cfc1b8874e8b27 0x21fc30448878e86 0x222e338866e9113 0x15ca2a7c54f0ad9))) (q (q (w 0x16ae0ab85ab0cd6 0xa9237ec6fd02bd 0x1c6c0af488d8b8e 0x55c2a3857a8e37) (w 0x15ee04e839c8a8f 0x42447c4d50a01 0x21842cf4891813e 0x225612082631127)) (q (w 0x119a44bc4d50981 0x17f41c848998806 0x19dc2ee45498a92 0x17f244ec6091137) (w 0x22862f9889f8ce2 0x1f8a451c881023d 0x15aa452c78f0612 0x22a618088a790a6)))) (q (q (q (w 0x22ae3cd84450f2d 0x22b6298852d0f79 0x22be29985370f79 0x22c63a185350e9d) (w 0x1682459c81b0bed 0x22d60eb87f78fee 0x22de364852f0d85 0x22e639188a90249)) (q (w 0x178245dc3df0e49 0xf8439145e18cc6 0xf7c1ed8790917b 0x23061748398917f) (w 0x42461c3db0f5d 0x1be400848c58dd6 0xf7c1ea87928df3 0x23261ea87b4918f))) (q (q (w 0xf543dd83fb0f6d 0x1c0e1ea87029197 0x23363da85350fa5 0x233e0eb88390249) (w 0x1b72227c44f0951 0x19fa468c75f01b2 0x15b62b6867f8c22 0x1f82469c8370249)) (q (w 0x22be45787b90a6a 0x127c46ac54d0c85 0x1c941b8873491af 0x6fc0e4846891b3) (w 0x12643ff84f691b7 0x9cc0cf826491bb 0x5640ae825691bf 0x238e331864e91c3)))))) (q (q (q (q (q (w 0x19dc32548e58b6a 0x23a623684a891cf 0x23ae3a0816b0f4d 0x13da2a9c5530c95) (w 0x1fdc11d464b8cba 0x762477c1d911db 0x19a429c48f18fee 0x55c001857111e7)) (q (w 0x6860cc81a111eb 0x13d247bc42f09e5 0x19c432648f986fa 0x23f60cf81d891f7) (w 0xa47fc24d0d75 0xfba29cc53b0a72 0x218430e43ef86fa 0x18fe445863e8a77))) (q (q (w 0x13da480c4c90a29 0xc1a481c23f101a 0x19c42c542c7858e 0x1cd22d9c5b3120b) (w 0x99a483c767033e 0x5ac0ec49098406 0x15462a885ba9217 0x101a47cc24d11f1)) (q (w 0x16c4336440782a6 0x15362a685a2921b 0x11aa487c2e7060d 0x192a025c04b009a) (w 0x1204233404d8862 0x244626484b08c97 0x244e1ea83e10f01 0x147a48ac83f05ce)))) (q (q (q (w 0x93435a49178992 0x246e13485229233 0x224c11d491d8992 0x2486240851e923f) (w 0x1aea491c24d0d6d 0xf543a1492587aa 0x24a610184b4924f 0x42495c3bf0731)) (q (w 0x228c11e47038e06 0x15c2451c24d0166 0x24b60ab85e90cd2 0x245a326c9050c99) (w 0x1ca2497c4af08da 0xf543db493187aa 0x24d632286309267 0x242422f89378b6e))) (q (q (w 0x24e63dd875b033e 0x24ee292822f0a3d 0x98a2a6c54d0c41 0x19c4316493d8406) (w 0x116a4a0c59f127f 0x122a49bc265126e 0x11b42924943894a 0x193c331862e928b)) (q (w 0x251e2a882608c9f 0x109a418c83103a9 0x2414316494982c2 0x241623684588c5b) (w 0x23b24a5c3470a49 0x19a42f448ed82d6 0x19a42eb45e98b8e 0xa9417085c70baf))))) (q (q (q (q (w 0x253e17383a2929b 0x148a4a8c42f09ed 0x58411f495389c2 0x255e237851892ab) (w 0xe8a4acc37f06c9 0x11bc24e495b8662 0x257e331861e92bb 0xdaa4b0c2bb060d)) (q (w 0xd924b1c0270056 0xce41b449658682 0x25a615e836a92cf 0x74a4b5c3410739) (w 0x8f24b6c23f0fee 0xc141b1496f9126 0x24be497845892e3 0x25ce21784c909f9))) (q (q (w 0x11324bac42f0a09 0x25de27e85010322 0x123a4bcc1770849 0x11944bdc46b0382) (w 0x1aae355801092fb 0x25be484820312dd 0x171a3fbc7f7047d 0x171e152800311e6)) (q (w 0x34c0528031005a 0x23d2016c13701a2 0x13fa479c1fb0402 0x16cc484497f885e) (w 0x21a643481569303 0x1c924c1c3430a3d 0x1c9a4c2c72307ba 0x1ca24c3c72507ae)))) (q (q (q (w 0x191a4c4c72307a6 0xcc41b246478c22 0x26361a384be9317 0x148a4c7c32d073a) (w 0x64428049918776 0x19c345499389fa 0x27c07a49958e3a 0xf7c05a8120932f)) (q (w 0x266e33885669333 0x14a407581310241 0x14ac40884f4933b 0xfa24cfc4cb1023) (w 0x227c33c49a1902a 0x2696295838f1347 0x269e1e785310752 0x26a616882db0b8d))) (q (q (w 0x9924d5c403097d 0xe0c1b249ad90c6 0xe6402882f0935f 0x220409249b1873a) (w 0x7240af49b3847a 0x14044c9851f0452 0xfdc09f8314936b 0x117c12f84b4936f)) (q (w 0x26ee0f984a89373 0x17f24dec46f08b1 0xc742e3499b9336 0x26fe33e852a8b8f) (w 0x188631089c18c8a 0x270e16c80db0725 0x271630086111069 0x18c631886450bfd))))))) (q (q (q (q (q (q (w 0x48c404c80907d9 0x36409049c780d2 0x272e19482ee9393 0x2736341812d0d4d) (w 0xe4a4e7c2bb06d5 0x15b409149d18752 0x2664356456d8a56 0x15142e185da93a7)) (q (w 0x183a4eac00305c6 0x10cc24c46478c8e 0x57c241845093af 0x1ab24ecc4df09ae) (w 0x227417e49db8266 0x21dc2fc489d87da 0x220411e4877847a 0x1cda4eec1211103))) (q (q (w 0x120c0af49df8902 0x264c4bb822113c3 0x2dc35649e38a02 0x14b44ef873093cb) (w 0x21f409249df8a66 0x202409049e786b2 0x27a622384249013 0x17e209dc13b0d59)) (q (w 0x19fe1ad852b0cfe 0x14aa4f5c8370ff5 0xb141b349ed8cf2 0x27be4f5871e86cf) (w 0x1ab24f8c3a91341 0xdf435649f3816a 0x19bc338867893eb 0x144c4fcc52b13ef)))) (q (q (q (w 0x173e2e782a493f7 0xd6c4fec0cd0d59 0x17cc27a83e913ff 0x19bc338865f0c16) (w 0x136c39b83a90a26 0x27941ad45f38992 0x28061bb86ac8c17 0x57c247817513d1)) (q (w 0x108c015842493d3 0x136c4f4815913b2 0x27a620184bf09be 0x280e1ed813313dd) (w 0x1062502c8370241 0x1cc421886218c42 0x264c4f08976940f 0x2826423850093c3))) (q (q (w 0x130c505c3650136 0x1ab2506c4d70702 0x19bc338865f11f2 0x1c7423683a90a26) (w 0x283e26d87370992 0xfe4508c61b0831 0x123c21881c108d6 0x283c39483090e62)) (q (w 0xd0c26d8363054e 0x13da507c72d08da 0x1cc421884191032 0x203c2ce48198e5a) (w 0x2cc099823d07d2 0x120439b83a907d3 0x7e41b582a71032 0x31a2cec24d079e))))) (q (q (q (q (w 0x1ab42ce880f8136 0xfe4261871d06da 0x123a2ceca0f097e 0x1b341a583cb061a) (w 0x4bc0ae82250d12 0x1bac4f7820d026a 0xd9404d80ad079e 0x1cd450784c30b3a)) (q (w 0x167639386eb141a 0x1674394880f12b1 0x283439a8a0f0986 0x280a2cec7270dd6) (w 0x13f240cc6ad016e 0x206439249ef8942 0xc244bb48198e3a 0x20643944a03870a))) (q (q (w 0x280e26b8a03141b 0x283e38e824d0d59 0x12644e0c9c10c85 0x285639884311427) (w 0x1cd440c87290612 0x11b42ce89871406 0x23722cec7270e5a 0x203c26148198862)) (q (w 0x203e1b583630686 0x10bc27e836d0c15 0x198c2fa861f0832 0x182e38e852b0cf6) (w 0x135c39682ad07b2 0x280e1b986ac91bb 0x278e394838513c5 0x135c25f83f911b9)))) (q (q (q (w 0x17e630885f891bb 0x1c7433fc0c30cfd 0x146250bc2ad07b2 0x19fa4fbc52b13ee) (w 0x286639182ad07b2 0x285e3968a170e45 0x1c92503ca070e59 0x1674162880f142e)) (q (w 0x237439a8a010e4e 0x1c8c162880f0e4a 0x1a022cec7270b3a 0x14ac133880f8aa2) (w 0x98c486851891bb 0x7e438f8a1b84e6 0x1bac42c86cd01aa 0xefc1a387370986))) (q (q (w 0x16741d18399074a 0xbac008459d88da 0xd8c1b282c50136 0x105c1aa824090b3) (w 0x13c41c7871d0be6 0x19dc32f859f0bf6 0x144c337866d0ce2 0x1324167846d0752)) (q (w 0x135c39a84c703f2 0x118425f84db0e6e 0x105e410873086ab 0x171a32fc72d0612) (w 0xc0c21b83ad002a 0x13c4289835b06ae 0x197433685f50bc6 0x19f433b86630c8a)))))) (q (q (q (q (q (w 0x14ac15686750cf6 0x197c39182ef006a 0x1ba439083550e52 0x1324167846d0e56) (w 0x1c9c39684d70e6a 0x118425f84db0e6e 0x135c39a89871402 0xd563928461097e)) (q (w 0xd5417688910739 0x131c1a1834710b2 0x167423086eb097e 0x20143ff849886ab) (w 0x167639687310862 0x1a042d3c5c50b4d 0x93432fc52b047a 0x9cc4fb466f816e))) (q (q (w 0xd8c01483648fff 0x1c7412683e8900b 0xea41c087350d5a 0x130c0fc837f0e52) (w 0xdb41e788050686 0xfa6402837f0e52 0x132423683090b39 0xf9a2cec4d70e6a)) (q (w 0x27de1d48821902a 0x1676396859d1431 0xc24247815d0419 0x130c50b80070dd6) (w 0x1c744fb87290b3a 0xfa439289870a0e 0x1c922cec3550e4e 0x280439a4a179406)))) (q (q (q (w 0x286250ec4d71433 0x1bac50e84c31412 0xd541f48725000e 0xfa6393859d06da) (w 0xaf42cec021060d 0x93438e4a1992d2 0xe0435687351032 0x1cc4506880506da)) (q (w 0x11b439683550902 0x148c111820c9033 0x2064506c6eb078a 0xd5426d84c3000e) (w 0xfa639383e90e6e 0x131c26f86eb0419 0x3d240cc461097e 0x98a50ec007000a))) (q (q (w 0xf0450e4a1f84e6 0xfa41aa83a30732 0xd561aa80071032 0x8321f4c9d912f1) (w 0x137c37583650136 0x100c25f84c70686 0x5641f4481986aa 0x169c12043e98806)) (q (w 0x1ca446c85f293b3 0x108c15382c30612 0xfa4247815f088e 0x1c9c40c8725130e) (w 0x137c37589e908da 0x12fc26d84d70e6a 0x22421f4c3550806 0xfa44c7839900a2))))) (q (q (q (q (w 0x27a425f84c7068e 0xd5637583550806 0x14dc1f4c3850e51 0x278a2f9c73112ee) (w 0x17cc24087370a62 0x135c25f84c30806 0x1bac1aa89df0e6a 0x2014162836286ab)) (q (w 0x22461c189769033 0x1c9a4f1c3db0a55 0xcf44bb49e98732 0x288e1aa83391443) (w 0x13dc1ac89fd07d9 0x191433285f70c1a 0x1c9446c84990c86 0x288c39a84310656))) (q (q (w 0xc6423687310a6e 0x1ca41e7872d06aa 0x140412989e093fb 0x27941ac49e18dd6) (w 0x182438e86770be2 0xea429883cf07ce 0x1c944f089e591b2 0x1cdc1958339067a)) (q (w 0xd5418c89fd0902 0x30c09049e18e52 0x2896196872693fb 0x28824f0c35513c2) (w 0xcf44f74a27870a 0x27841aa8a23070a 0x261c2368a149447 0x277c1aa832d0656)))) (q (q (q (w 0x28563968a230e6a 0x198c2fa8a0106ad 0x1c8c156852b0cf6 0xcac4c387250612) (w 0x1cd44ef8a15065a 0xd5418c89e11446 0x10c420c49e18e5a 0xc0c08c8394942b)) (q (w 0xd7406080bb1352 0x19142fe85f50bc6 0x19ec33e86710cc6 0x6242824a238cf2) (w 0x1402514c449084a 0x6ac2354a2b867a 0xcec4da8522945b 0xb0a4dac4d50672))) (q (q (w 0xf9a517c2ef000a 0xe3c2fd86770c12 0x123c0e0846b059e 0xd5418c83cf0752) (w 0x289428389e10806 0x1bac1aa89b50e6e 0x28ce1488a2a9463 0x1ca419c833b07ee)) (q (w 0xa92518c3551462 0x28c42345c98b92 0x100c515833d0982 0xdb4375835513c2) (w 0xbac1614a319462 0x108c212802b0022 0x5640e0845108d6 0x109415f8176946b)))))))) (q (q (q (q (q (q (q (w 0x83251bc4510846 0xb0a51bca3702b6 0x108c51cc4250056 0x28de2018a369477) (w 0xa9c32285f706ad 0x62c24c842d0c86 0x28dc51d842f08a2 0xcf439288d90982)) (q (w 0x11b4375832f0656 0x278420183550632 0x190e1e78a310e62 0x209e21188270859) (w 0x190e1aa86431449 0x123a512c32b06a9 0xcf451a84c1141a 0x28941aa86eb065e))) (q (q (w 0x278420186430e52 0x111427e46439462 0x28961778a2c941b 0x1416181770859) (w 0x100c51d8447144a 0xc244f28728944b 0x289439284810e6e 0xce419e8727141a)) (q (w 0x190c241832d0656 0x27841aa83190dd6 0xe1419e84fc8c87 0x14c43988729088a) (w 0x1cd44da87370a5e 0x1bac4f0864313be 0x3ac133435586aa 0x26d626a851e8c87)))) (q (q (q (w 0x27864da89f70e6d 0x18244f2c9db07d5 0x289629586750cee 0xb3c2344a2d8752) (w 0xf144da4a31832a 0x14bc29b87370e52 0x182450183e6946b 0x14ac1e886750cee)) (q (w 0x28de075839287a3 0x22261ad888907cd 0x12fa2e6c5cd0549 0x207c27b4a3d87f2) (w 0x1c8c1568620903f 0x107c0bf84428c43 0xe0c40c417f8832 0x290646c8820947f))) (q (q (w 0x26a2521c0eb0e3d 0xd5c21b801b063a 0x17c420c841f05fa 0x184433b86230bba) (w 0xf9c444860f0c12 0xa9200dc2ad0a6a 0xe0450545e98bd2 0x2782444c6eb0be3)) (q (w 0x17cc4bb836d0682 0x190c38f45f389ae 0x1c724f0c1f9032a 0xdb42808243047a) (w 0xb3c1c789f106a2 0x16e42fd89e108d2 0x182430886770b4a 0x1a2409d83eb0c1e))))) (q (q (q (q (w 0x17cc0fc84d7061a 0xd541c389870e4a 0xb3c17e413b8752 0x16ec2f189e108d2) (w 0x1a0433e85c50c8a 0x4ec39182ad0a56 0xe1c4c3872d0e4a 0x1844300413b86aa)) (q (w 0x98c42f83928be7 0x1c7c46d80e1059e 0x88c4c986cd02be 0xe941a083cb04d2) (w 0x135c37589b50a42 0x14c409d45fb83f2 0x261c1aa85fb0e6e 0x188209dc729070e))) (q (q (w 0x15a44ce45fb8612 0xc3c2d086890cc6 0x30c38f86ad047a 0x10bc121871d0bf6) (w 0xe1427e89770a02 0x222439289870276 0x12fc1fc872d070e 0x4ee26b84c303f2)) (q (w 0xe6404f83411411 0xefc4da45a18746 0x140414883f68bf7 0x1ca41c283b90c1f) (w 0xab44c2860b0a62 0x1c942d082e70e46 0x168639686eb0be2 0x1c7a2f8c80f0a55)))) (q (q (q (w 0xe8c0ca80d511ba 0x1cda305c1f908d2 0x4ec39385fb0b42 0x12fc1fc84c306aa) (w 0x30c11e413b89ae 0x201442c84648b43 0xd5437584b91482 0x1cdc1d483430276)) (q (w 0x1fec38f45fb89b6 0xfac30985c50ade 0xc3434483a9026a 0xd8c05682a7140e) (w 0x1cb22b7c73506ca 0x15bc5204417882e 0x1cdc1d483430276 0x17ec26383f909b6))) (q (q (w 0x1c9446c801a8adf 0xfe42b787231032 0x1c841d485fb098e 0x1cd4396872b0dd2) (w 0x136c39b83430276 0x17dc4ff84f48037 0x178c33b86450cba 0xab417e889d0bba)) (q (w 0x1c8c40c872511b2 0x1c9c1cc82cf05ce 0x1cb409d87350036 0x6e1a383430992) (w 0xc2423283f9140d 0xd8c40c82a7060a 0x105e50084168adf 0x50c18a45dd8612)))))) (q (q (q (q (q (w 0xc022fdc3f70bef 0x19f432285e300d2 0x17ec18786890a56 0x1c942ee8723055a) (w 0xd5400d87290ade 0x1324396813b0e6a 0x1c9a00dc3470686 0xc141cc856f87b6)) (q (w 0x26122eec3631032 0x6c2ee8987104a 0x205a00dc343068e 0x1ca42eec6ad0266) (w 0x203e1b6837f0c43 0x2226356866f0e39 0x1c944cec4c303f2 0x4ec39a801b101e))) (q (q (w 0x1c944448734901f 0x27fe070871e9113 0x4ec00d899d0e69 0x17c4131499d8e4a) (w 0xf3414981068be3 0x113c1a585210612 0x56c1128223140e 0x11a40278047041a)) (q (w 0x26c15388590022 0xd941b188051032 0xd543758387133a 0xfe4261813b0e6a) (w 0x41e407801b097e 0x25c176810501e9 0xd2c1cc83f7073a 0x276c44e41058772)))) (q (q (q (w 0x1cb4156860b059e 0x41439488d90e4a 0xe8c0278996820b 0x209417383c108d2) (w 0x1c8c40c81048c17 0x203c08387270c16 0x6c261813b06aa 0x41e1bf8818820b)) (q (w 0x15ba407c989130a 0x130c082880f0c16 0xbba00dc3550036 0x416233846500a6) (w 0x147a2f0c5e10c3d 0x203e26d860b878a 0x14b429a87370e52 0x278c40983ea90b3))) (q (q (w 0x216400d48138752 0x6e1aa813b0e6a 0x4ee29589a30721 0xbf242cc3b91049) (w 0xab43f74989855a 0x5642288a3a932f 0x27c00881ab100a 0x267602982ef073a)) (q (w 0x6ac0ac845112f1 0x135c413899d057e 0x131c25f8343068e 0x27c106497980a6) (w 0x14c37582ef073a 0x1bac1a389790612 0x25e625f84c7044e 0x6c44c840308ca))))) (q (q (q (q (w 0x99c38f499d86aa 0x7e40ca898f01aa 0x236421784f09347 0x268a4f1c7351476) (w 0x278c33086630b6a 0x263c04f8011100a 0xd0c26384c90dd6 0x14c17784bf09ae)) (q (w 0x3ac4e846618e52 0x1c7c2dc86110c02 0xd8a300c3cf13c2 0x180439346118576) (w 0x136c39b866105ce 0xb3c25f84c71132 0x6c1aa840308ca 0x1cda300c99d0e52))) (q (q (w 0x14d4298873509aa 0x119430089790e52 0x6c2018899097e 0x1a4091401b86aa) (w 0x178c15383008c03 0x19f4056864506d2 0x48a2f1c52b11a6 0x1cd2330c0691152)) (q (w 0x1a2233eca350a66 0xc3c18086eb80d2 0x17142dd89e09153 0x12f4233852b0d02) (w 0x16ee00d872706aa 0xd5c20c82cd1445 0x19ec33185f50c3e 0x1ba439082ad0a56)))) (q (q (q (w 0x1b322e2c72d0e56 0x143c0a0839113fe 0x10c41fb8499082e 0x19d433b863d0e62) (w 0x14ac33c86710bfa 0x289c39a872d0612 0xc642e287230612 0xcec19c89870e4a)) (q (w 0x182c39b872707f2 0xd5419e85bb0982 0x10122ddc9870036 0x5340bb440582a6) (w 0x10260a9840882ef 0x6b20d5c14f0355 0x54410841ad829e 0x83e0a8820e8423))) (q (q (w 0x211a106c1510419 0x51c0d345c582a2 0x134620884d0834f 0xb9215cc29b0571) (w 0xa7417142e5853a 0xb8614e82e085c7 0x11020d4c1470351 0x10342214441881a)) (q (w 0x134e20884d28887 0x822105c1490415 0x103c23f42098292 0xc9e14f832688ff) (w 0xc92191c29f0645 0x51c0d24325853e 0x5ce0a28172834b 0xada0b8c14502e1))))))) (q (q (q (q (q (q (w 0xa6c15a42b78536 0xffe0a583fe856b 0x10021fec14b07f9 0xf5442244018296) (w 0x17f629a88f88beb 0x274230fc3db0ff5 0x248c3cf4675879e 0x16660a485988cef)) (q (w 0x275233cc3c7136d 0x51c0d0467b853a 0x1fee14e89a88343 0x271a422c3d31139) (w 0xf3c4f8484787c2 0x171e14f85c6913b 0x1982404c3d51011 0xf54409466187c2))) (q (q (w 0x22e645e88b89027 0xa2a1c5430005 0x14f400145458a8a 0x14fe29f80028a7b) (w 0x10a001c5410005 0x156c04a40438aaa 0x15062b88156812b 0x55a2aac57302ad)) (q (w 0x15dc0ab455b8aea 0x55e2bc81568ae3 0x14aa152c5cb0549 0x19c42b1452b8d02) (w 0x10e33880428ac7 0x158204ac6710129 0x19142ab45618cc6 0x15ce33486148aaf)))) (q (q (q (w 0x16022bac6690ba1 0x19ac29e45778cd2 0x155633585548a7b 0x156a29fc65b0a7d) (w 0x196c2e4455b8cb6 0xe31d80028af3 0xa922b8c63b0ae1 0x181c2f642a58c76)) (q (w 0x150e30385428b03 0x161a2e4c6070b99 0x170c2a245878b86 0x5360a680108a8b) (w 0x420a9c1530021 0x544008414f829e 0x170e37a801082a3 0x422e5c7050021))) (q (q (w 0x1c4c00845cd8e0e 0x17b638780108ba3 0x42303c6cb0021 0x1c2c00846158e2e) (w 0x26004815e8023 0x57a006c00d02bd 0xa841ff400f801e 0xff615083fc82bf)) (q (w 0x57a1ffc2a10801 0x102c1fe415f8816 0xffe20583fe87fb 0x211a200c3df13f9) (w 0x14c444e463b826a 0x196e1ef867e8c8b 0x1062331c5311025 0xfe405b835d1166))))) (q (q (q (q (w 0x414356871d055a 0x13f4184842f0e46 0x14b429787350e62 0x261c19c83190b76) (w 0x1cb41958725065a 0x6c19e860b0e6e 0x27fc09d45bb86aa 0x19ae2e285008cd3)) (q (w 0x130418482bf104e 0xce419e82ef029e 0x2264029832d065e 0xd5420184650036) (w 0xb644c443558b76 0x11bc30587368b77 0x1cbc218849908da 0x1cc4513873506aa))) (q (q (w 0x19fe44f85de8ce3 0x16ee18485bb0e45 0x12fa340c0e1143d 0x105a365c355080a) (w 0x261c4df88530b76 0x14b439687270e4a 0xf6c40546f58e6e 0x10c423784990c7a)) (q (w 0x1bd440c83090e62 0x135c39b87350a5a 0x1b2c264834309b6 0xd5439787270e5a) (w 0x23542dd86708d97 0xd5439789bf10a6 0x1cb41958725067a 0x1bd614685228ce3)))) (q (q (q (w 0x1b32382c52d0e6e 0x1c2e1d887078282 0x1cdc16c889f071e 0x16ec30587230bbe) (w 0x1cd451389ef0612 0x1cb41fb86710e0a 0xc641aa872f0e4e 0x1c9419e83390676)) (q (w 0x19c6365832b130e 0x1c9418488bb082d 0x1cd40a8852d100a 0x136c26b82e90e6e) (w 0xe644d884c90686 0xee426384bf013e 0x1014338832d131e 0x240a8441786aa))) (q (q (w 0x10e44344671801a 0x270424e4437886e 0x1c3e05a83588d97 0x1ab4389c8350bf2) (w 0x204e2a1859a8e2f 0x1ab441a854f1331 0x22762d3823c908f 0x131a459c33b1319)) (q (w 0x1cd247cc4c1067a 0x136c26b87370a5a 0x2626453812292f3 0x27b443086810e3d) (w 0x130c0fc87270e6e 0x261c3088722931b 0x1b344c6899d87b2 0xf1c19d83470e4e)))))) (q (q (q (q (q (w 0x26361a083b9078a 0xe54076c0ed0349 0x22342e385850a72 0x11dc23a80390b92) (w 0x116422f82af0552 0x24d42f982fd05fe 0x1cac4df883510a6 0xb641fc86e90e42)) (q (w 0xd9440280c6834b 0x241430549a3812e 0x6944df8737126a 0xfe41a589a30e4a) (w 0x22220d2c4c305b2 0x694444c37f070a 0xbfa0d2c4c303f2 0x214c375c30f0dd6))) (q (q (w 0x241617d89bf0bf6 0x1c9c16c81a50686 0x263439782fb1362 0x8320d2c355082e) (w 0x130c1a58225012e 0x130c0fc898d1112 0x24d44df4225882e 0x1cbc39889bd1113)) (q (w 0x26a6111820c9347 0x1c2e336870b0a25 0x202c16789b793d2 0x1cdc398846f1346) (w 0xd0c26d83f70612 0x69439182250992 0x105c4c6872f07f2 0xb6448241a586aa)))) (q (q (q (w 0xd0c39189b10e4e 0x105c0d284bf131a 0x26da112c3550e5e 0x209c23783051016) (w 0x1cdc11283090e62 0xd0c26d84d707ee 0x1cbc0d284bf0992 0x6961aa8417131a)) (q (w 0x22342c280ed0a71 0xaa40da82f90b92 0xe3c1ca8039055e 0xbfc17e845908be) (w 0x20d442989350be6 0x1ba4390872b137e 0x30c01640ed85b2 0x283c35686cd06ee))) (q (q (w 0x13f40a087350e3a 0xb5416f8499085e 0x1c8439589a308de 0x157c39883f70dd2) (w 0xb6397880b0c7a 0x89629181c90915 0x3942a142df8c16 0xe5430b82af006e)) (q (w 0x17cc0af82ff05fa 0x26fc41a80ed10a6 0x1c8c16c86e90e42 0x1c94209872f0956) (w 0x151c267873481db 0x10bc0c181e709fa 0x57c24c849d0c32 0x202c016863d0e16))))) (q (q (q (q (w 0x11bc1fb86e90e56 0x1a2439b87310e5e 0x3b4184830b05be 0xce419e87270e4a) (w 0x69418c832d0656 0x105c4c684130956 0x26c4393402d86aa 0x1c8c4c283d90656)) (q (w 0x69630888ba81db 0x79e196832b130d 0x6942afc37f1175 0x263401680ed03ce) (w 0x1512016c41706aa 0x3b609280c10176 0x270a0d2c4d71419 0xc6451e41e78762))) (q (q (w 0x57c2a286188b0b 0x18fe31f85148c17 0x2312385c5450bdd 0x2416006800f0012) (w 0x10aa4c2c3190985 0xa9c217898782c2 0x1a44c482fe931b 0x20424dbca431313)) (q (w 0x4dc4db49c7849a 0x271e4e3871c936f 0x1b344e8c0db1331 0x275609481410d5a) (w 0x1cd2365c46f0d95 0x14bc2968731034a 0x27861a083c50e6e 0x1a409681f91145)))) (q (q (q (w 0x1c8c34484c30d5a 0xce438e8a430d9a 0x148c1408309061e 0x1c1439b873107ee) (w 0x1c164bc852d0a66 0x1cc416f84890cf9 0xb44f0897906aa 0xe140d24489882e)) (q (w 0x19f438287348cfb 0x105c01689e10912 0x1cc433e87348913 0x26c2382c52f0a5a) (w 0x1224393832d0612 0x2784382873705be 0xb420b835512f2 0xd5618d8668805b))) (q (q (w 0x1a244ff812d1409 0x20644ac830b015a 0xd041d283550e4a 0x1c9c1e386cd0676) (w 0xf6c01687330772 0x1fea20bc3b90e4e 0xf641c883930642 0x16ec33f838e8913)) (q (w 0x1c8c16c83d90636 0xa9c17e45bb8612 0x9cc33685168cd3 0x1cdc1d2880b0e3e) (w 0x132c1e387058d9a 0x1cdc01687330e6a 0x26743934979878a 0xcec1a0841712f2))))))))) (q (q (q (q (q (q (q (q (w 0xe941aa44178772 0x12b42a443558d9a 0x1c7432f870513da 0x1c941b280ad13fe) (w 0x90c36683a506aa 0xcec1e283410a02 0xee439383c7068e 0xd5620b802d0e66)) (q (w 0x41439285bb0e5d 0x95448244179032 0x266c1c8454984a6 0x4a435680db1332) (w 0x1c9c1ed83548b77 0x93427943558772 0x1a0425683908e0b 0x218444f89798a2e))) (q (q (w 0x9cc40589ed0cda 0x5041fb499d81c2 0x5042dd86cc93c3 0x80c4ee45bb8636) (w 0x1c74507871f0166 0xfdc4ff81290d5a 0x1cd41aa83f70e0e 0xfda383c02d0e66)) (q (w 0x2b41b449dd86aa 0x934101887693c7 0x27cc38e871f06b2 0x1c9418d86ad06da) (w 0x1cd4016873306fe 0xaa43fd47078e0e 0xfe426484ae93d3 0x27ce2e4862893e3)))) (q (q (q (w 0xddc05a813113cd 0x27f6240810493cf 0xd9440280991189 0x27fe1cc839d00a2) (w 0x282e1aa8a098652 0x4a41ce80d5108d 0x211c18c8716908f 0xfdc50587251402)) (q (w 0x1c1c393873506aa 0x1ab403489e68e2f 0x20d42f286ea908f 0x1bac453860093cf) (w 0x1c92375c30f0d12 0x132c4e34a019412 0xe400c88f4938f 0x10fc10381ff0362))) (q (q (w 0x98c13282ff05fa 0x15442f28499093a 0x202c29588350c7a 0x147c134846d0e3e) (w 0x1cac4e387371322 0x1c8c39886e90e42 0xe7406a8399059e 0x81e09889988363)) (q (w 0x14ac415830b0d12 0xdb41ce80d50362 0x199c41582068363 0x1a2438e824d09ea) (w 0x1cdc26580d5061e 0xc241ce89b11242 0xd0c39286ad0362 0x1c5c1b6837f0672))))) (q (q (q (q (w 0x1cd41aa87070e4e 0x22ea0d8c02d0e66 0x157c2b782079412 0x18020d8c3550362) (w 0x50434486cd01b2 0x21a22afc1290286 0x49a23dc47b08f2 0xaa41a987fb01ca)) (q (w 0x20ac2f288a9055e 0x1cac295883513ce 0xc3c34480690dd2 0x7405d89e88ccf) (w 0x199c469887b06ae 0x1ba4395886d13ce 0x199e187868900d2 0x2772383c46f0931))) (q (q (w 0x1c7a38bc1b1070a 0x1fee36683b1133a 0xe1401687330cf2 0xc6c33348a98362) (w 0x1ccc38b81290e4a 0x1c9c4548723005a 0x1c5c09480690bc6 0x22a418786890e46)) (q (w 0x178e0d883850e4e 0x148c24282291209 0x13844c985010a3e 0x199c2f187368ccf) (w 0x178e0d8838506aa 0xb6438b89e70bed 0x1c9c2f1872f0e46 0x17de0a087fa8bc7)))) (q (q (q (w 0x1fee2a285d5056d 0x199c39985f70e6d 0x17dc39948a9870a 0x17de01687170e4e) (w 0x1384112c2250a3d 0x22a42fb87371177 0xc243938717005a 0x178e0d883550bc6)) (q (w 0x14ac415855f0e3d 0x17de391855f8e2e 0x2162454c2910a01 0x25d24ccc3851466) (w 0x147a4bac4990522 0x11bc39b899d89c2 0x202c31e897508da 0xc2439889990e5e))) (q (q (w 0xd542f187170bee 0xe622f1c1b1070a 0xbf418c85f7859e 0x20d443d85e506ba) (w 0xb9c4be471790da 0x266618c836492eb 0x25e24e3c4c90a01 0x81a4bcc3b101c2)) (q (w 0x6c42f1856f070a 0xec41c8420786aa 0x8bc292435581b6 0x96012836a8bc7) (w 0xa9c4eec31906c5 0x226c42d87ef071e 0x226e140852490b7 0xc924f3c27b1209)))))) (q (q (q (q (q (w 0xb644d243258bd2 0x1fbc00c82b88bd3 0x19a421142b985fe 0x642a285d48cd3) (w 0xbfc15c8321006e 0xae61c783930fde 0x269623282cf071d 0x27a600d84030632)) (q (w 0x260a505c5470c71 0x7bc48249838682 0x26e64dc839483df 0xfb24fac9f50e69) (w 0x1772507c6ad0266 0x100c2324a1f93ea 0x136c19584be9447 0xec00a8544944f))) (q (q (w 0x17bc51ac30105fa 0xd5c1ad808d064e 0x2906176839e947b 0xc6400d4a4381e6) (w 0x6a522c73306ae 0xa0c4824a47865a 0x292e18c84be9493 0x12c425780930645)) (q (w 0xccc07988c4949b 0xb92527c399073e 0x294618082fd0076 0x294e17c82f508b1) (w 0xa624ffc33113fd 0x9c0bb4a5583ea 0x1fbc1df85f694af 0xbfa2fbc363054e)))) (q (q (q (w 0xb041b44a59859e 0x215e42b812094b7 0x6c650f81b10e51 0x57a50fc49309e5) (w 0x200c3964a5d8ae6 0x11e623c849894bf 0x2662530c37f07ed 0xc642594a63815a)) (q (w 0xb3c1cf4a65873a 0x29a6531839094cf 0xfaa535c4c909fd 0x175c4464815902a) (w 0xdbc15682f514a2 0x4bc1f54997932e 0x11064f9844094db 0xfb40c182cd0766))) (q (q (w 0x214424c849d07d6 0x29be4df883511aa 0x24ba538c02b02ed 0xe741cf8319059e) (w 0x10945388422925f 0x29ce1b683ec94e3 0x20d442883a507d5 0x29de19e8a0c94eb)) (q (w 0x29c253cc39d0672 0xe041614a7b9452 0x108c212802b14f6 0x6340f783128587) (w 0x13941cc84610952 0xb0c506850514ee 0x7d4254418d888a 0xe62189c46103df))))) (q (q (q (q (w 0x1a241898a778672 0xb0c06a836d0c76 0xbec2228a79031a 0x1c720c6c7290362) (w 0xb0e18f84b5040a 0x22342b9853907fa 0x1bc50487250552 0xb3c3f782ff0032)) (q (w 0x126423c846d08ca 0x1c843958a7b085e 0xc4e20984530dd2 0x1bc44682c30a71) (w 0x1fbc17f82a90032 0xe641b182cf0e4a 0xb0e37487210e56 0xc64257850f13c9))) (q (q (w 0x108424c84790586 0x214c43688e3085e 0x20d442889bf11aa 0xecc410450f87f2) (w 0x1fbc153834f0586 0x1c942578399059e 0x13f450484c9067a 0x6c418983f90a1e)) (q (w 0x21b447187370e66 0xb0e4df88d510a6 0xb0c189c36d141d 0x2144394818d0e62) (w 0x265c1f5418d906a 0x1c5c180811707da 0x26fc4298453055a 0x2822161c83510a2)))) (q (q (q (w 0x1cb416187250626 0x1cac41a8851031a 0x63639387290e42 0x2832161c04f0355) (w 0x143e1a08313868e 0x99231dc33b1031 0x2894394471781b2 0x6360c683a5132f)) (q (w 0x279624288db0a49 0x1772507c6670361 0x283e50785dd86da 0xb0e4f282c308d5) (w 0x27960c68a0f0e51 0xf0c366812f14e9 0x1ca4393818d13ca 0x27962228a7a831b))) (q (q (w 0x1c8439589db14dd 0x1102507c41309d6 0x283c39844418306 0x29d60d8873713ca) (w 0x29d253cc0f10739 0x1cdc4f2873108de 0xe0451d4a758362 0x29d40d882fb088a)) (q (w 0x29ba51dc72f0812 0x1cdc27587210e56 0x11bc4ed81b10826 0x1cdc3978a3b0e62) (w 0x13f419e89b09477 0x10641568a0094df 0x6c417d8a6f085e 0x1cb4436895f07f6))))))) (q (q (q (q (q (q (w 0x1cbc39987291476 0x63439487270bba 0xab42f282fc9477 0xe8406a89d294df) (w 0x12bc18c8a6f059e 0x106421784fd0992 0x10624e9c54f055a 0xc6415384af12e6)) (q (w 0x2814056836506d2 0x274c392892f01aa 0x238c4af88350362 0xfec4f6893f10da) (w 0x27944b9c72d13b6 0x285c39449d38362 0x285e405860907da 0x1c5c38f4a6f8e52))) (q (q (w 0x241422a82850d9a 0x13242718269095e 0x1264236851f0a4a 0xc6453d842f0892) (w 0x202c31e8a6f0bee 0x21b447188350bca 0x274c39889ed10c2 0x63439784091476)) (q (w 0x6c439487330e4e 0x1ccc4b9872913b6 0x28ec0c6872f0e52 0x63639485dd0e4e) (w 0x18241e08a6d0d99 0x1c9c0c683a51016 0x9c063418d8e52 0xb0e161839e88ab)))) (q (q (q (w 0xf420c6c2070319 0x28b439b43d18752 0x4822fbc18d0e52 0x10bc20e471794d2) (w 0x274e514890492e7 0x28a624282850a49 0x28b629189931491 0x112451dc5490a09)) (q (w 0x28a451684e3120a 0x28941d283ab0d9a 0x1ca42fb81b1031a 0x28a612a8504944b) (w 0x25dc2fb84e10361 0x17dc512840713fa 0x6341c381b105f6 0xa1448249fd840e))) (q (q (w 0x1b3429282838506 0xae2512c3a50756 0x17a4410831b0592 0x1fbc24c846d144a) (w 0x104c22284490e62 0xb640d886e90e42 0x18f421785f70e52 0x20d42f985e51016)) (q (w 0x1ccc0c689fd0e5e 0x68c19085448573 0xe9c2e7871f1372 0x117c37487210e56) (w 0xc844ee85e88643 0xab415882ab0e4a 0x1cb41fd8419054e 0x257c471893f0572))))) (q (q (q (q (w 0x20d443689ed0be6 0x27f439782d90e66 0xae62178729031a 0x11024dcc48713a5) (w 0x1fbc24e84990596 0x1cac23689b90e62 0x110620984eb0e42 0xa9c51281890851)) (q (w 0x141427184410fde 0x1c72214c3a709fa 0x13f426484b10406 0x10a439683fb0e3e) (w 0x21b431e85e511c6 0x1024399880b106a 0x6344fe872f05b2 0xae40d885f70e52))) (q (q (w 0x20d42f286688853 0x27f439782d90812 0x1c7a220c2b9031a 0x13f426484b104be) (w 0x238c49f839308be 0x20d443689ed0be6 0x10a4220872d07f6 0xb6439981b10572)) (q (w 0xae60c689fd0e5e 0xae2214c46f1425 0xa0c29142b9840e 0x11061d283ab0d9a) (w 0xae2141c2830a4d 0x1c4a2eec7290bba 0x1c9418d86ad06da 0xae40d885dd0706)))) (q (q (q (w 0x14820c6c18d0e66 0x9fc48242b988da 0x2cc09045dd8452 0x18861b686208bef) (w 0x27a2334c9f70e51 0x1c1c24c872f08da 0x20d4398863d0be6 0x6c421784451016)) (q (w 0x1c4e39483a9031a 0x24419282c905f9 0xb642f484750cea 0x144c23689e90e5e) (w 0x17942f984fd0992 0x1cac40588350cda 0x6c40c684ab0e42 0x19a439483a90c42))) (q (q (w 0x292c2f446698e26 0x6a389c72f080a 0xea40c687130656 0x1cdc33487250e52) (w 0xc6425b89a48e27 0xc6440c401b8036 0x6c39785e90e3f 0x1c4c264851308da)) (q (w 0xea4310818d05f6 0x202c33687250e52 0x1cdc33488350be6 0x6c1e887288037) (w 0xab452f401b8e6e 0x291c39743d1854e 0x202c31e87370e0e 0x10bc0c6801b0e4e)))))) (q (q (q (q (q (w 0x1c845018a3c8a27 0xab439484ab0dd2 0x27fc39284450e5a 0x17942fc8997074a) (w 0x188400d8727106a 0x6c42898731031a 0x17641b785788a27 0x114c1e88a51148a)) (q (w 0xf4625587210e56 0x56453884b71361 0x28f415685490e5a 0x12ac17d86e90e42) (w 0x141427e8a030e4e 0x27fc392851307a2 0x17e439b83b3074a 0x1c9c4cb88350bca))) (q (q (w 0x1ca400d81b10c42 0x177415c401b831a 0x264c405863d0932 0x135427e842f0a02) (w 0x6c400d818d0c42 0xf4624385208573 0xae439885490bba 0x6c26a85011326)) (q (w 0x157c0d8818d0c42 0x63600280c68037 0x20920d8c27312f1 0xaec21142b98672) (w 0x144e020894c896f 0xada2afc0630245 0x7040d542a38546 0x188627285008bbb)))) (q (q (q (w 0x19a60f68549120a 0x199a383c4e112ed 0x5bc38e47138796 0x1fbe03b830682df) (w 0x2536308833b0ccd 0x1de03c80771189 0x175e44685d705c5 0x12bc25a821909a5)) (q (w 0x2696242852092f3 0x26e61a3833d1049 0x29ec22283bf1175 0xefc4ce49d38812) (w 0x27a606a855e933b 0x27de1f586470939 0xae24fec3c1073d 0x27a41cf4a138682))) (q (q (w 0x157c41d49e985ce 0xe7c18c80d506ae 0x5da1abc2e7104a 0x132c28b40238046) (w 0x20ee13f89e68abf 0x59e21c81670835 0x4924f3c23309e5 0x10bc2154a258186)) (q (w 0x28f626b84be945b 0x14e24aac9550855 0x12044c14a45811e 0x292622389ba948f) (w 0xfb2525c3c10739 0x12dc21784990c8e 0x116c4eb85128c8f 0x26fc4d1893f11aa))))) (q (q (q (q (w 0x1c8439583fb13da 0x1cbc398846f0036 0xc1c41589e88a27 0x293c1f682bd0c26) (w 0xed436683a505ce 0x1ca44cb83a90e4e 0x1cb24d1c01b0e46 0x1024289846f0c8e)) (q (w 0x6c39189a30e5e 0x1ca44cb83a90766 0x2822323c7310e66 0xe9432389a386da) (w 0x265c39b83a90e4e 0xafc18346478e52 0x3cc18b88c500ee 0x25d41cf84070142))) (q (q (w 0x1ca203bc82505ce 0x25d6405860907da 0x1cb44ba8a0f11b1 0x1dc397851308de) (w 0x6c39187310c8e 0xea439383b3074a 0x1ca44cb83b50d9a 0xd5a03bc7370e66)) (q (w 0x184c304882b10fe 0x265c1d2872907da 0x6aa1abc01b0e46 0x101c232846b0906) (w 0x1c941ab88d9141a 0x3cc19489b91426 0xe9441282e7073e 0xea439383b50d9a)))) (q (q (q (w 0x6c3918729132e 0x1c944d189748a27 0x265c1d48727074a 0x2912323c7370e52) (w 0x12d44698a05006e 0x5fc1a783530566 0x27b443688fb12be 0x18a44f2872d07f6)) (q (w 0x23641b7888d0b92 0xd344ba836d06e2 0x144c39784090c8e 0x1c8439580770922) (w 0x1ca44cb83b30dd2 0x117a03bc7370e66 0x2b4404417f8346 0x3c446289690347))) (q (q (w 0xdb4460839d01aa 0x1b341d289ff0662 0x1dc00d8723076a 0x265c39b83a90e4e) (w 0xcdc53c40778e52 0xd3e50189748567 0x1de3948077142d 0xaec1b4809d0c21)) (q (w 0x28404c89ce876b 0x27d41c087128a27 0x1c9c1d586cd0e52 0x295a314c9970e52) (w 0x10b421183690316 0x1c4e1b686478576 0x12bc1c4816f0641 0x10bc16684fd0992)))))))) (q (q (q (q (q (q (q (w 0x281c20c841f0e6a 0xfec1b689970e52 0x23ec49f88350be6 0x1cb4436895f13da) (w 0x10c44ee897882df 0x195c15a801f0836 0xb2444685c90aea 0x1cac398816f054e)) (q (w 0xe9c03b85070e42 0x6c3928729132e 0x27b447d83fb06da 0x7e396886d12be) (w 0x13844c989ef0505 0xeac36683a513ea 0x1c4c00f836d0e4e 0x25d4314872f0812))) (q (q (w 0x1dc00d87230e4a 0x1ca44cb87270e66 0x5be2fc8650803f 0x7e394834f003d) (w 0x843048a7314b5 0x1244f488c50aca 0xb9c199839f060e 0x265c1d28729104a)) (q (w 0xa0e00d87230576 0x62c194896302ed 0xa0c20484b7085a 0x6c391801f0576) (w 0xdb433388d88507 0x265c1d2872906ae 0xa0c3928077003e 0xdb44e988d8859b)))) (q (q (q (w 0x1ca414182cd12ea 0xb0a141c01f00ee 0x6c39183a505ce 0xa0c2038077003e) (w 0xd4450242c3932e 0xdbc2e4865712f2 0x1cac504872506e2 0xdb428387290e42)) (q (w 0x24bc06a8a5312ea 0x23ec03b83fb127e 0x1cbc4cb83a513da 0x1ccc141872d0586) (w 0x264c220401f803e 0x7c03b89f509aa 0xdb439489970e4e 0x68c4e7428392ea))) (q (q (w 0x101451341a381aa 0xdb41ce88250346 0xe9439489ff0662 0xa0c03b801f132e) (w 0x1ca450b801b0e46 0xd6200dc72913b6 0x202c026401f8636 0x1de42f8264809b)) (q (w 0x68e09480b50249 0x254a00dc2070035 0x20ea103c44b1076 0x13fa141c5251376) (w 0x121c2a482c38686 0x1cd41a082070506 0x1cdc29b87310a6a 0xd1c29042cd8a62))))) (q (q (q (q (w 0x128422582071076 0x24142718520840f 0x12a44dd81ed1076 0xd3e2438a3a8643) (w 0x1cd416682070642 0x1cdc29b87310a6a 0xd5e39482cd8a62 0xac4155889f0911)) (q (w 0x36c30086610ace 0x4a40a086cd0762 0x105a155c6e90e56 0xaac1fb83a50676) (w 0x1284222872d080e 0x1cd41c287230e4e 0x1ccc18786890a5a 0x14bc3988357005a))) (q (q (w 0x29ea158c01b0e6e 0xaac241872d0812 0xd1c33483f70952 0x141427e82550a92) (w 0x1cd41c2852f0e62 0xac4399801b0a5a 0x1cc4187802d0d12 0x1c8c39387370a5e)) (q (w 0x1412155c01b06ae 0xf142fd42b18522 0x1cc42998735070a 0x2cc4d943898036) (w 0x6c1c48356882f 0x137429143898556 0x18a626e85208883 0x1cbc36682d9136d)))) (q (q (q (w 0x1ab42918a470502 0x1a241e287230686 0x128428f4651861e 0x18ca334c4e1078a) (w 0x19a427e46338bca 0x111c203466989c2 0x149408282831076 0x1bac16c872f13be)) (q (w 0x1cd40a086cd01b6 0x19441fb81290cd2 0xaac1c483c5005a 0x6c1ab87230e4e) (w 0xd5e2a882648557 0x15221c4c5a7047d 0xb3400d4549890e 0x19461848730859b))) (q (q (w 0xaac00d87370a5e 0x1c3a334c2cd0e52 0x1ba64ea856910f6 0x19421f4c2cd07d1) (w 0x6c1f487350a66 0x1bae16687290556 0x10241b484550859 0x1c1c4a683b50576)) (q (w 0x264c011842c88ab 0x25e41fc84e10e0e 0xb3c1538655060e 0xdd41ca835d054a) (w 0x1ba444f88fb10f6 0xc6c2b38569075e 0x1c944ea85bb016a 0x141c390872b08aa)))))) (q (q (q (q (q (w 0x14cc39a802d0e66 0x1b3439380db0d5a 0x6c18487310282 0xaac33486eb10d6) (w 0x26c2011c2cd0e52 0xaae240802d8672 0x1cdc1a082070642 0x14dc29887350e62)) (q (w 0xb36011801b0a6a 0xc8629683850e69 0xaae1dd82ab1305 0x1cd415585330e61) (w 0x1ca41908737070a 0xb36011801b059a 0x14d429986510e51 0xb341f483218e6a))) (q (q (w 0xab445c42cd8036 0xac21bac723016a 0xdd439682b1888a 0x1ab40348a090e4a) (w 0xee434483f70252 0x14bc3948731061e 0x8c00d87370a62 0xa0a1bac723059a)) (q (w 0x81e1df8207069e 0x1cc40118375059a 0xa0e394801b0a6e 0x8c1ba83bb0bf5) (w 0x2672141c283059a 0xdd414184e113de 0x2962141c2cd0046 0xc642b5839910a6)))) (q (q (q (w 0x1a435688470346 0x14b439b83bb07ee 0x1a2439182cd0046 0x1ca42998731061e) (w 0x6c14187350a6a 0x1ca439b83bb1402 0xa0c39a85350a5a 0x68e16680230036)) (q (w 0x14c439882070e6d 0x199c45d42078a6e 0xee4398852f0e6e 0xc8410387290612) (w 0x6c01182cd0346 0x8e0e285208037 0x11ea0d1c3f90835 0x3841c84207899e))) (q (q (w 0xb3620188268507 0xc86013809d0299 0xd3e2a085770351 0xdd63a7837d0d5d) (w 0x14621d7c40308d5 0xaf44b343e984e6 0x10fc23d445592d2 0xb643a0443d887a)) (q (w 0x38c0738544887f 0x15de1e58952899f 0x16ee007800d0ddd 0x16ea328c3c50a49) (w 0xce425f45bb8012 0x2d435746558686 0x19a620186548ccf 0x19ea344c2230a45))))) (q (q (q (q (w 0x2841cc467b8076 0x9e42dd46cd873e 0x100c4bd46e984fa 0x16144de46eb9446) (w 0x42c0e380608b0b 0xf6c09141098212 0x24e449841c781b6 0x24cc26182cf1196)) (q (w 0xd0450983430d9a 0x23241b2809f01aa 0x20fc19980990a26 0xcce49388c71226) (w 0xe6c289c0990e05 0x1c4e1df839c8e1f 0x1c3a391c1610859 0x20fc48988c71432))) (q (q (w 0xd04024839a8e1f 0x1c3a393c2e9060e 0xd1c27e470f8682 0x1cae10184b08e53) (w 0x1cb6412834106c5 0x231c48a83291255 0x11b424e472f907e 0xd8c19083688e63)) (q (w 0x10bc0b089028e6b 0x254239bc423085a 0x258c439842b0cba 0x7e404d8151047a) (w 0x93439b84090986 0xd0c1c089250f7a 0xdb4056872d0a52 0xaec3088727124e)))) (q (q (q (w 0x231c4e7883f07aa 0x1c3c1b547379226 0x20fc46383630e4e 0x5ac498470f9226) (w 0x2b439b88c9047e 0x249c1c087bd049a 0xd8c1ea892506d6 0x260c3df4727918e)) (q (w 0x116427a846d0996 0x168c43989350cba 0x1c9c1b683d50a52 0x1ef412682cf1266) (w 0x1c3c49289270702 0x1cb446587bb06c6 0x231c489883f07aa 0x101432a87371192))) (q (q (w 0x244c463872d06c6 0x286a27ac737107e 0x13c234875b08da 0x1b6404c81f90e06) (w 0xf041b284c301aa 0x26e44ad87bf074a 0x245439788251426 0x13d441f82bd0a52)) (q (w 0x1c3e1ea88c71226 0xd9404d88c10e05 0x101432a88f91166 0xaf439b883f0e1e) (w 0x1c3e463891309ea 0x153611f854d083d 0xd9404c83050745 0x13d415e87030682))))))) (q (q (q (q (q (w 0x1c9e463883f1226 0x20fc39383330739 0x13d415e870307aa 0x1b62199c913118e) (w 0xe941e0851704e6 0x1efc29488c10e07 0x244c19982e91256 0x187444583d5107e)) (q (w 0x1c3c465842f0832 0x1cdc46484f5054e 0x231c1c08505138e 0xe6c1e086d88e4f) (w 0x992396c0d501b2 0x18942a8845b0a22 0x24c2397c61d127e 0x10bc20c872f033e))) (q (q (w 0x1ca4460472f9192 0x20fc46389130702 0x8ac055483b8666 0x1c0c1cd834b01e6) (w 0x1cbc20c861d1116 0x1cb441d842f09f2 0x24cc15385290e4e 0x1cdc464870f1196)) (q (w 0xba449587bf0016 0x20fc48984f50666 0x2ae463838107aa 0x66c0ff84391259) (w 0x9941318419149a 0x9cc2a887f511ce 0x1c0c36c86730cda 0xe1c1ef85290782)))) (q (q (q (w 0xf5438087b3107e 0x2ac3de88c10996 0x24ac3df875b0e5a 0x24cc465833305d2) (w 0xa9c39b88c9107e 0x1c3c3dd891309ea 0x13c28940ab87aa 0x284c23583a306ca)) (q (w 0xaf441f80ab122a 0x101c48988c709ea 0x20c2055c7370e1e 0x2aa15ec95d033e) (w 0x2ae41f88c70652 0xe7a199c09b02a1 0x8321cdc3a30676 0x131c25f84f5844e))) (q (q (w 0x187619884c68a27 0xcc425f8227098d 0x6ce0d988f48e07 0xcc4381820d098d) (w 0x10b40c581768e07 0x16cc132470f8846 0x1d6c0cf87b68e4f 0x1cbe4b583648e5b)) (q (w 0x98239bc91f04c5 0x20c60ea85b38b66 0x119241dc98103a9 0x10b22eec46b0bba) (w 0xa9c20f483f8576 0x21fe15d870e908f 0x22e60b6816511e9 0x12ca462c1e50d19))))) (q (q (q (w 0x18fc24d48c78406 0x1414280842f0992 0x232647d84b28c7f 0x8ea465c59303a5) (w 0x259c4e748d98406 0x102c47a49038576 0xaec21549138542 0x247e0b583fc922b)) (q (w 0x762492c2970a01 0x10bc24d45b38b66 0x24be0b587b4924f 0x29c453d81890585) (w 0x9b41304931884a 0xe14435493383f6 0x25361c283f69273 0xfec25849518156))) (q (q (w 0x28c32a866a92bb 0x1354335c4c1097e 0x1d4033869092c7 0x22f645e801a92cf) (w 0x1d0a4b5c07511a5 0x30c1ac492f925e 0x1d5406c86d292eb 0x1d8c06c86e092f3)) (w 0x2606241846692f7 0x4cbc0c31365 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(13,770094),(15,103367400751576146292432918),(17,1139544858761240749),(18,968389378673074311),(22,1053963273782370510),(33,126033247002113479417102347),(37,129207784038539),(38,38690090848697360352739384),(59,1562782060006162458),(74,126033542186047456325828627),(85,1835103),(118,8296213658008971232580548394336266),(123,14631010459),(124,14362984543),(130,1062978719844090062),(131,1035951623783465166),(132,66496823744058005491155082),(157,4722789871818260496410),(166,91819019944070),(167,94018043199622),(168,98416089710726),(169,124804368777350),(171,14905419600110310195234),(175,194621209362531),(179,13208413748962376736809),(183,3039575),(184,10847144907794660253702),(185,10847144912192706764806),(187,11275657350),(191,13355924648406880313355),(198,10134634635),(208,2170465435547780508135207559380998),(209,1612413468148555814),(210,1121529914053157080),(211,10994736874783114616842),(212,10994736881380184383498),(213,11544125578),(214,128654404575370),(216,63145348290971402350547985950191345693),(217,16616688737389691836617105506075492358),(227,1288079523354746894),(243,104576695564620694282690589),(247,132506990739601),(259,20771641895413477735266988153133924386),(260,11289920813158069854226),(261,11289920815357093109778),(262,12081062034),(263,16241819827),(264,16241811602),(274,1139544862251368668),(321,104575551798932480008347677),(337,12027736546106740891654),(338,1805998431257821250),(341,9335137992516986151118),(344,1121528813870317729),(345,1094495670428213395),(346,12027664488512367419398),(347,12027736546106405347334),(348,1058466873409741007),(350,316950433158366385793187307534),(353,136904768692408),(355,8486466158039661658246),(358,9150679567226556440774),(367,9335151511563212169436),(368,12175256455500821782538),(369,12175328513094859710474),(370,12175328519691929477130),(393,1121528813870358744),(400,116009685147786),(401,1522266157846519826),(402,282280555275770889639756840978),(403,1522279352254488594),(409,98416425255046),(423,2150183023526277184971203076702218),(426,12765709900643585114141),(427,1950091627960025114),(435,69521204589670402503131270),(442,136345952133174),(452,1950089428668301334),(461,14698496154),(471,1094503917571096746),(474,1040450275608486035),(488,1139544862318100653),(500,114852675792881974466011165),(503,106390195037559124419411993),(510,194620672491619),(511,194621209395299),(512,1288077325875019802),(514,15705358563),(515,16242229475),(516,16242262243),(523,28411823044005510519136270),(532,4722929494952654995550),(539,2454431560583631597356648434597922),(542,2535600816102142132274215751417890),(543,981843547941068854),(544,1139544311153000629),(545,13282196226605859799080),(551,9150670557827942449320),(554,118211392749703),(572,13577380167729594302541),(573,2535581007852255556544381078274082),(575,13429788193594314162220),(580,57491443542417847953778846112267059206),(603,1044962122311327951),(615,15089733922307694616582),(616,1675407238955417652),(617,1675407239156768820),(634,16443138194),(647,136905372786909),(649,133605831098514),(661,28992077918),(668,14351864145614343323654),(669,2941243),(670,14499438098204019736582),(671,14647012050793696149510),(672,14315123789751604543522),(673,14942159955973048975366),(674,15089733908562725388294),(675,15089887040847405711394),(676,9335174030111305834542),(677,3449143),(678,31133455732197912253612054),(679,3514655),(680,3547451),(681,3121523),(682,14499591230488700059682),(683,3481873),(684,3514641),(685,14647165183078376472610),(687,114852675792889122835365948),(688,3449113),(689,3416349),(690,3383583),(694,576512431497625614),(695,14630510638),(696,14794739135668052885538),(697,3187043),(698,3187015),(699,139104932561053),(700,1787984032748339266),(701,990912324880752787),(704,3318099),(706,896342341883292443312474710090),(707,3350827),(708,3383599),(711,20335034462),(713,3547439),(716,282280554095039643588122443794),(718,932356186828890247),(720,1396163716999209010),(723,3547447),(725,11548112178695171801122),(728,3383611),(729,18136064235225958058344462),(733,98967590600758),(737,80273610948675),(738,12416606354),(739,2028466291749516060052333485178886),(740,1824012829767303234),(741,80273610948709),(742,1035908187906162790),(743,1837523628649414722),(744,1089951383434608754),(747,262473514352025374314870620170),(750,129207784521866),(752,2941263),(753,1139545411738632373),(754,3514703),(756,38689574254288856049926223),(758,1080944184179867760),(760,4722789854223926706202),(761,3514715),(762,1288082823433101326),(763,10551960978765553811481),(764,3514711),(765,1080987620392763598),(766,13872496542762679066649),(768,10551960991959693344785),(771,702641815480746012),(773,282281160218219458583758716934),(775,1121530462735139032),(776,1040450275608510671),(778,1116972981198831736),(781,1616862642554372200),(782,1094498968963571890),(783,1288079525166710806),(784,136903694680245),(788,1139544312226742453),(790,2973999),(792,2974043),(793,2974031),(797,1035949424827359438),(799,5050854837021547851609516750110768),(801,1414180314733232170),(802,563003285842886688),(803,1040455773233799375),(805,1139543212648317098),(806,3039535),(807,3039595),(808,139104060448956),(810,16309305561),(813,576509136654090295),(815,4722789852024635015190),(816,355822855616938001),(817,68725987041312),(819,5838913559),(820,133606435250393),(821,136905574211810),(823,38690090763120168722120729),(824,810746350761476242),(826,12765709902292852490266),(827,1117010361103884343),(828,1080987620124246173),(829,262466865186225991416331493382),(830,1121529914053157089),(831,2842959),(832,11585118278274758623261),(836,1139544860908757171),(853,80273610948632),(869,4722929494952654913584),(870,120960977551507),(884,103915124400182),(885,9298253519816232853706),(887,80273610948662),(889,80273610948666),(890,139104597278881),(892,927821796849270862),(894,963869287847886934),(897,1094498968963571858),(898,113643749955257345633607705),(899,1139547611030405336),(901,12507189738243388162054),(903,127008761233542),(905,139102919475354),(907,7018421889855875986733610400219162),(909,1135006073687965820),(911,1035946675981107283),(913,127008761233447),(915,1364623676401860634),(916,136904768725208),(917,13651113095330338922551),(918,1053965464549842987),(919,986406529988247702),(920,1657454963591094320),(922,972895730300936330),(923,18136064262251954405949466),(1013,1094495120471548102),(1014,1008885488952279089),(1015,932356186828841099),(1016,118761685925959),(1017,1360113478899417105),(1018,3383655),(1019,1364621477110136854),(1020,2941231),(1021,2068998919981883390543564107759622),(1022,3449209),(1023,38690238400127003955519517),(1024,123151745507355),(1025,1094503917638443206),(1026,118761685926023),(1027,126458467762203),(1028,4722803380414159470614),(1029,27717009502),(1030,3088695),(1031,139104530301153),(1032,4722911482202540408888),(1033,11326598117525976858630),(1034,576514084926357536),(1035,576514084926324768),(1036,1035946675981140174),(1037,3481959),(1038,1914086473058533414),(1039,4722911475605470642232),(1040,576514084926357592),(1041,963836847221055574),(1042,1058466873409683663),(1043,1117024664487215302),(1044,1364642366287462414),(1045,3547423),(1046,1950110317845626894),(1047,11142297321521979711530),(1048,18136064235226508149735438),(1049,1008872843427651671),(1050,28723642462),(1051,19261292638),(1052,2482463),(1053,284744042720834825738631987214),(1054,10551960998558575099918),(1055,1040455773166624934),(1056,11142315338119512449038),(1057,14020088512500382261301),(1058,38689205292378636128141344),(1059,1612398074918617126),(1060,7490080713748104462364),(1061,9335043381186522202252),(1062,1013430877135569050),(1063,1139547611231568050),(1064,3514721),(1065,3481935),(1066,2744623),(1067,38689205319407377899012118),(1068,1058469622188753103),(1069,8377170021388453065394537611518026),(1070,2892123),(1071,2842939),(1072,3416379),(1073,2580767),(1074,707150362641645626),(1075,1008886590141939808),(1076,247610980104277145713981587490),(1077,139103322177696),(1078,28186771550),(1079,1139534415481012378),(1080,3481903),(1081,3383607),(1082,1414228693312036890),(1083,1544765462205054998),(1084,1292563883072208918),(1085,3449175),(1086,2810143),(1087,1040455773166624902),(1088,1292563883072307222),(1089,1292563332980850710),(1090,4722789847626051534862),(1091,1117015867252219958),(1092,24361566302),(1093,3416445),(1094,1747451636102004802),(1095,1139547611231617208),(1096,9187577558973267321047),(1097,2580791),(1098,18136064257745605194104854),(1099,1139547611231699122),(1100,1094504467595583658),(1101,139104060407965),(1102,1950089428668399638),(1103,3416411),(1104,2842967),(1105,36572035410388215885144078),(1106,1135030809477906510),(1107,2744607),(1108,136905573990561),(1109,9187528005075795230806),(1110,136354475286653),(1111,136355549806721),(1112,136354475286582),(1113,16309305565),(1114,1400645875545718798),(1115,138554572283928),(1116,17115838850114959986196219847254360074),(1117,1139547611030438108),(1118,1687598),(1119,14631485535),(1120,990912328639307915),(1121,136354072559711),(1122,648580472641036335),(1123,13651113095329265180727),(1124,1878064824006098994),(1125,1950085030084952102),(1126,1117019166458519654),(1127,28411527860064937077555214),(1128,126454307012635),(1129,576512431497592846),(1130,3481969),(1131,1914100217960792112),(1132,11437499272096421175334),(1133,129206173802669),(1134,4722789853673566847002),(1135,94905289007684416478355482),(1136,16644513965),(1137,3449203),(1138,3039547),(1139,3383667),(1140,132506721845357),(1141,1035947767102824487),(1142,11179190810219624415279),(1143,16926990841658739207225358),(1144,1400645325454360590),(1145,16616688732438838669006218255830958086),(1146,2028404384168011861222355525255174),(1147,13873000952519625441336),(1148,16309305522),(1149,3416435),(1150,11142315338119445266446),(1151,1008872843427389495),(1152,14020628948305098670140),(1153,127008023109782),(1154,98967590600750),(1155,136347495784491),(1156,11585073224686030372890),(1157,11142297321521912561678),(1158,3121467),(1159,1058466322848465038),(1160,1666466560019808306),(1161,245127845437653925773738852358),(1162,1044962121573064870),(1163,139104060407925),(1164,927808048926761015),(1165,139104597278781),(1166,139102985822269),(1167,13060772240176380764199),(1168,1139544862318485724),(1169,963836846482595895),(1170,1121530462130905249),(1171,13577853047339735679024),(1172,13651108582383788974135),(1173,139102919475402),(1174,12507342870528068485154),(1175,1035951066040360999),(1176,136904768807138),(1177,11585118260682304167978),(1178,3481963),(1179,32644945174212514352021530),(1180,139104932864160),(1181,139104060407989),(1182,11585073225236054728730),(1183,3416427),(1184,2974007),(1185,130307832815788),(1186,139102986403949),(1187,1950091627960090666),(1188,1044962122311188519),(1189,139104664518844),(1190,136904298954912),(1191,1058466323049865370),(1192,136903962919007),(1193,139104932823228),(1194,93700311349824331603959830),(1195,114852675792884724251983932),(1196,123709488251030),(1197,1094495120404332698),(1198,13651113095330943262770),(1199,3449191),(1200,1040449725315760270),(1201,139104933011682),(1202,121510464995478),(1203,113259361722383),(1204,968389382498336903),(1205,4722789864668481716246),(1206,16926990832651539952484374),(1207,34758794281953105021190166),(1208,972895731106570443),(1209,1612416766616059942),(1210,12617996333166656897079),(1211,1121530463741853912),(1212,113260167282715),(1213,131951865233435),(1214,1135039063265132746),(1215,136905573728361),(1216,1085496717980573866),(1217,16980476121),(1218,134156727500883),(1219,127558852591655),(1220,3468343710912035897361),(1221,1094495120471548054),(1222,127000640020519),(1223,133605831172250),(1224,1139544861244612796),(1225,136905573990569),(1226,9664118799),(1227,28412966746644430125793294),(1228,118761685434451),(1229,2842911),(1231,38690238458685344117882936),(1232,4722803383716721393696),(1234,1139544861915447469),(1235,563003285842837578),(1236,12685041810),(1237,1099011915513651410),(1238,1292566082363932698),(1239,1121520016703504534),(1240,1053963273782313166),(1241,28411823044005510519111694),(1242,1139547611231781084),(1244,134705946779855),(1245,132506990739625),(1247,28455207006),(1248,24764219486),(1249,104576031423286146071388189),(1250,23287824478),(1252,10551960980964577091606),(1253,968389932187476106),(1254,85771570913304),(1255,1040449725517127830),(1256,10551947485558857768985),(1260,1950088878576943126),(1264,123709823844509),(1265,118761685827607),(1266,1121528813870399704),(1267,930969599633468175430514532391),(1269,4722789871266356789270),(1270,27918336094),(1272,1666466567536140370),(1273,1625854446163001410),(1275,316946806196395084416700252192),(1276,25569525854),(1277,4722929496601989464156),(1278,120410080518298),(1282,576512431497625622),(1285,13466573562360965169186),(1286,1121530463808970968),(1288,38689795678274733222936646),(1289,129207314882767),(1290,13208413754460270772294),(1292,968389382498762887),(1294,10470252679),(1295,930969599633468180381940777009),(1296,1121528264047395027),(1297,1094504467595583690),(1298,10551960996359283408910),(1299,139104530219223),(1300,136904768684201),(1301,136903694901432),(1302,127006881923177),(1303,981902380337029319),(1304,129758143275051),(1305,136903694901409),(1306,8296332500252447499213750187253778),(1307,12765570287955624935483),(1308,8560329705974331457735),(1310,136905506963666),(1311,9187514500331140169934),(1312,1058466873409224843),(1313,1058466873409249419),(1315,139104396075225),(1316,132506990731433),(1317,120410617389210),(1322,1085470876638642321),(1325,1040450275608019079),(1326,213862662848611),(1328,123709823836320),(1329,118761684885527),(1330,111833755868118619438080050),(1331,120960977158219),(1333,136904768422005),(1336,127558852821160),(1339,120960977674442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209542,get4 s2209542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14aa4cec5370931 0x242e84947928e 0x2437949a3801a 0x12a2379c00f001a) (w 0x100c21649b7891a 0x271e2018424937b 0x113a274c94b09d1 0xdf435c49d38906)) (q (w 0x120425449d58f5e 0x276e30c815e93af 0x2217ec2d905f9 0x14824eec25304aa) (w 0xfec3a349df89aa 0xb6c16885c693d3 0x2616264898493df 0x126a4fac48b0a41))) (q (q (w 0x61c14c49ff8862 0x178c4904a018312 0x252c29045e38902 0x280e22284a89297) (w 0x12d2503c05101e9 0x112c5144a0991c6 0x285e1e28522941f 0x13fa50dc4810a41)) (q (w 0xb641c94a3b84aa 0x10662f08418948b 0x19aa214c52f0851 0x67c22d45e18806) (w 0x5642288a70949b 0x294602981aa949f 0x258a529c0a30419 0x143874a578806)))) (q (q (q (w 0x297e32c84d094b3 0xbe018802f10d1 0x22b43df85350fd1 0xfec40e89be90d3) (w 0x1d9c1bb86b0903b 0x20ce1b8883294d3 0x20cc36383730f79 0x1e7c41187929067)) (q (w 0xdcc3be48239066 0x154c28a48338d6a 0x127c21e849c8aa7 0x29be4df88d514db) (w 0x29ce184830f12cd 0xd9425f809b09e9 0x13d647c86550656 0x12d253ac2c30a09))) (q (q (w 0x5be18d801f02de 0x17da53cc44b136d 0x3c00845f78256 0x95412989dd001a) (w 0x7cc0f685ba93bb 0xf7c1c1873e94f7 0x6542344a7d8156 0x14c446b4a7f8e92)) (q (w 0x129c3a8856b0e96 0x13fc2918125085e 0x1abc1a180b50266 0xe143a18341051e) (w 0x76c1458a7d0e7e 0x29f606c86ce91af 0x2d409981111012 0x1d2c29b86af068a))))) (q (q (q (q (w 0x235c4ca81f50106 0xa4c39f83850e86 0xd041b687390516 0x7ac18b48098702) (w 0xd1c27283f70b76 0x63c2808293094e 0x139614788090a0a 0x364404c10d0d9d)) (q (w 0xf0408548d781aa 0x35406c87410d9e 0x2022540c123107a 0x15c06a80d9074a) (w 0x214403f812307d6 0x20d402bc5590a9e 0x14cc4ca868b00ff 0x7ac0f885ba8ab3))) (q (q (w 0x1d2c0ed85589013 0x21322acc80914f6 0x1d043678a83877a 0x48c41e80d501b2) (w 0x15643a18837150b 0x14cc39c828b0526 0x13943a78a7b0e96 0x1aba2acc809132a)) (q (w 0x1a2c2ac8a878262 0xee453045599012 0xf6c39f87411013 0x1cfa544c0ab07be) (w 0x153c2f9871713a2 0x98c35785b90256 0x7e4139874101b2 0x8c43a883b90d9e)))) (q (q (q (w 0xd1c1a483c5078e 0x1ce4145828f0682 0xe941498a890ab2 0x7d4536874a8463) (w 0x20ac46a8a81132a 0x4cc1f786130c1a 0x76c3a286ed0e76 0xd261d283490d5e)) (q (w 0x1d421f7c0750e79 0x1d3c39c828b0692 0xa4c54485590426 0x139411888b10e86) (w 0x1d2c09789f68693 0xf2c23684a50d9e 0xa2c0ed83491296 0x1d0c1d282931512))) (q (q (w 0x8c627282311162 0x29fa1a4c6670e7d 0xbfc236819f059e 0x21c4429849d03aa) (w 0x139c291460d91aa 0x184e0ae848f09cf 0x1d2c299860d137d 0x1d3c39c81db03ea)) (q (w 0x1d41498a8909ca 0x2904030460d8e3a 0x35407588d70e82 0x1d0a2b6ca890ada) (w 0x16442a78057150a 0x15b43a4819f03aa 0x14943a8852d150e 0x183434581f7094a)))))) (q (q (q (q (q (w 0x1c7414581db00ea 0x56c272874f0e72 0xa4c544855902ba 0x22c403f40578462) (w 0x7dc54383090e86 0x1ce414581db0d16 0x15640ae815b09ca 0x15c39e82931512)) (q (w 0x1494537875080ff 0xc2c3a586131162 0x1cec03f84a583ea 0xa2c0ed87450dda) (w 0x156410984e50e9e 0x1cf411882931512 0x12944ca407f80ae 0x8c402b873d00fe))) (q (q (w 0x1d3c54485590426 0x1cec149828b09ca 0x15e0ed87450dda 0xe14280834707ed) (w 0xd041a1852280ff 0x12960e289428463 0x19c2272c3db146d 0x14b42af4559801e)) (q (w 0x15b629789568abf 0x7a306c3df12e9 0xf644e1401f87ae 0xd561ed83548c27) (w 0x79a300c3e10c01 0xf6c41e41e787b2 0x19c61ef8a248ccf 0xfaa38bc14b1225)))) (q (q (q (w 0xa7c192471d8a6e 0x175e14e85d6864b 0x29e241ec15913a5 0x14b44cf48d782b2) (w 0x208629b88209227 0x11ea4a1c3e11311 0x103421e447b881e 0x81e2078206887b)) (q (w 0x10da45cc1451171 0xf7c0764437881a 0x18fe297863e81db 0x32606480070195) (w 0xbfa065c52f08f1 0xf4c38e447987a6 0x20861e988208e3b 0xaf22f4c3d90bd1))) (q (q (w 0x4bc37342bd8a5e 0x8401249578f7e 0x25d605986b0804b 0xe941ce49898e72) (w 0x200c2018a38933f 0x27461fd841a9387 0x6b24e9c2e70735 0x6b623180530382)) (q (w 0x1f524fbc61907fd 0x1092512c78f055a 0x10c43f44a3788a2 0x29442324a398faa) (w 0x6f40d54a4188ce 0x14e44c8a2300a6 0x6ae2a08a5d08b5 0x119a0dec2730abd))))) (q (q (q (q (w 0x10c43f24a51891e 0x3c30a4a5d8fa2 0xb1a30ac009001a 0x1cc2536c00505d6) (w 0x7c3c9473191aa 0x1e82537c7bb0f46 0x117a53cc79d0996 0x13242624a7f85b2)) (q (w 0x18c6318845e9503 0xf42542c31b095d 0x54a543c48709d2 0x2a26004800d001e) (w 0x2012545c0b5003d 0xddc00f4a8d8662 0x2a461a08500951f 0x7142334a9389c2))) (q (q (w 0xc644cf41c594a2 0x14b44fc855e933f 0xe444c28516952b 0x202c2f9866d130b) (w 0x112453a4a97906a 0x80c11e4a9984aa 0x154e2a984b09537 0x13fc51d82531511)) (q (w 0x24c622289309477 0x1aaa54ec3db0d71 0x2a7e004800d001e 0x3c00680090021) (w 0x3400486f88023 0x5ac39e4aa1801e 0x146c2544aa38f0a 0x2a4c2914aa589fe)))) (q (q (q (w 0x36436b4a9389c2 0x2aa60918667154f 0xfec526864f0961 0x1114538464f8406) (w 0x12c432681d29557 0x12c42178a6a8c9b 0x5ac40d88e30836 0x17342db85b507f6)) (q (w 0x80c0cf8aab04c2 0x9a43258011120a 0x225c4d1814f0de6 0x340048a890ab2) (w 0x2a4c13d827f001e 0x2a4c13d827f0b76 0x2ab6471856894d7 0x67c557c0d90dbd))) (q (q (w 0x159c430826104c6 0x135427f4ab19552 0x1e0416c87a29567 0x2a9e0758aa6956b) (w 0x29ac0f9844b1549 0x13ec4354a6b9526 0x29ac14a82970952 0x13ee27c8a16852f)) (q (w 0x13ec50bc28f0951 0x13f214bca6b052e 0xa5c250838509c2 0x29344a0823a852f) (w 0x152453544fb82d6 0x80c1fd84fa8a93 0x29c42e686f309f7 0x225c2e884a10a92))))))) (q (q (q (q (q (q (w 0x156400780090022 0x121c2dd8a89001a 0x94c121846d0902 0x27ca2a4ca6b04aa) (w 0xb2c0c1844305ee 0x74c20d841f08be 0x21c41fd819f09f6 0x8ec2d189351036)) (q (w 0x277227dc16b0406 0x268c37984fb0c96 0x172c2e185cd112e 0x13ac2488151029e) (w 0x95454485bb0486 0x94c0048a6b04a6 0x9540068a6b04aa 0x94c0078a6b04a6))) (q (q (w 0x2a245558a6b04aa 0x2414535825304aa 0x53e535825504a6 0x29ac25484f907a1) (w 0x15240a7827f03da 0x30c05986b6829f 0x8f4449826687a3 0x1ce40cf874889f7)) (q (w 0x14d41be89a08a93 0x170e055875b0d62 0x34007800910cd 0x42c02280608b97) (w 0x14d440b40618222 0x219e06d86d08ba3 0x241635880b50ead 0x1afa1a4c3d10691)))) (q (q (q (w 0x4cc34b43d18166 0x242e649418262 0x1b022e6c00d001e 0x27ce3ed89dd849a) (w 0xbfa4d1c00f1345 0x117242ac1d510aa 0x2a4e2368a6b859e 0x1cba465c8cb0a55)) (q (w 0xba440c4aa58662 0x130c210809b02a2 0xd1c4598a8d0fd6 0xe74552895b0682) (w 0x14bc4df41518662 0x2ae6061823e956f 0x75c0e980390365 0x6ce12182988073))) (q (q (w 0x48c2a581290476 0x2aee134825d10da 0x90255ec0d90bed 0x2b060448abf8402) (w 0x10440be821d02ad 0x28a62248a289587 0xd52562c0750f01 0x17e45374ac79336)) (q (w 0x231e18d88c694df 0x169c279841511b1 0x1056405852b0cba 0x21043a4816b0f99) (w 0x11bc5264ac983ae 0x2b3615683009597 0xe4a365c52f0d95 0x1444279407780ee))))) (q (q (q (q (w 0x2b3e41184f68a23 0x151a21bc3b3086d 0x106a568c24b048e 0x1caa569c43102d6) (w 0xc8a395c79d14f2 0x17f435b4ad581d6 0x2b6649a845a95af 0x14e2496c92d0645)) (q (w 0x111427f4adb81ce 0x11bc56c8ab695bb 0xd5e1ab852a95bf 0xb9c3c880eb0ce9) (w 0x10bc4744ae1859e 0x3e417388be91d3 0x2b961e383f695c7 0x2a6a573c36d0349))) (q (q (w 0x3ac2f84ae98692 0x8fa575c791117e 0x227c4c24aed8692 0x50442649859116) (w 0x36436a8aef877a 0x218c0934af181aa 0x2bc43c84af384ca 0x2fc29c4af181d6)) (q (w 0x23de26488f695eb 0x13ca57bc25b0cbd 0xeac1414af98306 0x2bf611883f695f7) (w 0x17c447d80d514c9 0x22fa532caeb13da 0x237257fc0ab0776 0x245c2794b0181de)))) (q (q (q (w 0x245e4ff843108da 0x1bf24ffc4d50a45 0x22ac53a4b0384fe 0x1e5c33e879a960b) (w 0x19ac2368900960f 0x100c49849019132 0x107c16584429263 0x2b042f844438836)) (q (w 0x2b0629585a70402 0x150430b83ff02cd 0x2402584c5390a86 0x128c53849018806) (w 0x2c2e12588f48947 0x1ada586c0b9017e 0x2c462a78b0f8bea 0x354075839b0f21))) (q (q (w 0x10dc20d4b1384ca 0xfe40b585191086 0x11a4235879708da 0x2c4c0ca8197075e) (w 0x14c437d876d15c2 0x49c05f8b08886f 0x2c2a421c1fb04be 0x90411d80bf048e)) (q (w 0x153c0b58ac11086 0x257c29585a7106a 0x210e0cb819d10da 0x2c263be8075161d) (w 0x1e7c392873f086e 0x154441a85f30a9e 0x257c405866d0a56 0x1e4c29880ab10da)))))) (q (q (q (q (q (w 0x28543cd44378f42 0x177418682a707f2 0x19c3498a6d060e 0x1e5c0b581d900c6) (w 0x43a585c7250e7e 0x11c289833f1166 0xebc2ee800b009e 0x2c3411d40478806)) (q (w 0x5ac0ce82590482 0x2b8402387971616 0x1cfc37d87950eda 0x9b413882690e4a) (w 0x1d5c3d082730daa 0x92c0b1823a821f 0x10dc0878b089617 0x153c3cf87250e7e))) (q (q (w 0x169c2c988350be6 0x2ac436895f0a56 0x1d5c3d087930a62 0x117c1fc88f8821f) (w 0x9840fc8b13059e 0x20d221bc799033e 0x2c362988b099622 0x150452681830a21)) (q (w 0x80447c853907f2 0xa64121823b03f2 0x9a40cf81d303b6 0x80446e451184e2) (w 0x58c2884b1181c6 0x1a4c2a0813d0a23 0x1b403880670a72 0x9c436a8b11161a)))) (q (q (q (w 0x67c499843704e6 0x1e543b6810f0f32 0x1e7c392873f0df6 0x14ac2a885a70b26) (w 0x27b449f880b0cba 0x2ac3d087930a62 0x464120410f8eae 0x58c38b4b0d83b2)) (q (w 0x39c1388b0d02d2 0x24cc58888dd04c2 0x14ac2a885a70b26 0x2a541d28a649627) (w 0x2e405f871694cb 0x5ac20a82410496 0x1056101852b0b4e 0x2b442a3816311b1))) (q (q (w 0x9b420a83fd0c32 0x1bec3ca845314ca 0x65c0ce852b0b4e 0x1e6220ac2031626) (w 0x80c5898415033e 0x43c3ce8a790e56 0x1cfc3cf886d11c6 0x14c405587570e4a)) (q (w 0xe6a087c7a10f26 0x35403a877d15c2 0x2c3c532c0eb0f22 0x106a58ac7a11627) (w 0x18642a083ff0306 0x1b403885450a72 0x2c5e0b581d303b2 0x11e3ab8ae1008d))))) (q (q (q (q (w 0x76458cc239024d 0x11c3be80751637 0x9c436a8b170f2e 0x2374132826904e6) (w 0x1e543b68453162a 0x2c4425587250df6 0x164c41a85f30a9e 0x1544499886d12be)) (q (w 0x1e8439f85310a56 0x6045764b158eae 0x1b403885390a82 0x1e543b681d303b2) (w 0x237258ec73f0df6 0x14e4073806d1632 0x2c740b481630a82 0x24cc58a843704e2))) (q (q (w 0x164c2d38551127e 0x14ac4f68b110a9e 0x1bec3ca876d106a 0x14c43ab87250e7e) (w 0x38c56d44378f42 0x14c40558b0895b7 0x10ec15a4b098f26 0x23cc1ff841b083e)) (q (w 0x14f413186170ba6 0x1c403a8a650a86 0x1e5c0b58ac11612 0x1bec3ca876d1202) (w 0x6740ca84ab0e7e 0x17cc0cf8799032e 0x19b42958551106a 0x2ac436895f1016)))) (q (q (q (w 0x106a21dc7930a62 0x11ac01c83f9030a 0x11c57080b90f2e 0x7443be82410476) (w 0x2c3c0e6807100ea 0x9cc13682590daa 0x169c4af843b04d2 0x21b42a785f30b26)) (q (w 0x1e543b688350a56 0x1e84298873f0df6 0x10dc0cf8799032a 0x1c943ab80ab0f26) (w 0x58c56d8540808f 0x24cc586827102d2 0x169c2c988dd04c2 0x24f221bc52b0aa2))) (q (q (w 0x20d42f9854f1626 0x67c3cc852b0aa2 0x1bec2988203086e 0x11a221dc76d0f2a) (w 0xa640fa81eb091e 0x2364570813d0486 0x19c0e8877d0d26 0x9cc36a8b0f00ea)) (q (w 0x67c3cc843b04d2 0x17cc2d38437032a 0x80c41a852b0a9e 0x14c408780470f3a) (w 0x1e543b680ab0f26 0x1e84392873f0df6 0x293c24740478eae 0x1e5c20183091446)))))))) (q (q (q (q (q (q (q (w 0x21c4392873f1216 0x27b407c8ae30b6e 0x1e843cf852d10c2 0xc2c349410f808e) (w 0x1c9408780670877 0x14b443089ed01f2 0x43e02387a10f3e 0x240623783090f35)) (q (w 0xfe4264832d097d 0x14b448089370a2a 0x1e6413285b10cda 0x27b407c88bf021e) (w 0x11c578826510c2 0x1e843cf852d0eae 0x242e20188f8821f 0x114c58b89378f2e))) (q (q (w 0x1c9437d87950eda 0x43c13682710956 0x14ac2c9873f1622 0x23740fc886d12be) (w 0x2bc43d0879f0a5a 0x23ca527c757008e 0x2c6c03680710a22 0x197449f8a4f0f32)) (q (w 0x23742a785930b4e 0x20d4295880b13da 0x1cfc37d87950eda 0x1e7c2968af10e4a) (w 0x1b540a0826d04e2 0x1d5c3d0810f04e6 0xaf43cc4511808e 0x284c0f28067057b)))) (q (q (q (w 0xc24185879b0d26 0x3e445f83bd07ee 0x9cc36a81410a22 0x1e843928757021e) (w 0x210c49b410f808e 0x12ac37d87950eda 0x17c40fc819f0f32 0x92c57645118a5a)) (q (w 0x144403881d111e6 0x1bec3ca876d0be2 0x65c0ce8af10e7e 0x1446296852b0b4e) (w 0x902421c0b915e9 0x1504421812703a2 0x144413682591616 0x20d4295854f0b4e))) (q (q (w 0x1cfc37d87950eda 0x65c0ce852d15e2 0x10c430d841a8a23 0x11b40b583090f36) (w 0x11ac234879707f2 0x144407c8ae3075e 0x43c0ca819f0f32 0x1c9439f879f0a5a)) (q (w 0x43e3ab80470f42 0x764288c16b160d 0x14bc3cd8a730c37 0x16dc430887113da) (w 0x153c2c98b1a949f 0x49a532c8350a56 0x2bd62a78ae18692 0x14bc30d8b098b22))))) (q (q (q (q (w 0x1df2532c73f14ca 0x1d40338b0f8876 0x293c1338a651623 0x186a527caf10e7e) (w 0x254230dc1d503ca 0x1c9a532c141077a 0x19c36a861b04e6 0x22fc185869314ca)) (q (w 0x2bc439f8a4f01f2 0x293e1ff841a8c37 0x110a589caf51069 0x18643158b1587fe) (w 0x75c0f08b070a8e 0x13ac25586fb0f2a 0x5a40b188f2960f 0x49a58bc197033a))) (q (q (w 0x18942a0882b1086 0x1e543b68b0703c2 0x1a4a583c1d70df6 0x1e6c58b8b07061e) (w 0x1db40fd8b130a5e 0x2bc439f86fb0f2a 0x2c1e0cf8197033a 0x2bc41318af50b71)) (q (w 0x2bd45848b0695eb 0x14bc2884af595e2 0x153c2a588350482 0x9641a481270ad2) (w 0x186c578873f15ea 0x1d5c3d08047021e 0xd243fb45118e4a 0x79431f81d70486)))) (q (q (q (w 0x5ac1c283090f36 0x1b543cb846d04e6 0x29941d784690d26 0x3e445f8ae30616) (w 0x67c3cc8b110a22 0x1cfc087861b032a 0x1d5c02387a10e4a 0x20944808798821f)) (q (w 0x157c28a8319074a 0x16c4471866d0966 0x14b410182610b6a 0x284c0f282bc8a23) (w 0xc24185879b0d26 0x1b540a083bd07ee 0x25ba15ec51104e6 0xaf408e811b1246))) (q (q (w 0x29e421b80f9117e 0x1bec3ca876d0a5a 0xaf63ce82030f42 0x5ac582824315d1) (w 0x16d4438854b03b2 0x99c539873f0b6e 0x1cfc101879b15e2 0x19c0f288308a23)) (q (w 0xc2c36a869304e6 0x10dc07c88bf14ca 0xaf43cf85110a5e 0x1e8437d87950eda) (w 0xaf639f879d0406 0x21b420a88e30e55 0x29e43d0852d0f3a 0xef415c83f6882b)))))) (q (q (q (q (q (w 0x154c13986d50282 0x11a4235846d07f2 0x105407c88bf15c6 0x80c3d0852d14f2) (w 0x2bc42f842b98f3a 0x105412e8ae0882b 0x1e7410188350a9e 0x27943cb45118e7e)) (q (w 0x1c941a4824102d6 0xfe41c2873f0406 0x152c131850b0962 0x159c2b4886111f6) (w 0x14bc3cd8af115c2 0x1e7410187a10a22 0x65415c879f1622 0xaf40cf87990e7e))) (q (q (w 0x79424d45118e4a 0x13f446a842f1156 0x104c49e84c90b6e 0xfe420382730aa6) (w 0x11ac36a869308da 0xc2c234838515e2 0x3e445f8ae314ca 0xae43cf85110a52)) (q (w 0xaf40ca819f0f32 0x11c087879d0406 0x1e84392873f0eae 0x43e1bc83e6808f) (w 0x251a15cc923047d 0x27dc0b342bd833e 0x59e10088f30a8a 0x10bc20d83f912c5)))) (q (q (q (w 0x257c0b584d509fe 0x1e6a288c73f10da 0x134c258455393ae 0x186e32c83fd09a7) (w 0x18fe2a085470ae6 0x100c26088f70849 0x150c0ce8b008e57 0x23ec25a808d0646)) (q (w 0x25122c0c58113da 0xfc3c8845d0786 0x46415c403f81de 0x5ac077c26503b2) (w 0x10bc21885528573 0x740eb841d03b6 0x76c4eb401d802a 0x10c400c879b03ae))) (q (q (w 0xffc20d841f085e 0x7411f8ad10c32 0xae40ce819702ce 0x1bec3ca876d0f32) (w 0x67c077416782d6 0x91c00e88f481df 0x8ec120819d032e 0x1e543b682611616)) (q (w 0x59a00ec16b0df6 0x3bc3cc801d0406 0x21842c985a712be 0x27b4295886d1582) (w 0x9ec581401d82d6 0x13042648ad68573 0x100c43687fd03f2 0x21842c980ef0f32))))) (q (q (q (q (w 0x1e5c29585a713da 0x8ea077c535003a 0x14ac2d380ef1246 0x36436a40ef8a6a) (w 0x11b41e585248aa7 0x150c30b815f149a 0x1e642a98281007e 0x8cc58b872b04ca)) (q (w 0x1e543b681f90402 0x5843cb84ab0df6 0x126c3cd455382d2 0x1094325846d085e) (w 0x72c3fbc4031132 0xaf41308799032a 0x1e5c07781610aa6 0x27b449f8861003a))) (q (q (w 0x202c31e886d0ffa 0x248c46c40ef8a6a 0xff426684b09063 0x150a455c61702ae) (w 0x20c40b488ab01c6 0x984585819d032e 0x1e74101893d057a 0x218447d85a701de)) (q (w 0x1db400e89ed0a56 0x1cfc3ab86fb0f2a 0x14d405580470e4a 0x275a00ec7930f3e) (w 0x10bc218879b03e6 0x1bf4240862881df 0x10c4077879b0572 0x1e6c0f689d681df)))) (q (q (q (w 0x3be217843101de 0x18a620181f911f1 0x277c44b84850809 0x8ec15c86fd03f2) (w 0x1444121825304aa 0x14ac2d3816b0826 0x11e43be45118e7e 0x11ac418c2cf05ce)) (q (w 0x4643cc819515d6 0x24f415e82610482 0x14443ce84070406 0x14ac2f288610b4e) (w 0x104c0b5883513da 0x53c3cd85370e7e 0x23d62248a3a8a23 0x277a47bc27f0572))) (q (q (w 0xfe447b8a4d08da 0x22cc45d490189aa 0x251e1df8522928b 0x16dc49a89011289) (w 0x67c0a781f904c2 0x1d5c0238a570f32 0x222448049458e4a 0x295c3cc8945112e)) (q (w 0x1e5c0a7879b0a6e 0x11c05587930a22 0x222600e87570e4a 0x12c425a821d1259) (w 0xe1c418846b07f2 0x4640eb81e315d6 0x1e5446c8ac10482 0x20d42f285f10df6))))))) (q (q (q (q (q (q (w 0x14ac2d3859311f6 0x65c0ca82bd0f32 0x14dc4f6886104c2 0x10bc51d48318406) (w 0x23dc2908485093e 0x14dc1fc84b10992 0x23de3cc814f0f36 0x119c212846d124d)) (q (w 0x20c40b081cb11ee 0x18f43cc8261032a 0x202c15e886111f6 0x22243ce820313da) (w 0x1cfc3ab85110f2e 0x1e6c29b87250156 0x1e4c023801d029e 0x1c40368542803b))) (q (q (w 0x74a418c1570a23 0x2b3a444c1b7032e 0x23de3c9879f0a6a 0x23cc2cb806503d1) (w 0x23dc21884390ab6 0x1e543b6823f002a 0x7ec3cf816b0df6 0x1db4125883080cb)) (q (w 0x194125c6fb0f2a 0x80412c81d903a6 0x22243fe879f03f6 0x3bc527406582d6) (w 0x76221cc4ab08a6 0x67c418c8dd0232 0x2b4430c84390f32 0x2224032823b0482)))) (q (q (q (w 0x21b42c985a712be 0x1e543cf85350a56 0x5ac3c980ab0df6 0x94c12a86fc80cb) (w 0xfe420d842f1566 0x294a21cc963090a 0x122c44b84bf02ba 0x257c21c84050dfb)) (q (w 0x277c3cd853710da 0x1d5c032814f09aa 0x9a43c980ab008e 0x1cfc0b58413003a) (w 0x164c41840658e4a 0x19dc46c44398a56 0x1e7c29a852b0b4e 0x23de29b849e9063))) (q (q (w 0xe42d680b104a1 0x5447b84350ae2 0x2c610d816b03ae 0x2c40ed81cd1575) (w 0x222446c82410872 0x153c2c985a70c7a 0x14dc41a852b1016 0x20c4275814f0f36)) (q (w 0x5ac032879d0406 0x1d5c37d87950eda 0x2ac02387250e7e 0x2be2032c01d0f26) (w 0xec29088f30992 0x2c6526845f08da 0x23de0af85110c2d 0x5431487990162))))) (q (q (q (q (w 0x7640e9824b047e 0x1db40fd820104b2 0x24fc13486fb0f2a 0x21b43fe85a713da) (w 0x14d429585931112 0x1e5c418879d0f3e 0x2ac3c9801d00ca 0x11c3ab873f0e4a)) (q (w 0x2c433b823a8163 0x14d429585a70e7e 0x2c605587930f3e 0x1174526803b0c15) (w 0x92e0db81bb1082 0x11fc42084c9143d 0x11b417b803b0a42 0x18e40af8a4d08be))) (q (q (w 0x23cc2a085470ae6 0x8cc39587990496 0x7e40fd820104b2 0x141c37d87950eda) (w 0x5a40b0879704d2 0x148a125c4ab02c6 0x1e441df825989b6 0xfc36a460b81d6)) (q (w 0x37413b403f81be 0x182c46e40dd8b7e 0x1fdc3cc40df84d2 0x37c0ca819f0396) (w 0x27b449f87970496 0x21b43fe852b0b26 0x37e0b0880b0c7a 0x6dc45580e70a85)))) (q (q (q (w 0x1db408c808903aa 0x27b447d86fb0f2a 0x80c46e852b0b26 0x248c57b424b8a6a) (w 0x80c46e84530496 0x2b54259424b8a6a 0x6dc2f78541043e 0x22442085450a72)) (q (w 0x1e543b68a9b0232 0x164c4f688fb0df6 0x80c29a852b0b4e 0x92c3cc803f1246) (w 0x27b449f826911ba 0x2263ce82030a6a 0x12cc30c84cd0a8d 0x22ac2c0808d07fa))) (q (q (w 0x197a125c9ed11f6 0x22ac2a1824b0cee 0x2240cf819d032e 0x58c06f879d0406) (w 0x27b447d80b102d2 0x1e543b6879f0a6a 0x1c9439f87570df6 0x743c980ab008e)) (q (w 0x24043cc408980ca 0x80c3ce8a57112e 0x1bf2058c73f03f2 0x13544ef87991202) (w 0x9a4392875714ae 0x224023814f003a 0x186a06fc0650f2e 0x61424f424b8c32)))))) (q (q (q (q (q (w 0x67c12585470302 0x8ec120821b0872 0x23ec37d87951112 0x14ac2d3859313da) (w 0x10e629b880b0c7a 0x133637d876d099d 0x16060db81bb0939 0x16042b880dd0e2d)) (q (w 0x196412584d3007e 0xd2457b821b099a 0x1cfc37d879511ba 0x1e6c27582690a0e) (w 0x202c31e88fb029e 0x1e5c4f6893f0162 0x86c0468a9a807f 0x12cc1fe86190a8a))) (q (q (w 0x65c31f821f0962 0x58c01f819f033a 0x37c3ce843902d2 0x24fc47d85a70162) (w 0x1e543b689ed0a56 0x141c39f87570df6 0x13ac3cb801d0156 0x1e6c29b872500ca)) (q (w 0x1e4c0238089029e 0x1bec3b68510803b 0x21845788264807f 0x46411f40658b16) (w 0x14ac43085a704ca 0x1204407408993da 0x78c01f81568163 0x74c058879b03be)))) (q (q (q (w 0x1bec3ca806503b2 0x80c3ce820103f6 0x1e740b58936807f 0x14ac2d38aec81bb) (w 0x245a06fc73f01ba 0x59a125c63d0cba 0x162443985b10fea 0x2bfc12541678406)) (q (w 0x1e64058879b02ce 0xeba125c2030f3a 0x10e63ce879715c6 0x78c279854714bd) (w 0x3bc0b3824b0cba 0x37c058879b0872 0x37401f8195032e 0x141c37d87950f32))) (q (q (w 0x80c3ce81fb03f2 0x224c11f403f8e7e 0x22408d811d04ca 0x2260cf806503b2) (w 0x218449f87fd0aa5 0x80c3ce89ed10da 0x4c408f40dd82d6 0x153c185869300ce)) (q (w 0x2bc413286b70b72 0x22411c80dd01f2 0xfe39f803f033e 0x67c0328a7303b1) (w 0x2265398af280cb 0x67c032823915e2 0x14cc3cd80b10f32 0x80c3ce803f0a52))))) (q (q (q (q (w 0x136c4c8403f8e7e 0x47a032c52b117e 0xf1412c40dd80ce 0x1e7c01f826901bf) (w 0xfe39f82030f3a 0x3be07c8837024d 0x1cfc3ab8923007d 0x1e7c00e80470e4a)) (q (w 0x46e1a4823c807f 0x98408ec5b50a96 0x5ac39b41678e7e 0x12ac20a8af10872) (w 0x1e64058879b0a66 0x1cfc0b38195033e 0x1920b3c73f1246 0x46c39f40658b4e))) (q (q (w 0x1960b3826900ca 0x1cfc578834909f5 0x1e6c0588799033e 0x1d5c49180650a66) (w 0x7402387250e7e 0x24f2032c03f0f3e 0x5ac455411d823a 0x65c585823b0a86)) (q (w 0x2fc05c819f033a 0x197c46e88fb0b4e 0x228a0b3c9ed0a56 0x1adc34980670262) (w 0x1502125c0f90616 0x2bc408e44159086 0x244208ec73f0f3a 0x1204325852107f2)))) (q (q (q (w 0x99c0ca819f0f32 0x46a21cc86111f6 0x47413484390b3e 0x92c0b385330f36) (w 0x1bec3ca876d15e2 0x1c943ce879f0e7e 0x6740cb84148237 0x1e543b688dd01de)) (q (w 0x1df403a80f90df6 0x194491811a81df 0x1cfc3ab879f007e 0x213201fc01d008e) (w 0xf144ff40658792 0x47612a82b90237 0x11c08e8385111d 0x47a08ec03f003a))) (q (q (w 0x25442a781291622 0x2a6c32f85a515fe 0x2bc439f82030692 0xd2406e869282cf) (w 0x16e418581290a9e 0x24f41dd80f912a2 0x1cfc1018aeb0be2 0x5ac31f40dd95e2)) (q (w 0x152c0cf81970482 0x159c2b4883b11f6 0x19c09881e5023e 0x924077843b0406) (w 0x37410d86b70692 0x141c37d879502ce 0x80c0a7879b09d6 0x2c3a06ecaf10e7e))))))))) (q (q (q (q (q (q (q (q (w 0x484093813100ea 0x16e42a786b70692 0x14a4578873f127a 0x2c4409340ef81ba) (w 0x18fa08fc5a50a9e 0x9bc47d88711082 0x159c2b5806703ca 0x50409086930daa)) (q (w 0x1bec3ca81290286 0x92e118886a82cf 0x86c124816b02ce 0xd2408f8a9b0482) (w 0x14a407782690d6e 0x13ac2838af101ba 0x1cfc101814f0f36 0x1d5c01f811d0f3a))) (q (q (w 0x7600e80470e4a 0x261201fc83903a9 0xe6a023c3a901d6 0x177406ec46b009e) (w 0x21d402340ef85ce 0xb64272404781d6 0x47e0cf8260823b 0x11fa0b3c4d109e5)) (q (w 0xbdc23f42b99416 0x10e627189f4882b 0x20221dc0750ccd 0x1c9c42040318062) (w 0x204c1054081833e 0x12ce153842a8417 0x1336092883903b1 0x134614d829f06b9)))) (q (q (q (w 0x23e0a4808f0415 0x82e06188810801 0x19aa269c82b0801 0x280a25dc4bb097a) (w 0x1a1225ec1c90386 0x14bc3dc44fb80ce 0x16261a683488aa7 0xe422cfc0750249)) (q (w 0x127a1a8c5f306a2 0x5ac44245a59382 0x20d41a88a048b63 0xe2c1ac43519342) (w 0x20d44d08a050bf2 0x1dbc2f487728717 0x20ac0e345b5853e 0xd4607583508c17))) (q (q (w 0x1b4a30dc1f90be1 0x13c2314c77f01c2 0x75231cc411081a 0x1114282465984ba) (w 0x1e4406187408cef 0x1bee2a781c68d6f 0x43237ec3a71029 0x89c2ac405f80be)) (q (w 0x1c960758738821b 0x17a393c4e10a01 0x241c3ed405f850a 0x3162ae80c4850b) (w 0x17c22aec8f10481 0x11bc3c4472b8406 0x3c30347378f0e 0x17b2303c00d0012))))) (q (q (q (q (w 0x260068009001e 0x36101831b0969 0x3e25481c9136d 0x9422f6c67504ed) (w 0x136427f45ab8b56 0x12d447282668e7f 0x190e0cf86428f27 0x13923fbc3ab0c25)) (q (w 0x1b42318c19f0c62 0x5ac4e84813825e 0x20e613f8a869063 0x1fdc097860b0c05) (w 0x1f5c0a787da8c17 0x36c4a147f78fba 0x4bc554483b85b2 0x1d643bf86d700ea))) (q (q (w 0x21d60f68a8890e7 0x221613f827b1511 0x222609781350d09 0x224e0ae827b13e9) (w 0x1b94455c0d911bd 0x1f8a472c7670fd2 0x1f5a478c5370a62 0x7da480c763033e)) (q (w 0x1d520fbc15b02ba 0x67c2d9490780ea 0x231646287628b67 0x2722488c0d90c01) (w 0x29f439c4917825e 0x249e09686d89247 0xe2e1b980b50715 0x24b6099812f0d4d)))) (q (q (q (w 0x281249bc4811491 0x3ac3b3494392f2 0xdf43b349458f5e 0xebc0e08a2292a3) (w 0x258e033868c8383 0x1a0a4a8c9510d61 0x1b824b7c1350266 0xa624c2c6c30272)) (q (w 0x225a4e0c13d03d6 0x25ac4a149d78ab2 0x20e60ae88389287 0x27024f2c4811481) (w 0x3ac3d849c184fa 0x3ac34649f78ed2 0x49409080670d2a 0x239647287da9417))) (q (q (w 0x287e3f189130fbd 0x28ee3b4819f0fb9 0x12da3f7c2eb0fdd 0x287c3f04a4f88a2) (w 0x294e19e8610943f 0x1dfa52fc2bb06d1 0x48403a890701d6 0x8c4fa4a65824a)) (q (w 0x269613f89a48047 0x13a613f848509d2 0x26da4fac13d0215 0x5640f989b7888e) (w 0x2ace06d875894f3 0x10c42d24abb8da2 0x272430f86d68b4b 0x2b3e23789fa9583)))))) (q (q (q (q (q (w 0x1e6a414c82903a9 0x1d5a3cdc6c306e6 0x1d9a568c6b106e6 0x1ac3c645c38b86) (w 0x5145614ad58d46 0xf761ee8acc9587 0x2bea17ec3d905f9 0xf5448b4acd879e)) (q (w 0x20e60a78838922f 0x43a274c15d09d1 0xf1416f410f8a6a 0x2a1e0ae8a8685bf) (w 0x2c5a4cbc3df132d 0x4b441d4ad78292 0xae620782b89077 0x23ca1eac3d510ad))) (q (q (w 0xf844b548578292 0x25ae29889a091e7 0x43a023c3cf008d 0xf64522410f87a6) (w 0xb7e26d82de879f 0x11a0b7c3d702dd 0xefc27340478a62 0xf5e28d84c087a7)) (q (w 0x1a0a1ecc46f0f6d 0xc52522c6a306ee 0x2722570c9911372 0x79434e4ae3816a) (w 0x1d5a574c19f1202 0x3843734aeb94d2 0x207c4898a3895db 0x1a5409886b89473)))) (q (q (q (w 0x2bd6098868495e3 0x1b9c033812d038d 0x1b9a0e3c6a50f62 0x4ac3704af78256) (w 0x2bee13c85ca95f3 0x2bd257fc12b1391 0x2aa24e6c9cd0256 0x1db257ac8350a9e)) (q (w 0x72452844d189a2 0x1d5c1b8875a94a3 0x207c51c8a5c8eaf 0x222449386969473) (w 0x249e51c8a1e9113 0x1ee250fcaf90d85 0x4ac36c47ed8fda 0x278e15389e29473))) (q (q (w 0x41a57cc5d50569 0x7e434041078662 0x20fc0c58a4e9603 0xcc41cc418b896e) (w 0x9cc06c8262949f 0x1b1409586e29607 0x26661b68998960b 0x1b8c3b288ab0fb1)) (q (w 0x6f61d881bc9157 0x16642be800102e5 0x2932000c1490aaa 0x5ec000840b081e) (w 0x9940ec81b7042e 0x21c40cf88410c86 0x159c2b58861127e 0x7e4321400181d6))))) (q (q (q (q (w 0x15563ab876682e7 0x603a80010875 0x130a2ccc1c50531 0x27ac3bf4757868e) (w 0x2643554b078eaa 0x2c3e19584c29613 0x17cc4d089990721 0x266650280ad106a)) (q (w 0x2c460a4814b0969 0x279432581bf150d 0x192c0df89e4950f 0x1a261138688837f) (w 0x2c4e0288049058d 0x28604f80a1098d 0x2c5e1ed83e10efd 0x243c2ee82bf080d))) (q (q (w 0x1e9a58cc00505ce 0xf6c3d84b1b87b6 0xf861f086f8963b 0x2c3a37cc3db0f55) (w 0x135c4484b0f89b6 0x2c861958958963f 0x1eb24b8c9710731 0xf6c3d44b2387b6)) (q (w 0x7941ed8694964b 0x1cc42344b278df2 0x1d541d883e88e63 0xfa639b877f0da6) (w 0x2ca64d882ed0731 0x2aa595c32b0c21 0x2cbe07c8b2d86fe 0xe74594809907c1)))) (q (q (q (w 0x2cbc194880506ca 0xf7c00e40f981f2 0x3e4596897087bf 0x1d0207cc3df0652) (w 0x279c4ae43df87b6 0x1fd447387fd0836 0xfec24c863d0c82 0x62c2378b1b0862)) (q (w 0x2c9420483090df2 0x2c5c45f80ab0a52 0x2c8c46184cb07be 0x5ac2b743e181f2) (w 0xf6e1ed875892bb 0x31a4f3cb2d117d 0xaec1b483b50042 0x1c121dac8bf162e))) (q (q (w 0x1cd42158a9d085e 0x2c5c15d83df0a52 0x2582382c9e7117e 0x1c1417583b5876a) (w 0xc6425788e70cba 0x22fc0c5861107f2 0x279c58b88c31646 0x93454e44af81f2)) (q (w 0x2c9c2b7470587be 0x13cc33288d5093e 0x2c6c21885290e0a 0x132c1f0830b095e) (w 0x1be44618b23163a 0x3e458b80ab0612 0xe0c3238b1687c3 0x1532257c8bf0156))))))) (q (q (q (q (q (q (w 0x10bc282824312ba 0xd8c05682a71422 0x25dc1fd833d12b2 0x102423784af1636) (w 0xf7c5918529164a 0x22fc1c186f9163a 0x294c454454d8156 0x2c5c45f80ab0706)) (q (w 0x168c0ca87308c8f 0x5ac593823f12da 0x2c6c37c83df0a52 0xd8c182897c8ccb) (w 0x191c2038977067a 0xe0c1fb83090a9a 0x2c5c45f80ab07c2 0x1fc450a43e181f2))) (q (q (w 0xcf4279865d0fea 0x1c1429482250992 0x2c941fd83e106fe 0x62c58d84311646) (w 0x1be44618409117e 0x3e458b80ab0612 0x153425787068a9b 0x22fc204830906fe)) (q (w 0x3e405583e1162e 0x147c23083b4895f 0xdfc184818b14a6 0x2ac1f088bf095e) (w 0x9821dac0f9162e 0x13cc10184c91236 0x19042a887fd07b6 0x11b40ca84990c92)))) (q (q (q (w 0x2c8c294846508d6 0x10c4203870507be 0x1be446183b51636 0x2ac1f084af0612) (w 0x1bd21dac0f9162e 0xed41828363067a 0xf8445f837f10d6 0xed607c8b170156)) (q (w 0x21ac1da86470e0d 0x2c5c1f0830906fe 0xed605580f9117e 0x18d400e85a70b41) (w 0x119618482de87c3 0x8f427981f91501 0x169c3fe87050a52 0x10c424c86490c82))) (q (q (w 0x101458f846f1186 0x2b43088b1d1636 0x1be41bf832b05be 0x14a459283091642) (w 0x22fc1ef8b170156 0x230a235c3b501f2 0xcac3088b1f0e0a 0x2c5c18488bf13ce)) (q (w 0x12be07c80ab076a 0xc1425786650add 0xcac05683630c22 0xc241858b2113ce) (w 0x3e445f8b1708d6 0xee407cc0ab076a 0xc2405543b58156 0x1c12235c3b5162e))))) (q (q (q (q (w 0x203454d44af876a 0x10c41ed84af09e6 0x259430880ad1636 0x11ac37c83f10676) (w 0x14a41e28b1d0996 0x2c5c45f80f90156 0xed459188c307be 0x1924257889c87b7)) (q (w 0x10c4262849903f2 0x18442378b1b080a 0xcac1a380ad163a 0xc24590886b0df2) (w 0x14a459283f307e2 0xf7c58b80f90156 0xed445f83db1186 0x169c4ae824088d7))) (q (q (w 0xa9c0fc8a150c4a 0x100c1b184c31636 0xcac1a380ad07f2 0xc2459086f91166) (w 0x230c1ed846b07e2 0x2c5c45f80f90156 0x25da1edc3b507be 0x18444bb43df868e)) (q (w 0xe0c184833b068e 0xed445f8b1707b6 0x26c2055c0ab01f2 0xddc35a40f9865a) (w 0x34c053802e876b 0x237c39c402f81a2 0x235a053c7490d9e 0x2aac2228425030e)))) (q (q (q (w 0x6941958a3e81a3 0x24944ff43db8706 0x1844448446b89aa 0x12661c1833b068e) (w 0x3e2257c24d0d85 0x14b43f144c58772 0xf3c3d845298a66 0x1ec22a6c7dd0f1e)) (q (w 0x27141e7456f95da 0x14b429787e08c83 0xfa429787888c8f 0xfa6055864713f2) (w 0x27ac46980690d29 0x19260558b070156 0x199605580eb0721 0x1bd64b789410d75))) (q (q (w 0x1ae237cc1330d69 0x4cc36447058266 0x38413980768e63 0x1cd616c80778156) (w 0x1eac36b846f0ffd 0x15b23f8c0ab0c8e 0x19b422e83cf04ba 0x20d440589350be6)) (q (w 0x2ac237852f156e 0x1ff605589a08feb 0x2a5a08ec11d0f55 0x22ca30dc0ab0c36) (w 0x38430d47ff8806 0x22461878694901b 0xc641b280ad0111 0x67c2dc85f30506)))))) (q (q (q (q (q (w 0x1e1c13988bd11be 0x1e3c3bf86d30c52 0x218c55440898156 0x2ac553807511be) (w 0x1b9429689ec8c53 0xf3c0cf889f00ee 0x1de05580eb05b2 0x1f6c139852d0c35)) (q (w 0xf6c07580770dbe 0x1de45e83a50112 0x1b5c314812d1121 0x22445e80770f52) (w 0xc3c0e34077874a 0xf3c301882b117a 0x1dc3ee87b10ade 0x18ea03bc3a50112))) (q (q (w 0xf1c03b80898ffe 0x186e4cd83ce80ef 0x2ac0b5858f03b1 0x1e0432087b68b1f) (w 0x190605580eb0c53 0x224607580ab1331 0x18a2320c3a50c82 0xf3c36046298156)) (q (w 0x3ac1d289ed113e 0x18a409986b50156 0x1dc07583a50c82 0x190620288b28c53) (w 0x18a4456889d834a 0x1c7c332462980ee 0x1ffc1d289ed113e 0x18a604486288e3f)))) (q (q (q (w 0xd9e003809b06cd 0x1e8c1d289d51341 0x22743d187050156 0x18a43d185310112) (w 0x2ac40a408980ee 0xd9e1b385c48c53 0xe9443487310c51 0x1de03b80890f7e)) (q (w 0xd1c26183670a01 0x22743ff80898676 0xb643fa407780ee 0x1fd637086df06cf) (w 0x20321f4c3c707d1 0xf1c3fa480d84e6 0x191c1d283e9101a 0x293400d43e980ee))) (q (q (w 0x199418c84bf07f2 0x1cdc3c389fb0992 0x191c4f6893f113e 0xd9c08e47f58156) (w 0x49c03a81a6823b 0x24c046858711ba 0xb4413883250b9e 0x1394332804705b6)) (q (w 0x1f0c3ed810f01d6 0x1fd42da811d0f6e 0x20ac2a8889f10a2 0xd3429589ed106a) (w 0xfa405586470956 0x1fc2049c077074a 0x4763d483a5078e 0x208456784ed0851))))) (q (q (q (q (w 0x1ea408e87a30156 0x24c3bf87ab0f5e 0x24e03b8647074a 0x24c03b86470e3d) (w 0xcd4106411d8156 0x1b5c55e86b8834f 0x20ac3a083c70156 0x13ca168c0ab0a56)) (q (w 0x81c23d85170436 0x15cc1ff841b02f6 0x2674087849f111a 0x257c06582d10f46) (w 0x222c428863d0cba 0x27b441a880b10da 0x1dbc22984ab074a 0x10c43bf86ff0f4a))) (q (q (w 0x191c04987ff0f4e 0x4743d780770f56 0x26c2e240938156 0x11e43080468197) (w 0x47627e8421097d 0xfe42a881730981 0xb641e786310c06 0x94c0d3417381d6)) (q (w 0x69e28084bf0982 0xcec1a3811d06c5 0x24c0448093040f 0x24e055885a8113) (w 0x24d422f83f91165 0x153451d82d90bfe 0xe943ff856f0fba 0x2ac00d87b10f1e)))) (q (q (q (w 0x1c72168c089078e 0xb6404986090e62 0xb443df87ff0fba 0x1dc3f187b1074a) (w 0x1fa203bc0890f1e 0x1dc31d40898a52 0x24e1ec87b880ef 0x202a03bc34100ed)) (q (w 0x2ac1f542d18156 0x1edc55a84e485b7 0x20d444f885107d6 0x4821b3c0ab13da) (w 0x289a1ecc0ab10f2 0x5cc3c043e98806 0x20da1f5c7b70f46 0x2ac3d788730a6a))) (q (q (w 0xd9e1f5836708f7 0x14d43c681730fed 0xd9e496836682e7 0xe941f5847b02e6) (w 0x2ac00d84910a0e 0x99a0b9c077078a 0xd9c1f5447b90c6 0xf14457801b074a)) (q (w 0x5ce055807702e6 0xd9e3c685330f11 0xfae3ed85330fad 0x13b63d785330f55) (w 0x5ce03b83cb02e5 0x13ce3c085350f19 0x14a62e585350c29 0x5ce03b84db02e5)))))))) (q (q (q (q (q (q (q (w 0x67c14285350f6d 0x1e8a2a6c0ab0036 0x1f3a2b7c7af0a6a 0x18ea2c3c7d30a66) (w 0x5ce03b817307d2 0xd8a1f4c0eb04c5 0x269420284210676 0x264c0d382531512)) (q (w 0x5cc26a888f09fa 0xf9a03bc34100ee 0x23d420241738156 0x24fc2648584834f) (w 0xb644f68acf0bd2 0x16161bf863a87cf 0xe944f6889f0c25 0x1b443b087550eb2))) (q (q (w 0xf9a2dac0ab00ee 0x14b42da43e78156 0x16d603b87690ece 0x1ad2044c6470111) (w 0x16122f4c6d30256 0x16161e685b50ffe 0xf322dac3550da5 0x2c7a1edc58507b6)) (q (w 0x16141ed8383040e 0x5ac3454207879a 0x5644db43cd8d36 0x161619d875687b7) (w 0x17fe055861b0245 0x1162301c3410349 0x22cc19283f908ea 0x18241e7810f0122)))) (q (q (q (w 0x27b4405889f127e 0xd341e3875b134e 0x81c3ae84ab074a 0x14b43aa876105b2) (w 0x1d9c05580770ed2 0x14c43c7420780ee 0x180c32043258f02 0x81e03b8759040e)) (q (w 0x1e3c3c3873708b5 0x11d6059868288b3 0x1d841d2852f07cd 0x1dc3b487630eaa) (w 0x81e03b8759040e 0x20621f3c3f90bb9 0x1d2a30dc33b0682 0x186a318c7cf02d6))) (q (q (w 0x1efa103c2070ffe 0x1ac22a9c8f10aa6 0x1a4346463b8266 0x1c7e1e282068c83) (w 0x182e3aa89070c15 0x1d6c2e181390d61 0x1c7c03b83a50da2 0x6a2e1c2070796)) (q (w 0x1b443ac87610c16 0x81c1e580ab00ee 0x1de03b871f0eb6 0x53c26a834112ed) (w 0x81c03b85c314ae 0x2ac43c859e80ef 0x2ac09d42078166 0x170e54489d68277))))) (q (q (q (q (w 0x182e0de890d0d01 0x157e131890d0abd 0x492090c0ab0241 0x2ac1f641258156) (w 0x48e055812287db 0xe4a093c0ab024d 0x2ac1c843938156 0xe3e055838e8723)) (q (w 0xd721adc0ab06b5 0x2ac1ac435d8156 0xe56055839486b3 0xc0217fc0ab05fd) (w 0x2ac18143018156 0x1a0605588d28607 0x26ca38fc0ab119d 0x2ac48947318156))) (q (q (w 0x1d5e05589c88e6f 0x19ba32fc0ab0cbd 0x2ac408466f8156 0x14ae055852a8fe3) (w 0x27b23fac0ab10d9 0x2ac41a480b8156 0x204605589be901b 0x237240ac0ab1469)) (q (w 0x2ac50248218156 0x6c605581b0906b 0x205a00dc0ab0035 0x2ac14148178156) (w 0x10a605584288507 0x17da40ec0ab1039 0x2ac42a45f78156 0x21560558aa8906f)))) (q (q (q (w 0x17c242dc0ab1529 0x2ac55e45f18156 0x1b2e05586ca90db 0x2b7a439c0ab1561) (w 0x2ac15e48798156 0x10de0558436857b 0x25aa44ec0ab15e5 0x2ac46548a98156)) (q (w 0xd460558350915b 0x1bf22d8c0ab0b61 0x2ac1ab46fd8156 0x20b6055882c86af) (w 0x105a1c5c0ab0715 0x2ac39544178156 0x174605585d08e57 0x249a414c0ab1051))) (q (q (w 0x2ac02648bd8156 0x133605584cc809b 0x2b0245fc0ab15e9 0x2ac50548c38156) (w 0x233e0558afe9197 0x207a469c0ab15c5 0x2ac4a1481f8156 0x23760558a6491ab)) (q (w 0x1692268c0ab09a1 0x2ac4f545a58156 0x2ae055859e91cf 0x1f9a2cfc6fb1019) (w 0x14dc29887df029e 0x23c60b5871e8df7 0x24360a083c71299 0x28c2310c2530c41)))))) (q (q (q (q (q (w 0x22ac13282ff0906 0x159c2b5886110a6 0x9cc09680d90246 0x188439987651346) (w 0xc243c586e3141e 0x24341c2830f0d42 0x1a8403482970fce 0xa5e184878b061e)) (q (w 0x1cce2dc854f0c01 0x112c12a82c3141d 0x112e2fc835a8587 0x157243bc87706b1) (w 0x135c30748ab82d6 0xd72307c297070a 0x265c39e487d90fa 0x265c3a349138efa))) (q (q (w 0x9cc3af47978f2e 0xab420c49278dba 0x29cc489879707ba 0x7e418789cd0036) (w 0xfe400e842f0486 0x22cc27e85010986 0x135c33e83c70676 0x183c14b830900ee)) (q (w 0x183c1f8860f0772 0xfc6146807e852f 0x15ac551885305fd 0xb3c0ca8125099a) (w 0x28fc1cc84670692 0xcf44b384a11362 0x4a40a183b90612 0x140428284a70532)))) (q (q (q (w 0x101c00d83f1070a 0x25321f8c2970956 0x183e14884198772 0x183c1f883850ced) (w 0x1d7c04087cc87e3 0x412040c92711a2 0x227c1c8460f8942 0xc6c2da467d8ace)) (q (w 0x16d63be878f0efe 0x159c430893d0e81 0x1ec435c88d304e6 0xa5c553814f0dae) (w 0x1df61f881290282 0x1e5e090861f10cd 0xa9c50689f10845 0x21ec00f835d06da))) (q (q (w 0x1e5c2b3856911f6 0x5041a684450692 0x219e14b831b0252 0x289415683550db9) (w 0xc2418d834d0b6a 0x15a444f887b06ba 0xc6c43387970ace 0x50414b83f1029e)) (q (w 0x1df43ac45b58252 0xd242da477d87e2 0x28ca2dac34d0efa 0xac4162477d8672) (w 0x16d400e880506c6 0xac41c1801c8563 0xac6184877d0b6a 0x492162c0670d25))))) (q (q (q (q (w 0x278c18045b580d2 0xdee1bd85ce8d27 0x67c41b477d899e 0x12cc180483785b2) (w 0x1eb4194872e8967 0x49433380d5015a 0xbe424e48678246 0xbe6304863d05b6)) (q (w 0xb6a489c0750601 0x229c18043a7874e 0x250e06c8122924f 0x492057c0af0a89) (w 0x2566033803f807e 0x280a4aec17d03a5 0x4cc362496b8906 0x20e041811092db))) (q (q (w 0x14aa4b7c0d5024d 0x2666093897d9056 0x169c21782a712a9 0x22f4295881f0cb6) (w 0x1d343f287df0a66 0x22f41408230917b 0xe141bf879d06da 0x25b43dd812915ca)) (q (w 0x1f94187874d049a 0xdfc3ce8385016a 0x25b43dd812915ca 0x2b5c11f48bd8d8a) (w 0x22f409886a092ab 0x75a45ecb050d8a 0xf2457e496d95ae 0x268e0cf88209343)))) (q (q (q (w 0x1fca1c5c5370715 0x2cc36247f383ca 0x14d437d87e4934f 0x19fe33f82fe8df7) (w 0x19424d9c31b0275 0x36410549b78902 0xc6c1ca420b8406 0x27164cd8394937f)) (q (w 0x16d24e4c82d0bcd 0x1932493c069124e 0x992326c16b0406 0x21da0dac1bb036a) (w 0x27bc17f41bb8406 0xaa443d885306b2 0x249c2b4856b055e 0xbfa43bc069024a))) (q (q (w 0x80c12048a7914e 0x278e05a892693af 0xbfa4a4c2a71291 0xab44f149c99392) (w 0x279e167830293c7 0x199a4f5c203082d 0x27224f6c0eb138a 0x19c09149c985b2)) (q (w 0x1d7c2d8873893e3 0xc6c1c849f99592 0x281618d835c93f7 0x1e5e46187970eb1) (w 0xd62461c4811295 0x1e3a505c377016a 0x17e41ae4a0d8a5e 0x2326464880a9423))))))) (q (q (q (q (w 0x28560a3814b08bd 0x17da512c075024d 0x94c39f4a3381b6 0x28d649a88108e7f) (w 0x10e251fc30b01f1 0x1794406443982ba 0x2a0616782fe94cb 0x50434589110d9d)) (q (w 0x204254ac1290286 0x2ba44624a9790e2 0x173a54ec1d703b2 0x112c4064aa986de) (w 0x9a444e444b855a 0xe64503839c9557 0xae617b82b8940f 0x1d8a51aca3508bd))) (q (q (w 0x1232558c7ab01d6 0x14aa246c1c90a3a 0x80c410451d93b2 0x2ad641581249043) (w 0x2ade341824d0d45 0x2c0a519cac71465 0x80c4368abd90c6 0x2b1e43181269583)) (q (w 0x1eb2564cb0301b2 0xf7c19e866312e2 0x1eec38389770fce 0xf7e45e830b0702) (w 0x11a2331c32706b9 0xd443ce49719502 0x1e72448c8bd1122 0x274c3d649779206)))) (q (q (q (w 0x199a567c0d501d6 0x30c4bb466792fa 0x269c0904977815a 0x25f64be812295bf) (w 0x1e72543c407150d 0x14ac061882b10ce 0x219e03a88bd11e6 0xa04571c1411341)) (q (w 0x11b416e845c95d3 0x58c0b4852510ae 0x99c0ec826904de 0x218449f887104ca) (w 0x36409185670ad6 0x1f1c3bb8ae90dc6 0x1eec0cf8075117a 0x1d3400d88670df6))) (q (w 0x1f7c14b87e495db 0x1eb2579c52f0a5a 0xe941dd80d90bfe 0x1f9c5748aed0dc6) (w 0x219c37d87bb15e6 0x6c03a874d117a 0xbff 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663563120083932143648),(1,14794586003383372562438),(4,1080962878159519856),(6,111829881506892948957519927),(7,9298244509318241558704),(8,1053941280395296874),(13,46),(14,1753174),(15,12618090910408166268950),(17,9335151511563211866289),(18,118211594018951),(22,1053963273782370510),(23,25577393810342749760629553623197782305482322657297),(24,82209649174619921452245006),(28,3367548648892260790728930442054176270729756678),(31,1771099123350495215630),(33,126033247002113479417102347),(35,126039482375448200147861563),(37,129207784038539),(38,4722911480553876947000),(41,1094504467595583665),(43,1450038),(47,76472675437228434505547921),(48,66497856829283426775498896),(50,9335065931620453425306),(59,1094496220117393614),(63,136904298660000),(64,579425457376132966859451785230),(65,66497856851801424912351377),(68,138555110064257),(71,282270278373146871828672757766),(73,8855491120847081283680),(74,126033542186047456325828627),(80,133605830647955),(83,94909310618605151255388186),(85,1288072927291637782),(87,123615100178949695544049670),(88,1139544312562671841),(98,118477903405421912725274630),(100,1753239),(101,12416606359),(104,9298280541963685781730),(110,1058470171944501387),(111,139104530211004),(118,1012721393541574235948188811274),(119,129207784661199),(123,14631010459),(124,1094503367077224654),(130,1062978719844090062),(131,8966153571446894026958),(132,66496823744058005491155082),(134,134702188298408),(135,12987052816778924777545),(141,1139547611231690940),(142,75264635376620353927921863),(143,11585037196439035723823),(144,157232310468630),(145,157232310468622),(146,157232310435854),(147,157231907782670),(157,576511335945879578),(166,91819019944070),(167,16980582641),(168,1094502817254269082),(169,124804368777350),(171,14905419600110310195234),(175,194621209362531),(179,7627107077052457967525339045756980),(183,34760233285634986286137366),(184,10847144907794660253702),(185,1585337444088905816),(187,11275657350),(191,13355924648406880313355),(197,9150666051479267893455),(198,10134634635),(208,2170465435547780508135207559380998),(209,1612413468148555814),(210,1121529914053157080),(211,9187577555674530676905),(212,10994736881380184383498),(213,492747810991224017340240771176099479879714),(214,15906463915),(216,7708172398800220013494626989596701),(217,103365905481785),(218,1414190210337841178),(221,284752808613771781502900035606),(222,114852565094406981922807837),(223,1139543212648317117),(224,1094503917571096749),(226,9298240006267967250602),(227,86447494243329625943932975),(243,12765709907790410670109),(247,132506990739601),(251,131953543487632),(259,23878351220449002249256985),(260,11289920813158069854226),(261,34759827313132582266470429),(262,12081062034),(263,16241819827),(264,16241811602),(274,1139544862251368668),(280,16980320444),(293,139103321948320),(300,139104530170044),(321,12765561280206010277917),(322,136355146301483),(331,136905372737650),(337,12027736546106740891654),(338,1805998431257821250),(341,9335137992516986151118),(344,136905372737697),(345,1094495670428213395),(346,12027664488512367419398),(347,12027736546106405347334),(348,307042983687451524422865059874),(350,4722848401019082522671),(353,16712081577),(354,963849490866233359),(355,8486466158039661658246),(358,9150679567226556440774),(360,3383424),(365,1585337444088905760),(367,1139544312495554785),(368,12175256455500821782538),(369,12175328513094859710474),(370,12175328519691929477130),(380,124524082295749764014538784),(382,1504261105521385542),(383,183623744045070),(384,183623744012302),(385,1504245711217672206),(393,1121528813870358744),(400,116009685147786),(401,1522266157846519826),(402,1135030265225158734),(403,1522279352254488594),(409,98416425255046),(420,1753111),(423,2150183023526277184971203076702218),(424,38689205310399632579715104),(426,1558314196654506013),(427,576493741612023834),(428,1540279456911474710),(429,1540279456911376406),(430,1540278906820018198),(435,1117024662808698958),(442,136345952133174),(445,123314123386405014953541657),(452,1950089428668301334),(453,4169401059855831400473),(455,1558296054712647754),(456,1558296054712647706),(457,1558296054712582170),(458,1558295504352788506),(461,14698496154),(467,12987084341976249245728),(471,1094503917571096746),(474,927808049665204302),(486,1035907082286850064),(487,12765628834750780792858),(488,126450682748951),(489,139102919295157),(490,4722803382613182726166),(491,9335147006313780191410),(492,2066283055127843782678),(493,9298244509318174343337),(494,1504258906229694478),(495,616567288431679163471106285682),(496,1634924316238209074),(499,129206173384803),(500,1414180314800414770),(501,1117024664687747178),(502,1585337444088872992),(503,113253321924623),(504,136905372737755),(510,194620672491619),(511,194621209395299),(512,1288077325875019802),(514,15705358563),(515,16242229475),(516,16242262243),(522,13429788193594314154028),(523,2066283061724913541134),(524,136904298946720),(532,68727060914280),(539,21270183481367067735327128900281384994),(540,9335174029561348718773),(541,10551947481162623344672),(542,309521583996843522003848036386),(543,981843547941068854),(544,1139544311153000629),(545,891425031574052344718489354278),(549,4722830402015615115286),(551,9150670557827942449320),(554,118211392749703),(556,896344759624742151614636867626),(562,1139544312092827855),(565,9335174031209676865697),(570,79168528375824),(572,1504255607157899278),(573,1292565532004139034),(575,13429788193594314162220),(580,57491443542417847953778846112267059206),(582,130307833176253),(588,9187559536327816569039),(593,8892398123648451748008),(594,15906717873),(599,1080930438539059255),(601,12323470003356264161294),(603,1044962122311327951),(605,136905506840755),(606,1121528813870096557),(610,1094503367412768974),(614,1734183115005916004366),(615,15089733922307694616582),(616,188030850195478),(617,1950106471098482714),(626,1558296054712582203),(627,139102986404021),(628,1139547061408850093),(630,1117024663614005338),(633,1117015866715676750),(634,16309305559),(637,702640709861343247),(647,136905372786909),(648,14942159963120948363279),(649,133605831098514),(654,576490992228941846),(660,9150593965844059193473),(661,3539072),(668,14351864145614343323654),(669,2941243),(670,14499438098204019736582),(671,14647012050793696149510),(672,14315123789751604543522),(673,14942159955973048975366),(674,15089733908562725388294),(675,15089887040847405711394),(676,128646484713515),(677,3449143),(678,9150639026026702135339),(679,3514655),(680,3547451),(681,138554573062273),(682,1117015867252219962),(683,3481873),(684,98968060395688),(685,14647165183078376472610),(686,16624574905800796888285198),(687,309521584070553912365539541018),(688,3449113),(689,3416349),(690,3383583),(694,14020088508102268911676),(695,1117015867520983130),(696,14794739135668052885538),(697,3187043),(698,3187015),(699,139104932561053),(700,1787984032748339266),(701,990912324880752787),(704,1657395039200321581),(706,16309264562),(707,1117024664419311718),(708,712727),(711,4722830383870988599310),(713,3547439),(716,623994324019996167825358405792),(718,932356186828890247),(719,576510782230208526),(720,1396163716999209010),(722,576527280341049392),(723,3547447),(725,297135834677144667480610062360),(728,4722830383871055749134),(729,32340979549720044529565710),(730,1288072926284922897),(733,98967590600758),(737,9335174031206992150696),(738,12416606354),(739,2028466291749516060052333485178886),(740,1824012829767303234),(741,1008905284121591904),(742,1035926881885814886),(743,1837523628649414722),(744,66526963761184),(747,32040223919924972450545674),(750,129207784521866),(752,1121530463943221479),(753,1139543212648267957),(754,3514703),(756,113260167282721),(758,57495520299320238845096499909224529946),(760,576493741612089370),(761,3514715),(762,1288082823433101326),(763,1288059731944095769),(764,3514711),(765,1080987620392763598),(766,13872496542762679066649),(767,1089933789167738939),(768,1288072926284955665),(769,1121529914053157085),(771,810742502202245148),(773,37783396492986988307562525),(774,1540279456911474743),(775,8892389117548708970702),(776,1040450275608510671),(777,12765628834750780792861),(778,1116991675178483832),(781,126458670014670),(782,1094498968963571890),(783,1288079525166710806),(784,16711876789),(788,70375254491168),(790,2973999),(792,1080990361922691111),(793,2974031),(796,1693423836756484184),(797,6510034977),(799,4125806661722910743014263376384913609589063714),(800,79170139275279),(801,11585037213481465954351),(802,563003285842886688),(803,136355549028477),(804,65894057876144377401966614),(805,1139543212648317098),(806,2353044271366085089298874074783786),(807,287236849716500806075570118703),(808,139104060448956),(810,16309305561),(812,91276150149420264703877134),(813,576509136654090295),(815,576491542320398358),(816,355822855616938001),(817,846853145309220564801958363154),(818,1558296054712647739),(819,576510784042172430),(820,133606435250393),(821,136905574211810),(823,4722911466257004249113),(824,1288077325875019790),(826,12765709902292852490266),(827,1121528813870317752),(828,1080987620124246173),(829,262466865186225991416331493382),(830,1292583676697788442),(831,190770569625614),(832,70370891841550),(836,139102986346675),(841,12323397936960294281230),(853,80273610948632),(859,119861129461783),(869,68727060914224),(870,120960977551507),(884,103915124400182),(885,9298253519816232853706),(887,80273610948662),(889,98967590600762),(890,15033565217),(892,113256207859745),(893,133049564938337),(894,576514084724908064),(897,1094498968963571858),(898,119853277724705),(899,1139547611030405336),(901,12507189738243388162054),(903,127008761233542),(905,139102919475354),(907,29922832695026112912244742),(909,1135006073687965820),(910,12987016787981905813536),(911,1771099121151471960078),(913,127008761233447),(914,6107349019),(915,139104932790456),(916,136904768725208),(917,4722884429816101527578),(918,1053965464549842987),(919,986406529988247702),(920,2066283061724913516558),(921,1418677315478700049),(922,309517351981630540618521722909),(923,563016481593032760),(927,136905507012789),(939,1288061931168702486),(958,16617317561419301641935026824428068870),(969,34760233245086644238106650),(971,1288149350664634390),(973,1080981565830078553),(1013,1094495120471548102),(1014,1080987065535692849),(1015,1058459725174284427),(1016,576527280542253112),(1017,1360149213027319825),(1018,3440768),(1019,1053910490579599466),(1020,2941231),(1021,2068998919981883390543564107759622),(1022,576514084792107040),(1023,133606435250397),(1024,123151745507355),(1025,1094503917638443206),(1026,118761685926023),(1027,126458467762203),(1028,123709756727456),(1029,3408000),(1030,3506304),(1031,139104530301153),(1032,3473536),(1033,85768417001505),(1034,1012735900356279738309762277394),(1035,70375254458400),(1036,1035946675981140174),(1037,3481959),(1038,4722884455657577693222),(1039,576527279736946744),(1040,4722884429266077171738),(1041,136354475982937),(1042,1058466873409683663),(1043,1117024664487215302),(1044,1771099123350495248398),(1045,3547423),(1046,238046415110158),(1047,11142297321521979711530),(1048,108203104088588605979025455),(1049,963883576465236046),(1050,70370891874326),(1051,32342123337929554938683406),(1052,139104463233197),(1053,481935193209544721),(1054,9150670557278186635437),(1055,1040455773166624934),(1056,11142315338119512449038),(1057,14351864157160289263626),(1058,38689205292378636128141344),(1059,1612398074918617126),(1060,7490080713748104462364),(1061,9335043381186522202252),(1062,1013430877135569050),(1063,1139547611231568050),(1064,3514721),(1065,3481935),(1066,10552519480646496944142),(1067,2028404386284037923462673126735878),(1068,1058469622188753103),(1069,563016481593065532),(1070,2892123),(1071,2842939),(1072,3416379),(1073,2580767),(1074,707150362641645626),(1076,138555109933185),(1077,139103322177696),(1078,1288061932712206361),(1079,1139534415481012378),(1080,3481903),(1081,4746623636261940145002764738756622),(1082,1085492316847087784),(1083,2028466292051895102398488482332689),(1084,563012083009732650),(1085,3449175),(1086,1292580927314640918),(1087,1040455773166624902),(1088,1292563883072307222),(1089,1292563332980850710),(1090,139103456174248),(1091,1117015867252219958),(1092,123155772473377),(1093,3416445),(1094,1747451636102004802),(1095,1139547611231617208),(1096,73144734966631624723882043),(1097,1139544862251368629),(1098,18136064257745605194104854),(1099,1139547611231699122),(1100,1094504467595583658),(1101,139104060407965),(1102,2213875024314650247182),(1103,3416411),(1104,2842967),(1105,36572035410388215885144078),(1106,1135030809477906510),(1107,157785220792334),(1108,563003285909995552),(1109,31131869222130632009891854),(1110,576487143736950822),(1111,136355549806721),(1112,136354475286582),(1113,16309305565),(1114,1400645875545718798),(1115,138554572283928),(1116,2089335797133173826439968242941962),(1117,1139547611030438108),(1118,16241279009),(1119,8043483048051938164750),(1120,990912328639307915),(1121,139104396075196),(1122,1080943079298834479),(1123,111829918476942290041921591),(1124,576524531696025650),(1125,10552519474048621871126),(1126,1117019166458519654),(1127,1288061930967343126),(1128,126454307012635),(1129,10551929455767185498137),(1130,7600761190282103619606),(1131,9298280541963685331113),(1132,11437499272096421175334),(1133,129206173802669),(1134,10552519508133482332182),(1135,94905289007684416478355482),(1136,16644513965),(1137,3449203),(1138,94909975115782900746747951),(1139,576510784042172438),(1140,132502963200105),(1141,1035947767102824487),(1142,11179190810219624415279),(1143,16926990841658739207225358),(1144,31131869213123432084062222),(1145,576504186167099414),(1146,9187577554025263235241),(1147,282281160218219465731658104847),(1148,16309305522),(1149,3416435),(1150,11142315338119445266446),(1151,1008872843427389495),(1152,1080992560945946667),(1153,127008023109782),(1154,14361772055),(1155,113253590360079),(1156,11585073224686030372890),(1157,133606435250354),(1158,16711950493),(1159,1058466322848465038),(1160,10551893426970166534161),(1161,183623744012335),(1162,1044962121573064870),(1163,1288082823701569558),(1164,927808048926761015),(1165,139104597278781),(1166,139102985822269),(1167,13060772240176380764199),(1168,1139544862318485724),(1169,10469425179),(1170,1121530462130905249),(1171,355822855616905233),(1172,13651108582383788974135),(1173,139102919475402),(1174,10469777441),(1175,1035951066040360999),(1176,1121529914053189863),(1177,11585118260682304167978),(1178,3481963),(1179,1139543212648358057),(1180,139104932864160),(1181,139104060407989),(1182,11585073225236054728730),(1183,3416427),(1184,123154966257689),(1185,1288061931168702478),(1186,136354072559643),(1187,139104597270716),(1188,1044962122310148135),(1189,16980476092),(1190,136904298954912),(1191,1058466323049865370),(1192,136345952133178),(1193,139104932823228),(1194,51509613241051774149857492653679403030),(1195,1135030261869674529),(1196,1771099123350495215633),(1197,1094495120404332698),(1198,11142090152090762821673),(1199,3449191),(1200,1040449725315760270),(1201,79168729899023),(1202,121510464995478),(1203,113259361722383),(1204,968389382498336903),(1205,9187564045425672847533),(1206,50180385245266858240042181398203031566),(1207,157240564826126),(1208,12323488019954065334286),(1209,1612416766616059942),(1210,3892764695),(1211,8929264576996449902615),(1212,113260167282715),(1213,131951865233435),(1214,70370891874318),(1215,136905573728361),(1216,1085496717980573866),(1217,16980476121),(1218,1080949679992872993),(1219,127558852591655),(1220,475159),(1221,1094495120471548054),(1222,127000640020519),(1223,133605831172250),(1224,1139544861244612796),(1225,136905573990569),(1226,9664118799),(1227,3209985700644520198158),(1228,70370489188366),(1229,2842911),(1230,1657386792527921249),(1231,120406858768467),(1232,1139534413400637597),(1233,4722848400468722704410),(1234,139104597401773),(1235,133048557821975),(1236,12685041810),(1237,1099011915513651410),(1238,1292566082363932698),(1239,1121520016703504534),(1240,1053963273782313166),(1241,4722884447410435317786),(1242,1139547611231781084),(1243,1139543212648308924),(1244,134705946779855),(1245,132506990739625),(1246,1094503917571063974),(1247,12765664862997775466522),(1248,101166680875153),(1249,8966176093294126874830),(1250,1292583126337929242),(1251,1094503917638443174),(1252,3948013102772791754766),(1253,968389932187476106),(1254,10470162465),(1255,1040449725517127830),(1256,13208386729564038815782),(1257,129207314800794),(1258,1117012560865607769),(1259,11437499272096353927190),(1260,1950088878576943126),(1261,224308023312483),(1262,1053908840372183095),(1263,1139547611231781052),(1264,123709823844509),(1265,3800421135784605851665),(1266,1139543212648317100),(1267,1504313881274138638),(1268,1035891143395270710),(1269,34758794281953104350093326),(1270,3357676757270472687630),(1271,2028466291749516073564784185065478),(1272,1288055334098911249),(1273,1117021357562339383),(1274,8117414155484147122321),(1275,138553095847963),(1276,91282533493029285021474830),(1277,12765664863547799822362),(1278,120410080518298),(1279,1139547611231649980),(1280,103365435777184),(1281,1121528814205984944),(1282,12618090910408099020822),(1283,990912328638890130),(1284,1896078671618916402),(1285,1540297598853333017),(1286,1135020364452995150),(1287,136905372663977),(1288,1932092074401251350),(1289,129207314882767),(1290,199018785882147),(1291,132506990739641),(1292,968389382498762887),(1293,1139544862318485692),(1294,10470252679),(1295,131951865233441),(1296,1121528264047395027),(1297,1094504467595583690),(1298,1288072927291588630),(1299,139104530219223),(1300,136904701575337),(1301,136903694901432),(1302,127006881923177),(1303,981902380337029319),(1304,129758143275051),(1305,4612095891077146583065),(1306,576519582752784426),(1307,9150666051479267508390),(1308,1008892084880678937),(1309,1135035757279698987),(1310,136905506963666),(1311,8966171585845470650513),(1312,129758144512172),(1313,1058466873409249419),(1314,1116971878398484496),(1315,139104396075225),(1316,132506990731433),(1317,120410617389210),(1318,13355929156955920621615),(1319,1094495670428688586),(1320,76171182140359338062487722),(1321,1103508916796055759),(1322,1085470876638642321),(1323,1139547611231772903),(1324,127008761233547),(1325,1040450275608019079),(1326,9150675058121249792105),(1327,1040450275608486038),(1328,123709823836320),(1329,118761684885527),(1330,2744448),(1331,120960977158219),(1332,136345415245882),(1333,1630414672786972714),(1334,8671005660219421343883),(1335,1062225701984066208323351543830),(1336,127558852821160),(1337,132506251026447),(1338,16712007864),(1339,120960977674442),(1340,1135039612953878697),(1341,132503232192566),(1342,85765866831899),(1343,13355924648408021327914),(1344,183632065585166),(1345,1013430323420307610),(1346,13651113095330339184727),(1347,9335169527061703123174),(1348,124806650757288),(1349,12618090910408166268953),(1350,1094495120471548039),(1351,103367622207080622914215958),(1352,136905574031544),(1353,1630433370859986986),(1354,10552551008594010005558),(1355,2482304),(1356,16711999657),(1357,11437499272096421175318),(1358,91282754871981364071415822),(1359,98967590600728),(1360,927840490828922958),(1361,1035941169227751463),(1362,1094495120403939478),(1363,119857236893723),(1364,123314123386405015691821122),(1365,6973134995331714564110),(1366,3039519),(1367,1053928081825685531),(1368,131956025983003),(1369,119850659979291),(1370,238046415077390),(1371,1116971876250738704),(1372,1396163716999208998),(1373,119857236885531),(1374,1292601816491900957),(1375,11437247068317056942099),(1376,4612203964823819755545),(1377,1819518574713471015),(1378,1008919572671488015),(1379,173174826385422),(1380,4611951758295139794958),(1381,109412398870107956040917039),(1382,12765583798204147130397),(1383,8929282591394959417371),(1384,117654254460986),(1385,108203325476538538166509615),(1386,9150512881256066572303),(1387,247607957310063223079140941863),(1388,1914089222441812010),(1389,14351864159359312551942),(1390,1121530463808970936),(1391,10552627543947541217306),(1392,76473413586250298073514128),(1393,139103321948317),(1394,123709554950301),(1395,1121529914053156953),(1396,16980385949),(1397,136353803870266),(1399,123709756252314),(1400,119856431841313),(1401,1089994813539852402),(1403,1134992876326101017),(1404,15052930516600733884422),(1405,8264992619920727711840),(1406,1139534415548350624),(1408,11585361491348481859613),(1412,698140964632444952),(1413,11437526291494759424041),(1414,767614100285683728870908674075),(1415,139104530129074),(1416,203417369329699),(1417,8486466158036507517062),(1418,59822521789457141373682874577469112358),(1420,8929282597998270988423),(1423,9187573055373639950551),(1424,133605764030614),(1428,990912328639299723),(1429,1094501717541314767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209542 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14cc3f283850bf5 0x21aa433c2fb0fbe 0x12042928983051a 0x153c40683c510ce) (w 0x2ba437180d90246 0x1f6400d8075117a 0x269c47945ff8bfe 0x17fc3dd86fb10cf)) (q (w 0x17fe00d874d117a 0x1d3445e853110cd 0x2bb62ff87e70036 0x2bb43dd8af310cd) (w 0x1d3445e85ff0fce 0x2a0c3d645ff8036 0x22f456f80d501d6 0x2b7e43686c490cf))) (q (q (w 0x14ac415874d0eca 0x1b8c0a0886695db 0x1d34295882b15da 0xc243c548678eca) (w 0x24944a94aed8bfe 0xe141e284e110d6 0x2bb43ef85330fca 0x1d944338af30fce)) (q (w 0xa0456f86e290cf 0x18a41d289530e9a 0x1bec295882b117a 0x22441df87ac924b) (w 0xb2415a4891874a 0x17540b5841d0ba2 0x240c2a287d114ba 0x30c091879d00da)))) (q (q (q (w 0x36405680b9017e 0x22f43888777122e 0x257c295882b0f16 0x1b1215ac7e50fea) (w 0xa0429184c90bfa 0x24943f282b50dc6 0x17fc3a687e71122 0x1f7c168865d0eca)) (q (w 0x219c3dd86fb0036 0x1d342fa86c4856b 0x174637d852b1056 0xe6c0cf846f14d5) (w 0x3ac56787ad0fb2 0x10a41ff45d581aa 0x297430b816b0836 0x1e7428887d107be))) (q (q (w 0x20d420080b912ee 0x174403386a10baa 0x20ac49f895f056a 0x1f7c295880b0fea) (w 0x1d3445e87110eee 0x1d942ff878b0036 0xad643387bb0df6 0x6c033830d0d41)) (q (w 0xad43b285ff0f16 0x22f44d38680856b 0x219c3dd86fb056a 0xb9c06e42b58e9a) (w 0xf7e04c857a81bb 0x11e2214c0b311cd 0x19e4188457b80ea 0x174603388288623))))) (q (q (q (q (w 0x13fa041c0850105 0x1d4181408589c2 0x17d6033871e8bab 0x17f63da81330d7d) (w 0x21ec3fe899f06b1 0x4fc4a645ff8fea 0xab450246a1878e 0x1b8e1c287068d8b)) (q (w 0x28aa37dc79b0f71 0xe1439347118672 0x1d3605a81248e4f 0x1d6a3b2c8531501) (w 0x1536142854d0a6a 0x13ce279814f0649 0x19da3bbc3a906a1 0x2c4a3c5cadd0686))) (q (q (w 0x1354011479b800a 0x1eb655e87568f3b 0x1a9c36a80670e99 0x14cc30a46858d0a) (w 0x28343c446d58012 0x1854296871a8e9b 0x1a164a186848c2b 0xb160338a450589)) (q (w 0x1a1609286851209 0x1eee34b85350d45 0x1e322e8c0d90ba1 0x13844a347d18a5a) (w 0x1f7e19487128fb3 0x130a3f3c34307ed 0x12fa414c4db065a 0x4ac469486789aa)))) (q (q (q (w 0x22f629b82da9123 0x2ca2469c8c11361 0xec439a48c19182 0xbe629b82f88e6b) (w 0x1692482c13113c5 0x4dc01745a58a66 0x136299804c805f 0xe2a307c3090c1d)) (q (w 0x3643b3438b8266 0x245e4bd85330dca 0x249635185330d3d 0x1b943d781e70fb5) (w 0x14b43d841e78fd2 0x14b435147b18f5e 0x9ec22049478d4a 0x1d9c29687688883))) (q (q (w 0x19fe33f839292a7 0x1e463c883dd0f4d 0x25de37285330dc1 0x1d9a4cfcaa71565) (w 0xfa24d3c7630a66 0x1b821f4c0eb158e 0x130a4f1c6e70a5e 0x135c08e4a058196)) (q (w 0x24b451c86ba823b 0xe444cd8122941b 0x266e05986b48723 0x28e635c80b30e81) (w 0x1ef412680b30cbd 0x1140884a458d76 0x1d0a022c0fb01ee 0x9343f840f7948a)))))) (q (q (q (q (q (w 0x1dfc075875481f7 0x2a9c4d688548223 0x215455d8122948b 0x29ae05984cc94bb) (w 0x20d2540c0db0d9d 0x2ace3a186bb0166 0x23a55ec11505fd 0xeac3144ac7842a)) (q (w 0x2b3e07583568757 0x26d64ff81c91369 0x1ad2319c63305fd 0x1dfc39e87550852) (w 0x2bb6532847895bf 0x1e22579c3a90f1d 0xc641aa4af580ea 0x116022810a86ab))) (q (q (w 0x19aa579caf30efd 0x54c26344d989b2 0xd941ce83330132 0x293c198880505da) (w 0xdfc187831082a7 0x26c10843118616 0x2bfe19d86108667 0x182a581c3830c21)) (q (w 0xc2430d460b8406 0x1a2c41d8748960b 0x22841ae483b8d9e 0xbfa583c31b0506) (w 0x3ac3684b1385b2 0x2a9c55d40db81b6 0x1a7409686de9577 0xc6c33e8120962f)))) (q (q (q (w 0x264e26a89928cfb 0x231a58dc19f06ad 0x23ec430893d123a 0x1c963928740918f) (w 0x278a48ec1e50fc1 0x115c0064b1d8562 0x227c47d8267072a 0x1e5c18d856710c2)) (q (w 0x80c36f86d71576 0x93436744578da2 0x2f455f4b238d4e 0x6140be841a817b) (w 0x264c11485c2830b 0x282114c9ff111e 0xf2c12c488f8806 0x21d653c88749327))) (q (q (w 0x205a4f4c9e90e91 0x67c4174abf86e2 0x2c9e2f28302964b 0x8a2594c3310049) (w 0x13545484229936a 0xc6c0758394936b 0x1f1c54287949523 0x1e56208840b0f4a)) (q (w 0x29ba3e3c0670d3d 0x1b1a537c80d102e 0x1e7c3f287af1516 0xd662fc83588f3f) (w 0x1f9629a85310fed 0x119a542cabd0725 0x20bc47b4a5194a2 0x57a47bc19f1082))))) (q (q (q (q (w 0x55c2b985110b1e 0x23dc0ef81e30a82 0x6ea47bc19f1596 0xe040d241bb8636) (w 0x21fc01384549517 0xd045954455907e 0x2814280487f80ee 0x2af619584d706ca)) (q (w 0x140a1c7c85d071d 0x4741b1485d940a 0x26c1b5411d8702 0x281625f84c30842) (w 0x81a394c72907ed 0x2cc4ac4b2b849a 0x17dc1268880965b 0x4b44f848818166))) (q (q (w 0x21c44b685d0965f 0x2aa4b6c9430ad6 0xdec40b4b318166 0xe9e4068851074e) (w 0x2cce1d28a6708f1 0x39441a808d0729 0x8fa046c80d0be6 0x2bc1bd4b35849a)) (q (w 0xfdc57f8314815f 0xef41fb437b86fe 0x2cde075812695ff 0x124c23f85790c6d) (w 0x274445682cb0372 0x28d417b88111036 0x9cc35842cb87f6 0xf1c353447f90b6)))) (q (q (q (w 0x124e1d2851704e6 0x1ad435389110d05 0xc244f081290286 0x20ac336849307ee) (w 0x14b41bf852b05a2 0x124e35886c70d92 0x15e6184832b1031 0xdfc24984cb056a)) (q (w 0xfda249c6c70d92 0x124c1bf885b8562 0x167a249c3090c36 0x1a0c18486b500d2) (w 0x1b1c364852d061e 0x2784353459f8252 0x167e1bf83f30b3e 0x1a9a17eca6505f9))) (q (q (w 0x29841d283c708fe 0x1b2415a86c70b3e 0x11fc189885a88ff 0x1aaa189c37f0926) (w 0xd9440288c107be 0xc4c35c83b90652 0xbf435c431386fe 0x14b435a86c1098a)) (q (w 0xbf420184f485fb 0xcac3638363054e 0x124c1848313034a 0x21fa0d2c37f0d92) (w 0x26c10642fd8776 0x2c3c195868906ca 0x201458442fd85fa 0xca43ef88c106ca))))))) (q (q (q (q (q (q (w 0xc4e0d2837f0776 0x1b04240828d0ca1 0x278406d80691392 0xc2435a886b0252) (w 0xf1418786830d72 0x36e1bf81a50626 0x19920d2c3c50451 0xd5435c4229874a)) (q (w 0xd561dc80768627 0xf7e03486930b69 0x227c1b187eb0625 0x18043308567054e) (w 0x1a9c364868301b2 0x278423581290286 0x1ac41bf835507ee 0xdfc2fd43138d6a))) (q (q (w 0x384395446b81b6 0x1ae4364852f04e6 0xc441dc83c50d4e 0xc4c15a846b062a) (w 0x36c36186b10d5e 0x14bc13985f08627 0x2c7c36482b50406 0x36435786c30dc6)) (q (w 0xc4c24c89e10d4e 0x11ae358837f01b6 0x15a4121854b1535 0xcac3cb8711056a) (w 0x297c30880ad0652 0xfdc4f0812908d6 0x36c1bf83130932 0x1ae2189c6b10d5e)))) (q (q (q (w 0x2b4194812911ce 0xc2c52f861106f6 0x1b0c29986b106fe 0xdee18986c701b6) (w 0xf1435c860b0d91 0x50c35383f70772 0x36c1bf83150cf2 0xc4c36386b10d5e)) (q (w 0x1a0a235c37b056a 0x1794094814307be 0x14ac40683f71056 0xdec35a846b06aa) (w 0x36c361853306fe 0x2c821aac3130d8e 0x5043538757015a 0x14ac41586b10252))) (q (q (w 0x1b0c18986c70a66 0x2c04353437b81b6 0x1ae41e385850d92 0xdec1fb83b910d6) (w 0x1ac41bf852b0aa2 0x1b0c18986c70a66 0x182c353437b81b6 0xee41e386c90d72)) (q (w 0x1b1c35886af10d6 0xfdc1bd82b50626 0x79400d437b86fe 0x127c1bd81430d06) (w 0x1afc21882d10c7a 0x36c361853306aa 0xad206dc3130d8e 0xf0c4254313937a))))) (q (q (q (q (w 0xdee0cf843686ab 0xbb402a8195086d 0x1acc35e837b0d82 0x28243fa40558d52) (w 0x1b0402a804b07f2 0xd54364853106f6 0x1cbc15a83190406 0x17407980c7154a)) (q (w 0x1acc35480050016 0x1ac435686af0d7a 0xfe44e585dc8097 0x274c5258319096a) (w 0xad435786b10406 0x14c43fa88e30096 0x279c1cc40558d92 0x2b41b583c1054e))) (q (q (w 0x2c6435a80751332 0x12d2012c6ad004a 0x9418c839707ce 0x15406a80f10d56) (w 0x20343fa85e511c6 0x1ac435782b50406 0x9636485310096 0x9044cc825f0b1d)) (q (w 0xdac35a80ad00ea 0x5ac20f82a7121e 0x1c0c1fc84030d7e 0x1ac435780071652) (w 0x206c29585a70662 0xf0415940559022 0x1b2429880550d56 0x9602586ad004a)))) (q (q (q (w 0x117c16783c1149d 0x80c15a861d07f2 0x20441bd893503f2 0x80447b4055833e) (w 0x164c49a820303f6 0x176295881106f6 0x1014230889b0049 0x3c61e082b30e06)) (q (w 0x94298837b0d81 0x1af435986a90d92 0xbb635886ad0d5e 0x1b0c03a853715d9) (w 0x1b04173864b0d6a 0x11b40d684c90c9e 0xf0c14085250a46 0xad4203820305da))) (q (q (w 0x1ac435782cf01e2 0x1e4a078c6ad0d7e 0x1774360819f07f6 0x35415a84070406) (w 0xe641cf8a4f0632 0x6b635f86b10d5a 0x80c1aac61d0569 0x94176840503f2)) (q (w 0x1abc07881ad0786 0x1b02078c04b0d62 0x1b24012853100aa 0x1abc35e86b30d52) (w 0xad2012c6b10d5a 0xe7c52780d51042 0x204449a845d059e 0x1b1c0a786c280ab)))))) (q (q (q (q (q (w 0x1520d6c5350a6e 0x19a40a94055833e 0xb3c2bd86b482a7 0x12c41fc85dd01de) (w 0x20343fa85e511c6 0x54c15a82030d5a 0x13240d680550d82 0xa04292852308da)) (q (w 0x12c07880250786 0x1ab43588a0d0dea 0x9609486af0d76 0x12e29881ad0d91) (w 0xad202ac21b0a81 0x1a439e4047808e 0x14dc3a140f18d16 0x12c35d41538e96))) (q (q (w 0x1a8c09a87bc8097 0xbb64ac8696835b 0x1eba1f3c53507d9 0xd7418d86b906ee) (w 0x67c2e8446b86b6 0x1b3c34587490e72 0x3644b1447f8036 0x1a0427d88350d02)) (q (w 0x240429b872c8927 0x126600d854d029e 0x231c13482590569 0x218400e80eb04c6) (w 0x1834277828484b3 0x281c15a831913fe 0x9dc1fe80fd0962 0x150c2df8619010e)))) (q (q (q (w 0x55c2b885470992 0x141c134821b1322 0x15a443d856711f6 0x1b7a043c7c3028e) (w 0x35406c884d0282 0x9643d4808704c6 0x215c2b38861003a 0x15240cf87c3032e)) (q (w 0x21e24c801b033a 0xa140d2c3850349 0x15a42a58ab913ba 0x80c12f82b5024e) (w 0x12640cf801d0186 0x96600d816900e2 0x4a436f80650f51 0x49406a80d901d6))) (q (q (w 0x9641204065824e 0x5a403285690a96 0x67c00e80c300e2 0x21a12cc4990036) (w 0x67c24c87730776 0x40414140878036 0x16fc18e809504ee 0x86c0ab85710a86)) (q (w 0x21c3d480eb04c6 0x215c12085a102d6 0x6740cb81470a0e 0x6c0cf87730f86) (w 0x159c44f8861069a 0x1b02043c5690a96 0x21c0b18ab90492 0x6c0cf85690a96))))) (q (q (q (q (w 0x1e1c185869c810f 0x220204ac07500ce 0x40606c824d12aa 0x18fc24c811b0569) (w 0x23ec0b584eb1476 0x159c430826304d2 0x150456d81d1024e 0x5a40a3819702c6)) (q (w 0x67c3b987c315ae 0xa5a08dc01b0a92 0x142c3db89010962 0x98c08d85310a5e) (w 0x49c2b3886111f6 0x150430c8adb07fa 0x7440cb81470a8e 0x2b5c0b5816902c6))) (q (q (w 0x15240cf87730f86 0x14dc3f2411b8036 0x225405b801c8507 0x1b7c0708273160a) (w 0x1f340b5894d078e 0x10243d480d10d82 0x1fdc25582030832 0x13ac0a782970562)) (q (w 0x1f5c14187b70e92 0x13be1e28a60863b 0xaae18482ab10d5 0x2cc2b4854b0201) (w 0x1d240a086df10da 0xa0c3db87730f86 0x96404381268203 0x1edc3a4809501d6)))) (q (q (q (w 0x1ea405b801d0506 0x40427782ab003a 0x1b0414187b70e92 0xc74142852d1476) (w 0x46a043c7d70ec2 0xb7c15a4101848a 0x12443b087490406 0x1edc043852f0fba)) (q (w 0x40411e411b8506 0x15a42a5811b0482 0x1d2404a80b300ca 0xfac29787dd0ec2) (w 0xa0c3db80870922 0x14c451d40658d82 0x1940cf84990eb6 0x28cc18d801c810f))) (q (q (w 0xf1c368850f160a 0x10644a682970eb2 0x28ec4a9852f0ec6 0x67c04386b10a92) (w 0x24e4043409580ca 0x4c443b4101812a 0x2bac3ac830f0d1a 0x13bc1558755003a)) (q (w 0x25408089a70612 0x1d7404386b10166 0x1940cf81470a92 0x40603b8a60812b) (w 0x1a7a08dc7d10f1d 0x68212cc6a50a5e 0x58c0b4820503fa 0x1d2a1f5c23f047a)))))))) (q (q (q (q (q (q (q (w 0x1c6a24cc7510a5e 0x1f2a27dc5cb0a62 0x23c22a6c7c50a5e 0x19c3f187d503ca) (w 0x1d2c299874e8af7 0x16c01885c88b3f 0x29406b82750206 0x55c2b881a10b7e)) (q (w 0x67c0a38417048a 0x5a40b1852f0332 0x155c2b385630e3e 0x19c05981250ad6) (w 0xfac0d282b48063 0x15a42a580310466 0x2cc03381250e3e 0x1b4434688c51476))) (q (q (w 0x5040a1852f0d62 0x1d4c0438901134e 0x1940cf85490eba 0x37a018c0950252) (w 0xfac02dc2b5051a 0x93409285690a96 0x1a34142895300ce 0x21c0a182b10d62)) (q (w 0x1940cf875d0ea6 0xc601880950252 0x21e3da85310fa9 0x256364852d0d8d) (w 0x29635285310d2d 0x67c39c89750061 0xa0c3db403180ca 0x20bc3fc883080cb)))) (q (q (q (w 0x1d0c298875081af 0x35e4bf80d68207 0x12a0ccc0b70095 0x152c12081a58166) (w 0x40c417816b0b1a 0x94c1138add010e 0x76c0fc886909f6 0x22c213ac1ed03e6)) (q (w 0xc413a814f034a 0x6660cc88b08507 0xc435181ad12b1 0x1bd417641ad829e) (w 0x9d414181ad0a6a 0x6b60ed81f50062 0x156411384a50a41 0x20ba13ac1ed03e6))) (q (q (w 0x185406885cd11da 0x90c1108a7b1512 0x7cc0ed81f90062 0x14b43a7428383da) (w 0x256405982858ea2 0x4a41588095128e 0x2c8c20b86a685db 0x1ec454189cd11ca)) (q (w 0x99c06a80d901d6 0x19c0ea858b10c2 0xc4176894712a6 0xfac25384fe87d7) (w 0x43413a828300ae 0x7cc0fa81ed035a 0x1b220d6c1db03f2 0x278c0958a1f0a5e))))) (q (q (q (q (w 0xa4c147807e84eb 0x36a141c0890aa6 0x168411e801d0166 0x19c0ea858d0a96) (w 0xa0e0d68282851f 0x28da1f5c12d0ba1 0x5842c3892503e2 0x153c0e9882f165e)) (q (w 0x99c2db85b910e2 0x269c4d08977122e 0x83c3ce84b9115e 0xa4c02b8023044e) (w 0xc40ed81ad0506 0x37c107402383f2 0x2aec23d8a5c81bf 0x1a241f98298835b))) (q (q (w 0x37e01180df0442 0xfe412183e108b5 0x11b44b284bf136a 0x27fc4ef809b0146) (w 0x10e4107820d09aa 0x1940fc88af02a6 0x1c4c1e587968507 0x8f412182990252)) (q (w 0x30c31a882b0b4e 0x25941fc801d08b6 0x148429184bf08da 0x28c04f809b03f2) (w 0x19401184db041a 0xc4141814f1162 0x134c00e429381be 0x101422d887f0c6a)))) (q (q (q (w 0xf2c4598abb07f2 0x1484094846d077e 0x88411386890532 0x22c403280230526) (w 0x37c0188283029e 0x220443d879e844f 0x2aec02588230ad2 0xefc1e5879708ae)) (q (w 0x2594094801d0186 0x88434480a30532 0xad410782110666 0xa0c0a788b1044e) (w 0x8c0fc803101be 0x79420b86c281bf 0x1ce2113c28f00ce 0x105c1424283952a))) (q (q (w 0x4a44a3809500ce 0x89c12c428f8286 0x50c14782b10932 0xc3405242278252) (w 0xa4e03a8067064a 0xc960818553082e 0x2504506860313e9 0x12c0b58325010e)) (q (w 0x23bc04f8097041e 0xc412185c50442 0x154c081886903f2 0x12e4204432581be) (w 0x22aa199c0d115ba 0xc941998087034a 0x21a42a981f90062 0x154c14980df0206)))))) (q (q (q (q (q (w 0xc2c12c41a581be 0x29cc03a80670e9a 0x19fc16c8b16864b 0xf1c3d881ad154e) (w 0xc3c4a983a50772 0x27321f0c3090236 0xd14005809f0212 0x4a414c83f70b8a)) (q (w 0x23841a2806087e7 0x1860a089e10532 0x26c407c80a30421 0xf841f98061035a) (w 0x7e44a98309061e 0x12ac110820e81f3 0x3e415882970532 0x231456487e281f3))) (q (q (w 0xd220d6c03f03ca 0x6b4108c0b301b6 0x5040a18b1d04b2 0x6b624c80890252) (w 0x265c13a83c70215 0x28c04b89af003a 0x90c2e280cb013e 0x22424c81ad0532)) (q (w 0x37c0d2832501f2 0x8e0fc80310046 0xa24146807f0111 0x37e0968a448197) (w 0x88c10782df0195 0x14bc3e740cb8046 0x12ac10740f98faa 0x32c0118223052e)))) (q (q (q (w 0x6b64e68684834b 0xa9c38784b9140a 0xc24539811b1226 0x153c227800f061e) (w 0x9842db85b910a6 0x83c4a980070146 0x18540e4827d1352 0x88c13481f90062)) (q (w 0x3e0d280cb0046 0x504459830f0211 0xa1c005809f012e 0x10140ac82231352) (w 0x32c007802314f2 0x3e0118223041e 0xa5c19980d70b99 0x29ec30a8011021a))) (q (q (w 0x76c14a81c303e6 0x8c1118031001e 0xeec1ce400f8196 0x1d544298b1281af) (w 0x29142b587610eb2 0xd2c1bf89cd035a 0xc2401883c509b6 0x35c04b8269061e)) (q (w 0x26a40518281013e 0x88c00780cb041e 0x3e0658a730046 0x13cc04bc30d0f75) (w 0xa4c0a7807500ce 0x14d43b340cb801e 0x19c400e410d8eb6 0x16e42a78873154a))))) (q (q (q (q (w 0x8c134803104c2 0x27c0868a0d03f2 0x26a410788b10136 0x8c1118281029e) (w 0x21a0d2c0cb001e 0x16cc143816b097a 0x70e081886904d2 0x7263ad85310ed1)) (q (w 0x9f40438a7909f5 0x7242d981c302d6 0x7e406581a50206 0x194011822304d2) (w 0x23d454440cb801e 0x28c26a8867080a 0x154c13f89a9041e 0x3c0658223115e))) (q (q (w 0x1cfc204400f8046 0xd6a011c44501a2 0x58421582a715ce 0x154458682668147) (w 0x116a065c5930b4e 0x189431a89d111d2 0xfec0e482030196 0x5ac0328031056a)) (q (w 0x3c47c40cb8206 0x32e0658413080a 0x69637385310db1 0x12c37a80b30e3d) (w 0x76c0fa80a500ce 0x296081816b0196 0x169c43d80a31571 0x1e2c31a862f0486)))) (q (q (q (w 0x2a2c22d801d0692 0x12a41fc840908da 0x1114068802310ea 0x8c05280868047) (w 0x40c018806510d2 0x5ac0338a6a8047 0xac404a8285128e 0x23e415a40a38252)) (q (w 0x984065c203014b 0x19c0ec858b10c2 0xa144a3895302d6 0x1014134800f0062) (w 0x28c144807f0826 0x1f4a0e1c0310046 0x2c4a107c7d50a5a 0x214c184878500d6))) (q (q (w 0x80c3d382610b6e 0x1d7c3a387cd0832 0x12ac20480d10d36 0x9a401882b1052e) (w 0x1cca14ac0230386 0x1b9447280d9025a 0xcce4a9861504f2 0x1ec41dc802d07ed)) (q (w 0xccc13e86e50e6a 0x254c4a380310236 0x70c107802314f2 0xc2414a852d0fb6) (w 0x2cc44e402d8046 0x1b94199c06701b2 0x14b40168141012a 0x251c14282690062))))))) (q (q (q (q (q (q (w 0xb6011829512a6 0x50404a83330dcd 0x26b44a14333850a 0xd2e03380d9025a) (w 0x18521f0c9530dce 0xb41f0827904fa 0xa544a3820f14f2 0xb613480310386)) (q (w 0xb6016830f0045 0x14b43e581ab0fb9 0xc44a988e50406 0x10a0e1c149050a) (w 0x85c02c81c30572 0x1b9c113885704b6 0x9343e5877b0666 0x218449f88e50a5a))) (q (q (w 0x4940a281690ace 0x7740f080b3099a 0x251c051828512a6 0x50c158809505da) (w 0x124401881290282 0x10a113c023064a 0x16431b81c3082a 0x159c42b855b127e)) (q (w 0x250c0db826b04ce 0xf8406c83eb025a 0x14b43e5877b0dce 0xc94248803111ca) (w 0x5a40a289530046 0x79a02cc28502c6 0x102426281c70a5a 0x46c48982a7085a)))) (q (q (q (w 0x153c2f980230612 0x1642db85b910a6 0x1664a38161041e 0xb402c83c700c1) (w 0x21fc53040598046 0xad455c84c5003a 0x23bc2c682030a96 0xc4107805903b2)) (q (w 0xb414c8243064a 0xc3c1848953050a 0x23ba02cc023044e 0x104c0b584050196) (w 0xc4142895300b2 0x90c0118325001e 0x16601682270532 0x18646c8975047d))) (q (q (w 0x1d041848a7f0e79 0x1843a489e90197 0x162c2c6893f0a96 0x18614b803103b2) (w 0x2a8c1e389cd1391 0x3ac184894d061e 0x1b720e1c7490e72 0x1f544a68ac1078e)) (q (w 0x70c0b5875f0d7e 0x1024068806111d6 0x16414b83f10956 0xc9411382990486) (w 0x202016c023005a 0xbb44a683c700ce 0xc401681f503b6 0x12ac20480d10faa))))) (q (q (q (q (w 0xf3402cc023052e 0xa5c255840901a2 0x18601681f50046 0xb4030816b00ad) (w 0x27a420c80ca80c3 0x1d82040c2970e92 0x94c03f40cb863a 0x1bcc284864c8387)) (q (w 0xfec22d81c30e36 0x74c2c5893f052e 0x70c02c869a8387 0x162c49f80810196) (w 0x1024068806103a6 0x7cc24882970956 0x8c0ed82ed03da 0x166018802d03ea))) (q (q (w 0x1863ee852d0fb5 0xab415a81010039 0xb6453f830307f6 0xf7400e4081870e) (w 0x131c15a40cb94c2 0x1ec41dc80ca81a3 0xc2408d806b0102 0x162c2c8893f0bca)) (q (w 0x76c176820f105e 0x251c14280310046 0x164030802d03ea 0x13142048a708103) (w 0x1ac41b87b1094e 0x251c0ed81f305f6 0x254c030802d03ea 0xb6011808100b2)))) (q (q (q (w 0x16401683090235 0xb61e280238046 0x11b422d83f90849 0x58455184a9127e) (w 0x49426681db0ace 0x4a435a80b312b2 0x2aac29140598e7a 0xd0c08885890eaa)) (q (w 0x13bc43582ab003a 0xc3c348896700b2 0xb401883090f0e 0x2aac29340598046) (w 0x29cc08885890eaa 0xaac00e83430942 0x10a030c4ef10d6 0xbc42b807d05ae))) (q (q (w 0xddc3aa897901a6 0x1bdc3c1876b003a 0x159c12684170da6 0x2cc09285690ac2) (w 0x8c417e402f8e7a 0xd2c1018269056a 0x5a4551802f0eaa 0x256426681dd03c2)) (q (w 0x259c12680b3082e 0x50c35a86d30d22 0x1e1c03081290282 0x53c018878d0e7a) (w 0xc2402c8023005a 0x14a413d84e6805b 0x19c2017c14f090e 0x148c00e82811112)))))) (q (q (q (q (q (w 0x14a2021c4db144e 0x20e44dd80599276 0x20c422d842f08da 0x153c02182b507f6) (w 0x16342c8893f12be 0x23340b581d90b16 0x22c40328031080a 0x8c0a787bb00ce)) (q (w 0x292402c4043805a 0xafc0194059829e 0x58412184270326 0x80c37a855d132e) (w 0x12dc00e80c3021a 0x16425284a1005e 0xc415a84091072 0x1eec03380431162))) (q (q (w 0xb42798023029e 0xa0437a8a448067 0x434414852304d2 0x3c018803309b6) (w 0x8c0a787bb00ce 0xb4279830d005a 0x274429d82608067 0x9ec29440438406)) (q (w 0x19c04b405984fe 0x22c410188ab00c3 0x15bc506867c80fb 0x741e983cb1576) (w 0x43403e88cd08aa 0x13cc01888390a52 0x102402c8033074a 0x22c402580b30956)))) (q (q (q (w 0x1f60168023029e 0x1f4040c5850569 0x43203ec033001e 0x252c0b582690086) (w 0x26ec524842f119a 0x115a021c14f1162 0x664094856f160e 0xa9c1e583bf021a)) (q (w 0x1094211801d1402 0x53c4588447096e 0x1840ec4097874a 0xfec22d86350b26) (w 0x123404b88cd02d6 0x53c458806508da 0x1f42c28409056a 0x8c01684f30066))) (q (q (w 0xad40218031001e 0x194019807d0b0a 0x8c0078031005a 0x101402180a4805b) (w 0x8c00780311492 0x18cc22e403380ca 0xb64414856e8087 0x3c01880750086)) (q (w 0xcc2368065005a 0xc02030c023029e 0x111c03a85b31292 0x24d422d83fb119a) (w 0x80c13085b710a6 0x53c4588269021a 0x2cc4b783a080fb 0x148c415804b067a))))) (q (q (q (q (w 0xa9c18083bf0bce 0x116a04bc14f1162 0x5ac1fd81d90c5a 0xb6404b856e8197) (w 0x108c0a78043059e 0x1d406588cd088e 0x18415a840900fa 0xb4018803308da)) (q (w 0x8c0a788b100ca 0x252c1df802e8067 0xb642b7814f00b2 0x19401680310086) (w 0xbe011814f0066 0xbc030c46d1295 0x53c019805900ea 0x1102017c02d0046))) (q (q (w 0xce011802f078a 0x121c0198a8911f1 0xce011800f1296 0x32c2e684a114e1) (w 0xc42dd801100ea 0xcc20482b5005a 0x46011848708da 0x8c1e284e70045)) (q (w 0x8a008c011005e 0x2a7a008c0111296 0x1d406c889d0166 0x9ec30386f30b76) (w 0x44134828104fe 0x4601680230062 0xce01183c5005d 0x1d6448382d90085)))) (q (q (q (w 0xb417d80310ec2 0x1f658b8a4480cb 0xb6434a80df0dad 0x1d4187807d0086) (w 0xbc016803100ca 0x147c236828104d2 0x2972019c0230066 0x1d82021c5910a9e)) (q (w 0x23ac55d8a451392 0x21ac094804303b2 0x146c52480751306 0xbc01680310066) (w 0x8c14082690022 0x2cc406d81ac8023 0x4414682aa8067 0x10fa008c023005e))) (q (q (w 0x117419e82cf1256 0x10e292852308da 0xe941dd86130e81 0x159c44f893f0086) (w 0x92c0a082830d9e 0xbc01680310e92 0x192021c0110046 0x26c415a8abb1212)) (q (w 0x2184291833d09b6 0x252c2b3846d078a 0x50409482fb0066 0x1d4008824b0286) (w 0xc4011802d005e 0x131415a40118086 0x1d8c29b875a8047 0x1b8429b86d8805b))))))))) (q (q (q (q (q (q (q (q (w 0xce09586b0805f 0x10e3ee852f0fad 0x172a032c85704c1 0x13b2004c0090a6e) (w 0x22bc06a80e110de 0x25e033825880fb 0x32e3da85370f9d 0xbc43680d908f5)) (q (w 0xad410180310aee 0x34e0258011005a 0x34c427833b13fd 0xf1445d40d3801e) (w 0x22ea069c01101a6 0x256206fc3c50022 0x24e2080c1e50262 0x4b423f41938286))) (q (q (w 0x1d2c34581e501fa 0x2b8c367412d8022 0x440a98193025a 0x64c09640d381a6) (w 0xa0400881530d9e 0x69c2e1412d81a6 0x12a0ccc89709aa 0x9842dc854f10da)) (q (w 0xbc0cc82b50406 0x440078031005a 0xa0413d827f04d2 0x3e06f812d01a6) (w 0x4415a82df115d 0x137444940d3801e 0x30c06d801c81bf 0x3c457859f024e)))) (q (q (q (w 0xc2c1b3412d8022 0x2cbc492812d00ea 0x99c2dc854f10da 0x80c4578031122e) (w 0x25dc2cf80d3134e 0x2682069c011001e 0x2ba4069412d8502 0x3e008800f115e)) (q (w 0x34e13f827b0da9 0x1b0c46f88630bed 0x6663f1897b0ec6 0x6aa0d3c1311659) (w 0x133424a81e302d6 0x7ec137832503aa 0x21c413382650406 0x159c2b58861127e))) (q (q (w 0x1c643b480d910da 0x22dc0cc80b30a5e 0x153424c803104ea 0x22435089e30086) (w 0x66600780110aa6 0x1434101815f08b5 0x186456d889d04ce 0x218449985470a82)) (q (w 0x159c31a816b02d2 0x133438687750fc6 0x7744628125156a 0x2cc09881e103ca) (w 0x96404b88b7034e 0x12642a680430332 0x3e0188011001e 0xad42f084f9138d))))) (q (q (q (q (w 0x9a410180118532 0x150456d889d04ce 0x24cc0b081690c62 0x159c430800f099a) (w 0xc63ba870d024a 0xffc201844301f1 0xa6430c862b14a2 0x7ec12182b50a8e)) (q (w 0x72c120823f0406 0x1c343f18031032a 0x7840f281dd118a 0x13ac007845303b6) (w 0x152c12c854d0932 0x25c092856912be 0x10e121807e8063 0x14bc3ba8ad70e62))) (q (q (w 0x15ac43881d70a9a 0xc40d38097024a 0x96424c80b30262 0x100c134859880ff) (w 0x18fc56d82b504c6 0x1cc412182450a82 0x65c03f877b15ae 0x1534275800f08a6)) (q (w 0x51c2b388fb10c2 0x5a40b181a7032a 0xc40eb816b01f2 0x25c092856b10e2) (w 0x126412c81310166 0x1d8c29787688063 0x14440f481d680ff 0x9242ad81570b2e)))) (q (q (q (w 0x7ec56b8197047e 0x1c343ba82650402 0x2cc29782730f5a 0x152c2b3886101b2) (w 0x21b42b588710ad2 0x10e021823e8333 0xa6415a84030389 0x90c12282690c7e)) (q (w 0x2b5c07c873104c6 0x13ac229804302d6 0x23ec43080d90166 0x21b42b4854b0ace) (w 0x278c0cc877b0e32 0xc403d800f0d42 0x65c0ca84990a9a 0x92411f404380fe))) (q (q (w 0x4407c419982c6 0x5840b582690406 0x133444e826703b6 0x218406c8043007e) (w 0x15a42a581990ace 0xc435089e310da 0x1264059807f001e 0x1d4185874c8023)) (q (w 0xc435082750022 0x4649c88b700fe 0x101c1c2860f0e51 0xfc44a684ab0a1e) (w 0x460078011052e 0x98c15a821b0c7d 0x25b40cb8a57047a 0x218447d854b01b2)))))) (q (q (q (q (q (w 0x159c2b486b10d7e 0x19c4297816302d6 0x19c0f2803f0e3e 0x1b0c45b801d0692) (w 0x36c35486830d4e 0x114c35786b30d7a 0x50c09484eb001e 0xc600882b10282)) (q (w 0x114c31f882d0ca5 0x2ab4436403f801e 0x80c208840b0962 0x58c45a81988087) (w 0xa44393403f807e 0xc520d5c011034f 0xa44280833d1606 0x6b61c182b10286))) (q (q (w 0x1c64122826f0c7d 0x80c560820b127a 0x135c33541c381b2 0x70c0e2c2b50806) (w 0x6640d6807f003a 0x15a443088fb0a96 0x278c05981250ace 0x104c0d5854d012e)) (q (w 0x4a4275800f08a6 0x4415881410286 0x80c03f41998062 0x1864315844307fe) (w 0x90411f82150a8e 0x7840ee854b12be 0x14bc38f85690e1a 0x2cc2bd816b024a)))) (q (q (q (w 0x153412c809701f2 0x6640d3800f08a6 0xac40a1812909d6 0x98a018c0310022) (w 0x126203fc26b03fe 0x441588031034e 0x2cc09885f48023 0x76c0fa89470063)) (q (w 0x7204bc2850112 0xad415784c30656 0x88c117820310ae 0x1f242a582990482) (w 0x15a4121829b033a 0x81c49384cd1656 0x4c40f081dd1662 0x29cc08d89470062))) (q (q (w 0x2cc04b8309061e 0x22404a828512a6 0x15e400e40978022 0x215c15a82af075e) (w 0xb3c02081a90406 0xfd408d892705fe 0xa1404484530612 0x214c0ca8143128e)) (q (w 0x160c09481250ad6 0x9343bc87c90ab6 0x51c2a58241047e 0x7840ee84cd0ad2) (w 0xc403380b3024a 0x25c0948143128e 0x440078285012a 0x93448e40978426))))) (q (q (q (q (w 0x249405983d90062 0x504461859f122e 0x3c14c81290286 0x25dc09583d881f3) (w 0x13b41e480b301d6 0x286c4c885230b3e 0x3c07c8243045a 0x26dc4d3419984f6)) (q (w 0x66613d800f0332 0x26dc0d3c5330d85 0x4400781990d8e 0x230c361419984f6) (w 0x3c00886c70a66 0xf142f141a984f6 0x6b604b81ab801e 0x9ec57e83c5012d))) (q (q (w 0x6640d681f70286 0x27ac4a94097812e 0x1b9c09b8199850a 0x70e0988198835b) (w 0x251c04a8285049a 0x29020e3c011061e 0x1d941cc41d38806 0x6ec54d87b10b46)) (q (w 0x741b688a5016e 0x124453083f70672 0x6ee142824d0a5a 0x2294035830f128d) (w 0x254a0f0c4910022 0xfdc33482b50376 0x242c0cc82b48377 0x4a414781f9001e)))) (q (q (q (w 0x9340b5820f0376 0x3c0088095050a 0x251a0ddc52d03c2 0xad418783c7035a) (w 0x9340f081bb0ffe 0x83c04a800f0a5a 0x4404b828502d6 0x70c4a341ad8356)) (q (w 0xe643d841bb861e 0x741b6833902de 0x254a0b7ca6107ee 0x1b944a381370f5a) (w 0x8cc0b783c7061e 0xfe423081bb046e 0x5ac107809514e2 0x6b43f48097050a))) (q (q (w 0x5be00780110356 0x5043728ac112a5 0x1fa4142809502de 0x5be00881ad0356) (w 0x5bc184830f15a9 0x5be25081ad0022 0x5bc15a84a1138d 0x5ac1078161001e)) (q (w 0x6ac0088097050a 0x1b9411b87ac82df 0xa140948141051e 0x129c14c41bb8fd2) (w 0x105c372824304f2 0x4409880671582 0x1fa404a82850406 0x254c10181bb0022))))))) (q (q (q (q (q (q (w 0x5ac10781d3056a 0xc3c4a3815d050a 0x98a0e1c011001e 0x142c0ab85430122) (w 0x12d42588197033a 0x164c2a888fb03aa 0xfe425985e70bbe 0xa1415a89530406)) (q (w 0x5140b0821314e2 0x1de43f4816902c6 0x5ac10781d30f92 0x12a40ed815d050a) (w 0x70c1848ad50236 0x5bc18780970356 0x5be0d68011001e 0x65c02188810c7d))) (q (q (w 0x159c43088fb04ce 0x25dc48b812b0eae 0x2cc15a820315c6 0x161c4d38a370806) (w 0x34c0d4816302d6 0x5bc04486470b3e 0x84c04b8161028a 0x25e007801108a6)) (q (w 0x1b54242880f09d1 0x34e008800f012e 0x5be0078a8913c9 0x34c0b7827f1185) (w 0x762069c097001e 0x65410181c70376 0xb3c0e08469056a 0x15ac438885305fe)))) (q (q (q (w 0xa1414c81291662 0x95c4a9883d012a 0x7b4184811b00d6 0x1854241830f128e) (w 0x34c044800f012e 0x229c598416f8022 0xa1446d89cd059e 0x251c035800f012a)) (q (w 0xc2408d816f04fa 0x34c0448615061e 0x25c2035c011012e 0x13342b5819510a6) (w 0x251c0b581310b6a 0xc3c08d8967041e 0x22400783091492 0x25414280b300d6))) (q (q (w 0x80c1a740978022 0x1f2438a81dd0082 0xc42668241048a 0x3c22982071656) (w 0x2cc09285690a96 0x1f2c29687c88083 0xad40b0804081a7 0x83c17f88030856)) (q (w 0x249c4828853054e 0x49408d801d0ad6 0x19c250830914c2 0x25c1e380b30262) (w 0x5640ad828d050e 0x251c04a828502f2 0x3c044806b061e 0x242c10740978022))))) (q (q (q (q (w 0x105c48282b503f2 0xc24121811b0332 0x251c09882850532 0x1020adc089061e) (w 0xbfc15a82a7130e 0xc2408d89c3124e 0x15ac4298179088e 0x4c414280b3024a)) (q (w 0x224187894700ce 0x3c008809500d6 0x18ac5608b148083 0x1fa437289530ae6) (w 0x91412685410a8e 0xc411f814703ba 0x104107816b0146 0x114c00e815b0282))) (q (q (w 0x152c069849102f2 0x2cc092856912be 0x25c0988067050a 0x7cc1878947012a) (w 0x44007808900d6 0x18ac1018b148083 0x15042a389530ae6 0x7740a38245049a)) (q (w 0xc4266823f0482 0x1244007845302d6 0x257c2a580d30112 0xa1405981250ad2) (w 0x31a04bc13100ce 0xd8c215809d02ea 0x46c49382a706d2 0x25c10784470612)))) (q (q (q (w 0x2cc098804106fe 0xa1404a830f128e 0x1ac0bc80110112 0x5840c480f88083) (w 0x226008806b0082 0xc541e28a530a45 0x1ac020893706fe 0x231a04ac07b001e)) (q (w 0x3ac18d8391074a 0x25e15a8ae109da 0x136c1ae83191355 0x7404b89bd054e) (w 0x15a443d8089012a 0x2cc09881250ace 0x19c03d8937134e 0x3c008806b0082))) (q (q (w 0x2560d386c68113 0x22449281430495 0x10449b859f012a 0x226008800f00d6) (w 0x5140cb826b007d 0x19c451804307d2 0x2734059803112b2 0x141c57180eb12ee)) (q (w 0x24940ed80950826 0x167c4d382b50406 0x63c4e38ae109da 0x4404481f1030e) (w 0x3c0358041126e 0x100c1eb88988063 0x24f413182b503f2 0xd2c2b3819510c2)))))) (q (q (q (q (q (w 0x1f40598067024a 0x269c4928137051a 0x25dc134859f012a 0x24dc00880310502) (w 0xfe007806b0082 0x24f42dc854f1121 0xdfc334801d056a 0x50c03e83c507ee)) (q (w 0x9a41408977007e 0x269c04a859f0062 0x1ac0078011126e 0x125c20d40318082) (w 0x1c42b9871f07fe 0x6740cb88570a82 0x80c0b5800f08a6 0x1b40ef8856807f))) (q (q (w 0xfc0ec882f00e2 0x1f843bc87c90e2a 0x21c4122824d0482 0x15ac1ec854b12be) (w 0x21b409580d90ad2 0x167c05989a702d6 0xfc5748976807f 0x161c020806b02f2)) (q (w 0x2a1a01fc0310022 0xfc04a40438162 0x4402080310086 0x28ac0684011801e) (w 0x90c0fc820307f2 0x5ac1ec82410836 0x280c2548087085e 0x283400781ed0906)))) (q (q (q (w 0x15a44af854b01b2 0x2cc0e481a5119e 0x44025814f0206 0xfe00882928063) (w 0x65440d81a31301 0x3c12088ab0b46 0xa44022404182d6 0x1404197833f065a)) (q (w 0xad42c284d70986 0xfc02081f90406 0x12a413e8087085e 0x7b424180311406) (w 0x283c007862109f6 0x53c08180b30392 0x22018c0110096 0x28a42708621134a))) (q (q (w 0x440188553001e 0x4401885530e0e 0x2413f82308063 0x2600885530062) (w 0x9ec27183410a45 0x1ae1a080308087 0xad203ec3430061 0x22540fc8203109e)) (q (w 0xbc0b580d90672 0x112413482810196 0x1ac03e84ff0a46 0x2cc021800904aa) (w 0x12c0a98553005a 0x13fa004c0310022 0xb0c27d82530942 0x242418011029e))))) (q (q (q (q (w 0x295437a402d801e 0xce4261402f8252 0x18942d3824103f2 0x2cc018842f0836) (w 0x21c0b583f90096 0x40c007866b0806 0x10e0088009029e 0x102035ca1709fd)) (q (w 0xad45208203007e 0x11140218087080e 0x3c016806b085e 0x53c08180b30392) (w 0xd0c008804b0012 0x1d459b40098062 0x24dc02c88c2805b 0x24457800f10d2))) (q (q (w 0x230c45740318022 0x3c008800910d2 0x21a4457800f037e 0x1b9201fc0110012) (w 0x2400886d90a6a 0x99451883928083 0xe941df856f01c2 0x18942a88269021a)) (q (w 0x10bc20d86230be6 0x3c24088851376 0xfe4458816b115e 0x10401888cd007e) (w 0x4400488690502 0x10426d89208083 0x24457800f10d2 0xc401f84070022)))) (q (q (q (w 0x2445788691186 0xf72004c00f0022 0x2400d400f80d2 0x4616c8a848013) (w 0xc6004807512f9 0xfe201860f1385 0x51c0a481450ab9 0x171c03782fe8083)) (q (w 0x10e15782a913de 0x1472025c4df1355 0x24410820303a2 0x1a644c82b480b3) (w 0x982035c40309b1 0x5f40e885410b02 0x16454d824115b6 0x1e0c37b87891336))) (q (q (w 0x84c03a80710ed6 0xb4431e83ef0406 0x15443fa854b120e 0xad40fa80090a56) (w 0x21e4b9850480fb 0xad203ec07d12cd 0x130415a40898662 0x25e26182b4812b)) (q (w 0x1022051c4030569 0x241f640b18956 0x34e26d82b48197 0x13c2070c00909ed) (w 0xcac15a40f98012 0x43619682b48207 0xad208dc32f0569 0xcd415a4137866e)))))))) (q (q (q (q (q (w 0x56e004849c82a7 0x126a0b7c0090a31 0x2428a41758012 0x63e00482da830f) (w 0x145a0b9c00902e5 0x135c15a41998012 0x696004849e8347 0xad20d3c0090d01)) (q (w 0x12ac20341a992b6 0x6b600487fc8357 0x21120ddc98f0569 0x2432f41c18012) (w 0x71e004866e8387 0xad20e4c0090cb5 0x200c15a41d3944e 0x79600482d083c3))) (q (q (w 0x14aa0f3c0090fe1 0x243fa41ed8012 0x7de004880a83e7 0x2042103c0091019) (w 0x22cc15a420b8012 0x88e0048834841f 0xad20d8c0090361 0x1fac15a42279446)) (q (w 0x8c616682b4845f 0xad2119c6550569 0xacc15a42378cd2 0x91638182b4847b) (w 0x205a125c66b0569 0x1bac15a42598012 0x9ae004881c84cf 0xad2137c8970569)))) (q (q (q (w 0x2a3415a42759386 0x9f6004862884f7 0xad213fc00907a9 0x144c15a428389ea) (w 0xa1e00485f0850b 0xad20a8c1510569 0x2415e428f954a 0xa4e4ff82b48523)) (q (w 0xad2029c0530569 0x24c415a429594ae 0x59e0048166852f 0xad2157c009086d) (w 0x2445642b1875e 0xae600483508567 0x16c215ec0090c71 0x2447942bf8012))) (q (q (w 0xb4600486fc859b 0x1caa16bc00906ad 0x2445f42d98012 0xb7e4d582b485b7) (w 0x207a083c1070569 0x2446a42ed8012 0xc0e00488e685fb 0xad218acb210569)) (q (w 0x1dc15a40a18142 0xc76004858e80ef 0x4ea192ca4f0569 0x24324413b8012) (w 0xcb625d82b48657 0x27e2197c0091365 0x219c15a43318012 0xcd651f82b48667))))) (q (q (q (q (w 0x208219bc009152d 0x24214434b8012 0xd464e382b4869f 0xad21abc0090895) (w 0x2451a43678e7e 0xe4e00483aa8723 0x26621d0c0090bfd 0x243bb43ab8012)) (q (w 0xf2e00488c8875f 0xad21e9c8290569 0x244d143d5947a 0x3ee00480fa87af) (w 0x199a07bc00901ed 0x2456f43d98012 0xf860048ab287bb 0xad21f4c009159d))) (q (q (w 0x2458d43eb9326 0xfc644782b487db 0x1e5208ec11d0569 0x241d343f38956) (w 0xfd642e82b4874f 0xad2201cabd0569 0x119415a44079316 0x242558a6e8813)) (q (w 0x236004808c882b 0xb2a20bc009157d 0x241bd42cb8012 0x176004805c86f7) (w 0xad2004c0090925 0xfc15a40df81be 0x12e02582b4807f 0x1f2035c06b0569)))) (q (q (q (w 0xfec56c407d8956 0xdc43d742b58416 0x9ac3af43fb8f46 0x2b3437244238ec2) (w 0x220c09344278f7a 0x1d7c41887388853 0x80c0e1442b8ec2 0x10fe09786de886f)) (q (w 0x1222220c20307ad 0x81c2f98851021e 0x11161b68258821f 0x1b3c1bf87430272) (w 0xd2411141398d5e 0x4e609c83488893 0x81c2a788cf0e71 0x4e609c86cf0d5e))) (q (q (w 0x1d2a02bc0570531 0x61c23689bb087a 0x50402b82690dd2 0x3e421786af049e) (w 0x794121865d0cda 0x1cec37684cb0e6e 0x1d3a02bc13906da 0x264202bc057070a)) (q (w 0x88c09487e70502 0xc643a0839d01aa 0x81c2fc8a0b003e 0xf241b6801d0692) (w 0x1d441c2874f0d5e 0x15e1bf813900ae 0x7e00f887b03e5 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312459644815663563120083932143648),(1,14794586003383372562438),(4,702640709861376022),(6,111829881506892948957519927),(7,1504258906229694481),(8,104584406303642405363638305),(13,46),(14,1753174),(15,517963990832963606),(17,1053966022561349746),(18,1008926727482908696),(22,10551947481162623344662),(23,1085490668116574241),(24,43433863675930),(25,3892584477),(28,3367548648892260790728930442054176270729756678),(31,596758131850864843796493484146),(32,247723820377620494),(33,6774572423133787501197205822824482),(34,66498963705985443386523794),(35,126035128894307208792604731),(37,1058472920119418994),(38,544997684231733304),(41,1062978720179298418),(42,117269494126184688160931874),(43,123709621690422),(44,34758794277445106273533967),(45,139103321727090),(46,2535581007247792619711620637384738),(47,76472675437228434505547921),(48,16980082797),(50,427411269541433626037819477481425268195334),(52,1062978720179241074),(53,1121525515335147634),(59,995415378846400626),(62,7600873807215386288143),(63,11585073224685896048666),(64,14832517234),(65,8117414166479464726673),(66,139104932921528),(67,108208048306936699987476518),(68,120410953375858),(70,50032745381907),(71,282270278373146871828672757766),(73,8855491120847081283680),(74,134155586650226),(75,134154512908402),(80,124255217016946),(81,129208120270962),(82,15168061554),(83,94909310618605151255388186),(85,1288072927291637782),(87,16617317561419301641822431885672923142),(88,15705333875),(94,11437373171306787553299),(98,118477903405421912725274630),(100,1753239),(101,193520556769312),(104,124258908258418),(105,16980549746),(107,1139534415481421978),(109,15101255704),(110,1058470171944542347),(111,1139542662825025650),(112,1693419987324829752),(118,1012721393541574235948188811274),(119,129207784661199),(120,113259361779727),(123,136354475016242),(125,544999332492271641),(128,4169175852932267163665),(129,14430134386),(130,1062978719844090062),(131,8486515704233505439858),(132,66496823744058005491155082),(134,14698569842),(135,20106906160968600222581326019588997126),(136,119860592492571),(141,14161174642),(142,1121523315238387826),(143,11585037196439035723823),(144,157232310468630),(145,157232310468622),(146,157232310435854),(147,157231907782670),(150,139103321718941),(155,120410684416114),(157,50583642456090),(166,91819019944070),(167,16980582641),(168,1049459124130234482),(169,118211661160562),(171,14905419600110310195234),(173,202317723697200),(175,194621209362531),(179,931043344219167655751412285492),(183,1711436585126035516),(184,10847144907794660253702),(185,193520556802136),(186,1657386792527921200),(187,11275657350),(191,13355924648406880313355),(194,1612345298024603689),(195,1711436585663037500),(197,9150666051479267893455),(198,10134634635),(199,193520556802080),(201,139104932864145),(204,1711436585662906428),(208,2170465435547780508135207559380998),(209,16712114290),(210,202317723664432),(211,2147663886),(212,986406529451376754),(213,15436898419),(214,53332488683552),(216,940939013525403965817992208413),(217,103365905481785),(218,1414190210337841178),(221,124259512041586),(222,114852565094406981922807837),(223,1139543212648317117),(224,3579064710502537543712),(225,30790016974870),(226,136904970133618),(227,544983387359035417),(228,48384350666807),(233,139103389278322),(240,1058473471284658290),(242,413),(243,66528238829624),(246,432),(247,132506990739601),(249,420),(251,416),(259,428),(260,11289920813158069854226),(261,424),(262,12081062034),(263,15168413810),(264,15099944983),(273,2147696662),(274,1139544862251368668),(275,1062978720179503218),(276,1558366973212639291),(279,986407080079966322),(280,9150666053678626553970),(281,15168381042),(283,129208120189042),(286,990912325082046578),(290,1017933926738575474),(293,136905574072434),(300,6510280736),(307,9298240006268302999666),(309,517972787932479526),(311,1139547610090455154),(314,8671014676764995207282),(317,986407080079450226),(318,6510313504),(319,436899743537512470),(321,15168364658),(322,124258907996274),(323,32989308665882),(327,986406526230118514),(328,481918149437308975),(329,1139547609687883890),(330,1139547610694869106),(331,1121528814138876018),(337,12027736546106740891654),(338,1805998431257821250),(341,1139543211977171104),(343,2535548808413768866215935795871778),(344,1058472919582457970),(345,26391433527334),(346,517973337956999210),(347,12027736546106405347334),(348,3579082731498989117472),(350,206716307021912),(351,463901001410535438),(353,16712081577),(354,9150548910051005161487),(355,8486466158039661658246),(357,168799163856272483143475468785031106084902),(358,43433863675926),(360,53332421484576),(363,32989308600346),(364,517946946456313882),(365,981870484633419790),(367,1099007517198532722),(368,12175256455500821782538),(369,12175328513094859710474),(370,12175328519691929477130),(374,66527433523256),(380,15200626076826045120544),(382,927827288299667478),(383,183623744045070),(384,183623744012302),(385,50031738748950),(392,123709487816849),(393,1058472919313989746),(394,123709487759474),(398,463901001343385614),(400,116009685147786),(401,1522266157846519826),(402,990912328974811250),(403,1522279352254488594),(405,8043708236829399711766),(406,136903359094898),(407,517964540790104090),(408,11142887389280432676878),(409,1139547610090717298),(410,8634089657373205602418),(411,303),(420,1753111),(421,517946396431958042),(423,409860005374984217),(424,1058473471284396146),(426,1017933926738837618),(427,463919145969901590),(428,1932092624492707862),(429,1540279456911376406),(430,1540278906820018198),(435,136904768397426),(442,136345952133174),(445,2535566149850446600698311792255010),(452,1950089428668301334),(453,508960090314432537),(455,1589821252104241226),(456,58830449360938),(457,53332421115933),(458,1558295504352788506),(461,14698496154),(464,66194370657973198062354454),(467,123314123386406113793802265),(469,1745010702),(471,4612122917624860860448),(474,927808049665204302),(485,63779392602162),(486,1035907082286850064),(487,12765628834750780792858),(488,126450682748951),(489,139102919213170),(490,136904365981810),(491,481917599077490714),(492,50031738748942),(493,9298244509318174343337),(494,119860592492576),(495,100955858448327420265365521),(496,123151745024026),(499,1585333595798175776),(500,50031806079018),(501,139100838666354),(502,481918149437284378),(503,113253321924623),(504,1058472916428152946),(505,1666451723256750181),(506,75264635327072511286501490),(509,9150593986729276547159),(510,194620672491619),(511,194621209395299),(512,1288077325875019802),(513,136903694934130),(514,15705358563),(515,986407080079573106),(516,1139539363686375538),(522,67707889642668919229775894),(523,66526963752992),(524,136904298946720),(529,8634112117636982063142),(531,856729468851143229779579912251),(532,2029367048981885141006),(533,108207494967626950399967279),(539,517946396499173398),(540,9335174029561348718773),(541,10551947481162623344672),(543,1053928081825996833),(544,4243233054552609906714),(545,891425031574052344718489354278),(546,14563418144),(548,14361559066),(556,896344759624742151614636867626),(565,103372308143959300899389462),(570,79168528375824),(572,1504255607157899278),(593,8892398123648451748008),(599,1080930438539059255),(615,15089733922307694616582),(616,188030850195478),(626,1558296054712582203),(648,14942159963120948363279),(668,14351864145614343323654),(670,14499438098204019736582),(671,14647012050793696149510),(672,14315123789751604543522),(673,14942159955973048975366),(674,15089733908562725388294),(676,128646484713515),(677,3449143),(679,3514655),(680,3547451),(682,1117015867252219962),(687,309521584070553912365539541018),(690,3383583),(694,14020088508102268911676),(698,3187015),(713,3547439),(718,932356186828890247),(720,1396163716999209010),(722,66528037625904),(723,3547447),(725,297135834677144667480610062360),(730,1288072926284922897),(738,12416606354),(741,1008905284121591904),(743,1837523628649414722),(746,1504245711217672239),(747,32040223919924972450545674),(750,129207784521866),(754,3514703),(756,113260167282721),(758,57495520299320238845096499909224529946),(761,3514715),(764,3514711),(766,126458870415393),(774,1540279456911474743),(775,8892389117548709028058),(776,1040450275608510671),(781,126458670014670),(783,1288079525166710806),(792,1080990361922691111),(797,6510034977),(800,79170139275279),(801,11585037213481465954351),(802,563003285842886688),(812,91276150149420264703877134),(817,846853145309220564801958363154),(818,1558296054712647739),(824,1288077325875019790),(826,12765709902292852490266),(827,1121528813870317752),(829,262466865186225991416331493382),(848,136904298438801),(859,119861129461783),(866,103367400792108542871592982),(869,68727060914224),(870,120960977551507),(887,80273610948662),(890,15033565217),(892,113256207859745),(893,1080987070233444441),(898,119853277724705),(899,1139547611030405336),(901,12507189738243388162054),(903,127008761233542),(904,16711835832),(907,29922832695026112912244742),(910,12987016787981905813536),(913,127008761233447),(914,14630174747),(939,1288061931168702486),(958,16617317561419301641935026824428068870),(968,100953792421997815033094158),(971,1288149350664634390),(973,1035945575932190859),(982,4611951758295341178902),(995,1080943082922696719),(1004,139104932815036),(1011,134705275699360),(1014,1080987065535692849),(1015,1058459725174284427),(1017,1360149213027319825),(1021,2068998919981883390543564107759622),(1024,123151745507355),(1027,126458467762203),(1028,123709756727456),(1033,85768417001505),(1034,1012735900356279738309762277394),(1036,1035946675981140174),(1037,3481959),(1041,136354475982937),(1042,1058466873409683663),(1043,1117024664487215302),(1045,3547423),(1047,11142297321521979711530),(1049,963883576465236046),(1053,8633778867208884707382),(1055,1040455773166624934),(1056,11142315338119512449038),(1057,14351864157160289263626),(1059,1612398074918617126),(1060,7490080713748104462364),(1062,1013430877135569050),(1064,3514721),(1065,3481935),(1066,10552519480646496944142),(1067,2028404386284037923462673126735878),(1068,1058469622188753103),(1071,2842939),(1072,3416379),(1074,707150362641645626),(1077,139103322177696),(1084,563012083009732650),(1085,3449175),(1086,1292580927314640918),(1091,1117015867252219958),(1092,123155772473377),(1093,3416445),(1094,1747451636102004802),(1101,139104060407965),(1104,2842967),(1108,563003285909995552),(1116,2089335797133173826439968242941962),(1118,1585329197751697440),(1121,139104396075196),(1122,1080943079298834479),(1125,10552519474048621871126),(1128,126454307012635),(1129,1053963273782313099),(1131,9298280541963685331113),(1132,11437499272096421175334),(1134,10552519508133482332182),(1136,16644513965),(1137,3449203),(1141,1035947767102824487),(1149,3416435),(1150,11142315338119445266446),(1151,1008872843427389495),(1153,127008023109782),(1155,113253590360079),(1158,16711950493),(1159,1058466322848465038),(1161,183623744012335),(1162,1044962121573064870),(1164,927808048926761015),(1165,139104597278781),(1167,13060772240176380764199),(1168,1139544862318485724),(1169,10469425179),(1172,13651108582383788974135),(1173,139102919475402),(1174,10469777441),(1175,1035951066040360999),(1177,11585118260682304167978),(1178,3481963),(1180,139104932864160),(1182,11585073225236054728730),(1183,3416427),(1185,1288061931168702478),(1186,136354072559643),(1191,1058466323049865370),(1192,136345952133178),(1195,1135030261869674529),(1198,11142090152090762821673),(1199,3449191),(1200,1040449725315760270),(1202,121510464995478),(1203,113259361722383),(1204,968389382498336903),(1205,9187564045425672847533),(1210,3892764695),(1212,113260167282715),(1213,131951865233435),(1218,1080949679992872993),(1220,475159),(1222,127000640020519),(1226,9664118799),(1229,113254932602903),(1230,1657386792527921249),(1231,119857236647963),(1238,1292566082363932698),(1244,134705946779855),(1247,12765664862997775466522),(1248,101166680875153),(1250,1292583126337929242),(1254,10470162465),(1255,1040449725517127830),(1257,129207314800794),(1258,1117012560865607769),(1259,11437499272096353927190),(1260,1950088878576943126),(1261,224308023312483),(1264,123709823844509),(1268,1053968764360220726),(1270,3357676757270472687630),(1272,1288055334098911249),(1273,1117021357562339383),(1275,138553095847963),(1277,12765664863547799822362),(1278,120410080518298),(1280,103365435777184),(1285,1540297598853333017),(1286,15033663521),(1288,1932092074401251350),(1289,129207314882767),(1290,199018785882147),(1292,968389382498762887),(1294,10470252679),(1295,131951865233441),(1296,1121528264047395027),(1298,1288072927291588630),(1301,136903694901432),(1302,127006881923177),(1303,981902380337029319),(1307,9150666051479267508390),(1308,14630469655),(1312,129758144512172),(1313,1058466873409249419),(1315,139104396075225),(1317,120410617389210),(1318,13355929156955920621615),(1324,127008761233547),(1325,1040450275608019079),(1327,1040450275608486038),(1328,123709823836320),(1329,118761684885527),(1331,120960977158219),(1332,136345415245882),(1334,8671005660219421343883),(1337,132506251026447),(1338,16712007864),(1339,120960977674442),(1342,85765866831899),(1344,85768014315547),(1345,1013430323420307610),(1348,124806650757288),(1351,103367622207080622914215958),(1352,12765664862997775466555),(1353,1630433370859986986),(1354,10552551008594010005558),(1356,16711999657),(1357,11437499272096421175318),(1358,91282754871981364071415822),(1359,98967590600728),(1360,927840490828922958),(1361,1035941169227751463),(1364,123314123386405015691821122),(1367,1053928081825685531),(1368,131956025983003),(1371,1116971876250738704),(1372,1396163716999208998),(1373,14631010331),(1377,1819518574713471015),(1378,1008919572671488015),(1379,282270278373169389826809610246),(1381,109412398870107956040917039),(1384,117654254460986),(1385,108203325476538538166509615),(1389,14351864159359312551942),(1394,123709554950301),(1397,136353803870266),(1399,123709756252314),(1400,119856431841313),(1401,9298140911124588765262),(1402,1080977167783157775),(1403,1134992876326101017),(1404,15052930516600733884422),(1405,8264992619920727711840),(1407,1013430327178428573),(1413,11437526291494759424041),(1414,767614100285683728870908674075),(1416,203417369329699),(1417,1504261105521385486),(1419,1053928084376207393),(1426,91277847448039477437923375),(1427,1932087675817869326),(1432,10551893424772149936153),(1433,100953386305333496042348558),(1434,11437526291493953937430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209542 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3a01dc03b137d 0x1d0a07cc6af0256 0x1abc07c8133025a 0x7e404b41398252) (w 0x441d68042849f 0xb7c3a483350e82 0x282c1ab835b0e8e 0x17942fc85f30692)) (q (w 0x1d443768745040e 0x15c1b686af0272 0xc2c39e83390686 0xc4400e86a10e9e) (w 0x1a2a021c34101f2 0x10e35780430262 0x10c07c812915c9 0x10c09987428087))) (q (q (w 0x4fc57240438d5e 0x4e614083ea81f3 0x1ce402183490605 0x2a0c06a822285bf) (w 0x1d0402181410692 0xdfc4f042df85be 0xb7e16f835b878e 0xeb60568a5f0691)) (q (w 0x48c1e4c82b03d9 0xa4e1408292887b 0x82a225c3d90e81 0x115620d844f9036) (w 0x5ba213c4270f5d 0x112c39c416f88fa 0x115e50081768897 0x7b2232c0590755)))) (q (q (q (w 0x4bc3d1447b8b4e 0x78c0eb447d8dae 0x45c421854102c6 0x9dc0db81d488ff) (w 0x12c2240c25d0436 0x65c242c3fd1586 0x170424082610522 0x5ac0b485430c2e)) (q (w 0x904073811501c6 0x164c10184650386 0x238c0f685510b4e 0x247c258448183e6) (w 0x185c10d821f11b2 0x65c0ce854308fe 0x44c1eb82d90696 0x238c24080bf0172))) (q (q (w 0x7b40f985930b4e 0x26c14741138406 0x26e12283550142 0x1cf408381c10e85) (w 0xdac4b482a70582 0xc9416780890086 0x88a050c27b06da 0x35405080ad0086)) (q (w 0x25a050c089073a 0x27c20381c18686 0x14405086ef0132 0x1460448325073a) (w 0x14204cc4c9049d 0x35413f409f8682 0xee42028743129e 0x26c04480430c22))))) (q (q (q (q (w 0x101c0568051074a 0x28c40c40a1813e 0x22404f80a10136 0x19cc41587568143) (w 0x2b41d280430332 0xf043678273080e 0x14404f83bf0ea2 0xfd41ba81ac843f)) (q (w 0x10c39c821f0992 0x108420383a50112 0x26c20283b90e86 0x284028809f045e) (w 0x96204fc34900a3 0x15c3a1836d0086 0x87e47181f28143 0x27ea117c8330f01))) (q (q (w 0x11bc15a42458762 0x9ee429820a849f 0x1c4209fc13f15fd 0xe3c0c743558486) (w 0xdd607589c4831f 0xe3e34a868d1196 0x1d6c1bac3750c3d 0x284410343b18f46)) (q (w 0xc1c167818e87eb 0xa61d480210052 0x1da20c7c1030191 0x2a6a240c9ed0052) (w 0x1d043ac89d506aa 0x152c30480cb0902 0xe3c2b4856500ce 0xb3c05688cb0762)))) (q (q (q (w 0x1bd41b08021060e 0xc64064809d018e 0xcf418b89210036 0x1d6218bc18f0676) (w 0x1bfc3d286b90efa 0x27dc01483b30ede 0x2b4111827d04b2 0xb3c05683b10026)) (q (w 0x31c1b08021060e 0xa618c80c9013a 0x1c1c41f84610a3d 0x1e8c4ea825886ab) (w 0x9641ba8950871f 0xe3c18382cf015a 0xa41aa83b10042 0x841868307059e))) (q (q (w 0xcf418c80ad018e 0xd7c1b0833b013a 0xa619083170192 0x112190c0eb05b1) (w 0x24b4094832104d2 0xcec19f863b0e0a 0x63c0148043013a 0x24f442f83948643)) (q (w 0x1143ad826901d6 0xb3c19087a3141a 0x10c0638021060e 0x27418c80290252) (w 0xd840c7833b067e 0xd8418b87ef0192 0x8606483290192 0x31a014c3290191)))))) (q (q (q (q (q (w 0xd8404e82f30b3a 0x63401080c90052 0x1743524021813a 0x1a3c34c86870d3a) (w 0x278400440298d1a 0xcec00d83f70252 0x3241af80ad0616 0x109c3b340218042)) (q (w 0x31e07583aa813b 0x32600d89670755 0xc9a0c6c0b71669 0xab41fa80910e16) (w 0x69c111803700e6 0x1dac13d85d48123 0x9ee0cf8390831f 0x1d4c150829d0036))) (q (q (w 0x18440108a5e85e7 0x24a2190c381062f 0x1342193c29f0542 0x3ac06183951142) (w 0x3bc18b876f0eda 0x28c14f829d046e 0xa6c0c782f30ee6 0xc9a0c7c721053a)) (q (w 0x63e3a9818f043e 0x87e4b280ad04fd 0x1c840b5844f083d 0xa8414d818f0ee2) (w 0xa6e05180ee831f 0x8ce0518233062d 0xc5a10fc3a5043d 0x63c39d429d86fe)))) (q (q (q (w 0x28c0038284831f 0xcb43078230800f 0x1c0f080a3014a 0x1c051870e800f) (w 0x5341758274800f 0x56451b84510056 0x28ba015c0a3091e 0x46c081802b0612)) (q (w 0x71400382b100d2 0x46e05182848057 0xc14177402b8056 0x1c158802b0016) (w 0x148c14683f68057 0x8dc107802b01a6 0x16c435402b8146 0xc14082405b846e))) (q (q (w 0x1e00380a3044e 0x99c1848283007d 0x1c231805b0146 0x3a409140078056) (w 0x2cc111402b80de 0x186c1ce403f8d76 0x1b3407a405b8652 0x26b4090406f873e)) (q (w 0x2ae401b8ac681a7 0x169c20086710482 0x72074c18f1056 0x3d615382bb0392) (w 0x4c43df83110d49 0x296a0a6caf70266 0x40c1b241c5846e 0x1fea0f0c2370393))))) (q (q (q (q (w 0xdbc01b80e50032 0x7c0d3822307ea 0x382107c18f0636 0xdcc06540e18862) (w 0x81c2f282fe8463 0x9c160831284cf 0x28b41764027838a 0x9d60618222838b)) (q (w 0x222c04b84c90331 0x1d5c3d6856703f2 0x2102146c2730186 0x9a4130429f866e) (w 0xb0657a83aa8543 0x682175c2110445 0x63c29f41a1831e 0xe0c7800285db))) (q (q (w 0x1512177c18f0a85 0x63c07642f3831e 0xa960c782a481db 0x173a182c18f1119) (w 0x63c29c4327831e 0xcb60c7853c8653 0x133a19bc18f1029 0x63c45c433b831e)) (q (w 0xe60c78038867f 0x1442157c18f055d 0x63c4214355831e 0xdd60c7885686bf) (w 0x23a1c7c18f15b5 0x63c554408f831e 0xe9e0c783a68763 0xb2a02ec18f00b9)))) (q (q (q (w 0x63c03242cb831e 0x2be0c780ae80cb 0x11fa1bdc18f06f5 0x63c089441f831e) (w 0x2460c780908227 0x18c40c7c38903d9 0x70a1c4c74b0036 0x267a04cc1e70132)) (q (w 0x4bc1c941e781fa 0x109e174839a8727 0x113e061887d0801 0x11463a588bd0e85) (w 0x10a2014c0290d3d 0x87c34b892f00ce 0x574247830d1112 0x25940fc820d015a))) (q (q (w 0x22442c83bf0102 0x29b40d58051064a 0xba400580dd08d2 0x3cc02780d50036) (w 0x1a6a040c4270092 0x27c434e83cd04d6 0xa9c04d82070a9e 0xc1c1848889058e)) (q (w 0x3541748005061a 0x1014213804901e6 0x1a32002c01b0102 0x27c44ca869d0882) (w 0x6c103854f0246 0x101404d879a82bb 0xb8210fc4270102 0x29341c885db08e2))))))) (q (q (q (q (q (q (w 0x1d2c2a4873905e6 0x2ec37689e90e92 0xc960fb893f0186 0x11b413483bf0a49) (w 0x1ce452682650ea2 0x27a43a48549014e 0x7b42a880f301aa 0x20421381f7127e)) (q (w 0x2be413542658036 0x10ac0b582f30866 0x11043b1875f0de2 0x2e405986c104d7) (w 0x48c00a832504ca 0x7cc111854f12be 0xe1c17d821f040e 0x1400d80d5006a))) (q (q (w 0x1b42132c4270102 0x30c23280338066 0x3541328043003a 0x109c10f80f30036) (w 0x9ac1028240864b 0x1d7c3b0807102d6 0x7b42d384650756 0x107a214c1f312be)) (q (w 0x1d8436f81df00fe 0x9ac19887090f86 0x10a405c80bf022e 0x15444af8325069a) (w 0x87c0f681f30b26 0x141328043143e 0x6c01a82fb0102 0x1621380f301aa)))) (q (q (q (w 0xd621380f31419 0x3cc01a830b1399 0xa3436f4035884e 0x1fe1eb87490fba) (w 0x15543ad88a90ed1 0x7e42e2850300fe 0xee41a08347012e 0xa144698421074a)) (q (w 0x6c005810d1256 0x7418380f301aa 0xac401a804912c2 0x14213804f05d2) (w 0x1ce448d82d6809f 0xc6419e844f0a92 0x35400d892b077e 0x7401a8307054e))) (q (q (w 0x124174800512c2 0x9cc16b407f884e 0x152436787390ea2 0x1fc13a80818036) (w 0x7401a80f301aa 0x124174800512c2 0x80c3d6407f884e 0x9fc36c875b0f7e)) (q (w 0x24ac4128859074a 0x354061844f0632 0xd418382a701e6 0x1fc4b0801d009e) (w 0x14213804905d2 0xc2c4ca843c809f 0x105c27e874e822f 0x26e402781170e86))))) (q (q (q (q (w 0x1fc06e84211426 0x2584183801d006a 0x109c06a8049000a 0x2241ce400585d2) (w 0x18342568096806b 0x71c0f981f910f6 0xddc19c834301f6 0x1a843f480f90f42)) (q (w 0x4c457b86a50ea2 0xfda024c6c9029a 0x12b41ac404f8772 0x2dc07d81c3040e) (w 0x4cc118407f849a 0x1eba05bc1e50c12 0xb740bf40dd8606 0x98401e8262822f))) (q (q (w 0x53648c878c807b 0xea4103885102e5 0x20920b9c6c90d72 0x14a0bfc3190782) (w 0xad2029c0a30946 0x2c9c103421f8596 0x35409d4231855a 0xbfc17a827c84cb)) (q (w 0x312135c2070bca 0xe0420140c5865a 0x2364066824084eb 0x107a066c5a70406) (w 0xd2c2c9826d033a 0x44c23281ed05b2 0xc34082427d8086 0x1b0c4b584830356)))) (q (q (q (w 0x3ac22086c104fa 0x6bc0f5801b0d62 0x1ae435486bd0086 0x9e4017410581fa) (w 0x6be1618a9f04a6 0x44c13e827105b1 0x95414c42538086 0x3ac129427d83e2)) (q (w 0x1b0c00d86b104ff 0x1aa435e8105035e 0x41607e86f50d72 0x1ac4364804703ed) (w 0x9d2023c2690502 0x24b41f18025020a 0x23844e041058266 0x7c40238298835f))) (q (q (w 0x1b2c36440478d72 0x1b0c11986c101be 0x11b411386c08467 0x11e40ad8b13059e) (w 0x1afc11986b500ea 0x81c31e85e50b4a 0x6c0ed86b903ca 0x9e401786c30532)) (q (w 0x943638047153e 0x1bd408281af0252 0x11e09983e3125a 0x25a0adc1391259) (w 0x2b4a110c22d0442 0xa0c36186bf07f2 0x2a7c0c8830d122a 0xc6450c84570442)))))) (q (q (q (q (q (w 0x1ac42728665059e 0x11c37a892d035e 0x1ae40ad86c90752 0x17cc00d83e3004a) (w 0x4a40f9895f040e 0x10c09981050d8e 0x42c18c8264844f 0x2062085c22b0442)) (q (w 0x6440c483510206 0x44360810b153e 0x81c1b685e50be6 0x89c35a807702e6) (w 0x24b408281af0252 0x1b241d480470dea 0x4cc01286b902b6 0x46023828907c6))) (q (q (w 0x3ac10183a90abd 0x9a414086b10d92 0x43c05f8436808f 0x3ac36386a90d7a) (w 0x42e129801a8207 0x1b0c00d827f0c75 0xf8c35486bd005e 0x10c496804701fa)) (q (w 0x1aa435e810a805f 0x3ac008892d01fa 0x4cc1f180250d72 0x40c18686b48217) (w 0x1b0446186c90752 0x42c361801b0882 0x24b402386f501d6 0x4401782430086)))) (q (q (q (w 0x9435c81050d8e 0x4631d813307c6 0x1502012c0db0d75 0x67425883290822) (w 0xbe0a38203032e 0x93402640478e2e 0x65c0ce8374809b 0x7b42a8826305ae)) (q (w 0x40e497823e81b7 0x2243d182290089 0x8842f9831902a6 0x8ac3ad8437040e) (w 0x40e0518102808b 0x172c13c80450531 0x2cc3de81af049a 0x270457d4045804a))) (q (q (w 0x10dc13a41058532 0x1d6c02281050486 0x4401280b30252 0x96c03240458086) (w 0x289408b81d50372 0xfe43c08ac508b6 0x24bc0b48425122a 0x169c2a88935047e)) (q (w 0x7b4105854f0b26 0x1d6c0cf80f7040e 0x1edc01280b30f66 0x6440c482550036) (w 0x1012082c1790486 0x7e43dc80a507b6 0x1ecc38080f700ba 0x1ee2085c7bf0f6e))))) (q (q (q (q (w 0x1c0402188d700ba 0x43e3df87b70f66 0x43c07b82030215 0x41414c875b0502) (w 0x6c00880430252 0x40c0524105808a 0x9340fc82030b4e 0x2cc3de80f703da)) (q (w 0x43e2178a748207 0x25423684c9030d 0x43c20d40959482 0xfe405187b5125e) (w 0x7cc336895f012a 0x7e410187bf03ca 0x27640f6409582b2 0x25454c810f925e))) (q (q (w 0x94059801b0206 0xa0413480430022 0x443ad81290532 0x63a04ac105008a) (w 0x10dc1a88103925e 0x90c0c881890eb6 0x2cc0228105012a 0x6c00880250086)) (q (w 0x40c00d40458622 0x40e02e87be812b 0x9c082c7b701be 0x10dc3d98701012a) (w 0x7d400d87b90eb6 0x45e0f581f10b96 0x1c043db84390205 0x1502081c7b90f66)))) (q (q (q (w 0x94c157838f032e 0x54e02181130406 0x54c1b380270899 0x93412487bd0206) (w 0x1c0407e8013022e 0x84c05987b90f66 0xc443ad85cb04f2 0x1140fa81f103d6)) (q (w 0x10c00880250036 0xd9c035844c8027 0x7b40b480cc804f 0x1ef4081802702a6) (w 0x94021824d0492 0x6c3dc87b30e02 0x9e008875b0426 0x1ee43d987010209))) (q (q (w 0xd84189406b8eb6 0x254035804b03c2 0x4c0bb8027086e 0x172c05982790eb6) (w 0x7d40f881eb0622 0x9402180fd008a 0xeaa009c01b0022 0xc2c36980751576)) (q (w 0x2cc00d8a610772 0x2834094812b0086 0x4600880250026 0x4437a83c71399) (w 0x4a400886f514c2 0x119448383aa8023 0x9e21f87b68027 0xa2022c9850f71)))))))) (q (q (q (q (q (q (q (w 0xa7c3ad404b826a 0x3541a5406b8f6e 0xda419c836a812b 0x40e09986c0819b) (w 0x4161118a630275 0x16b4138816f0549 0x66208bc2510b56 0x45e08b821b043a)) (q (w 0x4ae1828575056d 0x1d820acc0730675 0x1d243608103069e 0xa9c043415b8f52) (w 0x8411f83630486 0x2cc1204021815a 0x169c3b0809b0406 0x1f340b5815b03da))) (q (q (w 0x1b043a48321080a 0x2dc36040878036 0x2cc2043c0870f32 0x1d2408182070a9e) (w 0x6c04387870d82 0x1f6c1be80fa810f 0x2de3608749010e 0x7941be860907cd)) (q (w 0x1b0404387db0206 0x396072822282b7 0xcda0b7c18112b9 0x3720b9c0bb06a6) (w 0x88a05ac377016a 0x37616f87411502 0x15fa043c0870f6d 0x1e8a0bbc17105de)))) (q (q (q (w 0x16d434641899002 0x64606189d6831f 0xec405d80c105e5 0x67612c820f05a2) (w 0x6be0a3814503b1 0x1c940ce803b07b1 0x81c2f987430e72 0xc6c0fb88fb1622)) (q (w 0x100410781888077 0xfcc588803b0186 0x81c0fb854f11f6 0x1b3a01dc01d0636) (w 0x30c35b87430726 0x67655d801d0446 0x61a0ecc0c3013d 0x5cc1d841e1843a))) (q (q (w 0xbcc30c41738bca 0xb43af41f587fe 0xaf43e4402d8f4e 0x83e02e87a88417) (w 0x1d0c36783930e81 0x89e1b683de8427 0x166a114c21105bd 0x22c115c20906aa)) (q (w 0xa9c331422d842e 0xdb418b85548467 0xb2400c812a8493 0x28941fa801f024e) (w 0xe5417a81ed1056 0xcbc18d82070be6 0x1a62368068824f 0x96441585e5044d))))) (q (q (q (q (w 0x46a095c1ed040e 0x28c0dd810d07e2 0x1b3c06c8222844f 0x1034207899c84a7) (w 0x98e391819084ab 0xd2132c3c314cd 0x6b411183a501aa 0x2241b689cf015a)) (q (w 0x2fc0924275862e 0x9fe147801c84f3 0xa0e11180d50741 0x564111428d86e2) (w 0x2e41794159834e 0x9020acc159017e 0xc444b3429f84be 0x81c2a7812505fa))) (q (q (w 0xbf409f8966854b 0x496103854f024a 0xeec15587e70449 0x29dc07982f0827f) (w 0x3ce1de83f71506 0x1f6c3f08acb0fd1 0xaae0788942844b 0x7e430683190381)) (q (w 0x30c10381c30bf2 0xbd433d41c186da 0x541978a910176 0x66c23b845a802b) (w 0x66c0dc845a8177 0x2b4061827e8337 0x74e20281d28373 0x7260e98a470391)))) (q (q (q (w 0x4120e9c3d10e8d 0x4161d4864506da 0x9fe208840f030d 0xab4118838d06b9) (w 0xab6086839c8463 0xeda158c3bd01aa 0x18f215bc60504d6 0x9e212ac25503ca)) (q (w 0x38c19f407380e6 0x6fc461427981ce 0xaf61d88258837f 0x52c38488790e31) (w 0xfc41ce42c3828e 0x8443cb42c9850a 0x50457242cb93c2 0xdfc16ec2110f2e))) (q (q (w 0x6a174c2070a9e 0x7406182f191ba 0x81c2a782e905eb 0xfdc1e2875085d3) (w 0x1b3c54a81bd05ff 0x15c3a0873d0e72 0x153c174874f05be 0x6f60f282070cda)) (q (w 0xb2a174c3110655 0x1dc103854f06fe 0x153c1784077837a 0x7406182cb840e) (w 0x6a03bc07705e3 0x1cf439c87490002 0x1c03b80018e82 0x5da03bc413037a)))))) (q (q (q (q (q (w 0x6a0bbc17d028a 0x5320dec211054a 0xcb42be8171059a 0x6440a2801702fa) (w 0x88c2a5803701c6 0x80c0e181f3034e 0x29a403f41718186 0x740b887670d62)) (q (w 0x13a0b8c413037a 0x1ce4103854f152a 0x5c4152c0570e7a 0x259c21e417180ee) (w 0xe74051833501aa 0x6c044809b0772 0x2bba0b8c07702e2 0x88c17e832581aa))) (q (q (w 0xcde0a1804e865f 0x7419cc0c3065d 0x1de03b801b02e2 0xb7c36780d90061) (w 0x1dc0b8c73d0e72 0xe0c16e40778036 0x1dc103854f05ea 0x6c40c9875085bb)) (q (w 0x19b42f9855101e2 0x79410381ed05b6 0x1ce416f86cf0e82 0x217ac07705ba) (w 0x104c17a800705ba 0x476044811c8003 0x13240ca8069030d 0x28c0ec824b01a6)))) (q (q (q (w 0x218406c80a704e6 0xfbc4a185671116 0x1aba034c7390d9e 0x1d2c2a483490202) (w 0x64c0a782950d16 0xce416f80690ea2 0x1dc00d811d003a 0xe1409240698002)) (q (w 0x6f400e80c30036 0x1a4152800100ee 0xb3400d40018002 0x6c21d8a3880d3) (w 0x41203bc2070a9e 0x28e435d86c901d6 0x2cc03b86b4814f 0xe9c35840778596))) (q (q (w 0x1bc43ae80e505e6 0x25d4103854f0056 0x1d6c3ac875500e6 0x81c2a7800100ee) (w 0x1de018801a8057 0xac069c7250e7a 0x1d6c10180f68057 0x1c7207bc00101cb)) (q (w 0x7a412a805d076e 0x23f44208163036e 0x165413382e50522 0xe3c07385db0c0a) (w 0xc413589430676 0x40600d8075035e 0x4ac304854f0b26 0x80c0f2820703da))))) (q (q (q (q (w 0x7435880bf070e 0x3dc01580c30166 0x4964cd80f780d2 0x80c092814d0385) (w 0x1da07bc0f70eaa 0x3dc015828f01aa 0x1ad405680c3003a 0x53e03481258166)) (q (w 0xa3400e83c10069 0x1e0411180d512f2 0x3dc092814f0f1a 0x40201ac02b0002) (w 0x79430483870406 0x153c03981ed0b26 0x1ac400e812b040e 0x406180b30d76))) (q (q (w 0x5dc12040738056 0x3de1018a9b01c6 0x2a82039c07300d1 0x9a414c827d00fa) (w 0x7444e0813d04c2 0x90c00b80f712ce 0x2a6c120803712f2 0x80c4cd81a70446)) (q (w 0x152c2a880730eaa 0xd420981f303da 0x30c08e801c80e7 0x1f603980350056) (w 0x1d6c3df80931499 0x1d403e81a68127 0x8bc141407d8036 0x1e044cd811d003a)))) (q (q (q (w 0x401a807300fa 0x244c00d40358056 0x28439e8369054e 0xd2405682070bca) (w 0xd439e8069006a 0x1f6443825880e7 0x964166826b02e5 0x7400d83ef040e)) (q (w 0x1d14376807300a2 0xac01a87430e7a 0x240c00e40018002 0x4015c0ad0186) (w 0xdb412c8188806b 0x1ac2039c317053a 0xdb400c807f01ee 0x17e40a08ae508d6))) (q (q (w 0xdc0f9854b040e 0x105200cc9451576 0x74111818906e2 0x6418588ca8203) (w 0x2514039801d0202 0x81c0d382230a9e 0x6601a80010826 0x1a5c058830d0315)) (q (w 0x18c033890f053a 0x6c12c81a70576 0x406000831706da 0x4761b683370589) (w 0xc6418480d70051 0x39408e860d0616 0x17e403380d513a6 0x410381a70446))))))) (q (q (q (q (q (q (w 0xd400c8101003a 0x16bc12840d78036 0xa440b783550436 0x2a6c071819f0e2a) (w 0x15541b883730406 0x56c12c83e3003a 0x152c2c980d513a6 0x7cc0f681a70446)) (q (w 0xd400c81010002 0xec200cc0d70036 0xcec3d581cf05f2 0x90c00b867701ee) (w 0x1bfc1b68a9b0322 0xec20a81890eb2 0x1cc00e83f3121a 0x69c1118797006e))) (q (q (w 0x417d84130056 0x152c103854f03ca 0xae00c81f311c6 0xdb41c182590d75) (w 0x30c059801d062e 0x1f6201ac0190002 0xdec14887bf04d2 0x1c043d9801b0406)) (q (w 0x6a01dc0870eb6 0xd4486830b0012 0x94206bc0010032 0x5f410d83290b52) (w 0x38c0c88291028a 0x2b44072c2031536 0x9641b9801b00e2 0x7406b80870076)))) (q (q (q (w 0xdc06a89d30642 0xac01a81a70446 0x6427581f30a96 0x2841d640198002) (w 0x962015c0190002 0xb7c3a186af06e6 0x153c01587570d9e 0x28418b801d040e)) (q (w 0x6600080190e72 0x405689030691 0xd618187408057 0x3640868a4b0d9d) (w 0x1ce400c822301aa 0xac39c80350056 0xe441fc81ba8057 0x274c167815b033e))) (q (q (w 0x420080d50736 0xf2400e80190056 0xa343b3403b8036 0xac00e80c30076) (w 0x1edc0af827a8077 0xcec4e982cf0c32 0x100403880d50736 0x6c1e487010ce2)) (q (w 0x6401580010826 0xa206bc03b003a 0x3de18583090812 0x100403380d513a6) (w 0x7401580010ce2 0x4061e480190036 0xec08080d70eb5 0x1ef447f80988077))))) (q (q (q (q (w 0xdb414e802b04ea 0x2244e780ad062e 0xee01d80010032 0x93407a81610389) (w 0x152c35c8377031a 0x418187af03e6 0xac00e80c30076 0x86400b808e8133)) (q (w 0x29a40e380fb031a 0x88c2a580370d62 0x2643b381f3034e 0xac00c801d0186) (w 0x5c2228316802f 0x2cc01240998002 0x940398222804b 0xec00b802b0132))) (q (q (w 0xbcc4ed40178002 0x24fc0cf8a150722 0x2434424403b83ee 0x38c06c803b010e) (w 0xf52039c2cf05f6 0x7441c8810d07f2 0xb3c03980e90ec2 0x1c406a839b13a6)) (q (w 0x69c11181ed006e 0xac00084130186 0x6400b801b070e 0x64190801c8033) (w 0x2b4200cc0170002 0x9641b986b901d6 0x88c55d890d0312 0x5c015801d0186)))) (q (q (q (w 0x400b83210032 0x5e1da878c8003 0x44216882301e9 0x1aa00cc0010086) (w 0x62015c8410206 0x152c058819102c2 0x10c008801d03e6 0x18ec3ad40198002)) (q (w 0x660008019006f 0x10b4027836d01e9 0x2c4094819102c2 0x4400e81f30a96) (w 0x1ae00c80010086 0x132c1b680fb0d61 0x1ac3b38769009e 0x10c0948019027e))) (q (q (w 0xc6c1fd40198002 0x30c15380f507ea 0x1ce058826280d7 0x2663ac8249003d) (w 0x152c061806b00e6 0x10c008801d03e6 0xa9c23540d78002 0x81c2fc80c301d3)) (q (w 0x3ee0218011003a 0x7c55d836d15c9 0x1cc00fc759024e 0x641f980d701f6) (w 0x104c0f9854b11c6 0x7402180c30252 0x6600d80010022 0x8744a7802f0129)))))) (q (q (q (q (q (w 0x5a40b18319063e 0x238c0c884b50962 0x80c0f981c30a96 0x1e443240738186) (w 0x1a3407a890f13a6 0x9243ad8813026a 0x13a03cc3870086 0x35e09480959426)) (q (w 0x4400e807300f1 0x3bc1fc80d70086 0x6600c801b0002 0x740f9854b04c5) (w 0x1e600080430022 0x1e8c10e812f02a5 0xfe400684b10f56 0x5140b4816300f2))) (q (q (w 0x30c10181911536 0x7cc47183f30a96 0x40218011003a 0x30c035809901af) (w 0x4008801d0086 0x81c2fc80e880d7 0x11940f381528133 0x3425887ab043a)) (q (w 0x58c04c807907f2 0x64454d814502d2 0xfcc2a580c30406 0x4400e81f311c6) (w 0x1ac00f80010086 0x104c0f988e307e6 0x7402180c30252 0x6c00c80010022)))) (q (q (q (w 0x39c06780e4801b 0x21c216844101ea 0x30c54d84eb0162 0x152c0c8816902c2) (w 0x10c008801d03e6 0x3bc1fc80728033 0x10c008801d0032 0x401b801b0002)) (q (w 0x40948419001a 0x45c0894019801a 0x1e8c09783e506de 0xfd4067831b0f56) (w 0xa9c07a814502c6 0x30c06b81911536 0x79433684eb0036 0x7cc47183f30a96))) (q (q (w 0x4400e8019001a 0x401b80010086 0x1da412286d0803f 0xeac2f980590eb2) (w 0x243455d80c3040e 0x3400c801f1272 0x4400e81290036 0x1ac2006c0010086)) (q (w 0xba00cc68d0262 0x238c0ea884107fa 0x7e0f6859303e6 0x76c0e582a10531) (w 0xff410e84b0805f 0x18640178841003e 0x6440b481630676 0x164c2a882430082))))) (q (q (q (q (w 0x454071854b11c6 0x4c0f981ed0386 0x30c09484130406 0x4008801d0086) (w 0x401b801f801a 0x1fc35840598036 0x4400e833706da 0x2634180406b8086)) (q (w 0x1ce46281d7034a 0x1d8c3aa805900d6 0x79431e801f120e 0x7b42c982070bca) (w 0x1ac2035c00d0002 0x17e40358759151e 0x7402180c3040e 0x7c3b380010022))) (q (q (w 0x1e61c2833680d7 0x2aea039c0730ec5 0x164c03986a100f2 0x81c0f6863d0bca) (w 0x241c035801303ca 0x10c061801f0eaa 0x340008011003a 0x1212006c01b00b2)) (q (w 0xcec0cb82ef0c32 0x47c01e826101c6 0x7cc471820305b2 0x5a40a281ed0aa2) (w 0x119408a86588027 0x6c009c02f0026 0x164c2a882430322 0x7cc0f681c30a96)))) (q (q (q (w 0x4400e80c30252 0x420980430406 0x3ac3828188803f 0x16637a8000807b) (w 0x1ae000801f006d 0x15442c981290025 0x30c0e1824303da 0x7cc2a581910406)) (q (w 0x4e0218011003a 0x1ac4098830f0d19 0x7c006806b00e7 0x42c12b400d8002) (w 0x13240d1803b016e 0x70c1f580970402 0x90c14482210b8a 0x1ae08187b6803f))) (q (q (w 0x7c14c826907da 0x4341138399059e 0x3541d5807100da 0x104c1e0823d055a) (w 0x7402180c30252 0x3400d80010022 0x2a240548082803f 0x4341e0823d050a)) (q (w 0x7c0f881eb0516 0x1542d0401f801a 0x5a41ba8065071e 0x23f436d817b03be) (w 0x364073804103aa 0x7cc2a580c3022a 0x740f685510b26 0x255a02ac19f0022))))))))) (q (q (q (q (q (q (q (q (w 0x2941e983f91596 0x9c02a83d703f2 0x24fc00d801f008a 0x10c006829b03ee) (w 0x99401d401f8002 0x1fb40b481030096 0x39c071802b153a 0x164c00d80d5022a)) (q (w 0xa2013c88903da 0x9c1d580670272 0x6c14d801f1112 0x7402180c30826) (w 0x7e00680010022 0x27dc02087a5041d 0x30c08a80eb1562 0xec2013c011003a))) (q (q (w 0x293407a840f05ee 0xb3c0af83070126 0xd54179803b0c2e 0x104c1eb81490402) (w 0x1c403181f7127e 0x12e06183ab00da 0xa641ba82430b41 0x76c0f181df02d2)) (q (w 0xac47e87a50502 0x3ac0738ab1004e 0x7cc2a58129022a 0x4400e81ed0b26) (w 0x12a032c06b0086 0x7402180650272 0x3400d801f0022 0x293203fc00100d6)))) (q (q (q (w 0xd5430b815f00c2 0x12c0a4820104d2 0x2aec32183e90756 0x1ac0cf807f08fa) (w 0x6c00f80c30826 0x24fc0f68551001a 0x10c008801d03ee 0x5d437d401f8002)) (q (w 0x28c4e08a4108da 0xc4c21780f5141a 0x90c0b0802f06a2 0x2940fc85a10482) (w 0x152c2a8801f0146 0x7940f981ed0c7a 0x7402180c30252 0x3400d80010022))) (q (q (w 0x103c182401f80b2 0x116452682a905a6 0x18642f7815f0cc6 0x5a401d838f0676) (w 0x39c071804111fa 0x1ac0cf80c3022a 0x7b42c982070bf2 0x4400e81f7127e)) (q (w 0x1743c7402f870e 0xb0451282c30f06 0x1ac061802f0097 0x4400e82070a9e) (w 0xf0c02a8044805f 0x5a401d82cf073e 0x45407380e311fa 0x1160f6859301aa))))) (q (q (q (q (w 0xeac51286f91589 0x104c017804500b3 0x6c00f800d0186 0x74103854f00d6) (w 0xbe00080430022 0x153c06180270095 0x12e008801d040e 0x164030c0651575)) (q (w 0x30c103854f005e 0x4008801d0086 0x89c017c01b003e 0x29642ee4065801a) (w 0x11e448982cf054e 0x6c08a81110312 0x1774005811a80ff 0x19d409d82cf0632))) (q (q (w 0x17cc051878f15e6 0x162005c77f040e 0x81c2a785e500fe 0x4400e80430186) (w 0x28c00d801f0002 0x7e032800d005e 0xec167810d0745 0x39c07188fd02d2)) (q (w 0x1ac20980d5022a 0xc1a017c1ed0b26 0xc16785eb0466 0x1b40a482010076) (w 0xeac1eb806300e2 0x19610385f90186 0x6c2098387005e 0x4400e806b001a)))) (q (q (q (w 0x1a5a03fc0010086 0xc3407a86990762 0xbcc16782d5060e 0x19c0a482010076) (w 0x194031807100da 0x30c20983ab07ae 0x4400e807f007a 0x6c00f800d0086)) (q (w 0x162032c00100d6 0x3400d80c3005e 0x4400e82070a9e 0xbe03280010086) (w 0x18640f4815f0335 0x5a41c7833b0b2a 0xac47e813502f6 0x30c08a81890082))) (q (q (w 0x24fc0f6859300d6 0x164008801d03ee 0x81c2a78065005e 0x7402180c30826) (w 0x124400680010022 0xa1a015c01b003e 0xfec14c80eb04d2 0xc4c22380f500a6)) (q (w 0x904121816106a2 0xa5c05281f90386 0x7cc2a580c30252 0x7c00680a3044e) (w 0x10c008801d0056 0x2c562402f8002 0xbc01e83ab144a 0x6fc11382070a9e)))))) (q (q (q (q (q (w 0x30c00d802b0146 0x4008801d0086 0x401b801f001a 0x2b2c25782248017) (w 0x209c02489f307f2 0xdb407a83850382 0x6c0948409009e 0x4400e81f7127e)) (q (w 0x19c07b401f8086 0x10c06180270756 0x102400d8011003a 0x2c0068001003e) (w 0x287c02a8b16803f 0x4a406480d51506 0x6c008801d0186 0x289402e8aae8057))) (q (q (w 0x17a410580490586 0xeec1de836d143e 0xac19a8079066e 0x197400d800d0186) (w 0x2c103854f03ca 0x40218011003a 0x28943c3402b803e 0x153c06180270096)) (q (w 0x9e008801d040e 0xbe55d8a250bd1 0x7c0158027025a 0x4a400d82070a9e) (w 0x4400e80430186 0x177200fc00b0002 0x2a0c52182c9072e 0x9e00380a3077a)))) (q (q (q (w 0x9c4e68237066d 0x4094801f000e 0x2bc200fc00b001a 0x30c1878a73018e) (w 0xc240118011003a 0x3400080430036 0x1a00fc00b003e 0x2c006801f044e)) (q (w 0x7e1858018800f 0x8e0058001000e 0xeec07f856d0ed1 0x2a0c42686d1074a) (w 0x1d62015c0d50252 0x241c512802b1626 0x30c00d80230eaa 0x79433680070ec2))) (q (q (w 0x2c10385e50a9e 0x40218011003a 0xca011c0070ec6 0x40948023004e) (w 0x1cc003800b001a 0x6000800b000e 0x1d2c2a488790ea1 0x1eda003c9e90e92)) (q (w 0xdec3ea400b82b6 0x2c340a2816b0f82 0x67c00382030882 0x7b42c981f30a96) (w 0x361e1889a800f 0xb3c00683bf00dd 0x27a415a845f08da 0x7dc49f819f0e8e))))) (q (q (q (q (w 0x8e0028001000e 0x3434d805f0915 0x5ac36e87f30786 0x2c3406a80d90c62) (w 0x67c01182030882 0x7b42c981f30a96 0x2a013c001000e 0x4f434d40238046)) (q (w 0x18c40b586dd0fe6 0x80c2208b0d01b2 0x2c0cf80270046 0x7b42c981f30a96) (w 0x3436740238002 0xfbc15a894308da 0xada013c19f0e8e 0x2a8c0ac871d00ea))) (q (q (w 0x39c0a2892f0c62 0x80c2208b0d01b2 0x18240cf8023004e 0x152c103854f03ca) (w 0x141c0f6859303e6 0xe1c000800b000e 0x4c0b581908047 0x4e008801d0086)) (q (w 0x7fc13b82ef0b81 0x6d4038806d0116 0x3f4181864307da 0x1d04392844b056a) (w 0x67c3a386ed0426 0x152c00981ed0aa2 0x2c32013c00103e6 0x80c220864311d6)))) (q (q (q (w 0x141c0098023004e 0x152c2c98551000e 0x67c00081f303da 0x35422440078016) (w 0x29f4040402393fa 0x11bc22e82cf0046 0x24fc003809b0ea2 0x2c0cf874b03ee)) (q (w 0x8e00084050036 0xccc13781370419 0x8c06f84170e9e 0x1c04d801d0e86) (w 0x8e00084050036 0x9e3e0805d0fa9 0x96c1ba827f0f95 0x5ac0f181df0482))) (q (q (w 0x39c1618027164a 0xce1b982508057 0xa340b789330b5e 0xe243f183550742) (w 0x67c015870d0f72 0x152c0f2866d0016 0x7b42a8859303e6 0x100407180d50186)) (q (w 0x81c2a7867100e2 0x2a4c1cf402b8036 0xdd2006c3c3001a 0x25ec01bc1e303be) (w 0x1b6c592816b0482 0x1c4015800d0dba 0x19c43ab80d501ce 0x67c01180c30802))))))) (q (q (q (q (q (q (w 0x1c04d801d0016 0x152c103854f0036 0x24fc0f6859303e6 0x8e000840503ee) (w 0x104015c0270f9d 0x8fa01ec19f063a 0x2c940b581db0366 0x524134802b0093)) (q (w 0xf408a83d707da 0x7b42c981f30a96 0x112015c0430252 0xf60cf8115063a) (w 0xec33182a305c1 0x1242f585d90ba6 0x9a400182ed065a 0x1c403681490402))) (q (q (w 0x28941d583d707da 0x10c061802b007a 0x152c2c980230252 0x7cc0f6854f0bf2) (w 0xe1c04d801d040e 0x1c0058001080a 0x8b41f640038036 0x1bb4225830307ae)) (q (w 0x1c00587250e82 0x172011c0030036 0x2ac44fb86ff0f4a 0x102c20d403b81d6) (w 0x257c0138037081a 0x67c159814903e6 0x1f8c08287aa804f 0x8e403680270f72)))) (q (q (q (w 0xf5c091801d017e 0x153c01d84010446 0x1c401b4027840e 0x5ac18e87a5161a) (w 0x3ac0738ab1164a 0x7cc2a5819f100e 0xdd201dc1ed0b26 0x2740b3840d0306)) (q (w 0xc640db827701fa 0x34415985c10cae 0x8d4036835504de 0x5240fc81fb0472) (w 0xfb409180b9017e 0x141c01d822307ae 0x19742a785f3004e 0x101401181e5040e))) (q (q (w 0x1c005819f0002 0x9da011c0030036 0x57c0978a4d08e6 0x185c2e087b50f9e) (w 0x24fc28383550092 0x804134854b0b26 0xac1d5814903f6 0xfb40f981ed03ee)) (q (w 0x10c03080c307ae 0x8c0948011003a 0x400d80070006 0xc8c25a40038016) (w 0x8e05980a6800f 0x9e3d381050fa9 0xcec2ed82e508f1 0x2fc4cd81af04d6))))) (q (q (q (q (w 0x164c10385e50232 0x90201dc0e703da 0xea01ec2cd1546 0x3bc01e838708a6) (w 0x152c10180030356 0xee000801b03e6 0x2cc01d80310d69 0x6c00180ef007a)) (q (w 0x40d581f30a96 0x28e4120403b8406 0x152c00d80eb11d6 0x116101800103e6) (w 0x8c0bc844d0109 0x2cc00084eb04a2 0xb8c2f6404b8486 0x1f843d782f90726))) (q (q (w 0x14c585804680a7 0x16f42ec821b0096 0xca417688d90b52 0x51c0cb81d1039a) (w 0x2e405f806d003a 0x48c20082d90696 0xec02280310446 0x6c00184530406)) (q (w 0x81c2f9854f03ca 0xee0f988e30a96 0x11e12f8037105d 0xf43c287830f12) (w 0x69c166807113a6 0x152c06a80e70372 0x12e0f6859303e6 0x6b41d288250d69)))) (q (q (q (w 0x74203808906da 0x88c20080ad0166 0x81c2a7804b0062 0x1560758a3880a7) (w 0x69c1208071008d 0x2ac447587a500aa 0x152c07580e7100e 0x40f6859303e6)) (q (w 0x1560a581f4808f 0x166066816b108d 0x1b400e805503a6 0x100405680b9017e) (w 0x14c02382230246 0x6c00184530076 0x7cc4af82070a9e 0x94087403b8002))) (q (q (w 0x24bc0c8801d0406 0x40f9854b0036 0x12c02340258076 0x941f080478002) (w 0x9600d80030076 0x1cf41f78b330e39 0x6c06a872501de 0x12e51083648077)) (q (w 0xbca029c37904b1 0x14c19385d7011a 0x5400e804b0e9e 0x1b4077874105a2) (w 0x48c39e80ad00e2 0x17cc01d80310446 0x81c304854f0bca 0x114c0d581e50142)))))) (q (q (q (q (q (w 0x1bb43a280010036 0xe9422840158e96 0xb3201dc2e7073e 0x182401d873d03b2) (w 0x1c94028801d03ca 0x4e43a8403b81aa 0x1d043a18213020a 0x6c01d809f00a7)) (q (w 0x940018743002a 0x1d44149807c80bb 0x67415c83af074a 0x27c3a0805d003a) (w 0xc0128743002a 0x1d0c00a803b0446 0x5600d8003004a 0x9600d847b0025))) (q (q (w 0xa9c50e817f07e9 0xb9c4e9890f058e 0x17600085fc8077 0x17e0b5829f0639) (w 0x74061811500ba 0x7cc2a5801b0086 0x18600a805d8022 0x106c0c2843104a1)) (q (w 0x7ec1aa80550b5e 0x2a8c120823f017a 0x152c16087850dee 0x153c51281f312be) (w 0xeac0368071040e 0xeac031803b0186 0x4cc012801b00c2 0x30c000800308a6)))) (q (q (q (w 0x540218011003a 0x186009801a8077 0x74061811500bd 0x211c48740658022) (w 0x1c40368ac500aa 0x80403283ab00c6 0x9400d810f125e 0x1ed40f9854b12be)) (q (w 0x400184530076 0x10c008801d0186 0x9400a403b802a 0xec075870480c7) (w 0x6dc01c406b802a 0x61420680db06ea 0x5240fd805508aa 0x5ac120823f017a))) (q (q (w 0x1be038806d0bfa 0x18c03583ab0036 0x7b42a5895f0b26 0x4001845303e6) (w 0x10c008801d0186 0x6141ba406b802a 0x8fc1598055032e 0x1c403680370402)) (q (w 0x257c00d810f125e 0x7cc03183ab0a96 0x1ecc3da87b90312 0xc229803b00d6) (w 0x4400e80c30002 0x1f52001c0150086 0x1f04468837b001a 0x2c340a288eb02d6))))) (q (q (q (q (w 0x110410180d501d6 0x164c0f9854b033e 0x40fb893f03da 0x6e418e87a6802b) (w 0x28aa01dc0d50232 0x1a8c1b6839d0486 0xa0c14683c1047e 0x19c04d83cd003a)) (q (w 0xec00481a71196 0x67c20280d501d6 0x7cc2a582070a9e 0x18e00d80150002) (w 0x18c4f884750445 0x18e00d82070a9e 0xa0c14685a90065 0x8fc1c78181003a))) (q (q (w 0x1bdc592809b03f6 0x1e14088803d1546 0x7b42c981f30a96 0x1c4103854f0156) (w 0x54075803b034e 0xce1868001033e 0x1ae1c9810504ed 0x1e9c20e82a70199)) (q (w 0x6dc0f4818300d6 0xacc04d85950b7a 0x2b400e806d06be 0x48c0a481fb0472) (w 0xf5c1f682230802 0x54031807b0066 0x81c0f9854f12be 0x67c00084050922)))) (q (q (q (w 0xc344ca40338036 0x18e00d88fd07de 0x32c15e80af0189 0xcec2ed82e1059a) (w 0x1d1407580e701c6 0xbdc0f286090dda 0x40cf8747056a 0x1ce186873c80d7)) (q (w 0x5b4035803102ba 0x7b41c8859300c6 0x1d1c00d819f13d2 0xaf2031c0010066) (w 0xa4410c81990766 0x3b40ee827904da 0x1a2c4ca833111fa 0x1bb43a287470036))) (q (q (w 0x153c0f2866d01ce 0x1ae0f68593040e 0x55413882090521 0x5942ca859b03d2) (w 0xcc447e838f05de 0x1bb43a381190182 0x14400e80e301ce 0x343a881ed0b26)) (q (w 0x1b3c00081f7127e 0x1c940cf80d501b2 0x1d4055807280eb 0x343a8806b00f6) (w 0x81c0fb854f127e 0x1c943678051003a 0x424880d501b2 0x18c019801b033e)))))))) (q (q (q (q (q (w 0x85c115812280d7 0xfb4111854f0116 0x1ac039c20707ae 0x6c01986ed00c6) (w 0xf2a019c0030016 0x6040ab821d0646 0xc7415f88d9032e 0x1c20583fd02d6)) (q (w 0xcec17786190bde 0x80c05f8119035e 0x152c07180e701d6 0x7b42c981f311c6) (w 0x90407788ea800f 0x1a01ec01b007a 0x7cc2a5803d0186 0x6ac00d845301d6))) (q (q (w 0x3bc4cd40078406 0x30c00e80310046 0x6c0d581bf000e 0x88c00080030066) (w 0x1e0008033000e 0x6140ab82470885 0x7cc2a5895f0476 0x15412f81970c4e)) (q (w 0x1e9401d835f05de 0x6e447586ff0f4e 0x2e406a80eb01ce 0x11142034023817e) (w 0x257c02c80268077 0x15401d81c903e6 0x81c2a7812300da 0x2fc05c80ad08a6)))) (q (q (q (w 0x6c00080c3003a 0x114c24880010046 0x7bc4b340238036 0x6a44e9815108c2) (w 0xc3434a40278136 0x19c013803b8222 0x9e06a82cd034e 0xb344e9822f0741)) (q (w 0x19c01d803d803a 0x9c06a82cd034e 0x1c011801b01d6 0x8c11180030066) (w 0x1e0198003000e 0x16c00e80ed0579 0x3bc39e83ef04d6 0x1d1406a80e70e4a))) (q (q (w 0x81c2a781ab0dda 0xc3434540238036 0x8c01889f10e7a 0x8e00d82070a9e) (w 0x14400e81d90079 0x8c00d80d50e4a 0xcc0008003000e 0x8c0288052804f)) (q (w 0xcc0008003000e 0x1e0138449004e 0x1d0c00580150035 0x150423681e0802b) (w 0x65c46c818108ce 0x152c15f819504ba 0x2b141af82af0cda 0x24bc3df81e503e6))))) (q (w 0x6c0df80ef021e 0x1c043d980e70312 0x80c00081ab0f6a 0xc00380150e86) (w 0x560038743007e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,16107962427),(2,14698537099),(3,123151812354080),(4,702640709861376022),(5,15705309290),(6,109417121713999877736587306),(7,1504258906229694481),(8,1761313),(9,1396179110363258913),(10,123153020313632),(11,1117005963258945614),(12,9664151585),(13,46),(14,1753174),(15,123708950134817),(16,59489240974911546821687636308655530022),(18,7718002721),(20,76171182126798499924533264),(21,623994323834992727804910772246),(22,86446682586560691547004950),(23,86446239810689411655671830),(26,981817157983928342),(27,2292159891054181044835429782732806),(28,411077715827796721407849408258558233034758),(31,1008859096780374042),(32,247723820377620494),(33,442401),(34,981847944645238811),(35,594282247455008282839110385691),(36,51513710589879608631645259159558283286),(37,9187559539076260094102),(38,4464621029226359218201),(39,123709756735648),(42,4206335084793312657414),(43,123709621690422),(46,123149262004251),(47,767553956373754371656273543182),(48,170432020308001),(50,93695551315155562946371611),(52,5301862422),(55,2194765611648238301310898244743355006474552237088001146895),(57,282282669899700414925834027034),(59,5301862426),(60,136904298946705),(71,34456525915544701768908806),(72,282281462117727569246540791830),(74,1058469622188728480),(79,120404174094359),(90,74961443997391345747755033),(93,13356005718149585920045),(94,11437373171306787553299),(100,113259361550358),(105,119860592295968),(109,247606143921333798935885725702),(110,1013429766549930006),(112,13872496541113814548536),(119,129207784661199),(120,113259361779727),(121,8634089656822577496221),(124,123709554925713),(131,8486515704233505439858),(132,66496823744058005491155082),(135,69521499201562003577888790),(136,119860592492571),(144,157232310468630),(145,157232310468622),(166,1117005962520502327),(175,194621209362531),(184,1013423169480286240),(194,1612345298024603689),(196,123159932829723),(199,10552186171942806749206),(208,264949393471234821048244518918),(211,2147663886),(213,15436898419),(216,940939013525403965817992208413),(220,986372988440338455),(236,120404174364695),(242,413),(246,432),(249,420),(251,416),(259,428),(264,15099944983),(271,2515303549404408924402199103356966),(273,2147696662),(276,15100780567),(280,846782120068754462747490697230),(295,4612203994514123972650),(297,702593981086957590),(341,86445796809555139885269021),(344,1013430323218628635),(363,32989308600346),(365,981870484633419790),(367,15100780598),(372,557138912068617900528595370006),(373,123698749374490),(376,981902380335816736),(382,927827288299667478),(383,1013428674152595510),(385,50031738748950),(392,123709487816849),(394,123709487759474),(402,123709756252187),(405,8043708236829399711766),(407,8302021234740544405526),(411,123709756735633),(413,1842004685469474822),(420,1753111),(427,463919145969901590),(429,15101255837),(453,508960090314432537),(455,1751932692922064902),(469,1745010702),(484,287),(486,1035907082286850064),(487,12765628834750780792858),(492,50031738748942),(494,119860592492576),(502,481918149437284378),(516,1139539363686375538),(529,8634112117636982063142),(533,108207494967626950399967279),(676,128646484713515),(677,3449143),(679,3514655),(680,3547451),(713,3547439),(723,3547447),(754,3514703),(761,3514715),(764,3514711),(797,6510034977),(800,79170139275279),(848,136904298438801),(866,103367400792108542871592982),(914,14630174747),(968,100953792421997815033094158),(971,1288149350664634390),(995,1080943082922696719),(1017,1360149213027319825),(1027,126458467762203),(1028,123709756727456),(1053,8633778867208884707382),(1066,10552519480646496944142),(1128,126454307012635),(1150,11142315338119445266446),(1155,113253590360079),(1158,16711950493),(1169,10469425179),(1183,3416427),(1186,136354072559643),(1199,3449191),(1203,113259361722383),(1210,3892764695),(1220,475159),(1226,9664118799),(1254,10470162465),(1257,129207314800794),(1298,1288072927291588630),(1328,123709823836320),(1354,10552551008594010005558),(1368,131956025983003),(1371,1116971876250738704),(1373,14631010331),(1378,1008919572671488015),(1394,123709554950301),(1397,136353803870266),(1399,123709756252314),(1400,119856431841313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2209542 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2b14033830d0d2d 0x6e400181a70036 0x1d0c06a80150312 0x1c3a1803f000e) (w 0x2ea00ac025000f 0x165430c81e902be 0x341c7833b0faa 0x2344403816302d2)) (q (w 0x19402081d511fa 0x7406180d5022a 0x7cc2a5819f0086 0x7dc49f81ed0b26) (w 0x1e12006c0010022 0x9a4024869b061a 0x164c00683ed144a 0x7cc0f6854f0a96))) (q (q (w 0x1244005801b040e 0x30c00081290006 0x4d40218011003a 0x1a001c015000e) (w 0x164c037400d80ba 0x7b41d5854b12be 0x4400e80c303e6 0x6c00680238086)) (q (w 0x400a800308a6 0x9a416b4003800e 0x164c0cf80650092 0x7cc0f6801b0a96) (w 0x7406181290016 0x2e3da80430022 0x6c08782030045 0xc0058453001a)))) (q (q (q (w 0x4400e80430186 0x2624001c001000e 0x2e127821e800f 0x1c410281fd0341) (w 0x7cc2a581a70482 0x108c21a800b12ea 0x257c3b0875d0856 0x1d7c39c816b03e6)) (q (w 0x854047400b8002 0x90411f807100da 0x2c0038223034e 0x1ce43af801b02d6) (w 0x1d8c00081f30a96 0xc3ad863b0006 0x19c186868c8017 0x1c0d3801b120e))) (q (q (w 0x18ec005800d8006 0x12a005c0030eb6 0x743b383810042 0x8fc358838b049a) (w 0x274c3ac801b02d6 0x2c3ad87390ebe 0x7cc4af854b0ec6 0xc003822301aa)) (q (w 0x241c00d400b8002 0xc00381a70016 0x34001875b0c76 0xe001875b0c76) (w 0x13435840078422 0x24341ad876715d6 0x88c06a89d30f2e 0x1ce43af80031312))))) (q (q (q (q (w 0x2e00082070a9e 0x363aa898900d1 0x2652005c7630016 0x5616f82db0616) (w 0x114010c0070445 0x40d580ef002a 0x13200ac00b0006 0x201c4a286b9016a)) (q (w 0x8e11183031562 0x88a013c007013d 0x6c00a800b008e 0xc416f82528063) (w 0x540058003004e 0x2b418a8348804f 0xd200ac0150006 0x2c01380150062))) (q (q (w 0x1b3c19b82aa802b 0xc003805705be 0x2a5417f40278016 0x1d04367873d0362) (w 0x9c003805705be 0x19b42a785f30aa2 0xc0f2820703da 0x72013c0150016)) (q (w 0x34a018c1d9020e 0xc0138031000e 0x6a013c001002a 0x1c92018c003065e) (w 0x9c0188223008a 0x72019c00b002a 0x44437f83110122 0xc0c1958abb100e)))) (q (q (q (w 0xcc00180010446 0x2c00a80270062 0x53400b80e08017 0x563c487850f1a) (w 0x2c00183090019 0x1cf41e48a94801b 0xc41a482111012 0xc0058309001a)) (q (w 0x9e55d8222802f 0x2e00583090005 0xc10882e9004d 0xbc4006800b002e) (w 0x1da006c00b002e 0x2c39e80170e4a 0x7c012800b801a 0x1a32006c0030016))) (q (q (w 0xd5c007836d066e 0x30c001875f0eaa 0x81c2f28043003a 0x184007c0010022) (w 0x2c00681ed0b4e 0x1d643628754802f 0x169c00b80610ebe 0x3410381ed0bf2)) (q (w 0x4400e80c30002 0xa006c00b0086 0x36a00bc00b003e 0x85401b81850072) (w 0x2f411f824100aa 0x1a6c34c8687079a 0x1b403880670f8e 0xc2c57880eb0756)))))) (q (q (q (q (q (w 0x164c2d3895f0036 0x30c22981ed03e6 0x4404a8043003a 0x2c00680170252) (w 0xc18480010006 0x289415888d0802f 0x1e400a836d06ae 0x740618003066e)) (q (w 0x1974103854f0086 0x7e000801103ca 0x3640328aef0db9 0x7c4b383ab01aa) (w 0x10c00e80c30006 0x440f685a7001e 0x2c00d801f8002 0xeaa006c017001a))) (q (q (w 0xc3c4b389cd064a 0x30c001800d0036 0x2c0218011003a 0xd5c016400d802e) (w 0x30c07c801506da 0x79432e82070a9e 0x74061802e802b 0x81c2a7800d0086)) (q (w 0x960058011002e 0x1e4200ac6a10029 0xeac40381110462 0xc012801512ce) (w 0x34021801d0186 0x5c10385f90bca 0x6c000800b0022 0x8c40328758804b)))) (q (q (q (w 0x17e42d388070222 0x259c10381ed0756 0x34012830f0036 0x30c0008003002e) (w 0x2c0218011003a 0x88c06a81088017 0x2b94003830b068a 0xc16f8141077a)) (q (w 0xc2c0044005800a 0x364039400d8006 0x1bb43a486cf00ae 0x13c0068989000e) (w 0x36002800b0006 0x1d2c2a487f30d15 0x340a18009000e 0xc0f68593000a))) (q (q (w 0x1b02002c01b0016 0x102401580290262 0x7b42d380190026 0x30c000800b0006) (w 0xc2c0218011003a 0x1600d8003000a 0x6c0018007065d 0x6c0018171000a)) (q (w 0x4c00f4007800a 0x6c0028007001e 0xc24002c1ed0b4e 0x50407940078006) (w 0x2600580070006 0x259c10889230245 0x14187801b05fa 0xc00382070a9e))))) (q (q (q (q (w 0xc3c4e640078012 0xc0028009000e 0x1ac40268766800b 0x8fa003c75f0ec6) (w 0x6c03383cd156e 0xc2c57880eb0756 0x7b42d380070046 0xd6c108836d003a)) (q (w 0xb7c0a0890d15ca 0x2600080050006 0x2652006c30b0005 0x153c4c488550042) (w 0x3455d82070446 0x2732007c009000a 0x26004800f001a 0xd241b68023000d))) (q (q (w 0xc4435080f9003a 0x400182df000a 0x361148002800f 0x484195818f0221) (w 0x240028007001a 0x6a003c2070a9e 0x40048005002a 0xb7c0038011003a)) (q (w 0x17c403400d8006 0x169c00d80c912ce 0x30c006801903da 0xb7c0038011003a) (w 0x2400080050006 0x1c55d8020800f 0x29841a4400d800a 0x81c2f983cf074a)))) (q (q (q (w 0x1d243a0873d01ba 0x240058003001a 0x3600280071576 0x843a0883b0e79) (w 0x2c001800d0286 0x140038abb0012 0x24017801a8017 0x7406182070a9e)) (q (w 0x10c0088005000e 0xcac32040078016 0x442004c3dd034e 0x7408a88070462) (w 0x259c00d400b8022 0x2bc400580c8801b 0xc2410385f90012 0x416f8211061e))) (q (q (w 0x600380050006 0x26003830f0005 0x140008abb05d5 0x3c41ec400b8006) (w 0x2400587390e82 0xc00280070612 0xeac187800c8013 0x4400e80430186)) (w 0x1c00183090012 0x280011576 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u100 := (R u106 (R u98 Z1736 98) 106)
  have u102 := (R u106 (R u98 Z1739 98) 106)
  have u40 := (R u104 Z2011 104)
  have u42 := (R u106 Z2117 106)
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
  have good : Claims4 f s2209542 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1247,Z2513,Z3739⟩,⟨(R Z378 u40 40),(R u96 Z1542 96),Z2781,Z3886⟩,⟨Z690,(R (R Z1983 u40 40) u55 55),(R (R Z3120 u123 123) u128 128),Z3999⟩,⟨(R u18 Z981 18),(R u106 Z2252 106),Z3517,Z4105⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1316 82),Z2623,Z3789⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1669 1) 34),(R u104 Z2897 104),Z3915⟩,⟨(R (R u15 Z747 15) u31 31),Z2083,(R (R Z3225 u125 125) u128 128),(R Z4020 u87 87)⟩,⟨Z1039,(R Z2327 u125 125),Z3575,Z4123⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1367 u31 31) u59 59),Z2671,Z3828⟩,⟨(R u15 Z530 15),Z1792,(R (R Z2960 u123 123) u125 125),(R Z3935 u76 76)⟩,⟨(R u96 Z819 96),(R u106 (R u98 Z2154 98) 106),Z3323,(R Z4040 u91 91)⟩,⟨(R u82 Z1109 82),(R u106 Z2362 106),Z3603,Z4141⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R (R Z1469 u31 31) u61 61),Z2732,Z3860⟩,⟨Z628,Z1874,(R u106 Z3003 106),Z3957⟩,⟨Z917,Z2211,Z3434,(R Z4060 u93 93)⟩,⟨Z1188,(R u63 (R u15 Z2402 15) 63),Z3683,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1259,(R (R Z2539 u97 97) u114 114),Z3758⟩,⟨(R u1 Z417 1),(R u96 (R u95 Z1633 95) 96),(R (R Z2800 u102 102) u114 114),(R Z3900 u87 87)⟩,⟨Z719,(R u104 Z2045 104),Z3188,Z4007⟩,⟨(R u82 Z998 82),Z2281,Z3536,Z4110⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1325 82),(R Z2644 u123 123),Z3799⟩,⟨(R u106 Z504 106),Z1751,(R (R Z2907 u119 119) u128 128),(R Z3920 u76 76)⟩,⟨Z777,(R u106 Z2091 106),(R u63 Z3235 63),(R Z4025 u87 87)⟩,⟨Z1048,Z2332,Z3581,Z4128⟩⟩,⟨⟨(R u65 Z231 65),Z1402,Z2682,Z3832⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R u34 Z1801 34),Z2965,(R Z3939 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u106 (R u98 Z2161 98) 106),Z3331,(R Z4045 u91 91)⟩,⟨(R u82 Z1120 82),Z2371,Z3635,Z4149⟩⟩,⟨⟨(R u15 Z309 15),Z1500,(R (R Z2750 u119 119) u125 125),Z3866⟩,⟨(R u15 Z633 15),Z1893,(R Z3013 u114 114),(R Z3981 u87 87)⟩,⟨Z934,(R (R Z2221 u111 111) u123 123),Z3463,(R Z4064 u93 93)⟩,⟨(R Z1208 u32 32),Z2458,Z3697,Z4167⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1287 u91 91) u93 93),(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R u1 Z424 1),(R u96 (R u95 Z1638 95) 96),Z2859,Z3906⟩,⟨Z723,(R u104 (R (R Z2058 u100 100) u102 102) 104),Z3195,Z4011⟩,⟨(R u82 Z1011 82),(R Z2299 u61 61),Z3542,Z4114⟩⟩,⟨⟨Z159,Z1337,Z2652,Z3806⟩,⟨Z515,Z1765,(R (R Z2934 u59 59) u61 61),(R (R Z3924 u76 76) u93 93)⟩,⟨(R u15 Z782 15),Z2102,(R u63 Z3267 63),(R Z4030 u87 87)⟩,⟨(R u18 Z1077 18),Z2339,Z3589,Z4132⟩⟩,⟨⟨(R u65 Z238 65),(R Z1420 u32 32),(R (R Z2699 u100 100) u114 114),Z3840⟩,⟨Z588,Z1854,(R Z2990 u42 42),(R Z3945 u93 93)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2174,Z3339,(R Z4049 u91 91)⟩,⟨Z1141,(R u63 Z2388 63),Z3642,Z4155⟩⟩,⟨⟨(R u15 Z317 15),Z1509,Z2756,Z3875⟩,⟨Z651,(R (R Z1901 u97 97) u102 102),(R Z3092 u59 59),(R Z3985 u93 93)⟩,⟨Z940,Z2229,Z3488,Z4091⟩,⟨(R u96 Z1225 96),(R u104 Z2472 104),Z3716,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1297 18),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨(R u65 Z443 65),(R (R u96 Z1658 96) u128 128),(R (R Z2880 u40 40) u55 55),Z3910⟩,⟨(R u15 Z735 15),Z2064,(R Z3201 u61 61),Z4015⟩,⟨Z1027,(R (R Z2323 u111 111) u125 125),Z3553,Z4119⟩⟩,⟨⟨(R u1 Z206 1),Z1355,Z2656,Z3817⟩,⟨(R u15 Z524 15),Z1770,Z2947,(R Z3930 u76 76)⟩,⟨Z790,(R u106 (R u98 Z2145 98) 106),Z3317,(R (R Z4034 u91 91) u93 93)⟩,⟨(R u18 Z1089 18),(R u106 Z2356 106),Z3595,Z4137⟩⟩,⟨⟨Z249,Z1452,(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨(R u15 Z621 15),Z1866,Z2995,Z3952⟩,⟨(R u82 Z906 82),(R Z2193 u59 59),Z3397,(R Z4055 u93 93)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 Z2396 63),Z3665,Z4159⟩⟩,⟨⟨Z333,(R u96 Z1538 96),Z2767,Z3882⟩,⟨(R (R Z668 u79 79) u93 93),(R u34 Z1922 34),Z3112,Z3994⟩,⟨Z970,Z2240,Z3495,Z4099⟩,⟨Z1235,Z2488,Z3722,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1248,Z2525,Z3741⟩,⟨(R u104 Z395 104),Z1545,Z2783,(R Z3895 u76 76)⟩,⟨Z692,(R Z1984 u55 55),(R Z3121 u123 123),Z4000⟩,⟨(R u18 Z983 18),Z2255,Z3521,Z4106⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1319 82),(R (R Z2641 u119 119) u123 123),Z3791⟩,⟨(R u65 Z452 65),(R u34 Z1719 34),Z2898,Z3916⟩,⟨(R (R u15 Z748 15) u31 31),(R Z2086 u42 42),(R (R Z3226 u125 125) u128 128),(R Z4022 u87 87)⟩,⟨Z1043,(R (R Z2328 u111 111) u125 125),Z3577,Z4124⟩⟩,⟨⟨Z218,Z1394,Z2673,Z3829⟩,⟨(R u15 Z531 15),(R (R Z1794 u97 97) u100 100),(R (R Z2961 u123 123) u125 125),(R Z3936 u76 76)⟩,⟨(R u96 Z823 96),(R u106 (R u98 Z2157 98) 106),Z3325,(R Z4041 u91 91)⟩,⟨(R u82 Z1113 82),Z2365,Z3613,Z4143⟩⟩,⟨⟨Z300,(R (R Z1470 u31 31) u61 61),Z2736,Z3861⟩,⟨(R u15 Z630 15),Z1875,Z3004,Z3958⟩,⟨Z922,(R (R Z2217 u111 111) u123 123),Z3452,(R Z4061 u93 93)⟩,⟨Z1189,Z2435,Z3684,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1260,(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨(R u1 Z420 1),(R u96 (R u95 Z1634 95) 96),(R (R Z2802 u102 102) u114 114),(R Z3901 u91 91)⟩,⟨Z720,(R u104 Z2046 104),Z3190,Z4008⟩,⟨(R u82 Z1000 82),Z2283,Z3538,Z4111⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1328 82),(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨(R (R Z506 u66 66) u76 76),Z1752,Z2912,(R Z3921 u76 76)⟩,⟨(R u15 Z778 15),(R u106 Z2093 106),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4026 u87 87)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2333,Z3582,Z4129⟩⟩,⟨⟨(R u65 Z232 65),Z1403,Z2691,Z3833⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R u34 Z1802 34),Z2966,Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),(R u106 Z2166 106),Z3333,(R Z4046 u91 91)⟩,⟨Z1130,(R u106 Z2374 106),Z3637,Z4151⟩⟩,⟨⟨Z310,Z1506,(R (R Z2752 u119 119) u125 125),Z3868⟩,⟨(R u15 Z634 15),Z1894,Z3071,(R Z3982 u87 87)⟩,⟨Z935,(R (R Z2222 u111 111) u123 123),Z3464,Z4079⟩,⟨(R u96 Z1222 96),(R Z2459 u40 40),Z3703,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨Z88,Z1288,Z2594,Z3764⟩,⟨(R u1 Z426 1),(R u96 (R u95 Z1640 95) 96),Z2872,Z3907⟩,⟨(R u15 Z725 15),(R u104 (R (R Z2059 u100 100) u102 102) 104),(R Z3198 u61 61),Z4012⟩,⟨Z1021,(R Z2300 u61 61),Z3543,Z4115⟩⟩,⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),Z1343,Z2653,Z3808⟩,⟨(R u15 Z518 15),Z1766,(R (R Z2935 u59 59) u61 61),(R Z3926 u76 76)⟩,⟨(R u15 Z784 15),Z2103,(R u63 Z3269 63),(R Z4031 u87 87)⟩,⟨(R u18 Z1081 18),Z2343,Z3591,Z4133⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1433 96),Z2700,Z3841⟩,⟨Z590,Z1855,(R Z2991 u42 42),Z3949⟩,⟨(R u82 (R u65 Z866 65) 82),Z2179,Z3341,(R Z4051 u93 93)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 Z2390 63),Z3644,Z4156⟩⟩,⟨⟨(R u15 Z318 15),Z1510,Z2757,Z3879⟩,⟨Z653,(R (R Z1903 u97 97) u102 102),(R Z3093 u59 59),(R Z3986 u93 93)⟩,⟨Z941,Z2230,Z3489,Z4093⟩,⟨(R u96 Z1226 96),(R u104 Z2476 104),Z3718,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1299 18),(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1663 1) 34),(R Z2881 u55 55),Z3912⟩,⟨(R u15 Z739 15),Z2076,Z3221,Z4016⟩,⟨Z1032,(R Z2324 u111 111),Z3560,Z4120⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1363 u31 31) u59 59),Z2657,Z3823⟩,⟨(R u15 Z525 15),Z1789,Z2948,(R Z3931 u76 76)⟩,⟨Z795,(R u106 (R u98 Z2148 98) 106),Z3318,(R Z4036 u91 91)⟩,⟨(R u18 Z1094 18),Z2358,Z3596,Z4138⟩⟩,⟨⟨Z262,Z1453,(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨(R u15 Z622 15),Z1867,(R u106 Z2997 106),Z3953⟩,⟨(R u82 Z907 82),(R Z2195 u59 59),Z3403,(R Z4056 u93 93)⟩,⟨Z1182,(R u63 (R u15 Z2398 15) 63),Z3670,Z4160⟩⟩,⟨⟨Z353,(R u96 Z1539 96),Z2768,Z3883⟩,⟨(R (R Z670 u79 79) u93 93),Z1958,Z3117,Z3995⟩,⟨(R u18 Z971 18),Z2241,Z3496,Z4101⟩,⟨Z1236,Z2499,Z3733,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1251,(R (R Z2537 u97 97) u114 114),Z3749⟩,⟨(R u104 Z399 104),Z1546,Z2788,Z3896⟩,⟨Z698,(R u104 Z1985 104),(R (R Z3122 u123 123) u128 128),Z4003⟩,⟨(R u18 Z985 18),(R u106 Z2261 106),Z3524,Z4108⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1322 82),(R (R Z2642 u119 119) u123 123),Z3792⟩,⟨Z460,(R (R u34 (R Z1729 u2 2) 34) u42 42),(R u104 Z2901 104),Z3917⟩,⟨(R (R u15 Z749 15) u31 31),(R Z2088 u42 42),(R (R Z3227 u125 125) u128 128),(R Z4023 u87 87)⟩,⟨Z1044,Z2329,Z3578,Z4125⟩⟩,⟨⟨(R u65 Z225 65),Z1397,Z2678,Z3830⟩,⟨Z536,(R (R Z1795 u97 97) u100 100),(R Z2962 u123 123),(R Z3937 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u106 (R u98 Z2158 98) 106),Z3327,(R Z4042 u91 91)⟩,⟨(R u82 Z1115 82),(R u106 Z2367 106),Z3620,Z4145⟩⟩,⟨⟨Z303,(R (R Z1471 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3862⟩,⟨(R u15 Z631 15),Z1877,(R u106 Z3007 106),Z3959⟩,⟨Z924,(R (R Z2219 u111 111) u123 123),Z3460,(R Z4062 u93 93)⟩,⟨Z1192,Z2448,Z3686,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1282 u91 91) u93 93),(R u34 (R u18 Z2557 18) 34),Z3761⟩,⟨(R u1 Z421 1),(R u96 (R u95 Z1635 95) 96),(R (R Z2804 u102 102) u114 114),(R Z3902 u93 93)⟩,⟨Z721,(R u104 Z2047 104),Z3192,Z4009⟩,⟨(R u82 Z1007 82),Z2294,Z3539,Z4112⟩⟩,⟨⟨Z146,(R u82 Z1329 82),(R (R Z2646 u119 119) u123 123),Z3803⟩,⟨Z512,Z1763,Z2922,(R (R Z3922 u76 76) u87 87)⟩,⟨(R u15 Z779 15),(R u106 Z2096 106),(R u63 Z3265 63),(R Z4028 u87 87)⟩,⟨(R Z1074 u93 93),Z2337,Z3585,Z4130⟩⟩,⟨⟨(R u65 Z233 65),Z1404,(R (R Z2696 u100 100) u114 114),Z3835⟩,⟨Z571,(R u34 Z1813 34),Z2969,(R Z3943 u87 87)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2170,Z3335,(R Z4047 u91 91)⟩,⟨Z1132,(R Z2379 u102 102),Z3639,Z4153⟩⟩,⟨⟨(R u15 Z314 15),Z1507,Z2753,Z3873⟩,⟨Z637,Z1898,Z3085,(R Z3983 u91 91)⟩,⟨Z936,Z2223,Z3465,Z4081⟩,⟨(R u96 Z1223 96),(R Z2460 u40 40),Z3704,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1290 18),Z2598,Z3765⟩,⟨Z429,(R u96 Z1643 96),Z2874,Z3908⟩,⟨(R u15 Z726 15),(R u104 (R (R Z2060 u100 100) u102 102) 104),(R Z3199 u61 61),Z4013⟩,⟨Z1023,(R Z2302 u61 61),Z3545,Z4116⟩⟩,⟨⟨Z194,Z1344,Z2654,Z3809⟩,⟨(R u15 Z519 15),Z1768,(R (R Z2938 u59 59) u61 61),(R Z3928 u76 76)⟩,⟨(R u15 Z786 15),Z2106,(R u63 Z3270 63),(R Z4032 u87 87)⟩,⟨(R u18 Z1083 18),Z2345,Z3593,Z4135⟩⟩,⟨⟨Z244,(R u96 Z1438 96),Z2707,Z3847⟩,⟨Z618,Z1860,Z2992,Z3950⟩,⟨(R u18 Z894 18),Z2185,Z3363,(R Z4053 u93 93)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 (R u15 Z2392 15) 63),Z3651,Z4157⟩⟩,⟨⟨(R u15 Z320 15),(R Z1522 u32 32),Z2761,Z3880⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 Z1910 34),(R Z3094 u59 59),Z3991⟩,⟨Z953,Z2232,Z3491,Z4095⟩,⟨(R u96 Z1228 96),(R u104 Z2479 104),Z3719,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1303 18),(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2883 u40 40) u55 55),Z3913⟩,⟨(R u15 Z742 15),Z2077,Z3223,(R (R Z4017 u87 87) u91 91)⟩,⟨Z1037,(R (R Z2325 u111 111) u125 125),Z3572,Z4121⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1364 u31 31) u59 59),Z2664,Z3826⟩,⟨Z528,Z1790,Z2958,(R Z3932 u76 76)⟩,⟨(R u96 Z817 96),(R u106 (R u98 Z2151 98) 106),Z3319,(R Z4038 u91 91)⟩,⟨(R u82 Z1103 82),Z2359,Z3598,Z4139⟩⟩,⟨⟨Z275,Z1455,(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨Z624,Z1868,Z2998,Z3955⟩,⟨(R u82 Z910 82),(R Z2196 u59 59),Z3424,(R Z4057 u93 93)⟩,⟨Z1185,(R u63 Z2399 63),Z3680,Z4161⟩⟩,⟨⟨Z365,(R u96 Z1540 96),Z2773,Z3884⟩,⟨Z671,(R (R Z1979 u40 40) u55 55),(R (R Z3118 u123 123) u128 128),Z3996⟩,⟨(R u18 Z972 18),Z2242,Z3500,Z4103⟩,⟨Z1239,Z2511,Z3735,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1254,(R (R Z2538 u97 97) u114 114),Z3756⟩,⟨Z406,(R Z1551 u93 93),Z2794,Z3898⟩,⟨Z718,(R (R Z2010 u111 111) u119 119),Z3177,Z4006⟩,⟨(R u82 Z997 82),Z2276,Z3525,Z4109⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1323 82),(R Z2643 u119 119),Z3793⟩,⟨Z471,Z1746,(R u104 Z2904 104),(R Z3918 u76 76)⟩,⟨(R (R u15 Z750 15) u31 31),(R Z2089 u42 42),(R Z3229 u128 128),(R Z4024 u87 87)⟩,⟨Z1046,Z2331,Z3579,Z4127⟩⟩,⟨⟨(R u65 Z226 65),Z1398,Z2680,Z3831⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R (R Z1796 u97 97) u100 100),(R (R Z2964 u123 123) u125 125),(R Z3938 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u106 (R u98 Z2160 98) 106),Z3328,(R Z4044 u91 91)⟩,⟨(R u82 Z1119 82),(R u106 Z2368 106),Z3632,Z4147⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1473 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3864⟩,⟨(R u15 Z632 15),Z1892,(R u106 Z3010 106),Z3960⟩,⟨Z926,(R Z2220 u123 123),Z3462,(R Z4063 u93 93)⟩,⟨Z1198,(R Z2456 u40 40),Z3688,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1283 u91 91) u93 93),(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R u1 Z423 1),(R u96 (R u95 Z1637 95) 96),(R (R Z2805 u102 102) u114 114),Z3904⟩,⟨Z722,(R u104 Z2057 104),Z3194,Z4010⟩,⟨(R u82 Z1009 82),(R Z2297 u61 61),Z3540,Z4113⟩⟩,⟨⟨Z158,(R u82 Z1332 82),Z2647,Z3805⟩,⟨(R u15 Z513 15),Z1764,(R (R Z2933 u59 59) u61 61),(R (R Z3923 u76 76) u91 91)⟩,⟨(R u15 Z781 15),(R u106 Z2100 106),(R u63 Z3266 63),(R Z4029 u87 87)⟩,⟨Z1076,Z2338,Z3586,Z4131⟩⟩,⟨⟨(R u65 Z237 65),Z1410,(R (R Z2697 u100 100) u114 114),Z3837⟩,⟨Z584,Z1852,Z2978,(R Z3944 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2172,Z3337,(R Z4048 u91 91)⟩,⟨Z1135,(R u63 Z2385 63),Z3641,Z4154⟩⟩,⟨⟨(R u15 Z315 15),Z1508,Z2755,Z3874⟩,⟨Z638,(R (R Z1900 u97 97) u102 102),Z3090,(R Z3984 u91 91)⟩,⟨Z937,Z2228,Z3467,Z4083⟩,⟨Z1224,(R Z2461 u40 40),Z3706,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1293 18),Z2604,Z3773⟩,⟨(R u65 Z440 65),(R u96 Z1644 96),Z2877,Z3909⟩,⟨(R u15 Z729 15),(R u104 (R (R Z2063 u100 100) u102 102) 104),(R Z3200 u61 61),Z4014⟩,⟨Z1025,Z2320,Z3547,Z4118⟩⟩,⟨⟨(R u1 Z205 1),Z1349,Z2655,Z3813⟩,⟨Z522,Z1769,Z2946,(R Z3929 u76 76)⟩,⟨Z788,Z2109,(R u63 Z3272 63),(R Z4033 u87 87)⟩,⟨(R u18 Z1087 18),(R Z2354 u42 42),Z3594,Z4136⟩⟩,⟨⟨Z247,(R (R Z1444 u76 76) u91 91),Z2719,Z3848⟩,⟨(R u15 Z619 15),Z1862,(R u106 Z2994 106),Z3951⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2191 u59 59),Z3395,(R Z4054 u93 93)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 Z2394 63),Z3661,Z4158⟩⟩,⟨⟨Z330,(R Z1526 u32 32),Z2762,Z3881⟩,⟨(R (R Z667 u79 79) u93 93),(R u34 Z1911 34),(R Z3096 u59 59),Z3993⟩,⟨(R (R Z964 u87 87) u91 91),Z2233,Z3493,Z4097⟩,⟨(R Z1231 u87 87),(R (R Z2484 u111 111) u128 128),Z3721,(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1306 18),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2884 u40 40) u55 55),Z3914⟩,⟨(R (R u15 Z745 15) u31 31),Z2080,(R (R Z3224 u125 125) u128 128),(R (R Z4018 u87 87) u93 93)⟩,⟨Z1038,(R (R Z2326 u111 111) u125 125),Z3574,Z4122⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1366 u31 31) u59 59),Z2665,Z3827⟩,⟨(R u15 Z529 15),Z1791,(R (R Z2959 u123 123) u125 125),(R Z3934 u76 76)⟩,⟨Z818,(R u106 (R u98 Z2152 98) 106),Z3321,(R Z4039 u91 91)⟩,⟨(R u82 Z1107 82),(R u106 Z2361 106),Z3602,Z4140⟩⟩,⟨⟨Z287,Z1464,(R (R Z2726 u55 55) u61 61),Z3859⟩,⟨Z626,Z1872,(R u106 Z3001 106),Z3956⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2200,Z3432,(R Z4059 u93 93)⟩,⟨Z1186,(R u63 (R u15 Z2401 15) 63),Z3682,Z4162⟩⟩,⟨⟨(R Z377 u40 40),(R u96 Z1541 96),Z2779,Z3885⟩,⟨Z674,(R (R Z1982 u40 40) u55 55),(R (R Z3119 u123 123) u128 128),Z3997⟩,⟨(R u18 Z974 18),(R u106 Z2250 106),Z3505,Z4104⟩,⟨Z1242,Z2512,Z3738,Z1242⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
