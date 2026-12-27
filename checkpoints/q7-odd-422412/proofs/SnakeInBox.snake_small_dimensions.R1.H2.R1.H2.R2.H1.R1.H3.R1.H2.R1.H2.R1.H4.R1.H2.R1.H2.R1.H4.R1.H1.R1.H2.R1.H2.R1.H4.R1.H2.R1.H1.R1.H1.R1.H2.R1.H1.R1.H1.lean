import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1106479 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685090997) (lf 1859683) (lf 3539313)) (node (lf 6493974569610265067656) (lf 4228341807) (lf 9298240007368016167116) (lf 128653330300956)) (node (lf 121508719730837) (lf 8043708269824413548682) (lf 16712007864) (lf 128655075131446)) (node (lf 58827831877675) (lf 16443416787) (lf 3506487) (lf 16242221170))) (node (node (lf 10134610055) (lf 101167352135830) (lf 1612345848116297798) (lf 3391869)) (node (lf 47832447000599) (lf 1663171) (lf 13577380161132188991568) (lf 1875998)) (node (lf 352291) (lf 44535523139655) (lf 1056863) (lf 136351925076026)) (node (lf 11879686315) (lf 118211594469526) (lf 3178821) (lf 138555109113976))) (node (node (lf 11476770955) (lf 136901614297241) (lf 136904835915945) (lf 13087408144)) (node (lf 101715631349897) (lf 118211393167559) (lf 133605898215603) (lf 14362632278)) (node (lf 1026919682631073954) (lf 14027448521) (lf 3449251) (lf 16913031292)) (node (lf 11745419407) (lf 120960977617050) (lf 3539287) (lf 11745419407))) (node (node (lf 25840603766799) (lf 103366643761306) (lf 15772442795) (lf 119856968712216)) (node (lf 102814874558603) (lf 1044949476249747592) (lf 134706483601589) (lf 119858445107246)) (node (lf 8486285992611741450374) (lf 120410953392339) (lf 3309861) (lf 131955757547606)) (node (lf 63225610002451) (lf 14832738461) (lf 3457383) (lf 63225610002451)))) (node (node (node (lf 1597575) (lf 1499191) (lf 133606435250403) (lf 3473779)) (node (lf 14161191059) (lf 4228243487) (lf 1974507) (lf 138548935098396)) (node (lf 52228882915343) (lf 6241787981) (lf 1711438235534524524) (lf 138550679928886)) (node (lf 102816082665643) (lf 52232775721043) (lf 3440955) (lf 128658296356966))) (node (node (lf 13356032135) (lf 1515577) (lf 15638257891) (lf 3539325)) (node (lf 100615582834835) (lf 1646787) (lf 16175177937) (lf 16241279006)) (node (lf 1400995) (lf 12322848423588720590862) (lf 8658067577) (lf 14362001475)) (node (lf 15906250925) (lf 1794139) (lf 3342667) (lf 15906250925))) (node (node (lf 13624270987) (lf 1116994424494424216) (lf 136904835670185) (lf 15369109520)) (node (lf 1269787) (lf 127008023109831) (lf 1099011914909499570) (lf 15704809578)) (node (lf 56628540153895) (lf 14027432081) (lf 3383707) (lf 15369617486)) (node (lf 97318524493969) (lf 68725718605853) (lf 3473755) (lf 97318524493969))) (node (node (lf 25840603750407) (lf 139100906021045) (lf 62129722712109) (lf 138548666662936)) (node (lf 120409073868939) (lf 58829979639883) (lf 9298262528114529304756) (lf 128654538260526)) (node (lf 11879653543) (lf 133605361377491) (lf 3309867) (lf 15369715802)) (node (lf 133603213615283) (lf 6376087631) (lf 3342697) (lf 133603213615283)))) (node (node (node (lf 1335443) (lf 11437260579666835947542) (lf 827491) (lf 3375481)) (node (lf 12013756563) (lf 21475885118) (lf 1925351) (lf 12214255646)) (node (lf 10551960982613777367054) (lf 14832738507) (lf 139104664527037) (lf 117660227125306)) (node (lf 129204227498123) (lf 12617996333166656897094) (lf 3350935) (lf 131957099724906))) (node (node (lf 110512261177481) (lf 8120639543) (lf 15504007335) (lf 3441023)) (node (lf 118209782145171) (lf 1876169) (lf 1990771) (lf 11678277678)) (node (lf 1384611) (lf 14027448519) (lf 1056889) (lf 1876163)) (node (lf 1433647) (lf 12765570287955625001034) (lf 3457359) (lf 1433647))) (node (node (lf 7453250302387237781643) (lf 1414164371814563866) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 50029725442059) (lf 8486466154191170060422) (lf 68727329415253) (lf 16644333688)) (node (lf 88858040197222780681601030) (lf 8855378520966094717072) (lf 3408159) (lf 133054732320846)) (node (lf 1080961229026328744) (lf 16980353243) (lf 3244383) (lf 1080961229026328744))) (node (node (lf 113809185431691) (lf 139100905971869) (lf 139104396091627) (lf 100066027552796)) (node (lf 981886983818403978) (lf 120410416455883) (lf 13872528070710125199416) (lf 138550143057966)) (node (lf 12416589993) (lf 8929206034056162730178) (lf 3457327) (lf 133055537627226)) (node (lf 133603213598867) (lf 6375989279) (lf 3457387) (lf 133603213598867)))) (node (node (node (lf 1543626759) (lf 101717107957911) (lf 1941733) (lf 3539321)) (node (lf 954862087519248530) (lf 614467) (lf 1892527) (lf 13825064990)) (node (lf 10805813393) (lf 15906611405) (lf 139104597409980) (lf 126456320278586)) (node (lf 6862972516324592599178) (lf 118211661586583) (lf 3473729) (lf 133057014022256))) (node (node (lf 1812062219) (lf 101717107974297) (lf 66527500754985) (lf 9663922192)) (node (lf 31337759301653) (lf 1630279) (lf 1666395090623021106) (lf 1597603)) (node (lf 1876137) (lf 62127843434513) (lf 3293443) (lf 16107044931)) (node (lf 11879702699) (lf 12765570287405265141786) (lf 3277139) (lf 11879702699))) (node (node (lf 95118293049483) (lf 103916399583387) (lf 15906726091) (lf 100065759117336)) (node (lf 50031738740763) (lf 15638012103) (lf 136905641320661) (lf 11677491246)) (node (lf 100617059360903) (lf 63228026216531) (lf 3522847) (lf 14362124374)) (node (lf 32439284441139) (lf 139103053766813) (lf 3342691) (lf 32439284441139))) (node (node (lf 1187857) (lf 516155) (lf 139104127639725) (lf 117658213859356)) (node (lf 103914654638235) (lf 120410416439435) (lf 16712106216) (lf 117659958689846)) (node (lf 15637749897) (lf 1744981) (lf 3359031) (lf 15704342629)) (node (lf 3825639475) (lf 1802400) (lf 3408241) (lf 3825639475))))) (node (node (node (node (lf 1138823) (lf 16443187381) (lf 63229100089443) (lf 3359091)) (node (lf 7674638247921714299016) (lf 4228341791) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 121508719730829) (lf 8634004080183119200394) (lf 136905574121656) (lf 131953610063926)) (node (lf 32438747488267) (lf 16443482325) (lf 3522871) (lf 16644874360))) (node (node (lf 11208351879) (lf 828762948696850582) (lf 1612345848116297766) (lf 3416479)) (node (lf 30238650327059) (lf 1728707) (lf 1657395039200706664) (lf 15435874334)) (node (lf 417827) (lf 52232104534031) (lf 1056831) (lf 138550948364346)) (node (lf 12684992683) (lf 48934106603545) (lf 3227973) (lf 12684992683))) (node (node (lf 13624254603) (lf 136901614280857) (lf 128108608430249) (lf 113259361976336)) (node (lf 828746454143238280) (lf 127007486189767) (lf 134156727894226) (lf 14631067738)) (node (lf 1368103) (lf 16174948559) (lf 3482023) (lf 117661569302606)) (node (lf 792729753094504590) (lf 120960977551514) (lf 3359067) (lf 792729753094504590))) (node (node (lf 43432789811215) (lf 846779546229620890) (lf 1062978719843958954) (lf 128653061865496)) (node (lf 120407060603019) (lf 1663051) (lf 139104933028053) (lf 11677769774)) (node (lf 8486322021408760414342) (lf 133605092925651) (lf 3326245) (lf 133055269191766)) (node (lf 92487031301390908245950482) (lf 16980353181) (lf 3506535) (lf 92487031301390908245950482)))) (node (node (node (lf 1204363) (lf 31339772698647) (lf 8634112179769926238370) (lf 3506547)) (node (lf 10403111059) (lf 21475344440) (lf 1974503) (lf 286750)) (node (lf 10551816850382935736334) (lf 7315529805) (lf 1711438235534524508) (lf 12482797626)) (node (lf 96218878664843) (lf 48934106587207) (lf 3473723) (lf 131956831289446))) (node (node (lf 22541666230281) (lf 3825655861) (lf 128108608643271) (lf 3359103)) (node (lf 100615582834823) (lf 1745091) (lf 16175145169) (lf 16643981342)) (node (lf 1466531) (lf 12322848423038629232654) (lf 8658067569) (lf 14362894422)) (node (lf 15906349229) (lf 51133398278219) (lf 3359055) (lf 15906349229))) (node (node (lf 11476885643) (lf 1531963) (lf 9150666052579048063144) (lf 128652524994576)) (node (lf 32437673631771) (lf 118211393151111) (lf 133605831098546) (lf 16107044899)) (node (lf 30239724199943) (lf 16174948553) (lf 3522833) (lf 126457662455886)) (node (lf 132503030849705) (lf 12839492372788570325020) (lf 3490139) (lf 132503030849705))) (node (node (lf 43432789794823) (lf 103916399599773) (lf 59930564993069) (lf 10469228572)) (node (lf 837755303000948874) (lf 50033081278475) (lf 9298276040562678857908) (lf 131953073193006)) (node (lf 12416524455) (lf 120410953375891) (lf 3359023) (lf 126458467762266)) (node (lf 102816619585683) (lf 6376087583) (lf 3359083) (lf 102816619585683)))) (node (node (node (lf 1597587) (lf 11437260579666835849238) (lf 893029) (lf 3408249)) (node (lf 14161240211) (lf 175930450886712) (lf 1925327) (lf 12482723870)) (node (lf 86441664369572064459407374) (lf 14832771277) (lf 139104664395965) (lf 119859250413626)) (node (lf 102816082649227) (lf 12617996333166656897046) (lf 3375425) (lf 133056611369066))) (node (node (lf 900812294115631238) (lf 8120639541) (lf 1044962122311188646) (lf 3473791)) (node (lf 118209782145159) (lf 1745101) (lf 1666395641519816786) (lf 12215148598)) (node (lf 1482915) (lf 13893198023) (lf 1056881) (lf 15436636262)) (node (lf 1360121175480811558) (lf 104575551798932480008470554) (lf 3490127) (lf 1360121175480811558))) (node (node (lf 15944059559947) (lf 11584834533905444192282) (lf 1630362445917470762) (lf 138548129792016)) (node (lf 50031738724379) (lf 1646665) (lf 68727597867093) (lf 16912769148)) (node (lf 100617059377319) (lf 1728595) (lf 3440927) (lf 136353267253326)) (node (lf 1080961229026328720) (lf 14832853149) (lf 3318163) (lf 1080961229026328720))) (node (node (lf 96216999387271) (lf 139100905906333) (lf 132507057873101) (lf 102265050841116)) (node (lf 981886983751221386) (lf 129207314784459) (lf 13872528070710125068344) (lf 102266795671606)) (node (lf 15637815465) (lf 8043744303020015894674) (lf 3506479) (lf 136354072559706)) (node (lf 6863008549520194945170) (lf 12913148743045081579550) (lf 3539307) (lf 6863008549520194945170)))) (node (node (node (lf 2617434119) (lf 101717107859607) (lf 2007269) (lf 3187075)) (node (lf 1237015) (lf 680003) (lf 1695919) (lf 14362001438)) (node (lf 10805780625) (lf 14832738445) (lf 139104597278908) (lf 128655343566906)) (node (lf 8633859947400709554314) (lf 14430126278) (lf 3506497) (lf 136355548954736))) (node (node (lf 2885804043) (lf 136901614297269) (lf 108807751488355205353373736) (lf 95667175669776)) (node (lf 48932092846089) (lf 47834058006599) (lf 134706483716307) (lf 13825064995)) (node (lf 1482925) (lf 12396576851988690042896) (lf 3326211) (lf 16107724912)) (node (lf 11879702695) (lf 121510733439179) (lf 3359063) (lf 11879702695))) (node (node (lf 918820095555379338) (lf 102816351084699) (lf 15906726059) (lf 102264782405656)) (node (lf 50031738707987) (lf 15638077641) (lf 136905641320629) (lf 13087653934)) (node (lf 127005875364007) (lf 50033618214931) (lf 3178789) (lf 15369683030)) (node (lf 63225610018867) (lf 16980353237) (lf 3359079) (lf 63225610018867))) (node (node (lf 1225023080250851340) (lf 516151) (lf 139104396091597) (lf 119857237147676)) (node (lf 121506840682651) (lf 129206509461643) (lf 136905574121656) (lf 119858981978166)) (node (lf 8560118009301034123400) (lf 7852466261) (lf 3408183) (lf 15705350250)) (node (lf 12416622771) (lf 14765654176) (lf 3441009) (lf 12416622771))))) (node (node (node (node (lf 1204359) (lf 16443220149) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 3422773267) (lf 4228309039) (lf 9298226494919463764140) (lf 133051376877596)) (node (lf 8117414155484147122316) (lf 8634058123378647646346) (lf 2072701) (lf 133053121708086)) (node (lf 58827831894059) (lf 16443416725) (lf 3359035) (lf 16912449637))) (node (node (lf 11208417415) (lf 101167352037526) (lf 1612345848116068390) (lf 3441021)) (node (lf 30238650327047) (lf 1859779) (lf 1657395039200706640) (lf 15704342558)) (node (lf 811043) (lf 12322848423588720623686) (lf 778303) (lf 13825065027)) (node (lf 15906218155) (lf 66526426882073) (lf 3293509) (lf 15906218155))) (node (node (lf 10403045515) (lf 136901614182553) (lf 136905372803273) (lf 117657408552976)) (node (lf 828750302635278472) (lf 127008023060679) (lf 134156727894194) (lf 15436374118)) (node (lf 30239724216359) (lf 14027448465) (lf 3514795) (lf 119860592590926)) (node (lf 97318524526737) (lf 120410617757850) (lf 3391835) (lf 97318524526737))) (node (node (lf 43433863553039) (lf 102816283967642) (lf 1941613) (lf 131951596797976)) (node (lf 120409073885339) (lf 50033081294923) (lf 139104933028021) (lf 15369355310)) (node (lf 1384489) (lf 118211795902611) (lf 3211559) (lf 136353804124246)) (node (lf 102816619602099) (lf 9298154428528259072156) (lf 3539303) (lf 102816619602099)))) (node (node (node (lf 1335435) (lf 30239992635415) (lf 8929260084949279064226) (lf 3539315)) (node (lf 12013723795) (lf 175930450886712) (lf 1974479) (lf 1335326)) (node (lf 10551960982613777399830) (lf 7315628109) (lf 1711438235534458972) (lf 13087752250)) (node (lf 102815948431499) (lf 52232775721031) (lf 3506491) (lf 136354877866086))) (node (node (lf 92919001325703) (lf 3825655849) (lf 128108608413863) (lf 3383707)) (node (lf 118207768879239) (lf 1679561) (lf 132507057856721) (lf 16912449566)) (node (lf 1859747) (lf 114912858300615) (lf 1056893) (lf 14630469699)) (node (lf 15906218125) (lf 52232909840411) (lf 3408207) (lf 15906218125))) (node (node (lf 13624369291) (lf 1414164371814629418) (lf 8855486620552901755048) (lf 131951059927056)) (node (lf 50029859676187) (lf 127008023044231) (lf 2007157) (lf 16107462768)) (node (lf 56628540203047) (lf 14027399313) (lf 3522845) (lf 128656685744206)) (node (lf 132503030833297) (lf 14832853205) (lf 3539291) (lf 132503030833297))) (node (node (lf 43433863667727) (lf 139100906021037) (lf 68727060930637) (lf 10940022812)) (node (lf 981870491076804746) (lf 58829979607051) (lf 2039929) (lf 133052584837166)) (node (lf 11342766217) (lf 133605092909203) (lf 3408175) (lf 128657491050586)) (node (lf 133603213631667) (lf 6376054863) (lf 3391851) (lf 133603213631667)))) (node (node (node (lf 873787397950750854) (lf 11437260579116744491030) (lf 1876195) (lf 3424633)) (node (lf 14161436819) (lf 21475885112) (lf 1925295) (lf 548894)) (node (lf 88521223381137) (lf 15906513101) (lf 139104127525053) (lf 12483076154)) (node (lf 129205167055019) (lf 12617996333166656798742) (lf 3408193) (lf 136355146301546))) (node (node (lf 900812294652502150) (lf 8120639529) (lf 1908841) (lf 3506559)) (node (lf 819738705199775878) (lf 1876181) (lf 1666395641519816754) (lf 12482723875)) (node (lf 1417385) (lf 936862535504150670) (lf 3162371) (lf 15704342595)) (node (lf 1360121175480811534) (lf 12765570287955625000986) (lf 3539279) (lf 1360121175480811534))) (node (node (lf 24740957921293) (lf 103916399648939) (lf 1630361895557480490) (lf 10200793112)) (node (lf 32437673615379) (lf 7047094345) (lf 68727597867061) (lf 100067235512366)) (node (lf 100616656707719) (lf 50033618231379) (lf 3473695) (lf 138552290541646)) (node (lf 1080961229026295952) (lf 139103053766869) (lf 3514795) (lf 1080961229026295952))) (node (node (lf 113811198697611) (lf 851282596235411612) (lf 132507057873069) (lf 13087506460)) (node (lf 1286173) (lf 120410282221707) (lf 13872528070709319761976) (lf 13087719478)) (node (lf 12416524425) (lf 8929188018558074372242) (lf 3522863) (lf 138553095848026)) (node (lf 8929043885775664726162) (lf 14832771233) (lf 3285391) (lf 8929043885775664726162)))) (node (node (node (lf 4765048839) (lf 100617327796375) (lf 1892455) (lf 3219847)) (node (lf 30238650343447) (lf 811075) (lf 1080992568866095278) (lf 14630469662)) (node (lf 88521156264080) (lf 8707854109071898132620) (lf 139104060407996) (lf 131953878499386)) (node (lf 8633913991695749628042) (lf 14430126230) (lf 3522881) (lf 138554572243056))) (node (node (lf 9597722763) (lf 101717107875993) (lf 136905372803303) (lf 100065222246416)) (node (lf 88520954929289) (lf 56630687948871) (lf 134706483716275) (lf 13825761358)) (node (lf 1876141) (lf 12396716465226405969936) (lf 3350935) (lf 16241942642)) (node (lf 11745452199) (lf 121510733439131) (lf 3424599) (lf 11745452199))) (node (node (lf 918828892453732493) (lf 103366643826858) (lf 130307900334283) (lf 113259898847256)) (node (lf 102814874558611) (lf 14027399305) (lf 139104664576213) (lf 113261375242286)) (node (lf 127005875298439) (lf 63228026183699) (lf 3195173) (lf 126458199326806)) (node (lf 32439284424723) (lf 14832803997) (lf 3408231) (lf 32439284424723))) (node (node (lf 1225023080250851336) (lf 516143) (lf 139104396091565) (lf 15369207836)) (node (lf 121508719730843) (lf 129207314768011) (lf 16712106168) (lf 15369420854)) (node (lf 1400875) (lf 7852499029) (lf 3424567) (lf 16107044965)) (node (lf 12685058227) (lf 1704096) (lf 3457393) (lf 12685058227))))) (node (node (node (node (lf 1335431) (lf 16443154581) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 10403094675) (lf 4228309023) (lf 9298240007367613317292) (lf 136349911810076)) (node (lf 52228882915351) (lf 5436448843) (lf 14020102025498824900700) (lf 136351656640566)) (node (lf 90067113590792198824411146) (lf 1761367) (lf 3391803) (lf 16913309820))) (node (node (lf 13355901063) (lf 100617260679318) (lf 1612345298024710182) (lf 3473789)) (node (lf 47832447049751) (lf 11953940565911115726914) (lf 1657395039200673872) (lf 16107044894)) (node (lf 1368227) (lf 12322848423588720623630) (lf 210015311609918) (lf 13826023502)) (node (lf 12685025453) (lf 66526426865689) (lf 3342661) (lf 12685025453))) (node (node (lf 11476787339) (lf 833265998702641304) (lf 136905372803241) (lf 119856431841296)) (node (lf 828750302635262088) (lf 118210990497927) (lf 134156727763122) (lf 15704342563)) (node (lf 56628003282983) (lf 16174948557) (lf 3547567) (lf 13825253454)) (node (lf 132503030849709) (lf 1810525) (lf 3440987) (lf 132503030849709))) (node (node (lf 25840603750411) (lf 103916399665309) (lf 68727060930667) (lf 136349643374616)) (node (lf 120409073868947) (lf 58829979623499) (lf 9150688575524852891828) (lf 126455514972206)) (node (lf 7046766631) (lf 133605361361107) (lf 3162411) (lf 138552827412566)) (node (lf 133602945179827) (lf 6376087639) (lf 3309929) (lf 133602945179827)))) (node (node (node (lf 1597579) (lf 11437260579666835947558) (lf 8929278099347788546210) (lf 3252619)) (node (lf 14161207443) (lf 175930450886712) (lf 1974447) (lf 11677319198)) (node (lf 10551960982613777399822) (lf 14027432139) (lf 139104664527069) (lf 113262180548666)) (node (lf 129205167038635) (lf 52232641470535) (lf 3522875) (lf 138553901154406))) (node (node (lf 110511187435657) (lf 3825655833) (lf 15504007367) (lf 3408255)) (node (lf 118209782161559) (lf 1745097) (lf 1085497268139327664) (lf 11677319203)) (node (lf 10773348927599370633250) (lf 14027448523) (lf 8658034801) (lf 14631329882)) (node (lf 8707709976289488486540) (lf 50033349713947) (lf 3440975) (lf 8707709976289488486540))) (node (node (lf 13624500363) (lf 1414164371814629402) (lf 1925227) (lf 133050571571216)) (node (lf 50029725442067) (lf 8486430125394151096454) (lf 68727597867123) (lf 16241680498)) (node (lf 56628540137479) (lf 16174948497) (lf 3359007) (lf 131955220676686)) (node (lf 132503030800529) (lf 14832853197) (lf 3244381) (lf 132503030800529))) (node (node (lf 96216999387275) (lf 139100906021021) (lf 68727060930605) (lf 95667980976156)) (node (lf 981886983818403986) (lf 99739700883462732043010058) (lf 13872528070710125199448) (lf 136351119769646)) (node (lf 15637749927) (lf 133605361344659) (lf 3440943) (lf 131956025983066)) (node (lf 133602945163411) (lf 6376054815) (lf 3441003) (lf 133602945163411)))) (node (node (node (lf 1105927) (lf 101717107957927) (lf 1908965) (lf 3449251)) (node (lf 954862087250813074) (lf 581699) (lf 1892559) (lf 1597470)) (node (lf 10805813401) (lf 14027432077) (lf 139104597410012) (lf 15369453626)) (node (lf 129205167022219) (lf 12617996332616565440534) (lf 3440961) (lf 138554169589866))) (node (node (lf 1138699) (lf 8120639513) (lf 66528037642343) (lf 3539327)) (node (lf 963853893275631750) (lf 1026937276964864194) (lf 1666395641519685682) (lf 12483584058)) (node (lf 1482921) (lf 1712209) (lf 3187075) (lf 15705071722)) (node (lf 1360121175480778766) (lf 12765570287955624935450) (lf 3244369) (lf 1360121175480778766))) (node (node (lf 95117487743115) (lf 103916399648923) (lf 15906726115) (lf 95667712540696)) (node (lf 50029859659795) (lf 14027399367) (lf 139104933028083) (lf 102266258800686)) (node (lf 127005875314855) (lf 63228026200147) (lf 3490079) (lf 119861129461846)) (node (lf 1466419) (lf 139103053766861) (lf 3309923) (lf 1466419))) (node (node (lf 783705509597364358) (lf 1135011022027194524) (lf 139104127639757) (lf 113260167282716)) (node (lf 1279072873654468628) (lf 129207314800843) (lf 136905641238713) (lf 113261912113206)) (node (lf 15637881001) (lf 8929206032956583854226) (lf 3162419) (lf 15436914790)) (node (lf 8929061900174174208146) (lf 1802448) (lf 3375473) (lf 8929061900174174208146)))) (node (node (node (lf 10134560903) (lf 101167352135846) (lf 57731273482279) (lf 3375485)) (node (lf 47830836387863) (lf 1630403) (lf 1974385) (lf 827422)) (node (lf 319523) (lf 1695823) (lf 1139544861982818492) (lf 133053390143546)) (node (lf 7315234859) (lf 14430027926) (lf 3547567) (lf 138554706460786))) (node (node (lf 10403029131) (lf 136901614297257) (lf 136904835915977) (lf 102264245534736)) (node (lf 101715631349911) (lf 47834057990151) (lf 134706483585203) (lf 14362001443)) (node (lf 1876149) (lf 14027448525) (lf 3416479) (lf 16644595832)) (node (lf 11745452175) (lf 120960977617098) (lf 3490135) (lf 11745452175))) (node (node (lf 1171471) (lf 103366643826842) (lf 130307900334251) (lf 117657945423896)) (node (lf 120407060603027) (lf 15638012041) (lf 139104664576181) (lf 117659421818926)) (node (lf 6715398561535624495238) (lf 102157552558725185994768402) (lf 3260709) (lf 128657222615126)) (node (lf 63225878470707) (lf 16980353229) (lf 3424615) (lf 63225878470707))) (node (node (lf 114909770817679) (lf 516127) (lf 139104127393965) (lf 126454307012636)) (node (lf 121508719763613) (lf 8634058124478226456770) (lf 136905574121656) (lf 126456051843126)) (node (lf 32438747504683) (lf 14832804051) (lf 3473719) (lf 16108003440)) (node (lf 16443154611) (lf 14765654176) (lf 3482023) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10823d1c3690735 0x176a3d2c297053a 0x18b42a747a78c5a 0x164a3d4c5930a9f) (w 0x1ea414847ab8c5a 0x4323d7c10d0f5b 0x1da3d8c27f01b2 0x151c2ce4077808e)) (q (w 0x17943dac2930f67 0xa4c2a2859a8f6f 0x185c30a459b8aae 0x17ea3ddc5970f73) (w 0x129c30ac6150c2e 0x18b42b547bd89e2 0x9f413d86d48f7f 0x1f0e21b84a68f83))) (q (q (w 0x149a3e2c43709dd 0x1f262a287c78c6a 0x1f3608887cb8aae 0x18ac29347cf84fe) (w 0x18443e9c5490fa3 0x1f5e3d386108fab 0x1f6621b87c50842 0xa4a3edc62d0b09)) (q (w 0x1f7e27987dd8f76 0x15aa3f0c5430bc1 0x1f9614987e38f56 0x18bc29f85870499) (w 0x1f9e13c853f8a4e 0x13c217bc2f7077d 0x18b42fb47d58faa 0x149c253862b0fd3)))) (q (q (q (w 0x9e43e847eb886e 0x151c2ac47d18a92 0x18dc06c810f0fdb 0x164c14847ef8a4e) (w 0x18ac3f9c5490fe3 0x1fde13c87f58a4e 0x6d43f8c7bf0fe1 0x1fee0f682208ff3)) (q (w 0x1ff605581590449 0x9723ffc7bf0bed 0x17fc2aa480183da 0x1f940d948038ae2) (w 0x201e2cb8292900b 0x1bca404c0ad073d 0x43a405c27904f6 0x7540d7480d81b2))) (q (q (w 0x11c03a8071007a 0x6d203ac00d0282 0x1a3c349880f830a 0x204e13c86d69023) (w 0x7c400a481584fa 0x186c2bb48178256 0x78e09781e30ab6 0x13aa2bbc231041d)) (q (w 0xb5c1cf48198406 0x20763f485da9037 0x164c147481f8942 0x7ca411c5491043) (w 0x69428c482583f6 0x1f6c2c948278346 0x20ae147824d1053 0x15be144856f036d))))) (q (q (q (q (w 0x20b62a485930515 0x13e2417c60f0b45 0x1b0400a4831888a 0x152430f48338e56) (w 0x15ae2b581b6906b 0x16c241bc2790521 0xca431988398bfe 0x15ae2a4856a9077)) (q (w 0x14b4356483d8b26 0x21061a583fc907f 0x15f22d9c5d50b65 0x188c2ca45418a82) (w 0x210e148857d8c42 0x52422c3e70d39 0x170a06fc0df01c6 0x15142c648478c5a))) (q (q (w 0x212e31185869093 0x21242e5484d8aa2 0x1adc06f87129093 0x1b0c00a40df8e1a) (w 0x37407086c38e5e 0x187a06fc0df01ca 0x9f4148484f908e 0x1b4c3a0801490a3)) (q (w 0x1c3435b801490a7 0xa9c29e85a68d6f 0xd0415b453d8ac6 0xff41ef83db0ac7) (w 0xf3c2b145a787f2 0x215631885268ac7 0x215e1ef83db056d 0x21661f483ed0ead)))) (q (q (q (w 0x3ba42dc5430ae1 0xada077c0f10016 0xfbc3b340f1867e 0xfbc3a1485d8d5a) (w 0x4c075485f8d32 0xfb434d4861801e 0xefa42fc85f07e2 0x15e2431c2a10546)) (q (w 0x219e2c988658c5a 0x15142c048698426 0x145a435c5570426 0x16f2436c4190836) (w 0x21c62a9886f8c2e 0x1844439c62d0b75 0x154a43bc39510eb 0x151c30048798a82))) (q (q (w 0x16762ce887b894e 0x5243ec7d30b25 0x18ca359c6f50d66 0x149c2b886f58bfe) (w 0x15d243fc1b70ae3 0x8c43b248818a8e 0xf5c15b48838df2 0x221e3118620910b)) (q (w 0x93a444c5450aad 0x16162c985490b0a 0x15142b9488b906e 0x5022a2c557036e) (w 0xa9a2abc75b0d82 0x1b4c0a045738b42 0x9ec34846c18f0e 0xe543f985ba8da7)))))) (q (q (q (q (q (w 0x1fce26b84fc8b77 0x89a446c36b0739 0xe82447c1270256 0xa52448c29f0546) (w 0x24400a489390d2 0x93c425857a912b 0x226626b84c4912f 0x16aa44dc83d0521)) (q (w 0xd2c42b489d8c5a 0x228631185c4913f 0x1a84356889f0d4d 0x228e29886aa913f) (w 0x215c15b834707ed 0x13f428084e3088a 0x229e2988764914b 0x20b6109882d0af1))) (q (q (w 0x1552454c4d709f1 0x22b619488ab9072 0x22be3b0843d0eb9 0x1a3c36e88ad0221) (w 0x1a3c1f786de9163 0xb4614f82d09167 0x22d635083ef0eb5 0x1a3a45bc6170b5d)) (q (w 0x1a6a45cc6dd07e2 0xfac3ab4845908a 0xefa422c84507de 0xfbc39548bb85f2) (w 0x9f434748bd8d2e 0xfac3b948bf84fe 0x10dc21248c18d56 0x1aac1f887529187)))) (q (q (q (w 0x1aac1f78764918b 0x9fc2cd8110918f 0x1ac436d80149193 0x224444780149197) (w 0x1c9c35e8014911f 0x1aa420186a48d7b 0x105420d84c2919b 0x23460938160919f)) (q (w 0x13ea31ac5d50c69 0x882469c4170836 0x17f246ac0a903d6 0x18b42f548d78a86) (w 0x94246cc6110bd7 0x20f414948db830a 0x23763ff84a2907b 0x162446fc6170c0d))) (q (q (w 0x104023808091c3 0x1494290828c8103 0x2396316860291c7 0xa3a473c5470c19) (w 0x23ae28588e98afa 0x17da476c57d0a15 0x188c2bd48ef91ca 0x20d4301457b8c0a)) (q (w 0x13d241ac50b0c07 0x80412f48f18c22 0x221c30948f383f6 0x23d62c2828e8c27) (w 0x156c47bc61b0a69 0x1aaa47cc12f0002 0x187c28548fb899e 0x181247fc54911fb))))) (q (q (q (q (w 0x239430849018c46 0x188c2ee4903896a 0x23ec35646058c0a 0x149429087f891f7) (w 0x14d40004905830a 0x221c2fc45358a6e 0x241e26784b68a6f 0x15e2484c85b0365)) (q (w 0x188c2b645799046 0x210c285456d8b0e 0x15e62bc82108b0f 0x242e11782310ccd) (w 0x1bba486c82904a1 0x1b52487c721030a 0x53410949118462 0x24561e3850a9227))) (q (q (w 0x142a2a3c5470b1d 0x8c43a9458f899e 0x4b420a840c922f 0x24663ed861e881b) (w 0x141a48dc5430afd 0x15ec25b48e991d2 0x247611882928af7 0x13d248fc43711e1)) (q (w 0x1fa42d54921886e 0x1fa62a185988b57 0x23d2491c4cd0a2d 0x17f247ac5250a42) (w 0x249614987e98fd2 0xa42493c4710a2d 0x150e2fe85430b32 0x6622fec7e50369)))) (q (q (q (w 0xf54442419984be 0x842442c3bf0fcb 0x133428d486790ce 0x24ae07383c09253) (w 0x162c496c5ff0be1 0x246e48d85e0925f 0x147428b820509cd 0x24ce0ef824e9263)) (q (w 0x83a2f6c6230bd9 0x24bc2294897912e 0xe041ba492f84a2 0x181c30b85ee926b) (w 0x6d22f7c4b308a2 0x5340db46078ffe 0xa8c1e247ff8a4a 0xf342b149378542))) (q (q (w 0x24e61fc83fd0ac7 0x248249dc34307ed 0x119c28649218a42 0x24fe0be8264927b) (w 0xf124a0c2c1073d 0x119c252494386d2 0x251e30b85de928b 0xada46ec8dd036d)) (q (w 0xf341df4949879e 0x160c47384b89297 0xc3c16b82b691cf 0x128a4a6c3f7073e) (w 0x4d4124494f8a6e 0x254e1bf82b692a3 0x13e4280820309d1 0x7f60fe827492ab))))))) (q (q (q (q (q (q (w 0x74a4a4c3cd1291 0x24ba0e9c1d5026a 0x20d425b41d58a4a 0xe6a497c52103be) (w 0x5c4123432d865a 0x256626684f892af 0x128c283895b886a 0x257629085f70c3e)) (q (w 0x11324afc1fb048d 0x258627c84fd02ee 0x258e07280ad0239 0x3c220fc41f0945) (w 0x181c25240f18682 0x6d2303c467030a 0xa7c1cd496590b6 0x10dc43d857492cf))) (q (q (w 0x8840b588d08aeb 0x14324b4c22710f7 0x12924b5c5490c3e 0x16822a4c5490bee) (w 0x1686153800111ee 0x23de24c84950815 0x7660ec81dd11f1 0x25b6289820509d5)) (q (w 0xada098c1310029 0x6140ea496f8696 0x25c620084c483ab 0xfe24b9c1ed044d) (w 0x9924bac3fd0626 0x14f4097497783da 0x1b741f686de8a7b 0x25ee2a3824e92f3)))) (q (q (q (w 0x25f636f83e70dc1 0x9da4bfc44909f1 0x102a4c0c513040a 0xbcc1e1440b882a) (w 0xe0c261498387ae 0x261e1b383c1130b 0x13f24c4c3d10a35 0x20a4c5c4f902ee)) (q (w 0xf02189c3130636 0x43218dc3c50622 0x132a4c6c3ef013e 0x188c2a8498f83da) (w 0x264e450862e9323 0x16824cac5270762 0xc0a4cbc2e505d6 0x26661e083bf009a))) (q (q (w 0x266e10888790221 0x139a4cec52d051d 0x1f7a4cfc1ff097e 0x4641a847df8a62) (w 0xacc15783f707f2 0x121618c84849343 0x268e1d8896b0b85 0x17124d2c46708a1)) (q (w 0x20bc2db49919322 0xd542d0482f854e 0x8dc149435b86b6 0x25be1a3896e934f) (w 0x26a617480cd076d 0x17c62f885ff0b91 0xba44d5c4550762 0x7fc102825c935b))))) (q (q (q (q (w 0xa0c065810c935f 0x26ce31785269363 0x172c25985d50c15 0x1f263e485ca936b) (w 0x208e29388230c55 0x131a4dbc1ed0989 0x18cc29349b983ae 0x26f62d885ff1377)) (q (w 0x8424dcc4cd1371 0x1bc243cc10d10f2 0x11d40a049bf88e2 0x13f44c5896103f6) (w 0x14a44df86ea9383 0x65c4bb49bf8a5e 0x5a60b488d09387 0x18ac316861f0a11))) (q (q (w 0x188c4d949c58a4e 0x272628389c78c42 0x89423a81550281 0xe5411486eb0136) (w 0x18442de84f30f8a 0x18ac318862d0c2e 0x1ac426684e10a4e 0xa1c2dd41558dca)) (q (w 0x20540aa4475814e 0x130c26c86ef131e 0x149c37a85e082ab 0x1bac21b842109c3) (w 0x10843eb84f489e7 0x13cc37345bb886e 0x1bd640f842089e7 0x18aa3ebc4ad09f1)))) (q (q (q (w 0x131a2a4c5270a92 0x1b9435884d91382 0x16fe2ea85be903f 0x25ae293896b0c55) (w 0xaf41f484750d1d 0x25ec31b44758dba 0x272e22b84c292f7 0x273637384750da9)) (q (w 0x6b403f80510029 0x121c1a881ef01de 0xfdc265898f1342 0x115c244845b07f2) (w 0x1ac41c184dd0566 0x128a03fc6db0dca 0x272a22dc62d0bee 0xe6c36f89cd00fe))) (q (q (w 0x1b8424986db059e 0xfe408d835080ff 0xe0c4e6c48907ee 0x195c4e589cf8566) (w 0x207c377807f074a 0x1b6c167839b0dbe 0x29c458407f8926 0x18ec34788bf00c6)) (q (w 0xfe41fb811b066e 0x151c31b481f8dba 0x1432458c52704a6 0x205412789d19232) (w 0x24400a80e90dae 0x1ac436d80c903ae 0xf541c186f1098e 0x1fc1e283bf078e)))))) (q (q (q (q (q (w 0xbec00a407f88ca 0xe6c1ce82cf011a 0x274e45f852685f7 0x142431086230c5e) (w 0x1bc4266846512fa 0x188622e84c309ba 0x188417e88950781 0x130c265838305f6)) (q (w 0x1fc22e86db0d62 0xbee3d9899c80ff 0x195a22ec59f0b05 0x9c1ce4583903e) (w 0x12f40aa40278736 0x124c36e82bd00fe 0x115c26541558dce 0x1b7c4be89cb02aa))) (q (q (w 0x11d20aac07f004e 0x55436a86e70926 0x1fc37080270dbe 0x195c24989ce82ab) (w 0x272c26c86ef074a 0x1fe03f80270dbe 0x115e293845b0c55 0x11644a5807f02a9)) (q (w 0x5563ee84f480ff 0x16f430b85530219 0x116e1d2858288b3 0x270203fc49100fd) (w 0x136426184c70812 0x1ac403f89bf0dde 0xb3c1cd407f8dca 0xc541fb4475804e)))) (q (q (q (w 0xadc310c3190b07 0x1fc37286db0fbb 0x207e01288d080ff 0x1b5244ac21f0442) (w 0x26fe40a828703da 0x87c1108137103d 0x9e44e8824c903f 0x272e0f688149383)) (q (w 0x25824e7c0a70219 0x18844e8c2b70702 0x275637286db00fe 0xdfc4ebc7d707ed) (w 0x275423982b70702 0x11ce03f86db0dca 0x33445f84590721 0x19bc15e83a5013e))) (q (q (w 0x268436e868f0cae 0x1b6c15b8493139a 0x25f436f84598dca 0xd9c1b1837f0dc2) (w 0x1b6c3728621056e 0x11cc377807f06a6 0x108203fc4890dce 0x168c1534473886e)) (q (w 0x128429b85068b47 0x2766102825e93ab 0x13e203fc49100fd 0xe0427c443d887a) (w 0x2776266850a93b7 0x11d24efc4d70a2d 0x277a4f0c6db0926 0x1b9429586f110ae))))) (q (q (q (q (w 0x27744b049e38db6 0x18ac316861f0dca 0xe5c1d7810c93cb 0xaf4192868f014e) (w 0x16f431b859f0ab2 0x17fc2d886310c2e 0xebe37385270c66 0xf241fc81190cdd)) (q (w 0xce44f2863b078e 0xebe3758527075e 0x16f617983cf077d 0xf7c4ef46178dc2) (w 0x279429346318de2 0x279603f86eb13c6 0xce41fd81190c75 0x18c34743fb866e))) (q (q (w 0xfdc1a4863b13cf 0xf2433783fb0652 0x17fc2d889e5078e 0x1bac4f185270c66) (w 0x22fc37382bd00fe 0x124c36e8979056e 0x278436f86e50db6 0x1b9436d82b70c2e)) (q (w 0x1b9436d82b70c62 0x169415343fb80fe 0x16961f58526854f 0x130c26581ff09d5) (w 0x17fc31989d28c63 0x1b7415e84210bc2 0x10dc29783e70926 0x100437386eb0dde)))) (q (q (q (w 0x1b941fd85050c62 0xadc30b89e10dbe 0x221230bc6e50db6 0x22fc3f5488585e6) (w 0x1bbc29783f7066e 0x22144f0897d10ae 0xadc37386170de2 0x1bac1fd86e50db6)) (q (w 0x185e488828e87f7 0x108421381670875 0xfee24483fa82cf 0x1f0221dc5d50b95) (w 0x12244b045d59396 0x22161fd84d90dca 0x149a4e5c0e90789 0x1eac2e1497b92f6))) (q (q (w 0x27c43b84ee8f57 0x1a3c15e8437074a 0x273436e86eb0cae 0x1b9a43bc4930912) (w 0x1f7a4e6c6eb0fd6 0x46c32b83a5046e 0xfe41fb82b306a2 0x278443b86de8caf)) (q (w 0x1b9c44286ef0566 0x1f7e1fd8383099a 0x27844be82f712f1 0x1f7e1fd83830fbe) (w 0x149c43bc9bf0d1d 0x10842f085ff0c66 0x1b7c15e86eb086e 0x145a2f0c6ef0dce)))))))) (q (q (q (q (q (q (q (w 0x178426349bf87b6 0x1b7424484c30802 0x1b6c24984750926 0x25e22f0c7df110a) (w 0x178424986db08ea 0x1b9c23986ea8bc3 0x177e45b85de8fbf 0x14a437884dd137d)) (q (w 0xaf445f84f2916f 0x1bbc45b85e093c3 0xfee03f83fb110a 0xa1c2d280631075) (w 0x17864de83248b4b 0x20ee29389930769 0x215c28b488581a6 0x279615e83249327))) (q (q (w 0xe6a1fdc49107f5 0x278436f49e98592 0x1b9c1b3836310b2 0x14ac20084930dba) (w 0xfec25d89930de2 0x1bac37286db00fe 0x99440a48598912 0xdcc15e809309e6)) (q (w 0x122437386db0dbe 0x124c36e86e107d2 0x172c31a89d293c3 0x1b841f480c9076a) (w 0x205444245cb8dba 0x19bc2e582650dae 0xd4c36e86e107d2 0xf3c24983e1078e)))) (q (q (q (w 0x1bc42958859056e 0x1b6c03f84bb1326 0x118424486eb0dca 0x172a31ac3fb0982) (w 0x99407c866f0792 0x1b84375852b04ba 0x15643d8868e93a7 0x18dc1cf859f0136)) (q (w 0x205427985270572 0x14ac1fc89d30dae 0x1b8436e83e90dd6 0x2784249863506a6) (w 0x264c378852b10b2 0x1b9436d807f0976 0x130423084890dd6 0x1f0a279c3fb0802))) (q (q (w 0x18b42fb83f7066e 0x1b7c15e87df0bb6 0x1b9c31a84f306d2 0x14ac20084930dba) (w 0xfec25d89930de2 0x1bac37286db00fe 0x258437744f38912 0xfec37284bb09e6)) (q (w 0x21dc2f044f38912 0xdfc1fb84c5066e 0x124c36e83fb0702 0xc4418783f68ab3) (w 0x1b942ac82b70bb7 0xaf437083e90db6 0xb8c24986dd0dbe 0x13cc373807f08c6))))) (q (q (q (q (w 0x274422c86ee8ab3 0x1b6c37282b306fe 0xfa424483fb06a6 0x116637384930dba) (w 0x13ac4b6813b0331 0x63c4c0825e8333 0x58231ac3e1102a 0x586110822702d6)) (q (w 0x1ac40cc8635075d 0x124c36e83e90912 0x1b6c22c82b70a0a 0x66627984c50dca) (w 0xd2431d85a50d1d 0xfdc36e83e9066e 0x2540b086d50332 0x14005808f0126))) (q (q (w 0x1ac422c82b706e6 0x1b841fd86db0dca 0x124c36e86df057a 0xe420ccc5590dce) (w 0x244422d84f510ea 0x1404781610daa 0x12fc3778373086e 0x215c4c989df0702)) (q (w 0x1b7c15e81990de2 0x1fc36d86e50d62 0x1bac37383fb06a6 0x1b7437083e90912) (w 0x176c23141618926 0xd8c15b84f300fe 0x1b9436d83fb02c2 0x1b5c0f686168333)))) (q (q (q (w 0x164c2e283b501a6 0x18ac317862d0c46 0x19bc1e385d50a4e 0x2584377839187c2) (w 0xd8c15b8353097e 0xebe37086e50db6 0xf1c1a985cb0c69 0xfa40cc83af098a)) (q (w 0x122424986dd0dc2 0x5841b182b709e6 0x66637286db07f6 0x116637888ff0c55) (w 0x116e1da88ff0b85 0xf1c0cc84590a4d 0x1b6c1b182b707be 0xebc26284cd0dca))) (q (q (w 0x1b7437083e902c2 0x13cc1fd84890926 0xebe031810e8333 0xfdc2ea83370fd5) (w 0xae4194445987d2 0x26c2ff839f0b62 0x13ce29387cd0c66 0xca227ac22f0525)) (q (w 0x18c279455993ce 0xd2445f863b0d1e 0x1b841f483f7066e 0xadc0cc84930dba) (w 0x1b6c372816106c6 0x16c42ac416187f6 0xaf429386330bfe 0xd2431d83370dce)))))) (q (q (q (q (q (w 0x43a0ccc3cf07ee 0x662279c063115a 0x1b7c4bc82b7117e 0x1b940b0836906ce) (w 0x124c36e83fb0db6 0x278c29786ee82c3 0x1fc24486eb02c2 0x586152840c80ff)) (q (w 0x7da0ccc12d0815 0x49c0af41f78256 0xdce151837282bf 0x13a21fdc41b09cd) (w 0x4b4207440b8836 0x7d609581f4881b 0x66a1bbc2a306ed 0xa84180419b8252))) (q (q (w 0xdc615183708603 0x58a1bac2a306e9 0xa7c1674163824e 0x7ce09581f2853f) (w 0x13aa167c41b1031 0x4a40ce440f8836 0xc161508304833b 0xc0a241c4190905)) (q (w 0xa8417f43038542 0x112e20b844a85ff 0x121a226c4170899 0x106424044878832) (w 0x139e09588248903 0x23da274c2a31269 0x106c4cf44eb825a 0x16961c1896c8ab3)))) (q (q (q (w 0xbba2d8c52f0f89 0x47c0a842ef8532 0x54614d835e823f 0x1012090c121030d) (w 0x4942034187824a 0xd7e1f587b0824b 0x15da202c52f0fb1 0x1a5c44f440784f6)) (q (w 0x170e14389ce8aef 0x26820f1c12303c5 0x205440845c587ba 0x17fe143899a8b97) (w 0xd6a14cc299132d 0xfc4279435b8536 0x185e46988a489e7 0x2311c52d0fe9))) (q (q (w 0x14ec00045398a72 0x14ee2ad812e8003 0x4ba2adc55d025d 0x1584097455d8abe) (w 0xfce2e883f2825f 0x152a293c6370a4d 0x167c2a6454b8b3e 0x157e30d85668a9b)) (q (w 0x168a2adc61d0ab5 0x17d42ae45618c1e 0x14e62e985388abb 0x2153c5d3054d) (w 0x49c00a40018b22 0x4ce0998014824f 0x52096c12d0029 0x4ac00a41298252))))) (q (q (q (q (w 0x159e34680148257 0x522c8c6c50029 0x1b3400a459f8d9e 0x174633680148b47) (w 0x522e9c6d10029 0x1c0a040158d92 0x360068140800f 0x502008c0110281)) (q (w 0xa740c341418d72 0x49614e8124830f 0x4920c3c411030d 0xa940cc41258822) (w 0x103620a840c853b 0x1562208c41509d5 0x106c2d244eb8702 0x4b6152812c8ab3))) (q (q (w 0x159a0a0c7310281 0x1ccc2c845678d2e 0x167e39e859e8b23 0x17422d1c73b0b45) (w 0x1cfc2e945a58cea 0x5639b80148ba3 0x170a2e9c3611295 0xa0446d45c387de)) (q (w 0x17d629787c28503 0x215c307c52d0de1 0x187629886ee8c37 0x273203fc49100fd) (w 0x18ae2948337117e 0x1b74316c2e913c9 0x18ac4dd848d1072 0x1ba437086df12fa)))) (q (q (q (w 0x18ae29486e7066e 0x18ac1cd833108e9 0xfdc37886ef0baa 0x130c26e84d90706) (w 0x1fc36d81990996 0x119c4c986f08c57 0x1b6c21b84a108ca 0x18be03f86e90dca)) (q (w 0x123437589d10dde 0x20e446b862d0dba 0xe0403f86e91376 0x1b9415b83630dbe) (w 0x1baa319c6e70db6 0x18d645b852f0952 0x274431bc4ab09f1 0x175431986350dde))) (q (q (w 0x25f41fb84c5066e 0x18ac1bf83630702 0x1b9415b807f0332 0x16b2315c6e10db6) (w 0x86427346339142 0x1b6c0cc84c28c6b 0x235c251463b80fe 0x175445984568cdb)) (q (w 0x119c2948027086e 0x1bc4377812b0dd6 0x137426c82f91276 0x130c04883bf1332) (w 0xd9c4c383cd0996 0x66437282b70c56 0x1fc37486e70db6 0x6642ea84c488af))))))) (q (q (q (q (q (q (w 0x4aa315c07f0db6 0x1baa337c00d000e 0x18be19b83470c5e 0x235c317839107ed) (w 0xfac34743919376 0x13141a983910c5f 0x115c03f86db0332 0x18ec373862b0dc2)) (q (w 0xba44ca43918dde 0xf1c24686dd0ceb 0x1b72346c34707ee 0xd4c34683e9091a) (w 0x1ba422b86e512c2 0x1b841c8863b00fe 0x11ec4c943918c56 0x14a429786f10dd6))) (q (q (w 0xfda315c6e50db6 0x1b944b083470c36 0xe4431586ef0db6 0x254262439188ae) (w 0x116436e437386e6 0xfdc1a3833f0dd6 0x1b94265863107be 0x142a22cc6ef0566)) (q (w 0x66422c461b929e 0x1fc22b86e70db6 0xd1c19f849c88b3 0x116622c86e08c57) (w 0x1f4a31dc8870a11 0x1b84346c61f0c5e 0x1b6c0cc84cb0baa 0x13341e3850b00fe)))) (q (q (q (w 0xe4422c84d70de2 0x1b7c4de862c88b3 0xcfc36e847507d2 0x1b9c22c83f7066e) (w 0x132c2ea86e90dc2 0x1fc22b86db0332 0x1166025819a8333 0x103c12f825d0276)) (q (w 0x25a2358c8570ab2 0x9da35cc005011e 0x25dc12f86c58346 0x1bc426d845b0192) (w 0xf1c1f088570d62 0x1b6c40a87c107ee 0xd4c26686e10dca 0xacc3158525097e))) (q (q (w 0x1fc22b83910332 0x97c0d1819a8333 0x1bc4346891488b7 0x1b8437286db10ae) (w 0xfa43f5468d899a 0xd1c19f86eb0dba 0x1bbc34683f7066e 0x6641c886e10dce)) (q (w 0x1f4c47e468d88ae 0xf1c2c386f08d63 0x1b263f484a48b0f 0x1b7423383e91389) (w 0xfdc1a3833f0dd6 0x1a3426b86f10b0e 0x1fc37486e108ae 0x6660cc8391099a))))) (q (q (q (q (w 0x66430e84d70c1d 0x18ac1fb41998722 0x66422b83cf00fe 0xe4611782108333) (w 0x170a22bc45d0421 0xdfc4c24587819a 0x13141c084ca8b87 0x1a36455810e8c57)) (q (w 0x125c36e46cd8656 0x1b4624586ea8d9f 0x26ec49686d5934a 0x100437886cf05d2) (w 0x131c2ea86e90dc2 0x25f44f486dc8daf 0x170c37086d707d2 0xf341ed837f0706))) (q (q (w 0x36e06d81208daf 0x1bc2398c42f0735 0x114423289bf0daa 0xba420089bb125a) (w 0x66424586568dab 0x1cc436f4657863e 0x133426c86ef0cae 0x266437088bf0daa)) (q (w 0xadc36b86e9063e 0x1fc0cc86db0dca 0x1bac23385488dab 0x66436a86ce8a93) (w 0xe6c15c85e08dab 0x1b8417486570dbe 0x1bbc26686dd1332 0x17541fb833709b2)))) (q (q (q (w 0x1b54261862b0dae 0x1b6c37282b70332 0x15222f0c07f0dd2 0xcdc2ea85e11276) (w 0x130c26e83f70de2 0x1b5c37486d50c56 0x66436d86e5056e 0x36c29a454980fe)) (q (w 0xc3415385730ad2 0xec15f82bb033e 0x114422a83b10772 0x24b421d8327064a) (w 0x1b8c4dd87c71072 0xee17486af0db2 0xd4c1bc86dd117e 0xd9c37083630dbe))) (q (q (w 0x15241fb83370dd2 0x1b6c37282b70dae 0x36e200807f0332 0x1bac1fb83371289) (w 0x67e37487d30bee 0xc3628d81ab0905 0x67c3784569937e 0x125c06d419f8ad2)) (q (w 0x35c34740db8332 0x175c15f80390a72 0x61c19383250772 0x1f1c01d88390876) (w 0xba435786d91376 0x107437484b10dba 0xfdc19b86df06f2 0x67a01dc6d70baa)))))) (q (q (q (q (q (w 0x18ac2ea803b1276 0xd8c1c086e101b6 0x1b5c2a4835306ce 0x66436d86e5056e) (w 0x2664370403b80fe 0x1b744bc83e906c6 0x1b5c01d84970db6 0x1b9415b819900fe)) (q (w 0x18ec2fc403b8db6 0x36e42783b680ff 0x269a0cfc4d90879 0x1fa441b43798b26) (w 0x15ce1e489a88a93 0xa522eac8d70949 0x210c28645e18fd2 0x18ee3e489a88bf3))) (q (q (w 0x3400880071195 0x1abe1a984c68caf 0xc9a36ac8bf0fe9 0x1a3603183390d1a) (w 0x25c236bc0cd1319 0x1eb44c646d983ae 0x17e623385f88dc7 0x116e0f6845b12ed)) (q (w 0xe82398c30f077d 0xfa436743a186da 0x125c4bc46cf8dc2 0xefc17888b88f5b) (w 0x1b3c1e787ad06d2 0x14cc0cc803b0daa 0x16ba01dc1990da2 0xa620ccc4b311be)))) (q (q (q (w 0x18cc1d8435d86ba 0x119c17489a28d9f 0xec421d85e28da3 0x1b5617482bd0842) (w 0xcaa3d6c7c11045 0x1ecc14a47b19072 0xe0428d47c38c52 0x1f360ef88788f8b)) (q (w 0x17a23ecc09b073d 0xccc1cd45e98002 0x23644d24333877e 0x1f7e26784030b62) (w 0x1eba3f5c36108e9 0x119c4e247af813a 0xde62a783789023 0x11b6237846d0a79))) (q (q (w 0x1bc2237c4ab13b5 0xc3428b453d8c46 0xf0a40cc4e3061b 0x145a412c2e30192) (w 0xb8c1df484389c6 0x1674149485986a6 0x13e411484350b3b 0xaf4210487589fa)) (q (w 0x21e61e483b490ef 0x25435c489f819a 0x229610283fa8d73 0xec2456c8df0b8d) (w 0x229428e48b7936a 0xc5618a88a58a2e 0x16d232bc6e50cad 0x119c28348cb8f66))))) (q (q (q (q (w 0xae41a9839a91b3 0xe6c047837691b7 0xd8c26148f7873e 0x137c26248fd89ba) (w 0x23fe162839a89bf 0xf0a46cc4cf11b1 0x207a488c0e905fa 0xe7a40fc40f059e)) (q (w 0xb1c15b42cd859a 0x24b60eb8210922b 0xdd249ac0e104c1 0xa324a5c3c30126) (w 0x1354269846d046a 0x23da4a7c50d0a16 0x23da4b6c2af05ae 0x253a4b8c2af058a))) (q (q (w 0x149c4d987b3110e 0x24c18183c292f3 0xc0e4cc83750016 0x87a4bec339094d) (w 0xb1c1cf498183da 0x8940fd81f6930b 0x2cc1664995844e 0x266e1c18954932f)) (q (w 0x267e157844512a9 0x8924a5c94b077d 0x57a216c39f085a 0x10cc012816b0436) (w 0x8ec27d49a1873e 0x9a428d49a389ca 0x96423149a789ca 0xbcc4c184770a3a)))) (q (q (q (w 0x98404881f484b3 0x12440b0498384ba 0x255212cc259136b 0x4824dec2af05b6) (w 0x89a090c53b0abe 0x8ec27e455f83d6 0x816102840a938b 0x11044e6c23f0a01)) (q (w 0x15262a484a68883 0x273e22681370815 0x27121aec35706b9 0xdbc26549c589b6) (w 0x27460d5851a86df 0x97a4e9c09d0219 0x7a426349e183da 0xdcc26149e389b6))) (q (q (w 0x1ac626686b086e7 0x13e2178c2f11295 0x138c4b046b18d62 0xe0417b49e5855e) (w 0x206415b49e78706 0x1f9442182b69033 0xadc23b88a49087 0xabc16088f688ef)) (q (w 0x10e40a4842293d7 0x10e605381108293 0xe720f1c1f903c5 0xe7a0fcc36d0162) (w 0xc444a949ed8432 0x27be0eb84c492a7 0x12da4f8c7b50c19 0xacc24149f3899a))))))))) (q (q (q (q (q (q (q (q (w 0xb041b6839a93eb 0x27e640b825e93ef 0x94248fc7d3123d 0xb041cd48499092) (w 0x215c23b49fb86d2 0x27f627284fc88ef 0x1b3e17486cf0c59 0x1fd44ffc5330dd5)) (q (w 0x280e28784f89403 0x138c1ed84ad0a2d 0x13e437286db12de 0x1b9436d896f09c6) (w 0x281e29987f4940b 0x1b7c1ce80bf0239 0x195c1a98359039a 0x12bc2018171116e))) (q (q (w 0x135c272850f0dda 0x1ba427c82e9099a 0x122430b84450dce 0xff450386eb0916) (w 0x1b6c3728857078e 0x188c37883f707c6 0x1fd430e86e10dba 0x1bc450289fe8caf)) (q (w 0x18743fa86570c46 0x123437546578fea 0x195e32b87f50a66 0x183a36ec09506e9) (w 0x195c3fa83f707a2 0x138c3eb88428c1f 0x25bc373c3470696 0x1b9436d853d1402)))) (q (q (q (w 0x1fd430e860f0cae 0x1354269846c8a7b 0x134e06983b488db 0x1356012808f024d) (w 0x1c1a307c2cb073d 0x12c094461d846e 0x1b6e3e082908caf 0x20da374c7e91289)) (q (w 0xf7415b4843921a 0x24361fb88b787c2 0x1bf4008800d0d65 0x24c1df46b3800e) (w 0x21cc47849ff8786 0x1ace37e86b290e7 0x5520f8c1f104bd 0x136c2624155886e))) (q (q (w 0x24412e41e983d2 0xfac08748f184c2 0x26c22b4a01819a 0x189c46b894488af) (w 0xa0448c893c940b 0xa044b2858a9233 0x1f941e04965830a 0x28260a181b68fcb)) (q (w 0x25824cdc99b09f1 0x12824e7c955139e 0x18142594a0b91de 0x149429085428c0b) (w 0xe6c26a839e941b 0x84c48d8426941f 0x281650285089237 0x19b2471c7b311c5))))) (q (q (q (q (w 0x1832313c6270a42 0x1484445466d91c6 0x8bc2bc4a118a4a 0x284e046812a8af3) (w 0x132c26181ff03e5 0x224e117889283e7 0x20da50ac3690995 0x6140d946e98dd2)) (q (w 0x24260c28908942f 0x15b60da856d0499 0x4dc0b581f70441 0x12ca50cc99511a2) (w 0x238425b4a1b8806 0x133403f84a291c3 0x287628084fd086a 0x1dda469c8d30f05))) (q (q (w 0x6144024a1f892e 0x288e16c839e9443 0x28962c98865041d 0x91a513c065036d) (w 0x28a627e898b0402 0xe42515c5130409 0x15b21c8c5250a82 0xc64231456d8a4a)) (q (w 0x121a516c2f30786 0x24143c84a2f8356 0xf0a375c71d0dd6 0xdd64e5837506fe) (w 0x1f92309c6130a11 0x24dc15783d50f8a 0x135c4df83728f8b 0xb4616c82d0920b)))) (q (q (q (w 0x18024dfc38309f9 0x26fc07848e391c6 0xa4c3dd8920937f 0x14942908237074a) (w 0x14c02a88f88f77 0x15620184b480a7 0x146247cc4d7136d 0x105c337847904da)) (q (w 0x262c27c84e703f6 0x130c151809509fa 0x18e2490c4d7098a 0x190a518c06500da) (w 0x28ce518869900c2 0xf0a51ac8b90a79 0x15c40d94a37879e 0xbce1798a368ae3))) (q (q (w 0x1c3c34c80cb0ced 0x28ee05385fe9473 0x28f629685330f39 0xf9251fc04d0601) (w 0x29061fb83fd01f6 0x290e27381ab04c2 0x6bc13583e507ed 0xabc15689211486)) (q (w 0x12444b0836905b6 0x19bc273818f0912 0x2544c584fd03f6 0x105c26284c30546) (w 0x28fc1304a4389f2 0x63c0d481a708c6 0x118c0218300947f 0xda451f8a43035a)))))) (q (q (q (q (q (w 0x12444b082ad0926 0x19bc273818f0912 0x2544c584fd03f6 0x105c26284c30546) (w 0xeec1fb41ad89f2 0x9841de83f68603 0xdcc18084630356 0x258415782db035a)) (q (w 0x19bc0c784890922 0x13e427381fb082e 0x25415184fd1316 0x9820d6c4c50986) (w 0x1c2cf4301945e 0x1ada517c781001a 0x1ade38b800d000e 0x58e0e1849902c5))) (q (q (w 0x1ada319c633064d 0x9fc36946b78022 0xef41bf83768da7 0x1c0068566947f) (w 0x16ac1934a438d42 0x1a840088a428b57 0x14641c183fa9487 0x36c49e4a458a3a)) (q (w 0x36e292852305d2 0x23ec481c90309e1 0x75c0f686a9119a 0x13c2523c6ab0a46) (w 0x1aa2309c5230c26 0x184c26688fb098a 0x1a943568467148e 0x18e2309c6ab086e)))) (q (q (q (w 0xaf403986f50672 0xe74022869b0ace 0x11940d48a3f0386 0x1a6429185190a36) (w 0x133448146f58d46 0x85c35488cd0dea 0x9840eb81ed0432 0x184c136825d11e2)) (q (w 0x104435186a7086e 0x125424d8499091e 0x1a5c3558a430312 0x9e411485230d26) (w 0x8f41208239117e 0x18ac16742398da6 0x9fc11c423d898a 0x12d445683b68473))) (q (q (w 0x1bd6100825c859f 0x120a456c26d1305 0x14640cd8319091e 0x145a0cdc8270a36) (w 0x7ec37a498393a2 0x1bd620884c483f7 0xc92015c02b00a5 0xa41cf405385d2)) (q (w 0x29264c5824693a3 0xec415c87b10b91 0x1ec60ac82268b93 0xada525c27b0df5) (w 0x7d412f436586ca 0x133c3c94a4d91e6 0x2946245829c949f 0x25d41f24a538912))))) (q (q (q (q (w 0x135c28c497587f2 0xbac172835a94ab 0xd6e18c848285d7 0xf92357c4cd0d5d) (w 0xfe452bc2ad055e 0x14641ad851a94b3 0xe7401380b486b7 0x1cc037856694b7)) (q (w 0x2896512828c94bb 0x297e1a4834d056d 0x72e0e581c71485 0x128a530c52b0945) (w 0x215c28e4a63886e 0x61424486a494cb 0x145c27188a30ff2 0x9e4519885712de))) (q (q (w 0xd2c532826d0d26 0x299e34b86a108fa 0xd0c533848f0d1d 0x29a602680ea94cf) (w 0x1462533c34f14cd 0x23ca535c4e504d2 0x123c27d81fb08b2 0x23ce222885688b3)) (q (w 0x1394350869708b2 0x11665358471134e 0x14042878171095d 0x1a5c42b857712fe) (w 0x111c24f85050d42 0x914137811c94db 0xfda281c5030a36 0x29c62718a6f92de)))) (q (q (q (w 0x290c5368a739316 0x1166350869708b2 0x29b4350869714e5 0x29d627284f894db) (w 0x80442b89d70a3d 0x111427286a10d2e 0x290c2728a7509fa 0xba41db4a6d94da)) (q (w 0x29e64b789ce94ef 0x1a9424a88bf0c45 0x1a8c35483590d9e 0x1a6c19b83c90d32) (w 0x1a8453c838108ea 0x124c28282db0d2e 0xf244ea84670d4a 0x10d429584cd066e))) (q (q (w 0x124c34c46238d4e 0x119c352862307d2 0x133419b83c913aa 0x188e353852b086a) (w 0x1a94233807f0941 0xcdc311869d13ce 0x1a9c2958435099a 0x136427186ad0686)) (q (w 0x1b3e350869701e2 0x275253cc0e50781 0x119c22884b30756 0x1aa429586a5119a) (w 0x239453c869d0926 0x129c34985f70bd6 0x14ac367866b0a92 0x138c26c83810d5a))))))) (q (q (q (q (q (q (w 0xd0c07889bf0d4e 0x133419b86a10d2e 0xeae35184f7086a 0x1ab431185c50cd5) (w 0x15261d584d909c6 0x18b42efc5df0841 0xaf41f486a5119a 0x181630284208c47)) (q (w 0x1a3a2a4c4ab0a91 0x152452f8a33092a 0xcdc35086970652 0x15261d5869907d2) (w 0x26c10682230d21 0xd6425b839703ae 0x1414f420d8286 0xe04111c37711ee))) (q (q (w 0x83421244b788ea 0x16bc480886f128e 0x1524311420d8b5a 0x12dc34d82bd041a) (w 0x133419b86970d52 0xb6c27b84350752 0xeac34c83e90d46 0x6d401c8250841b)) (q (w 0xe60c287bf0fb6 0xada1d5c18508a5 0x119c50e44b7887e 0xacc1a845498a56) (w 0x25541fb85af855e 0x223c41946239336 0xe6c16c82b68d1f 0xfdc2e983bd079e)))) (q (q (q (w 0x1b3e05885668ba7 0x223e1cd82d908e9 0x1a6435280db0d4d 0x26fe24d8495091e) (w 0x89410f808d03ed 0x287619b83f693ab 0x29ee1a1834f1465 0x29f61cd82d90a01)) (q (w 0x97c13081931425 0x29fe1e983f89427 0x1042206c2a50819 0xa8c26a4411854a) (w 0x28ae1c18a2a89ab 0x121251fc093147d 0xa8c4a944858832 0x2a06296883692a7))) (q (q (w 0x19ba4a2c52b1289 0x14a42c7466f8022 0x24f6295893c8b1f 0x26a23d8c0b30f61) (w 0xfa431649a987d2 0x227e1f5889e8c5b 0x15ca1d7c3f1075d 0xfac406457387d2)) (q (w 0x267e158899e901b 0x298a21cc3ef0871 0x218c4cc4a838a5e 0x18c64678630950b) (w 0x210a4f2c2b513c9 0x14ac48c484384f2 0x1ba629986e89233 0x1f12543c27b09e9))))) (q (q (q (q (w 0x841ce47c5856a 0x26b61f489ac9513 0x23aa346c3f10d19 0x104c23648eb8a5a) (w 0x1fe613e87f888db 0xc0a449c27b1125 0x9f40aa430390c6 0x2536448894c82ab)) (q (w 0x19ba36ac3ed0da9 0xa0c406466f8282 0x10e614384388507 0x210a406c52f11b1) (w 0x14cc54348438a5a 0x19d61f4867491b3 0x1f9a543c52d0fed 0xf5c12c47e78a5a))) (q (q (w 0x556299815484b3 0x120a303c52b0c0d 0x1c5c35b4a8b834a 0x18ac20784c48d6f) (w 0xc00280ea881f 0xfc413f87f481d7 0x1c44160870f0d26 0x46c32d80c90dc6)) (q (w 0x1c8a371c69304fe 0x1b8c29683f707a2 0x3be16b811901de 0x2342092c5d90249) (w 0xe7a0fbc1f7000a 0x21cc1ca45d9853e 0x149429182bd086e 0x47e2b2811e8dc7)))) (q (q (q (w 0x17422b2c4370d55 0x1e0c003800d0022 0x1d8c267876690e7 0x132626684c8951b) (w 0x88201ac2df0069 0x7b411e4a8f815e 0x103c0ab829c9523 0x24fa549c1ed1302)) (q (w 0x121c231493f8192 0x1e1a179c2fd05e6 0x121e3c18781099e 0x97254ac05b035d) (w 0x11454bc1c3042e 0x34008812c9533 0x19ba54dc415000e 0x23bc2514a9d83ca))) (q (q (w 0x148c2018437096a 0x98402680ec91df 0x12fc52d4a9f91e2 0x1a8c46688769543) (w 0x10dc27848778d36 0x1b8e1d286e29547 0xf0a552c369004d 0x56445f4aa781ca)) (q (w 0xbf44e54aa98ace 0x23543fe85669397 0x14de29b89448ffb 0x26d423148d5927a) (w 0x26040128220936b 0x8ec10f4aab83da 0x2ab63508a43153a 0xce429185e11289)))))) (q (q (q (q (q (w 0x72e0e588be955f 0x1e9c27e89ed10ed 0x25f412e85f7092a 0x69c0e288010c72) (w 0x126c34c81890a46 0x27b624c82790d26 0xca419c8a5d0c71 0x21dc15e85e30b66)) (q (w 0x7ac10c8a230d36 0x10d413c86930a4a 0x159a2d9c05f0d46 0x994010808b008a) (w 0x26dc2d98a5d844e 0x70c24a841109fa 0x1a6422682d913da 0x22fc0c4849b0932))) (q (q (w 0x1a9c13c8693086a 0x297434945b3826a 0x16cc27c49ed84f2 0x178629185e094bb) (w 0x20e431683d10d39 0x12d41ce86090d36 0x147428c8a3f099a 0x8642f089450d5a)) (q (w 0x100c0eb86d30452 0x1aaa2f0c3390d52 0x129c21a84370a02 0x13ea558c6a70a46) (w 0x133428c88fb0b66 0x2ac42fb88e5096a 0x75c20183390bc2 0x98435286a30d32)))) (q (q (q (w 0x125424c849b04ba 0x4ec0e586a70352 0x200435481c50c72 0x1a4c0d381890da6) (w 0x22fc0dd81c584f2 0xaf4544869a8377 0x17c02283290ace 0x159421141cb8a4a)) (q (w 0x70c54b814309fa 0x12e426683530396 0x23c446681d7096a 0x1aa424a825d04c2) (w 0x6ec13c86931002 0xce444e87a711ca 0x1a4c45f81890da6 0x178455841bb84f2))) (q (q (w 0x6fc0e089ed04c2 0x23e42528465093e 0x125435289450d5a 0x1aac45f84110da6) (w 0x148c19c84a7086e 0x29820dfc2790d26 0x10dc22985eb0bee 0x1aac3528467119a)) (q (w 0x1a4c11f8aac8383 0x148c48141cb84f2 0x13ac51f851a88a7 0x72c11e81c089d7) (w 0x5f40c481bd153a 0x141413c86930d42 0x123c3538411092a 0x70645f84990d46))))) (q (q (q (q (w 0x70a0e5c7c30a11 0x21e434e44fb93da 0x13ec0ac856701d2 0x1424335861f108e) (w 0x69c06483530126 0x20044bb898f04d6 0x1a4c292852303da 0x1a94233841104f2)) (q (w 0x159624786a7092a 0x119c11485230395 0x1254352848f0d4e 0x2abc31c41cb917e) (w 0x70c54c856700e6 0x9844788217038a 0x8a413c869304ba 0x1254352848f0d4e))) (q (q (w 0x16ce45f849b0d32 0x36a2f0c21714b9 0x39c2b340db8792 0x56406d869d01d2) (w 0x178413284fb0192 0x16cc13581a70cd6 0x184c52181cb099a 0x1a8c34c81c103f6)) (q (w 0x126424d86a70d4a 0x1a4c24784950822 0x141445f822904f2 0x39e1368a4281b7) (w 0x6ec2fb41c18402 0x159c0398639037e 0x7143538a971532 0x1a6413086a3091e)))) (q (q (q (w 0x2a7424d81890932 0x22fc35081eb042e 0x1a4c06d86ad0382 0x80c0cd407384f2) (w 0x6240c981951486 0x1ab40e0807304ba 0x9e434988bf01b6 0x36e371869a80e7)) (q (w 0x22c04d85670f62 0x9e4349825f044e 0x5ac11c86550452 0x123c353823f0d56) (w 0x126c34c84990d46 0x114a0ddc073117e 0x1aa4466819b099a 0x6ec0eb81ed148e))) (q (q (w 0x8a413c86930326 0x12643518437092a 0x123c353823f0d56 0x24a20cdc073117e) (w 0x75c24184530632 0x97452286a9119a 0x1a4c0cd86131002 0x4d409b822904f2)) (q (w 0x1a8c21b8411092a 0x1a9c11f86ab0932 0x66e03988bf091e 0x6ee24185150b05) (w 0x148c1d282bd0b75 0xdfc1e88376837f 0x145c0df869b073a 0x233422984cd0376)))))))) (q (q (q (q (q (q (q (w 0x7b40f582190d52 0x1a4c30984fb03ae 0x8e432a822904f2 0x12540b8816b026a) (w 0x10dc24d86990822 0x8fc35584990d46 0x1cc45f848f0d4e 0x1ec436741bb8336)) (q (w 0x954113809b01b6 0x1a640cd81bb0326 0x126424d86a70d46 0x8fc45f86ab091e) (w 0x9e4349807302d6 0x1ce11c86550452 0xd6c52289f507f5 0x1ce03986d281b7))) (q (q (w 0x5ae004800f0acd 0xb3a0cdc499117d 0x1a6435288cd05d2 0x143c3518335136a) (w 0xb6c21f82d9099a 0x3b4022850109fa 0x215c1f1869d153e 0x149435083c707a2)) (q (w 0x1b4c40086a900e6 0x984064825d03ae 0x9e434988f102d6 0x1f7416d83f68377) (w 0x140428d84e30a3a 0x23c40b580730d42 0x6ee13c86930376 0x8e01180210449)))) (q (q (q (w 0x1a720e0c2db0a01 0xf41e1831d041a 0x70c01085670092 0x5cc2888513056e) (w 0x140427e89e50892 0x95c4c084590d42 0x87c112808d02d6 0x9b452188bf02a6)) (q (w 0x9e434981bb04d2 0x5ce0cd80730da6 0xabc52185650815 0x13f422684cd135e) (w 0x9e434984990a02 0x5cc35686d300e6 0x1f8443b41bb891e 0xe0425a888f0c12))) (q (q (w 0x10d4266840b119a 0x140427e86a30d32 0x75c24c849b092a 0x54c4c0821f0d52) (w 0x9e434981bb026e 0x5ac0b986d300e6 0x22c1324173917e 0x5cc0f581bb8442)) (q (w 0x1b4c03982790d26 0x1ab413480e682e7 0x7ac03981ba81cf 0x6ee13c86930da6) (w 0x9e434980e11551 0xf244df41c58da6 0x1a740e2866b0192 0x884012856701d2))))) (q (q (q (q (w 0x9e434982650376 0x1cc369821f117e 0x87c45f815301ce 0x1b4c03982790d26) (w 0x25f419c85aa81cf 0x148c02f806f0c72 0x11a409041c58a4a 0xa5422a84510466)) (q (w 0x18042fb87b30bd6 0x70c0e4863912fa 0x148c34f868b038a 0x5940d881730d56) (w 0x9e424d8699006e 0xf0a01bc6d302a6 0x1440e4805d07ae 0x2bc32a405d8386))) (q (q (w 0x1e9c14a8877046e 0x25f430085f70f66 0x1a7402e806f0c72 0x233401b82e305d2) (w 0x126c34c84950d4a 0x10dc36981530a46 0xde0b986ab0d46 0x8dc34c88cd037d)) (q (w 0x195424d84950d36 0xdc2b387fd0166 0x6ec0b986ab0d46 0x1cc11282790d26) (w 0x1a9c24c86d302a6 0x9bc1368a9d091e 0x95c36981ed0d42 0xde13c869301ce)))) (q (q (q (w 0x23ba011c0230acd 0x125435186a508ce 0x1aac24786a70932 0xdc47d86ad03ae) (w 0x1b4c07381ed0d52 0x22fc0b982790d26 0x17624788be806f 0x1aac21b80e78d4e)) (q (w 0xdc12e412182e6 0x29120a9c2790d26 0x22fa06dc0db0352 0x156c08f41a9892a) (w 0x108c2398469003a 0x8cc11a87e111de 0x233425a84530c12 0x75c13e81a90d4a))) (q (q (w 0x48402e86a702a6 0x1aac104869f0d16 0xdc40086a902e6 0x7613c86930da6) (w 0x1b4c03980450045 0x740cd86a28047 0x1761ac86d4803b 0xe74074869b0d3a)) (q (w 0xf1c0ac821d0ace 0x146c27586990386 0x6ec24d802301b6 0x10dc24f81e5099a) (w 0x6a446686a50d56 0x22fc24c86a304ba 0x1aa400e88fb04c2 0x1a4c0b986d31002)))))) (q (q (q (q (q (w 0x76073803704f2 0x884012808b0acd 0x1a4c025825b043e 0x74369807304f2) (w 0xde0de88be8047 0x743698073043e 0xb8c1e2869c81b7 0xe5c22a835306b2)) (q (w 0x178c2ee85bf0bda 0x5ec15e84350842 0x2cc00f88cd0d36 0x2a7435286a30d32) (w 0x6e424c849b1426 0x26c45f8189032a 0x1aa40b58037044a 0x36c0f681eb04aa))) (q (q (w 0x1a4c29286a10046 0x5f4369807304f2 0x180c2c7401d803a 0xed4357850a803f) (w 0x1f1c3e9843b0c3e 0x233421b84228047 0x1ce24986a4806f 0x133c21b86270a11)) (q (w 0x84206dc4670a56 0x8fc54d40e783be 0x9a412f411f8476 0x54e4ec89b68243) (w 0x124c33285f90cc5 0x149429083c7091a 0x4720acc3d10cd2 0xfac32a416b80e2)))) (q (q (q (w 0x5660ac81738cc2 0x13340bdc22911d5 0x19741f886548313 0x94a0acc159032b) (w 0xefc064835311c2 0x520cdc2790786 0x1dec008800d000e 0x6c603187ee8353)) (q (w 0x6e600880070251 0x4400680070d79 0x53437b41bb8e92 0x204c29e41bf8e96) (w 0x726065867a838b 0x7220e5c10f0506 0x24242bf41c981b2 0xa140a681df041e))) (q (q (w 0x6760ce8a9483f7 0x197a106c0650ea1 0x19aa107c0a7013a 0x1a6210bc0d301b2) (w 0x1be2119c3e907d6 0x83e1078659013e 0x9e40da88030505 0x440038590846b)) (q (w 0x28ba11cc777001a 0x151450042538022 0x1c1c0a6878c84b7 0xb3e1b4839c852b) (w 0x1e8a18ec2d90f45 0xbe444743a585ae 0x131c215808d0256 0xe0c2e18aa50f46))))) (q (q (q (q (w 0xb3c4a1831d056e 0xda41e0831b126e 0xc6e1f886cc859f 0x2a0a1ebc27912f5) (w 0x133436c4421924a 0x251c27884070846 0x2002229c7b90a82 0x8ec05a418f831e)) (q (w 0x116600580030486 0x2322275c06d0221 0x9fc00e44fb80c2 0x76144801c84ff) (w 0x1d5c33c83d90a35 0x105c27c45158ece 0xba43c445458836 0x156e1948327057a))) (q (q (w 0x203c380814d0f11 0x5c40e84565836e 0x14cc298879a8b07 0x16ae11888228b1f) (w 0xa9415182ab0c61 0x16ce0f684c68557 0x25604a808d0739 0x25422ddc2bd0651)) (q (w 0x21241db45dd8276 0x1be410787cc8bc3 0x13344f745e384f2 0x13540cb89ae8bdb) (w 0x263c3fd8981081e 0x135654889b703da 0x108a2fcc06d0d35 0x209422a442389c2)))) (q (q (q (w 0x13863ed85eb04a2 0x1d7a309c2791045 0x32c33c4627892a 0x1d8442f88108cbb) (w 0x217a345c48f0936 0x41c12746af8936 0x1f6c3e9810781ce 0x77c296827910ca)) (q (w 0x14b413c88210ec6 0x1b3e1a283fc8d9b 0x1b5637c86cd0d35 0xff41fc83dd14bd) (w 0x9e435788228db3 0x1f0e24787608dc7 0xa7426284cd0d15 0x1a2e227852d04f2))) (q (q (w 0x220c2808549115d 0x126434545498452 0x16e40a8468b8c4e 0x12d425c855d09a2) (w 0x24040c080d501b2 0x9e44d987e707ae 0x8b411586af0a5a 0x1d643ae84030d9a)) (q (w 0x1d8c0ef869b0d7e 0x1f6c08340d58df2 0x20840ef827910ca 0x1b52083c2790c26) (w 0x1a2c06a841d0a92 0xbc206ac7110c4e 0x15e20a8c2b3079e 0x60637c865f041e))))))) (q (q (q (q (q (q (w 0xbc629682791115 0xbc406c8a7f0ead 0x19e408b818085e3 0x164c3ed824f0196) (w 0x3540eb82790522 0x606388869b0a5a 0x222a052c0a50a69 0xbc434d441d8196)) (q (w 0x13f41e389dc85e3 0xa3c114888307f2 0x93c3ed85930c3e 0x9e417886790196) (w 0x1a6c29680d503ae 0x155a06ac1810e22 0x1d920c0c27104e6 0x1f4438842f18b56))) (q (q (w 0x12d638888370b26 0x13c421b84990eb9 0x220c14785970f72 0x277c266828f8eca) (w 0x1d9c38882790a2e 0x1bd2268c53301aa 0x1d9c39584d10a22 0xf8c247876101aa)) (q (w 0x1f52268c0d50ece 0x135c1474511886e 0x1c4413c851b099a 0x1d8429980d50ece) (w 0x9e452a82f0851f 0x1bd2178c5330df2 0xf6442282f10a1e 0x13442478761051e)))) (q (q (q (w 0x3543b387110e56 0xbc629885aa851f 0xebc268c9911351 0xebc24d87428a6b) (w 0x14cc41b85930a9e 0x46c322848f0ec2 0xa3c33c80cb04f2 0x1442147c7110d36)) (q (w 0x1d7426687651106 0x104424c86f51132 0x217c24787610a66 0x1cac3ad828f0b4e) (w 0x3543b3871104f2 0x197c11786e2851f 0x14cc3e145118df2 0xa3c38885110a93))) (q (q (w 0x144607883f6851f 0x14022aec11707f1 0x155a2bcc245088e 0x1a6a2bcc57908fa) (w 0x1d8c0ef8279083a 0xd3c1ff441d8df2 0x16e61d786450236 0x14cc3b0893b0e86)) (q (w 0x93c2c68889083a 0x9e42ae86790196 0xa3c3b181df0d36 0xf5a309c7110df2) (w 0x189e065888311ea 0x277c28d81ab03f9 0x19e420e862709ae 0x75c34d87670aba))))) (q (q (q (q (w 0x7f638880d50c26 0x93c2c688890b71 0x1d0c2ae86790196 0x7f429987611276) (w 0x75c34d871104f2 0xa3c3b141fd8c26 0x1be438881d703be 0x9e4433828a851f)) (q (w 0x197c117869b041e 0xa3c38881fd0df2 0x32c13c858483fb 0x16e61e888448b0b) (w 0x19e42c28549106d 0xa3c0fe869b07c6 0x35606a87670e22 0x7f611487f31105))) (q (q (w 0x146a147c2791265 0x2a1c3b3454989ae 0x124c3af45858e22 0x184e13c81b3030a) (w 0x184c0a684970eb9 0x217c54085930f7e 0x1b7c37c87110b0a 0x1d7a309c76701aa)) (q (w 0x28c0524627942e 0x52c0a281d8814b 0x14fa345c17f0306 0x84229fc279030a) (w 0x225a366c09b0452 0x4940a446d584f2 0x4960ee81d90002 0x14fa0a4c14d144d)))) (q (q (q (w 0x248444c875f03ae 0x6600c81b68a7f 0x14fc13c84090c4d 0x1d7413c85271102) (w 0x1a403385388a7f 0x49400c821280cf 0x5fc3df88650f4e 0xa3440285930306)) (q (w 0x9e435f87590e52 0x9e4510814d0a62 0x289200cc14d0a62 0x77c00c406984f2) (w 0x660a6853100d2 0x9e42488a210ebd 0x220c00c875d0a62 0x1be406a86df0eca))) (q (q (w 0xc8c17740698e22 0xeac22a846b075a 0x42eb85a9030e 0x1f4c12881d90a72) (w 0x164c3ed85eb0072 0x77c13c828d0bfa 0x1a2c248875f03ba 0x1ca4034814b028a)) (q (w 0x1d7429886bf0eb2 0x1b7c3b288830032 0x638886f901aa 0x643ae84910ebd) (w 0x640c2882a8033 0x220c29882790002 0x1be406a86df0eca 0x83c34d40018e22)))))) (q (q (q (q (w 0x217c3e581128033 0x29429d40398d36 0x22c401c818302fe 0x9e435f87590e52) (w 0x1d0c34d806d10be 0x14544c581808073 0x141406580d90cf2 0x18441e406989ae)) (q (w 0x217c211853e814b 0x13e421a811b0d9e 0x13d2089c4d704f2 0x44c32f820f10d2) (w 0x1be413c80a50c8a 0x217c4d940a58d36 0x1d7412884971096 0x1ca4052814d0d16))) (q (q (w 0x1be413c86bf0eb2 0x2264200869b00d2 0x11144c940a583ae 0x13f412184f90af2) (w 0x44e26b872b0eb6 0x2942998a530ec1 0x83a052c1d71132 0x14cc10887610226)) (q (w 0x1f6c2a08593051a 0x7f4052824f0b12 0x1a6c37c827900d2 0x1be4083869a80d3) (w 0x19e41f1855c814b 0x122c3ae41078196 0x77c08386d5029a 0xf8c1fc41138ec2)))) (q (q (q (w 0x191433c81258232 0x17fc2f180610196 0x44c37c81df041e 0x1a6c05285210a66) (w 0x107433c40a58df2 0x1d6c01c85a7022e 0x1be43b181df0e56 0x4ba01cc69b020e)) (q (w 0x28c0d9806702fe 0x2224086810f0416 0xa3c2c5858d10b6 0x197c08380390a42) (w 0x294116822b045e 0x1ca434d80690ec6 0x1c4413c86bf0eb2 0x184c06a86df0df2))) (q (w 0x215c1fc40018002 0x8fc2ab40399082 0x282411240678476 0x164c04d87bf00d3) (w 0x61412640a38f9e 0x93404281e2814b 0x42c27904a2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117660227911766),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(12,963870386016665623),(14,516143),(15,1670904189352304732),(17,4929066279031579845472555744346138),(19,14430126215),(21,136123913954110099019494177768791812939782),(26,1049431082355728518),(27,886438216774040186073144147998),(28,1139543212178292896),(29,133604085973038),(41,100949253964441708053258310),(42,13651113095330943262770),(46,2332742055024220950795652145274959),(51,9187442420744721891414),(52,91280688606964827147329550),(57,13892403230),(58,4868362681491353118093168675512459),(59,783720353071489158),(63,1661898639633449068),(64,6494024117452704669832),(66,6368958896100904042723409526079528),(74,14429872275),(81,6511109100019722263252837916205070),(82,11585037197538547351599),(109,37783396492999086157127775),(111,707150362641645626),(115,93695994050526330485137430),(117,102265051635847),(119,60755865077534504210538554),(120,1026937277300465858),(143,1121521114201645228),(144,1139513522210095258),(146,16979828881),(147,873790146729820294),(148,873792345753075846),(149,873796743799586950),(150,124804368777350),(152,873791246241448070),(153,873797843311214726),(160,107214464712872),(164,91277699766002145972051985),(168,1089991520709894349),(169,73450582312183786861117594),(170,4464621029226359226415),(172,121506236194840),(175,819750800968704134),(176,16242229475),(177,55012618834602977764950150),(179,7302553858654636807934968194465862),(180,1035925232752582790),(181,7637677211827869704331),(185,119856968753176),(189,833234658325659710),(196,1103483621920702526),(199,8966176069101918019757),(202,113259898986520),(204,1508769654561849426),(205,544759813427198308464242081834),(206,321265438430319699119964784956359499186314),(207,1121529914053157077),(212,1053941280395296874),(214,9187577560622870315190),(216,316941063171481534034302197777),(220,68915929865476964667949194),(221,927840490828922958),(223,8486430115490425069607),(224,136903225057464),(226,102266259095598),(228,981870484633411611),(229,708167594684214037983493611534),(233,131953275027600),(234,32644945174231755805548570),(244,1121529913046163637),(248,1094478076094660755),(249,8966135548799832473746),(250,1089971177462849682),(251,599232499111751435999570624679),(252,133605092679827),(253,34760565381055563587575855),(258,1135041812513849533),(262,8929151935873978343439),(263,963870386016215063),(267,85768014356507),(273,599232500292500700848365093064),(281,13825204315),(282,3357573159634495332366),(284,1035926881885814886),(286,9298276039463032791218),(297,8929251051358054056050),(300,9335142501614171562171),(301,27505350004188028996919310),(319,63),(320,1414189110826229786),(321,1288079525166702606),(327,1414193508872806426),(330,9150620988537844391975),(332,2028466290842674116885172300431366),(334,15705358563),(335,1035941177416278150),(339,14942313105852063088706),(341,138555110088899),(358,127008022642823),(359,8966167083895043580058),(360,1049465171377447046),(373,2028466291749516073564784185065478),(376,66526762221623),(377,5111761502371808746430327438917771),(379,1058466873409683663),(381,238052656529464),(383,1053962173398221003),(384,76171182140342293014855834),(385,599233709292125307270466224332),(386,1053962173263995018),(390,9335151511563212128460),(393,8154384215269987958920),(394,76473708765677925569274061),(397,23879015370797896071069710),(398,1094502817254269129),(406,968389382633021643),(409,990912328974876879),(429,9335151511563211866284),(430,2332724719933924086383570313297926),(431,1288079525166702614),(434,68916704768357243050016915),(439,1094498968963268755),(440,1089990970954121427),(441,9003105606939157643476),(442,599229175598864247485581377675),(443,1089990970819895442),(444,1292603469920190489),(456,15532586382267968069654),(464,1094492920239800467),(466,1094495120404390089),(471,10551893428619366842385),(491,576512433309761562),(505,14610249197826360328222),(509,1117027414004367540),(514,36574286196931022469922886),(515,1396182408629731366),(517,1135041812513849524),(518,16242262243),(519,9298276039463032750258),(520,1859759),(527,111225898279994892151971879),(528,38690090848700109735575608),(534,8597223188072423153814),(540,1288077325875011598),(541,3514715),(542,136905574195431),(544,136904701305001),(549,1117024664621465768),(550,1080992019110232232),(553,8539496120686536751460354921783334),(555,15975560445464823652402),(556,1121498024188764299),(557,73450877460088965743984778),(558,3547447),(566,2535600817311215543840439949131810),(567,1121528812662317265),(569,13208413754460270772294),(570,8486470663288825381058),(571,626472622208501129054197973186),(576,1135039063399416012),(577,1080994218401956012),(578,1135037413930541228),(579,1135043461781430389),(602,963872583429374038),(603,75264229494205887253414082),(612,1094498968359288949),(616,86744375574962615928217629),(617,104575551798932480008347677),(618,76171477315286115179520183),(623,1139544311555596466),(624,1022604971449958754996428693546),(627,837771247731761298),(628,1103514963975757970),(629,86441664446150301964296214),(633,24181431293142290460262417),(637,38689094467781410722856977),(641,5132066197616472013272868929675408),(648,1026941675548303554),(659,237503102304318),(666,2170445636063934506369618433753105),(667,1715940185089073232),(670,95663820357678),(672,3449143),(673,24764219454),(674,2040037),(675,3547451),(676,1139547611231649980),(677,3547409),(678,3547421),(679,3383583),(683,963869287847886934),(684,136355885326525),(685,6774904233074746505169469876854798),(687,842273746773524627),(688,14647165200672710262850),(689,8412710713539755106498),(690,747786514375139104973186785294),(691,80273610948638),(692,76473561182725833756418252),(693,1860020734118903822),(694,3505147113873774821390),(695,1891537684569251854),(696,4722789855322632962086),(697,104576695564619044209549341),(698,11179303435948329328720),(699,995410424936398878),(701,1400683263504826418),(702,3121473),(705,1080965627274182828),(706,1135024766324555862),(707,10551947485560401289245),(711,16644964481),(712,1035908187906162790),(717,157788509028408),(718,4722875446807511941176),(719,1089951383434608754),(720,2028448957264014187361744988487686),(721,1080944184179867760),(722,702641815480746012),(723,1139536063943426208),(725,576527279065645111),(727,1080981022584717456),(728,13872496542763753201752),(729,1099011913835569335),(732,139103053725791),(733,100949106390486919353589774),(734,129207314825421),(735,3514711),(737,133605831188693),(738,131955691208861),(740,492728548786953075409384194062),(741,11142671185715952599054),(744,1116972981198831736),(745,576948975159347534533385273499),(746,1914100217960824912),(748,8486470661089399062662),(749,1679563),(750,136351858401432),(751,1508763056686776390),(752,232760536037143350028437635098),(756,13318846477486608433158),(757,3383659),(758,133605830336563),(759,35063092006408789468790858),(760,2974043),(762,1657391190909968464),(764,963817604559265807),(766,4722645736836022222862),(769,3121523),(770,35063091988392191936053318),(771,309519165923712735831820460046),(775,118211392749703),(778,3088753),(779,1139547611097219256),(781,38690238436166247409057884),(782,1116992766971658265),(784,1941709),(785,623997044361407792359927300240),(789,133605831123122),(790,100949254004974105169363023),(791,95663887704110),(792,9298276039463033012434),(793,12802463769505168965646),(794,837771247530205330),(795,136905574195409),(797,2596413376848972257368425701302301),(811,873792346357121158),(814,7895909072372517560347),(822,24898166840),(823,1026919683100868776),(826,38689574245281106435366974),(838,34155069322977379661070353),(839,6752183951195412414550),(855,14362730591),(856,75264192136790345446555710),(857,819754099772031030),(859,837768498281513018),(860,1035943925054292115),(862,927821796849270862),(864,1135006073687965820),(865,981864992377716826),(866,1135011022027186332),(868,1445725856714293328),(870,11437814574648274640946),(872,2596457948433337590067969590444111),(873,1491007),(875,86441553801714655652192281),(876,1026927378407071889),(877,175934075682944),(878,1089988771796639923),(883,626472924403031014418945810626),(884,563012083009585211),(885,72544183090869442272026638),(890,1099011912761753775),(920,990912328639324365),(977,133605361377478),(978,196819561537603),(979,3383655),(980,2629919),(981,2842945),(982,819750798283751480),(983,38689094494807406533623833),(984,968374537145409671),(985,3547457),(986,238052857856056),(987,197370927628344),(988,3449209),(989,4464621029226829242393),(990,38690090862213657464012856),(991,3383599),(992,12215238719),(994,1139531116543705242),(996,190773858123838),(1000,227057741840443),(1001,227057741840446),(1003,1121530463809020113),(1004,14430027799),(1005,3383611),(1007,309521584070648513799190675530),(1008,3481959),(1009,2629935),(1010,76472970792326687394119834),(1012,3023169),(1013,69521315270136494028292290),(1014,3547423),(1016,20335034430),(1017,139104933011640),(1018,8590704702),(1019,8590704699),(1020,70371898638350),(1023,11142297343512682029070),(1024,1094478076094898346),(1027,230906032275512),(1028,118210788794503),(1029,12483739711),(1030,114852565094406983399596124),(1031,11142315339769518088206),(1034,12483674175),(1035,8965991420966902775942),(1036,5132066196407620016681475903127746),(1037,118211527385238),(1038,3023207),(1039,623996742240588306150480822446),(1043,139104596893867),(1044,2629947),(1046,279253966913847318),(1047,12433555911827564068930),(1048,136905574195401),(1049,963850593868234838),(1050,1670905838888190044),(1051,21475885115),(1052,3481935),(1053,38689094629935189986885658),(1054,4722645736836022190094),(1055,16912490526),(1056,16174882976),(1057,68723436503066),(1058,14631485535),(1059,3383643),(1061,3416379),(1062,2580767),(1063,3121499),(1064,21475885103),(1065,1134987379708313724),(1066,230906032537662),(1067,1139536064882999490),(1068,120960976576587),(1069,3481903),(1070,138552827412575),(1071,14362984543),(1072,107214867234971),(1073,14765744323),(1074,3383607),(1077,10588710352276196474902),(1078,16980418780),(1079,3449175),(1080,2810143),(1081,1116991675178483832),(1082,9187577497392763240510),(1085,69519986937908557633470598),(1086,176480206962750),(1087,4722789855322632929294),(1088,3547439),(1090,316941063208429076372567580701),(1091,3416445),(1094,120410952876179),(1095,8597218684474540802242),(1096,14430003350),(1097,576490991423528982),(1098,8486331036855090659496),(1100,1139547611231699122),(1101,576494840318312462),(1103,12765709898993713274909),(1104,3416411),(1105,16644055070),(1106,9335169527061367455956),(1107,136353804197974),(1108,139104933011688),(1109,2744607),(1110,76473487157030168680571050),(1113,117659421892654),(1114,15369683039),(1115,1026942224498704541),(1116,113261375381550),(1117,990912328639307915),(1118,14362894431),(1119,1425471),(1120,136354072559711),(1121,13208413754460270542886),(1122,136353267253343),(1123,136353804124255),(1124,4722789852023024173070),(1125,2744641),(1126,1089999759597133854),(1127,16309330130),(1128,1035923583082487942),(1129,15369437304),(1130,563012083009683536),(1131,3481969),(1132,175929444196377),(1133,14429085767),(1134,316946806196426592018885820430),(1135,3449203),(1137,24763949112),(1138,3383667),(1139,1400682712608161842),(1140,38690238436163497555902520),(1141,563013731270246456),(1142,1445725857519665244),(1145,76473745654669621260427458),(1147,1089990971021230278),(1148,9335174031210079281335),(1149,1135043453391888414),(1150,1139544311555875029),(1151,127008023134409),(1152,3416435),(1154,76473745663678469648367830),(1155,13651153631026661179442),(1157,136349642858551),(1158,1026935077673123997),(1159,9150422825756194070571),(1160,1058466873409495179),(1161,93695551328666912121282582),(1162,68916704772860842610278535),(1163,1117005962520502327),(1164,37783101309053561691562010),(1165,255045269358192319330250965014),(1166,1441222257623416887),(1167,316949224232528776009641082936),(1168,9335174031210683580598),(1169,139104060407925),(1171,1139544862318485724),(1173,990912328639144083),(1174,11437787504121840328726),(1175,309520072913292922471682891831),(1176,76473708765686722736128212),(1178,846779545692643467),(1180,1026941125456838816),(1181,16175038671),(1182,1711436585461702748),(1183,102816282927131),(1184,118211393167510),(1185,1094495120404332698),(1186,1657393389933256784),(1187,3449191),(1188,1026942225773822146),(1189,8929215044004330766538),(1190,8412706207741305774230),(1191,4237577170420660731499775367793933014593421346),(1193,1026942225236975816),(1194,9298280542513307353300),(1195,833265998702715032),(1196,16712007797),(1197,16711065705),(1198,124528546461867595428257884),(1199,833265998635532440),(1200,9187577558973267345608),(1201,542282723869608295053621592199),(1202,3947882487389488365582),(1203,14430126275),(1204,8486326530506415587462),(1205,4722929492203003412542),(1206,1089990971021205705),(1207,1085492868750647490),(1208,1089998118048161993),(1209,1094477526070509718),(1210,1135026967093182620),(1211,1094477526070542490),(1212,174245343505405999321106430852466142068770),(1214,13577380161131920351249),(1215,136905573867689),(1216,1094477526137757862),(1217,139104597278893),(1218,118210990096519),(1219,1094498968963555482),(1220,139104597270716),(1221,16712106153),(1222,10551929457416385806361),(1223,1094498968359362743),(1224,2842911),(1226,8929061901822569136274),(1227,127008022913159),(1228,70730278001252019864174786),(1229,9298280542513307353309),(1230,175930249560120),(1231,1135044011537342665),(1232,70126220951342272520593582),(1233,1139547610493149365),(1234,13356005721448725102666),(1235,1139547609687875765),(1236,104576031414278396255133725),(1237,264948790558054204299589271594),(1238,32342381650910976496230442),(1239,134702725243050),(1240,10551960980964509982742),(1241,228707009282110),(1242,1090000867967975594),(1243,1099011914909311159),(1244,133604756594739),(1245,233105055793214),(1246,9298280542513038762185),(1248,38690238400125902229225514),(1249,8966176068551893532811),(1250,136905506611381),(1251,209465555796030),(1252,38690238436163497690366014),(1253,1058466323049701515),(1254,136904768413865),(1255,623997044361407791260415721672),(1256,118208708395143),(1257,86441664369585258934517785),(1258,8929061902373466046630),(1259,1121530463809020124),(1261,136904768659667),(1263,1139547611231781084),(1264,1094478076094898330),(1265,1121529911972421813),(1266,1139547611030405333),(1267,1103511116020621519),(1268,127008023134415),(1269,1089990971021189321),(1272,203967997395000),(1273,1666466560019677234),(1275,1094492920844198035),(1276,73449401725068866288173190),(1277,1094495120404373705),(1278,139104932528309),(1279,120960977551507),(1280,10551947471814895312910),(1281,1139547610829095133),(1282,38690238436166247409082448),(1283,7584071742),(1285,13688060625574446301264),(1286,3022943),(1287,968382784556294282),(1288,52230762151962),(1290,1094498968963571890),(1292,599232499111764944048062873734),(1293,13651113095330943262802),(1294,1802321),(1295,15369625702),(1297,128107534688406),(1300,1121530460318908568),(1301,134706416558269),(1302,8670987648569556943002),(1304,79170139185167),(1305,113259361722383),(1306,113261375111214),(1307,120410282213530),(1308,927843788289327131),(1309,28412966746644430125785102),(1310,16913399937),(1311,133055739748507),(1312,9298140914430573641883),(1316,9187577528733475963032),(1317,119858981978175),(1318,73146948904731627220058258),(1319,8929278042715825545322),(1320,16175153379),(1321,1974499),(1322,1139547611231781052),(1323,1135028616763613340),(1324,1135026966354985116),(1325,968389380820631698),(1327,1026937277300359313),(1329,13577380165530571079783),(1330,9335115476166841483452),(1331,1139543210903052318),(1332,914332989407846546),(1333,1139547610761617589),(1334,1139547611097038878),(1335,1085492869287542978),(1336,76473745672688417816412354),(1337,76473745654666871944265897),(1338,139104932921525),(1339,104576031423286146071388186),(1340,990912328639144093),(1341,132505177284623),(1342,1121514518809747640),(1344,21475860539),(1345,1657391190910009447),(1346,8634067138824709456076),(1347,8389378107),(1349,1080994218401956011),(1350,9298249001915302977622),(1351,968375087236792473),(1352,76171477315281164759933111),(1353,5111781311830583955540573393682601),(1357,124806650757288),(1358,8412557571359201657000),(1360,74055672537389847249354898),(1361,113643749955257346237980728),(1362,133605361377415),(1363,990912328102273181),(1365,1094477526137757831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1106479,get4 s1106479 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1106479 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35610182010a31 0x6ca083c1e709bd 0x61442141138fe2 0x5160368282825f) (w 0x164c0a5c531106d 0x1c443b285310fa2 0x11f4033861682ff 0x294448240678e56)) (q (w 0x1fa40a541818912 0x138c288414b94c6 0xf44395875b0a2e 0x61e4f285108307) (w 0x1fe20ecc48d10bd 0x217a0eec52d0bf2 0x79e3af81e38926 0x210c084856107e5))) (q (q (w 0xdf416a830903ba 0x61440785090946 0x79c233893d128a 0x221c46b86af0dbe) (w 0x164c2ca85990f7e 0x9e43ac87291502 0x1d8442283a90a5a 0x1c443b3858503b2)) (q (w 0x123c50387608213 0x17e440741dd84f2 0x100c22a85f31102 0x60417481850ec6) (w 0x19c3a1875d0ebe 0x9e4246848b0912 0x1c443ab81090002 0x1d8429987f68303)))) (q (q (q (w 0x5fc0ee86df0302 0x46c1fc41818e22 0x79e538851683bb 0x4395875b00ce) (w 0x14cc25a406787a2 0x6040bf80670ec2 0x1943fc40678212 0x13c40a3808482ff)) (q (w 0x13843dc81b30806 0x164c2cb87bf0fb6 0x11a428b84cd106e 0x1d7421b814b08ca) (w 0x82413c8759092e 0x1b7c0c285210002 0x1d8442283d10d5e 0x19c0f1875f03b2))) (q (q (w 0x19c42f87110212 0x235c20f81b28003 0x164c2cc87bf09c2 0x11940c28279106e) (w 0x60c36f875d0ebe 0xf4424d84970926 0x2114000876510be 0x42438881d90ec2)) (q (w 0x1a22000c0670a42 0x24d2033c685099e 0x1b1413240858326 0xa6c1cb410984be) (w 0x13040d64147852e 0x28ac27e414b897e 0x242c30e86588303 0x83c05086548307))))) (q (q (q (q (w 0x27c27541b3870e 0x50400681b883fb 0x82e26b83728373 0x94a115c14d10fd) (w 0x49c10f422d8f02 0x28e0518290824f 0x8be130817d0ae1 0x21e04383850131)) (q (w 0x26634180cd0edd 0x1cd2128c4d11401 0x94e14d872d0cea 0x1bea14bc1d707ad) (w 0x3b214dc757014e 0x48216ac003000a 0x3ca090c00d153a 0x49a079c003000a))) (q (q (w 0x243c3ca41278256 0xc262db833c85df 0xed2191c7ab0761 0x16421aec3b706ba) (w 0x281a1bec00f0026 0x119c3a7438584fa 0x245c37b43a98e9a 0x1acc11888728757)) (q (w 0x1c00885a4875b 0x9c435b43d7801a 0x9f444d427184e6 0x1c00885a287e7) (w 0x334346441d801a 0x2a8c390441f85d2 0x1a4a211c7190e3a 0x1c4222ac70f00da)))) (q (q (q (w 0x1c36144698cba 0x1072008c011001a 0x1da4008441d8efe 0x11ae0368a008023) (w 0x143225ac6890eaa 0x135226fc7550752 0x1f1436e44d58812 0x3941ec8a7904be)) (q (w 0x4340368a3889c3 0x16408244f58222 0x2c4059812c80b3 0x7600e84f48a2b) (w 0x13d639181850f2d 0xb244f4838111ed 0x11fc1c08a848593 0xfee28d851d07f6))) (q (q (w 0x7de44a81f713a9 0x140223fc467149d 0xf5a216c0af085a 0xbe409343d78cfa) (w 0x24f43b742a18542 0x836106864e8a33 0x21a01ac1790069 0x105c1674087840e)) (q (w 0x6ce10481b2840f 0x93a104c26f04e1 0x9e4126424f84f2 0x9c613c880e849b) (w 0x14a167c3ed0b75 0x14cc4be405387d2 0xa1e14389d28a73 0xa4a0a9c1e502a5)))))) (q (q (q (q (q (w 0x9e44b241e58a66 0x14fe13e82928a77 0x26f22aec3db0ad1 0x9e430342b18562) (w 0x72e13c81ca8ad3 0x28ea2b8c2790bc1 0x45436c457987de 0x7f61f681fc822b)) (q (w 0xbc2115c2850455 0x90421642f1850a 0x1086299842087db 0x20f2216c2790ac9) (w 0xf9c2ad456584fa 0x156e13d85aa87cf 0x2a4a270c26f09c1 0x105c2e94585826e))) (q (q (w 0x1626299894e882f 0x39a204c4090985 0x9f40f240e784f2 0x162e1f48a7683cb) (w 0x1572052c2790149 0xa240fe44dd89ba 0xa2613e842083fb 0xd72210c5310ab5)) (q (w 0xfa40d8435d87d2 0x6960d281b88363 0xf041df81ef14d1 0x119c03943e98996) (w 0x18e44be84a30d32 0xa8c26140738d5a 0x157642d82708ab7 0x1a2229bc5371019)))) (q (q (q (w 0x51c394458d81a6 0x16a60698918828f 0x16ae54186150b61 0x13ba051c0610145) (w 0x1ee403e84f10176 0x25f430085fb0a96 0x1a8a05dc4370672 0x1f6201bc6a7006e)) (q (w 0xe941fe44ef8572 0xf242d445b794b2 0x1a4c352866b0d3a 0x16a647f82b68793) (w 0xda41f485c30c61 0x15762ae85548b77 0xfda2e5c5cb0d49 0xf441f445d38662))) (q (q (w 0x2ec34c43e986d2 0x1aac35186550c72 0xda05dca330d4e 0x2c444640378286) (w 0x5b60b688d08baf 0x26ba2f0c7b303c9 0x2a442078981037a 0xaac0f684110dea)) (q (w 0xa740a9840e837b 0x25ca0a9c1ed1386 0x12722f1c1ed10f6 0xc022f9c2fd05f2) (w 0x17cc0cb89b5145a 0x49a180c16101d2 0xaae155812d1522 0x7ae0f5887b0abd))))) (q (q (q (q (w 0x157e130826d0241 0x4862af818d0241 0x5a60b4816d0105 0xf020b6c2370a7d) (w 0x7bc1b7418d87b2 0x9f443e853e86df 0xf6411480a287b3 0x7bc35c84ca8147)) (q (w 0x157e35c8a188a7f 0x28620a9c1530555 0x80413a42ab891e 0x17e624b885e8be7) (w 0x256c25145ff932e 0x166444388d70a12 0x148423382910b2a 0x16e40c346078a4a))) (q (q (w 0x1a9a309c85f116a 0x1d7a30ac6a50c0e 0x18541f787610c0e 0x184c30ec85d0c2b) (w 0x217c309c493091a 0x2992313c5ff0012 0x29bc15b89cf0c42 0x196600289948c9f)) (q (w 0x193c32c8257044d 0xd8401482c70a8a 0xe74552839f077a 0x17fc00486270166) (w 0x258232cc84504af 0xddc1fb83810c6e 0xb1c0798973147e 0xe741cf85450052)))) (q (q (q (w 0x17fc12b86590166 0x75c0524005800a 0x50c2c982270fb6 0x149429081130522) (w 0xfbc3af40a5830a 0x24643b040f38d4a 0x44e1f784690e22 0x2442f84970c25)) (q (w 0xadc2ed8a3684af 0xe7c2a28361058e 0x2412b80b3073a 0xfc43a24005800a) (w 0xb2c119c2330d3a 0x1431380b3073e 0x1eec0558654800b 0x124c07983ef014a))) (q (q (w 0x1a4c4598005118e 0x1a8c42f848d0d4e 0x217c24b800107de 0x1812052c85f0936) (w 0x144212bc389071a 0x263c22d862b077a 0x22d4004800303da 0x892148c0a510be)) (q (w 0x17dc11487a7006e 0xfdc19b85f50b3a 0x14843dd86550156 0x1a9c35184370a4a) (w 0x1446385b907de 0x16aa01bc85f091a 0x217447d846704ae 0x10dc35488cd006e))))))) (q (q (q (q (q (q (w 0x231c1f786a70d46 0x217c24680f3000a 0x2ac4408068806f 0x474300822900c2) (w 0xd142fa859d0c8a 0x16e427083f7066e 0x24e421b85250a42 0x231c45980a50d36)) (q (w 0x2445a885f000a 0x18406d885c80c3 0xdc3ae87630ec2 0x3cc00288c70522) (w 0xde14e885f091a 0xda030ca911555 0xde42f84970936 0x17d2034c8fb04ad))) (q (q (w 0x2961fb83370a86 0xde42f8493006d 0xdc055c0b30c1d 0xa4631088a481b7) (w 0xb2e35083f10e91 0x9c1cf83611229 0xfc43a543898012 0xfc43a7438d8d46)) (q (w 0xcdc2ce445b8d4e 0x8a422d843707ee 0xf3c1cf8029044a 0x2314165838d0712) (w 0x14292852101b6 0x29ba002c0370166 0xe241598009079e 0x123416580370166)))) (q (q (q (w 0x1601b8997000a 0xfac3514029908a 0xfac35640378ed6 0x2ac01440db8eea) (w 0x1da2002c0050466 0x8ca014c6a107d6 0x20a412640ab891a 0xfbc3498185106e)) (q (w 0x87c0eb85210002 0x169c11e42259302 0x8f61208219017e 0x14041fb83d1081d) (w 0x4dc0b7862b01e2 0x8f411288d1043a 0x22f4002853f016e 0x3cc24d88b3116a))) (q (q (w 0xd9c28840b7853a 0x5be45a88bd1176 0x1a4c23381851381 0xf4c42e81130d4e) (w 0x4ac0b783c707a2 0x178c29f896903ae 0x22f400285211166 0x2dc14e80f30936)) (q (w 0x2de42f849310be 0x2184095ca7d056d 0xf3c1e683d30c62 0xa844a183bf07a2) (w 0xdbc46780050432 0xe741b4898f0996 0xfc435e416f86d2 0x1404318421d8ace))))) (q (q (q (q (w 0x81c1e0898707a2 0x4ac2dd420786d2 0xefc1f483cf079a 0x3c103804d01c6) (w 0x5bc1ce8219043a 0x141b784cb131e 0x1d52095c369119e 0x29f20b7c6ad07e2)) (q (w 0x207a0bdc52502f6 0x131c266817b092a 0xadc160816f078e 0xefc1e887a3079a) (w 0x140fc812d05fa 0x4ac152829d0b7a 0x5ee05b8369119e 0x1484519810b00e5))) (q (q (w 0x3ba039c45b0a4a 0x3242db8073049e 0xefc1e889430582 0xe3422d843706d2) (w 0x125451a40738582 0x1fb42a385f700e6 0x231423985e50f4e 0x75c25e821909fe)) (q (w 0xae4200852502f6 0x250c07189cb0136 0xb0422d838d063a 0xbf41df83cd056e) (w 0x1e8c00281f9025a 0xa9414e85bd073a 0x2dc1b488cf0256 0x159c1f586c280e7)))) (q (q (q (w 0x160c0ba8082816f 0x5a410f85dd0492 0x1260248043023a 0x124077c16b0669) (w 0x41c2d383f707c6 0x3c11980af1132 0x1cc42280b1016e 0x2732024c41b000a)) (q (w 0x6bc00681078892 0xf9407f811903a6 0x13c02189530902 0x41c03a41698bb6) (w 0xf8407f890d0902 0x5a419a8071023a 0x207c1fb89c507fa 0x106c1cc80f10092))) (q (q (w 0x2bc26284cb0c56 0x2c405b800f0466 0xa740028073108a 0x1dbc1f586a68093) (w 0x3c436851080e3 0x18bc370407591fa 0xcec3d2882e820f 0x164c209830b0f4e)) (q (w 0x794144859d074e 0x47411b807902aa 0x56442b82d30b4e 0x230421b807507c6) (w 0x12408382190fe6 0x1484249849b053a 0xc7c01b80af0a4a 0x2c405b800f0466)))))) (q (q (q (q (q (w 0x21140148071000a 0xd8c288407580e6 0x7245084155801e 0x36c1e483eb0e26) (w 0x5ae2e9839a82d3 0x2c405b823302aa 0x1cc4228029000a 0x5ee249829c82ab)) (q (w 0x1db438d835f0d49 0xa242c984670a9e 0x13f446082370526 0x1240f68219097e) (w 0x1494290849b020e 0x5cc03880370136 0x124c03a80db015e 0x12603988450466))) (q (q (w 0x243424d8169020d 0x263c1cd81d70582 0x3c424980490996 0x2dc00782330b86) (w 0xa403880050162 0x554039884500ea 0x126039823302f6 0xfda03ac4d912c1)) (q (w 0x75c0b4415590ae 0x126c2f18969020e 0x554038890d000a 0x12444889410052) (w 0x5a62498073108a 0x5ce07883630739 0x124448802902d2 0x132a024c073108a)))) (q (q (q (w 0x8ca0b4c1ef06da 0x1762024c0730092 0x1f7c35340739036 0x159a0f7c6a30d52) (w 0x1a8a103c83307de 0xa22112c75d07de 0xfbc353423d88ce 0x8dc11e424d8ec2)) (q (w 0x5641268225118e 0xf041e8885d0152 0x2114103808b011e 0xf4430e800501e6) (w 0x81c045808f0782 0x126c4598845000a 0x10dc034408f90be 0x1a6c35488cd03de))) (q (q (w 0x217430e8113118e 0xf1c1e883d305c6 0x7ac04883c1078a 0x1445989690d72) (w 0x93411288450092 0x239450d406981e6 0x16c42028611071e 0x1aa446688fb04ae)) (q (w 0x24646383ef086e 0x23c42f849b00d1 0x217c2498005040e 0x22ec274830c80d3) (w 0x211442f81510b72 0x3a41ba408f8016 0x217c17c80010016 0x2a6024884500d2))))) (q (q (q (q (w 0x2a430e809101e5 0x1241268225011e 0x1a642f849300d2 0x4cc0578249024d) (w 0xe1c34780050262 0x141e8886300d2 0x218c002821d030e 0x1a42eb83d110da)) (q (w 0x126c35c839c811f 0xe72048c2330162 0x2a64a0801306ca 0x23c05b809100d1) (w 0xd84288408f800a 0x286a048c863077e 0x1e9c472847311b6 0x1424089c4030c3e))) (q (q (w 0x119c29084cf024f 0x1400a85a310a6 0x54619683be8267 0xfdc0acc0f106c2) (w 0x181c2e8418790c6 0x168c00a88530266 0x124002859f0b22 0x1a42eb808f00d2)) (q (w 0x8a43db8424802b 0x89c11082b90286 0x1494290809511ee 0x2c405482b30092) (w 0x10dc11980690052 0x1a9204ac03700e2 0x2da099c76d07d6 0x25600a8005012a)))) (q (q (q (w 0xacc04a89cf1181 0x2dc05889410152 0x23c00a82330052 0x560348049000a) (w 0x142eb84930439 0x8ca047c01500d2 0x5404780958926 0x21b417c8090802b)) (q (w 0x6ac1fd408f87a2 0xd8445284830276 0xc52054c3d11332 0xf441fb80a90566) (w 0x38c13980588163 0x273408e8097001a 0x47202cc00b1346 0x206417a83c301c6))) (q (q (w 0xfe452f805905b6 0x2bc05889e507ee 0x23c1e8886d001e 0x25e0248069002a) (w 0xfda058c2910151 0xf44047809700e6 0x1ce00a8069000a 0x100c23381d50dc9)) (q (w 0x1dec3c387170936 0x2443bb877f0f02 0xf0c07483c30192 0xbe403980690092) (w 0x1574085408f802a 0x1ab434486f10196 0xb0407740918e46 0x3c415b83fd012f)))))))) (q (q (q (q (q (q (q (w 0x1a40578015001e 0x756089880c81df 0x1dec3c384870f06 0x3bc3bb877f0f02) (w 0x3be1e380690092 0x3c415b80971271 0x1cc00780ef0a8a 0xf341e7801505f2)) (q (w 0x1a4057808f07a6 0x1e0c0898506812f 0x119c3c08521090e 0x1dec2a280ef8f0e) (w 0xadc089c7770efe 0xf3c1e680971282 0x1a4024808f078e 0x23e0398015001e))) (q (q (w 0x1d4204bc2f5077d 0x233420181eb87e2 0x12842fb85eb134a 0x1d320f7c52108ce) (w 0x1aa2103c6a507e2 0xd4c50d41eb83d6 0xb8c2fb83bf11ca 0x10dc26781ef0942)) (q (w 0x7ac10384670a42 0xac43f589ce83df 0xfdc19b81ef118a 0x5bc22d838d0596) (w 0x54007806903df 0x886047804900e6 0x286a0eac4cf03a9 0x89e29085070c06)))) (q (q (q (w 0x3402b818b00a1 0x13f408e845900de 0x2bc24e8227099a 0xff41a98a3f0776) (w 0xac44478a230892 0xadc1e984671336 0xf3400a800f079e 0xf1c0ea88c50596)) (q (w 0x81c02481eb0442 0xe3422d807302de 0x47202bc08f00d2 0x2bc1fb83f914be) (w 0xd8407184950abe 0x1be48883bf0786 0x3c024800507a2 0x15c24982cb05fa))) (q (q (w 0x1ba039c069002a 0xb2c17e800f000a 0x5402b84930092 0x8dc475406f80d2) (w 0x6541e3808f8a4a 0x2c1808a19015e 0x133c002806f092a 0x5bc02481eb118a)) (q (w 0x5402b849300e6 0x148430d418b80d2 0x6440e880828443 0x1782020c041008e) (w 0x128c0fb86010452 0x26d417984650276 0x105c1fe811d0082 0xac421a844905be))))) (q (q (q (q (w 0x2864057818b1336 0xadc24a88b90602 0x1bc1e783cd07a6 0x124c165845b00e6) (w 0x14290805705fa 0x3c034804902c2 0x292005c0150016 0x1c401b85250a42)) (q (w 0x3c42b800b1182 0x8cc4f58029002a 0x10602480690016 0x11e01b8a0d1505) (w 0x15e461881d1505 0x36c23380471181 0x2c09980710082 0x1dc41f586a88083))) (q (q (w 0x27940788154808f 0x1ce198839a80df 0x273c1c1838102d5 0x3c020896100de) (w 0x8cc4f58029002a 0x124c024800b00d2 0x259a005c00b0466 0x4c05b40158546)) (q (w 0x282c50d4041801e 0xd42024c52108ce 0x123400540698562 0x296267808e8107) (w 0x140205bc08310bd 0x3a41e141558436 0x23c0ca416185ea 0x142eb82ab015e)))) (q (q (q (w 0x4ac0f5816f099e 0x2dc119800b14a6 0x20d402a408f8106 0x156290826503ae) (w 0xf141a9801f1435 0x23c0748055009e 0xadc4cf88c5099e 0xf441e783cd02de)) (q (w 0x4ac0f583f7078e 0x2c2448a53040e 0x874007838d0596 0x20c05b82330bae) (w 0x1fac4b7401f800a 0x8cc2eb821d001e 0x2dc04180050596 0x2e005801f0696))) (q (q (w 0x125c005401f8bf2 0x4b428a83a0809f 0xdac4954055881a 0x872041c161043a) (w 0x1a4a047c00f0026 0x2a1205bc70f07e2 0x2940ca4097812e 0xe7c3d180af03d6)) (q (w 0xf340b782b7058a 0xfdc1e383d1079e 0x1416588c5011e 0x296027801f0016) (w 0xb1421f87a31335 0xf441e783cd056e 0x2942a283f7002a 0x13c119801f0016)))))) (q (q (q (q (q (w 0x296245800a803f 0x4ae32183f10c71 0x5ae54282fd077d 0x50c16282db0865) (w 0x22040b081b706a2 0x12942b48601016e 0x119c1b08a5f1466 0x22e4103840d012e)) (q (w 0x175c24c821d0922 0xcdc00585250a42 0x8cc165885f003e 0x29422d8005011e) (w 0xfb402c418b82de 0x129421a84651262 0x297c19b8521094e 0x175c10e809706c2))) (q (q (w 0x23c00f82cb0922 0x62c052845b000a 0x646005885f0466 0x3a405484410241) (w 0x220413880b702c2 0x297c51981910c02 0x175c10e809706c2 0x1404782cb003e)) (q (w 0x22e42488207014a 0x217c119818b0932 0x87204bc3f90016 0xf041df804d0bae) (w 0x8cc42f809706d2 0x1244103404d800a 0xac40f588c50a6e 0xf340b782b7074a)))) (q (q (q (w 0x1341e383d1079e 0xb2c119808f08b6 0xcdc005800510be 0x1602780a5003e) (w 0x1434883f10ded 0x7e004808e8017 0x116c19b86e9016d 0x50c219404d840e)) (q (w 0x1cc44cc404f886a 0xd844b7804c811f 0x7c165885f011e 0x28cc2b6404d8496) (w 0x25e00581df030a 0xc3c1e180c9051d 0x26c11480e6814b 0x29415b881b0382))) (q (q (w 0x12e4306845d0a8e 0x28d424c838d0806 0x1340b780b1012e 0x2c0f5852503be) (w 0x25bc52f8353040e 0x7c42f808f06c2 0x2812026c2cb07ee 0xcdc29088c5099e)) (q (w 0x7c4b7845b08ce 0xac33540978596 0x1f403d869f0d2a 0x78445c8a330216) (w 0x1fb42a5812303b6 0x18042fd83910932 0x324072809b032a 0x5c16680ad0942))))) (q (q (q (q (w 0xc3c04184350786 0x7bc04b80690c46 0x1494290850508ce 0x81c19b800b03d6) (w 0x297c095896f08b6 0xb2c42f808f06c2 0x13405b801f07ee 0xf0c4b182cc802f)) (q (w 0xfe442f830f0106 0xb6c4d081c08057 0x126401582b7058a 0x7c1658a5f10be) (w 0x91401680c28057 0x21c08e8007015a 0x25841e1826f04da 0xab418780830c9e))) (q (q (w 0xfdc1fc8a5f12de 0x269c42f82cb003e 0x13343368a1a800f 0xb6c0e084f90452) (w 0xac1c68007056e 0x2dc00b816f0162 0x103410381eb009a 0x23c1b0896f06a6)) (q (w 0x7c1fb82cb10be 0x5ac045821c800f 0x9c1ce80178782 0x217c1a3896f06c2) (w 0x5a015c01f0596 0x217c013839d0b7a 0x66c0be89b4802f 0x2a016c30f0c42)))) (q (q (q (w 0x26c108404d8462 0x183422b881a80d3 0x77c0168907056e 0xe3203dc4cf0a4a) (w 0x28cc24881b50aea 0x26d424a817d1172 0x1494290830f0c42 0x1ee42b7407d866e)) (q (w 0x2ec21b814d09e2 0x124445c838d1466 0x1f41c480ad092a 0x1ec05b8911043a) (w 0x148446284cf009a 0xac22d800b03d6 0xd8452f836b06a6 0xb2c42f8007002e))) (q (q (w 0x273a03dc01f07ee 0xd8403d82b10922 0xb2c42f802b002e 0x1ee282800707ee) (w 0x26c07385d50afd 0x11dc02684651036 0xcdc29088c5114a 0x2c00f82cb10be)) (q (w 0x248c016407d83d6 0x13342bd402d8c42 0x26c27c822901ce 0xadc40d82db0382) (w 0x7ac0ef807d005a 0xd4c015845b0016 0x1ec0b7801706c2 0x1c165801f07ee))))))) (q (q (q (q (q (q (w 0x534449402b90be 0x12440ca88b9071a 0xe2404d80ad092a 0x2dc4888259043a) (w 0x5bc00b836b0056 0x217c290800700f6 0x1282003c00b0596 0xfbc37c402b91c6)) (q (w 0x1aa2016c0050d22 0xccc003407b87de 0x1ddc21b804880fb 0x1e043c184870ef6) (w 0xd84078877f0f0e 0x218c24b807d06a6 0x1c1fb8343066e 0x1242a281868093))) (q (q (w 0x562024c0070926 0xfdc431804910da 0x148403f4049800e 0x1fe4a2824c80fb) (w 0x217454684cf00f5 0x119c03e807e80f7 0xfdc1a18337049a 0x231c03d885d000e)) (q (w 0x1c249804901e6 0x21741a1861480fb 0x12403e800707ee 0x1fc4f3887480ff) (w 0xcdc292852100fa 0x22d40788343049a 0x1c1fb804910c6 0x1fe24b800680fb)))) (q (q (q (w 0x8942fa823111c5 0x934016833700fe 0x1241fb8343118e 0x124c40c407f800e) (w 0x12445a807d00fe 0xfdc1a18341067e 0x1bea003c00710c6 0x126002869107d6)) (q (w 0xda03ec0070155 0x1c424b8467024e 0x8cc422852100fa 0x4cc02388c1099e) (w 0x1c06d8095000e 0x1494290891c808f 0x125c119407d8092 0x20e118804880ff))) (q (q (w 0x1ca045c5251235 0xac403f89610702 0xa4422801501e2 0xb2443a40738466) (w 0x1c442285250a42 0x24ec039407f8466 0x1c119804707ee 0x1060048040808f)) (q (w 0xe6a039c4cd0f79 0x1b2403e40958702 0x1484164851708ca 0xfdc1a18071066e) (w 0x23041198047108a 0x1194015407d800e 0xdc21b85210a2e 0x1c4460808300fa))))) (q (q (q (q (w 0x11c1fb83370686 0x10dc03980070466 0x2304041807d006e 0xd0c03883370a42) (w 0xae003823307ee 0xd04015807f00dd 0x1041fb83370686 0x1c1198029008e)) (q (w 0xfdc0a8808e800f 0xae003886306d2 0xefa023c2310059 0xfdc0788367065e) (w 0x217c45a800710c6 0x6cc00c402b8056 0x21942c981e48033 0xbdc00b406f8426))) (q (q (w 0x78c015800706d2 0x75c26440178056 0x1494290821109e2 0x17ec22e87b90462) (w 0x230421b84a10c02 0xdc14e807508ce 0x137404d89e901b6 0x3c40b9807106c6)) (q (w 0xcdc1a18341067e 0x8cc290813307ee 0x211402080490052 0x8cc2498007002e) (w 0x89c1c64007802e 0xd4c266843f08ce 0x29f427e850108b6 0xf1c02688c5133e)))) (q (q (q (w 0x8a40b781eb000e 0x84c02784f0802f 0x18a4312845d0f72 0x116c1cf880d0136) (w 0x1494290848b058a 0x81c0058007078e 0x22e2015c16f099e 0xae4045848f029a)) (q (w 0x2c1ce839b0136 0x27c450d404f871a 0x75422d804f06a6 0x133c1e385250a42) (w 0x100c00383d102de 0xf440158207071a 0x7c16583cd056e 0x39a027c007079e))) (q (q (w 0x293405b81df11ce 0x133427e80bf1452 0xef404d8403044e 0x119c1c6835306d6) (w 0x116c21f888f1446 0x13c462899f12aa 0x7ac1e3800507fa 0x5c206816f0016)) (q (w 0xb2c1e682b7040e 0x1c1e883cf003e 0x77c2bd8214802f 0x97c45c80b7029a) (w 0x7fc1c6809b092a 0x814205843f1446 0x14041a983bd099a 0x1344628a7d09fa)))))) (q (q (q (q (q (w 0x2c0f583d10a4a 0xf341e7801f056e 0x8a400b82cb000e 0x84c27788c2809f) (w 0x1e9c24a88b9029a 0x13c430c861108ba 0xe34244845b086e 0x2c29285210922)) (q (w 0x5bc267804f002e 0x1ce0f5800707a2 0x125445c814d00dd 0x10fc511838d0136) (w 0x23144cf895508b6 0xf44005852500e6 0xf341e7801f056e 0x13c00b82cb000e))) (q (q (w 0x1bfc0ea8700802f 0x8c438187090e0a 0x1424684970926 0x5c00383d1078e) (w 0x1c1c3038700809f 0x1ce00287030e12 0x1484377829507e5 0x24bc38d407d800a)) (q (w 0x1fe11084670f26 0x1bac03f80910f2d 0x13f4266820504c2 0xb8421a807300fa) (w 0x2d408d80bd00ee 0x126c19a805f0042 0xdac1dd83bd092e 0x124c1cd809b06a6)))) (q (q (q (w 0x5415b82c11282 0x14292848d11a6 0x5c1e983d1078e 0x1c1e783cd07fa) (w 0x13e114804f00e7 0x128c065847f0e45 0x13c4375810b00ce 0x1ee446b82650b96)) (q (w 0x16640fa854f0f7e 0xa4c09b85930b2e 0xb8427684350896 0x2fc05e807700e6) (w 0x17c01080b50236 0xeec1de849b066a 0x25041cd809b06d6 0x124c08982b70582))) (q (q (w 0x14842468015092e 0xf441e380050a4a 0x13c1e983cd079e 0x5e003801707fa) (w 0x23453e80bf14b5 0xe740028a150c62 0xf3c15b83d10b6e 0xf4c1b488cf079a)) (q (w 0x7c529804f800e 0x26e42784067802e 0x1e9c22e86110422 0x13421b84730bca) (w 0x13600585250a42 0x231453e818909f1 0x1004033845b009a 0x26c1e38525009e))))) (q (q (q (q (w 0xc741e8816f073a 0x1e8c162838d0572 0xf341e7801f056e 0x5c1b488cf000e) (w 0x233c4fd82b6809b 0x5c026801506d2 0x5e00383cd079e 0x12440f5840d0055)) (q (w 0x117448988b88057 0x81c2788619092a 0xac1c681d5086e 0x26c46284cf0462) (w 0x1494290881b0562 0x5bc00581eb078e 0xadc4b7845b07a2 0x1c1e683cf003e))) (q (q (w 0x6a2005c0170596 0x151450f849301de 0x4fc09c813d0efe 0xf441e380150ac6) (w 0x5c003800b0686 0x5446782b68017 0x5c0058369074a 0x2e00383cd079e)) (q (w 0xf1c292804711d5 0x1c1e8807b10ba 0x267c30e40178016 0x5c46383d10926) (w 0x22d41e683cf056e 0x2c42f88bd000e 0x7e00581d8802f 0x15a015c00b0bf1)))) (q (q (q (w 0xae424d88b3029a 0x934112885f005a 0x53446e40478016 0xcd424d805f1166) (w 0x10dc31883bb008e 0x119c0158225053a 0xf34292852101e6 0x158c1e8885d005a)) (q (w 0x217c45e8007116a 0x7c12688c7002e 0x2c42f84930016 0x3040ba8246803f) (w 0xb8428084f90406 0xff400282c3087e 0x8a426688e88057 0x1494290850109f2))) (q (q (w 0x7c1e8885d078e 0x2572023c00b000e 0xcd2026c5250ad6 0x133402f84c30776) (w 0x22cc0a68221009a 0x11c21a82d90936 0x12341268467053a 0x217401683c701e6)) (q (w 0x7c015822507a2 0xf341e782b7002e 0x22f400388b50ac6 0x217c249800b10be) (w 0x5e055800b8016 0x8f200fc2c110ad 0x2c03888c10106 0x26c041806e8057))))))))) (q (q (q (q (q (q (q (q (w 0xac06d88571282 0x126c01b8107029a 0x149400b8071092e 0x1240148233000e) (w 0x4cc42288c10082 0x2c11984930016 0x2c3ff8048802f 0x140411481e48057)) (q (w 0xcd415c8425086a 0x22043d3802b00be 0x18a430f83110f66 0xe0c0a68507056e) (w 0xdc0838467099a 0x125c24d807112c2 0xf1c2908133091a 0x36c00b80490466))) (q (q (w 0x1c014804110ae 0x2c11984930016 0x2fc3f98a568057 0x124c182402d822e) (w 0x2d40018021066a 0x27ac4fb8941005a 0xff401582ad0582 0x5c1198007000a)) (q (w 0x2582002c00b108a 0x3c41bf838313d2 0x5c00283430682 0x211411980290082) (w 0x170a002c0070016 0xce446a4007853a 0x262c4af84c48017 0x14e438e401789fa)))) (q (q (q (w 0x1c0a010c63f0e1e 0xa637b863d0a72 0x1c6c38e893d0e45 0xde24584748057) (w 0x1060cf836308e9 0x11e26b8a290a91 0xada024c7d70a3d 0x11d2026c77f0e76)) (q (w 0x12fc0d6404f86fe 0x14bc294879c80af 0x1d542c5877480cf 0x16343ba406f8f2e) (w 0x1ce18882fe80e3 0x2a1a03bc5190ed9 0x5143a6407b800a 0x164c0c2854f0eda))) (q (q (w 0x1f629688371086 0x1e6a03fca331469 0x1a92041c5290a56 0x22e34e86990cea) (w 0x23e00280d90769 0x23a048c3530ce9 0x162a047c35f1322 0x36417480630c66)) (q (w 0x1d24350877b0c92 0xcdc4b7834f0ed2 0x232434e4097800a 0x2a6036822a814b) (w 0x1435287010f12 0x2c629687748157 0x1417482170ae1 0x2ee03d8754816f))))) (q (q (q (q (w 0x19cc015884f0ae5 0x221205ec7230e36 0x8a060c47506a6 0x8e0028279052e) (w 0x32e293823105f5 0x8a06dc2e90ae1 0x2da011c52d042e 0xf1c01140b7830a)) (q (w 0xa0442681ca8047 0x39600281c900da 0x394073c48f0389 0x92c011869d0eda) (w 0x39a011c0050176 0xf1c3cb824b016e 0x2ec0118775000a 0x36409740238912))) (q (q (w 0x1d543a286990e9a 0x18e205bc279146a 0x14b42b8817f01b2 0x2ee002818505d2) (w 0x2ec35280d900f9 0x614296817e80fb 0x1f603e876d0c8e 0x1dd435684f50469)) (q (w 0x46451980b700fa 0x25c24783fd146a 0xf741258279078e 0x25e00287ae80fb) (w 0x8e011848900f9 0x4203ec9910b15 0x1ba05bc1cf039a 0x111c4e6406f8f92)))) (q (q (q (w 0x39646785a88177 0x1622073c0050da1 0x17b428540e985a6 0x3ce4e3807681df) (w 0x41e09f8415081d 0xf842a284b709f1 0x23431a410b87ba 0x44e1ce8a7d0996)) (q (w 0x2582091c241151d 0x10ac26141278a8a 0xe0c095c39b09f2 0x1c4037412f86fe) (w 0x14cc13c83c70922 0x14011807b0f3a 0x19d4248879680df 0x140424c89a080e3))) (q (q (w 0x3941a980708267 0xf1c03783dd07c2 0x14cc3ba875504f2 0x1be011807b0f3a) (w 0xf1c52b80c10d11 0x1e74299877504f2 0x1403d806f0046 0x3060d8865280df)) (q (w 0x51629982790232 0x5141fe8a5f0181 0x9e403783dd0d5a 0x14cc3ba87550f0e) (w 0x8e03d80230f3a 0x137a033c0670f41 0xba44d2406f938e 0xa74048863080f7)))))) (q (q (q (q (q (w 0x143fb40c18f2e 0xd3408d83fc828b 0x566298875282a3 0x1e5417780d301b5) (w 0x1412585310d0e 0x5ae298877281b7 0x5ac2c7848f01b5 0xf1c1f1814502b2)) (q (w 0x60c14640db8046 0x7cc04684ca82df 0x12242c7408d873a 0x1fd206dc0db028a) (w 0x2cc4c24145800a 0x131410c801682e7 0x288c14e83fd005a 0x1fcc42b843f05b6))) (q (q (w 0x5fe26b84f90a8a 0x1ed20c3c02301b6 0xed435385cd0a66 0x1413c8217011e) (w 0x14cc2cd89b08313 0x62433d876f0d3a 0x215c2228a230136 0x13e42a28279078e)) (q (w 0x143f9822909ae 0x124444783e306a6 0x36c26b84f9030e 0x6144d640238046) (w 0x616072829c81b7 0x61e15782ad0986 0x1a8a046c1850119 0x61635586a708e6)))) (q (q (q (w 0x1d2446780910ef5 0x8e00a80228123 0x1f0429387b30db5 0x1e820c5c0050313) (w 0x19d20c8c52d0a62 0xd4c2478195902a 0x1c3c38d848b08ea 0x207a0cdc191078e)) (q (w 0x62c0d6c9b703da 0x644245829d091e 0x62e0118a570336 0x9fc31f80cd0a69) (w 0x1c3c38d86730d26 0x62c1bf80368337 0x1ecc0b7403794ae 0x100403d418b8a4e))) (q (q (w 0x187c1a985eb0c62 0x1c8c38e802b01ce 0xae0c8870f0e36 0x1f040c880050315) (w 0x1ab426884b480f7 0x62e3aa86890f2e 0x33433b86750d01 0x22c4d988a1076a)) (q (w 0x6b20d8c0050da6 0x6440a241b3837a 0x6c20e4c499117e 0xa7423a81b306a6) (w 0xac0c88a570392 0xae1e380370046 0x11d201bc00500dd 0xdfc2e1839b085e))))) (q (q (q (q (w 0x227a015ca570056 0xd4c349827f0f92 0x1c8c2488a5708ea 0x64400280230ce6) (w 0x27442f1406f8056 0x6440b741b192e6 0x130413241c9917e 0x28cc0da817d08c6)) (q (w 0xed406481c90236 0x149c45087b31102 0xd4c0c883c71366 0xc641888495117e) (w 0x32441d41c9800a 0x7240d6846112ee 0xec0c883c7117e 0xd4c52b83e5092a))) (q (q (w 0xce42ce41c9800a 0x1bc0e484748397 0x295c0158491009e 0x295c248804f12ea) (w 0x292c065402b8056 0xa7402781b30df6 0x1dd40c88a570916 0xac3b980230e26)) (q (w 0x292c4d9406f800a 0x295c428803b037a 0x221c3d980050322 0xf1c03780770c52) (w 0xac3ba80230e26 0x12541c2803a80df 0xac03784890ede 0x19a015c00514ae)))) (q (q (q (w 0x123c40a40678106 0x133427e8229133a 0x211c3d9861f0a16 0xba429683b10b9a) (w 0x1c4c387871b0e46 0x123c0c4406f800a 0x142c0c54077800a 0x3241da88470c3e)) (q (w 0xd42574083800a 0x11404180b70626 0x2cc45f811d01da 0x48c08484cd0362) (w 0xc6403b81ed136e 0x123c01d81e907ca 0x11d41a9836d00de 0x15144b7848b053a))) (q (q (w 0xf1c011804112ea 0x62a01aca570056 0x2c429180418a5a 0xf1c247803b006a) (w 0x227c34c403594ae 0x227c352406f8cee 0xec403782e90d02 0x2f4349406f800a)) (q (w 0xc8c0f240778e1e 0xd4c266812a8107 0x211c443806f0a16 0x14b442885930b2a) (w 0x126401d88bf0316 0x1be0158a57078e 0x24f401d857d10a1 0x1db43b780b10932))))))) (q (q (q (q (q (q (w 0x295c1e3806f0eea 0x14b44d9406f806a 0x5540b140bd800a 0x69c09a81c3089a) (w 0x12c1cf825d04ee 0xb54076829f008a 0x136c24e80770212 0x11d41b68127097e)) (q (w 0x43405c88ea808b 0x46c330869d04fe 0x32407b800b0c8e 0x18a43f6854d0212) (w 0x19ec3b6876f127a 0x1143a287750e26 0x11d426684db097e 0x8c1e3806f024e))) (q (q (w 0x1401a802b14ae 0x151409780748017 0x1a4c20f863e808b 0x1c3c38d86730e3a) (w 0x114005897480df 0x2e0158a57006a 0x23b442840358912 0x65c0768108808b)) (q (w 0x1c8c296804480eb 0xec01183c700ea 0x12ec231849514ae 0x49c26684db097e) (w 0x254c1f28319006a 0x124423a804f06da 0x295c01585450016 0xae04289f88017)))) (q (q (q (w 0x56c4c084111521 0x1403e810e806b 0xe7c1a985c88077 0x25ca022c005073a) (w 0x4a203ac15d0166 0x20044f0804b01ba 0x1c3c0ca871a80ef 0x210408b807a80fb)) (q (w 0x6cc3e08091116e 0xd4c247807d0016 0x64414e85c30c62 0x1ee1e380230916) (w 0x1f6114809b09f5 0x1154280863f008a 0xff422281190d26 0x1c5c1e388b712de))) (q (q (w 0xba429680050e1e 0x1c3c38d8723038a 0xa742e1800b0046 0x14247807b0916) (w 0x7c4550825e8173 0x13e407f811713c2 0x25bc22288411482 0x32e1f08545116e)) (q (w 0xa742e1807b0172 0x2aa03dc00b0916 0x3bc20340ab8cea 0x21540a688870a82) (w 0x6b413e86fb1366 0xf1c3b9848f0dc2 0x1dac38987750b86 0x1c4c06580050162))))) (q (q (q (q (w 0x122c14e85c300f6 0x39203dc00b0046 0xd4c05cc3dd07c2 0x1c6c391871d01ce) (w 0x32e0c883c70e1e 0x1de43ca89790f21 0x1c433a87350d8e 0x105445b82d3006e)) (q (w 0x141a98191078e 0x1dec073877e81db 0x1d4c17886f681df 0x1f0407640f7800a) (w 0x20451985fc81db 0x1614114858302ea 0x14f4132800d02fa 0x384133826b01fe))) (q (q (w 0x1d402a8077117e 0x2e416284c101da 0x12640c88415116e 0x1f8c0b7400d800a) (w 0x984519817d036a 0x3fc07d81170232 0x206002822e80ab 0x31c02f81830ac9)) (q (w 0x40c080825500a2 0x57c09b840f0102 0x50c507802501c2 0xb6c16e84331342) (w 0x14f40c8805507fa 0xe7c00684990f82 0x3bc00288b7058a 0x1f0429e80f700e2)))) (q (q (q (w 0xd4c24c8191078e 0x141ee800d0c62 0x26dc2ac8076804b 0x36006802500ea) (w 0x32a012c0dd0259 0x1cc0058023001a 0xb14099400d80f6 0x151425d88b7087e)) (q (w 0xf741f0810b01ca 0x1bdc13d803680a3 0x374094825c80ab 0xae042802b102e) (w 0x87a012c0e10049 0x1c60f6811f02ae 0x1ce07080dd0d79 0x3600580510019))) (q (q (w 0xf1c01a8a4b01e5 0xd600287750162 0x5cc040c2f10df5 0x1dc0404085800a) (w 0xb82040c0050ee6 0xce422186470062 0x9ac46a8011066e 0x1b84042808104ce)) (q (w 0xf1c45b82c5006a 0x1dbc3b687750ed2 0x1d1402887130ee6 0x1ec0058023001a) (w 0x1c8c073871c801b 0x19c1e3870f0e36 0x19c1e380548063 0x221c2c980e8806b)))))) (q (q (q (q (q (w 0x1de43ca8791116e 0x1f4c06082530d8e 0x1b4c33a80911366 0xf1c0158061006a) (w 0x18c41a9803100ce 0x1ec006829d0b86 0xd600280230016 0x1b1c3ca846d0f21)) (q (w 0xb4c0b2850d0a16 0x22dc33788870cea 0x26cc01b80c104a6 0x103c4db86d30122) (w 0xf1c133826b0ab2 0x170c318835300ce 0x1d2a01bc005053a 0x1d4c1d4874f1506))) (q (q (w 0x1f4c2fb80ab0eaa 0xd445f81ad0a7a 0xc401b8067078e 0xa742e1863106a6) (w 0x2c011807b001a 0x9fc0794031800a 0xf1c002877500ce 0x288a018c07b0062)) (q (w 0x13f427c84e70432 0x187c28384cd098a 0xd4c1b683b1108e 0x141e388b70226) (w 0x1c7417484670a56 0x1c5c387871b0e46 0x1a45114035853a 0x13f427c81d70452)))) (q (q (q (w 0x21542668541098a 0x1437b827b1392 0x12740c98976806f 0x5cc0b486bd00e6) (w 0x1d541d4852d006e 0x228405e4037853a 0x12fc12f80c9076a 0x9c4048353002e)) (q (w 0x1414e802b058e 0xff416d86b0802f 0x22dc1e3801701fe 0x5e00286d30a8a) (w 0xe7453e81d70d99 0x21541a985410996 0x5c3cb87090cea 0x22dc14e83c70da6))) (q (q (w 0xcaa00bc0050a8a 0x14174867511b6 0xdc00b849c804f 0x8c01a8545116e) (w 0x2c03d800d0062 0x64c0944017878e 0x127407e89770057 0xa740b9816900ee)) (q (w 0xdc51e8016806f 0xc401a8545116e 0x2c03d800d0046 0x3f40158264802f) (w 0xae0f687b100ee 0x119c2958a4b12d5 0x5a40154031800a 0x1dd400583c70062))))) (q (q (q (q (w 0x1c4c03d876f0eda 0x3414e8023002e 0x3603d800d093a 0x164c0b64017892a) (w 0x210408b87d30cb6 0x1c72015c0050e42 0x22dc169802b12f2 0x1ad438b800b078e)) (q (w 0x1c84294870b0e2a 0x205401181c50e46 0x1082015c005002e 0x12240064031800a) (w 0x1d542c4874e806b 0x221c3a387250d76 0x19c3e985931366 0x2a43534037800a))) (q (q (w 0x156002878b0e06 0x1bfc08a84370051 0x17dc2c982f102de 0xdc02a80050fa6) (w 0x1b40db403780ce 0xdc3a986ab052a 0x1403389bb10b6 0x1561188452806f)) (q (w 0x22dc16983c7006d 0xd424887c10a7a 0x14005800d002e 0xa1402a8854806f) (w 0x1b943c18437029a 0xdc3bf87770dfa 0x19c00b800d0922 0x54a01ac005006a)))) (q (q (q (w 0x22dc0fc8173004a 0x7b426a8107035a 0x3400583dd006a 0x16ca012c0170056) (w 0x8aa015c37f0706 0x14b424a81c508aa 0x1c8c38c80050de6 0x2c028800d0046)) (q (w 0x118402b8a5a806f 0x45c13081f104be 0xed202bc0ff01f6 0x220445081b5127e) (w 0x12fc00285271366 0x28cc27c839b06a6 0xff452f82db05ae 0x22dc1ee83c700ae))) (q (q (w 0x28f43e0853d0a8a 0x9401b80170912 0xde002800b001a 0x1408c80a30c7d) (w 0x8a404d88c880af 0x18600281c11036 0x14b4030805707f9 0x1a4c45b872304fe)) (q (w 0x3424a81c508aa 0x9401b800b0a8a 0x4a202bc0050046 0x1dc07e89771386) (w 0xdc0fc817300ae 0x340058545116e 0x1f43234025804a 0x1da452f81c11036)))))))) (q (q (q (q (q (w 0x23643304037800a 0x164c01b83fd022e 0x1a7403681b70f7e 0x1b84244814d0ede) (w 0x14445b80170ed6 0x1da4006800b07ba 0x2c401a86fb0e8a 0x1b0a00bc0251496)) (q (w 0x7e40b980df1386 0x2c3898769116e 0x940068023002e 0x1c8429886748017) (w 0x1c4c1e3880b02fe 0xf6c04683530e36 0x14c404b400d87be 0x10dc02a8806802f))) (q (q (w 0x534244871d006b 0x12540e284910e32 0x1bcc39085310462 0xa1a01bc0051016) (w 0x196c34980cd0b36 0x1c741fe8533005a 0x8a42228a2305b6 0xdc26b87f309f2)) (q (w 0x215c37987131016 0x341f186730e2e 0x14011800b0e1e 0x123c1ec853c801b) (w 0xde00286f704f6 0x9ec24c82f10a79 0xb9c2d04051800a 0xed41d880d1019e)))) (q (q (q (w 0x13341bd84c306a6 0x10dc02a84f1029e 0x14414e874b123e 0x21544d987b91142) (w 0x9ec16980370e9e 0x5641d586f710ae 0x1d143a986770e9a 0x1d1c39286bb0e92)) (q (w 0xde002800b078e 0x1da43c185310121 0x26ec41c802680a3 0x8c424787ac804f) (w 0x21ac2754057800a 0x1b401d4061800a 0x1a1c3ca86ab019a 0x14f401b80570ee6))) (q (q (w 0x141e3848f0f82 0x1a1c128879480af 0x5ac451806d0a62 0x1f0429e803700ae) (w 0x15e00283c7091e 0x26cc45089a90d21 0x19c4380853100cf 0x1f0402b86fb0e0e)) (q (w 0x1401b83c7091e 0x1a600288c880af 0x163c045823100da 0x26c24c87c10a7a) (w 0x1ce00282c5073e 0x1cc3b986750f29 0x14442b80e506a6 0xdc1ed83df078e))))) (q (q (q (q (w 0x12643e080570b1e 0x13ac34840738016 0x26c1d885cd0fda 0xb14072839f06a6) (w 0x1bf438082e910ae 0x1f0429e80730df6 0xf6c1ef83c70932 0x1ce00280370016)) (q (w 0x132c22e809b1259 0x19d41a98527073a 0x192a03bc005078e 0x5c33181510396) (w 0x1e243c880cd086e 0x8c403b86810d4a 0x18ec3554017853a 0x5c00286870f2a))) (q (q (w 0x1dca00bc3c70b1e 0xdc02b80170062 0xf1c039805110ae 0x19c38040178016) (w 0xf1c00b86fb0ce2 0x1402b858f006e 0x1542cb40178da6 0x10dc37b81bf03ca)) (q (w 0x1d4c1d5874f0e96 0x53401a40318b1e 0x4f43bb8783075a 0x215c026813f0272) (w 0x193201ac3db07be 0x15201bc78b0292 0x54401b4051886e 0x2742aa866510b6)))) (q (q (w 0x53403680611402 0x1a0c3c586a70462 0xde002853d0f36 0x15633f846b0d45) (w 0x153c02a814d00a1 0x8c40f285930b2e 0xa54036825a80ab 0xdc02a86870d56)) (q (w 0xde002853d0b1e 0x5340f280510b2d 0x1dcc3b5876f0462 0xc42c78035006e) (w 0x124424484950a7a 0xd6002800b002e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362820694),(2,95),(3,1094503367748329685),(5,76171292748756839694975170),(6,601705660287977325182844354742),(8,981883686357368922),(10,1761475),(11,41210997074288818996771518285413269660),(12,963870386016411671),(14,708163969013839079286820298774),(15,76472970801336635897733314),(16,111230030769545052141977658),(17,8966113035201688485947),(18,623995230197816030781236592731),(19,4361035009777400275457419820646414),(20,111230030769542853118722102),(21,1094496219781619895),(22,616567589962103741432240218263),(24,614091710584563301629121118255),(26,337600487768895251826818389847048846819383),(28,1139543212178292896),(29,264946977058585755172072538126),(32,5111746638324042180122695564771375),(34,64985297241889629805297678),(35,9335174031209676587160),(36,76473745668184817652080828),(38,1080980472493310064),(39,69521389057112788866498754),(41,12322906976431257542726),(44,2821383227403813894025884574101040901544607883),(46,2332742055024220950795652145274959),(52,576491540709556238),(55,4868357723081329061305528363761722),(56,616567590331079147607972741289),(58,8966158069546815512711),(63,927837190414123023),(65,279802862029867668126399135791),(67,134700644655253),(71,3394610782212584628246),(74,134704604553414),(76,8855419025868774957083),(82,65891179958868006421053454),(88,138553095888986),(91,8892312527214696603738),(93,136905372393641),(106,139104060121269),(109,264948790484262719457119920175),(114,73450766905741258387980482),(117,102265051635847),(120,1026937277300465858),(143,1121521114201645228),(144,76472970648196653763477643),(146,16979828881),(150,124804368777350),(152,873791246241448070),(160,107214464712872),(162,1048638),(163,1540348726613663766),(165,9187573052623585460403),(168,13490135185),(172,136353267327054),(176,990912328303599755),(179,7302553858654636807934968194465862),(180,1094498968694874259),(181,136354072633434),(183,11807033199947460640830),(185,118210990366855),(189,15436898511),(191,626472924476845013411395461314),(192,1121529362954821816),(194,108208011521560232057159710),(195,73753441168072726898352322),(198,1139531116342124698),(199,8966176069101918019757),(200,16913465473),(204,1508769654561849426),(205,579418204928159558188122464314),(206,321265438430319699119964784956359499186314),(207,1121529914053157077),(210,1067478468093370536),(212,1053941280395296874),(216,73450730012239365261344918),(220,1026919682631098536),(221,927840490828922958),(224,136903225057464),(226,102266259095598),(233,131953275027600),(238,14765203601),(243,76473745654671270527860930),(253,34760565381055563587575855),(254,10551929466763308425241),(260,1139514620849135674),(261,76473745663672971553325268),(262,8929151952371149299727),(263,963870386016215063),(273,599232500292500700848365093064),(278,1089970077414260850),(284,1035926881885814886),(296,264946977058585755172072562702),(319,63),(321,1288079525166702606),(327,1414193508872806426),(332,2028466290842674116885172300431366),(333,8043744286519219970071),(334,15705358563),(339,14942313105852063088706),(359,12322888959833724805134),(360,1049465171377447046),(362,119857237680263),(373,2028466291749516073564784185065478),(385,599233709292125307270466224332),(388,14610325754071552163856),(397,23879015370797896071069710),(429,9335151511563211866284),(430,57491443542417847953778846112267059206),(440,1089990970954121427),(441,9003105606939157643476),(443,1089990970819895442),(444,1292603469920190489),(446,126456924520550),(471,10551893428619366842385),(491,810742502202245148),(499,827014676888993628745944915982),(516,1099011915513651410),(520,1859759),(526,1080962878159519856),(529,7626800101776549144912080545464376),(534,91282533493058972573622286),(540,1288077325875011598),(541,3514715),(542,136905574195431),(554,927843781712404495),(558,3547447),(567,1121528812662317265),(570,8486470663288825381058),(578,1135037413930541228),(617,104575551798932480008347677),(622,9335147007963584700620),(629,86441664446150301964296214),(633,24181431293142290460262417),(641,5132066197616472013272868929675408),(669,481917598875992078),(670,95663820357678),(674,2040037),(676,1139547611231649980),(679,3383583),(683,963869287847886934),(684,136355885326525),(685,134156727894211),(688,14647165200672710262850),(699,995410424936398878),(700,3209985700644520189966),(707,10551947485560401289245),(709,12765628834750780792858),(711,16644964481),(721,1080944184179867760),(722,702641815480746012),(727,1080981022584717456),(729,1099011913835569335),(735,3514711),(738,131955691208861),(747,120410953146515),(750,136351858401432),(751,1508763056686776390),(756,13318846477486608433158),(759,35063092006408789468790858),(760,2974043),(761,851282596570955932),(779,1139547611097219256),(784,1941709),(790,100949254004974105169363023),(793,12802463769505168965646),(795,136905574195409),(811,873792346357121158),(826,38689574245281106435366974),(864,1135006073687965820),(875,86441553801714655652192281),(883,626472924403031014418945810626),(979,3383655),(980,2629919),(985,3547457),(992,12215238719),(1001,227057741840446),(1003,1121530463809020113),(1008,3481959),(1010,76472970792326687394119834),(1014,3547423),(1017,139104933011640),(1024,1094478076094898346),(1034,12483674175),(1036,5132066196407620016681475903127746),(1037,118211527385238),(1043,139104596893867),(1046,279253966913847318),(1047,12433555911827564068930),(1048,136905574195401),(1052,3481935),(1055,16912490526),(1056,16174882976),(1059,3383643),(1061,3416379),(1064,21475885103),(1067,1139536064882999490),(1068,120960976576587),(1069,3481903),(1073,14765744323),(1078,16980418780),(1079,3449175),(1080,2810143),(1081,1116991675178483832),(1088,3547439),(1095,8597218684474540802242),(1104,3416411),(1105,16644055070),(1107,136353804197974),(1108,139104933011688),(1109,2744607),(1110,76473487157030168680571050),(1115,1026942224498704541),(1119,1425471),(1124,4722789852023024173070),(1125,2744641),(1131,3481969),(1133,14429085767),(1135,3449203),(1145,76473745654669621260427458),(1147,1089990971021230278),(1148,9335174031210079281335),(1152,3416435),(1161,93695551328666912121282582),(1168,9335174031210683580598),(1171,1139544862318485724),(1181,16175038671),(1187,3449191),(1188,1026942225773822146),(1189,8929215044004330766538),(1190,8412706207741305774230),(1195,833265998702715032),(1196,16712007797),(1206,1089990971021205705),(1207,1085492868750647490),(1208,1089998118048161993),(1211,1094477526070542490),(1215,136905573867689),(1216,1094477526137757862),(1217,139104597278893),(1220,139104597270716),(1221,16712106153),(1222,10551929457416385806361),(1224,2842911),(1229,9298280542513307353309),(1231,1135044011537342665),(1233,1139547610493149365),(1235,1139547609687875765),(1236,104576031414278396255133725),(1237,264948790558054204299589271594),(1243,1099011914909311159),(1250,136905506611381),(1254,136904768413865),(1259,1121530463809020124),(1261,136904768659667),(1263,1139547611231781084),(1264,1094478076094898330),(1265,1121529911972421813),(1266,1139547611030405333),(1273,1666466560019677234),(1278,139104932528309),(1279,120960977551507),(1280,10551947471814895312910),(1281,1139547610829095133),(1290,1094498968963571890),(1294,1802321),(1297,128107534688406),(1300,1121530460318908568),(1301,134706416558269),(1304,79170139185167),(1305,113259361722383),(1306,113261375111214),(1310,16913399937),(1316,9187577528733475963032),(1321,1974499),(1322,1139547611231781052),(1323,1135028616763613340),(1327,1026937277300359313),(1331,1139543210903052318),(1333,1139547610761617589),(1334,1139547611097038878),(1335,1085492869287542978),(1337,76473745654666871944265897),(1338,139104932921525),(1341,132505177284623),(1346,8634067138824709456076),(1349,1080994218401956011),(1357,124806650757288),(1363,990912328102273181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1106479 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x164c014815102dd 0x28042aa854f11ae 0x215c21b869100da 0x1bf433886ff0e06) (w 0x163c01a86fb0e0e 0x122424a853d0062 0x1400580170922 0xf8c00b84950f82)) (q (w 0x1401340178016 0x2c0bf8016804f 0x117c16a82628053 0xb45148a55016a) (w 0x288c1b6814b07fa 0x215c27c888f05b6 0x105424884d7001a 0x2c00b80291242))) (q (q (w 0x19d2006c00b07c6 0x14c40c3835304fe 0x5e387871b0e42 0x71440a8455004d) (w 0x1c6c3908531091e 0x20a013c0050e1e 0x126407281c506a6 0x9fc3e94029800a)) (q (w 0x133401484230c22 0xba432d8237002e 0x1c3c38d87210a62 0x5e00280270e3a) (w 0x5c0a8827f00dd 0xf7c1ed8857004e 0x1c4c0058717078e 0x5e00583e30046)))) (q (q (q (w 0x278440081730cad 0x26dc20d855910ae 0x232434c402782d2 0x18cc1d84029800a) (w 0x1a92016c00505d2 0xb4052403180d2 0x297c51980290062 0x2a6c0ba82e1066e)) (q (w 0x8a42ee835b04d2 0x22fc51a809b015e 0xe7c1a984bb1302 0x39421884290b1e) (w 0x10445298857058a 0xf7c0138415053a 0x34015800b078e 0x200200bc005002e))) (q (q (w 0x196a014c9e10096 0x841498151046e 0x15542a788d70b26 0x1a4c22a80cd021e) (w 0x1c64244871d086e 0x1c5c00588570922 0x19cc39085310e26 0x5c24a81c5102a)) (q (w 0x2c1f180050046 0x4343d488508043 0x13aa015c0050d32 0x1e6c353866506f2) (w 0xc84253402d800a 0x1a740c284370766 0x235c27586ab0d46 0x16642a788470f4e))))) (q (q (q (q (w 0x1401688510b26 0x22fc51a83530056 0x32404d80af0b66 0x20044bb81b10a26) (w 0x124424a840108c2 0x12242c783c7004e 0x3401080170016 0x86136818e802f)) (q (w 0x9e005817f002d 0x14cc34984551191 0x1114511871d0136 0x215c3f984f90452) (w 0x8c002871709ae 0x5c0138495038a 0x2a6a011c0050016 0xa4134826d00e2))) (q (q (w 0xdb447c8075025a 0x1fca013c4d70b66 0x9c14e8021023e 0x3400b802311f2) (w 0x88a005c0150016 0x360058475009e 0x44200bc0050219 0x140874021800a)) (q (w 0x9e00283b68047 0xec2014c0050769 0x141ca402b800a 0xc60028396805b) (w 0xee201ac0050725 0x141934037800a 0x13e00283288097 0xcaa028c0050649)))) (q (q (q (w 0x1429e4055800a 0x18600289aa80af 0x72033c00509a5 0x140a3401d800a) (w 0x1a63d9828a800b 0x13f428d82010459 0x11f415b84e31316 0x1be39e878108f6)) (q (w 0x145a038c9490019 0x14ea037c4e300de 0x1ce342871f01a6 0x162c034c0690b99) (w 0x83403982610192 0x5c411681a1039a 0x80c515850f095e 0x1dc430b84f90452))) (q (q (w 0xf441f183f5088a 0x1d4429183c710ae 0x1bb42448793091a 0x14b43cf8039091e) (w 0x1ba039c7810e7a 0x1e7c0398a6f055e 0x1be3c0873d0a5a 0xadc039c2a50ab5)) (q (w 0x21b44ef84d708f6 0x83c00c869080eb 0x1de29687668033 0x19a203dc52d0e11) (w 0x14b43c7407d8a5a 0x20e29687868103 0x1d4042c52d0e81 0x1d62a2834b12de)))))) (q (q (q (q (q (w 0x22e15e85df00a9 0xfda046c52d0ea9 0x73403f407580ea 0x1ec120807c80ff) (w 0xfda048c0a7013e 0x1bc03a84d90c6e 0x25e4ab84ae80eb 0x1224247804100ad)) (q (w 0x2c41e38523091a 0x1d40428083116e 0x27629687968083 0x155441c805505d2) (w 0x15c15e81fd1462 0x122c247808d0102 0x20fc03e848d0912 0x10452b8119022e))) (q (q (w 0x2c403a852307fa 0x1234012404180ee 0x1d404280b10082 0x1224003402580de) (w 0x1bc012896f033e 0x1e041808500ea 0xc1c19e8785105d 0x13c03c852d0746)) (q (w 0x474016800500aa 0x904437883900fa 0x7403d85530aaa 0x1dc04882bd0af2) (w 0x8a40eb84bf073a 0x1641f808d00da 0x74012c8710061 0xd4c03b8091057a)))) (q (q (q (w 0x15c00284cb142a 0x294c2478081011a 0x127c291848b091a 0xe743b34005907e) (w 0x1ec0eb84bf0af2 0x6ac00ec80104ba 0xb63608083034a 0x12bc0d381a10039)) (q (w 0x12ba00ec6c1005a 0xb609a8171090a 0x136c002852d0039 0x20fc280822909f2) (w 0x1dc15e8030800b 0x21bc2658a1506a6 0x8412385530432 0x1b4002809b017e))) (q (q (w 0x136c2808523107e 0x20402b802d09f2 0x294c245848f011a 0x2104280848d0912) (w 0x2524169834b088a 0x214041800707a6 0x1603a806f0a46 0x1514003c8f309f1)) (q (w 0x1bfa00ec4d700e6 0xb63ae86a30af2 0x1bc03a801d0009 0x12ac4ed8a84803b) (w 0x151453783f70566 0x1064318489091a 0x1bfc38c81df0059 0x15444508028805b))))) (q (q (q (q (w 0xba41f3875e80df 0x1d60c083f680e7 0x1fb403dc0630041 0x246455804e80fb) (w 0x1aaa051c5f108a1 0x269c2ab40a594da 0x264401b40a78002 0xbc12080c48153)) (q (w 0x1994381864d0236 0x1b5c2c383af0136 0xd241ff402f802e 0x193442b804d0236) (w 0x1b5c1d7802f0cca 0xbe39d877f0a46 0x8a055c48d1479 0xc205ac5b50fda))) (q (q (w 0x20e42df805110b2 0x14a028c57f0b02 0x2c419b83590332 0x13e402083f7099a) (w 0xaf425880831336 0x100c03b80ab011a 0x122404e848b0102 0x1060c88a3d000a)) (q (w 0xf1c4a4805d0161 0x10421a84ab07ee 0x267c040809d0806 0x2ac046848b0912) (w 0x12c4041808500ee 0x1060c88a3d000a 0x1c4537846f07ed 0x14e246848b08ea)))) (q (q (q (w 0x148c031809100f5 0x12c44cf805280bb 0x2140c88041000a 0x23da002ca3d0106) (w 0xfdc1e8849302fe 0x542c7854501e2 0x3c41fb801f000a 0x14246858f0a8a)) (q (w 0x125c4f2401f802a 0x1234020c58f000a 0x12342c7401f803e 0x1c6298872080a7) (w 0x6e203bc5330099 0x13f4100898b0346 0x138c1ed8a8b0a3e 0xd0419f8077056a))) (q (q (w 0x2060298343000a 0x1dba041c5330f31 0x216299876106b2 0x59c018801b0bd1) (w 0xbb43f085bf084e 0x12cc03086090c16 0x1dbc3c8878b0806 0x1d8436587390efa)) (q (w 0x13f4100841c8037 0x2364bf882706b6 0x33c19a82b90035 0x10ec0da802900be) (w 0x12cc306860b1102 0x184171808d099a 0x1a0c3c582d30806 0x14cc026876f0f22))))))) (q (q (q (q (q (q (w 0xf1c0be84ed010a 0xfdc1ef83db07c6 0x148c24d8057000a 0x6c10580828037) (w 0x12341fb83db053a 0x1400f80530102 0x280a00dc493092e 0xb4419a405f888a)) (q (w 0x125c001803d0086 0x140428781af033a 0xf8c1ef84fd00ea 0x16a001c7f307ee) (w 0x13f428781af007e 0x74c001826d04c2 0xf8c1ef801b003e 0x14029848d07ee))) (q (q (w 0x1072001c4930936 0x1124280403d8a66 0xc01e8533009a 0x1402983df07b6) (w 0x14c4fe848d07ee 0x5344164003800a 0x10fc3c5849b00ae 0x199438180a109f2)) (q (w 0x148c27282430476 0x1d84001822900a6 0xf6c1ef804d003e 0x123400283f70a66) (w 0x15c22e89128087 0x214018849b0b82 0xae416180830f16 0x199417088a90142)))) (q (q (q (w 0x9140ba81770e06 0x134021841d047e 0x7c29185330ec2 0xfdc1ef83db00a6) (w 0xc1148005091a 0x10e29180688063 0x32438e826d04c1 0x214021802900ce)) (q (w 0xf1c00f83730106 0xf8c341876f07b6 0x124c14e8533000a 0x6c02984f9087e) (w 0x13401880030452 0xfdc1ed83df0a66 0x161a030c48d000a 0x1c0c353809900de))) (q (q (w 0x19a034c6830ede 0xfc090871d0086 0x126c0e981af00b6 0x144c041808500d2) (w 0x1a0c03084d70a1e 0x4f429987610ede 0xc1148031026a 0xfdc1e383df07c6)) (q (w 0x6c029801f000a 0x10403b4003891a 0x12340018341067e 0x20c20484dc8007) (w 0x6e002835306b2 0x260c100893b0079 0xf5428d898b09fa 0x3c2018c00509c6))))) (q (q (q (q (w 0xc41e883f710c6 0x14c00180050a8a 0xc629887948007 0x199a01fc53110e5) (w 0x14c434340418a62 0x14e299871c8087 0x1dba02dc5330d05 0x14cc35340618a66)) (q (w 0x1a6299866480cf 0xa037c5330ec1 0x16cc5244075868a 0x20c26b87f313c6) (w 0x22840148353010a 0x148c037898d0aa2 0x1842c783c7000a 0x10fc0bd408180d2))) (q (q (w 0x20c26b88a90986 0x14c0478353010a 0x7c0378081013e 0x5440348067019a) (w 0x163c03b805b00c2 0xf6c1ef83e3091a 0x141fb83c707a2 0x1cfa001c0750006)) (q (w 0x4f401f401f8a62 0x1e3201fc13f0272 0x1e2a03ac48b0a62 0x14cc3a740778a66) (w 0x124403b40818006 0xd4175804a811b 0xafc15d886f1072 0x8402e85530aaa)))) (q (q (q (w 0xa201ac0630a46 0x158406b85cf0796 0x20e402582e50532 0x2fc3f9408f9142) (w 0x146c0ef89f28123 0xfe455380f900a6 0x27600283bf06a6 0xd6431684030331)) (q (w 0x23dc048839e8157 0x1bc15e808c8123 0x12c17487910122 0x13cc2aa82b91072) (w 0x16c04c80631402 0x45c033864d0b5e 0xc002852303ba 0xfdc19b85330b1e))) (q (q (w 0x23a046c06107f2 0x15442aa838b0746 0x18c07a807b006a 0x148c033811d013e) (w 0x1ce436580050a0a 0xfe41fb83370efa 0xafc046806900c2 0xd6299864d0576)) (q (w 0xdc17484910f21 0x6c36b85511142 0x19c02d809909c6 0xd4092834914be) (w 0x1429182bd00ee 0x14cc3bf873b0b1e 0x234034806107ee 0x27c01286d6806b)))))) (q (q (q (q (q (w 0x16c27189e50036 0x4941a48a5f00ce 0xfdc2c780050a46 0x19c04f805c8037) (w 0x1cec01a801b0c9a 0xfdc19b85330efe 0x6e046806900c2 0x41406c826f00a5)) (q (w 0x24c033811d09e6 0xc5c4ef83770112 0x206c1ce83510c42 0xcdc2c780050a46) (w 0x1d84046806107f2 0x16bc299864d0036 0x19a012c3f70006 0x1934012809b00ba))) (q (q (w 0x9629983f7066e 0x269c28d826d0079 0xf201ac58f000a 0x145c40c820108f2) (w 0x262c2c780050a36 0xd2452f84e309fa 0x1cec2c78005069a 0xf201bc3f70efe)) (q (w 0x11c4e2823f0356 0x23dc3f989df0a92 0xdc2d780250572 0x14046801b0ec2) (w 0xfdc299858f0006 0x260c27b80588037 0x8ec059803d0b46 0x1dfc52f858f000a)))) (q (q (q (w 0xfe405f873b07ee 0x13941008988804b 0x3242798066806f 0xe7c4a682b90786) (w 0x148c2eb8025008f 0x1dfc52f864d066e 0x6c299873b07ee 0x91c05f8046804b)) (q (w 0xfe419b8523004a 0xfdc3bf8a5f0c9a 0x6c01b85330e76 0xb3a012c0050b1e) (w 0x1dc032828b1196 0xc0c24a849100ae 0x94037894b061e 0xdc01e898309ae))) (q (q (w 0x163c00185230452 0x1934002801b066e 0x1cec1fb877f14be 0xa3c38140258a66) (w 0x1544061884b015e 0x47407583af0066 0x324043805300ce 0xf0c4a5827304da)) (q (w 0xf4310830f0a3a 0x70404184e506a2 0x148c01287f309fa 0x6c1fc858f0006) (w 0x1dfc52f864d000a 0x96299873b07ee 0x58406180ad0261 0x27fc4a58275010e))))) (q (q (q (q (w 0x1884187851d0786 0x14040e0817906a2 0xfdc0018117048a 0x135c09a813707f2) (w 0xce2c780051316 0x297c019811d07f1 0xde39d83f70efe 0x12c04d807d0b69)) (q (w 0xf603182e3129a 0x2404059809d0e05 0x4c415c8551073e 0x32407184f3075e) (w 0x19c01e83c313fe 0x6c19b8523006e 0xfdc3bf8a5f0c9a 0x135c04185330e76))) (q (q (w 0x163c00280251316 0x12540a68056806f 0x1dc15e80510426 0x8a438184910142) (w 0xc0c16d81c1139a 0x1bc4a5830f009a 0x135c0198069006e 0x148c52f80251316)) (q (w 0x1dfc39d858f0006 0x6c1fb83370a66 0xd42f94025800a 0x26244c184fd1316) (w 0x1401285c509c6 0x6e00d858f0006 0x179c03b840102cd 0xafc26b84090986)))) (q (q (q (w 0xbac1728083054e 0x1e441a9808506aa 0x251c4d48029004e 0xbc2a885531142) (w 0x13b403780670132 0x1df439c86cb0b1e 0x215c16983db078e 0x184299877f0e76)) (q (w 0x6c1f1805b07a2 0xc240274025800a 0xd74172806b0ac2 0x1e44508839004e) (w 0x5c08e85510aaa 0xd5c1ce809b017e 0x1ce4365852306a6 0x18416983c70efa))) (q (q (w 0xb6428082b90106 0x25b41fe83db11ee 0x9442b80030016 0x2642c7873b0efe) (w 0xf8c29983d100ce 0x1e4200bc0050036 0x1b42018057092a 0x1fb446f8a010966)) (q (w 0x5c01485cd0b8e 0xf1c29180670132 0x20c1f1805b00c2 0x13e4266897100ee) (w 0xc00588f705b2 0x1cec42b83db07a2 0x163c01285330efe 0x25a005c0050036)))))))) (q (q (q (q (q (q (w 0x5439540178a1e 0x10f444784f88037 0x29bc27b8016804b 0x13942a2861712de) (w 0x2a1200bc00509c6 0xdc2013c47b08e2 0x17ba014c4e30446 0xaa017c40312b2)) (q (w 0xdf417484030146 0xf4400487370e5e 0x12b41fb83c710ae 0x11c42328419088a) (w 0xbe174802e8057 0x145a019c4890e6d 0x249a01ac3810952 0xba401bc031012a))) (q (q (w 0x155415c88390096 0x5ac0668a0109e6 0x228c03180050a46 0xcdc00f803f14de) (w 0xeba01ec00b07ee 0xb8c064804b1156 0xf41b083bf0fca 0xfdc53783370696)) (q (w 0x18c08b86870a46 0xe408d85310ca2 0x14005803f003e 0xec018403d9146) (w 0xf440b58489019a 0x1a1c031803d078e 0x45c08d85310ca2 0x7c01c88a30a46)))) (q (q (q (w 0xf6002800b007e 0xec29880cd0d0d 0xc4247805700da 0xf441f1816b0912) (w 0x2c4518523078e 0x12a428e4047800a 0xae401b404d84de 0x20e4025804f05d2)) (q (w 0x29bc45182830aaa 0x4740268071066e 0xfc00f8039069e 0x2c01e804707ee) (w 0x14c43284037800a 0x9c07c851c809b 0xdc0b58361031a 0xd3c08e804d00c6))) (q (q (w 0xf402383f714de 0x7c01c88a30006 0x9e002800b007e 0xb8c06480b50095) (w 0x148c01a83bf0fca 0xfd41a583371146 0x2c4b780050072 0x10a01ac03f003e)) (q (w 0x280404f8041022e 0x1d201bc5230042 0xdc2aa8839059e 0x228c19b803502d6) (w 0x2c01f801f0072 0xd601388a7000a 0x10a01ec4890015 0x228401e80311352))))) (q (q (q (q (w 0xf8c0b580370aa2 0xd41fb83c707a2 0xfc00f80391146 0x9c45380050016) (w 0x9e2478056803f 0x228c00f803180da 0xc200fc00b0a46 0x1fa018c00b0a46)) (q (w 0x11f422284af091e 0x1a5c35080a510ae 0x1429183f50062 0x7c276800b0006) (w 0xfdc53d80268063 0x9e00585230062 0x18c32486410071 0xff41fc834f0aee))) (q (q (w 0x127c0028505004e 0x280c25740278016 0xd61e880048063 0xde23e82730a39) (w 0x21b41fb86e714dd 0x2c002803510c6 0x20e41f34035803e 0xcdc2718555124e)) (q (w 0x1bfc1fb8a6f0872 0x9c3b587330eba 0x29b405d8139006a 0x7c0058005026a) (w 0xfe408b8670807b 0x8c14d8019019a 0x9c29180210872 0x4d453680bb006a)))) (q (q (q (w 0xfe00f800b000a 0x155441c8a1d059d 0x140a01fc027007e 0xfdc1fc84e3069e) (w 0x1400d800114de 0x7c00584470272 0x10401f803c8083 0x29ca01ec00b0916)) (q (w 0x2c09c803d002a 0xc201ec005003e 0x34280896d02e2 0x122c22388a9002a) (w 0x1cc3978016801b 0x842aa88390096 0x9142578019066e 0x262c280850f02e2))) (q (q (w 0x111c01385230912 0x122c09a8a6d0176 0x7c01a803d001a 0x3600280030016) (w 0x66c201835901b5 0x114456802d0002 0x140405f82410452 0x6840e3811d00ae)) (q (w 0x122c1e383e3039a 0xd2c4208a6f0062 0x148c15482af088a 0x7425880270006) (w 0x1409e813b003e 0x56174844f0016 0x4c34b82510b49 0xf8c42b8009001e)))))) (q (q (q (q (q (w 0xec06c819a8013 0xdc1a78a6704da 0x148c00483f70a3a 0x11f409e80270006) (w 0x54227800b000a 0x6c05587328013 0x122c26684e314de 0xf1c1fb8517066e)) (q (w 0x4f400f801d0012 0x26005800508fa 0x216c456842d0e35 0x15c2aa811d0482) (w 0x28040e681a10c2e 0x1a943408031091e 0x25bc24484450916 0x148c1ed83e310ae))) (q (q (w 0x7c00e84b1004e 0x2401980390276 0x79c002800b027a 0x4f423e80090066) (w 0x26005801f000a 0x6a4007c2010c2d 0x29bc27189270a3e 0x29d40d440138066)) (q (w 0x4a00ac471095a 0x4e1fb801510da 0x12240d480d50c2d 0x20c415b40158066) (w 0x1064238850f0e6e 0x4c1ed83df002a 0x29bc02f82b68027 0x275a00ac47b0832)))) (q (q (q (w 0x2c00f84e307b6 0xac0174017800a 0x122c00d873306b2 0x4c2328017002a) (w 0x7c006801d0012 0x1c3200ac0050016 0xaf4535831b01b2 0x122c00d87330282)) (q (w 0x24044ac84b2802f 0x22c02a84350b5a 0xd641748403057a 0x36405482828033) (w 0x8e453587188037 0xf1c01280a68043 0x6c01d835306b2 0x8e401084e501b2))) (q (q (w 0x4c17480170916 0x245368003003a 0x542918027001a 0x86002800b003e) (w 0x6c00088db0635 0x64174824b01b2 0x2453680130042 0x2c00e8523001a)) (q (w 0x6002801f004e 0x20e41fb83370095 0x8c01d8555078e 0xd2c23a401b85d2) (w 0x5c24583f7014e 0x54010801905d2 0x340048a6d0026 0x2c00e85230006))))) (q (q (q (q (w 0x5e002801f004e 0x661eb8a6b0ce5 0x5c28f834b0051 0x641f1820907ee) (w 0x122c000801b019a 0x245368013002a 0x9c00180050a46 0x74258800d006a)) (q (w 0x122000c00b003e 0x1c27283f7001e 0x1cbc3b4801f09ca 0x1400580350002) (w 0x22b40fd8712800f 0x47411482410df6 0x2dc0d0861700ae 0x1114018876d091e))) (q (q (w 0xf8c42b83f50912 0xe400e84b10a46 0x44245876b0ed2 0x7c397800d000e) (w 0xd400080050016 0x1c008847d03ce 0x34000872f0ed2 0x14005801f006a)) (q (w 0x1d2439381e68003 0x2040018159000a 0x29bc27187d70002 0x1c9c3a4815907ee) (w 0x1400080810006 0x42478080800f 0x1c3c0d088ac8013 0x5c427281fb0376)))) (q (q (w 0x15c30b84f90452 0xc429186f70012 0x1d3442b844507ea 0x7425880070912) (w 0x1d24393803902b2 0x43a580050102 0x73408e40098006 0x268c28081bb0482)) (q (w 0xc41f180090176 0x215c222803907ea 0x56400387490e4e 0x1400080810006) (w 0x51400080810916 0x4fe 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h24 h30 h32 h55 h59 h61 h79 h95 h108 h111 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1106479 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1325 82),Z2488,Z3832⟩,⟨Z400,(R u63 Z1568 63),Z2800,Z3956⟩,⟨Z716,Z1900,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4045⟩,⟨Z1032,(R u98 Z2151 98),Z3578,Z4148⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨Z522,(R u98 (R u65 Z1692 65) 98),(R Z2880 u55 55),(R Z3974 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1959,(R u63 Z3235 63),Z4063⟩,⟨(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3632,Z4167⟩⟩,⟨⟨(R u65 Z226 65),Z1430,Z2682,Z3905⟩,⟨Z608,Z1777,Z2958,Z3996⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 Z2042 112),Z3333,Z4102⟩,⟨(R u119 Z1174 119),(R (R Z2325 u111 111) u125 125),Z3724,(R u119 Z1174 119)⟩⟩,⟨⟨Z308,(R (R Z1497 u95 95) u125 125),(R u119 Z2739 119),Z3930⟩,⟨Z652,(R Z1850 u108 108),Z3001,Z4024⟩,⟨Z966,Z2091,Z3495,Z4120⟩,⟨Z1251,(R u112 Z2370 112),Z3789,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1341,Z2525,Z3839⟩,⟨(R u65 Z441 65),(R u63 Z1573 63),(R u127 (R u119 Z2834 119) 127),Z3960⟩,⟨Z739,(R u34 Z1916 34),(R (R Z3199 u30 30) u61 61),Z4049⟩,⟨Z1051,Z2171,Z3593,Z4153⟩⟩,⟨⟨(R u65 Z130 65),Z1394,(R u119 Z2621 119),Z3879⟩,⟨Z541,(R u98 Z1730 98),(R u119 Z2888 119),(R Z3978 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1983 u55 55),(R u63 Z3265 63),Z4081⟩,⟨(R u82 Z1115 82),Z2276,Z3670,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1446 u96 96),Z2693,Z3911⟩,⟨Z618,Z1789,(R Z2962 u123 123),Z4008⟩,⟨Z926,(R u112 Z2052 112),Z3341,Z4107⟩,⟨Z1214,Z2339,Z3738,Z1214⟩⟩,⟨⟨Z317,Z1533,Z2757,Z3939⟩,⟨Z664,Z1866,Z3016,Z4029⟩,⟨(R u82 Z997 82),Z2102,Z3524,Z4126⟩,⟨Z1268,(R u63 Z2396 63),Z3800,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1364 u59 59),(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨(R u65 Z449 65),(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),(R u127 (R u119 Z2843 119) 127),(R Z3964 u79 79)⟩,⟨(R Z749 u16 16),(R u98 Z1936 98),Z3221,Z4054⟩,⟨Z1059,(R Z2191 u59 59),Z3613,Z4158⟩⟩,⟨⟨Z186,(R u32 Z1401 32),(R u119 Z2633 119),Z3883⟩,⟨Z554,(R u98 Z1737 98),Z2912,Z3982⟩,⟨(R u82 Z901 82),(R u119 Z1990 119),(R u63 (R u32 Z3271 32) 63),Z4090⟩,⟨Z1129,(R Z2297 u61 61),Z3684,Z1129⟩⟩,⟨⟨Z244,(R (R Z1471 u30 30) u61 61),(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨Z627,Z1796,Z2971,Z4014⟩,⟨Z938,Z2060,Z3462,Z4111⟩,⟨(R Z1230 u96 96),(R u112 Z2358 112),Z3753,(R Z1230 u96 96)⟩⟩,⟨⟨Z330,Z1545,Z2781,Z3944⟩,⟨(R Z668 u79 79),Z1880,(R Z3093 u59 59),Z4033⟩,⟨(R u82 Z1007 82),Z2111,Z3540,Z4130⟩,⟨Z1280,(R u63 Z2402 63),Z3806,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1370,(R u98 (R u82 Z2586 82) 98),Z3864⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2850 119) 127),(R Z3969 u79 79)⟩,⟨(R u112 Z818 112),(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z4059⟩,⟨Z1070,Z2211,Z3617,Z4162⟩⟩,⟨⟨(R u1 Z205 1),Z1423,Z2656,(R Z3897 u79 79)⟩,⟨Z568,Z1746,(R (R Z2938 u59 59) u61 61),Z3992⟩,⟨(R u82 Z909 82),Z2021,Z3325,Z4095⟩,⟨(R u119 Z1159 119),(R Z2302 u61 61),Z3703,(R u119 Z1159 119)⟩⟩,⟨⟨Z281,Z1481,(R u119 Z2729 119),Z3923⟩,⟨Z634,(R u98 Z1828 98),Z2994,Z4020⟩,⟨Z960,Z2076,Z3467,Z4116⟩,⟨Z1236,Z2365,Z3774,Z1236⟩⟩,⟨⟨Z353,(R u63 (R u32 Z1557 32) 63),Z2788,Z3950⟩,⟨Z700,Z1893,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4039⟩,⟨(R u82 Z1012 82),Z2117,Z3572,Z4143⟩,⟨(R u18 Z1290 18),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3827,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1329 82),Z2499,Z3833⟩,⟨Z402,(R u63 Z1569 63),Z2802,Z3957⟩,⟨Z717,Z1901,(R (R Z3123 u108 108) u128 128),Z4046⟩,⟨Z1037,(R u98 Z2160 98),Z3579,Z4150⟩⟩,⟨⟨(R u65 Z126 65),(R Z1391 u123 123),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨Z524,(R u98 (R u65 Z1694 65) 98),(R (R Z2881 u24 24) u55 55),(R Z3975 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1973,(R u63 Z3236 63),Z4064⟩,⟨(R u82 Z1107 82),Z2227,Z3635,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1436,Z2683,Z3906⟩,⟨(R Z615 u108 108),Z1778,(R (R Z2959 u123 123) u125 125),Z3998⟩,⟨Z917,(R u112 Z2045 112),Z3335,Z4103⟩,⟨(R Z1176 u95 95),(R (R Z2326 u111 111) u125 125),Z3733,(R Z1176 u95 95)⟩⟩,⟨⟨Z309,(R Z1498 u125 125),(R Z2751 u125 125),Z3935⟩,⟨Z653,Z1852,Z3003,Z4026⟩,⟨Z967,Z2093,Z3496,Z4121⟩,⟨Z1259,(R u112 Z2371 112),Z3791,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1349,Z2537,Z3840⟩,⟨(R u65 Z443 65),(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),(R u127 (R u119 Z2837 119) 127),(R Z3961 u79 79)⟩,⟨(R Z745 u16 16),(R u34 Z1917 34),(R (R Z3200 u30 30) u61 61),Z4051⟩,⟨Z1052,Z2172,Z3594,Z4154⟩⟩,⟨⟨Z158,(R u32 Z1395 32),Z2623,Z3880⟩,⟨Z546,(R u98 Z1732 98),(R u119 Z2891 119),(R Z3979 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1984 u55 55),(R u63 Z3266 63),Z4082⟩,⟨(R u82 Z1120 82),Z2281,Z3680,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1447,Z2695,Z3913⟩,⟨Z621,Z1790,(R (R Z2964 u123 123) u125 125),Z4009⟩,⟨Z934,(R u112 Z2054 112),Z3399,Z4108⟩,⟨Z1215,(R Z2355 u48 48),Z3739,Z1215⟩⟩,⟨⟨Z318,Z1534,Z2763,(R Z3940 u79 79)⟩,⟨(R Z665 u79 79),Z1867,Z3017,Z4030⟩,⟨(R u82 Z998 82),Z2103,Z3536,Z4127⟩,⟨Z1273,(R u63 Z2398 63),Z3801,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1366 u59 59),(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨(R u65 Z450 65),(R u32 (R (R Z1631 u16 16) u24 24) 32),(R u127 (R u119 Z2846 119) 127),(R Z3965 u79 79)⟩,⟨Z750,(R u98 Z1942 98),Z3222,Z4055⟩,⟨Z1063,(R Z2193 u59 59),Z3614,Z4159⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1407 32),(R Z2644 u123 123),Z3884⟩,⟨Z558,(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z3984⟩,⟨(R u82 Z903 82),(R u119 Z1996 119),(R u63 (R u32 Z3273 32) 63),Z4092⟩,⟨(R (R Z1151 u24 24) u55 55),Z2298,Z3686,(R (R Z1151 u24 24) u55 55)⟩⟩,⟨⟨Z249,(R Z1473 u61 61),(R (R Z2722 u55 55) u61 61),Z3917⟩,⟨Z628,Z1799,Z2977,Z4016⟩,⟨Z948,Z2064,Z3463,Z4112⟩,⟨(R Z1232 u96 96),(R u112 Z2359 112),Z3756,(R Z1232 u96 96)⟩⟩,⟨⟨Z332,Z1546,Z2782,Z3945⟩,⟨(R Z670 u79 79),Z1886,(R Z3094 u59 59),Z4034⟩,⟨(R u82 Z1009 82),Z2112,Z3542,Z4131⟩,⟨Z1282,(R Z2404 u48 48),Z3809,Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1375,(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨Z512,(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2852 119) 127),(R Z3970 u79 79)⟩,⟨(R u112 Z821 112),(R u98 Z1949 98),(R (R Z3226 u125 125) u128 128),Z4060⟩,⟨Z1072,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3618,Z4163⟩⟩,⟨⟨(R u1 Z206 1),Z1424,Z2673,Z3900⟩,⟨Z585,Z1751,Z2946,Z3993⟩,⟨(R u82 Z910 82),(R Z2033 u48 48),Z3327,Z4096⟩,⟨(R u119 Z1162 119),Z2307,Z3716,(R u119 Z1162 119)⟩⟩,⟨⟨(R Z295 u66 66),Z1490,(R u119 Z2730 119),Z3924⟩,⟨Z637,(R u98 Z1837 98),Z2995,Z4021⟩,⟨Z961,Z2077,Z3488,Z4117⟩,⟨Z1239,(R u112 Z2367 112),Z3784,Z1239⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R u63 (R u32 Z1560 32) 63),Z2793,Z3951⟩,⟨Z701,Z1894,(R (R Z3119 u123 123) u128 128),Z4040⟩,⟨Z1021,(R u34 Z2131 34),Z3574,Z4144⟩,⟨(R u82 Z1316 82),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3828,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1332 82),Z2512,Z3835⟩,⟨(R u1 Z423 1),(R u63 Z1571 63),Z2804,Z3958⟩,⟨Z722,Z1903,Z3177,Z4047⟩,⟨Z1038,(R u98 Z2163 98),Z3589,Z4151⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3876⟩,⟨Z529,(R u98 (R u65 Z1695 65) 98),(R (R Z2883 u24 24) u55 55),(R Z3976 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u55 55),(R u63 Z3246 63),Z4079⟩,⟨(R u82 Z1109 82),Z2233,Z3639,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1440,Z2690,Z3907⟩,⟨(R Z616 u108 108),Z1780,(R (R Z2960 u123 123) u125 125),Z4006⟩,⟨Z922,(R u112 Z2046 112),Z3337,Z4104⟩,⟨Z1211,(R (R Z2328 u111 111) u125 125),Z3735,Z1211⟩⟩,⟨⟨Z310,(R (R Z1499 u95 95) u125 125),Z2753,Z3936⟩,⟨Z654,Z1854,Z3004,Z4027⟩,⟨Z970,Z2094,Z3500,Z4122⟩,⟨Z1262,Z2380,Z3792,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1355,Z2538,Z3841⟩,⟨(R u65 Z446 65),(R u32 (R (R Z1628 u24 24) u30 30) 32),(R u127 (R u119 Z2840 119) 127),(R Z3962 u79 79)⟩,⟨(R Z747 u16 16),(R u34 Z1922 34),(R (R Z3201 u30 30) u61 61),Z4052⟩,⟨Z1057,Z2175,Z3595,Z4156⟩⟩,⟨⟨Z175,(R u32 Z1399 32),Z2630,Z3881⟩,⟨Z547,(R u98 Z1735 98),Z2897,(R Z3980 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1985,(R u63 (R u32 Z3268 32) 63),Z4083⟩,⟨(R u82 Z1121 82),Z2291,Z3682,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1469 u30 30) u61 61),Z2696,Z3914⟩,⟨Z622,Z1792,Z2965,Z4010⟩,⟨Z935,(R u112 Z2055 112),Z3458,Z4109⟩,⟨Z1224,(R u112 Z2356 112),Z3741,Z1224⟩⟩,⟨⟨Z320,Z1535,Z2767,Z3942⟩,⟨(R Z666 u79 79),Z1872,Z3071,Z4031⟩,⟨(R u82 Z999 82),Z2106,Z3538,Z4128⟩,⟨Z1274,(R u63 Z2399 63),Z3803,Z1274⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1367 u59 59),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨(R u65 Z452 65),(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),(R u127 (R u119 Z2847 119) 127),(R Z3967 u79 79)⟩,⟨Z814,(R u98 Z1943 98),Z3223,Z4057⟩,⟨Z1064,(R Z2195 u59 59),Z3615,Z4160⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1412 32),Z2647,Z3885⟩,⟨(R Z559 u79 79),(R u98 Z1742 98),(R (R Z2934 u59 59) u61 61),Z3985⟩,⟨(R u82 Z906 82),(R Z2006 u111 111),Z3317,Z4093⟩,⟨(R (R Z1153 u24 24) u55 55),(R Z2299 u61 61),Z3688,(R (R Z1153 u24 24) u55 55)⟩⟩,⟨⟨Z261,Z1478,(R (R Z2726 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨Z630,(R u34 Z1811 34),Z2978,Z4017⟩,⟨Z951,Z2065,Z3464,Z4113⟩,⟨(R Z1233 u96 96),Z2361,Z3763,(R Z1233 u96 96)⟩⟩,⟨⟨Z342,(R Z1547 u96 96),Z2783,Z3948⟩,⟨Z671,Z1887,(R Z3096 u59 59),Z4037⟩,⟨(R u82 Z1010 82),Z2114,Z3543,Z4132⟩,⟨Z1285,(R u112 Z2476 112),Z3823,Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1381,Z2594,Z3868⟩,⟨Z518,(R u34 (R u1 Z1669 1) 34),(R u119 Z2855 119),(R Z3971 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),Z1955,(R (R Z3227 u125 125) u128 128),Z4061⟩,⟨Z1075,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3619,Z4164⟩⟩,⟨⟨(R u65 Z221 65),Z1428,Z2678,Z3901⟩,⟨Z596,Z1763,Z2947,Z3994⟩,⟨(R u82 Z912 82),(R Z2037 u48 48),Z3328,Z4098⟩,⟨(R u119 Z1168 119),Z2309,Z3719,(R u119 Z1168 119)⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1495 u95 95) u125 125),Z2732,Z3928⟩,⟨Z650,(R u98 Z1838 98),Z2997,Z4022⟩,⟨Z963,Z2083,Z3489,Z4118⟩,⟨Z1247,(R u112 Z2368 112),Z3786,Z1247⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R u63 (R u32 Z1562 32) 63),Z2794,Z3954⟩,⟨Z707,Z1898,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4043⟩,⟨Z1023,(R u34 Z2134 34),Z3575,Z4145⟩,⟨(R u82 Z1319 82),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3829,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1334 82),Z2513,Z3837⟩,⟨(R u65 Z437 65),(R u63 Z1572 63),Z2805,Z3959⟩,⟨Z737,(R u34 Z1906 34),(R Z3198 u61 61),Z4048⟩,⟨Z1044,Z2170,Z3591,Z4152⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3877⟩,⟨Z531,(R u34 (R Z1729 u2 2) 34),(R (R Z2884 u24 24) u55 55),(R Z3977 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1982 u55 55),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4080⟩,⟨(R u82 Z1113 82),Z2239,Z3641,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1441 u96 96),Z2691,Z3908⟩,⟨(R Z617 u108 108),Z1781,(R (R Z2961 u123 123) u125 125),Z4007⟩,⟨Z924,(R u112 Z2051 112),Z3339,Z4106⟩,⟨Z1212,Z2329,Z3737,Z1212⟩⟩,⟨⟨Z314,Z1532,Z2755,Z3938⟩,⟨Z663,Z1860,Z3015,Z4028⟩,⟨(R u18 Z974 18),Z2096,Z3517,Z4123⟩,⟨Z1265,(R u63 Z2394 63),Z3799,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1363 u59 59),Z2539,Z3854⟩,⟨(R u65 Z447 65),(R u32 (R (R Z1629 u16 16) u30 30) 32),(R u127 (R u119 Z2841 119) 127),(R Z3963 u79 79)⟩,⟨(R Z748 u16 16),(R u98 Z1932 98),Z3220,Z4053⟩,⟨Z1058,Z2181,Z3596,Z4157⟩⟩,⟨⟨Z185,(R u32 Z1400 32),(R u119 Z2632 119),Z3882⟩,⟨Z548,(R u98 Z1736 98),(R Z2911 u128 128),Z3981⟩,⟨(R u18 (R Z900 u2 2) 18),(R u119 Z1987 119),(R u63 Z3269 63),Z4084⟩,⟨Z1126,Z2294,Z3683,Z1126⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1470 u30 30) u61 61),Z2700,Z3915⟩,⟨Z625,Z1795,Z2966,Z4012⟩,⟨Z937,(R u112 Z2057 112),Z3460,Z4110⟩,⟨Z1227,(R u112 Z2357 112),Z3745,Z1227⟩⟩,⟨⟨Z329,Z1536,Z2768,Z3943⟩,⟨(R Z667 u79 79),Z1874,(R Z3092 u59 59),Z4032⟩,⟨(R u82 Z1000 82),Z2109,Z3539,Z4129⟩,⟨Z1277,(R u63 Z2401 63),Z3805,Z1277⟩⟩⟩,⟨⟨⟨Z88,Z1369,(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2849 119) 127),(R Z3968 u79 79)⟩,⟨(R u112 Z816 112),(R u98 Z1944 98),(R (R Z3224 u125 125) u128 128),Z4058⟩,⟨Z1069,(R Z2196 u59 59),Z3616,Z4161⟩⟩,⟨⟨Z194,(R u32 Z1413 32),Z2652,Z3886⟩,⟨(R Z560 u79 79),(R u98 (R Z1745 u66 66) 98),(R (R Z2935 u59 59) u61 61),Z3986⟩,⟨(R u82 Z907 82),Z2011,Z3318,Z4094⟩,⟨(R (R Z1154 u24 24) u55 55),(R Z2300 u61 61),Z3691,(R (R Z1154 u24 24) u55 55)⟩⟩,⟨⟨Z276,Z1479,(R u119 Z2727 119),Z3922⟩,⟨Z631,(R u98 Z1826 98),Z2992,Z4018⟩,⟨Z952,Z2070,Z3465,Z4114⟩,⟨Z1235,Z2363,Z3773,Z1235⟩⟩,⟨⟨(R Z347 u79 79),(R Z1552 u96 96),Z2787,Z3949⟩,⟨(R (R Z694 u16 16) u30 30),Z1892,Z3112,Z4038⟩,⟨(R u82 Z1011 82),Z2115,Z3553,Z4142⟩,⟨Z1286,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3826,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1389 u95 95) u123 123),Z2598,Z3873⟩,⟨Z519,(R u98 (R u65 Z1689 65) 98),Z2859,(R Z3973 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,(R Z3229 u128 128),Z4062⟩,⟨(R u18 Z1083 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3620,Z4166⟩⟩,⟨⟨(R u65 Z225 65),Z1429,Z2681,Z3902⟩,⟨Z597,Z1764,Z2948,Z3995⟩,⟨(R u82 Z914 82),(R u112 Z2039 112),Z3331,Z4100⟩,⟨(R u119 Z1171 119),(R (R Z2323 u111 111) u125 125),Z3722,(R u119 Z1171 119)⟩⟩,⟨⟨Z300,(R (R Z1496 u95 95) u125 125),Z2733,Z3929⟩,⟨Z651,(R u98 Z1841 98),Z2998,Z4023⟩,⟨Z964,Z2086,Z3493,Z4119⟩,⟨Z1248,(R u112 Z2369 112),Z3787,Z1248⟩⟩,⟨⟨Z388,(R u63 (R u32 Z1563 32) 63),Z2799,Z3955⟩,⟨Z713,Z1899,(R (R Z3121 u108 108) u123 123),Z4044⟩,⟨Z1025,(R u98 Z2148 98),Z3577,Z4146⟩,⟨(R u82 Z1323 82),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3830,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
