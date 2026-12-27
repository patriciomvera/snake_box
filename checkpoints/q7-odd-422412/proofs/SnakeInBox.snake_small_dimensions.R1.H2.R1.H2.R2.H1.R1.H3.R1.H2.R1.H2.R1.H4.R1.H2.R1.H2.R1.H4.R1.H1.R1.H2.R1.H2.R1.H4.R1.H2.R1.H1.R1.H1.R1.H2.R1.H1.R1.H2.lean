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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 12215148598) (lf 548871) (lf 548871)) (lf 129205167038635) (lf 14027448521) (lf 9298262528114529304756)) (node (node (lf 9731956875) (lf 131953878499386) (lf 9731956875) (lf 9731956875)) (lf 11363716797751741530132) (lf 66526426767385) (lf 3227941)) (node (node (lf 10330573028832560988180) (lf 131956831289446) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 103916399665309) (lf 1941733) (lf 3277139)) (node (lf 1368227) (lf 14027399367) (lf 139104127639757) (lf 3539325))) (node (node (node (lf 2617368583) (lf 15436374118) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 120410953392339) (lf 68727329366109)) (node (node (lf 1812127763) (lf 15704342595) (lf 1812127763) (lf 1812127763)) (lf 11437260579666835849238) (lf 120960977551514) (lf 3440943)) (node (lf 10537361547) (lf 175930450886712) (lf 15503777959) (lf 3514795)) (node (lf 1368103) (lf 129207314784459) (lf 1892527) (lf 113259361976336))) (node (node (node (lf 756688309946753158) (lf 119858445107246) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030849709) (lf 7852466261) (lf 210015311609918)) (node (node (lf 46732801155093) (lf 133054732320846) (lf 46732801155093) (lf 46732801155093)) (lf 66524279136281) (lf 16980353237) (lf 3359035)) (node (lf 1279072873654468628) (lf 1646787) (lf 136905372803273) (lf 3506539)) (node (lf 6715398561535624495238) (lf 7315496973) (lf 1666395641519816754) (lf 13087473688))) (node (node (node (lf 13624369291) (lf 15369420854) (lf 13624369291) (lf 13624369291)) (lf 92487031301390908245950482) (lf 52232641372183) (lf 3449251)) (node (node (lf 100615582834823) (lf 131956025983066) (lf 100615582834823) (lf 100615582834823)) (lf 1116994424494424216) (lf 1859683) (lf 3227973)) (node (lf 87971266216078) (lf 127007486189767) (lf 15772246187) (lf 3506547)) (node (lf 12416524425) (lf 114912858300615) (lf 68727329415221) (lf 10469531676)))) (node (node (node (node (lf 1138823) (lf 1335363) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 14027432081) (lf 66528306077753)) (node (node (lf 11745222795) (lf 13825065027) (lf 11745222795) (lf 11745222795)) (lf 12685090997) (lf 12765570287955625001034) (lf 3260711)) (node (node (lf 720660063086346376) (lf 131957099724906) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021021) (lf 57731273252903) (lf 3424599)) (node (lf 434217) (lf 1044949476249747592) (lf 139104127393965) (lf 3441023))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488486540) (lf 120410819158163) (lf 1711438235534458972)) (node (node (lf 10134659219) (lf 16241942642) (lf 10134659219) (lf 10134659219)) (lf 101717107859607) (lf 51133398294557) (lf 3162419)) (node (lf 120407060603027) (lf 21475885112) (lf 62129454243913) (lf 3359079)) (node (lf 30239724199943) (lf 129207314768011) (lf 62129722695761) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 128654538260526) (lf 1138699) (lf 1138699)) (lf 1080961229026328720) (lf 16443416787) (lf 8658034801)) (node (node (lf 954862087519248530) (lf 14362124374) (lf 954862087519248530) (lf 954862087519248530)) (lf 8120639513) (lf 16980353181) (lf 3506491)) (node (lf 121506840682651) (lf 1876169) (lf 8855486620552901755048) (lf 3285391)) (node (lf 3825541159) (lf 15906480331) (lf 134706483585203) (lf 15369175064))) (node (node (node (lf 24740957888523) (lf 133053121708086) (lf 24740957888523) (lf 24740957888523)) (lf 133603213615283) (lf 12617996333166656798742) (lf 3383707)) (node (node (lf 14429642899) (lf 15435874405) (lf 14429642899) (lf 14429642899)) (lf 1414164371814629402) (lf 106994141370980030466244642) (lf 3211591)) (node (lf 10335993998) (lf 127007083520135) (lf 68727060930667) (lf 3252619)) (node (lf 1400875) (lf 114912858267791) (lf 112434676543674628493180980) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 14362001443) (lf 1204363) (lf 1204363)) (lf 8633913991695749628042) (lf 8855378520966094717072) (lf 13872528070709319761976)) (node (node (lf 13892968591) (lf 14630469699) (lf 13892968591) (lf 13892968591)) (lf 16443220149) (lf 12765570287405265141786) (lf 3457321)) (node (node (lf 828750302635262088) (lf 133057014022256) (lf 828750302635262088) (lf 828750302635262088)) (lf 1135011022027194524) (lf 1612345298024710182) (lf 3359067)) (node (lf 1482915) (lf 58829979639883) (lf 1974507) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 1360121175480811534) (lf 133605361344659) (lf 139104597410012)) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (lf 101167352135830) (lf 68725718556701) (lf 3391797)) (node (lf 12550627467) (lf 680003) (lf 66528037642313) (lf 3506535)) (node (lf 88858040197222780681601030) (lf 8634058123378647646346) (lf 1657395039200673872) (lf 136349106503696))) (node (node (node (lf 5033517067) (lf 138550143057966) (lf 5033517067) (lf 5033517067)) (lf 63225610018867) (lf 1098999269653364884) (lf 3187075)) (node (node (lf 30238247673863) (lf 131955757547606) (lf 30238247673863) (lf 30238247673863)) (lf 136901614297257) (lf 6376054863) (lf 3408193)) (node (lf 121508719730837) (lf 1026937276964864194) (lf 1630362445917470794) (lf 3457393)) (node (lf 7046766601) (lf 1695823) (lf 134156727763122) (lf 133051108442136))) (node (node (node (lf 1171471) (lf 13087752250) (lf 1171471) (lf 1171471)) (lf 133603213598867) (lf 118211594469526) (lf 3522833)) (node (node (lf 14429905047) (lf 16107044965) (lf 14429905047) (lf 14429905047)) (lf 103916399648923) (lf 8929278099347788546210) (lf 3440973)) (node (lf 1319057) (lf 8486466157489772093634) (lf 68726792478765) (lf 3449251)) (node (lf 58827831894059) (lf 13893165199) (lf 136905641320629) (lf 128653330300956)))) (node (node (node (node (lf 1597587) (lf 1876003) (lf 1597587) (lf 1597587)) (lf 1351139264859291660) (lf 50033618214931) (lf 16712106168)) (node (node (lf 1225023080250851340) (lf 1597541) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 31339772796967) (lf 120410684874907) (lf 3309867)) (node (node (lf 32437539397643) (lf 138554706460786) (lf 32437539397643) (lf 32437539397643)) (lf 4228341815) (lf 15638257831) (lf 3490139)) (node (lf 1482925) (lf 99739700883462732043010058) (lf 1925351) (lf 100065222246416))) (node (node (node (lf 22541666230281) (lf 11677491246) (lf 22541666230281) (lf 22541666230281)) (lf 11745452175) (lf 8929206032956583854226) (lf 1139544861982818492)) (node (node (lf 14161436819) (lf 15369617486) (lf 14161436819) (lf 14161436819)) (lf 3825655861) (lf 16980353243) (lf 3424567)) (node (lf 120409073868939) (lf 1728707) (lf 136905372803303) (lf 3359083)) (node (lf 127005875314855) (lf 7315497035) (lf 132506789224625) (lf 95667712540696))) (node (node (node (lf 10403045515) (lf 113261912113206) (lf 10403045515) (lf 10403045515)) (lf 63225878470707) (lf 52232775721031) (lf 3293443)) (node (node (lf 100615582834835) (lf 14630559834) (lf 100615582834835) (lf 100615582834835)) (lf 833265998702641304) (lf 1802400) (lf 3522881)) (node (lf 10805797015) (lf 47834057990151) (lf 15906726115) (lf 3359091)) (node (lf 11342766217) (lf 12322785372643846045710) (lf 68727597867123) (lf 10940022812))) (node (node (node (lf 43431850270727) (lf 12483076154) (lf 43431850270727) (lf 43431850270727)) (lf 8929061901273685835922) (lf 48934106603545) (lf 3391773)) (node (node (lf 48929945346069) (lf 16644874360) (lf 48929945346069) (lf 48929945346069)) (lf 103366643826858) (lf 893029) (lf 3457359)) (node (lf 319523) (lf 1646665) (lf 62129722466349) (lf 3391869)) (node (lf 90068884532266470469812234) (lf 62127843434513) (lf 139104933028021) (lf 138548935098396))))) (node (node (node (node (node (lf 548875) (lf 12482723875) (lf 548875) (lf 548875)) (lf 129204227498123) (lf 16174948559) (lf 9298276040562678857908)) (node (node (lf 9731956871) (lf 133053390143546) (lf 9731956871) (lf 9731956871)) (lf 12416622771) (lf 1794139) (lf 3309861)) (node (node (lf 10330573028832560988168) (lf 133056342933606) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 139100906021045) (lf 2007269) (lf 3391829)) (node (lf 1400995) (lf 15638012103) (lf 139104127639725) (lf 3359103))) (node (node (node (lf 2617434119) (lf 15704342563) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 133605092925651) (lf 14020102025498824900700)) (node (node (lf 3422740499) (lf 15705071722) (lf 3422740499) (lf 3422740499)) (lf 11437260579116744491030) (lf 120410617757850) (lf 3457327)) (node (lf 12550643867) (lf 175930450886712) (lf 1044962122311188646) (lf 3162467)) (node (lf 30239724216359) (lf 120410282221707) (lf 1695919) (lf 117657408552976))) (node (node (node (lf 900803498022609030) (lf 11677769774) (lf 900803498022609030) (lf 900803498022609030)) (lf 97318524493969) (lf 7852499029) (lf 8658067577)) (node (node (lf 810733705035423890) (lf 136353267253326) (lf 810733705035423890) (lf 810733705035423890)) (lf 3825639449) (lf 14832803997) (lf 3391803)) (node (lf 1279072873654468620) (lf 1745091) (lf 136905372803241) (lf 3539307)) (node (lf 8486285992611741450374) (lf 100344827939109294114947084) (lf 1666395641519685682) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 126456051843126) (lf 13624500363) (lf 13624500363)) (lf 102816619602099) (lf 12617996333166656897094) (lf 3482023)) (node (node (lf 118207768879239) (lf 133055537627226) (lf 118207768879239) (lf 118207768879239)) (lf 1531963) (lf 63229100089443) (lf 3260741)) (node (lf 10738679958) (lf 113812943986823) (lf 129207851638955) (lf 3539315)) (node (lf 15637881001) (lf 14027448523) (lf 68727597867093) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 1597603) (lf 1204359) (lf 1204359)) (lf 6862972516324592599178) (lf 16174948553) (lf 13872528070710125199448)) (node (node (lf 13892706443) (lf 13826023502) (lf 13892706443) (lf 13892706443)) (lf 12416622741) (lf 12765570287955625000986) (lf 3309863)) (node (node (lf 828750302635278484) (lf 133056611369066) (lf 828750302635278484) (lf 828750302635278484)) (lf 851282596235411612) (lf 1612345848116297798) (lf 3473751)) (node (lf 10773348927599370633250) (lf 1663051) (lf 9298240007368016167116) (lf 3473791))) (node (node (node (lf 11208351879) (lf 16241680498) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 133605361377491) (lf 139104664527069)) (node (node (lf 10403094675) (lf 16643981379) (lf 10403094675) (lf 10403094675)) (lf 100617327796375) (lf 68725718605901) (lf 3195187)) (node (lf 102814874558603) (lf 1597507) (lf 62129454243881) (lf 3408231)) (node (lf 56628540203047) (lf 8634058124478226456770) (lf 13577380161132188991568) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 1080961229026295952) (lf 16443482325) (lf 1056889)) (node (node (lf 1237015) (lf 15369683030) (lf 1237015) (lf 1237015)) (lf 101717107974297) (lf 9298154428528259072156) (lf 3522875)) (node (lf 121506572230805) (lf 1745101) (lf 1925227) (lf 3375473)) (node (lf 2751782921) (lf 14832771277) (lf 133605898215603) (lf 126454038577176))) (node (node (node (lf 24740957921293) (lf 136351656640566) (lf 24740957921293) (lf 24740957921293)) (lf 102816619585683) (lf 12617996332616565440534) (lf 3227913)) (node (node (lf 118209782145171) (lf 15436914790) (lf 118209782145171) (lf 118209782145171)) (lf 1414164371814563866) (lf 133606435250403) (lf 3342663)) (node (lf 10805813401) (lf 127008023109831) (lf 62129722712141) (lf 3375481)) (node (lf 32438747504683) (lf 13893198023) (lf 112434676557187076642734132) (lf 10469810204)))) (node (node (node (node (lf 1335435) (lf 14362632278) (lf 1335435) (lf 1335435)) (lf 1417261) (lf 1728595) (lf 136905641238713)) (node (node (lf 7600842263877932630150) (lf 14631329882) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16443154581) (lf 121510733439179) (lf 3162411)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 516155) (lf 15638257891) (lf 3391835)) (node (lf 1417385) (lf 50033081278475) (lf 1974503) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 1360121175480778766) (lf 8929206034056162730178) (lf 139104597409980)) (node (node (lf 14161207443) (lf 117661569302606) (lf 14161207443) (lf 14161207443)) (lf 101167352037526) (lf 68725718491165) (lf 3424565)) (node (lf 14698111115) (lf 811075) (lf 66528037642281) (lf 3539303)) (node (lf 88859811120682653817520134) (lf 1679437) (lf 16175177937) (lf 138548129792016))) (node (node (node (lf 9597722763) (lf 102266795671606) (lf 9597722763) (lf 9597722763)) (lf 32439150206995) (lf 1761367) (lf 3195139)) (node (node (lf 47830433718279) (lf 133055269191766) (lf 47830433718279) (lf 47830433718279)) (lf 136901614297241) (lf 1576312102422495310) (lf 3440961)) (node (lf 121508719730829) (lf 1630279) (lf 1630362445917470762) (lf 3482023)) (node (lf 10920940896786378440712) (lf 52232104534031) (lf 1099011914909499570) (lf 136349643374616))) (node (node (node (lf 25839664226315) (lf 113262180548666) (lf 25839664226315) (lf 25839664226315)) (lf 6863008549520194945170) (lf 14430126230) (lf 3424537)) (node (node (lf 118209782145159) (lf 16108003440) (lf 118209782145159) (lf 118209782145159)) (lf 103916399583387) (lf 1876069) (lf 3359055)) (node (lf 10805813401) (lf 8486430125394151096454) (lf 59930564993069) (lf 3187075)) (node (lf 58827026554891) (lf 936862535504150670) (lf 139104664576213) (lf 131951865233436)))) (node (node (node (node (lf 873787397950750854) (lf 1335397) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879686315) (lf 63227757748243) (lf 16712007864)) (node (node (lf 1225023080250851336) (lf 1876163) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 34638441930775) (lf 120960977617098) (lf 3391789)) (node (node (lf 50029725442059) (lf 138555109113976) (lf 50029725442059) (lf 50029725442059)) (lf 4228341807) (lf 15504007367) (lf 3539291)) (node (lf 1876141) (lf 99740291233316286277107722) (lf 1925327) (lf 102264245534736))) (node (node (node (lf 40133852274697) (lf 13087653934) (lf 40133852274697) (lf 40133852274697)) (lf 11745419407) (lf 1744981) (lf 1056863)) (node (node (lf 15944596496403) (lf 126457662455886) (lf 15944596496403) (lf 15944596496403)) (lf 3825655849) (lf 14832853149) (lf 3473719)) (node (lf 8043618171440365453450) (lf 1859779) (lf 136904835915977) (lf 3391851)) (node (lf 100617059360903) (lf 6241787981) (lf 1085497268139327664) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 117659958689846) (lf 11476787339) (lf 11476787339)) (lf 63225610002451) (lf 52232775720983) (lf 3326211)) (node (node (lf 10268893319) (lf 15369715802) (lf 10268893319) (lf 10268893319)) (lf 1116994424628740264) (lf 14765654176) (lf 3547567)) (node (lf 10805797007) (lf 98530627489893313900199942) (lf 15906726091) (lf 3391859)) (node (lf 15637749927) (lf 12322848423588720623630) (lf 66528306159701) (lf 95667980976156))) (node (node (node (lf 43433863553039) (lf 15369453626) (lf 43433863553039) (lf 43433863553039)) (lf 3825639475) (lf 48934106505241) (lf 3522845)) (node (node (lf 48929945346057) (lf 16912449637) (lf 48929945346057) (lf 48929945346057)) (lf 103366643826842) (lf 958565) (lf 3490127)) (node (lf 352291) (lf 7047094345) (lf 110016382146554406048989228) (lf 3416479)) (node (lf 102816082665643) (lf 62127843418129) (lf 9298276040563618513108) (lf 11677319203))))) (node (node (node (node (node (lf 548883) (lf 12483584058) (lf 548883) (lf 548883)) (lf 102816082649227) (lf 14027448465) (lf 2039929)) (node (node (lf 96216999387271) (lf 136351925076026) (lf 96216999387271) (lf 96216999387271)) (lf 12685058227) (lf 52233044189267) (lf 3326245)) (node (node (lf 101715631349911) (lf 136354877866086) (lf 101715631349911) (lf 101715631349911)) (lf 103916399599773) (lf 1892455) (lf 3359063)) (node (lf 1466531) (lf 15638077641) (lf 139104396091597) (lf 3383707))) (node (node (node (lf 9597689991) (lf 15704809578) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 118211795902611) (lf 1711438235534524524)) (node (node (lf 3422773267) (lf 16107044931) (lf 3422773267) (lf 3422773267)) (lf 101717107957927) (lf 1810525) (lf 3506479)) (node (lf 14698127515) (lf 21475885118) (lf 1908841) (lf 3309923)) (node (lf 56628003282983) (lf 129207314800843) (lf 1080992568866095278) (lf 119856431841296))) (node (node (node (lf 900812294115631238) (lf 15369355310) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030833297) (lf 102762974726248130400632852) (lf 8658067569)) (node (node (lf 954848893111279762) (lf 138552290541646) (lf 954848893111279762) (lf 954848893111279762)) (lf 3825541145) (lf 16980353229) (lf 3440955)) (node (lf 1279072873654419468) (lf 1679561) (lf 136904835670185) (lf 3309933)) (node (lf 8486322021408760414342) (lf 14027432139) (lf 1666395090623021106) (lf 117657945423896))) (node (node (node (lf 7453250302387237781643) (lf 128655075131446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 100617462112403) (lf 12617996333166656897046) (lf 3514795)) (node (node (lf 118209782161559) (lf 136354072559706) (lf 118209782161559) (lf 118209782161559)) (lf 32439015923739) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 10738679950) (lf 127008023060679) (lf 1062978719843958954) (lf 3277173)) (node (lf 15637749897) (lf 114912858300559) (lf 68727597867061) (lf 113260167282716)))) (node (node (node (node (lf 1335431) (lf 13825064995) (lf 1335431) (lf 1335431)) (lf 8633913991695816810658) (lf 14027399313) (lf 13872528070710125199416)) (node (node (lf 11745222791) (lf 14362001475) (lf 11745222791) (lf 11745222791)) (lf 16443187381) (lf 12765570287955624935450) (lf 3326247)) (node (node (lf 828746454143238280) (lf 136355146301546) (lf 828746454143238280) (lf 828746454143238280)) (lf 1135011022429913244) (lf 1612345848116297766) (lf 3490135)) (node (lf 1384611) (lf 50033081294923) (lf 8855504637150434525356) (lf 3506559))) (node (node (node (lf 13355835527) (lf 16643981347) (lf 13355835527) (lf 13355835527)) (lf 25841409253391) (lf 120410953375891) (lf 139104664527037)) (node (node (lf 12013707411) (lf 16644595832) (lf 12013707411) (lf 12013707411)) (lf 828762948696850582) (lf 51133398229021) (lf 3277107)) (node (lf 12550627475) (lf 581699) (lf 66527500754985) (lf 3424615)) (node (lf 56628003266567) (lf 8043708269824413548682) (lf 1657395039200706664) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 133052584837166) (lf 2885804043) (lf 2885804043)) (lf 1466419) (lf 14832803989) (lf 1056881)) (node (node (lf 30238247673875) (lf 126458199326806) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297269) (lf 6376087639) (lf 3350935)) (node (lf 121508719730843) (lf 1876173) (lf 59930565173291) (lf 3408241)) (node (lf 7046766631) (lf 15906513101) (lf 134156727894226) (lf 128653061865496))) (node (node (node (lf 42333143965709) (lf 138550679928886) (lf 42333143965709) (lf 42333143965709)) (lf 133603213631667) (lf 118211661586583) (lf 3293455)) (node (node (lf 12282159239) (lf 15704342629) (lf 12282159239) (lf 12282159239)) (lf 11584834533905444192282) (lf 8634112179769926238370) (lf 3244363)) (node (lf 1319069) (lf 118211393151111) (lf 62129722712109) (lf 3408249)) (node (lf 58827026571307) (lf 113813078204559) (lf 139104933028083) (lf 15369207836)))) (node (node (node (node (lf 1597579) (lf 14630469667) (lf 1597579) (lf 1597579)) (lf 7315234859) (lf 50033618231379) (lf 16712106216)) (node (node (lf 44531361898509) (lf 827459) (lf 44531361898509) (lf 44531361898509)) (lf 9002857885867424759956) (lf 121510733439131) (lf 3195179)) (node (node (lf 32437539397651) (lf 138554572243056) (lf 32437539397651) (lf 32437539397651)) (lf 516151) (lf 128108608643271) (lf 3440987)) (node (lf 1482921) (lf 58829174300683) (lf 1974479) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 100067235512366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218744414351) (lf 8043744303020015894674) (lf 139104597278908)) (node (node (lf 12013756563) (lf 119860592590926) (lf 12013756563) (lf 12013756563)) (lf 100617260679318) (lf 14832853205) (lf 3359031)) (node (lf 14698373275) (lf 1630403) (lf 108807456308923179341512744) (lf 3309929)) (node (lf 100617059377319) (lf 5436448843) (lf 16175145169) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 12214362166) (lf 10403029131) (lf 10403029131)) (lf 63225878454323) (lf 52232775721043) (lf 3227907)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (lf 136901614280857) (lf 14832771233) (lf 3473729)) (node (lf 8117288054694580748428) (lf 47834058006599) (lf 1630362445917274154) (lf 3506545)) (node (lf 11879653543) (lf 52232104501263) (lf 133605831098546) (lf 138548666662936))) (node (node (node (lf 43431850270731) (lf 117660227125306) (lf 43431850270731) (lf 43431850270731)) (lf 8929043885775664726162) (lf 14430027926) (lf 3490073)) (node (node (lf 7896026202252887867526) (lf 16241279077) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 102816351084699) (lf 827491) (lf 3408207)) (node (lf 10805813393) (lf 8486466154191170060422) (lf 68727060930637) (lf 3219847)) (node (lf 90067113590792198824411146) (lf 1712209) (lf 139104664576181) (lf 133051376877596)))) (node (node (node (node (lf 1105927) (lf 1876131) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 63228026183699) (lf 136905574121656)) (node (node (lf 1225023080250834952) (lf 15435874371) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 11437260579666835947558) (lf 990912328639266970) (lf 3359023)) (node (lf 50031738724379) (lf 4228309039) (lf 15504007335) (lf 3244383)) (node (lf 1876149) (lf 120410416455883) (lf 1925295) (lf 9664225296))) (node (node (node (lf 9740205152083657170950) (lf 113261375242286) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 792729753094504590) (lf 6241820755) (lf 1056831)) (node (node (lf 29139004497941) (lf 128656685744206) (lf 29139004497941) (lf 29139004497941)) (lf 3825655833) (lf 139103053766869) (lf 3506487)) (node (lf 1286173) (lf 598083) (lf 136904835915945) (lf 3441003)) (node (lf 127005875364007) (lf 7315529805) (lf 1990771) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 119858981978166) (lf 13624270987) (lf 13624270987)) (lf 63225878437907) (lf 52232641470535) (lf 3350935)) (node (node (lf 12282175639) (lf 126458467762266) (lf 12282175639) (lf 12282175639)) (lf 1116994424628740248) (lf 1704096) (lf 3178821)) (node (lf 10805764239) (lf 98531217821732469624815622) (lf 15772442827) (lf 3424627)) (node (lf 12416589993) (lf 12322848423588720590862) (lf 66528306159669) (lf 100066027552796))) (node (node (node (lf 43433863536647) (lf 126456320278586) (lf 43433863536647) (lf 43433863536647)) (lf 3557187605) (lf 66526426882073) (lf 3178789)) (node (node (lf 48932092846089) (lf 16913309820) (lf 48932092846089) (lf 48932092846089)) (lf 103366643761306) (lf 1876195) (lf 3539279)) (node (lf 417827) (lf 7047159881) (lf 110016824881924623227781164) (lf 3441021)) (node (lf 96218878664843) (lf 62127843385361) (lf 9298276040563618513076) (lf 11678277678))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1597475) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167055019) (lf 16174948557) (lf 66528306077785)) (node (node (lf 11745239183) (lf 138550948364346) (lf 11745239183) (lf 11745239183)) (lf 16443154611) (lf 52232909840411) (lf 3211559)) (node (node (lf 101715631349897) (lf 138553901154406) (lf 101715631349897) (lf 101715631349897)) (lf 139100906021037) (lf 57731273482279) (lf 3408215)) (node (lf 1859747) (lf 14027399305) (lf 139104396091565) (lf 3408255))) (node (node (node (lf 11208302727) (lf 16107044899) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 133605361361107) (lf 1711438235534524508)) (node (node (lf 5570453523) (lf 16107724912) (lf 5570453523) (lf 5570453523)) (lf 101717107957911) (lf 68725718605909) (lf 3522863)) (node (lf 102814874558611) (lf 175930450886712) (lf 66528037642343) (lf 3342691)) (node (lf 56628540153895) (lf 120410416439435) (lf 1974385) (lf 15369109520))) (node (node (node (lf 900812294652559497) (lf 126455514972206) (lf 900812294652559497) (lf 900812294652559497)) (lf 797232803100295312) (lf 14832804051) (lf 1056893)) (node (node (lf 954862087250813074) (lf 119861129461846) (lf 954862087250813074) (lf 954862087250813074)) (lf 8120639529) (lf 14832738461) (lf 3473723)) (node (lf 103914654638235) (lf 1745097) (lf 9150666052579048063144) (lf 3342701)) (node (lf 1384489) (lf 14832738507) (lf 134706483716307) (lf 119856968712216))) (node (node (node (lf 15944059559947) (lf 131953610063926) (lf 15944059559947) (lf 15944059559947)) (lf 133602945179827) (lf 12617969311018801217558) (lf 3547567)) (node (node (lf 12282159251) (lf 138553095848026) (lf 12282159251) (lf 12282159251)) (lf 1414164371814629418) (lf 106994141352965631956762658) (lf 3342661)) (node (lf 10738647182) (lf 118210990497927) (lf 1941613) (lf 3309941)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 68727329169461) (lf 117658213859356)))) (node (node (node (node (lf 1597575) (lf 13825761358) (lf 1597575) (lf 1597575)) (lf 8633859947400709554314) (lf 16174948497) (lf 13872528070710125068344)) (node (node (lf 13892706439) (lf 14362894422) (lf 13892706439) (lf 13892706439)) (lf 12685058197) (lf 12765561280206010400794) (lf 3424553)) (node (node (lf 828750302635278472) (lf 138554169589866) (lf 828750302635278472) (lf 828750302635278472)) (lf 1135011022429847708) (lf 1612345848116068390) (lf 3539287)) (node (lf 1417379) (lf 58829979623499) (lf 9298226494919463764140) (lf 3539327))) (node (node (node (lf 11208417415) (lf 16644333688) (lf 11208417415) (lf 11208417415)) (lf 1360121175480811558) (lf 133605092909203) (lf 139104664395965)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 101167352135846) (lf 68725718605853) (lf 3309875)) (node (lf 14698111123) (lf 614467) (lf 57731273269289) (lf 3457383)) (node (lf 56628540137479) (lf 8634004080183119200394) (lf 1657395039200706640) (lf 133050571571216))) (node (node (node (lf 2885902347) (lf 136351119769646) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 16443416725) (lf 3162371)) (node (node (lf 47830433718291) (lf 128657222615126) (lf 47830433718291) (lf 47830433718291)) (lf 101717107875993) (lf 6376087631) (lf 3375425)) (node (lf 121508719763613) (lf 1876181) (lf 58830516477995) (lf 3441009)) (node (lf 7046897705) (lf 15906611405) (lf 134156727894194) (lf 131951596797976))) (node (node (node (lf 918820095555379338) (lf 12482797626) (lf 918820095555379338) (lf 918820095555379338)) (lf 133602945163411) (lf 14430126278) (lf 3457297)) (node (node (lf 14429642887) (lf 15705350250) (lf 14429642887) (lf 14429642887)) (lf 103916399648939) (lf 8929260084949279064226) (lf 3342667)) (node (lf 1319065) (lf 127008023044231) (lf 68726792478797) (lf 3424633)) (node (lf 32438747488267) (lf 13893197967) (lf 136905641320661) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 14631067738) (lf 1335443) (lf 1335443)) (lf 7315234829) (lf 63228026216531) (lf 136905574121656)) (node (node (lf 44531361882121) (lf 1876035) (lf 44531361882121) (lf 44531361882121)) (lf 1499191) (lf 121510733373595) (lf 3244331)) (node (node (lf 50029725442067) (lf 136355683172466) (lf 50029725442067) (lf 50029725442067)) (lf 516143) (lf 15638257863) (lf 3473755)) (node (lf 1876137) (lf 58829979607051) (lf 1974447) (lf 95667175669776))) (node (node (node (lf 13745036271623) (lf 102266258800686) (lf 13745036271623) (lf 13745036271623)) (lf 11745452199) (lf 8929188018558074372242) (lf 139104060407996)) (node (node (lf 14161240211) (lf 13825253454) (lf 14161240211) (lf 14161240211)) (lf 1515577) (lf 14832853197) (lf 3408183)) (node (lf 120409073868947) (lf 1663171) (lf 108807751488355205353373736) (lf 3342697)) (node (lf 100616656707719) (lf 6241755211) (lf 132507057856721) (lf 10939990040))) (node (node (node (lf 13624254603) (lf 13087719478) (lf 13624254603) (lf 13624254603)) (lf 32439284424723) (lf 48934106587159) (lf 3260675)) (node (node (lf 10268893331) (lf 138552827412566) (lf 10268893331) (lf 10268893331)) (lf 136901614182553) (lf 1802448) (lf 3506497)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 1630361895557480490) (lf 3539313)) (node (lf 12416524455) (lf 12322848423588720623686) (lf 2007157) (lf 10469269532))) (node (node (node (lf 25839664226311) (lf 119859250413626) (lf 25839664226311) (lf 25839664226311)) (lf 8929061900174174208146) (lf 118211594469526) (lf 3522841)) (node (node (lf 1253401) (lf 16242221170) (lf 1253401) (lf 1253401)) (lf 846779546229620890) (lf 860261) (lf 3440975)) (node (lf 1335331) (lf 8486466157489704943750) (lf 68727060930605) (lf 3375485)) (node (lf 90068884478223274941366282) (lf 62127843434569) (lf 139104933028053) (lf 136349911810076)))) (node (node (node (node (lf 1543626759) (lf 15435874339) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 102157552558725185994768402) (lf 2072701)) (node (node (lf 114908697059465) (lf 15436636262) (lf 114908697059465) (lf 114908697059465)) (lf 11437260579666835947542) (lf 120960977617050) (lf 3408175)) (node (lf 10537361555) (lf 21475344440) (lf 127008828350631) (lf 3318163)) (node (lf 1026919682631073954) (lf 113813212455051) (lf 1892559) (lf 13087408144))) (node (node (node (lf 110512261177481) (lf 117659421818926) (lf 110512261177481) (lf 110512261177481)) (lf 97318524526737) (lf 6241853525) (lf 778303)) (node (node (lf 46731190542357) (lf 131955220676686) (lf 46731190542357) (lf 46731190542357)) (lf 8120639543) (lf 139103053766861) (lf 3522871)) (node (lf 51129237069837) (lf 11953940565911115726914) (lf 128108608430249) (lf 3457387)) (node (lf 127005875298439) (lf 7315628109) (lf 1666395641519816786) (lf 10201096216))) (node (node (node (lf 11476885643) (lf 12214640694) (lf 11476885643) (lf 11476885643)) (lf 92484965266054652776169490) (lf 52232641470487) (lf 3416479)) (node (node (lf 14429659287) (lf 128657491050586) (lf 14429659287) (lf 14429659287)) (lf 1116994424628641944) (lf 14765654176) (lf 3195205)) (node (lf 10403111055) (lf 118211393167559) (lf 15772442795) (lf 3473779)) (node (lf 15637815465) (lf 12322848423038629232654) (lf 68727329415253) (lf 102265050841116))) (node (node (node (lf 9961448974183116652550) (lf 128655343566906) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 7852171315) (lf 66526426865689) (lf 3195173)) (node (node (lf 10330428896601853558792) (lf 128658296356966) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 102816283967642) (lf 1908965) (lf 3162451)) (node (lf 811043) (lf 7047028745) (lf 139104396091627) (lf 3473789)) (node (lf 102815948431499) (lf 14027448525) (lf 9150688575524852891828) (lf 12214255651))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x142a48ec42b08dd 0x143248fc32d0666 0x1ca2490c17902fe 0x249636789238f0a) (w 0x1b3a493c7710d41 0x2bc17d49298f0a 0x24b633386d89257 0x1b4c497c7710edd)) (q (w 0x1dbc3b8874e9263 0x24ce3c2869c8edf 0x24d618b83151069 0x182a49bc5270b61) (w 0x1e3432049398a4e 0x190249ec6651277 0x2506334893f8f06 0x1daa4a1c7850ed5))) (q (q (w 0x24e428589459246 0x1e1436049478a4e 0x252e49883269293 0x198c397494d8c1e) (w 0x1a724a8c511129f 0x255619389539252 0xb9a4a1c9430d69 0x19043c3865f0d86)) (q (w 0xadc15849578626 0x256e215849a92b3 0x1e0c4aec7850e95 0x257e29386410b62) (w 0x9bc2ea851f0569 0x19a4189893e8a3f 0x25863678324927f 0x258e32087830cd2)))) (q (q (q (w 0x24cc4b049658626 0xac24b3c23112c3 0x9b417c496984da 0x25b64aa822e92d7) (w 0x59a4b7c6d3064d 0xc54429497181b6 0x7c411849738626 0x25de189883692eb)) (q (w 0x9c400d4979862e 0xdac46e497b830a 0x5c40b3497d918e 0x1aa63b986a892ff) (w 0x26060c582610cfa 0xa724c1c0f102d1 0xa343014985857e 0x26261c08474930f))) (q (q (w 0x16ac4c5c95d0e51 0x18443b785ac931b 0x26462908474931f 0x19a44c9c6cf0645) (w 0x265e1418272932b 0x266610e821f0c65 0xb9c4cdc9490d9d 0x1b3c18f499d8646)) (q (w 0x17b42e8499f8cd2 0x268e06f81669343 0x269644788130035 0x37c08449a78112) (w 0x2004044801a9353 0x1dda4d5c83510ae 0x1a7411949ad8cd2 0x26be18983248d3b))))) (q (q (q (q (w 0x26c63bc865f0da2 0x1a724d9c7530df1 0x26bc34ec6cf0cd2 0x26de20584dc936b) (w 0x1a9437dc7210df5 0x26ee15b831e9373 0x197c15b86d10651 0x26fe33086b8937b)) (q (w 0x27063bc877b0da1 0x1e1438849c3864a 0x199633286c8938b 0x1c624e3c77b0d85) (w 0x205c00d46658cca 0x27143bb48179126 0x272e18b83249393 0x273647384cd11ad))) (q (q (w 0x20ce41988b10035 0x201643888050035 0x1a1419f865d0dcd 0x27462008350939f) (w 0x136426e84c50982 0x274625b89d093a7 0xd424eac7890c81 0x231a4ebc4c50982)) (q (w 0x22ca4ecc4cf09a2 0x232c44789db93a6 0x22d24eec4cd099e 0x1a8a4efc8170116) (w 0x5bc4d449e18cc6 0x140c18586329353 0x278e0cd819d0a02 0x21724f2c3ff06a1)))) (q (q (q (w 0x236a4f3c85b099a 0x6a4f4c8cb099a 0x4cc00d481d903a 0x223c40988c7025e) (w 0x126a4f5c4cf09a2 0x1ad24f6c3370672 0x27c636789ef8f0a 0x93417449f38542)) (q (w 0x1404281863093eb 0x1c263b8870893ef 0x1dac4fcc7850e09 0x16c4333875693f7) (w 0x250436746d98db2 0x215c400801a93fb 0x27fe3a9878a9003 0x8cc351c6410d46))) (q (q (w 0x1a9e33386a69403 0x2352501c7090ded 0xad2502c85b057e 0x12fc1a84a07837a) (w 0x282e3bd87789413 0xba2506c1db033d 0x283e36786690d82 0x24a43824a11935e)) (q (w 0x284e04881688e0b 0x67a50ac08b02c9 0xcfa409c8cb1026 0x140c3194a178dba) (w 0x4c44bd4a198a02 0x286a50ec83b1437 0x286e50e831d10ae 0x1a1250ec6d10649)))))) (q (q (q (q (q (w 0x59232ec18b0cba 0x35c0b146858112 0x1862510c12d143f 0x17c45064a238bda) (w 0x60430c861b0a06 0x289628185ce941b 0xc92513c05b05fd 0x4d40b44a298dae)) (q (w 0x28b621684729457 0x28be04580891079 0x28c60c081850569 0x4d4098812d102d) (w 0x28d604481689467 0xce423b4a378262 0xc544004a39866a 0x28f6098812d1477))) (q (q (w 0x28fe098812d0035 0x173a4f9c9f30651 0x1a741924a418bda 0x291609781629487) (w 0x1c4a523c7850de5 0x292e3838a498ef6 0x101c26b4a4d8916 0x17dc2a089d706a2)) (q (w 0x2352527c6190c36 0x100c48a4a518c96 0x267c35a4a53918a 0x17b430a499f8542) (w 0x295e4a7870a94ab 0x136a493c9270d71 0x5440644a59878e 0xdd252dc28f089a)))) (q (q (q (w 0x1dc437b4375866a 0x297e1d3849a94bb 0x2986481841711b9 0x16c2531c5270a1d) (w 0x20ec00d4a659316 0x28c400d4a678ffa 0x322534ca391463 0x1136055844d0296)) (q (w 0x203e445880f0035 0x29ae27e85030b99 0x1e32536c1810385 0x140c30b478d8e42) (w 0x9ac1584a6f89fe 0x1d4206cc0d914e3 0x29d62d88a738cc6 0x184239cc7850e71))) (q (q (w 0x1b041754a778ede 0x7c41754a798cd2 0xb7c0ca82dc94f7 0xb7e34e832685bb) (w 0x6ac53ec63f0c76 0x1d763b8875c94ff 0x18ec19046c58d8a 0x1e143ac4a818c7e)) (q (w 0x58a542c6cf1507 0xb6a543c0df02d6 0xc8a544c1930332 0x2a363138a8b9382) (w 0x1544547c7390eed 0x2a4e3bd86b69523 0x18424d6c9ad0eb1 0x3a400d4a958ed6))))) (q (q (q (q (w 0xa2417d4a9781de 0x282c3b64a998506 0x2a6e09a81648edb 0x216a507ca0f0645) (w 0x193a54ec8cd14fe 0x1c33e8a9f8ee6 0x7b40f98aa18316 0x176e2ed860e83e7)) (q (w 0x189a551c07114f9 0x1d6a552c6690eee 0x116c14f4aa78ef6 0x197c3b586b70c1e) (w 0x18ec3ac875b0cd2 0x250c3074aa98c7e 0x170c22f8455053e 0x250e31f863b1552))) (q (q (w 0x264e31f863b1325 0x2aa632f872b0a21 0x1d6e3ad877b0e55 0x259a555c5c50a22) (w 0x2ab60f8863f0c76 0x193e328864f000d 0x170a328ca0b0e99 0x27841174aaf8bb2)) (q (w 0x1ad433489929563 0x18fc15e89938542 0x2ad64ca86b49567 0x2ade361877b0d3d) (w 0x176455cc9c30c4d 0x2ad655a829e9577 0x2af615e82bf0fa5 0xc8c55fc99b05d5)))) (q (q (q (w 0x213a560c63f0c76 0x20d2561c88503e2 0x4d424f4ac5857e 0x2b2603182fe958f) (w 0x189a565c1ab0541 0x199c3654acd894a 0x2b3e2ec86268ccf 0x230a568c5670c49)) (q (w 0x32c0b44ad3857e 0x61c27e84ee95ab 0x2b5e4a4877689df 0x1aea56cc08f02cd) (w 0x17644a14adb8cc6 0x149c54a4add84b2 0x2b86293861095bf 0x1b52379c95d0de5))) (q (q (w 0x175c318495d8cc6 0x18fc31d8a0e95c7 0x25764ae8750941f 0x9645074ae5864e) (w 0x2ba636a832495cf 0x8c23a8c7510cc6 0xbec105495592aa 0x282625e8a0895d7)) (q (w 0x2cc0b14aed8936 0x27c64f8829e95df 0x16fc571c56715c5 0x2bce3a9873e95e3) (w 0x2b6c3974af58d8e 0x18c414885fe95b7 0x9641744af78c6e 0x155457a82ea95f3))))))) (q (q (q (q (q (q (w 0x1dec39d4af583e2 0x2bee22484368e77 0x18da57ec5670b5d 0xce42514aff8896) (w 0x1dcc37f4b01866e 0x107c581c6dd0dff 0x17644624b05867e 0x274625a89d0960f)) (q (w 0x135a584c4d909ba 0x2445334b0b8806 0x23c4b84b0d811e 0x2c3e26a84a092e3) (w 0x2b82588c47d0c21 0x15a43144b138c76 0x2c5e18882fa962b 0x2c66047802f02d1))) (q (q (w 0x128a58dc35f08e9 0x15a42d74b1d8856 0x2c863b8872c963f 0xfca591c4b706a1) (w 0x16b2592c02b0066 0x1536117850d0a9a 0x11d41e2838106a1 0x2a4c3894b2789ae)) (q (w 0x2ca60c982e09527 0x1d6633487590b7d 0x1802595c44706a1 0x2cb630a861b051a) (w 0x16b411785070aa5 0x198c3a5869f0e7e 0x1b0c36386690cbe 0x18ec2b482eb0d82)))) (q (q (q (w 0xc2a32fc1f10c7e 0x12d459146c1850a 0x2c8e23e860e8d87 0x92612581930491) (w 0xb62125c3e108dd 0x2bc42a843e183ba 0x143c56d82a095e3 0x2cbe2eb861495b7)) (q (w 0x149430d4b318a4a 0x1a84397854c9667 0x19a433086630e96 0xa8435a86b90d76) (w 0x18fc31d82c10a4e 0xa0c16c454d8356 0x18640f185488cc3 0x2a4431446638c2a))) (q (q (w 0x141c2d646a18c76 0x279620089e48d73 0x2a461f9815f0945 0x227c41d865f1145) (w 0x22c42cf85a30b36 0x44c09a84b910e2 0x100c45384a30936 0x8c2548c3351522)) (q (w 0xcd42374b3593c2 0x224c266888f166f 0x205c26689a49673 0xac40eb8a6c9677) (w 0x6a59fc2b5167b 0x2ce23dbc7c10f6e 0x133c46d4b398672 0x1ddc3144b419172))))) (q (q (q (q (w 0x1d2c2d74b438cd2 0x249e49382a0968b 0xcfc0038a9f0db9 0x2ec01d80370dbb) (w 0x2a7e0808103017e 0x2d1e2d0859d09d9 0x2d2612782571541 0x2d2e31782910c05)) (q (w 0x2d3646184cf11c9 0x203a0c6c18d0035 0xd425a7c817099e 0x140c5964b518816) (w 0x133c42c4b538c2a 0x133c3e34b5590ba 0x13842e74b578f86 0x2d6e13682b496b3))) (q (q (w 0x2d7626e83cb09b1 0x276445a84cd1165 0xec41f18a5896bf 0x134445c4a598b36) (w 0x13444d24b619196 0x58c0148b63901e 0x2d9e13682fe96cb 0x222a4e7c9cf0315)) (q (w 0x233a5b4c88f09a2 0x1e825b5c8bd09a2 0x20fa5b6c7a309a2 0x22fa5b7c83d09a2) (w 0xba25b8c8d109a2 0x133443b4b738cce 0x4743f34b7590ea 0x6ac4264b77918e)))) (q (q (q (w 0xa7c15082591206 0xc9c36786690d6a 0x2ce2334c63f0c76 0x1ad619b83391522) (w 0x2a4646684cd11b9 0x2ce641f84cd1081 0x2de63e284cd0f8d 0x2dee41a82bd0f71)) (q (w 0x2dec15e81ab0f95 0x2df631f829f0546 0x15a45bfc4af0c51 0x151430a4b818c76) (w 0x234426688e09707 0x2040b88164970b 0x18bc1488310970f 0x13b627e84ec9713))) (q (q (w 0x128c58e80b301e9 0x12fc1d084a09717 0x2e3e22585cc971b 0x28425c8c427093e) (w 0x20ec51f883712f2 0x288251fc1130ffa 0x12e431a4b9382de 0x18540f18618972b)) (q (w 0x128c1e3849e972f 0x2e6e13685d49733 0x12245ceca490f0d 0xe4c36e4b9f8c82) (w 0x1841d74ba1871a 0xc8a5d1c49f0936 0x17242ff4ba58c8e 0x192c4a64ba7850e)))))) (q (q (q (q (q (w 0x13640ba8410929b 0x5d61a5834709ae 0xbea2c7c3cf0b1d 0x19343204ba9826a) (w 0xb942e24bab926a 0x2d0c38842e58aae 0x15a42a84bad8912 0x106420a86dc975f)) (q (w 0x10662038b50882b 0x1cfe39f87530e2d 0xe445a8c5570912 0xa1c14882f89763) (w 0x2ed61b584769767 0x1d825dbc7870c81 0x2ee638c85bf0e42 0x1e0a49ec93d0e31))) (q (q (w 0x173a4cac641132a 0x1e2c3204bbb84da 0x1be637c8753177b 0x18925dfc20916cd) (w 0x19043c187850eee 0x1de43bd8bb69783 0x1b9e373833e9787 0x142c32089ff0e5d)) (q (w 0x1ee24ffc84b0a4e 0x25143084bc581ca 0x211c42585270a16 0x2f260458168978f) (w 0x211a5e5c9c10c51 0x263428549ff93fe 0x2f362db8614931b 0x1e0a386c7210e19)))) (q (q (q (w 0x10425a1c6411686 0x136426b8bcf82e2 0x1f6a5e9c59117a3 0x112c5e94bd5895e) (w 0x2dcc3c74bd78696 0x2f5c2ac85cc96e7 0x5bc26c4bd98b36 0x24e43b785aa97b7)) (q (w 0x2f76423884b0a4e 0x1afa5efc92d1749 0x1740b246bf8db6 0x2f8e5ed87b897c3) (w 0x2f96237803108e5 0x58a5ebc59b17ad 0x252c3084be782de 0x2f8e23e8be29297))) (q (q (w 0x2fa65f2837308dd 0x135a5f5c16d0fb5 0x2fbe1e78bed879a 0x2f64422883b06a2) (w 0x2fc60178a6c97b3 0x2fc25f9c2af0562 0x2fc615782b1032a 0x25e25fac03306e5)) (q (w 0x11243314bf784da 0x11d25fdc35117f3 0x9b407882b517ea 0x20ec3208bab12f2) (w 0x166c5e94bf59096 0x21145f78351088e 0x142a5eccbd91076 0x2cc1584bfd8a4e))))) (q (q (q (q (w 0x17c413385ce97ff 0x1b86370833e9803 0x300e2d586510c45 0x1852602c29105f5) (w 0x112430a4c078a72 0x302e2eb86269813 0x18c25bdcb7b0645 0x2d6c4bc4c0d8bda)) (q (w 0x30461758836981f 0x304e41d859b17d1 0x191442889d71819 0x198a60ac83b108a) (w 0x1e143bb88451816 0x2fac26c4c0b8f06 0x189c5f5c4a5095e 0x1ddc42286630bae))) (q (q (w 0x305e32087830f0a 0x304c2cd8b6f126a 0x30665ec884b182a 0x21041d084b70935) (w 0x20ec1a88c191837 0x13146064c19908a 0xd4460c8c1d90a2 0x30665ec88451076)) (q (w 0x190260fc13512f1 0x2f644258c151816 0x30860b884dc9817 0x302a611c16d09b1) (w 0x99c2e84c0b97d6 0x26f41584c258be2 0xbfc31381590ef2 0x9b4331855f0bae)))) (q (q (q (w 0xf2c26e89791736 0x2f644258c15108a 0x1de40d08aa8937b 0x175c0ac862716b6) (w 0x13842af85d105fe 0x13644bc8b9b04da 0x2f644258c15137a 0xd446058beb108e)) (q (w 0x20f41ab8b6f1832 0x20fc422883b0b36 0xd4460d88471826 0xd4460e88451076) (w 0x1de65ec88451076 0xcfa4dec4e10a15 0xb243dc46e58dca 0x175c27085cc9553))) (q (q (w 0x1dac39689390a16 0x1e0c3c487850ee2 0x180a3c4c5270c92 0x2fae2e685d5050e) (w 0xabc0ca80ed0385 0x17444c386030562 0x190449a897904da 0x142c39787530f16)) (q (w 0x13342cd883d06ae 0x213c29386490ffa 0x2fac27088471096 0x20fc42287790c3e) (w 0x20ec1a88c1b1826 0xe845764c0b908a 0x13845cd897895db 0x1e244a386411756)))))))) (q (q (q (q (q (q (q (w 0x1ee23c4c84f0c92 0x2f8c3c4494782de 0xd5c2eb883f109e 0x166c4eb883d0c62) (w 0x2bb4609883f1672 0x211c5ec8c0b10a2 0x1de4422883b06a2 0x2b1419147799096)) (q (w 0x14440e685368f13 0x16443bc4aed8a16 0x2c0e581833e8ef3 0x24d25d5c7210e31) (w 0x16443314c0b97ee 0x1de42f788451827 0x306e09c84a29833 0x1c425b9cb730c81))) (q (q (w 0x149428549299252 0x309e164894c983b 0x20d25ebcbd70ef1 0x2f1c234829b17ee) (w 0x142c39787530e16 0xa6e423884b0a4e 0x286c41a8319106d 0x59c0b280db01ba)) (q (w 0x13741fa83dd00e2 0xa6c23e87b902de 0x1cbc3a9878b0c82 0x142c39687710dee) (w 0x20fc1ab884b0a4e 0x18c214dc84f108e 0xa6c2e8472f8982 0x20f42c885cd09c2)))) (q (q (q (w 0x20ec2cd8be90b36 0x2dba14dcbd71832 0xa6c2cd883b17d2 0x1e2e07889348537) (w 0x286e4238bfd1095 0x2f1656282c91789 0x2652396ca5d0e59 0x1cba52ec7b90592)) (q (w 0x190c4288bc78be6 0x3064427829b17af 0x122a14dcbd90ef2 0x4743bcc641173a) (w 0x2fde4eb8630973b 0xa6a60cc35707ad 0xdac237429b8b32 0xd2c2238bd29853))) (q (q (w 0x25e25e9c29b0b36 0xd5c05b89ff05fe 0x211c41d883f086a 0x20f442084cf0b22) (w 0x1e345fa4c2b8b36 0x133c089848b0e32 0x2e7238cc83d1082 0x1c6417f883712f2)) (q (w 0x20f442084cf0fb6 0x166c26384a50826 0x2f4c1a884b71856 0x171c5fb88510c8a) (w 0x212c422883b17b2 0x13842e5855f0b22 0x4c417f478d8536 0x1640b34bf592f2))))) (q (q (q (q (w 0x12bc38c4c2d82c6 0xbe417f81470fb6 0x51e420884b0c8a 0xd4c617c0ef08e9) (w 0x13640a3897913fe 0x20f4267884b0c8a 0x1ff441d801b1082 0x10bc2cd878d0826)) (q (w 0x21443228bd31856 0x20ec5ec85c717ee 0x157c2c8884b108a 0x51e14d84e10b96) (w 0x135c1fa8bf512bd 0x21040a384cf0c8a 0x157c2e5859b107a 0xa6c2e38bf710a2))) (q (q (w 0x211c2c8884b17b2 0x51e3c688451076 0x135c4ffc3f5126d 0x286c39487850e96) (w 0x51c215883f06ae 0x166c41e88470f1a 0x2fdc428864509c2 0x20ec5ec829b0b8e)) (q (w 0x51e2c8884b108a 0x171c0a38663109d 0x51e2c8829b108a 0xf1c394c3c509ad) (w 0x21145e983510f1b 0x51c5ec85651076 0x2d2c0cc8aea97eb 0x2e2417d4aeb8c06)))) (q (q (q (w 0x30ae26389790402 0xac415a81d70385 0x2bac6158c168387 0x20f426785910ffa) (w 0x2f4c1a8861f0b36 0x51c2e788451076 0x305e049816895d7 0x2e457584d70812)) (q (w 0x2c00880b3016e 0x21145e98351086a 0x166c420829b1076 0x27ec2314aeb97ea) (w 0x70c5628be30c22 0x10d4293800b0166 0x303422485c9109e 0x2bac42889d717ee))) (q (q (w 0x21143fe883f06ae 0xa6c2098bd91076 0x133c2c8884b108e 0x27ee2cd883d1082) (w 0x51c5ec878d0ac9 0xa6c4fd842306a2 0x1e22562c8451076 0x122c08e883704da)) (q (w 0x1e143bd86cf0e26 0x302c32087830f0e 0x1c4e26387db094a 0x104c2e48663109e) (w 0x211441d842306a2 0x1c6461547879082 0x1e1c2e784a50826 0x20f442084cf158a)))))) (q (q (q (q (q (w 0xd440a385910b36 0x20ec14d89fb0846 0x2a943c14719908a 0x2a94388478990a2) (w 0xcc0e147118916 0x19020e1c475056a 0x131425287190f12 0x211441d842306a2)) (q (w 0x27ec3c385cf0bae 0x166c41e8841099e 0x1c660a3829b0b22 0x135c60583f512bd) (w 0x198c4278787899e 0x210442588470b92 0xcc15a4789908a 0x2a5c23a8935154b))) (q (q (w 0x1ff44bc82090036 0xaf41934a979076 0x20d40b787b915d7 0x1e1436787fd0386) (w 0x3c45bd41c38f06 0x1e1436781c302de 0x136454b86410f06 0x166c41e8841099e)) (q (w 0x10bc56287190f12 0x20f42c8829b13f6 0x4d460841c38b36 0x19043c786db0d96) (w 0x128460f81e90226 0xd441d084b70aca 0x70c215842716de 0xa6c5ec883b108a)))) (q (q (q (w 0x213a0a3c1470b36 0x212c0a38c150c92 0x13ba0a3cbd90b22 0x61c27641c38676) (w 0x9de0c282768537 0x17ea0e0c1810381 0xce421a44ed8a06 0x13be28185fe886b)) (q (w 0x13c22fdc5030c01 0xcd41bb44f1830e 0xdc619a837086ef 0x10e213ac18504e9) (w 0x60c10544398672 0x8360c1820c8417 0xeb2107c183041d 0xce421943ad866e))) (q (q (w 0x10de19c84368867 0x9e20e2c1810389 0xcd41b94279830a 0xdce28185fc866b) (w 0x261a139c18504e5 0x140c30145fd8a06 0x8460c182108bff 0x16321d8c3370761)) (q (w 0xcdc1d7458d8a02 0xeae19b83aa875f 0x15222a3c4ff0a8d 0x14042c5454989fe) (w 0x18060c289968b17 0x2bea301c08b1619 0x61c5a346cb8672 0x1e0e2818ba68e33))))) (q (q (q (q (w 0x7da3c2c44b1695 0x192449c41f782f6 0x14d627b85348f13 0xd722f4c4fb0bd1) (w 0xcbc1cd435d865a 0xe6619783988737 0x14da0fcc17b03f1 0x13ec2f5453789ee)) (q (w 0x9860be82608bd7 0x6c212fc17d04bd 0x13e42be41b182f2 0x15ee27c857a8afb) (w 0x7d220fc331083d 0x5e40d941f582f6 0xd6e196835a8367 0x1392273c17f09cd))) (q (q (w 0x5fc27444e582fe 0x1ff6189832089d3 0x260249cc3151309 0x130c0ba498182fa) (w 0x7ce0bd81f282eb 0x10524c2c32f1741 0x29bc52744158662 0x265e3238962930f)) (q (w 0x1a32cc659000d 0x194c003465b8cb6 0x195632a80068ca7 0x62a003c657000d) (w 0x19fc0c546578cfa 0x19fe340818a8cfb 0x74a0c5c6830315 0x1a3c0e946818d22)))) (q (q (q (w 0x86634d821883a7 0xa02341c6b10501 0x1b7c19f42818d66 0xcfe371833e8d1f) (w 0x11121e1c6f10785 0x1c7426944458e06 0x19063c7864089a7 0x86233cc77b0cf1)) (q (w 0x1dec34142198ef6 0x11163bd84448d07 0x74a339c7710ce5 0x1dc414041d38ee2) (w 0x19be3a9866e8503 0x19d2340c7530d01 0x1b6c33846758e42 0x19de36d86768ce3))) (q (q (w 0x1c8a33dc6db0cf5 0x1dcc34946918ee6 0x1a6e3ba86aa8d27 0x194a34ac7750d29) (w 0x1dd433e46538eea 0x1a3e3ba868e8cfb 0x1952335c7690cd5 0x1da433f46558ed2)) (q (w 0x1aae3b486e08cff 0x1a344c7490d11 0x1d2419f40078e92 0x19b638f866c867f) (w 0x1b9232cc71f0cb1 0x1b3434646b18e3e 0x196e366865a8d1b 0x6a0c0c1810035))))))) (q (q (q (q (q (q (w 0x61c00d41918322 0x5de0bb801a830f 0x6a0c1c1830035 0x63c00d4185830a) (w 0x1ace404801a831f 0x6a366c81b0035 0x20ac00d46db9042 0x1b86414801a8dbf)) (q (w 0x6a371c7d90035 0x209400d46e5905e 0x6e3ca801a8de3 0x67a006c00d033d) (w 0x5c0cf40138026 0x67e405819e802f 0x1392273c33309cd 0xccc27444e58666))) (q (q (w 0x139e27a84e689d3 0x13a2272c4f509c9 0x226c40e44e989ea 0x1c7619d829a8e07) (w 0x1c62278c4fd09e1 0x11243c1471989fa 0x1c8628187848e3f 0x5da0c3c33b030d)) (q (w 0xcac3594177900e 0x1b3644c86cc8d67 0x1b6a0cfc89b033d 0x22a436f46db913e) (w 0x1b8645386e08dbf 0x1b92371c7e30dc5 0x228c37846e5915a 0x6e3cf801a8de3)))) (q (q (q (w 0x29ea391c6470ff9 0xcdc52c47498636 0x1da632489368ea7 0xc8a3b8c64710a1) (w 0x275c3b84773978a 0x1dee325884e8eeb 0x251a0a3c599028d 0x212c2b48bdd08fa)) (q (w 0x1e0e32183f51092 0x20f43c2c3911831 0x2ef42ca89b30f1f 0x210441f8b390f06) (w 0x190c42383f51092 0x11bc1f38be88f2b 0x21444278c0b0f2a 0x17bc22584d709b2))) (q (q (w 0x17542e685d70be6 0x1e560a3883b0536 0x159c2b48bf710a1 0x211441d85270b56) (w 0x213c3cfc1471092 0x20f42ca884b17f6 0x2ef44d98a730f0a 0x20fc22481471092)) (q (w 0x20ec42283510846 0x16cc42547d9908e 0x18523fecbd70c92 0x213c5fd88078b6a) (w 0xfd460587d90ffa 0x112459c84d70b9e 0xa6c3ca84470846 0x20ec4228351028e))))) (q (q (q (q (w 0x292437a47959082 0xfd4201878e8fb3 0x1ff608e82e88f1f 0x1732404c2a70c01) (w 0x202e0a3883b0536 0x189240dca730b59 0x4d441b82e915ae 0x212c2b486431816)) (q (w 0x17bc5858851109e 0x2e8c12685d70be6 0x12d42ea85cd0226 0xd443ca84271722) (w 0x212441d829b108a 0xb419a4795828e 0xa6c60585ce903b 0xac15a48219076))) (q (q (w 0x20860a38820904b 0x20a6009800d0309 0xfd4203879f1095 0x20ae08e8a0e8f3f) (w 0x29cc3cf871309ad 0x28fc0b44713977a 0x11b41b6883d0c06 0x180c26b83c707e6)) (q (w 0x1c4c267883d07fe 0x10d405c824d0826 0x20ec14d85cf0172 0x21043ca834b028e) (w 0x213c40588471042 0x1e7e1c88b9e8e27 0x135c2528595107a 0x165441e482f880e)))) (q (q (q (w 0x198c209882f099e 0x51c4248795108a 0x208442087131016 0x212c2c28bf68e27) (w 0x20ec321864910a2 0x1dd426b480b908a 0x20ec4228663080e 0x1e54389880b109e)) (q (w 0x10d405c85ce8e27 0x212c3c3883c8eeb 0x131426b840707fe 0xd2c42285d517d6) (w 0x211c41d829b109e 0x16923c3c1470f2a 0xc92405c40707fe 0x1e1c4204821925a))) (q (q (w 0x1db63b687888f0f 0x3d23c4ca0b0c49 0x37c5be482f8052 0x250459c84730196) (w 0x1ff441b826d106a 0x1e043bb86bf0cce 0x1754605824d1082 0x189c0a3883b0536)) (q (w 0x175c25284c70fb6 0x1c4c3c385ed10a2 0x1be43c247878f2a 0x20f45f484cf107e) (w 0x1e1c26b83f507fe 0x302c4248841108e 0x1e5441d829b0baa 0x17c107429b828e)))))) (q (q (q (q (q (w 0xbec17c81990df3 0x1e1e4eb87210bfe 0x226600580b3167d 0xbec49bc21d0621) (w 0x17c4388811316ce 0x131c4eb878710a2 0x25e449a84d7094a 0x175c42088451076)) (q (w 0x202c31f85c90826 0x1e54389829b0696 0x8741074711828e 0xbfc4fdc2fb128f) (w 0x293e00880b7147f 0x1e1e41d88450f0d 0x180c50d835307e5 0x153c41e842f0b2a))) (q (q (w 0xbac24784cf1672 0x199c4e289231282 0x2b3408e87810eee 0x1f6c4288787106e) (w 0xf1c26389d70796 0xd2c422883b094a 0x175c0a388491082 0x153e42785c90826)) (q (w 0x212c41e84cf12bd 0x135c1fa840707fe 0x2104423884f0a9e 0x1e5438887130536) (w 0x129455c88508537 0x1e1e4ae85ae8a9f 0x20f42b484cf1781 0x135c20383ff1096)))) (q (q (q (w 0xa6c2f688510a9e 0x51c42488410f2a 0xa6e38887130bae 0xa6c3bd85ed0ee1) (w 0xe8c250429b8e26 0x51c40584d68a9f 0xa6e14d8795096e 0xbfc17d83a3128d)) (q (w 0x307c60589790942 0x1c4e57287688e23 0xf7a3cac6bf053d 0x111c5c7480b9406) (w 0x173c22485d4928f 0x286e527843492bf 0x20f252cca4b0921 0x164c4254a7b8b3e))) (q (q (w 0x2ef45798baf152f 0x13844288a7b0722 0x174460588491082 0x2ce4614883c958b) (w 0x21045628acd899e 0x1304223844b128e 0x164c5e84ac5896a 0x21141a88ac507a2)) (q (w 0x29ec0a3883b0536 0x8942c64ac58536 0x2c363978afb8c6a 0x16ba3c4c7890e99) (w 0x17bc6034b4787ea 0x3b407381869697 0xfe453985ae96f7 0x18a43cb877f16fb))))) (q (q (q (q (w 0x2f545c7cb5d02e2 0x2e3a5cfcb5d02da 0x1c6a5c7c4a50ad2 0x2a5a5d0c48d1042) (w 0x15a45cf4b8f971e 0x2e3c26b84071096 0x2e7e4e18628971f 0x21245628b8f0535)) (q (w 0x2e3e14d8a7b028e 0x55c054828f018d 0x83a054c16302aa 0x1e1c19240c780b6) (w 0x55e3c485ae82ab 0x4c00b800d14cd 0x1e1e20985d0851f 0xca25d3c8210e85))) (q (q (w 0x175c164860f1262 0xf343dc8bf708fa 0x20ec5ae84d702de 0x2f0656284c5108a) (w 0x30b404981bf181d 0x102449a80dd02ce 0x167c262816f09b6 0x20fc5e0884e978b)) (q (w 0x302c50d85d09783 0x51c5e085ed12f2 0x21444b18ac50696 0x1be250dc483171e) (w 0x18dc17d82f90b12 0x6e41704bc1898a 0xc0c0788b5b0562 0x24d44bc8c0b1782)))) (q (q (q (w 0x2f0614d8147178a 0x4ea5e2c0f108e9 0x2f044b14bd38016 0x2b145c788511436) (w 0x286c5f68c0c9437 0x2b145c78851098a 0x2d661268b589437 0x2e3e13780e70561)) (q (w 0x25625cfc569173d 0x51c3884959849a 0x286c4208963096e 0x1441cc4147958a) (w 0x75415740518aa6 0x5562b4815483ab 0x2d9a388c413093d 0x126a4fdc26d13f6))) (q (q (w 0x133c53d4a1b878a 0x167c5b74a7b9082 0x3bc1b784769783 0x126c1d1812f14ce) (w 0x12dc5e0842b1732 0xa6c562814714f6 0x51e14d8a970c9a 0x12943138a750efd)) (q (w 0x21440a3884d0bb2 0x20ec42283510982 0x211c425852707ea 0x29d63ae86f68537) (w 0x1f642444a7b8b7e 0x16443c78848952f 0x211c41d8be9107e 0x2b16201883d099e))))))))) (q (q (q (q (q (q (q (q (w 0xa6c3138777148e 0x12d44208447094a 0x51c426884f0bb2 0x21141a884c110a2) (w 0x2aa4306429b9076 0x189c3be892f02de 0x21342ec84a509ba 0xd442608851028e)) (q (w 0x212c293883b108a 0x16444244aa9908e 0x1dca5e0c5bf09c6 0x105c41f84730f16) (w 0x24b45418bc10ee7 0x111c31387810eee 0x211c0a3884d0bb2 0x12d442084c110a2))) (q (q (w 0xd444278aa9094a 0xa6e14d883b108a 0xe4431189c90911 0x167c424883d0ad2) (w 0x1e0449687730b32 0x129442885d90c4e 0x212c0a3884d109e 0x130425a8841088e)) (q (w 0xa6c41d884506a2 0x272656688408ee7 0xa6c4e485930ee5 0x21141a884b5088e) (w 0x112c331429b9076 0xa6c41d884506a2 0x12245d587548ee7 0x15a41c88bac8eab)))) (q (q (q (w 0x167c424883d1553 0x11ba566c4170b32 0x21425e0c83f0a2e 0x1dcc30a8bc1159a) (w 0x112c22384c1094a 0x21141a884b51082 0xa6c0a3884d1076 0x272433147739096)) (q (w 0x112c22384b50ee6 0xa6c41d884506a2 0x12245d587308ee7 0x27261c883570a16) (w 0x1654424883d09c6 0x2fa2566c4170b22 0x2b3441f8bc18b2a 0x51c42686150a4a))) (q (q (w 0x12d44208447094a 0x112c3b98c07108e 0xa6c41d884506a2 0x2b345e08b38959b) (w 0x111c14d8773180e 0x21141a884b50896 0x26cc1ef429b9076 0x2b3649683288ee7)) (q (w 0x39c5334bc18f02 0xa6c5e84bd581da 0x17642578ab897a3 0x2f5e14d84d89573) (w 0x149c3b482c914ed 0x11f45e7859f108e 0xfd40b787b91096 0xf9c3c584748ed3))))) (q (q (q (q (w 0x135c3b4883f17a2 0x213c5eb89630536 0x29de32d87368ed3 0x25325e7caa70b7d) (w 0x2f661648bd18bb2 0xd5c3c78a0308c5 0x16442c98849108e 0x5bc3dc847d09ae)) (q (w 0x1e3e20b8b0b107a 0x26cc1eb83531789 0x21442ec85bf0ebe 0x138c20984490c62) (w 0x21244238be90722 0x24d42c885930b66 0x20f40a3884d1076 0x2f7626b83f51616))) (q (q (w 0x15ee2bd86b10e89 0x20fc5ee816f14b9 0x51c426829b0f1e 0x1d1641d884506a2) (w 0x118c2a88af30e15 0x105c1c8835709c6 0x1da43a28bd68f1f 0x1745334745909e)) (q (w 0x58c0b2842901da 0x24d460f84a1093e 0x126c1f5846e8ed3 0x167c3c143eb8842) (w 0x12823c1c5d90b36 0x89409a858d074a 0x1e0c4288b950c62 0xfac41f8ac70892)))) (q (q (q (w 0x25e40b884d70822 0xd440a3884d0ed2 0xe9614d883b108a 0x213a1f5c08302cd) (w 0xe963a28841074a 0x12823c1c42117d1 0xf5c1c58a5d826a 0x104c231870b1366)) (q (w 0x20fc23e8357158e 0x5bc1fa87b90f06 0x1da426b883d12f2 0x164c423883b1616) (w 0x20ec4228351074a 0x1d14420884f0536 0x18453343a592c6 0x2f9424d849f015e))) (q (q (w 0x136a3a2c42108e6 0xb24572476987ea 0x135c0b787b913fe 0x2c2c425863f09b2) (w 0x211a5eec4cf107a 0x20f45ee8be38b3e 0x268a5eec841099e 0x1d145b749a382de)) (q (w 0x29cc4ff8be28e8b 0x1ee41648a810daa 0x1d14585884b02de 0x1d1626b84d917ba) (w 0xe924ffc0ed02cd 0x20ec42283510e8a 0x26121d2c84f0536 0x17644284745819e)))))) (q (q (q (q (q (w 0x15dc2ba89ce97bb 0x135c2c8841097c7 0x5c414d859b17db 0x105c5e74bf597ae) (w 0x2fa4562883f0dea 0x185427185d70892 0x10442c985b5108e 0xd440a3884d09ae)) (q (w 0x5c4562c83b108a 0x2d1420b8758979f 0x11bc27185d7107e 0x15a44238bfb0cc6) (w 0x212c1fa859f07ce 0x21345e78b0b09ae 0x20ec422829b028e 0x21244208bd7074a))) (q (q (w 0x2c2c562475997ea 0x18c431a82250b1a 0x21243ac88510bee 0xd4414d884117ea) (w 0x2f5c0b8883b108a 0x16d46044759874a 0x2fb42088ba3158b 0x2fec24d4b4589ae)) (q (w 0x2d14585859f07c6 0xa6c0b8875909ae 0x20ec4228351074a 0x265c428429b97ae) (w 0x1d6657d8630874b 0x44c2504afb8bee 0x17dc3184b458716 0x104c1c5849a979f)))) (q (q (q (w 0x2fb62eb861897af 0x2e025fac6d9064d 0xc925c0c63f1386 0x27c454046d98db2) (w 0x2e444c4bfb84b2 0x303e14884ee9133 0x3046089824d05f5 0x122260ac75d0e29)) (q (w 0x303c31b4bb99772 0x30661e68c0f8c62 0x11ca147c845051d 0x24b437e4c1f81be) (w 0x1d1e32e87469857 0x11ba618c5690c45 0x10e2619c3530826 0x30d623a846f0166))) (q (q (w 0x11d261bc3911091 0x108c2e64c3981be 0x17d42e74c3b8be6 0xeec1db83d6987b) (w 0x1741e483ae876f 0x16fc053841e8793 0xd4c23a40a78b82 0x30fe03a865a883f)) (q (w 0x29a620c36508dd 0xea42504b039606 0xc1c1074c438272 0x17f45f84c4585fe) (w 0xdbc23a4bf18bfe 0x311e142827486df 0xd42624c2ff05fa 0x93414f4c4b86ce))))) (q (q (q (q (w 0x128405b8436989b 0x314605a82b0989f 0x27d2629c5690c49 0x27d624f85d10226) (w 0x26c62b389b10c51 0x293a62ac35708c5 0xb1c1904a4f8172 0x189c2f285e317c6)) (q (w 0xe0461a42c78c52 0xd9461a4c57868e 0x282c1634c59868e 0xb1e3208bb7125a) (w 0x128262dc4130b85 0x4405b8c5d875e 0x16c262fcba3086e 0x9b41574c6187f2))) (q (q (w 0x3196183828e98c7 0xdba633c5d70c2d 0xe0c5964c6981de 0x31b61b3847498d7) (w 0x1284209838b15e1 0xa0c13b4af1893e 0x6fc637c2b50566 0x17c1054c7181da)) (q (w 0xdbe079836e8417 0x301c639c44b1659 0x15045964c758a72 0x313c24d4c77868e) (w 0x4a6094849e989f 0xbc0eb82a90381 0x185a63cc4750a46 0x18da63dc5f9059a)))) (q (q (q (w 0x18d263ec583060e 0x159263fc5f90606 0x2e342c0863705e6 0x2d413a42f38742) (w 0x70a640c2f905fa 0xe145964c838b32 0x1a4c0fa4c85868e 0x9ac15a46938cae)) (q (w 0x32261668618990f 0x189a645c2910bf5 0xadc4ca4c8d97da 0x3246168861a991f) (w 0x86c1234c938a7a 0xd1c1a5829a848f 0x15240ca85fa992b 0x32661c58564992f))) (q (q (w 0x322262ac41718a9 0x10c42ea4c898be2 0x327611286349937 0xbea64fc3cb06a1) (w 0x161c3194ca184da 0x31961448c649947 0x2fca3bac7750b99 0x2c3c0b24ca584da)) (q (w 0xe761ce8c4e961f 0x329e1a385f70cc5 0x16fc2e2827f0bd5 0x2bee57d83508bd7) (w 0xd42654c3850c29 0x303a5e7ca09179e 0x30d2655c3510b02 0x1ba2656c34706be))))))) (q (q (q (q (q (q (w 0x69c2864caf8d1e 0x9ec4c0452d8a5a 0x1460288bae84f7 0x32c621780eb08e5) (w 0x11ca659c5ef0b99 0x175c2e84cb5885e 0x32e613882fe996f 0x97a595c3c71655)) (q (w 0x9342e74cbb8d5a 0x10a6214849e997b 0x30a2094c4310251 0x32fe1b584750166) (w 0x2ed605b80af1769 0x170a660c70d0ec1 0x20843b14cc38bae 0x1632663c5bf198b))) (q (q (w 0x105c2324cc98696 0x333620b84629997 0x2b7a667c0e702c5 0x292c2354adf9282) (w 0x19941754cd18912 0x10ac1af846e8ccb 0x32ae4eb8caa99a7 0xd4266ac5f90c31)) (q (w 0x2a5c3c24cd78896 0x19344254cd98722 0x185266ec96319b7 0x16dc3184cdf8c56) (w 0x20ec20c85f70982 0x1bec3a04ce1908a 0x17dc670861499c7 0x3386422883b0832)))) (q (q (q (w 0xb62672c64d12c5 0x20fc239810501e2 0x7745dc8413082e 0x18ac42685bb09c6) (w 0xe442eb85ed0bf2 0x150442388490c2a 0x212c2c98591130e 0x275c25284dd19ca)) (q (w 0x214426b883b108a 0x1dec420883d132e 0x338466d4ce792c6 0x258c673899710a2) (w 0x212a66dc9630ef6 0x336c4b1864d0b2a 0x135c25c877099b7 0x2f3a3b8ccdb12c6))) (q (q (w 0x101c20585f7179a 0x20ec1d28cdd0832 0x1dec3b88cdb108a 0x88c31943a592c6) (w 0x55e31e81568ee3 0x2f8a3bdc0dd02cd 0x122a5e7c5e50bc6 0x2cc0c04cdb823a)) (q (w 0xdb423a4cdd805e 0x339e10282fc99c3 0x58a674c1e90461 0xfb42514ceb82da) (w 0x21aa1f6c42d08ee 0xfe42d74ced8592 0x33c610382fe99df 0x60a679cacd0df9))))) (q (q (q (q (w 0x27f43914cf580be 0x33e6164832899ef 0x18a267dc9350649 0xbfa67ec4b30aea) (w 0x257458f4cff8412 0x2afe55f89ae9a03 0x340e26384c306a1 0xbfa682c1350945)) (q (w 0x2002683c2fd050a 0x3443080170026 0x342e14286349a13 0x293666684171499) (w 0x343625080b70935 0x48c687c16d02c9 0x2a564fc8a949a23 0x202e1ab880b18a9))) (q (q (w 0x296620b8a5918a9 0x2002689cacd0e35 0x143268ac131025a 0x21846844d17924a) (w 0x252e293894a9a13 0x149c30889450a1d 0x17c42e749458592 0xb423a4d1984d2)) (q (w 0xbe268ec1671a37 0x1e5268fc2fd016a 0x78402347958196 0x1d2456b8b14808f) (w 0x1d2459a86c695af 0x282424f474983e2 0x2cd663986149413 0x31ce5968c970cc5)))) (q (q (q (w 0x11d264bc75b0b7d 0x612690c46f19ba 0x1702691c0b10052 0x18ec545475b8eb6) (w 0x24b45404d258c7e 0x1dfc31d881a9a4f 0x206e09781688eff 0x18ec5084d2981d2)) (q (w 0xaf455a4d2b8c7e 0x96455ac63f0c76 0xc42697c0cb1a5b 0x34ce1108d31850a) (w 0x61269ac2ab05fd 0x111c64f4d378162 0x9ca64fc4a30942 0x34e62ea85cd050e))) (q (q (w 0x291269dc2bd13e5 0xa1c2ea4a4581d2 0x175269ec42b0b9a 0x9ce2158d3d04e6) (w 0x26ba624c2051891 0x2af44f94d019a02 0x205a4f9c63f0c76 0x8ba69ec0ef01d2)) (q (w 0x18ec4da4d3f83e2 0x23c4ff49b58c7e 0x2ac60f88ab09a83 0xb9a6a1c0d51565) (w 0x128a55bc231156e 0x3a40b14d4587de 0x1f1407487b69a8f 0x352e55788d69a93)))))) (q (q (q (q (q (w 0xd426a6c13302c9 0x104c2e24d4f86ca 0x75c13b82b09aa3 0x354e6378a6d032a) (w 0x35560d681a51541 0x170a6abc4e30b7d 0x9642e146c58d8a 0x8cc03b81f29ab3)) (q (w 0x16b26adc63f045e 0x186429285d70f12 0x18fc4c947898c36 0xd6a6aec1ab1327) (w 0x1592657c32d195e 0x96414e4d5f8ace 0x1a0601c86809ac3 0x19a26b1c59f11d5))) (q (q (w 0x254c1174d65857a 0x359e0f8896c92a7 0xa726b4c38308e9 0x1caa6b5c6cf13de) (w 0x35b628885570e76 0xb626b7c07b0465 0x35c630c8b970512 0x2ada6b9c62f1915)) (q (w 0xac6374ab78c7e 0x2ab44844d759aa6 0x2692556c8811096 0xbea6bbc0ed01ce) (w 0x33a417f4c45988a 0x2ad4367824d1266 0x33a631f863b15d6 0x35e621b84470941)))) (q (q (q (w 0x4407a4d7b9836 0x35dc0b44d7d8012 0xabc0768d369aff 0x6841174d818566) (w 0xc6412782e69b07 0x5bc6a18b788633 0x35c06d88169b0b 0x8cc03881669b0f)) (q (w 0x361c19286cf1266 0x18fc31d8d430f8e 0x2a426c2cd85099a 0x36146c4c1ab0b3e) (w 0x1c45214d8596be 0x39c15880b502d2 0x18da6c5c63f0c76 0x186c4724d8d8b12))) (q (q (w 0x356a6c7c5250a4e 0x171416282c30836 0x24b43538aa71502 0x363c28687330e56) (w 0x165446f8b8509c6 0x2de465288e30b36 0x5bc126813b0f4a 0x2a44158816d02e2)) (q (w 0xbc58c81b702ce 0x362c40b808f037e 0x361442e8d810342 0x224c44888d916be) (w 0x2cea20dc22b099a 0x239a58cc0ed01ce 0x26d26adc8e30bb2 0x6845198b7500e2))))) (q (q (q (q (w 0x277c0b180b5056a 0x59c04784cd13b2 0x237a4dacb5f1632 0x259c0f88d8b8b36) (w 0x1c40478a3316ea 0x18fc31d816702c6 0x166c5af4d8f96be 0x2de46c48d429b23)) (q (w 0x13345af8d8f1b0e 0x237a4dac9b513ce 0x17dc4738b1f1b22 0x2e142d885250c2a) (w 0xc9c36a8a730806 0xfd431f841b056e 0x133444989e50c76 0xec26c3c9e916be))) (q (q (w 0x2dd45198b25078e 0x5a42cd88df03e2 0x684119822f00e2 0x362626b8b5f0c7e) (w 0x175c22e8c1d0c29 0x238c27185c10b8a 0x4ec2cf8b5b1522 0x9342668b5f016a)) (q (w 0x2dd222ecb19056a 0x277c118826b03e2 0x11740b48071011e 0x248c0b68b5f13b2) (w 0x361c6c482b51506 0x18ec19386cf1266 0x2c6431f841b056e 0x13346c2885d136a)))) (q (q (q (w 0x11762668b5f1b16 0x2a444efc59f16bd 0x16545c2894b183b 0x2de422e88e508fa) (w 0x106c15b89b502de 0x13345af863f0c76 0x193c2bc86568837 0xdc05e80bb0b5e)) (q (w 0x2a7c081810107f6 0x15b410c40378c76 0x3fa10cc1ed00d6 0x25c32d82330046) (w 0x5140a080a5012a 0x24cc32e80bd0d06 0x19cc36886790d9e 0x18fc31d83270da6))) (q (q (w 0x111422f8036812b 0x25437380bf08f2 0x185426b85d7094a 0x23642d78b4707f6) (w 0x2de40248891102a 0x29cc369867302de 0x166c46f82190daa 0xc9c3688b5f0836)) (q (w 0x5c43d2863f0c76 0xde266816d0fd2 0x25622f8455153d 0x25e2f6872f0ee9) (w 0x25c4718b2f1aad 0x15ac2b489cd012a 0x237c38e80370ace 0x14ac29488e50b36)))))))) (q (q (q (q (q (q (q (w 0x23644ef8a910a4e 0x106c0248891102a 0x5bc5bc816d0fd2 0x1b4c33986cf1506) (w 0x1e9431d82b7064e 0x16545c2863f099a 0x2a7a01bcb5f02e2 0x237a04ac46108b2)) (q (w 0x2d7c285859b09c6 0x25c58888e481ff 0x1c744718569139a 0x2a442cd80ff11be) (w 0x159c1fd809513be 0x2e1401b85ad0b62 0x224440a88d90b2a 0x1fa45af841b0092))) (q (q (w 0x248c0b78b7902da 0x1b4c339892f0d9e 0xadc19386d514e6 0x13340b887a50c76) (w 0x25c47140378c7e 0x15a404a89cd01fe 0x151c04ac5670ad6 0x205446c85a70b5a)) (q (w 0x5b43f480491122 0x1b3c491816f16f2 0x1b5453986d30ce6 0x1e9431d82b7064e) (w 0x78c292863f02e2 0x1c7426688df006e 0x14145af841b0b36 0x3fe2ca8b84806f)))) (q (q (q (w 0x2c4201bcb5f006e 0xdc60e42198c76 0x18ec04a85ac806f 0x1334448881511b2) (w 0x237c38e80ff0092 0x23944ef8a910b36 0x24bc3398a730432 0x1b3c36986d51246)) (q (w 0x106c31f863b064e 0x2de40b687e916be 0x13340b887a502de 0xe0c1ba40958a4a) (w 0x17e41148012888b 0x132c2a2862b0c5e 0xe7c031805706a2 0x135c30c844b07e6))) (q (q (w 0x11145af808b13d2 0x282c629439f8012 0x198c3a688e70bae 0x279420085b1194e) (w 0x2e14124839f07ea 0x18ec2cd88df0b2a 0x5c45af889313d2 0x1b621cfc52502da)) (q (w 0x117631f863b07ea 0xb24472859f073d 0x2d7c20d822b012a 0xdc266816f16f2) (w 0x25401b861a812b 0x2a4429380fe806f 0x24bc10c8b5f0b3e 0x18fc31d83270da6))))) (q (q (q (q (w 0x133401b88e50592 0x185201bc16f16f2 0x349c3ab40958a4a 0x2dd456b8d8a873f) (w 0x12940b281131466 0x239c004863b09b2 0x22c2ca8b8513a6 0x13344f48b5f1126)) (q (w 0x2c4a01bc0370836 0xb2423e83271262 0x2ce220dc63f0c76 0xde5af80370b46) (w 0x1ae033806b1541 0x117e08b80bb0281 0x2eea2bcc4e30b81 0xc1c319472f8bda))) (q (q (w 0xa0c27f88290b06 0x18645cb86150c02 0x173c2e683390172 0x12dc25049318bda) (w 0x1a8e351822e936b 0x24521d0c3a11369 0xeb2588c6470c9a 0x5242654b2f80c2)) (q (w 0x89417e84d709ba 0x132c26b41498c02 0x24c40a48229060a 0x10ac1c28347068a) (w 0x8042c885990cc6 0x186414188290c02 0x173419c80b9172e 0x52630a84ff0b9e)))) (q (q (q (w 0x8842b28b2f05f9 0xeb2597c2010446 0x524113856500ae 0xd142cd842b165e) (w 0x8042c885990cc6 0x186414188290c02 0x173419c80b9172e 0x52630a84ff0b9e)) (q (w 0x22fc480835707bd 0x2cbe24984d6844f 0x89417e849509ad 0x5243ba8b2f0aca) (w 0x16643318347070a 0x13fc41482010b22 0x2e5c30a86010506 0x173405c83390c32))) (q (q (w 0x2e6c42641498b9e 0x196434c4b2f906a 0x3436f4b4783ea 0x20125bac8f70026) (w 0x307643d8013001a 0x59a693c13505fd 0x287a6c2c0db011a 0x16840e24a1f825e)) (q (w 0x1f641ed41c5847a 0x362600b8c1c9b0f 0x10e26c5c13105f9 0x2c526c7c495088e) (w 0x13ba5e0c4af1782 0x364631b86330896 0x364e2e7895f0bf9 0xbe26cac0b90945)))))) (q (q (q (q (q (w 0x254438b4d978512 0x36661838c8092a3 0x128c5cc8091075d 0x2bfe57f84ee9b37) (w 0xad264ecc9d0c61 0x8045274d9d816a 0x2340b44d9f85fe 0x368e25284a09b43)) (q (w 0x35c08289ab02c9 0xc5c5f380dd01b6 0xa0c6cb4be7862a 0x7740eb823c9b2f) (w 0x34540b78d849b4b 0xc54189893510a6 0x2bfc1b94da797ce 0x2bfe0b7816686e7))) (q (q (w 0x22026d4cda701ba 0x143c2938dab8b2e 0xd5c1ef86f71642 0x6f443e847310ea) (w 0x1c406e863f0342 0x21cc6d382d3110a 0xe4415a83130122 0x21cc43b859d10fe)) (q (w 0x4b405a812f016e 0x36a46d380dd0122 0x4226d6c31317ce 0x48c0228daf8192) (w 0x63c40283410686 0x224043815b1b5a 0x2f9c1898da9011a 0x369c06e82cf0596)))) (q (q (q (w 0x9464a8dae9b53 0x374165863d02b6 0x4b40988a671b4e 0xc5c5f389790246) (w 0x369c06e8aff1b52 0x4b443d80169b53 0x36be0468a689b5b 0xa3c06e808d15fd)) (q (w 0x30740988a31062e 0xc4c6d4819f1b5a 0x37416782cb17ce 0x2dc23942cb9b4e) (w 0x28c60788a6901e2 0x173a5f3c1bd0125 0x29542654da78e32 0xa346d34da989ae))) (q (q (w 0x35a421c8da905c2 0xcd41a283470702 0x4451c82cb08ea 0x6f423981d70242) (w 0x4cc07882a512f2 0x36b64bc85a31462 0x88c3198bc1110d 0x307443f88810442)) (q (w 0x172418987df10ee 0x167411e859708e6 0x31bc14189791b4a 0x4840998dad056a) (w 0x28c4008805900be 0x28c607882b70c7a 0x11cc05c823b0569 0x260c078808914d2))))) (q (q (q (q (w 0x253c2874a319462 0x28c44bc4c1d8e2e 0x10ac0b6813a9463 0x31bc0b4816708e6) (w 0x2c4bc81bb011a 0x28c60788a310012 0xf5a6d6ca4707b5 0x36940e24db18722)) (q (w 0x28c651889729b67 0x59c0b280ef1479 0x351a6dbca311b6b 0x22400d4d47825a) (w 0x36da00dc08d010e 0x351c00d816701e2 0xa2417b4db79462 0xbde6d282d90506))) (q (q (w 0x3c40ac8a3b040a 0x36dc51882cb01de 0xcc23a4a3b8036 0xc540b887989b73) (w 0x10e26decdb71b77 0x11d4239836717f2 0x165c17081710f4e 0xa0c17a8da50b42)) (q (w 0x29a40dd8b5b056a 0x5a409881351b7a 0x28c4165801b1476 0x8d417f4a3b9b6e) (w 0xeba5fcc26b056a 0x1e626dbc4a31732 0x21c5fc8dbd862a 0x28ec09680e902d2)))) (q (q (q (w 0x3bc6d04a3b9462 0x10b46cd8d2897f3 0x4d45808bf90306 0x5a2694c207040a) (w 0x2fe40c180e90472 0xb626cdca31040a 0xc544324dbf972e 0xd4c3b987169b83)) (q (w 0x3c453447738912 0x6418a88571b87 0x28c41028bf91b36 0x4b45348a3c90af) (w 0x1c5c4d983d6947b 0xe44433849107f2 0x21642cb841306a6 0x21742d1847308ea))) (q (q (w 0x81c51d863f1b82 0xad251dca311a52 0xc5451d4d298376 0x44c1028a3d1a52) (w 0x28c442b82f502b2 0x23418a89aa90af 0x351c6da89ab8456 0x3c46d781669477)) (q (w 0x81442b8d471476 0x260c17b48579462 0xb6217bc1310112 0x215c4d58da51b2e) (w 0x10e26cdc2cb1462 0xd9c23985491812 0x11d417085a10b2e 0x365c6d2813504da))))))) (q (q (q (q (q (q (w 0x29a40468bf91a52 0x215c17b8d9b01e2 0x217217bc2cb1462 0x3a42394d9b862a) (w 0x2e417f4daf85ee 0xbdc0968daf1b6b 0xd4217bca3110ae 0xc5c1474425884a)) (q (w 0x4b46dc8a6890af 0x28c415282ff0262 0x36be17b893501e2 0x135c6e2c5930821) (w 0x29a4040808b066a 0xd2c2238475005a 0x321c5ad8439068e 0xad451882f102d2))) (q (q (w 0x371e17b893501e2 0x166425083c915ed 0x65c18884b90b3e 0x2d4a1e4c2e10326) (w 0x215c23a83070a2e 0xa0c5ad83c905a2 0x24d416582b505e2 0xfc41c1881c8793)) (q (w 0x215c23a830716a6 0xad41418b5b05a2 0x2c9c250481d926a 0x64c0cb83110972) (w 0x5b41e4881d05c2 0xad417882831472 0x29a21e4c9350596 0x207607880810106)))) (q (q (q (w 0x58c6e384210791 0x3c415a82f102d2 0x11cc17b89351462 0xf2617b893501e2) (w 0xbf25a9cd1b14d1 0x28c46d783c902b6 0x58c0988b528793 0x3c46d78c870792)) (q (w 0xf2651882f7126a 0x18f421c83171929 0x3c45ad8c87026a 0xf244c18473126a) (w 0xbdc49a80f11462 0x4d417e43c99b5e 0x16c0168a6896a7 0x371e07884729b5f))) (q (q (w 0x9ac6cf8a9910ad 0x4b464381d7126a 0xbdc49a8dc701e2 0x36bc23a4d9f9462) (w 0x24d41e480f102d2 0xad26d7cd9f05ee 0x4c417a8a691b72 0x3c41e48d9f1b5e)) (q (w 0xbde17b8a31126a 0xbea1e4c02d02d1 0x34dc60b4a3184ea 0xf2607783c89b3f) (w 0xf7a6d7c5230b49 0x28c254bc63f152e 0x2c1c4604a319532 0x37262ec890a960f))))) (q (q (q (q (w 0x372e3d985d90f5d 0xbf26e6c5d911c5 0x373e098816500b6 0x16446e8c5930e39) (w 0x13645ae84ca9ba7 0x59469182fa9bab 0x375e2f686329a47 0x348a6ecc4e310c5)) (q (w 0xf3c2c64d239b9e 0x24d44d581649b9f 0x377618a88629bb7 0x1f726efc3151a11) (w 0xfd426e4de1862a 0x1c5c4d983d71bc7 0x21641ab8391091a 0x18fc2d085a31bba))) (q (q (w 0x4d442e859d1b82 0x24d40898a3b10b6 0x28ec25284d89477 0x1e1a51dcddb062a) (w 0xc5443647878bae 0x28ec09681649bb7 0x445778db69bcb 0x379e11c82fe95df)) (q (w 0x24d46f28a3b025a 0xd141a384ca9bcb 0x379405881629bd3 0x136251dca3b025a) (w 0x373c31a4de59bd2 0x35ac1904dcf8c66 0x102420683509ad7 0x37b629385ac9bd7)))) (q (q (q (w 0x18da6f7c5410b75 0x15044eb4df193ae 0x37d620c84d69be7 0xa2430b4df78bee) (w 0x1c3a6fcc5f90c72 0xe442464dfb8d4e 0x325e64b850a9bfb 0x37fe61a800b0669)) (q (w 0x275c57d4e018872 0x6cc0c482609c07 0x29432c868b0d5e 0x8c417382eb0042) (w 0x1b3c4998949045e 0xbaa0c4c1f10642 0x24cc4a482310096 0xc840c486cf0367))) (q (q (w 0x7c40d9418983e2 0x9860f885528367 0xd422a9c6a90cad 0xe44e746a98a76) (w 0x664187403b8076 0x15a43c4430d861a 0x167c2a4430f8c8a 0x105c66846af8b2a)) (q (w 0xc6c08e8ba08f13 0x2e86165810a8637 0x3816442847d0f79 0x381e435847d0f75) (w 0x38263db847d0dc9 0x23407681bb0069 0x39c6ce8cce9c17 0x13641c28cd69b3b)))))) (q (q (q (q (q (w 0x9da66bc4dd16ba 0xa1c2e48e0d8172 0x38462b481569c1f 0x384e1a3834b0821) (w 0x385659a8b2d09ae 0x385e09781330301 0x269270cc287055d 0x26b43124e1b94d2)) (q (w 0x11bc1c18be8935b 0xabc05882769c3b 0xfd426b4e1f8566 0x388e1c380449c43) (w 0x105c6658cc10b89 0x4c40968e1a9c4b 0x186a713c0f11306 0x29c2714c46f0706))) (q (q (w 0xc5442c4a7181ce 0x138c4a884909c57 0x228a4a8c63f0722 0x105c1ab89510b3a) (w 0x2e6c0de88a90db6 0xce42d1888b1a2a 0x6040c389a5062a 0x4c4519812d147a)) (q (w 0x5a451ec1a10226 0x38ae2d18e2a9c5b 0xbec17e82051a6d 0x38c618a885a9c5f) (w 0x13c2719c17109b5 0xcec38c44f18676 0xde22980368e33 0x35ca66ec33919b9)))) (q (q (q (w 0x2dc6c74d738896 0x163e280858e9b1f 0x2caa6bbc0f11aed 0x191c4d74b2b8672) (w 0x2c7e3228b1e9c6b 0x2b3a414c0171051 0x191458a4acf8c86 0x332e2668cca962b)) (q (w 0x34a24d5c9ab1269 0x133c3c24d2981e6 0x31562678c548f0b 0x35fa63bc34918ed) (w 0x19246f64d7f9306 0x38e64f68ba29c6f 0x329a5f5ca6b17d5 0x2c6384ca7869e))) (q (q (w 0x2afe1898abe98e3 0x340256bc64515ad 0x2c0464f4d018c9a 0x2d1e0bd8b46993f) (w 0x335a575c31515d5 0x4bc5774cd789fe 0x2ec62678bb095df 0x2ae2601c6451805)) (q (w 0x19145c04ab98c86 0x2a363238a8c9703 0x29625f1c4f917c5 0x13346684a59899e) (w 0x2f3e27c8bce99a3 0x259a67ec64519f9 0xc5469d4967862e 0x35560bc8d549a77))))) (q (q (q (q (w 0x2f024a2c64b1289 0x27b462f4bc18c9a 0x252e18b894a98bf 0x2722593ca39164d) (w 0x67c41449c989a2 0x33362668ccc9053 0x2afa179c4bf05e5 0x191c4e544bf8c8e)) (q (w 0x31260088c48957f 0x1e7a575c64d15d5 0x1334526479f899e 0x202e268880a949b) (w 0x259266cc4d119b1 0x191c4ab4e3b8c8e 0x1e26266878892af 0x252a3c7c4d10f1d))) (q (q (w 0x87c2c6494b8c9a 0x18424b83b09c7b 0x362643d8d889c7f 0x39064af85ff0b9d) (w 0x221a721c1bb18dd 0x1c456a4e45951a 0x2f4e0048bd29c8f 0x15ac4e74e4982d2)) (q (w 0xd5c2874e4b8ada 0x393e39384e89c9b 0x9da728c3911015 0x2c5364e53816a) (w 0xa141584e5584ee 0x396619a84749caf 0x333a72dca0b1629 0x9bc15a4e5d823e)))) (q (q (q (w 0xa1c7294e5f81ce 0x1b82729c1690562 0x2a542344e61811a 0x18fc31e83570a4e) (w 0x1da62528768952b 0x398e48385271235 0x31460738c51199d 0xd2c223841109ad)) (q (w 0x3740b14e65868e 0x39a628e85ce9ccf 0x602735ca6d0565 0x25fa736cd810376) (w 0x149c48b497f810e 0x5c3724e6f9206 0x39c647c800d0026 0x3c4d28d771471))) (q (q (w 0x234c2ec88d69ce7 0x39de1c885569ceb 0x11ca73cc2f70561 0x9b46c94e7b8892) (w 0x39fe20b85be9cfb 0xdce2c383731945 0x23f2657c47f195d 0x3a0647c88f70bb2)) (q (w 0x162c741c06f0451 0x8f415282f88b17 0x4c00b81869d0b 0x20a2743c4fd001a) (w 0x5c0c04e8984c6 0x3a3622485fa9d17 0x3a3e3d783f91181 0x3a4648a85d91221)))))))))) (q (q (q (q (w 0x21aa749c5250c39 0x216a74ac8690bb2 0x112c6394e079c0e 0x3a66293860c9d2f) (w 0x365609b8d9505f5 0x50405d80bd00d5 0x10ac2e641438286 0x3a762158be49d37)) (q (w 0x323260dc3a91835 0xc1417e4c8d9416 0x194458f4e9f9d12 0x29cc58f4651962a) (w 0x3a7e74f82fe9d43 0xac2641cc830ac9 0x3a8e1368c63005e 0xbc0db8e890561))) (q (q (w 0x3a9e2eb86329d4b 0x3aa638f8d8f0c69 0x13ba755c52518c1 0x33266e78d911992) (w 0x3ab601580290565 0xfca757c3850c35 0x98c2fd4eb186c6 0x1d6c2864eb384da)) (q (w 0x2be05782fe8eb7 0x3ad666482231b21 0xac275bc4171391 0x6f41574eb981d6) (w 0x3af64fc8cca9d77 0xac415981b91d11 0x122c3c386269d7f 0x25045d587770f0f)))) (q (q (w 0x17940c5493b9276 0x149c3bf86249d83 0x1dfe2b486450bb2 0xa7a761c5e117c5) (w 0x26b42e04ec584b2 0xb341688e86935b 0x191c12c89ac9d8f 0x17ec2248be4935b)) (q (w 0x3b2618182fa8bf7 0x2c72602cc051775 0x1f3258ec05f00c6 0x16542cd87cf173e) (w 0x1f5431f863b094a 0xecb8972 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,96217066496016),(27,14630510679),(29,16617053857904990317674203731435069449),(35,900821640501395593),(40,60154260313955814260865013033078472780),(53,16616688715103144019930474951534026758),(74,16712106089),(75,76473745663678469648367830),(83,916177787583101432530488442964),(84,66498742218954119836795020),(87,842270998262898835),(99,1053937981860438159),(108,842274297670213779),(127,981902380403392607),(148,1094495670428213395),(161,386577386038278509654456906192164514570246),(163,133604085973038),(164,9187577560622870315190),(170,4722929494952654798910),(171,4612208498113818263615),(186,131955691208861),(187,80273610948643),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,174243515532930815652743316843798959874082),(197,14905419600110310195234),(198,873791246241448070),(199,873793445264703622),(200,873797843311214726),(207,107214464712872),(216,10846928735012546469894),(217,15237492524133038546955),(224,819750800968704134),(225,16242229475),(226,55012618834602977764950150),(233,15532626915213766344712),(234,828762948696940713),(249,2170465435547780508135207559380998),(250,10994520702001000833034),(251,10994736874783114616842),(252,10994736881380184383498),(261,837765199746654363),(262,1053944579064430763),(263,1053937981860438154),(264,1053944579064422538),(268,113643491624267574021652505),(275,6774919088359350094984720541106190),(291,797232803033186448),(292,131953275027600),(293,968389382633021643),(303,11289668611578937106450),(304,13355929156955920621615),(313,73450582456316567458594962),(314,1089971177462849682),(315,1089973376486105234),(316,1089973376620322962),(317,282280554205729115229634494482),(320,15532680958410100195348),(327,810743601982406702),(333,918844286824349742),(355,174245343505405999321106430852466142068770),(357,12416393279),(366,136351858475160),(367,4722645736836022190094),(370,7505387856700126030729720984199195),(377,9335110971468977643707),(379,14429921343),(390,138551150198940),(391,1121497470674542699),(396,1414162722278776874),(397,316941063208429071974319644701),(410,1035941177416278150),(415,14794739153262386675778),(429,12027664488512367419398),(430,12027736550504451858438),(439,127008022913159),(440,1035945575865450695),(441,76473708765689468830515373),(442,1035945575462789254),(443,1035945575865442438),(460,12175256455500821782538),(461,12175328519691929477130),(462,73148129640483477639520461),(463,24763949112),(464,129207314784410),(466,95663820357678),(469,1053962173398221003),(470,981897982156300426),(471,1053955576194228362),(472,1053962173263995018),(475,12322848430735546228806),(481,126941195970631135958482956),(484,118210855911559),(496,833265998702715032),(501,87970997739655),(502,66196621656182437750923407),(522,2028466291749516060052333485178886),(524,1085492868750647490),(525,4464621029226829242393),(527,14429634631),(530,68916704768357243050016915),(532,990912328840200339),(537,1089990970954121427),(538,981902380739747986),(539,1089988771796639890),(540,1089990970819895442),(546,1049465171377447046),(550,121508115734677),(558,114906549256287),(559,10478165015062468829203),(607,68723436503066),(617,1783477685281538126),(626,194620672491619),(627,194621209362531),(628,194621209395299),(630,1135043461982863572),(631,1117027414004367540),(632,16242262243),(655,73450766883216111613165715),(662,13208413748962376736809),(666,13282160193960348811304),(667,13282196226605859799080),(675,1117024664621465768),(676,1080992019110232232),(678,2454451368833296749082463522988054),(679,990912328303329419),(681,11326751249810657181730),(700,13651113095330943262770),(701,2271899778577775247328590166507564),(702,13429788193594314162220),(709,343044507442768502263795587876567878074506),(710,1080994218401956012),(711,1135037413930541228),(749,113643749955256794804297784),(756,13724936101522781667380),(757,921139219441970303187357958226),(765,9298262528113656627335),(766,1135043461982617785),(767,1135043461982617780),(768,837771247731761298),(769,113809252540462),(800,237503102304318),(807,14351864145614343323654),(808,563012083009683536),(809,14499438098204019736582),(810,14647012050793696149510),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,309519165923816336765191839770),(816,833265998635532440),(817,9187577558973267345608),(818,1562783159517790234),(819,3547451),(820,599232498668646706283597455382),(821,3252489),(822,3318031),(823,3481873),(824,3547409),(825,3449113),(826,3514649),(827,3547417),(828,3416349),(829,3547421),(830,14499591230488700059682),(831,14647165183078376472610),(832,128452205509045803070726161),(833,15385107005820423782420),(834,96218006110347),(836,3285287),(838,3350823),(839,14499591248083033849922),(840,3187043),(841,2028384577127457100133599765872650),(842,3219755),(845,3219763),(846,1445689568400818190),(848,37782916841616125547216970),(849,4722789855322632962086),(851,3547439),(852,75264229494205887253414082),(853,14647165200672710262850),(855,128106997809320),(856,14942313105852063088706),(857,80273610948675),(858,113812540940383),(860,111225898279994892151971879),(863,3547447),(864,851282596168302748),(865,1026942225773822146),(866,1418697662014308402),(869,1103514963975757970),(870,80273610948709),(876,576522881690370110),(877,1035908187906162790),(878,2028448957264014187361744988487686),(879,1089951383434608754),(880,1080944184179867760),(881,702641815480746012),(882,1116972981198831736),(883,15052993570294320398402),(888,1053922586415644778),(889,3023183),(892,1053937981860438171),(893,3514703),(895,3187027),(897,125903880405126),(898,2810177),(900,3449175),(902,3514711),(904,120960977158227),(905,38690090848697359413002296),(908,1859759),(910,15705358563),(911,136355885244595),(912,136355885326525),(913,175930249535544),(916,14765629643),(918,2941263),(919,9335174031210079281335),(924,3383659),(925,3416427),(927,2974043),(930,136128068501605072126751667825461067702278),(931,13466573562360965169186),(932,3947882487389488365582),(936,24764219454),(937,981898531844653194),(938,13614120515346264375370),(940,9335151511563212128460),(941,35063091988392191935791142),(942,3449203),(948,10738180177),(950,14056963983500848717912),(951,3088753),(952,1139544858761240749),(953,492728548786953075409384194062),(954,9003105606939157643476),(956,38689094629935189986885658),(957,100616052613262),(959,37783396492999086157127775),(961,69521315270136494028292290),(962,100949254004974105169363023),(963,63145348115199028455494670217797918746),(964,34760011924705551143452694),(965,118209178165311),(966,1679563),(967,284758853980834210783664201807),(970,15975560445464823652402),(975,38689574245281106435366974),(987,684627416971264024),(1004,2842959),(1022,11584965139944509423645),(1024,819735405792378934),(1026,837749804301860922),(1027,136905574195409),(1028,837771247530205330),(1029,284757342233196325944452268046),(1031,927821796849270862),(1033,963869287847886934),(1035,981864992377716826),(1037,120406590775438),(1038,968374534997680271),(1040,29059186750),(1042,824256598411174023),(1044,1026919683100868776),(1045,3505291234010257047581),(1047,7896026202252887867535),(1049,1134987379708313724),(1067,810743601982406719),(1100,1035943925054292115),(1166,133605361377478),(1167,196819561537603),(1168,196819561537571),(1169,3383655),(1170,2941249),(1171,11179006162634902126614),(1172,2842945),(1173,846779546229465235),(1174,3547457),(1175,3449209),(1176,9335174031210683580598),(1177,3383599),(1178,12215238719),(1179,1135011022027186332),(1180,1396182408629731366),(1181,4929066279031579845472555744346138),(1182,190773858123838),(1183,227057741840443),(1184,227057741840446),(1185,299616552599009877521965965362),(1186,36574175471422335722242073),(1187,133605831188693),(1188,3383611),(1189,4464621029226359226415),(1190,544999332492329016),(1191,3481959),(1192,19109822912278910582534009236425588762),(1193,1445689568400850982),(1194,4722645736836022222862),(1195,563001634427650090),(1196,100615380738099),(1197,1094495670428688586),(1198,3023169),(1199,133605831123122),(1200,20335034430),(1201,8590704702),(1202,8590704699),(1203,70371898638350),(1204,1094477526137757846),(1205,1094478076094898346),(1206,4722645736836022222886),(1207,230906032275512),(1208,113810192146567),(1209,12483739711),(1210,11142315339769518088206),(1211,102266258841646),(1212,12483674175),(1213,8965991420966902775942),(1214,8043712770668483002454),(1215,11745280145),(1216,282280554095039643588122443794),(1217,118209782169742),(1218,2028466290842674116885172300431366),(1219,1139547611097219256),(1220,118211527385238),(1221,3023207),(1222,316946806196426614562297086022),(1223,38690090848700109802897464),(1224,127008022782102),(1225,427872754617073686),(1226,70375052918840),(1227,8389378110),(1228,139104596893867),(1229,2629947),(1230,4722645738485893709866),(1231,279253966913847318),(1232,1139547611231568050),(1233,14429659278),(1234,963850593868234838),(1235,7895994673756424421462),(1236,118207768854664),(1237,100065357193279),(1238,37783212025555599678201911),(1239,21475885115),(1240,1067423488820346939),(1241,3481935),(1242,120410282213530),(1243,16174882976),(1244,2744623),(1245,21476352062),(1246,1612413468148555846),(1247,3449143),(1248,3121473),(1249,25569525822),(1250,3383643),(1251,3416379),(1252,2170475350252355925755882562535503),(1253,21475885103),(1254,1135026967227105375),(1255,2028448957264014187371642338213922),(1256,8412710713539755106498),(1257,1139536063943426208),(1258,230906032537662),(1259,1139536064882999490),(1260,119861129502799),(1261,76472970769799890479005774),(1262,1139528364207104091),(1263,127008224493663),(1264,3481903),(1265,139103590367388),(1266,1026937277300465858),(1267,981902378725531702),(1268,125908712865887),(1269,963855541401804879),(1270,14765744323),(1271,3383607),(1272,11843088949288446083094),(1273,9150269659933791535126),(1274,777500098112323837167787294779),(1275,16980418780),(1276,3383639),(1277,73450877460088965743984778),(1278,176480206962750),(1279,100616052523143),(1280,4722789855322632929294),(1281,2810191),(1282,1117010367546572857),(1283,1040432131183337622),(1284,76472970792326687394119834),(1285,3416445),(1286,1121529910227468455),(1287,427874403951722522),(1288,576494841123717146),(1289,113811198787734),(1290,113810192154763),(1291,14315123807345938333762),(1292,16980418748),(1293,990912328639324365),(1294,27918336062),(1295,120407261913235),(1296,102815075868819),(1297,139104933011640),(1298,133606032556210),(1299,842270997189091467),(1300,28723642430),(1301,120409073827982),(1302,120410952876179),(1303,78624410157102),(1304,73146948904731627220058258),(1305,102814740168794),(1306,96217603424395),(1307,102816082477195),(1308,14430003350),(1309,102816552321087),(1310,56523739179596072250032191),(1311,8633918497494601515146),(1312,1139547611231699122),(1313,576494840318312462),(1314,120410952958099),(1315,3383631),(1316,3416411),(1317,2842967),(1318,34760011924706101771681818),(1319,1053958323832209555),(1320,136353804197974),(1321,1135022013384884302),(1322,139104933011688),(1323,2941271),(1324,284757342233196325944452268058),(1325,121508719665298),(1326,120960977551547),(1327,990912328639307915),(1328,8929260079443331440723),(1329,13208413754460270542886),(1330,1616862642554339408),(1331,783706608773414958),(1332,7932924192900087103622),(1333,16309330130),(1334,1035923583082487942),(1335,16711983288),(1336,102816686727315),(1337,3481969),(1338,3039567),(1339,13318846477486608433158),(1340,1860020734924242970),(1341,1508769654561849426),(1342,427872754080202766),(1343,3800457151938784780302),(1344,21475614776),(1345,3383667),(1346,3039553),(1347,118208037339289),(1348,136351858475181),(1349,209465555533880),(1350,563013731270246456),(1351,3121515),(1352,1035947775424774239),(1353,2842935),(1354,2454451367623817491130021256298518),(1355,227808473316528056540720521230),(1356,102816753819802),(1357,120409073909902),(1358,569517102317667041192079384590),(1359,3122240455364105195389349438561857214248787978),(1360,2028404384168011861222355525255174),(1361,644066977274781734),(1362,896316943107276935),(1363,3416435),(1364,2596457948433337590067969590444111),(1365,34760417784597621097512998),(1366,72544183090869442272026638),(1367,13651153631026661179442),(1368,15680214381902067785766),(1369,427872203720302614),(1370,427872204525608982),(1371,3505147113873774821390),(1372,4612231017210325745693),(1373,4722929499351238279230),(1374,136349642858551),(1375,21475860527),(1376,427874403951656986),(1377,9150422825756194070571),(1378,1121528812662317265),(1379,120960977617083),(1380,914333540640047243),(1381,93695551328666912121282582),(1382,29059186744),(1383,1711436585998639196),(1384,1711498159119638644),(1385,1117005962520502327),(1386,10335928343),(1387,37783101309053561691562010),(1388,113810192121991),(1389,257522660594037598166517596182),(1390,309521584070567438007828676663),(1391,316949224232528776009641082936),(1392,113643749955255696299327544),(1393,139102985822317),(1394,202868485767224),(1395,4243179011357148635162),(1396,28455206974),(1397,175929444196377),(1398,7302553858654636807934968194465862),(1399,1053962723153674387),(1400,7505387898412236316570225952514146),(1401,3481963),(1402,32644945066127222806798362),(1403,76473708765686722736128212),(1404,11585073226335566356506),(1405,5132066196407620016681475903127746),(1406,1657454963591094352),(1407,10268885134),(1408,14698438810),(1409,503637179181652529255754080857739783372866),(1410,2028463815567242959403672777801746),(1411,9298248997517256466510),(1412,1026941125456838816),(1413,16175038671),(1414,76473561182725833756418252),(1415,986403230916493454),(1416,16913399937),(1417,113643491664804369251631160),(1418,1711436585461702748),(1419,76169226528751006384357530),(1420,8043744287073070301279),(1421,118211393167510),(1422,1094495120404078731),(1423,1657393389933256784),(1424,3449191),(1425,113643749955257344492765209),(1426,936862535503896711),(1427,8412706207741305774230),(1428,1116994424494465176),(1429,1026942225236975816),(1430,9298280542513307353300),(1431,68312057283006301863329838),(1432,16711065705),(1433,16711614569),(1434,9298280542513307353309),(1435,14430126275),(1436,981902378188660782),(1437,8043744266731232739423),(1438,69519986937908557633470598),(1439,8486326530506415587462),(1440,125908712800351),(1441,4722929492203003412542),(1442,120960976511003),(1443,163425616307353245215308726278),(1444,16616688732438838669006218255830958086),(1445,1121529914053157077),(1446,1117012568180719711),(1447,8043708237934213775455),(1448,264948790558054204299589271594),(1449,120409141239978),(1450,981897980679020598),(1451,981897978665754648),(1452,134156726853683),(1453,1094477526070509718),(1454,1679520),(1455,119861130412127),(1456,125908444364895),(1457,7896134285344537362527),(1458,529900602397504649262940635231),(1459,1094477526070542490),(1460,117661570195551),(1461,1053959974374162527),(1462,963883579619401744),(1463,963883581632667694),(1464,1080981572138434655),(1465,4722789855323438333978),(1466,8929034874177625145458),(1467,8043744272225300602907),(1468,981902376712265752),(1469,124806851911818),(1470,15680308985535077670929),(1471,14020102025498287890461),(1472,4612194984015528943645),(1473,136905573867689),(1474,1080983771698561119),(1475,10335953035),(1476,1103503417425625244),(1477,601705055234623060131726942342),(1478,1139539913039519898),(1479,133603012305043),(1480,1094498968963555482),(1481,12550611091),(1482,139104597270716),(1483,16712106153),(1484,120410617782426),(1485,1094498968359362743),(1486,316941063208429076372567580701),(1487,4722929494952654897214),(1488,720660063086346303),(1489,70730278001252019864174786),(1490,175930249560120),(1491,24361566270),(1492,120409141239986),(1493,3514715),(1494,316950432973840416405763801162),(1495,13356005721448725102666),(1496,32342381650910976496230442),(1497,134702725243050),(1498,1040449725315375251),(1499,228707009282110),(1500,287236849347507371761057022026),(1501,1099011914909311159),(1502,233105055793214),(1503,8966176068551893532811),(1504,4612194984015260221469),(1505,209465555796030),(1506,14430027959),(1507,139104530301141),(1508,113809789468811),(1509,1445725857519599708),(1510,1121530463809020113),(1511,2535600817311215543840439949131810),(1512,4612231017210124419128),(1513,981886983818403975),(1514,824254399454986286),(1515,120960976576587),(1516,4612231017210124419097),(1517,1802393),(1518,9297942706013082640430),(1519,238052656529464),(1520,111611168899211),(1521,2535581007851665260734022372622370),(1522,14430126215),(1523,571990564581816351695794421894),(1524,8486470663288825381058),(1525,9298276039463033012434),(1526,16711614581),(1527,1941709),(1528,623996742240588306150480822446),(1529,8486331036855090659496),(1530,4722875446807511941176),(1531,9335151509363786055874),(1532,118209245298823),(1533,34760122474550209836146710),(1534,13208413754460270772294),(1535,950360688727310483),(1536,1121529913046130869),(1537,37783212016548400826384464),(1538,73450582312183786861117594),(1539,136905574195431),(1540,136904768659667),(1541,133602676686911),(1542,1139547611231781084),(1543,9335169527061367455956),(1544,103366642786331),(1545,9187577556224488276168),(1546,3039579),(1547,62266099870727869073277062),(1548,76473708765677925569274061),(1549,1058466323049701515),(1550,1562806252214992934),(1551,14430126233),(1552,1704081),(1553,1802397),(1554,1121529911972389045),(1555,544999332492328985),(1556,127008023134415),(1557,2744641),(1558,10738647179),(1559,14430027911),(1560,114852675792886373922201692),(1561,14429085767),(1562,1089990971021230278),(1563,8633859902864313901102),(1564,14430027929),(1565,1139544311555875029),(1566,1139544311555596466),(1567,1012658830855501803807421095942),(1568,127008023134409),(1569,1058466873409495179),(1570,76473192009122789901680778),(1571,1089975025887764626),(1572,8929066404873044705419),(1573,68916704772860842610278535),(1574,11437787504121840328726),(1575,8929215044004330766538),(1576,101167351988371),(1577,14020102025498824941675),(1578,103367400792108542938767439),(1579,1089990971021205705),(1580,1089998118048161993),(1581,1666447868389384242),(1582,70730278001249820706291850),(1583,599233709292125307270466224332),(1584,13577380161131920351249),(1585,1094477526137757862),(1586,76471531802160004332847150),(1587,136904768422005),(1588,15503908999),(1589,76171514204266813741146311),(1590,118210990096519),(1591,8929061901822569136274),(1592,1089998115900416135),(1593,623997044361407791260415721672),(1594,76171514204273961842016477),(1595,1135044011537342665),(1596,70126220951342272520593582),(1597,1139547610493149365),(1598,1139539913106481325),(1599,1139547609687875765),(1600,8929070911221921120426),(1601,1090000867967975594),(1602,9298280542513038762185),(1603,842273746773524627),(1604,136905506611381),(1605,1135041812513849533),(1606,15385706054944642015324),(1607,101713416273982),(1608,136904768413865),(1609,136904701305001),(1610,117109666349102),(1611,35063091988392191936053318),(1612,1062978719843696715),(1613,1094498968963268755),(1614,139104597278893),(1615,8412701700842472407194),(1616,1094478076094898330),(1617,1139544862318100653),(1618,73450729886136926427529384),(1619,1139547611030405333),(1620,136905573933257),(1621,626472622208501129054197973186),(1622,1089990971021189321),(1623,20106601897586539520666268628722851846),(1624,133605092679827),(1625,1121529913046376658),(1626,133605092409491),(1627,133604757094517),(1628,1094477525197996179),(1629,14757656497436332810258),(1630,134156727894067),(1631,127008023109779),(1632,3039575),(1633,1666466560019677234),(1634,24898437182),(1635,4722888963654916128830),(1636,626472622208523650349258932396),(1637,12618090910408166268950),(1638,12618090910408166268998),(1639,100616052621459),(1640,27808651550416138681237526),(1641,1094495120404373705),(1642,139104932528309),(1643,134705812357280),(1644,264950301641537240492568870991),(1645,104575551798932480008347677),(1646,116009685147786),(1647,1139547610829095133),(1648,118211392749703),(1649,2974031),(1650,7584071742),(1651,846779546028163211),(1652,463036121841916483860019986446),(1653,10537353366),(1654,1116992766971658265),(1655,13577380161132188786705),(1656,1058448728716075162),(1657,22482518072),(1658,873792346357121158),(1659,4722929484504274264120),(1660,175930451370009),(1661,175934075682944),(1662,1711436585461456925),(1663,1058448728715903115),(1664,563012083009585211),(1665,1026942224498704541),(1666,120410617757883),(1667,102816485294234),(1668,819754099772031030),(1669,1139544860908757171),(1670,120960977551507),(1671,10537353358),(1672,12550643854),(1673,23287824440),(1674,842273196279382070),(1675,1445712661903589414),(1676,1121529913046163637),(1677,118207567487111),(1678,118208238633095),(1679,103366643761299),(1680,968382784556294282),(1681,7158183480144327557271),(1682,25569255480),(1683,120409074057386),(1684,968374537145409671),(1685,52230762151962),(1686,4243179011357081280534),(1687,5571434676448194387993),(1688,1135011021960085660),(1689,1135011021960126620),(1690,6899906535768877908119),(1691,873796744135131270),(1692,8966135548799832473746),(1693,576490991423528982),(1694,981902926401323098),(1695,11142315339769518088230),(1696,113811735707783),(1697,427889797047304217),(1698,986403781007851663),(1699,118210050654355),(1700,5608490317826732245016),(1701,916151799293568587393648967730),(1702,120407261823115),(1703,69823878766432928203858114),(1704,1666447868322136114),(1705,599232499111764944048062873734),(1706,2089335797133173826439968242941962),(1707,13651113095330943262802),(1708,13651113095329265180727),(1709,9298249004114326233178),(1710,3800457151938784780310),(1711,1058470170803388525),(1712,93695994050526330485137446),(1713,15369625702),(1714,599232498668646706283530100758),(1715,38689574110155523683115046),(1716,128107534688406),(1717,4722645736836559159334),(1718,32342566145363964701524006),(1719,11142189238979146334225),(1720,1121530460318908568),(1721,134706416558269),(1722,599232499111764944048062873743),(1723,100615448510550),(1724,73148092724475682144600210),(1725,599229175598864247485581377675),(1726,963870386017198219),(1727,824243403734728790),(1728,873799495061913738),(1729,1360178900847943722),(1730,96218006102151),(1731,12802463769505168965646),(1732,837768498281513018),(1733,103366643761291),(1734,1139531665762648237),(1735,133055739748507),(1736,9335169527061367193780),(1737,9298276039463032791218),(1738,986399381686542483),(1739,102816753819818),(1740,76473487157030168680571050),(1741,119858981978175),(1742,100616455323795),(1743,510089935692546072168654520454),(1744,96217603424391),(1745,120410080493661),(1746,833262149740863630),(1747,1099011912761753775),(1748,616567590367932117104318840988),(1749,102266326351930),(1750,15237433987234829778958),(1751,594281949577737164738304262310),(1752,100949253964441708053258310),(1753,55919534564749182701256838),(1754,950362337122140307),(1755,8634062630277010899082),(1756,118208708395143),(1757,100066363170832),(1758,100065222320144),(1759,9187577528733475963032),(1760,128655075131455),(1761,968374534997622918),(1762,8523337127639322787984),(1763,14430126263),(1764,8929278042715825545322),(1765,9298248963432396005392),(1766,8929205985121787617370),(1767,9335151511563211866284),(1768,16175153379),(1769,1974499),(1770,1135026967093182620),(1771,1139547611231781052),(1772,8486321992267675230262),(1773,138550679928895),(1774,126456051843135),(1775,819754099772031039),(1776,100066027626524),(1777,1310801),(1778,1135026966354985116),(1779,842270998598467727),(1780,1135028616763613340),(1781,1026937277300359313),(1782,13577380165530571079783),(1783,9187564045973885362352),(1784,9335115476166841483452),(1785,76473745654669621260427458),(1786,1085492869287542978),(1787,76473745672688417816412354),(1788,9335174027362191507637),(1789,2810159),(1790,104576031423286146071388186),(1791,599232500292500700848029499539),(1792,599232500292500700848365093064),(1793,626472924366164552816489201858),(1794,9150422813659485626426),(1795,9150548930945954291766),(1796,74959009283906837427200087),(1797,891813343278465159),(1798,1089987120784113843),(1799,134704335896755),(1800,4612208498113751154751),(1801,1080981022584717456),(1802,623997044361407792359927300240),(1803,986394982230483078),(1804,1103483076057931942),(1805,6752183951195412414550),(1806,8597218684474540802242),(1807,8929061902373466046630),(1808,1802321),(1809,941344690761965702),(1810,284755831186615783449415794710),(1811,7932942225440269975638),(1812,1121514518809747640),(1813,100067302817855),(1814,56523739179593322934091839),(1815,58639839069350577686372486),(1816,117659958689855),(1817,14765654161),(1818,21475860539),(1819,1657391190910009447),(1820,8634067138824709456076),(1821,8389378107),(1822,1080994218401956011),(1823,1053963822531436699),(1824,9298276039463032750258),(1825,73146875099735434166681735),(1826,76169189346985196430770232),(1827,10334953487),(1828,8043618171440029876359),(1829,18777556488058129388781529378379333666),(1830,13208337187767973437478),(1831,224308023345251),(1832,284758551601751309691831050254),(1833,74055635513298410416554126),(1834,599232499111751435999570624679),(1835,851281496925184150),(1836,8486470661089399062662),(1837,1878069771674411100),(1838,100616052646035),(1839,133602945056915),(1840,8855225365589321138288),(1841,9298276032309361516649),(1842,1080981022718935184),(1843,100616052621465),(1844,1099011915244781735),(1845,69520023853914703256535174),(1846,7158165463547801387146),(1847,9150675058121249792105),(1848,1116991675178483832),(1849,878302542450212950),(1850,9298249001915302977622),(1851,13355924648408021327914),(1852,968374537145204799),(1853,134704604553366),(1854,76171477315281164759933111),(1855,13651113095330339184727),(1856,1135043461781430389),(1857,4787153802823830210221431613161610),(1858,465521978879489530049099808910),(1859,124806650757288),(1860,8412557571359201657000),(1861,564559297457987292910505246854),(1862,1135041812513841332),(1863,8929151952371149840465),(1864,9298249016208954138736),(1865,136905573728361),(1866,9150675031733708955702),(1867,5111783788315420822729689170419912),(1868,113643749955257346237980728),(1869,1099011914909573335),(1870,133605361377415),(1871,68915671624569631903293594),(1872,1914098568693375056),(1873,1094477526137757831),(1874,68915671629080378624761991),(1875,139104060145781),(1876,76473708765672976156090523),(1877,13577853047339735441425),(1878,101167351849095),(1879,136903225057464),(1880,7674777890850203615367),(1881,9298262511619103187123),(1882,626472622208523650349258932401),(1883,2332742055024220950795652145274959),(1884,968375087236792467),(1885,1040432681274720431),(1886,15237528568874922598422),(1887,69823878640316744065187990),(1888,1000293335139089261252850286626),(1889,20771560760823302971371713670494355490),(1890,93695994050526330485137430),(1891,1121521114201645228),(1892,1139513522210095258),(1893,8154447282707670753304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed45c085950f9d 0x3b2c3e384dd02da 0x3b342cd87cc9d9b 0x3b3e55e8a8c9d9b) (w 0x288c55e4ed18bb2 0x1eec0d58993056e 0x2c6c3dc80cb01e2 0x275c5bc85a3195a)) (q (w 0x1f247658ecd0faa 0x3b2e2cf87cb0f82 0x1b6631f863b0db1 0x112c33187d30a4e) (w 0x100420189e50f9e 0x167c3e58ecb07ea 0x1f4a765c7c10f92 0x2aec3e94ecd9da2))) (q (q (w 0x18ec2528383166a 0x12dc25a83510c7e 0x12e43ea87c10f92 0x1f145ab842b0fa2) (w 0x2aee76587c309a2 0x1b62766c63f1d99 0x14943e78ed187f2 0x1e447668b2d18ee)) (q (w 0x3bc3dd8d49170e 0x1f4455d847501e2 0x12d41a884950856 0x2d5c25b84b90faa) (w 0x13443e287c10f92 0x2aee2528ecb0f86 0x175c766c2b71519 0x1ee2769c6150c36)))) (q (q (q (w 0x1f440d58e9b0e32 0x3b3c2eb85d913e6 0x1eec76987d30c7e 0xe0c06580f10f96) (w 0x2aec237847306ca 0x12e43e283510faa 0x2d5c26884b5096e 0x1f2431f8ecb0f86)) (q (w 0x35223e0c4a50f82 0x1eda55dc45301de 0xbb26a4c0e701da 0x126c08984130d8a) (w 0x60a176c3130942 0x203a362c017001a 0x22e400b8013001a 0x22ec0d588589d97))) (q (q (w 0x25de4bb83a49d9f 0x319a76ac4e31d6d 0x17b430b4c678a4a 0x21dc72888749daf) (w 0x394643f888310fa 0x214a57ac31315e9 0x1aea76cc313063a 0x6ac12c829d1562)) (q (w 0x8447414ab1863a 0x3b6e12c887e9d07 0x2b6a76ec07b1181 0xc4c6b04adb8356) (w 0x5c00686da9ac3 0x2dd276fc8eb0026 0x26e41ed4b75802e 0x6ac48249b98462))))) (q (q (q (q (w 0x4546aa4ee190d6 0x3b8e21584729aab 0x2dca772c3811239 0x2b9471b4b738626) (w 0x345e68b832095cb 0x24e428685d716b1 0x24bc4df8b210c1a 0x3b9e100896a96b3)) (q (w 0x3ba60b2802902c5 0xc4c05082570545 0xa8e0738e6c8143 0x186a6acc4171ab1) (w 0x5bc30c8eeb99ae 0xe1c04f80449ddb 0x140c27f8614813f 0xd5c1c888fe9ddf))) (q (q (w 0x2f2a778c3dd07b6 0x33da5e5c7230c8e 0x192c4894cf78c8e 0x15a41304ef38c9a) (w 0x3bde15f89949deb 0xcec19c834317d5 0xbcc2ce820a9df3 0x9b42e8420b8aca)) (q (w 0xaf44f88aea85e7 0x1c642af820e93e3 0x3bf61ab83dc9df7 0x2ca277fc16f09b9) (w 0x1d4c1f94b298332 0x1d4e4f2808f06c6 0x58a332c6650919 0x17470d4d239a46)))) (q (q (q (w 0x3c0e2eb8cbc9e03 0x390466e82091765 0x9b45cd896918c6 0x14d24b4ce7d1776) (w 0x16f470f4f058346 0xfde1fb833e9e0f 0x10f6242843d1609 0x592242c55304bd)) (q (w 0x2a0c5814553810e 0xbac5a285569607 0x2692582c9490e72 0x38b25a2cd77190e) (w 0xb2c5944f09846a 0x174c2b184a29e17 0x101426e45638862 0x3c362cb88d08ba7))) (q (q (w 0x3402545ca8b0c49 0x343c5bb4f0f87ea 0x44c5094f118226 0x252476282e90196) (w 0x3c4e12c831313de 0x5a278ac4031dfd 0x175c6294f178226 0x165c6d38a0b11a2)) (q (w 0xc4c44783230da2 0x167446788750c8e 0x369c0b78eea98a7 0x281415e87c5111e) (w 0x314e42d8c53056e 0x3bae2ea895f0869 0x354278cc4a509ad 0x35464678db709c6)))))) (q (q (q (q (q (w 0x44c0b480890b3a 0x3b141748b5f0196 0x252454189411e26 0xc4c19186cf13de) (w 0x216c46982590c8e 0x2fb44d64f1b919a 0x2344467856909c6 0xadc50285970b3a)) (q (w 0x21d442d88d31e36 0x26b662985a1119a 0x1e1e5058a490f0d 0xe761a584b70739) (w 0x34da629cb7716e5 0x36140b181650112 0x3c6c0898a109e37 0x934189888f02de))) (q (q (w 0x284643a8647135a 0x152c314821503ed 0x2e424f8db7094a 0x1a5c0468089134a) (w 0x32c32a81691426 0x45414e829f0046 0x204444687e716ee 0x44c126822b0626)) (q (w 0x23407a41f7809e 0x5b40b181650162 0xba4173811303ee 0x1b444f789491416) (w 0x1f1415e83230d9e 0x93442d83131422 0x7de43a8647135a 0x26bc367893f10e9)))) (q (q (q (w 0x1684466469790ea 0x28463258ef6935b 0x149c3068ae30b59 0x3bde3268f0c95c7) (w 0x26b2786c9e509ad 0x103c26f49ad89c6 0x1b0611286c089bf 0x2e5424f85d718b5)) (q (w 0xadc5118a0498b7 0x3c762f68da69e37 0x58c0b280d7134d 0x269e1898af881af) (w 0x235478e86c11819 0x23342cb88d115c6 0x7dc46b888f0b42 0x1b5453986d3125e))) (q (q (w 0x5bc3e282bd0646 0x21d4611831310b6 0x16746a888cc8d83 0x2ddc0b480890b42) (w 0x3b144d380cb0226 0x1b0446982591e26 0x1b3c4f789491506 0x5bc3e282bd0646)) (q (w 0x21d4611885b0626 0x27ac4ed46c189b2 0x361406b811316e6 0x234206bc88f1196) (w 0x24bc30685271bea 0x235450283230da6 0x23342eb85f30bda 0x223c46585a10c6a))))) (q (q (q (q (w 0x21d40fb88d70626 0x44c62d49db8d82 0x250478989a716be 0xc8c36789491506) (w 0x35a4f5c2590626 0x27ac15e87c502de 0x1b044ed88d304b2 0x21d40fb88d710b6)) (q (w 0x1b062f6863481af 0x258a06bcef701ad 0xc4c25c85a316be 0x35c0fb88d710ea) (w 0x271c4d340d79dee 0x21d471d88d683ef 0x271e69f88ce934f 0x1afc12b80a116e5))) (q (q (w 0x2a82050c3130c82 0xae40f781eb00fa 0x33dc11782330576 0x28418986410d4e) (w 0x8ba03ec6470356 0x19043538cf70532 0xa664ab83130c8e 0x195c39284e90a59)) (q (w 0x7ac00f864f0cb2 0x248c11782a103de 0x93c12b893313de 0x35ac16f86cf04b2) (w 0x6ac32383130e46 0x276e2cc88cc92af 0x2234464881112ae 0x235c46a8a050a96)))) (q (q (q (w 0x21d442d80d7107e 0xc4c4a9872292af 0x7c446b81ab12a7 0x139c13049eb919e) (w 0x196432b87250ae2 0xc6412c82570c9e 0x252439c81b305ce 0x254c36781a90346)) (q (w 0xc660f883130e46 0x28144ab88cf13d6 0x216c40888c9111a 0x21d406b88d7107e) (w 0xd6e1ea835a92af 0x13a428685110a5e 0x196c32b87250dd6 0xa8400f864f0cb2))) (q (q (w 0x93c12b89ef1246 0x1b3c0f781eb04b2 0x1c8c4a98d6b05be 0x6ac323831319ee) (w 0x196403b87a287ab 0x22cc119818b0ba6 0x1f435381ef03d6 0x223432080a10532)) (q (w 0x191c18988111192 0x323434f407d8356 0x2d7a050c313045e 0x232c78a8419096a) (w 0x5bc26c84dd111e 0x112c74986d88533 0xfd444788cb13ca 0x12d4757835089d3))))))) (q (q (q (q (q (q (w 0xa6446884e916be 0x2d7426e84d900fa 0xae415e87c502de 0x22341ea82b70576) (w 0x223c40888cb1192 0x1f1203ec54b11ae 0xa6615b82bd1dda 0x1f642d807d13b5)) (q (w 0x5bc26c84a50141 0x254c15b82bd0f8a 0xa6418c40a18c8e 0x233c0f880a10356) (w 0x2324446895700fa 0x20fc42d888f1022 0x1f643a88d701ae 0x7bc0d481a31691))) (q (q (w 0x393c29640a183d6 0xa6612b8b490cb6 0x8ca15cc1ab1add 0x13ac4e342bb803e) (w 0x13ac49843198626 0xa6415d82a087ab 0x7ac49989ef1246 0xc844b686cf03de)) (q (w 0xc4c40888c9111a 0xc4c6b381ab0c96 0x35aa14cc1ab0c96 0x96414c42bb8626) (w 0xa660d5864b0576 0x233a15dc17109bd 0x192c18985991ace 0x23545028299119a)))) (q (q (q (w 0x21d442d80d7107e 0x121c1e9839889bf 0x139c13085570ae6 0x196432d87250dde) (w 0x6cc4a082eb1692 0x255436789490e72 0x95c12c83130642 0x2842cc88cf0367)) (q (w 0x223426f81a90346 0x233432588111192 0x20fc46a8a050532 0xe6643a885b01ae) (w 0xf4e4668599119d 0x7c44ce42998532 0x192c18983990532 0x35c41f88d5140a))) (q (q (w 0x136214cc87510b6 0xe144eb43998972 0x5bc30a84d909ba 0xf5446744df8bda) (w 0x68c46681b307ab 0x22344b681ab0352 0x216c18988111192 0x14bc375835a8367)) (q (w 0x2d2432d850d0a22 0xa8418c80d1119a 0x7bc0f580a105be 0x95c52084e10366) (w 0x2044464888d049a 0x248c4f7893310b6 0xc4c19086cf1282 0x7c41ea88cc8367))))) (q (q (q (q (w 0x35ac17382578356 0x1b3c4a4885b0366 0x29020d9c3130642 0xc66468824d1ba6) (w 0xc6417382570539 0xc7c36789ef1292 0x137c3e281b30c9a 0xc4c44788cb1e36)) (q (w 0xa6403e885b10ea 0x13620d9c0d7107e 0xa664db825793ae 0x7c41e9431982de) (w 0x25246b082e70356 0xc4c18f86cf13de 0xd6e42d8259107e 0x12e43268b5f18a5))) (q (q (w 0xc6426c88d10992 0xaf43e2816f13a6 0x6cc469825906b6 0x216c43a888f1196) (w 0x148a03ec07d01ae 0xac206bc59909e2 0xb4440941b39b26 0x7c41734319859a)) (q (w 0xb9c052827a86b7 0x18ca13dc31305d6 0x1712173c28d0512 0x99c61e43d389c6) (w 0x137e4b0822e87ab 0xaba274c7470af9 0x2692142c2850512 0x4bc0998d771c86)))) (q (q (q (w 0x192c4d7452d80fa 0x192c49f86cf0a5f 0x261a2bec87511aa 0x174e44785870632) (w 0x25e2c88dd1012d 0x29e232bc1b51c3d 0x26bc03886cf1e22 0x7c431d831312ce)) (q (w 0x1bbe0b789dc8dd7 0x14ba375c6eb119d 0x3c323a3cded12ba 0x223c46586310bee) (w 0x1bac41f493f8972 0x1bae5af85a30b36 0x1ec0b281710f45 0x12fc4b3811300e2))) (q (q (w 0x233c0f884bf8c8e 0x16542c8883f1166 0x1e8a4a9c8d70b2e 0x12d426c49559842) (w 0x1e8c0b884dd1bd6 0xfd41fc895492af 0x167445988cf163e 0x94c14049558b46)) (q (w 0xf416185e70182 0x19ac33f86ab0caa 0xf041ec839b0dda 0x14a429581ad0a12) (w 0x8cc04d80990b5e 0xc4c03d83f918c2 0x291c49986d30c8e 0x1b543378a730d9e)))))) (q (q (q (q (q (w 0x7bc0f589571c6a 0x166445988cd097e 0x232444688cf0b36 0x120c44788111196) (w 0x1b545398955107e 0x134a01ec6eb1c6a 0xdec1dd84bf0d56 0x7c431285ad0886)) (q (w 0xf42b48b15163e 0x282c5398955107e 0x223471a86d10daa 0x1bac24186471192) (w 0x235c4d3895311a2 0x3394468403d90ea 0xbaa060c3130b2e 0x199c4ba80711e22))) (q (q (w 0x138c2ab87430d4e 0x25c1c881f111a6 0x174c45988cd119e 0xc4c2ca85930b22) (w 0x21d4463803d00fa 0x23443268964812f 0x15f4060883f012e 0x37dc318409790ea)) (q (w 0x223c46585d30183 0x1a5a129c4b900fa 0x15f412988d10c9a 0x255a04bc03d012e) (w 0x94e44788cb00f6 0x1e8c140c07b12cd 0x233c25c81f10576 0x164441f88b316be)))) (q (q (q (w 0xaee31d85970b2a 0x31841fa8e330f45 0x149c539837b8b62 0x14bc45988cd0daa) (w 0x234431d859b0b32 0xe6e37584b90576 0x22cc293875106f5 0xc4c2d085a3119a)) (q (w 0x69413d43bb8c76 0x24bc11784e30c1a 0x1b4c4998949160a 0x18c42eb89af0d9e) (w 0x149c3a385670ada 0xc4c464859f119a 0x7c431d807d052e 0x1bac25c83bb107e))) (q (q (w 0xe6c46782bb11a2 0x9ee43a803d012e 0x1e8c1e0c17109b1 0x9ec459896700f6) (w 0x233c1dd883f03e2 0xaec468863b0736 0x21d404b86eb0972 0x1ae4117427b807a)) (q (w 0x1b544998b0514e6 0x7c418989af0d9e 0x20fc46688cf0ace 0x168c2cf859b127e) (w 0x26b4578439b8972 0xc621ddc8d30a5a 0xc662f68ed7193a 0xeee2ce83bb119d))))) (q (q (q (q (w 0x313c1fa838b07b1 0x23342848ca709ae 0x25d411988cf0b32 0xc641dd883f04a6) (w 0x2a0c539837b0a4a 0x1b544998a470e72 0xe6c45989af0d9e 0x1bac25c827b11aa)) (q (w 0x21d418982bb11a2 0x25c31d803d00fa 0x25e75086d4807b 0x94e3fa85d90ff1) (w 0x9ee17d893705fd 0x105c15dccc50b85 0xcb4198846a8633 0xe6e5f685c286f7))) (q (q (w 0x18621ddc44b1d65 0x33b43dd43d99ae6 0xc5c3dc4443957a 0x67c00986c4897f) (w 0x14262f6877489a7 0x2dd2296c1ab1401 0xa043d2452f91ee 0x174e20b879e8afb)) (q (w 0x179e17f81e90501 0x1a8a32ac181055d 0x299a333c2fd03d2 0x3154423466b862e) (w 0x19fe420883d109a 0x113e055844f0191 0xcc4448879f1141 0x1a8e1268b728d2f)))) (q (q (q (w 0x1ae645a811d0fc9 0xc9c0d082b70565 0x259a375c2330d8b 0x61c775474783d2) (w 0x4c7448ec88ea3 0x24fe2fb8618926f 0x243232ac1850ca9 0x3acc30c49539586)) (q (w 0x255e3bb8b1492ab 0x61a4aec9290911 0x39324b0c71d037e 0xd5c288496d8356) (w 0x5400c86da933b 0x26b618b8ce4934f 0x271e45e8569117d 0x39c24edcad310b1))) (q (q (w 0x290a4eecd09057e 0x5c37049eb862e 0x273a500c013001a 0x281646c88151122) (w 0x2aaa521c3c70c6d 0x300a53cc35709c6 0x338c5d74aab8ad2 0x2b4e10d84d29587)) (q (w 0x21f44408e991109 0x2bc614885ce95c7 0x2be643989751179 0x2c1619b83a90319) (w 0x5c009800d102d 0x28064798a00802f 0x335200bc8db002d 0x1ec3d24b49859a)))))))) (q (q (q (q (q (q (q (w 0x271c4624b5d916a 0x23144e3862896e7 0x235473a862696eb 0x20a45204b7791ae) (w 0x25a6275896897db 0x243a601c02916b5 0x386a61ec88703e2 0x3a2a629cc6f037e)) (q (w 0x67e009819f001a 0x13bc2c484491c71 0x13ba2c4c6350c6e 0xcc5364c5b9cf6) (w 0x395470f4c8d8566 0x15a46e44ced97e6 0x3426004813a99ef 0x34fe19b83a70ca9))) (q (q (w 0x28526a8cb1511c1 0x2046a64a158242 0x19540df8d809a9b 0x35ae07683ea9acf) (w 0x35be40e80f102cd 0x1640498bb514d1 0x364e0978cce976b 0x305a6e4c05d0125)) (q (w 0x31c46298cbf016e 0x305e078847308a6 0x3c40b18bb502cd 0x1ec403d88c2976b) (w 0x32fe76e87ae98a7 0x27a6e8c3c71c7d 0xa4c227409f804a 0x113e0788e788527)))) (q (q (q (w 0x2aea6f6ce2b1269 0x3746a44abb81be 0xba618982e89a93 0x1ff2175c31305d5) (w 0x5473947fd8626 0x25d618989749bef 0x3bf2713c4531c4d 0x133c6d84e2b89a2)) (q (w 0x38ce3268c609b63 0x3012495c0b11255 0x19341934c0584c6 0x1d2618987489c7f) (w 0x2c32726c317064d 0xd246424b0d8982 0x393e1448e56990b 0x1a4a1b9c19906e5))) (q (q (w 0x13e42bd469382f6 0x199618986648af7 0x28221ec3310879 0xc7429640a182fa) (w 0x284618e8a108a5b 0x2b92274c4f909d1 0xc5c16f4ae58c9a 0x2b6e18e8ada85bf)) (q (w 0x3bc218ec31d13e1 0xd1c3a949f1899a 0x27d618989f48ea7 0x62272ac64d0649) (w 0x13ac2e64189862e 0x37de00c8df69caf 0x38fa739c3131d89 0x133c6fe4e3f862e))))) (q (q (q (q (w 0xd6e189835a9bfb 0x3892586c5f31619 0xc5c57244cd899a 0x1d4e004875295cb) (w 0x35ea105c5810415 0x39c0c1458180ba 0xd2c62e4e2581da 0x31766db8437088e)) (q (w 0x3c40ad8db91c4d 0x39ee22486309cf3 0x11ca745c4e30db5 0x29a2706c2b11c1a) (w 0x59c02c8c511d5a 0x1602628c0f102c6 0x12e426b4e938022 0x3a862528e209d33))) (q (q (w 0x1332759c3390b99 0x166c1d64ec589c6 0x381443a4edd9906 0x381608e87f890eb) (w 0x3bb643b84af0fbd 0x332c778c35711b9 0xdec4464ef788d2 0x233c23e87cc9dfb)) (q (w 0x1fbc08e88dc9e23 0x3c5613581849e27 0x1f2a003c0071975 0x94a65dc8cd08fa) (w 0x37343148625095e 0x388c0884dcd8c4a 0xff43584e2389ba 0x183407e860a9e37)))) (q (q (q (w 0x1d3c338892f0136 0x3f61fc8c610eae 0x39b40dd80891c4d 0x113c17b826b0566) (w 0x182e2298df701e2 0x127a3a7c3fb1e35 0x10ac5f44f1b8856 0x195e0ca86569e3b)) (q (w 0x367405b852108ed 0x3c40b18bb51ade 0x31041a8452198e2 0x31c625788b49883) (w 0x2fca78fc3e709ad 0x2f434141d583aa 0x3c8e25c849a9e43 0x314275cc26b1d71))) (q (q (w 0x3ac5164f2585ee 0x1edc164894a945b 0x1282793c6db0dc2 0x321a794c3a70266) (w 0x8dc5d94f2b81ce 0x369c73e8e4118c6 0x8de77c826d0e32 0x2efc38e8c051c81)) (q (w 0x2cf45ad4f2d84da 0x4c47964f2f84da 0xea41d385a49e63 0x9ac0758b3e9e67) (w 0x3cd618b884a81d7 0x3be40c38e7d0ca9 0xad405c8c6e9e6f 0x1b163628a629e73)))))) (q (q (q (q (q (w 0x2cf61358b3d190d 0x2eec775862f0941 0xbec17f871d00c6 0xc1c49b4f3b977e) (w 0x9b479d4f3d85fa 0x3cf40ff89369e77 0x3cee0088f3a926f 0xbfa79ec1231a45)) (q (w 0x9ac0c147478e8e 0x3baa79fc2fd05f6 0x48c3714f4184da 0x35dc5344f43825a) (w 0xb247264f45825e 0x24b449186c49e8f 0x260a362c7570e96 0x39c5094f498112))) (q (q (w 0x326e1378c9a9e97 0x3d3609681310dc9 0x39320b5c16b1ccd 0x39624fec31713fa) (w 0xf4a7a7c439068e 0x3d4e36d8f51882e 0x17527a7cf4f08e5 0x35ea7aac26f1132)) (q (w 0x2d4c79f80630022 0x339c79f4f579602 0x441d48d7a99cf 0x3d6e0c28c449eb3) (w 0x342a5ffc0b917fd 0x3cb479b4287850e 0x3cb62cb8b3e9a17 0x3d1622981331e89)))) (q (q (q (w 0x17527aec2890615 0x260a7afc0b5016e 0x3d867ab8b5300b6 0x1b24191895905d1) (w 0xdbc4ef42e98dae 0x1344507887292b3 0xad401e824d13bf 0x359c0768f63856e)) (q (w 0xdbc4ac81350b3e 0x3c0058009037e 0x394c30c49598226 0x162e186858a9ecb) (w 0x12e457d840109ad 0x3d94166800d0b16 0x242cd8211001e 0x9240058c6f036e))) (q (q (w 0x3b40478ad902e2 0x197c43d42118b46 0x23bc185863311fa 0x140442288f311d6) (w 0x8440ce85030336 0x25640898595073a 0x8462cd81250b46 0x257c24c89e51649)) (q (w 0x1c7400785d5056a 0x16b21cec9590b36 0x282c53986251662 0x15a419286d10daa) (w 0x18d22c5c63f0c76 0x12e432fcc9d0616 0x140c1ce4b258bda 0x25642cd871d0b9e))))) (q (q (q (q (w 0x21fc2c58886873b 0xe741268d2b1102 0x8446008595164a 0x3b4092859b0e3a) (w 0x2dc2108c9590226 0xe42c881d30a56 0x19645b582b70316 0x7c40f781eb0562)) (q (w 0x1b4c126825504ba 0x1e841928d2b09be 0x22ec439880d1182 0x1f0c0b888b71112) (w 0x68457f816709a2 0x18ec6378d75007a 0x44c00e800b0c7e 0x8445b780ed12b2))) (q (q (w 0x9760b88d6a84ab 0x12642eb8ad10ac9 0xe7631d85d50b9e 0x118403783b3153d) (w 0x1564288822908b2 0x1644124839d09c2 0x7bc18688c516d6 0x1f0c59281e903e2)) (q (w 0xb4c16682eb1d96 0x282c0d081b7056e 0xad415889491246 0x93436786d10cea) (w 0x1e8469589af05d2 0x22ec3f28873101a 0xf426888b71112 0x18fc31d8b6f04aa)))) (q (q (q (w 0x3b44ac81130012 0x7be108825d024a 0xf42688d2b10e5 0x7bc0dd82b5049a) (w 0x4d4089821101da 0x31cc5f78df083df 0x31ba108cdf506a2 0xbc415a42558016)) (q (w 0xd9c777821104aa 0x11d424a84210066 0x7bc07984731d3a 0x3ac20f7c959001e) (w 0x279426b89d71ba2 0x2e0446b800f194e 0x27a44ac8595170a 0x2b640b687e7118e))) (q (q (w 0x2c64047859b119e 0x7bc01b8b5f0012 0xba60b6816684ab 0x4ee00580090276) (w 0x135c22488070cc5 0x4ec5ad8d8f0872 0x3bbc019802d06ce 0x954079847308ea)) (q (w 0x7be005895903de 0x159c2ad8da30c51 0x164403782490452 0x282c0f48af90742) (w 0x1b3c3688ab71266 0x3934439830d118a 0x1344592800d049a 0x31bc15a8b6f16c2))))))) (q (q (q (q (q (q (w 0xf415b82cd05a2 0x3ab4015808d011e 0x58c0b4816d00e2 0x18fc31d80ed04ba) (w 0x9560f7800b0012 0xad44a4824d06b5 0x137c19281a10d9e 0xe760f8863f0c76)) (q (w 0xece25083e309ad 0x129431385df1d85 0x231445d84d7034a 0xde464288891182) (w 0x14942a485ad1c66 0x18ec2c88b711c2a 0x11860bc8b6d16c2 0x1266005800918b9))) (q (q (w 0xc1c24c859908c1 0x29cc11881e916a6 0x1b4436a89331416 0x341938a7d0d9e) (w 0xb445ad8b6f16c2 0x23404782b7059a 0x5a40388ead0056 0x18fc31d80ed04ba)) (q (w 0x26d212ac25503de 0x10841b383510f1a 0x3cc23984751dde 0x9560f7800f04aa) (w 0x245af808f1afd 0x118612a803703de 0x3cc23a802d1afd 0x7bc12a803708c2)))) (q (q (q (w 0x209457f41ef8012 0x106c69587c3049a 0x230c076859116e2 0x1f0a12ac1ef09a2) (w 0x1694046841b15fe 0x118626888bb16e2 0x11842cb839d16dd 0x21cc45d825516d6)) (q (w 0x7bc01e84d11186 0x277c01e425581da 0x6fc7b18d6688c3 0x2c004811304aa) (w 0x231212ac0ed001e 0x71c5ca86591d82 0x175c027811503d6 0x118455b82e10616))) (q (q (w 0x11f41268267129a 0xadc15a8c6f16de 0x2343e18b290fca 0x5b40388ead0056) (w 0x9540b1816902de 0x22dc4448873101a 0x18fc01e84d11186 0x3b40f7801d0016)) (q (w 0x956732843683d7 0x164425c8461893e 0x8c40f48b530622 0x393424c86cf1266) (w 0x2a645948b5b16de 0x3ab4015808d056e 0x5a40b7816d00e2 0x18ec0f5813502c6))))) (q (q (q (q (w 0x3b40f7800b0c7e 0x106c48441eb84ba 0x196648688ff0f9a 0x220443e841b0f79) (w 0x19d632c839d110a 0x4d457f803d0b2a 0x106c425495982d2 0x213c42387b90b2a)) (q (w 0x2bfc0f7859b12b2 0x23c0b48135007a 0x168c2cf80ed03d6 0x106c3ea41eb83d6) (w 0x116464b49599236 0x39f4751445588aa 0x277e74e81ea936b 0x231255bcbef181d))) (q (q (w 0x31ba568c8731a02 0x7ac079800b1b72 0x283c44349df93be 0x4d41e4847495b3) (w 0x7ae0f580f313be 0x1bae49686a70dd5 0x24bc2858caf0c21 0xff436786d31246)) (q (w 0x149c5fa8a8107f6 0xff6164863f0c76 0x3d0446984e301fe 0x74005871d1522) (w 0x23240f788d513b2 0x2bfc5bc825d0f46 0x35fc09d859b119e 0x2458c8b5f011e)))) (q (q (q (w 0x2d7c2cf81eb006e 0x108c62540ff83d6 0x9760078be508ea 0x3cc0f5813b1305) (w 0x133c45d413b81fe 0x33842d249d991ba 0x324efc0ff01e6 0x2ca413182f51b4a)) (q (w 0x4ec4ef8e6d1a52 0x2468d898315fe 0x3cc0f7800f0016 0x33845a049df81fe) (w 0x3fc07981eb13be 0x238426788be93bf 0x4ec6dc8b5a95f3 0x3cc68d80ff01e6))) (q (q (w 0xd2c21c4b1981fe 0x38dc2b38be51dba 0xbd419386d514e6 0x39e46c082b5056e) (w 0x2be44c181670276 0x338468d8b4d13b2 0x18fc31d89df1632 0x7bc007800b0012)) (q (w 0x277e07f80f303d6 0x2ca40db85f50019 0x3a8c5ad8bbb136a 0x3cc0f7813b15fe) (w 0x133c3d245f581fe 0x1c7468d85f4936b 0x2d022fac0ff01e6 0x133c6ad4b198b2a)))))) (q (q (q (q (q (w 0x2a145574b31960e 0x239c4718e4d150b 0x2ae43f24c4b8c76 0x312c26788c1118a) (w 0xa6c5f284131d52 0x9345a6863f0c76 0xd2c21c8be49897 0x165c01a83671896)) (q (w 0x98c178882903c2 0x360415a8b29056e 0x4ec0918e7902de 0x338468d898302ce) (w 0x2c0048b190bea 0x3cc0f581ef001e 0x277c2c889df01fe 0x1bc207fc0ff06de))) (q (q (w 0x18ec37088331862 0x7ae31f8e448277 0x9f4373806d0289 0x69408a89810cb6) (w 0xd6c11782eb00ee 0x243c31f8c3d12ea 0x1fe447d88af1062 0x2a3448387b310a2)) (q (w 0xf4233847903d6 0x1b3c4fc89491266 0x18ec19386d10cf2 0x7fc5b341158c7e) (w 0x1240098213022a 0xde43688a0b0276 0xd441a9832705a2 0x124c3e083f30bfa)))) (q (q (q (w 0x5c425284b9096e 0x135c0ac816d02ba 0x18ec15b828d1612 0x16f407f82970c7e) (w 0x279406e80e70196 0x173c2eb86b512be 0x45638e85d50826 0x128425c8a0d0bfd)) (q (w 0x2fcc70b81950326 0x3fc08a82af1a7e 0x173c4af80e70d6a 0x266c1ad41158e3a) (w 0x4ee48d8885157e 0x11f4193870508cd 0x51631f863b0592 0x19640a2813b109d))) (q (q (w 0x1f041f9861906a6 0x279420985c90972 0x22c5c884a30942 0xa9c01e8133074e) (w 0x454126826d030a 0x1ad4065871d01fe 0xfca08ac0dd01ce 0x4cc1d3808b161e)) (q (w 0x4ee1a4870306ea 0x39c09d85a30229 0x44c695411581fe 0x93440281851602) (w 0x5160998bc88277 0x3fc797813b167d 0x326c08a85a3028a 0x134440741158e3a))))) (q (q (q (q (w 0x189209dc0ff1aee 0x2c9450588c5138e 0x26bc46186d11802 0x22ec3e188730836) (w 0x5b431d803d09a2 0x4cc06e85a50d0a 0x2dc438e8c9b0276 0x81417f41ef822a)) (q (w 0x173c2eb81ef04fb 0x326c09d81330b4a 0x230a1bac1150e3a 0x22ec3e1841b0c32) (w 0xf40f784d10bae 0x3741ba826d054e 0x16920f7c11516e2 0x4cc51a4375822a))) (q (q (w 0x4540f7837516c6 0x45607f871d1936 0x4520f7cecd0c35 0x11644de43758b36) (w 0xadc1538a9f0b9e 0x15d430a86190a4a 0x19cc31386290bae 0x1b4436989231416)) (q (w 0x106c71a88c30d9e 0x22ec43988c50fca 0x134445b8889101a 0x12e425d87c1007a) (w 0x12845df8b6d094a 0x1241d48133170e 0x32c07380dd0276 0x167459f413b8c76)))) (q (q (q (w 0x231222cc0ff04de 0x13442b288731362 0x129425c803d0b96 0x12845df805b167e) (w 0x4cc0b48a350946 0x4ec22c8b630752 0x18ec08a837516e2 0x10ac6e3411581fe)) (q (w 0x3d0401e4115822a 0x2d7c2cd871d01ce 0x3cbc01e413b806e 0x2d7c09d80ff0b46) (w 0x1514648413b806e 0x149c1648bf486eb 0x119e2cd871c88b3 0x17d608a80f10275))) (q (q (w 0x116631f863b08b1 0x135a2fec5ef0cc5 0x108c23945ff93ae 0x10bc2ea462593ca) (w 0xc2c6e7426f84de 0x221a382c9d70336 0x21dc3ef887f1702 0x135c3828d2b1102)) (q (w 0x2cfc12682670b92 0x2c6c51c85a30b36 0x260c09081131c4e 0x4ec1378e1b0116) (w 0x17d407f8115006e 0x135478f84748e0b 0x25d4382847292eb 0x9bc70d808b02ce))))))))) (q (q (q (q (q (q (q (q (w 0x4ec2fa803701fe 0xb82382c467022a 0x298c0d082b31b4a 0xb2454086cf1246) (w 0x36a402f83d5169a 0x5b40448a351bd2 0x137477f85a50f82 0x108c57c89d909ae)) (q (w 0xdc239842f1c36 0xcd46b4834506a6 0x4ec07f870508ea 0xaca4bac5f5022a) (w 0x298c18581a11652 0x1b3c2b389230c66 0xb2436283271c6e 0xd146b48da9169a))) (q (q (w 0x135c1a983351bd2 0x99c2e48b5708ea 0x3cbc59f816f02da 0x18fc31d859d185a) (w 0x386c2118af913b2 0xdc09d8473085e 0x45438280ff0bea 0x262472c426792ea)) (q (w 0x3fc2fa813b04ce 0x2cfa133c1150e0a 0x99c2e585c71b4e 0x17d409d84731472) (w 0x311208ac11501fe 0x1b2c3ac413b84d6 0x4409c8d7a84cf 0x17d62d18d528b97)))) (q (q (q (w 0x11ca382cd790945 0x109658d8019084a 0x27b424d84211e19 0x92e125849a92eb) (w 0x168c44c49818842 0x27dc1d389749337 0x8942c449758972 0x1084607858d0332)) (q (w 0x162655b84b91746 0x151c4d8c0410711 0x26f61d1849a8a8f 0x2a324efc4131aad) (w 0x17fa506c63f0592 0x11ba55bcca713ca 0xce459b4b0f87ce 0x243468088849633))) (q (q (w 0x2cde1fa8458964b 0x29961a98a6517f9 0xecc64a81590ce9 0x27940b7863b0b46) (w 0x27dc584803d09ae 0xeca33ac4b913da 0x10a21d9c4b9026a 0xecc33a4429825e)) (q (w 0xfb453443b38b36 0x3c47a289751afe 0xecc1f6c0ff08a6 0x135c1f18c4e8767) (w 0x4541f683b3194e 0x4cc5b143b38972 0x1f0a1f6cd0d0e0a 0x13443e1441b8836))))) (q (q (q (q (w 0x303c2ad8c5e8ceb 0x13641e281711c26 0x12e41d983ed09ae 0x230a2adc0ff022a) (w 0x303e46a897589a2 0x1284216805d14d1 0x3c47a2847302d2 0x24c073881a9863)) (q (w 0xea42ce881b96c6 0x329c1e2817118be 0xfb42ad84d709b2 0x3fc25c83b31862) (w 0x37417043b3822a 0x6040c28655056a 0x127a2adc191031a 0x156c0978f4b1132))) (q (q (w 0x195679489ed01fe 0x149c27184550ed9 0x1b7c2ec85690c46 0x269437286f10db6) (w 0x115631d88330dc2 0x3d2c0b488991a89 0x1c123b6c0e7025e 0x1154622c133074e)) (q (w 0xecc2cd80ff0eda 0x115632a84a5022a 0x3c40a28a2d1c35 0x3fc22a814588a6) (w 0x2e1c08a846088ab 0x3fc22a8b630266 0x22ec20d88c28cab 0x39d407e4c4b89a2)))) (q (q (q (w 0x235445987c50a4e 0x1c45b68c4b119a 0x364c0b4816f02e2 0x45431d80e7025e) (w 0x3f622a8b710766 0x64c01e83111ead 0x13542a38c4b032a 0x4540b4816501ba)) (q (w 0x12ec5b883770766 0x12dc1a88133170e 0x2d8c00a8655096a 0x11545b080ff01fa) (w 0x32be02e87048cab 0x3f45b181330caa 0x3f622a811501fe 0x34c40c98b291cd5))) (q (q (w 0x3d246a98b3f1ec2 0x10b40b7816d0ab6 0x3d146fb847302c6 0x3fc07e845301e2) (w 0x1bc207ec3b3022a 0x20cc370859b0b16 0x3ca407e83b301fe 0x3bd409a880488ab)) (q (w 0x1ddc1c587390e0a 0x168c5338b150d42 0x138c2cd86f10ad2 0x1b8437886db0dbe) (w 0x156e252859b1066 0x45407f8455188a 0x3fc0a2876d0766 0x138c4e386a0828b)))))) (q (q (q (q (q (w 0x3b4445d88c1118a 0x12941c583a916d6 0x4cc5b8849f0e0a 0x1956642841088ab) (w 0x95470a852508a9 0x2d8c0998b8716da 0x321c79c445596c2 0x24c2ce823b1b6e)) (q (w 0x4bc6c9816902e2 0x3fc22a801101ce 0x51407e83b3022a 0x1084635833488ab) (w 0x3c42398eef08ea 0xecc07e814508aa 0x27aa07ec11501fe 0xff40a2c1ad00ee))) (q (q (w 0x2ce40988b870f46 0xf4431d85a3007a 0x233c27188c9170a 0x2a4408a88d30b36) (w 0x231c3778b7911aa 0x2a421d9c0fd006e 0x4544698b850efe 0xdc46a859b119e)) (q (w 0xece07e83b3139a 0x235c49b8375156d 0x4c468887e71702 0x2e1446389e9007a) (w 0x22c2cd88cf111e 0xdd61d980fd006e 0xf40968f4b1679 0xdd46bb80ff134a)))) (q (q (q (w 0x260a1bac0fd006e 0x11dc59f83f1016a 0x3c407f899b0b46 0xdd407880ff14d2) (w 0xfc62248c728767 0x440458e270be9 0x3fc1ba80f10766 0x107c2874375822a)) (q (w 0x1b3c1d9c9230a4e 0xad411d8982883f 0x3d3c05c8899016e 0xdd45af80f108e6) (w 0x3f607f811501fa 0x4cc2a741158b2a 0x1f0a22ac81b06eb 0x230446288c317b2))) (q (q (w 0x18fc0b7803d09a2 0x2b046aa84de8a9f 0x2f2c0f885e50ae2 0x1f9443982c9141a) (w 0x222445d88c51186 0x3cc401e84d1116e 0x18ec64d8b630092 0x12e425280ff0c7e)) (q (w 0x5bc3e08b5f0976 0x2dac26e8dd309ae 0x3f42cb8b6f0b22 0x11f44ba4571822a) (w 0x230a2a7c54f007a 0x134446088c5159e 0xc943688a0b16ee 0x129431f863b0ae2))))) (q (q (q (q (w 0x45426b8b5f0972 0xe2464880408ae3 0x645b145f58a82 0x17d42b846a1802a) (w 0x12d40b7817106a2 0x3f426b84dd096e 0x1a845b0837716be 0x19d22b8c0ff022a)) (q (w 0x153e0b7803d0a9e 0xf4e45d83d31181 0x13444698d4b11a9 0xc943678a8307a6) (w 0x18c2a782ff049a 0x4cc30a863107da 0x2d8c2098449084e 0x16cc2148b6b1746))) (q (q (w 0x18fc31d85910b6a 0x106425a84d9080e 0x3fc3508b610ae2 0xf4e08a8b5f01fa) (w 0x101e1d181390941 0x8942dd83830669 0x12e46988d3308ea 0x5b45a98b3f1862)) (q (w 0x386c02d80891aea 0x28b4215898302c6 0x11cc22980fd1e8a 0x4541e980ff01e2) (w 0x21cc26788768ae3 0x239c26788c48beb 0x22d45bf87e48ceb 0x1db6598894c8ddf)))) (q (q (q (w 0x22d43f2882b10e5 0x1e940f882808eff 0x237c43b88411037 0x2d34164877f099e) (w 0x11d419a83830c2a 0x5bc0b6817116ae 0x3d3c6168f2f0b92 0x3cb444c824d169e)) (q (w 0x3f431d85910b2e 0xf4c07f80f108e6 0x10622b8c571022a 0xcd45e2477f8f06) (w 0x4541e985710816 0x167c07ec0ff01fa 0x5642de8460822b 0xb241ce818901ce))) (q (q (w 0x20343e188c310e6 0x18ec01e84d11112 0x5bc5af8505052e 0x2dac2d08b6f02e2) (w 0x9521cec0fd0b32 0x1ca41d7806316ce 0x4d424f84a1149e 0x3f42d08599073a)) (q (w 0x11521cec17116be 0x2d7c07e80ff0b42 0xb244e38bca87a7 0x13444618873118a) (w 0x39a41424455807a 0xbec0ff83111712 0x168413689fb16ce 0x2dd2230c1350b32))))))) (q (q (q (q (q (q (w 0x129431d8b7709a2 0x11844e18b5f0972 0x18fc31d859908aa 0x12ec25c84a501fa) (w 0x45477f87c116be 0x20340c4445589ae 0x2dbc26881eb1112 0xf42eb82b716d6)) (q (w 0x16f42cc85a108c2 0x14ec59686150c36 0x12d425d835108aa 0x135c25284b9096e) (w 0x3f428282970c76 0x4543508b6116be 0x139c028418981fe 0x1d3c35587250dda))) (q (q (w 0x29cc5ba8b1f0966 0x14c42f187391416 0x253436786d10daa 0x11f45408bd1131e) (w 0x1f0c3f28b6d0592 0x18ec0b7816d02e2 0x2dc45af84830c7e 0x271c5b58889116e)) (q (w 0x1282028c4d1118a 0x2d8c14bc13317c2 0x11565af80ff1b26 0x62607e85930311) (w 0x1282273c9bd1c71 0x5c42b8c5a11b92 0x3d144c180f102c6 0x3fc07e81150312)))) (q (q (q (w 0x12845168f008d43 0x6740cb82e08d57 0xd944c883510566 0x1a8425b84b508ea) (w 0x37dc7a2816302de 0x114c07e80ff01e2 0x247459a46a18312 0x12d41a883650a76)) (q (w 0x135c58c84b9096e 0x62407e86a11dde 0x133c1fc87a48d43 0x20f426788408ddb) (w 0x1ca64da87a08e4b 0x21da377c9c70ddd 0x133c1fc88df1a02 0x293c60b46ef8dde))) (q (q (w 0x1e0e07884730022 0x289a3d0cbe70569 0x20ae713826d0262 0x1bbe57c863b0ddd) (w 0x2e43d048999382 0x111c21c89830022 0x3fc0b884731b1e 0x45435080f101fa)) (q (w 0x14823d0c4d70312 0x29a46ce8d47037a 0x1e840b1816700b2 0x3f40c480f101fe) (w 0x1bbc15b8d248a43 0x16644c8882b0566 0x2d3c0b8872902da 0x19d407f85211962))))) (q (q (q (q (w 0x3c423a836513ae 0x3f40c484531bee 0x45435084d71682 0x1645a7411589ba) (w 0x58c0b38189816e 0x1f9426787e88a43 0x1bbe2c980fc8d43 0x18fc6134115822a)) (q (w 0x27942118c288f43 0x58c26a86aa92eb 0x45407f8f451306 0x10e2355c45301e2) (w 0x5c42cc87831c26 0x11cc08a84d90b42 0x1bbc07e80f10d56 0x148607f85208f07))) (q (q (w 0x11cc29084d50f05 0x1aae35580f1022a 0x3c4355836b08e9 0x166462f436b81fa) (w 0x11541e281711c26 0x3f407f86ef07da 0xfb61b58b5f022a 0x2d8c0998caf02c9)) (q (w 0x2d7c1f684d51b26 0x167c1b5811501fe 0x3d1478d436b81fa 0x148c154816887db) (w 0x185409985c70ae2 0xe141c08eaf16c6 0xf4c71c84110862 0x11540b88599073a)))) (q (q (q (w 0x45407e80ff07da 0x2ed21cec36b0dde 0x134456843d39ade 0xf4c5b88b6b007a) (w 0x364c2cc85a108c2 0xe7426a84b90976 0x1bbc08a83f501fe 0x3f42cf80fd06d6)) (q (w 0xc9c44c8674873b 0xacc70782b717ee 0x1ca42cc8991056a 0xd446f5816d17de) (w 0x386c21185211056 0x3c4658898908e6 0x18fc31d8b4116be 0x37dc1b5811501fe))) (q (q (w 0x3f4377839d006e 0x2fea07ec0fd0b3e 0x68429140ff8c7e 0x18fc31d8a8a822b) (w 0x2e8a1cec5d906d7 0x7a464143d39436 0xbb61e28bef05da 0xd443b187951311)) (q (w 0x18fc12c82ed155e 0x2a1439142ed8bb2 0x16221f6c2bf04b2 0xafc6ae44318832) (w 0x7de0fb86b688ab 0x219c3dd845910c5 0xe9c2e5446181fa 0x198c2248b0e874f)))))) (q (q (q (q (q (w 0x1d64224846e8a43 0x92c1e943e787ce 0x92e4f6842b09ae 0xfd41cfc39f163d) (w 0x21ac2c588648ae3 0x162607e886710da 0xd422c5c5d71519 0x1aae2158a6b19a6)) (q (w 0x23ac47785271555 0x23cc47e88f91d02 0x41c0f082d88d6f 0xe2430d8615051a) (w 0x137407e83610a76 0x1bbe24983f2820f 0x345a391c35f13ad 0x149c31f863b0356))) (q (q (w 0x3a5c3314783857e 0x4145118de88f2b 0x56424e410582e6 0x226619c83371472) (w 0x1e6442983f91a01 0x219c436885910ca 0x18fc748894c931f 0x245c57388849337)) (q (w 0x26f61fc8458936b 0x21ac43187990f76 0x5c407e886710b2 0x240c573887c9387) (w 0x1db631f876c93f7 0x3c00a8019169d 0x289e0d589389437 0x1bb46384a69849a)))) (q (q (q (w 0x2a1631d85af0c52 0x1b52545c1351a45 0xc8c5838dcb16fa 0x2aae31f863b129a) (w 0x27621f5c0ef07d5 0x3a044a64ab78b32 0x133c46f4ac18c7e 0x2be44e3856915a3)) (q (w 0x18ec34b8888938f 0x164457c4b778c7e 0x2b4656888bc96fb 0x2dfe07e8eff0885) (w 0x18fc4a68cf71555 0x17747254bb582e2 0x14c430785db0b5e 0x2fd44978a730a66))) (q (q (w 0x2a041fc86d30daa 0x22bc47d87b3118a 0x2ed448c890f1062 0x5c431f863b1336) (w 0x1394053890a8bb7 0xdac34886ff0ad2 0x13dc3038527142e 0x176474785aa978b)) (q (w 0x2f2e31d860d19ee 0xe725e2c8a11789 0xfe404b439d8ad2 0x1f943c987f11502) (w 0x127a04bc7f30ff2 0x3a045464bd982b2 0x13f428188fd1d36 0x129425b84b506a2))))) (q (q (q (q (w 0x2c645bf863f09ae 0x12e44fb85fe97c3 0x372a5f0cb1917c2 0xdac3038b071c66) (w 0x11ca555c1711556 0x29143814bd997b2 0x2f9e1288f208e07 0x224440a88e317c6)) (q (w 0x11fc24084af0a66 0x2cc43b686270c1a 0x24bc3688a0b0c76 0xafc31f8ba50da6) (w 0x2fee33a80fd16aa 0x173a60bc4eb1979 0x374c39289d914d2 0x3f45aa85970b26))) (q (q (w 0x27bc5058629138e 0x1b3c36885d71662 0x18fc31d8ba5151a 0x2d3407e8b55057e) (w 0x2d0450d85ff0cea 0x29a626b84a517c2 0x1c94767868117c5 0x12043768921123e)) (q (w 0x2c4c22c85270b3a 0x16644ec859115f2 0x248c505892f0c52 0x1b4c36a85e30bca) (w 0x1f0439486cf0da2 0x5bc0b88ba5151a 0xafc31f863b09ba 0x12945a680fd16aa)))) (q (q (q (w 0x286c2ff867509ae 0x1a065348be11682 0x24861a584271c71 0x2dc40b7841b00a1) (w 0x1b0c26b405189a2 0x1a045af8b6116d2 0x312c2eb8c168837 0x35423e894d156a)) (q (w 0x134431f816f0f86 0x35455a4681857e 0x305e26888c494d3 0x25f43f78bc111fd) (w 0x32c0d584751202 0x114c31f829f1272 0x309e31d862692fb 0x21943ee8bc110cd))) (q (q (w 0x173c126897d10ba 0x27bc5058c270bae 0x51c19386cf0da2 0x16542cf85a30e3a) (w 0x129420d863f0c76 0x3f40b7844302da 0x30a638e894692fb 0x31160c281911c81)) (q (w 0x107a4bec97d09b9 0x21440d584550196 0x2a042cf85a3120e 0x245407e886d057e) (w 0x107e20d897d0b2a 0x168c4f78a27028d 0x173c540824d0d9e 0x275c28188611ac6)))))))) (q (q (q (q (q (q (w 0x3f40b784431632 0x1ad451c497d8e3a 0x5bc2218ba48d6b 0x1374635c0fd0c7e) (w 0x244c58a8781125a 0x107c48d890d0b2a 0x137220fc4a50836 0x275c2cf88f912fa)) (q (w 0x107e20d86b5083e 0x25f64338a271201 0x1fb45e0859511e5 0x289e46d88ef11fa) (w 0x31c65e085951225 0x238a20fc41f09ad 0x1764748890b1782 0x94e31f8a8d04a6))) (q (q (w 0xff449181af0a19 0x2a0473184e30d9e 0x243c3d98915120e 0x94c48c88fb10da) (w 0x12942ca87c10b3e 0x5c40b6845307a2 0x135c07e816f0886 0x32be26e841f0836)) (q (w 0x5bc3fb8abd18e1 0x21ac472841b02da 0x32bc486891b01fa 0x244c5c087f698e3) (w 0x31c426d85951a06 0x32bc472891b121a 0x289a638c41b0d6a 0x21840b6816f157a)))) (q (q (q (w 0x106c63884dd01fa 0x94429581f2944f 0x106c35a85fe83e7 0x34469d4a27944e) (w 0x1f243d383fd035e 0x13cc31d816f02e2 0x138c26e80fd10c2 0x167c2ca88eb11e6)) (q (w 0x289c47c88ef11ee 0x106c22983d1083e 0x107e0748cb487fb 0x245447084af04a5) (w 0x61c62247a78fe6 0x31162cd841a944f 0x1eca638c63b1b99 0x32be31f8dcb151a))) (q (q (w 0x289a1fecc4507f9 0x3a42124a27883e 0xff65f083fc884b 0x2f8c01c81a703a5) (w 0x2e1458985270902 0x18a42cf8a910b2a 0x282c49785e50bc6 0x31ac36886d3151a)) (q (w 0x23543d185ff11ae 0x27a4408888d111e 0x18fc31d803713ce 0x5c425283fd0836) (w 0x5bc3e080fd0886 0x3c9a01cc4d709ba 0x20ec2ca8e090b3e 0x6444785a3115a))))) (q (q (q (q (w 0xff420d800f002a 0x2ad465e8ac083a7 0x23e443080d508fa 0x1b0c27e85031196) (w 0x1f0401c8e9903a6 0x135c26e816f0886 0x34e201cc3fd01fa 0x3f42138b91026a)) (q (w 0x14442718cbe83a7 0x238a1fec1ab14fe 0x97220dc8c1099e 0x9761a4834501de) (w 0xbaa267c341144e 0x178e0f882810d72 0x50c27084870aad 0x1ec31788b70b9e))) (q (q (w 0x33a417d8b5d045a 0x68c0d485e30bea 0x9344a487390cf2 0x1b3c368899302fa) (w 0x2a040658159063a 0x11d45688b770e4a 0xd942cc85a115f2 0x2d5431d8c590b26)) (q (w 0x37a42528b5f01fa 0x5c4394816d0d42 0x178c09885f482fb 0x1b3c065894902d2) (w 0x29fc7268d3b00e2 0x165c56887250356 0x3f45aa863b0b22 0x193c0d7829c8347)))) (q (q (q (w 0x1d9c2f4845f04fe 0x183423f874f142e 0x222440688b51626 0x27bc33c892f116e) (w 0x1b4436986ed07f6 0x2a0429384590d9e 0x2d3c02481a315f2 0x18ec2de841f04ba)) (q (w 0x3f45aa83790c7e 0x187c39486a116be 0x393449283fc8347 0x16442cb8ad10e4a) (w 0x8b607e8b550c76 0x138c392859d1179 0x248c5318bfd1d9e 0x2a0422c86cf0dda))) (q (q (w 0x106c1a9822d15f2 0x5f44ec81a3186a 0x12940b681711bd2 0x3bfc26b84dd16ae) (w 0x3f45af8b4d16fe 0x21f20bec039068e 0x123c1268f1305fe 0x23744808847063a)) (q (w 0x273a0d1c0fd10c6 0xfec23f856d04fe 0x2c4c71b8ab50c1a 0x1fec421852708b2) (w 0x212c42488351072 0x29cc369892f01fa 0x18fc31d83270daa 0x285c0a2864e87fb)))))) (q (q (q (q (w 0x2c4c1fd811708fe 0x1f744338461091e 0x21543ff885f10ba 0x271407e83fd08aa) (w 0xc9c369892f0d9e 0x264a0a2c63f0c76 0x3f4435884f1dc2 0x1e6422a879687f7)) (q (w 0x27140d183fb028a 0xc9c02480630d9e 0xfcc0e3818d0716 0x5b40b884130a8e) (w 0x5640ae84a50f82 0x1374237825d0196 0x10946568b1b09ae 0xd0431f863b06be))) (q (q (w 0x16541bc8349068a 0x5f42d1859b0b3e 0x3f401c8eff0886 0x285c039864e828b) (w 0x1e8c23f856b14fe 0x20440b8894b15ca 0x33406888c9111a 0x4b459d40738a9a)) (q (w 0x1cc3a98163185a 0x233c59c854d0196 0x23545bc8b851522 0x110c0a289e700fa) (w 0x167c2cd85a31dfe 0x3f401b817d0b2a 0xe41bc83490682 0x5161fc865080e7)))) (w 0x5f648a8e910c4d 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(6,1026919682631073927),(9,1026919682631073931),(11,981883686357368922),(13,96217066496016),(27,14630510679),(28,136353402126431),(29,16617053857904990317674203731435069449),(30,14362820694),(35,900821640501395593),(40,5111761502069134511116055357415511),(53,16616688715103144019930474951534026758),(57,136354073280607),(62,117660227911766),(74,16712106089),(75,5111761502068839138021547042078748),(79,114910240563337),(80,247607957310063223079140941863),(83,916177787583101432530488442964),(84,66498742218954119836795020),(87,842270998262898835),(96,76473745654671270527860930),(99,1053937981860438159),(107,1089998668676251814),(108,842274297670213779),(117,69521167570066619963170950),(126,1499231),(127,4243179011357148635158),(130,616567589962103741432240218263),(131,9187518994584381759583),(138,1044962122311188519),(148,1094495670428213395),(157,626468388938756412872705859722),(161,386577386038278509654456906192164514570246),(162,4612194984015327518737),(163,133604085973038),(164,9187577560622870315190),(170,4722929494952654798910),(171,4612208498113818263615),(181,100615851294873),(186,131955691208861),(187,80273610948643),(190,940910601112829796524198068316),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,65894242622823140439408735),(197,14905419600110310195234),(198,873791246241448070),(199,873793445264703622),(200,873797843311214726),(207,1026919682631073959),(216,10846928735012546469894),(217,76171477315281164491440278),(224,819750800968704134),(225,16242229475),(226,55012618834602977764950150),(233,8966135553749446443103),(234,8486331036855090684078),(245,76169189346986847711477816),(247,9187523452548168777790),(249,10505803156077882953738618019671408205123622682630),(250,10994520702001000833034),(251,1400682709990694938),(252,10994736881380184383498),(261,626468692609219500911581560987),(262,1053944579064430763),(263,1053937981860438154),(264,5050919223809927393663185524900028),(268,113643491624267574021652505),(275,6774919088359350094984720541106190),(278,4908939877076697672018372111941688),(283,9298276039460415529135),(291,797232803033186448),(292,131953275027600),(293,1094503367077224663),(297,343044839871536191583236520335556588830776),(298,73148867487726778214138000),(299,1139536063473664160),(302,133605092827271),(303,11289668611578937106450),(304,13355929156955920621615),(307,5132048865247069985325532231336082),(311,1094498968694874259),(313,73450582456316567458594962),(314,1089971177462849682),(315,1089973376486105234),(316,1089973376620322962),(317,9298001285247925452954),(318,842270998598467723),(320,576504186167181329),(322,103916131229862),(323,139102986346675),(327,810743601982406702),(329,134700644655253),(331,120960977207435),(332,1139543212178292896),(333,918844286824349742),(337,7158165463547801428106),(348,91277699766002145972051985),(349,4722888963653842223154),(355,174245343505405999321106430852466142068770),(357,12416393279),(366,136351858475160),(367,576491541783429134),(370,7505387856700126030729720984199195),(371,139104060121269),(372,10537320590),(373,172627285327898),(374,99564828066996069331032518226107188128290804013033570808097079351),(377,1099011913835569335),(379,14429921343),(390,138551150198940),(391,1121497470674542699),(396,38689906390257224972222514),(397,316941063208429071974319644701),(398,4169211886128809058326),(410,1035941177416278150),(415,14794739153262386675778),(429,1414189110826254383),(430,12027736550504451858438),(437,563013732344258616),(439,127008022913159),(440,1035945575865450695),(441,9335169527061702738093),(442,120960977576075),(443,1035945575865442438),(445,1540282755446235158),(460,16980336800),(461,13651712112015071395890),(462,37783396492999086157062200),(463,4612194984015528853560),(464,129207314784410),(466,95663820357678),(467,8929210537655454359691),(469,1053962173398221003),(470,981897982156300426),(471,1053955576194228362),(472,1053962173263995018),(473,124829523650768629538807846),(475,12322848430735546228806),(477,9298262516566905512115),(480,1802385),(481,126941195970631135958482956),(484,118210855911559),(489,70730278001252020065517762),(490,1139544311555612853),(492,1121529362954821816),(496,833265998702715032),(499,5132043911673007583029876978475212),(501,118208238592135),(502,4612231017209721741367),(504,5111783788315420822729689170337992),(507,992862067351006255389415669826),(509,74961887102073227461459990),(515,990912328303599755),(522,2028466291749516060052333485178886),(524,1085492868750647490),(525,1089990970416447583),(527,16309215379),(530,1026938926433665171),(532,120960977641619),(536,2821381867936002919268140590174462000391372994),(537,1089990970954121427),(538,981902380739747986),(539,1089988771796639890),(540,1089990970819895442),(542,247616723276773655335487995922),(545,136351656902713),(546,1049465171377447046),(550,121508115734677),(551,118209782366271),(556,4464621029226829185049),(558,114906549256287),(559,10478165015062468829203),(563,15436898511),(578,2028384577732141402395546015252498),(588,73148646149317541103878279),(607,95667712679960),(614,34760233285634986286137366),(615,9298276039462294724746),(617,1026919682631098536),(623,576494840318345254),(626,194620672491619),(627,8634067138824709456011),(628,307042983687456028022492430370),(630,1135043461982863572),(631,1117027414004367540),(632,16242262243),(644,76473745663672971553325268),(655,73450766883216111613165715),(656,5050914272049770229624638151450824),(662,4722830405312002252814),(663,1089970077414260850),(666,13282160193960348811304),(667,13282196226605859799080),(676,1080992019110232232),(679,623996742129835780815851888735),(681,96218006110353),(685,2810223328227543359258143069186178574481145951),(689,604188190085763263703031169171),(696,7711302034893602283576),(700,13651113095330943262770),(701,277331515939597768003812868140),(702,65891770407800754001010730),(704,599229175598796675348692066443),(708,9298240005711097225270),(709,1103450634357030968),(710,1080994218401956012),(711,1135037413930541228),(741,8929210537655118815371),(745,316947410622388883936128917566),(749,41875590804630882318926209827113467960),(753,6369216419669188609743272934760465),(755,56523849801498871179108369),(757,921139219441970303187357958226),(762,981897980947456058),(765,9298262528113656627335),(766,75264598469620858676224200),(767,1139536064010584258),(768,837771247731761298),(769,113809252540462),(773,968376736504209471),(786,73450656225275166661820566),(800,237503102304318),(808,563012083009683536),(809,14499438098204019736582),(810,623997044361407779714067169424),(811,8929061902373466005673),(812,614090803668837632080811384919),(813,15089733908562725388294),(814,15089887040847405711394),(815,9335151500564874297500),(816,833265998635532440),(817,9187577558973267345608),(818,28413151371721600143802394),(819,465521977735543654412041183270),(820,599232498668646706283597455382),(821,783706608773414975),(822,3318031),(823,3481873),(824,3547409),(825,3449113),(826,1135026966690234463),(827,3547417),(828,3416349),(829,3547421),(830,14499591230488700059682),(831,6937183316949163745137512682283054),(832,41210997076760163500166510074009411639),(833,15385107005820423782420),(834,96218006110347),(836,3285287),(838,3350823),(839,14499591248083033849922),(840,3187043),(841,247605539200129040543652315146),(842,3219755),(843,70730203804383279225266238),(845,3219763),(846,1445689568400818190),(848,981897978934190108),(849,806214708352213018),(851,3547439),(852,75264229494205887253414082),(853,73450324183883489157415106),(855,128106997809320),(856,14942313105852063088706),(857,80273610948675),(858,118211393118303),(859,5111781311528574073260274954764368),(860,8043708243427744768027),(863,3547447),(864,1139547611231649980),(865,1026942225773822146),(866,7484662275141285982646296732287038),(869,1103514963975757970),(870,80273610948709),(876,62129387069520),(877,1035908187906162790),(878,2028448957264014187361744988487686),(879,1089951383434608754),(880,1080944184179867760),(881,702641815480746012),(882,1116972981198831736),(883,15052993570294320398402),(885,130872972157224902868721678),(887,66801232157986431163744398),(888,1053922586415644778),(889,3023183),(892,1053937981860438171),(893,3514703),(895,3187027),(897,8449595192285607313542),(898,8929210537655118545042),(900,3449175),(902,3514711),(904,120960977158227),(905,38690090848697359413002296),(908,1859759),(910,15705358563),(911,136355885244595),(912,136355885326525),(913,76472970801336635897733314),(914,981897980142149678),(916,981897978128883728),(918,2941263),(919,9335174031210079281335),(924,3383659),(925,3416427),(927,2974043),(930,136128068501605072126751667825461067702278),(931,6899884008972029911054),(932,481917598875992078),(936,73450287285873046319087750),(938,13614120515346264375370),(940,9335151511563212128460),(941,35063091988392191935791142),(942,3449203),(948,10738180177),(950,623994927855626567801660702776),(951,3088753),(952,1139544858761240749),(953,492728548786953075409384194062),(954,9003105606939157643476),(956,38689094629935189986885658),(957,100616052613262),(959,4888630235814976207424721574756546),(961,36574175471427834958241839),(962,100949254004974105169363023),(963,8458366497383761163935109322858522),(964,34760011924705551143452694),(965,118209178165311),(966,1679563),(967,284758853980834210783664201807),(970,623997044361407791260415795400),(975,38689574245281106435366974),(976,544999332962304025),(979,41875590804630882761625549599146762296),(987,684627416971264024),(992,121506236194840),(1004,2842959),(1022,1414180314733232157),(1024,819735405792378934),(1026,837749804301860922),(1027,136905574195409),(1028,837771247530205330),(1029,284757342233196325944452268046),(1031,927821796849270862),(1033,963869287847886934),(1035,981864992377716826),(1037,539785383180780344019406774319),(1038,968374534997680271),(1040,29059186750),(1042,824256598411174023),(1044,1026919683100868776),(1045,8966085996559346000006),(1047,7896026202252887867535),(1049,1134987379708313724),(1067,810743601982406719),(1082,9150548933144977547322),(1100,990912328974753953),(1166,133605361377478),(1167,196819561537603),(1168,8966171583096624423118),(1169,3383655),(1171,11179006162634902126614),(1172,2842945),(1173,103366643605651),(1174,3547457),(1175,3449209),(1176,9335174031210683580598),(1177,3383599),(1178,12215238719),(1179,76472970648196653763477643),(1180,1396182408629731366),(1181,4929066279031579845472555744346138),(1182,190773858123838),(1183,139104932765880),(1184,227057741840446),(1185,299616552599009877521965965362),(1186,36574175471422335722242073),(1187,133605831188693),(1188,3383611),(1190,544999332492329016),(1191,3481959),(1192,19109822912278910582534009236425588762),(1193,9150639005139001606187),(1194,76171514069136283052466355),(1195,1855551773537558620),(1196,623996738809016472448807985239),(1197,1094495670428688586),(1198,11843233084270147420234),(1199,133605831123122),(1200,8634098644228005576842),(1201,8590704702),(1202,8590704699),(1203,70371898638350),(1204,76171477315286115515064503),(1205,1094478076094898346),(1206,108202698242195238399959087),(1207,230906032275512),(1208,113810192146567),(1209,12483739711),(1210,73450766964289702744154306),(1211,102266259095598),(1212,12483674175),(1213,8965991420966902775942),(1214,767595368392434643754484645935),(1215,11745280145),(1216,8117553798962392735951),(1217,118209782169742),(1218,2028466290842674116885172300431366),(1219,1139547611097219256),(1220,118211527385238),(1221,3023207),(1222,316946806196426614562297086022),(1223,623994323983012606585745834038),(1224,127008022782102),(1225,427872754617073686),(1226,70375052918840),(1227,8389378110),(1228,139104596893867),(1229,623994928666900496128752156728),(1230,13208332681419566997542),(1231,279253966913847318),(1232,1139547611231568050),(1233,14429659278),(1234,963850593868234838),(1235,126456924520550),(1236,118207768854664),(1237,100065357193279),(1238,7584071727),(1239,21475885115),(1240,574467049787519330996915929222),(1241,3481935),(1242,614091406360364581020833865754),(1243,16174882976),(1244,232756908816962648371078971406),(1245,21476352062),(1246,36574175471426184616812561),(1247,3449143),(1248,3121473),(1249,614090803521155598050967412790),(1250,3383643),(1251,72544183235002223406456927),(1252,2170475350252355925755882562535503),(1253,21475885103),(1254,1135026967227105375),(1256,8412710713539755106498),(1257,1139536063943426208),(1258,230906032537662),(1259,1139536064882999490),(1260,1035947774887903327),(1261,1117005969499996217),(1262,9150404814659709632569),(1263,13651540937845836177511),(1264,3481903),(1265,139103590367388),(1266,1026937277300465858),(1267,981902378725531702),(1268,125908712865887),(1269,70371898605582),(1270,14765744323),(1271,3383607),(1272,827014676888993628745944915982),(1273,9150269659933791535126),(1274,94909679945352030904270907),(1275,16980418780),(1276,3383639),(1277,599232499111400109041227587610),(1278,70375052869679),(1279,100616052523143),(1280,1080962878159519856),(1281,2810191),(1282,539769061058762446553242501160),(1283,1040432131183337622),(1284,76472970792326687394119834),(1285,3416445),(1286,4612231017760350240793),(1287,427874403951722522),(1288,66526762164271),(1289,113811198787734),(1290,113810192179339),(1291,14315123807345938333762),(1292,16980418748),(1293,119860593451103),(1294,27918336062),(1295,120407261913235),(1296,102815075868819),(1297,139104933011640),(1298,133606032556210),(1299,76171477315275117915357318),(1300,28723642430),(1301,120409073827982),(1302,120410953146515),(1303,78624410157102),(1304,73146948904731627220058258),(1305,102814740168794),(1306,96217603424395),(1307,102816082477195),(1308,14430003350),(1309,102816552321087),(1310,56523739179596072250032191),(1311,8633918497494601515146),(1312,1139547611231699122),(1313,1139540461855793340),(1314,120410952958099),(1315,3383631),(1316,3416411),(1317,2842967),(1318,34760011924706101771681818),(1319,1053958323832209555),(1320,136353804197974),(1321,1135022013384884302),(1322,139104933011688),(1323,2941271),(1324,284757342233196325944452268058),(1325,121508719665298),(1326,120960977551547),(1327,990912328639307915),(1328,8929260079443331440723),(1329,13208413754460270542886),(1330,492738825726430047320564056144),(1331,783706608773414958),(1332,427889797047402521),(1333,16309330130),(1334,1035923583082487942),(1335,16711983288),(1336,102816686727315),(1337,3481969),(1338,3039567),(1339,13318846477486608433158),(1340,284758551601733291994249576486),(1341,1508769654561849426),(1342,427872754080202766),(1343,3800457151938784780302),(1344,21475614776),(1345,3383667),(1346,63145794266321769899008106521732833309),(1347,118208037339289),(1348,136351858475181),(1349,986394983640031392),(1350,563013731270246456),(1351,3121515),(1352,1035947775424774239),(1353,2842935),(1354,2454451367623817491130021256298518),(1355,227808473316528056540720521230),(1356,102816753819802),(1357,120409073909902),(1358,569517102317667041192079384590),(1359,3122240455364105195389349438561857214248787978),(1360,2028404384168011861222355525255174),(1361,644066977274781734),(1362,896316943107276935),(1363,3416435),(1364,2596457948433337590067969590444111),(1365,500937519698341847111850181835391125676088),(1366,72544183090869442272026638),(1367,13651153631026661179442),(1368,34760565381055563587575855),(1369,427872203720302614),(1370,427872204525608982),(1371,1058465773024755807),(1372,4612231017210325745693),(1373,118207634554904),(1374,136349642858551),(1375,21475860527),(1376,623996742129903288074910761016),(1377,12359881541468409315402),(1378,1121528812662317265),(1379,120960977617083),(1380,914333540640047243),(1381,93695551328666912121282582),(1382,29059186744),(1383,1711436585998639196),(1384,1053962173397418079),(1385,1026919682966642856),(1386,10335928343),(1387,37783101309053561691562010),(1388,76169189383015642314457114),(1389,31435871654542306642878486),(1390,309521584070567438007828676663),(1391,316949224232528776009641082936),(1392,113643749955255696299327544),(1393,7626800101776549144912080545464376),(1395,4243179011357148635162),(1396,28455206974),(1397,175929444196377),(1398,7302553858654636807934968194465862),(1399,1053962723153674387),(1400,1094498966950027442),(1401,3481963),(1402,3984978645767281827866),(1403,76473708765686722736128212),(1404,1080983771161690207),(1405,5132066196407620016681475903127746),(1406,1657454963591094352),(1407,10268885134),(1408,14698438810),(1409,562165746292053944971454513336003915743298),(1410,8670956114573656211590),(1411,9298248997517256466510),(1412,1026941125456838816),(1413,16175038671),(1414,9335147007963584700620),(1415,118211594559695),(1416,16913399937),(1418,1711436585461702748),(1419,76169226528751006384357530),(1420,1761475),(1421,118211393167510),(1422,1094495120404078731),(1423,1657393389933256784),(1424,3449191),(1425,113643749955257344492765209),(1426,74962034730071763123576912),(1427,8412706207741305774230),(1428,136351858401432),(1429,1026942225236975816),(1430,9298280542513307353300),(1431,68312057283006301863329838),(1432,76171255841751290015031391),(1433,16711614569),(1434,9298280542513307353309),(1435,7711284020494824366105),(1438,69520134534379144305860742),(1439,8486326530506415587462),(1440,125908712800351),(1441,4722929492203003412542),(1442,64684431255916228755112022),(1443,163425616307353245215308726278),(1444,139104932520117),(1445,1121529914053157077),(1446,1117012568180719711),(1447,8043708237934213775455),(1448,264948790558054204299589271594),(1449,120409141239978),(1450,981897980679020598),(1451,981897978665754648),(1452,8539496120686536751460354921783334),(1453,1094477526070509718),(1454,8043708236831480209423),(1455,119861130412127),(1456,125908444364895),(1457,7896134285344537362527),(1458,529900602397504649262940635231),(1459,1094477526070542490),(1460,117661570195551),(1461,1053959974374162527),(1462,963883579619401744),(1463,963883581632667694),(1464,1080981572138434655),(1465,9298240005716868702286),(1466,940910601039015841513018720334),(1467,8634058124470910681155),(1469,124806851911818),(1470,1058465773024837727),(1472,4612194984015528943645),(1473,136905573867689),(1474,1080983771698561119),(1475,10335953035),(1476,1103503417425625244),(1477,601705055234623060131726942342),(1478,1139539913039519898),(1479,133603012305043),(1481,12550611091),(1482,139104597270716),(1483,16712106153),(1484,120410617782426),(1485,1094498968359362743),(1486,316941063208429076372567580701),(1487,4722929494952654897214),(1488,720660063086346303),(1489,70730278001252019864174786),(1490,175930249560120),(1491,24361566270),(1492,120409141239986),(1493,3514715),(1494,316950432973840416405763801162),(1495,13356005721448725102666),(1496,32342381650910976496230442),(1497,134702725243050),(1498,343044839749772392090789870836646442369080),(1499,228707009282110),(1500,287236849347507371761057022026),(1501,1099011914909311159),(1502,233105055793214),(1503,8966176068551893532811),(1504,4612194984015260221469),(1505,209465555796030),(1506,18581704767539140737600201831164309459507468294238144517701688),(1507,139104530301141),(1508,113809789468811),(1509,4193041033181758238442714896213214776628338744),(1510,1121530463809020113),(1511,2535600817311215543840439949131810),(1512,4612231017210124419128),(1513,981886983818403975),(1514,824254399454986286),(1515,120960976576587),(1516,990912328974876833),(1517,1802393),(1518,9297942706013082640430),(1519,238052656529464),(1521,2535581007851665260734022372622370),(1522,14430126215),(1523,1032477055855779342284392472601),(1524,8486470663288825381058),(1525,9298276039463033012434),(1526,626472924476817994559859818664),(1527,1941709),(1528,623996742240588306150480822446),(1529,8486331036855090659496),(1530,4722875446807511941176),(1531,9335151509363786055874),(1532,118209245298823),(1533,41875590750153054973469503417521250329),(1534,13208413754460270772294),(1535,116010826260627),(1536,1121529913046130869),(1537,8965959893569615552647),(1538,8966135536155247419546),(1539,136905574195431),(1540,136904768659667),(1541,133602676686911),(1542,1139547611231781084),(1543,1117010369157464159),(1544,103366642786331),(1545,9187577556224488276168),(1546,3039579),(1547,1135020364117303383),(1548,76473708765677925569274061),(1549,1058466323049701515),(1550,1562806252214992934),(1551,14430126233),(1552,1704081),(1553,1802397),(1554,1121529911972389045),(1555,1711436585662931036),(1556,1094503367748329685),(1557,2744641),(1559,14430027911),(1560,990912328974655622),(1561,14429085767),(1562,1089990971021230278),(1563,8633859902864313901102),(1564,14430027929),(1565,1139544311555875029),(1566,9298212957725321977899),(1567,1012658830855501803807421095942),(1568,69823878766432928606552258),(1569,1058466873409495179),(1571,1089975025887764626),(1572,8929066404873044705419),(1573,74961887246206008931639383),(1574,11437787504121840328726),(1575,8929215044004330766538),(1576,118209849516192),(1577,9150512881256066572303),(1578,103367400792108542938767439),(1579,1089990971021205705),(1580,1089998118048161993),(1581,9150688575523980214422),(1582,599233709255209296722970951818),(1583,599233709292125307270466224332),(1584,13577380161131920351249),(1585,1094477526137757862),(1586,76471531802160004332847150),(1587,136901546647657),(1588,15503908999),(1589,1441288231005954143),(1590,118210990096519),(1591,8929061901822569136274),(1592,7707939644315490162489976549113951),(1593,623997044361407791260415721672),(1594,76171514204273961842016477),(1595,1135044011537342665),(1596,70126220951342272520593582),(1597,1139547610493149365),(1598,1139539913106481325),(1599,1139547609687875765),(1600,8929070911221921120426),(1601,1090000867967975594),(1602,1135044011537080521),(1603,842273746773524627),(1604,136905506611381),(1605,1135041812513849533),(1606,69520577260745462375579798),(1607,101713416273982),(1608,136904768413865),(1609,136904701305001),(1610,117109666349102),(1611,35063091988392191936053318),(1612,1062978719843696715),(1613,1094498968963309715),(1614,139104597278893),(1615,8412701700842472407194),(1616,1094478076094898330),(1617,1139544862318100653),(1618,73450729886136926427529384),(1619,1139547611030405333),(1620,136905573933257),(1621,626472622208501129054197973186),(1622,1089990971021189321),(1623,623994925125125624630467821584),(1624,133605092679827),(1625,1121529913046376658),(1627,133604757094517),(1628,1094477525197996179),(1629,8486466127797655748697),(1631,8929151952371149299727),(1632,3039575),(1633,1666466560019677234),(1634,24898437182),(1635,4722888963654916128830),(1636,626472622208523650349258932396),(1637,12618090910408166268950),(1638,12618090910408166268998),(1639,100616052621459),(1640,27808651550416138681237526),(1642,139104932528309),(1643,134705812357280),(1644,264950301641537240492568870991),(1645,104575551798932480008347677),(1646,116009685147786),(1647,1139547610829095133),(1648,118211392749703),(1649,2974031),(1650,7584071742),(1651,58639839069354977142194310),(1652,463036121841916483860019986446),(1653,10537353366),(1654,599232499111769452597506064552),(1655,13577380161132188786705),(1656,1058448728716075162),(1657,22482518072),(1658,873792346357121158),(1660,175930451370009),(1661,175934075682944),(1662,1711436585461456925),(1663,1058448728715903115),(1664,563012083009585211),(1665,1026942224498704541),(1666,120410617757883),(1667,102816485294234),(1668,8043618171440365453447),(1669,5111781311830436381587432015020166),(1670,120960977551507),(1671,10537353358),(1672,12550643854),(1673,23287824440),(1674,842273196279382070),(1676,1121529913046163637),(1677,118207567487111),(1678,118208238633095),(1679,103366643761299),(1680,968382784556294282),(1682,25569255480),(1683,120409074057386),(1684,968374537145409671),(1685,52230762151962),(1686,4243179011357081280534),(1687,5571434676448194387993),(1688,1135011021960085660),(1689,1135011021960126620),(1690,6899906535768877908119),(1691,873796744135131270),(1692,8966135548799832473746),(1693,576490991423528982),(1694,981902926401323098),(1696,113811735707783),(1697,427889797047304217),(1700,100615448510488),(1702,120407261847691),(1703,69823878766432928203858114),(1704,114856808282398597606768730),(1707,13651113095330943262802),(1708,111829918476942290041921591),(1711,1058470170803388525),(1712,11437499272096421175334),(1713,15369625702),(1714,599232498668646706283530100758),(1715,8523269561548874596490),(1716,128107534688406),(1718,32342566145363964701524006),(1720,1121530460318908568),(1721,134706416558269),(1723,100615448510550),(1726,963870386017198219),(1727,824243403734728790),(1728,873799495061913738),(1729,1360178900847943722),(1730,96218006102151),(1731,12802463769505168965646),(1732,837768498281513018),(1733,103366643761291),(1734,1139531665762648237),(1735,133055739748507),(1736,9335169527061367193780),(1738,986399381686542483),(1739,102816753819818),(1740,76473487157030168680571050),(1741,119858981978175),(1742,100616455323795),(1743,510089935692546072168654520454),(1744,96217603424391),(1746,833262149740863630),(1747,1099011912761753775),(1749,102266326351930),(1750,15237433987234829778958),(1751,594281949577737164738304262310),(1752,12322906976431257542726),(1753,55919534564749182701256838),(1754,950362337122140307),(1755,8634062630277010899082),(1756,118208708395143),(1757,100066363170832),(1758,100065222320144),(1759,9187577528733475963032),(1760,128655075131455),(1761,968374534997622918),(1762,8523337127639322787984),(1767,9335151511563211866284),(1768,128657693171867),(1769,1974499),(1770,1135026967093182620),(1771,1139547611231781052),(1772,8486321992267675230262),(1773,138550679928895),(1774,126456051843135),(1775,819754099772031039),(1776,100066027626524),(1777,1310801),(1778,1135026966354985116),(1779,842270998598467727),(1780,1135028616763613340),(1781,1026937277300359313),(1782,12214452287),(1783,9187564045973885362352),(1784,9335115476166841483452),(1785,76473745654669621260427458),(1786,1085492869287542978),(1787,13087727702),(1788,9335174027362191507637),(1789,2810159),(1790,12765628834750780792858),(1791,599232500292500700848029499539),(1792,599232500292500700848365093064),(1793,626472924366164552816489201858),(1794,9297861642867312123931),(1795,9150548930945954291766),(1796,74959009283906837427200087),(1797,891813343278465159),(1798,73147945024407458219982998),(1799,134704335896755),(1800,4612208498113751154751),(1801,1080981022584717456),(1804,1103483076057931942),(1805,6752183951195412414550),(1806,8597218684474540802242),(1807,8929061902373466046630),(1808,1802321),(1809,55616786528941771397922950),(1810,873798944500670602),(1811,968376736503939206),(1812,1121514518809747640),(1813,12322888959833724805134),(1814,56523739179593322934091839),(1815,58639839069350577686372486),(1816,117659958689855),(1817,1657386792259280913),(1819,1657391190910009447),(1820,8634067138824709456076),(1821,8389378107),(1822,1080994218401956011),(1823,175929444204591),(1824,9298276039463032750258),(1825,73146875099735434166681735),(1827,10334953487),(1828,8043618171440029876359),(1830,175930450837551),(1831,103916131229846),(1832,40213893525859272070707472436092682254),(1833,74055635513298410416554126),(1834,21475762238),(1835,1099011915513651410),(1837,1878069771674411100),(1838,100616052646035),(1839,133602945056915),(1840,8855225365589321138288),(1841,9298276032309361516649),(1842,1080981022718935184),(1843,100616052621465),(1844,1099011915244781735),(1846,7158165463547801387146),(1847,9150675058121249792105),(1848,1116991675178483832),(1849,11437499272096421175318),(1850,9298249001915302977622),(1851,13355924648408021327914),(1852,7932942225441947918491),(1853,1139540462862508243),(1854,76171477315281164759933111),(1855,13651113095330339184727),(1856,1135043461781430389),(1857,321265438430319699119964784956359499186314),(1858,465521978879489530049099808910),(1859,124806650757288),(1860,8412557571359201657000),(1861,69518621698681124309262435),(1862,1135041812513841332),(1863,8929151952371149840465),(1864,9298249016208954138736),(1865,73148092724462484783751307),(1866,9150675031733708955702),(1868,16980336848),(1869,1099011914909573335),(1870,133605361377415),(1871,68915671624569631903293594),(1872,761937),(1873,1094477526137757831),(1874,68915671629080378624761991),(1875,139104060145781),(1877,13577853047339735441425),(1878,101167351849095),(1879,136903225057464),(1881,134156727894211),(1882,626472622208523650349258932401),(1883,2332742055024220950795652145274959),(1884,968376736571383955),(1885,1040432681274720431),(1886,15237528568874922598422),(1887,69823878640316744065187990),(1890,284758551601751309691830812694),(1891,1121521114201645228),(1892,1139513522210095258),(1893,927840490828922958),(1895,8486430115490425069607),(1896,508963938873499665),(1897,1121523858953437246),(1898,284758551638698843234070356047),(1899,1139547611231748280),(1900,102266795712559),(1901,8633913959255793655859),(1902,73148720008353628869181578),(1903,1035926881885814886),(1904,9150620988537844391975),(1905,133605361377430),(1906,1094495120404390089),(1907,8966176069101918019757),(1908,10738679943),(1909,8966135553199758000274),(1910,8043618171438351753274),(1911,2040037),(1912,8486484108109022879815),(1913,16644964481),(1915,6937153602757642903437406078885910),(1916,138555110088899),(1917,124806113878154),(1918,1540348726613663766),(1919,1704089),(1921,133605830336563),(1922,891350682082698669771368816679),(1923,6863017558368784269427),(1924,56523739197617067829280831),(1925,136351858401343),(1927,941321049181347899),(1928,8634040080387332194393),(1929,8486484144393913065499),(1930,7158178974346951868550),(1931,10067492891),(1932,1704029),(1934,73450730030269158477332674),(1937,139102919475402),(1938,118209782218815),(1940,120960977592459),(1941,102816619479187),(1943,73450729886136376067539078),(1945,8855473103705027756171),(1946,131953073193023),(1947,623996742166607659126263726214),(1948,8929174493463661822102),(1949,626471110608410154864590667915),(1950,873801694353555613),(1951,58639839069354975732777094),(1953,842258351731556380),(1954,986406528176316550),(1955,1441222257623293977),(1956,968374536943911051),(1958,1116995522328051832),(1959,599232500292500697545736077446),(1960,111829881547431942942285874),(1961,61481460120781403362351713924120502322),(1962,8966153571994233585811),(1963,599229175598801197092744413318),(1964,73148683042805687247913099),(1965,5132029044302060292531397067882630),(1966,851282596570955932),(1967,133605830647955),(1968,599229174639565999459250823302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22020d1ce331189 0x21321fec9111a5a 0x38cc5b9445597ba 0x32bc0be8e370a4e) (w 0x1b5453986d11416 0x118631f863b064e 0x3a42243c07b14fd 0x2a32247cb07137a)) (q (w 0x51446b45478c7e 0x2db45b880511166 0x235a028cb6b02e2 0x13443f2454d982e) (w 0x396c36845e58fce 0x134446045e996e2 0x158c65c464f91a6 0x1c742ae8b8a8ac7))) (q (q (w 0x11cc5f583650266 0x10ac74e891d099e 0x2a32267c34701fa 0x240a376c63f160e) (w 0x2a342ec8455090e 0x11560b88caf0c7e 0x3f431f8e951519 0x165c2c984548e9f)) (q (w 0x3a445398e328ea7 0x176c54686d50c0e 0x1bb43a7875318d6 0x3f42218caf0c7e) (w 0x121c483474f82e2 0x21b42cb859310a2 0x764020475381fa 0x148c23a8389005e)))) (q (q (q (w 0x2fd4483852506ca 0x1d4c48a83f908c2 0x18ec278874f118a 0x3f42218caf0c7e) (w 0x135c2678171094a 0xe40398eff1d32 0x115622a86ec83b3 0x11544628e631c65)) (q (w 0x1b545058a7302fa 0x16744e183270da2 0x32bc0ec85990b22 0x3f4221863f0c76) (w 0x135c26784a502e2 0xe40398eff1d32 0x24146298a7e83b3 0x21ac2cb8593109e))) (q (q (w 0x241222ac17101fa 0x2f8c486852b0b32 0x11544898b151c66 0x17845058a730c52) (w 0x2a3436886d50bbe 0x246c48b87b118d6 0x764461882d1156 0x3a6426b84a5099e)) (q (w 0x1cc1bc863f0c76 0x3f401c8eff0886 0x3b3c14e41d982e2 0x115607e863f10b2) (w 0x1154268807b1539 0x374c5b785cf049a 0x115607e85970b26 0x2dbc45984871199))))) (q (q (q (q (w 0x16642ce8c4b1386 0x175c22a8b7100a2 0x3f4221863f151a 0x27bc0b88b6d181e) (w 0x3c642a68c6b0d9e 0x2b3a028c1d91dfe 0x282c028864f1e32 0x303c2a68c6b0da2)) (q (w 0x312c466405183b2 0x1cc74c805083b3 0x11565b2816480a3 0x1bba028c05109b9) (w 0x2c6c23784d702ba 0xe4028835f00e6 0x256448a403989ba 0x121e46b8461920e))) (q (q (w 0x3546968ce9110d 0x21b446b891910a2 0x39bc10c44cf81fa 0x176473a8e91125e) (w 0x18ec1918a8d0da6 0x3f40b784430c7e 0x118210cc16f090e 0x25f4425446182de)) (q (w 0x196632c88ce890f 0x2c542e7824d090d 0x1c7407e8c270bae 0x121c23088d6890f) (w 0x1cc26b84a50972 0x1b4450586cf13de 0x18ec07e8443064e 0x166c2d186590c7e)))) (q (q (q (w 0x5bc02885950b3e 0x3541fd44618072 0x110c46a886b0fa6 0x8643e043fb81fa) (w 0x165426b816f094a 0x167c2d183fb08c2 0x3a6401c816f00a2 0x271a01cc4dd00e6)) (q (w 0x173a028cc070b32 0xa0c02886631ba6 0x18a430c8b9705b2 0x1b445468a0b0bae) (w 0x135c19184a51bd2 0x2d5c33a8b55057a 0x3f431f863b1682 0x14601c816f02da))) (q (q (w 0x1ce48e8b191a9d 0x15345b88b9f16d5 0x18ec2c9859900e6 0x2d4c69c40738c7e) (w 0x634188871d163a 0x17c416c8193160a 0x38a40ac86151716 0x2c645f484731c3a)) (q (w 0x3f42158e9d083e 0x3bbc039816f02da 0x86625284b7096a 0x2dba1fdc63f1da5) (w 0x2dd46a1859d1d9e 0x1e041fc88591166 0x2dc4192892d0db2 0xd441fd85250a82)))))) (q (q (q (q (q (w 0x8645b48b6d0a9a 0x12d43e08eef00e6 0x18fc31d84a5096e 0x1ce0b8816f01fa) (w 0x18ec45985e700f9 0x8660b88b6d01fa 0x40408180bd0075 0x216c26888588077)) (q (w 0x13443e2446181fa 0x1cc26b44878f86 0x219a028c03900a2 0x217443287dd1702) (w 0x5b407e8547057a 0x1ce0b787c1094a 0x30f21b6c36d185d 0x20cc11781690262))) (q (q (w 0xdb403889330196 0x6ac53f86cf1326 0x21b448382bd1c9a 0x198c0a385d700e6) (w 0x16542cf859b0b46 0x3f431f863b083e 0x1f040b68de900a2 0x1ce01c8eef02de)) (q (w 0x233c2ca8bc11709 0x27343f382bd0b36 0x1f0403989e7118e 0x1440b7816d01fa) (w 0x1aaa039c4d7006e 0x196625a84b70d6a 0x18645cb86610b9d 0x219418788668cc3)))) (q (q (q (w 0x3f42a382b7057a 0x21440d58d42861f 0xc3c43688d7120e 0x167c38e86610bae) (w 0x12943e086590b2a 0x168c2cd816f01fa 0x146028803900e6 0x6740cb82d914dd)) (q (w 0x14602884d680e7 0x6642a085590b19 0x286c16c863313ae 0x2e5c30a8d710cc2) (w 0x1cc26284b91446 0x135c2f680fd02de 0x119a187c0510072 0x198419d89d7020e))) (q (q (w 0x17b407e816f00e6 0x135c18780510072 0x111c1a98c3480a3 0x27645f484e30a16) (w 0x286c56889c718ea 0x2cd429286750836 0x304a083cb4116be 0x282c31481070b32)) (q (w 0x1b3c36885d71246 0x19d46f48ba5151a 0x2d04252863f0c76 0x3f45aa82bd02da) (w 0x38ba083c16f0f82 0x96423985f502b2 0x16946ab85790826 0x27645af8a1b15a2))))) (q (q (q (q (w 0xaf454086cf1506 0x5bc3e080fd16aa 0x7a417c85f4861f 0xa741178d61049a) (w 0xc3c2ce87250356 0x2a04367893313de 0x18542eb862f045a 0xd4c1b3838313b2)) (q (w 0x13044eb8c3518b2 0x2d7c20d82bd020e 0x18fc5a08a1b16aa 0x5bc3e0817101fa) (w 0x2dd471987aa820f 0x8b60b8863b162a 0x29cc11681a30f65 0x2a0436886d51416))) (q (q (w 0x5c407e898f07fa 0x8b66458d708347 0x38bc4c782bd0345 0x32c07781590b4a) (w 0x1b0c63b853b1ad2 0x1f0425281711632 0x8b40398b350a4a 0x5bc08384b9096a)) (q (w 0x17a419141a381fa 0x2dac36182bd18ee 0x68c5b4854d08c2 0x1f04252863f0c76) (w 0x5bc03981070972 0x38cc44041a381fa 0x219a187c79b10e6 0x17a642c87991c66)))) (q (q (q (w 0x19a412682fb061d 0x1b5453985e9156a 0x3f431f863b064e 0x1e6476888668cb3) (w 0x167432c82bd10b2 0x14ec6b480cb02b2 0x5c458c86c318ee 0x1cc59a85250f82)) (q (w 0x5bc25c84b5045a 0x68e08381a301fa 0x22cc5f181a71a85 0x18a4444880d1176) (w 0x1b4436c8a0b07f2 0xc8c5b885df0bc2 0xde463b853b151a 0x118432786c3057a))) (q (q (w 0x68c5b48b6d0a9a 0x18ec0398b350a4a 0x12940b880fd0c7e 0x41c25c816f0f82) (w 0x21ca083c0510072 0x1f426880d51a5a 0x135a0d1c46101fa 0x69e2ca8107820e)) (q (w 0x17fc0d3859f0f29 0x41c02886b5195a 0x3f401c816f00e6 0x1dc05181f28bbf) (w 0x8bc14e89930a1a 0x248c27181ab14fe 0x20fc548893313de 0x2a042d1859f0d9e))))))) (q (q (q (q (q (q (w 0x166c46781a7170a 0x223446487a3057a 0x18fc2ef89e711a6 0x41c028817101fa) (w 0x69e01b816f0f82 0xd7c0ae86ef08dd 0x41c35a86c31636 0xe40b78073034e)) (q (w 0x15a443f41f381fa 0x3542d684cf0cd2 0x156c6ca807d155a 0x1c4047808b02b6) (w 0x7cc292822d07e6 0x29cc59a8c730706 0x162415e83270daa 0x1cc2cd85950b3e))) (q (q (w 0x69c25c84b501fa 0x1f0402880390c0a 0x18ec08385a302de 0x138c5d741f38c7e) (w 0x21fc43e8883110e 0x19a412682fb07fa 0x125c0b480cb156a 0x1ce40f9838b07de)) (q (w 0x162415e83270d9e 0x8b42ca859f0b46 0x3f431f863b0b36 0x41c02880390c0a) (w 0x12d425c816f0f82 0x2c544434039834e 0x135a028c87f1102 0x2be201cc4dd0072)))) (q (q (q (w 0x111c5f485930ca2 0xfd44eb83510cea 0x129450d8b4116be 0x1b72083c0390796) (w 0x50c54f80a508fe 0x1c9426481a90d42 0x16bc2d086750ad6 0x276427b8533163e)) (q (w 0x19e43398a7302f2 0x264c22c8ab517ea 0x2a0436886d30daa 0x32c5a78b570092) (w 0x2be420f87291872 0x10341c0825d1312 0x41c1bc840b18ae 0xfd431f863b057e))) (q (q (w 0x3f45aa8ad116be 0x2d342528b770072 0x42c0f0809e820f 0x135406f89a31352) (w 0x2cdc01c409f8072 0x16ac72d874c8217 0x301c2928af9138e 0x111c2258be90c2a)) (q (w 0x18ec4eb83510cea 0x286c5a08ad107ea 0x41c01c83cb094a 0x349431141a796be) (w 0x175c2f68675138e 0xe147578615056e 0x41c0d3840b18ae 0x2d7c01c863b094a))))) (q (q (q (q (w 0x69e2c98be8820f 0x1cd478241f38846 0x2d743588a7d14fe 0x13e42b784811122) (w 0x31c43b68ab90c1a 0x1c940f9841b1662 0x1b4c505892f0b2e 0x18ec33a8c6b0da2)) (q (w 0x2d7c2d38b4d0c7e 0x286c20c843b081e 0x5b435080391682 0x2d540b78abd16ae) (w 0x39ec5f441f381fa 0x13640f985930b66 0x2d045af80390832 0x2af41cf41f39436))) (q (q (w 0x8b601c83f502de 0xe212ec0fd16aa 0xe7e160835f8ae2 0x2be45a680fd16aa) (w 0xfbe568810703e6 0x58c0168059144d 0x2d5c06f84751346 0x97450d8b5f07de)) (q (w 0x41c0f98af90cea 0xb041b543ef95a2 0x6221fec0fd16aa 0x307c4d181631a36) (w 0x2cc41fe8b5701be 0x19d44e3825d07de 0x7cc57c8b4d16be 0x264a0c4cad1020e)))) (q (q (q (w 0x79c0d089910196 0x178c2fa83070026 0x2d7c2d087250492 0x149407e8b551682) (w 0xe41fa872917ea 0x2d3c31d863f15f2 0x25241488c690086 0x1b3c4ec8df117ee)) (q (w 0x107c540810b079a 0xe40b681710822 0x2be450d8b4116be 0x3f45aa82c101ee) (w 0x3dc0f982dd09b2 0x1042021cb4d01fa 0xe40b88e131832 0x41c0f9804309b2))) (q (q (w 0x2d5a021c18915a2 0x10e083804317b6 0x2d7c07480ef169d 0x2d2c2118be88313) (w 0x164c5628be883e7 0xe41af8af90832 0xaf450d8b4115a2 0x41c0218bdb16ae)) (q (w 0x97607e8b5516be 0xfbe2f68d710d81 0x17dc6b88bcd0c71 0xff601c80fd0832) (w 0x6245a78a4f08e5 0x944550440f96be 0xa7c444880d04b6 0x1d1c065807700f6)))))) (q (q (q (q (q (w 0x4c421c827508e6 0xc2c20780110092 0x31a42d086370e4a 0x384c1f7841b02da) (w 0x15b436789ef09ee 0x2a0436a8a730b5e 0xb640e3819315a2 0x186c20883cd1bf2)) (q (w 0x5c43948bf50a4a 0x2d5c15e803907ea 0x19d41fe8af916aa 0x18fc5a08a1b04ba) (w 0x2d7c26c8bdb0c76 0x1de07e81070086 0x1dc4ec89df17d1 0x149454186150bae))) (q (q (w 0x2be45408bf50d9e 0x19d41f7841b07fa 0x2f6c5ab82bd04ba 0xfd431f863b0086) (w 0x2d045688b5f0072 0x41c07e8b551436 0x102c1af8af88087 0x3f45aa82c10072)) (q (w 0x45469d4077969a 0x1d642e3810b13b2 0x32c5ab80770cea 0x315c4c4846f1872) (w 0x2d545688b5f0c76 0xe141a2810701fa 0x10c2058af90702 0x19d203bcb4d0072)))) (q (q (q (w 0x315c15b83ef06be 0x2be403b8eaf17b6 0x2b4408380430816 0x10e01c80fd16be) (w 0xe435a894713c9 0x23ca03bc59f0e3a 0x1dc47c8d630216 0x23fa03bc0390806)) (q (w 0x1dc02141078216 0x100c3d3891280ef 0x2432128c0390086 0x2fd4731835f04a6) (w 0x18fc31d844304a2 0x10c20183f501fa 0x1adc68180f70072 0x100c1fa80770b3e))) (q (q (w 0xe425286b50802 0xb6c71140778086 0x5840ce81970296 0x111c1f489e50996) (w 0x1f0406f8c1f08ea 0x10141ff80fd00ee 0xe41b684d50d6a 0x11643e040778086)) (q (w 0xfd420f80c91352 0x358c0ce84c10992 0x65c022840311e6 0x101435a84d513a6) (w 0x32601c840106da 0x23dc61a84e314c9 0x23bc47985270192 0x274c26088f91ac6))))) (q (q (q (q (w 0xfd431d84d500ee 0x10c35a80390806 0x14146b1897480ef 0x2432064c6b50072) (w 0x2fd4731835f020e 0xe41fa863f0c76 0x41e07e80f70886 0xe44f28423161d)) (q (w 0x23ca0a5c0430d6a 0x218447788fd073e 0x100c07e814b11f2 0x1c4a0a5c0390086) (w 0x1f4c3e587cf0886 0x18fc31d862501be 0xe420183f501fa 0x43a064c0c90d6a))) (q (q (w 0x37c0b7836d008a 0x6740cb87c905b6 0x100420280fd0192 0x116021814b0072) (w 0x110c0b6810704a1 0x942064c0fd01ee 0x10c20186e1142a 0x167c083414b8072)) (q (w 0x52a128c04302c3 0x944479842506da 0xffc07e84430192 0x10c20180450b3e) (w 0x2f02022c0f70072 0x1f343dd87cf157a 0x5bc3da87d50f8e 0x10c20180fd02da)))) (q (q (q (w 0x1dc02284d90072 0x2c344fb89e4808b 0x32601c840307fe 0x1fbc43e811d13f5) (w 0xf9a07bc16d11ba 0x114021840307fe 0x1f22022c03900ee 0x23e46b188f30216)) (q (w 0xe4201804513ca 0x1dc5ed80430d6a 0x167c2938a90808b 0xfd431f863b17ea) (w 0x2e1407e89e7057e 0x235402180390806 0x1b82022c037008a 0x62a03bc12d0262))) (q (q (w 0x15b42b586b117ce 0xafc1af414b8b5e 0x9462cf80428317 0xfd431f863b02a9) (w 0x94429041558072 0x3bbc4f284030802 0xe402180450d6a 0x5b468184d884a3)) (q (w 0x231a129c0390802 0x100c5c288cf1702 0x223c12987e70072 0x94401b804313d2) (w 0x94c70188d684a7 0x11412889e9111e 0x10c1ff84030802 0xf4a021c039006e)))))))) (q (q (q (q (q (q (q (w 0x2264022c4190842 0x946021803909aa 0x226421584e7144d 0x94e021803909aa) (w 0x26c06680d1187d 0x14d40e681d113e6 0x12cc35886e70e6a 0x5f4240847f0c1a)) (q (w 0x24bc33785db1d22 0x1b4436986d51416 0x23c43f987cf18d6 0x219c4898827114a) (w 0xfd431d8251117e 0x3f40b7844302da 0xe463482530a0a 0x5f402287ac82fb))) (q (q (w 0xe426a889902e2 0x3a74129417d8086 0x102c3bf42518086 0x94e01c84d51132) (w 0x151c36784b31605 0x31ac271848108fe 0x244448085db1d22 0x229447887f30f9e)) (q (w 0x120c0be82531226 0x110c0b684530086 0x5f612880fd02de 0x22640be80451211) (w 0x116021803909aa 0x29c271859311d5 0x120419f8a830e02 0x2b0425884b30d9e)))) (q (q (q (w 0x1fb43e4854718d6 0x23bc47988f71d02 0x114279889711f2 0x5b40b7844304a2) (w 0x114c021848301fa 0x3be436183d2808b 0x10c01c8ee50856 0x102c36184d882fb)) (q (w 0x12942a342518072 0x1b840778d1c84a7 0x3a441298a45052e 0x9444338913057e) (w 0x10c0be8b1901fa 0x94c26c425b808a 0x66c4ee8e9b1d02 0x67427e81970a06))) (q (q (w 0x10c07e804504b6 0x1b0c2108bd8808b 0x2454205841904a2 0xe402288b111fa) (w 0x340444140458086 0x12c45e242519216 0x2b3c29885750ad2 0x120c5e58bb51556)) (q (w 0x5c40b680970086 0x55448640978b4e 0xe41fa8251012e 0x1b4450586cf1506) (w 0x1b5453986d3125e 0x5bc07e844318d6 0x2d4c62382fe812f 0xf1421683af00c6))))) (q (q (q (q (w 0x25c09a84a1093e 0x10c01c80fd09aa 0x242a04bc04508a6 0x110c1af425b86be) (w 0x1764486425d81fa 0x110c12d854706be 0x129436183811872 0x114021803901fa)) (q (w 0xafc12d42db82fa 0xcfe07e8869122e 0x3f443283ed10fd 0x3f45ed844286db) (w 0xe7c1ce836c873f 0xa5c1e283ae86db 0xa5e02180390942 0xa5c09a836d1649))) (q (q (w 0xb6c1e98413067e 0x25c021803907ea 0x25e58c804502fa 0x1f044f98115020d) (w 0xe044c48c390196 0x10c01c86c3070a 0x41e07e886d1162 0x29cc29986070295)) (q (w 0x11fc36886d517ea 0x1f542ed8a810902 0x18ec0b6816f0ff2 0x169c01c83f50c7e) (w 0x23ec4578831121e 0x3f443682bf1232 0xa5c0898ad8822b 0xafc48c888704b2)))) (q (q (q (w 0x13c408380fd10da 0x5f404b891b022a 0x4d414b414b808a 0x10c08381150296) (w 0x246c0be84f1008a 0xfac3814097812e 0xd3420881711a9a 0x1142d380970692)) (q (w 0x10c2022c0430072 0x27dc1e9842b0842 0xe402284b913da 0x1ad436140458086) (w 0xd4204bc0390802 0x10041ff86b51302 0x10c04bc0970072 0x168c4224107808a))) (q (q (w 0x167c47584e30f06 0x23bc4798e9b0a5e 0x140c0cd88f910c2 0x41c0ce84fd032e) (w 0xe407e80450806 0x3b9464240458086 0x3bbc01c84b90d86 0x1e346e241079632)) (q (w 0x2fa42398159093a 0x3bbc04b8b190072 0x45608384d902e2 0xd4421683750dc1) (w 0x2c6420c8c7318d2 0x321408a84211dde 0x10c083824b0072 0x149422e414b808a)))))) (q (q (q (q (q (w 0x321408a8421165a 0x41c1258eef0072 0x4560a580450086 0xb640eb8da51b5d) (w 0x1d641c28eaf0bf2 0x1e341d780630822 0x5640ae846d0942 0x5c412584f101fa)) (q (w 0xf4c5ed83fd09b2 0x25c58c8039022a 0x10c02281071dde 0x31a42a4861a8297) (w 0xc2c0c9818f05b2 0x4d46f886310522 0x2bec25083cd06ea 0x10b40a58989164e))) (q (q (w 0x4541fe83d31c26 0x2f6c26c816d02e2 0x3bbc58c8097020e 0x10c01c80fd008a) (w 0x10643288b70808b 0x2da45b58b610a9a 0xe4252804507ea 0x10c04bc4b50972)) (q (w 0x23cc4538350822b 0x22c432888a28297 0x52c25c84a507ea 0x12d408a84030802) (w 0x5f601c83cb0086 0x92e477865111f9 0x12941fa817d13a2 0x100c200814b0972)))) (q (q (q (w 0xf2c02184b5022a 0x1740b441158072 0x1c145b180f502fb 0x153c09a84290932) (w 0x248402280fd02de 0x21ca16dc043022a 0xb6c26c433f95ba 0xe45b08b690832)) (q (w 0x2d8a16dc045022a 0x126438282751592 0x121c0d181350606 0x1b2c26c8b9502de) (w 0x193c16d83d30852 0xe407e84191242 0x2d845b481150086 0x2af41af42db808a))) (q (q (w 0x8b6116846086db 0x1145b58f0f0071 0x4d403e84d110e6 0x10c07e822d052e) (w 0xb6c5b88b6b022a 0x16845b7422d808a 0x32ec03e81350432 0x175c38f894d1646)) (q (w 0x29cc2d785670c62 0x42c36986d5125e 0x5bc2438abd1502 0xfd407e863f0c76) (w 0xb6c5b88c0f08c2 0xe4116854d07a6 0x454021804516d2 0x32da10cc11509b2))))) (q (q (q (q (w 0x266c4a6824d084e 0x2af406a847d156a 0x10c31f816f0f9e 0x219c489804511a2) (w 0x1004201814b01fa 0x8b610c803907fe 0x10040f885a3028d 0x13840e942978072)) (q (w 0xbac3638af30aae 0x44c09a8881052e 0x109c24d849f0716 0x10040a584291212) (w 0x100c021811507fe 0x219a14bc0390432 0x3f401c8403057e 0x2b7454d888085b7))) (q (q (w 0x23c14b891105b6 0x8b479484290dc2 0xf4408a804314a6 0x219c489804511a2) (w 0x1004201814b01fa 0x8b601c821907fe 0x282412c81351101 0x24442eb84491286)) (q (w 0x8b4064875905b6 0x244c45388670296 0x10c07e88d111e6 0x100c1ff8115008a) (w 0x8b601c82190802 0x96c12e8add10fd 0x3f4022807d045a 0xfd458f425b857e)))) (q (q (q (w 0x175c4fa42978072 0x21fc4f2860f084e 0x29cc14b88ef1e22 0x1b4c36a8949125e) (w 0x11431d8a810d9e 0x27b411680390432 0xa5e15f81150086 0x110c14b835f10c9)) (q (w 0x2bfa14bc22d01fa 0x34e41f2818701b6 0x279421484270936 0x27b4794803901fa) (w 0x23bc0c5886085b7 0x10c07e829705b6 0x62e1168219022a 0x23e448682db06d9))) (q (q (w 0x10c07e818b10d6 0x62e1168219022a 0x3f412d825d10c9 0x4545ed818b045a) (w 0x21ac1b6822c8317 0x96e0c5890d01fa 0x96c12ec16f12e1 0x23e44f284290dca)) (q (w 0x86479480390316 0x62e08a804313da 0x1f5410c81610459 0x10a4419825d0316) (w 0xe40c588fd13ca 0x10c4f682191e52 0xf8c2504161822a 0x10c0b081350317))))))) (q (q (q (q (q (q (w 0x58601c8219022a 0x1f443de845b1ce5 0x18ec591860f0f76 0x26d4435422d81fa) (w 0x1b4c4f7892f045a 0x110c540807d0d9e 0x28240b78113026a 0x3242eb844909b2)) (q (w 0x27dc4f6875913ca 0xffc201840102c2 0xe407e81150432 0x34b2064c0450086) (w 0x2204488811581aa 0x58607e88670f9e 0x29a210cc1550f99 0x1f410c81551db6))) (q (q (w 0x214a0aac0fd008a 0x9440aa88651a02 0x55601c83f501fa 0x1f5444381151231) (w 0x1f40b0815510da 0x248208ac0fd008a 0x102c20c81558d86 0x2d845b480430072)) (q (w 0xd7c5b84161808a 0x118415e8b6b02c2 0x3fc3274161808a 0x21cc06a82bd02c2) (w 0x134423084870a9a 0x58607e804500fa 0x74c30a85130cc5 0x27b44f284290bde)))) (q (q (q (w 0x1004201804309aa 0x34e20e9c0c90072 0x86619d83390032 0x864116c9d109b1) (w 0xe407e807303a6 0x452039c0c90086 0x58403980390806 0x23cc453822c80e7)) (q (w 0x45601c84030086 0x5940b18aef105d 0x10c09a804501fa 0xebc6be817c82c3) (w 0x58426a84a1078a 0x4d4022803901fa 0x3bbc4e841618086 0x4d458080c90072))) (q (q (w 0x5840c5817d8086 0x10c01c8073026a 0x68c1f7864e80e7 0x1cc25c80c901fa) (w 0x11602284870086 0xffc201840115f5 0x27b406489f70072 0x112064c0430972)) (q (w 0x11603980c902c2 0x1140b7809709b1 0x44c56b40738086 0x228c58088711076) (w 0x12e425285a31162 0x1cc08a817d0086 0x25e022816f09b2 0x45404b824b1611))))) (q (q (q (q (w 0x136425284b900e6 0xfd4021804502de 0x395c5f440438072 0x112c5068b31008b) (w 0x10c2058419088e 0x2d7c33a8039094a 0x112039ca1b1682 0x379426584470896)) (q (w 0xe41e584d50086 0x2762022cb5f1436 0x10c04bc5990216 0x1ce5a6807315f2) (w 0x2dc403e85991895 0x3f436184191dca 0x32625a80430072 0xcec00c827316d1))) (q (q (w 0x3a6c5b0411581fa 0x45406484fd0a06 0x245474882528193 0xe425a84191226) (w 0x34ec1178834822b 0x134c12481e70342 0x60c14a86850406 0x320c13c80c503d2)) (q (w 0x124c21680cb01de 0x18ec2378989092a 0x10c26a80fd0c7e 0xe1c1c083850832) (w 0xe425a8deb0d86 0x193a062c7c10976 0x2bf406241618346 0x1b3c36a893314e6)))) (q (q (q (w 0xfd431d81151502 0x3f416e84430072 0x12d427684bb061a 0x23f47408a0c818b) (w 0x17642a3411591f2 0x31445688b11152 0x110c0648161022a 0x1f0403984a501fa)) (q (w 0x1344160833e80e7 0x153403e8c0f0c9e 0x1852062c0fd08c2 0x340c1c282bd0b16) (w 0xe4252863f008a 0x2d5450d8b410cea 0x34bc23940c981fa 0x106c62b8351088e))) (q (q (w 0x286c5aa85f50192 0xf2c07e8b5f1682 0x175c2a340c98072 0xe147578615056e) (w 0x153408ac6c30072 0x3240838b6916c2 0x1ce25287c100e6 0xe420c809715f1)) (q (w 0x2d340218a1b1682 0x108c0d38e12812f 0xe40b88097068e 0x25e26c8b5f1436) (w 0x12cc541843d155d 0x1b3c066848109f2 0x34b43b6836b141a 0xdc31f86a1174a)))))) (q (q (q (q (q (w 0x96459882c10cea 0x17d407e8b550836 0x2d5c04b8b4d1846 0x93c341403780e6) (w 0x14a455b4097817a 0xb640e38097140a 0x12bc31084b10be2 0x15dc1fd861b0c2a)) (q (w 0x1b64542852519fa 0x1a84021803907ea 0x1b44505817102da 0x18ec19186d514e6) (w 0x2d545ab82bd0c7e 0x7cc20c409781fa 0xe404b8af90816 0x25e50d8b4116be))) (q (q (w 0x139428283c90669 0x196c20987270b8a 0x5e4448847308ea 0x33406881130232) (w 0x2b9c6b087fd0196 0x106c62b825901fe 0x27bc4a48a83012e 0xaf419186a10d9e)) (q (w 0x17d401b84d902da 0x19d45ab8b5f16aa 0xe407e863f0c76 0xde03980430a96) (w 0x256c1d48e9d144d 0x2dc204bc04313da 0x27d434084270832 0x118402189ed0072)))) (q (q (q (w 0x252426c8c0f16c2 0x2e943d086cf0bae 0x11f423082c10c7e 0xea422a40c9981e) (w 0x4940b681290942 0x3242a641078086 0x25c03e84d110e6 0x121c07e8073006e)) (q (w 0x32601b8073012e 0x3f443382ed1221 0xe402189ed0832 0x4a62cc8042824b) (w 0x49422c82ed1205 0x4a4210841307ea 0x10c4f6803917b2 0x358428385c4824b))) (q (q (w 0x245c48986d904b2 0x4a44e18125120a 0x2f6420984210832 0x1cc01b89ed07ea) (w 0x27bc01c80c9018a 0x18ec19186cf1506 0x49607e84430c7e 0xa8410b80fb0139)) (q (w 0x139422c85070af6 0x183434886ff014e 0x24bc33783bf142e 0x11fc24089ef1506) (w 0x1b4c36a81eb06d6 0x2e942ec8bd10d9e 0x21e4437879b1106 0x18ec092888510a6))))) (q (q (q (q (w 0x152c01c83f50c7e 0x114c01b84830086 0x3f422180c9018a 0x123c27240a782e2) (w 0x1c9c2e185c50832 0x196c54184130842 0x44c08c86cf093e 0x2b9c19180cd01a2)) (q (w 0x221c48c825901fe 0x20c445787b30ff2 0x5c4053891b10da 0xe431f863b02da) (w 0xdc02189ed0a96 0x110c06480c500e6 0x29e03984d901fa 0x283c37381190cb5))) (q (q (w 0x12041df80cd01a2 0xdac07f87ed08fe 0x18fc0b687a1151a 0x96444b881909e6) (w 0x23dc26c80fd10c2 0x23e447e8e8110f6 0x32407e8443014e 0x1c4455740a780e6)) (q (w 0x1b3c5078a830226 0x18fc31d84430646 0x3f43dd82590fa6 0x29c3ea87bd0fa2) (w 0x29e03980370192 0x3162158bd909b1 0x12c4373837d0075 0x7342bb83fb0cba)))) (q (q (q (w 0x1b642d78cfd0a4a 0x1b4450583f50c76 0x1b5453986d30ce6 0xee01c863f174a) (w 0x2db401d859116e1 0xaf408385e502e2 0x136402180c508c2 0x35455a8ab3049e)) (q (w 0x203444488b708c2 0x21cc24380c509a2 0x3142a6807d09a2 0x29c01b807301fa) (w 0xc3421082108077 0x32140b68bd90252 0x3164f6803909b2 0x3bbc062848702c2))) (q (q (w 0x1cc01b80a70076 0x16443898af8806f 0x18fc31d859913b2 0xb04021803907ea) (w 0x2d5c5a680fd16aa 0xe47728f1c8077 0x3d44bd856280e7 0x1c8401480731afa)) (q (w 0x2a2c0b181650b32 0x2c0401c80fd09aa 0x762053c043026a 0x2dc42cc80c58216) (w 0x121c60784270832 0x29c04b849f16c2 0xe401d81351602 0x2fa201dc043006e))))))))) (q (q (q (q (q (q (q (q (w 0xd442cc8097888e 0x2d045af804318ae 0x29e01c83cb1436 0x1a841b58bfb16f9) (w 0x19d402184d902da 0x2cc407e8b550582 0x320c10481888193 0x10e41e283cd08e6)) (q (w 0x286c5a0804306a2 0x33601c8b5f18ae 0x2d5c5a680a70191 0x8240c140a78076) (w 0x10c07e8c4705fe 0x37ac10380928193 0x3a40588b6105fe 0x59401480c90022))) (q (q (w 0x135425a8a8b02c6 0x10c09a8b010072 0x3bc0648b5281a3 0x2c0401c89890ac2) (w 0x3d61a88043026a 0x6740cd8275162d 0x2c0407e816d01ea 0x108402181350742)) (q (w 0x128424f84d9085a 0xa045b740ff826a 0x93417f81e9040e 0x11f454188b3155e) (w 0x2db4635894d0d9e 0x10c31f863b02e2 0x303c2ec84610582 0x3ba405980c8820f)))) (q (q (q (w 0x193c0838a8b02c6 0x104c07f84870a9a 0x4d458080d1093e 0xee01b803b014e) (w 0x114688807105bd 0x12bc5ae40458c76 0x1a842928a7d07f6 0x13640b6817117ea)) (q (w 0x1c9415e81ab008a 0x2d5c5aa89d915f2 0x3f431f863b0cea 0x16442cc803907ea) (w 0x10c01d80370b3a 0x3bbc2528114808b 0xbfc2e48148814f 0x127c25085610aba))) (q (q (w 0x2c04039854d014e 0x166407e8045026a 0x11602180370076 0x164433183f117d1) (w 0xe45af8a1b190a 0x29e02185991dde 0x10c01c85910ca9 0x3441d084d902e2)) (q (w 0xec02280a7026a 0x3da01bc043006e 0x166c021403b8356 0x2bfa01bc037008b) (w 0x26242cc8335005a 0x37c021803908ea 0x34601b80a796be 0x64207bcbdb006d))))) (q (q (q (q (w 0x27c238844d005a 0x2bfc0b18059092a 0x37c51c816f143e 0x27aa02cc03701ee) (w 0x16645b780711d9e 0x18ec099868502ca 0x10c01b816f01fa 0x27aa04fc0d100b2)) (q (w 0x44c69589670142 0x2bfc0b18b6f00e2 0x5bc31d80db1b0a 0x222445b8461006e) (w 0x3f403e84d110e6 0x203a050c0d100b2 0x1f426880a1013e 0x5bc50f80fd00b2))) (q (q (w 0x2a2203ec0d1006e 0x4442e48d310c2a 0x296c17f8385070e 0x306c10484bb0d86) (w 0x36c0648b631886 0x4d45458b9302c6 0x1645b48b6100fa 0x10c01c80fd01a2)) (q (w 0x10c2cd803702de 0x2be422c8b4c806f 0x16642c883ef13b2 0xdc02183f501fa) (w 0x16601c84d516ae 0x16742cc803b0e49 0x1b3c4f7829d0086 0x17d412c863b0646)))) (q (q (q (w 0x18fc20d80fd16aa 0xee07e8b55057a 0x315c7098dff0199 0x2d7c02185910b32) (w 0x16401d803902e2 0x32c69d403b96ae 0xec551816680b3 0x1c940d58b57057a)) (q (w 0x276407e8b550b3a 0x6ac02c80430b32 0x16642ce89d90e4a 0x3f45aa80430c76) (w 0x1ca01dc0a716ae 0xdc01d84b913da 0x2dc40628c0e80b3 0x12e407e859107de))) (q (q (w 0x166402c84870076 0x200202cc043006e 0xea455d88051aca 0x32c0ac80ef0942) (w 0x10c25c84d901fa 0x8746414073806e 0x327c10883cd0416 0x26245938cab0822)) (q (w 0x13640b880391c26 0xec25c89f713da 0x1f60e180370086 0x1cc5c680f50941) (w 0x384c216807d02b2 0x16442ce859917b2 0x27b426c81710072 0x10c01d84b913ee)))))) (q (q (q (q (q (w 0x952039c059006e 0x313c24f85611b6a 0x5c40b08e13026a 0x164401d84b90072) (w 0x12e426c8043006e 0x39ca01cc0370076 0xe4243404383ee 0xe6201cc05900e6)) (q (w 0xdc01d803902de 0x190c48a4037808a 0x37f447340398c92 0x1e7a01dc90f118a) (w 0x381447340458c8e 0x1ce1e383aa80b3 0x122c03ecd5111bd 0xdc5058a490076))) (q (q (w 0x28601b8e3a813f 0x29e016802908e9 0x31632186451225 0x1e7a022c4130089) (w 0x27144ab40c98826 0x29c19a40cd9bfa 0x346078898308ea 0x199206dc64711cd)) (q (w 0x2e7207ac037023a 0x26da07bcbe90826 0x24ea07ecd0302da 0x191c01b83130d46) (w 0x22e445a80fd0d72 0x1e4a07fc4a5118a 0xe440f880f50502 0x1f3416489fc81eb)))) (q (q (q (w 0x5bc0b880f5121a 0x165c4a389771baa 0xdc17184a51ba6 0x7c40b8857c820f) (w 0x165c4a389771baa 0x42e01b82e31ba6 0x45632082bf17bd 0x41e083810b11bd)) (q (w 0x1fc466d8929157d 0x237a07ac03701ea 0x2fa420980f51036 0x7cc6ea859302e2) (w 0x25dc07f84a5020e 0xdc6f482e30b2e 0xe4433240f58c8e 0x239c02c8c3d020f))) (q (q (w 0x3fc25280f5121e 0xdc171859712ee 0x23f40228a6a81eb 0x3d407e88db11de) (w 0x164407f8313094a 0x23140648be8808b 0x3fe49e803a81eb 0x3102085c5431921)) (q (w 0xdc554411994d6 0x3446848334824b 0x34607884751bd2 0x1f2094cf030c4d) (w 0x103426e41499786 0x39020bec16d02c3 0x18520c4c19d09fa 0x130c2638eef0d52))))) (q (q (q (q (w 0x5b465484dc8317 0xe0426e41a38cc6 0x34423a8d0302da 0x2c440441d381e2) (w 0x7662398e290baa 0x17320f3ceef0cc5 0x7ae23786150a2a 0x3fa0fbc4470896)) (q (w 0xc4c252859900b2 0x11405089150c9a 0x166448740ff806e 0x168463c42038f3e) (w 0x104c101420b8c36 0x3fc26184c70232 0x239c4628313094a 0x11405089150c9a))) (q (q (w 0x37a407b87f881ff 0x19344738313094a 0x28407f8045122a 0x5f43d940f7806e) (w 0x398c4a0874b1c66 0x245432688c50626 0x323c7574211806e 0x1934189816d09ba)) (q (w 0x23f46818211122a 0x11405080ff01ee 0xe448d4045806e 0x2865e18b748073) (w 0x2faa07bc391175d 0x3fe487871d0192 0x107c23980f11a71 0x85e01b89648423)))) (q (q (q (w 0x86677f83811871 0x41a116c64b1185 0x1fdc4868953023a 0x41e01b82e30c96) (w 0x41a117c64b11c9 0x8b41178ef30b2e 0x11425284c9042e 0x93e22183208497)) (q (w 0x11cc69c80b10ba9 0x85c2c88ef28163 0xdc4b1424b8496 0x94e0798c6c84a3) (w 0x4142e782a70cc1 0xe146b4871d09ba 0x3bbc51189d70a76 0x92c12ac5ed0c2a))) (q (q (w 0x15641734259808a 0x414078893105b2 0x4161c28d6909ba 0x2e5c30a8eef13ae) (w 0x92c12c8a230bda 0x46438e4045808a 0xd1c1a285cd0497 0x2c612580b084b3)) (q (w 0x22e453580c911dd 0x11658c80448193 0x24d4320892d19f5 0x246a12dc0370497) (w 0x1e7a12ec6470c96 0x104c2cb827392f2 0x21cc43f859317d2 0x2fc213ac25d094a))))))) (q (q (q (q (q (q (w 0x96c13ccbbb04da 0x9742c9871d0b2e 0x96e0228de904ea 0x37a412d8447034d) (w 0x1904496824e834f 0x3da13ac93504b7 0x104c39c8beb09c2 0x220402881250eee)) (q (w 0x974439887f110e 0x96e01b825a80a3 0x3cda14ac93504ba 0xa54658836f1056) (w 0x129402280510b42 0x4944334297834e 0x37b46e083151bb6 0x8dc252825d04b6))) (q (q (w 0x8dc13c429d8b4a 0x2fac209829c8583 0x69c02882970e3a 0x203a14bc4a5008a) (w 0x1dc41986f1019a 0x58c05381130262 0x5bc06f8b931346 0x28601b80a0853b)) (q (w 0x114028829d052d 0x2c52028c4a5034e 0x146c5f441a7951e 0x144223894708de) (w 0x284442940519bd2 0x21ec2ce81d312ee 0x2fa42178037008a 0x11444285991bd2)))) (q (q (q (w 0xdc13a429780a2 0x2d6c6dc8f2e84eb 0x9d416dc0f1053b 0x9d62ce825d02de) (w 0xa5a16ec3f917e9 0x3754028859904ea 0x1446f48599012e 0x21746cd811480a3)) (q (w 0x164c38e80970582 0x21dc473825d1bd2 0xdc02888e5008a 0x8dc6cd8bb6822b) (w 0x9746f489cb028e 0x1e04505892d006e 0x21dc252811500fa 0x45602888e7008a))) (q (q (w 0x51a11bc0371359 0x1644470859d135a 0xdc6f48051022a 0xe6062803880a3) (w 0x2e94062c59712f1 0x189c2eb8619056e 0x1c6c4e2892d0eee 0x221c1c886470912)) (q (w 0xdc43b887310fe 0x3d607a890e822b 0x92e01b85970495 0x9b413d81590539) (w 0x4542cb8d190496 0x164c38e8be90826 0x129402281f31baa 0xf7a125cde900a2))))) (q (q (q (q (w 0x243c3d9839100f6 0xd4c4d98647118a 0x56424584750e2e 0x19842e4827b0226) (w 0x3464209816f02e2 0x92c06d82db006e 0x129408a8597028e 0x104c38e8dd5008a)) (q (w 0x37a40f9859317d2 0x5143cd411580a2 0x21cc43f88871102 0x175c28b81ee83e7) (w 0x2f020f5c1eb08de 0x22fc3e18859057a 0x18520f7c7e5117a 0x175c3d589091d56))) (q (q (w 0x29cc24486270722 0x1b4436a89c51416 0x92e01b83250d9e 0x92a13ac95d1c7d) (w 0x7ac0f784130c8e 0x1ec6d686ce83d7 0x1ecc1c88aeb07f2 0x243c48a886d0faa)) (q (w 0x7ae01b81eb118a 0x114c078882b1c35 0x7bc49a81ea83df 0x5c420f8c6903e6) (w 0x16840a385a102de 0x4546f48045094a 0x27044e541eb80a2 0x36c2d08b15028e)))) (q (q (q (w 0x7ac47388df11c2 0x7ae08a8de9094a 0x92e01b8647176d 0x92c48a864d01e9) (w 0x18f43138dda81eb 0xcd43bb8d2901ea 0x122c23a89c51492 0x7cc13d811302b2)) (q (w 0x79c2eb803702e2 0x17c42d28be90826 0x3d65f481e70b92 0x23840a281710f49) (w 0x3d445a88e711be 0x37a402284a503d6 0x17f207ac11500a2 0x37520f5ceef03ee))) (q (q (w 0x37a408a81eb01ea 0x4562c880f580a2 0x7ae01b8ce5117d 0x137c3d481ab0f31) (w 0x7ae32381eb0502 0x1a72068c2db01a1 0x1ecc0d58aeb00f6 0x241c48a886d0faa)) (q (w 0x34449a81eb118a 0x37a40a3816f02e2 0x171c2b2859d03d2 0x37541e7811503ce) (w 0x25c2178b2b0996 0x3bbc07a859917d2 0x39f2028cde900a2 0x3460de8c630e32)))))) (q (q (q (q (q (w 0x1dca07ac97b147d 0xdc23984750826 0x6fc0798b5a822b 0x17c093818281e7) (w 0x21fa0a3c96b1942 0xa520f5c87304e6 0x32468189b702e6 0x7ac02882c1126a)) (q (w 0x251c5f584130b2e 0x1142c9825d0e3a 0x3bbc07e41f3894a 0x7ce02881f303ef) (w 0x282c4df81291271 0x21745db89d50356 0x165c4208279062e 0x239c4a384a511ca))) (q (q (w 0xdc06d88dd10ee 0x92e0918a868253 0x1c740f981f70251 0x4a602880450b26) (w 0x7ce26184c70231 0x221c44081250826 0x974252887310fe 0x2434163890883ef)) (q (w 0x1e7c450882311da 0x340c1bc80a10406 0x104c12e84a509fa 0x4944794273806e) (w 0x284442c428191de 0x9ca14ac0371186 0xd9423a80f1126a 0x168427e8d0303e6)))) (q (q (q (w 0x9ce01b866683e7 0x444038844305bd 0x54c0a882ef00ca 0x7040ca8e4104e6) (w 0x684690802f0256 0xe141c3852318f2 0xe9412e816d09ba 0x11d40f985a1126a)) (q (w 0xa0401b8d0306ca 0x24d41d282950406 0x104c2d0825d094a 0xdc26181f317d6) (w 0x2eec3908146805f 0xbe0f9802f01e6 0x7da032c127030d 0x1cc0288045005e))) (q (q (w 0xd94105402f8252 0x3bbc2e38d030a76 0x130c263818b0232 0x17545f2897a80e7) (w 0x19609580648223 0x9b476381b9055d 0x144039802e824f 0x3446cd8148805f)) (q (w 0xdc47380db094a 0x4ae508885c81a3 0x4aa0a4c03704a6 0x4ae01b88e5028e) (w 0x14fc3d2803f0711 0x194400b83f507f2 0x5240958301060a 0x340c1b280d11082))))) (q (q (q (q (w 0x237c47388db094a 0x1cc43b88e511c2 0x144022802f116a 0x49444040178252) (w 0x1294439887f110e 0x5b479e402f8072 0x24345e78908807f 0x71c31486271046)) (q (w 0x20a4505879f06f2 0x28407f86971a06 0x2eec51d80c9176e 0xc140a787211c82) (w 0x104c01c84a50602 0xdc38e894717d6 0x2fac209802f007e 0x4a400b871d128e))) (q (q (w 0x2502017c051008a 0x1f45dd87771b36 0xfc01b84a50e42 0x21dc47380390e3a) (w 0x4a40288045005e 0xa9c6b4402f802e 0x173c30c86150c02 0x27143bb86230bae)) (q (w 0x764209842f0912 0x191401b84a51a06 0x221c44083910ad2 0x1c7443d887310fe) (w 0x8e44bd82fe80fb 0x48c6888685011a 0x30cc1ef40a182da 0x34601b83910f3e)))) (q (q (q (w 0x11403e80a10b49 0x1440948017005e 0xbfc1028182805f 0x34a40a3814d00fb) (w 0x366c5a140a184da 0x3fe01b85690c8a 0x129407f826f0141 0x238446f88e700a2)) (q (w 0x11401788770252 0x5c2d280170e3a 0xbe2ce80178252 0x25043de86cf1e8d) (w 0xdc44289b702e6 0x28416388808143 0x1442528d0306f2 0x21bc43c880310f6))) (q (q (w 0x25dc44388850c86 0xdc0178979008a 0x3fe2c880168143 0x93a094c2bf16b1) (w 0xe44a086cf0496 0x3fc0508935006e 0x342a01cc051005e 0x340c658825300ca)) (q (w 0x9b44b4818904f2 0x5c02884c30072 0x1e6a01cc02f0142 0x14b403d816d02c2) (w 0x21cc323859d12ee 0x221c43e803710a6 0x340c0398017008a 0xbfa050c0511dde)))))))) (q (w 0x24c23782090b92 0x5f40b180290702 0x48c68881a309ba 0x3bbc681807302da) (w 0xe4050802f0b22 0x14c051002e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(6,1026919682631073927),(9,1026919682631073931),(11,623995230677444889146438566082),(13,96217066496016),(20,623995230197816030781236592822),(27,95),(28,623996742166760800759678877890),(29,856730678146176996341057290266),(30,14362820694),(31,106665245892765),(33,4243016880121228509206),(34,8966113035201688485947),(35,900821640501395593),(40,623995230197816030781236592796),(44,9298140883638609731611),(50,1022419930287661190),(53,16616688715103144019930474951534026758),(57,75264598429083513354993821),(59,1080966725309087856),(62,58639802135330033620893830),(74,16712106089),(75,69521389057112788866498754),(79,8458388799046729633446774136520730),(83,14429577351),(84,66498742218954119836795020),(87,842270998262898835),(88,4929204954613326640629490797461686),(96,76473745654671270527860930),(98,16174759999),(99,1053937981860438159),(100,601709589702678867064826585150),(102,37783101309053563839307802),(104,6774857160526124880397694786846734),(107,1089998668676251814),(108,842274297670213779),(109,138553095888986),(117,69521167570066619963170950),(121,8966158069546815512711),(122,601709588411321238805166506118),(123,109412398870107956041179215),(126,1085492869354504349),(130,344407132474565966465382710799744112205992),(131,5030616990238028941509873162117179),(133,136905372393641),(136,73450582438299420706955402),(138,64985297241889629805297678),(140,73450766905741258387980482),(146,316950433158366403938015133775),(147,616567590331079147607972741289),(148,1042418960044743255793500348454),(157,626468388938756412872705859722),(161,386577386038278509654456906192164514570246),(162,4612194984015327518737),(163,73449401725068868234485894),(165,1080980472493310064),(170,601709589665843972449458782402),(171,4612208498113818263615),(181,100615851294873),(186,131955691208861),(187,80273610948643),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(198,873791246241448070),(199,873793445264703622),(200,873797843311214726),(207,1026919682631073959),(211,1634875391796404316),(216,10846928735012546469894),(217,76171477315281164491440278),(225,16242229475),(226,55012618834602977764950150),(233,343042845786121412526762780282857601818770),(234,8486331036855090684078),(243,1121530463741853896),(245,4746593934772147111406158733787194),(247,8966085996559346057350),(250,10994520702001000833034),(252,10994736881380184383498),(262,1053944579064430763),(263,1053937981860438154),(264,1094498968695095482),(267,1048635),(268,14430052505),(275,6774919088359350094984720541106190),(278,136353267327054),(279,136354072633434),(283,925743),(291,797232803033186448),(292,131953275027600),(295,11807033199947460640830),(296,1048638),(297,118210990366855),(298,626472924476845013411395461314),(299,1139536063473664160),(300,73753441168072726898352322),(301,1116992773347606590),(302,16913465473),(303,11289668611578937106450),(304,13355929156955920621615),(307,5132048865247069985325532231336082),(311,1094498968694874259),(314,279802862029867668126399135791),(315,1089973376486105234),(317,9298001285247925452954),(318,842270998598467723),(322,103916131229862),(323,139102986346675),(327,810743601982406702),(329,134700644655253),(332,1139543212178292896),(333,918844286824349742),(337,7158165463547801428106),(348,91277699766002145972051985),(349,4722888963653842223154),(357,12416393279),(366,38689795660246588066299921),(370,7505387856700126030729720984199195),(371,139104060121269),(372,10537320590),(377,1099011913835569335),(379,14429921343),(391,111230030769545052141977658),(396,38689906390257224972222514),(397,316941063208429071974319644701),(398,4169211886128809058326),(410,1035941177416278150),(429,1414189110826254383),(430,12027736550504451858438),(440,1035945575865450695),(441,9335169527061702738093),(442,120960977576075),(443,1035945575865442438),(445,1540282755446235158),(461,13651712112015071395890),(466,95663820357678),(467,8929210537655454359691),(470,981897982156300426),(472,1053962173263995018),(473,124829523650768629538807846),(475,12322848430735546228806),(477,9298262516566905512115),(480,1802385),(481,126941195970631135958482956),(490,1139544311555612853),(492,1121529362954821816),(496,833265998702715032),(503,9335174031209676587160),(507,992862067351006255389415669826),(515,990912328303599755),(522,2028466291749516060052333485178886),(524,1085492868750647490),(537,1089990970954121427),(538,981902380739747986),(539,1089988771796639890),(540,1089990970819895442),(545,136351656902713),(546,1049465171377447046),(550,121508115734677),(551,118209782366271),(559,10478165015062468829203),(563,15436898511),(578,2028384577732141402395546015252498),(607,95667712679960),(614,34760233285634986286137366),(617,1026919682631098536),(623,576494840318345254),(627,8634067138824709456011),(628,307042983687456028022492430370),(631,1117027414004367540),(632,16242262243),(644,76473745663672971553325268),(655,73450766883216111613165715),(663,1089970077414260850),(667,13282196226605859799080),(676,1080992019110232232),(681,96218006110353),(700,13651113095330943262770),(704,599229175598796675348692066443),(710,1080994218401956012),(711,1135037413930541228),(741,8929210537655118815371),(745,316947410622388883936128917566),(755,56523849801498871179108369),(756,111230030769542853118722102),(757,921139219441970303187357958226),(765,9298262528113656627335),(769,113809252540462),(773,968376736504209471),(800,237503102304318),(808,563012083009683536),(809,14499438098204019736582),(810,623997044361407779714067169424),(811,8929061902373466005673),(815,9335151500564874297500),(821,783706608773414975),(822,3318031),(824,3547409),(827,3547417),(829,3547421),(830,14499591230488700059682),(831,6937183316949163745137512682283054),(834,96218006110347),(836,3285287),(838,3350823),(839,14499591248083033849922),(841,247605539200129040543652315146),(842,3219755),(845,3219763),(851,3547439),(855,128106997809320),(856,14942313105852063088706),(857,80273610948675),(863,3547447),(864,1139547611231649980),(865,1026942225773822146),(866,7484662275141285982646296732287038),(869,1103514963975757970),(870,80273610948709),(877,1035908187906162790),(878,2028448957264014187361744988487686),(879,1089951383434608754),(880,1080944184179867760),(881,702641815480746012),(882,1116972981198831736),(885,130872972157224902868721678),(888,1053922586415644778),(889,3023183),(892,1053937981860438171),(893,3514703),(900,3449175),(902,3514711),(908,1859759),(910,15705358563),(911,136355885244595),(912,136355885326525),(913,76472970801336635897733314),(918,2941263),(919,9335174031210079281335),(924,3383659),(925,3416427),(927,2974043),(930,136128068501605072126751667825461067702278),(931,6899884008972029911054),(932,481917598875992078),(936,73450287285873046319087750),(938,13614120515346264375370),(940,9335151511563212128460),(941,35063091988392191935791142),(942,3449203),(948,10738180177),(951,3088753),(952,1139544858761240749),(954,9003105606939157643476),(956,38689094629935189986885658),(957,100616052613262),(962,100949254004974105169363023),(963,8458366497383761163935109322858522),(964,34760011924705551143452694),(965,118209178165311),(967,284758853980834210783664201807),(975,38689574245281106435366974),(987,684627416971264024),(1004,2842959),(1024,819735405792378934),(1026,837749804301860922),(1027,136905574195409),(1029,284757342233196325944452268046),(1031,927821796849270862),(1033,963869287847886934),(1035,981864992377716826),(1038,968374534997680271),(1040,29059186750),(1042,824256598411174023),(1044,1026919683100868776),(1049,1134987379708313724),(1067,810743601982406719),(1082,9150548933144977547322),(1167,196819561537603),(1168,8966171583096624423118),(1169,3383655),(1171,11179006162634902126614),(1173,103366643605651),(1174,3547457),(1175,3449209),(1176,9335174031210683580598),(1177,3383599),(1178,12215238719),(1179,76472970648196653763477643),(1183,139104932765880),(1184,227057741840446),(1186,36574175471422335722242073),(1187,133605831188693),(1191,3481959),(1192,19109822912278910582534009236425588762),(1194,76171514069136283052466355),(1199,133605831123122),(1200,8634098644228005576842),(1205,1094478076094898346),(1206,108202698242195238399959087),(1207,230906032275512),(1209,12483739711),(1211,102266259095598),(1212,12483674175),(1215,11745280145),(1217,118209782169742),(1218,2028466290842674116885172300431366),(1219,1139547611097219256),(1220,118211527385238),(1221,3023207),(1222,316946806196426614562297086022),(1226,70375052918840),(1227,8389378110),(1228,139104596893867),(1230,13208332681419566997542),(1231,279253966913847318),(1232,1139547611231568050),(1233,14429659278),(1234,963850593868234838),(1235,126456924520550),(1237,100065357193279),(1239,21475885115),(1240,574467049787519330996915929222),(1241,3481935),(1243,16174882976),(1244,232756908816962648371078971406),(1245,21476352062),(1250,3383643),(1252,2170475350252355925755882562535503),(1257,1139536063943426208),(1258,230906032537662),(1259,1139536064882999490),(1261,1117005969499996217),(1262,9150404814659709632569),(1264,3481903),(1265,139103590367388),(1266,1026937277300465858),(1270,14765744323),(1272,827014676888993628745944915982),(1275,16980418780),(1276,3383639),(1278,70375052869679),(1279,100616052523143),(1280,1080962878159519856),(1281,2810191),(1283,1040432131183337622),(1285,3416445),(1288,66526762164271),(1289,113811198787734),(1292,16980418748),(1294,27918336062),(1296,102815075868819),(1297,139104933011640),(1298,133606032556210),(1300,28723642430),(1301,120409073827982),(1302,120410953146515),(1303,78624410157102),(1304,73146948904731627220058258),(1305,102814740168794),(1306,96217603424395),(1307,102816082477195),(1308,14430003350),(1309,102816552321087),(1310,56523739179596072250032191),(1311,8633918497494601515146),(1312,1139547611231699122),(1313,1139540461855793340),(1315,3383631),(1316,3416411),(1317,2842967),(1318,34760011924706101771681818),(1319,1053958323832209555),(1320,136353804197974),(1322,139104933011688),(1323,2941271),(1324,284757342233196325944452268058),(1326,120960977551547),(1327,990912328639307915),(1328,8929260079443331440723),(1329,13208413754460270542886),(1331,783706608773414958),(1334,1035923583082487942),(1335,16711983288),(1336,102816686727315),(1337,3481969),(1338,3039567),(1339,13318846477486608433158),(1340,284758551601733291994249576486),(1341,1508769654561849426),(1345,3383667),(1353,2842935),(1354,2454451367623817491130021256298518),(1355,227808473316528056540720521230),(1356,102816753819802),(1359,3122240455364105195389349438561857214248787978),(1362,896316943107276935),(1363,3416435),(1368,34760565381055563587575855),(1373,118207634554904),(1374,136349642858551),(1377,12359881541468409315402),(1378,1121528812662317265),(1379,120960977617083),(1381,93695551328666912121282582),(1382,29059186744),(1383,1711436585998639196),(1385,1026919682966642856),(1386,10335928343),(1389,31435871654542306642878486),(1391,316949224232528776009641082936),(1392,113643749955255696299327544),(1393,7626800101776549144912080545464376),(1396,28455206974),(1398,7302553858654636807934968194465862),(1400,1094498966950027442),(1401,3481963),(1402,3984978645767281827866),(1403,76473708765686722736128212),(1405,5132066196407620016681475903127746),(1406,1657454963591094352),(1407,10268885134),(1408,14698438810),(1410,8670956114573656211590),(1413,16175038671),(1414,9335147007963584700620),(1416,16913399937),(1418,1711436585461702748),(1420,1761475),(1423,1657393389933256784),(1424,3449191),(1425,113643749955257344492765209),(1427,8412706207741305774230),(1428,136351858401432),(1431,68312057283006301863329838),(1433,16711614569),(1434,9298280542513307353309),(1438,69520134534379144305860742),(1439,8486326530506415587462),(1442,64684431255916228755112022),(1443,163425616307353245215308726278),(1444,139104932520117),(1445,1121529914053157077),(1448,264948790558054204299589271594),(1449,120409141239978),(1453,1094477526070509718),(1454,8043708236831480209423),(1459,1094477526070542490),(1469,124806851911818),(1473,136905573867689),(1475,10335953035),(1476,1103503417425625244),(1479,133603012305043),(1481,12550611091),(1482,139104597270716),(1483,16712106153),(1484,120410617782426),(1485,1094498968359362743),(1488,720660063086346303),(1489,70730278001252019864174786),(1491,24361566270),(1492,120409141239986),(1493,3514715),(1494,316950432973840416405763801162),(1495,13356005721448725102666),(1496,32342381650910976496230442),(1497,134702725243050),(1499,228707009282110),(1500,287236849347507371761057022026),(1501,1099011914909311159),(1502,233105055793214),(1503,8966176068551893532811),(1507,139104530301141),(1508,113809789468811),(1510,1121530463809020113),(1513,981886983818403975),(1514,824254399454986286),(1515,120960976576587),(1517,1802393),(1522,14430126215),(1524,8486470663288825381058),(1526,626472924476817994559859818664),(1527,1941709),(1529,8486331036855090659496),(1530,4722875446807511941176),(1532,118209245298823),(1534,13208413754460270772294),(1535,116010826260627),(1536,1121529913046130869),(1537,8965959893569615552647),(1538,8966135536155247419546),(1539,136905574195431),(1540,136904768659667),(1541,133602676686911),(1542,1139547611231781084),(1544,103366642786331),(1546,3039579),(1550,1562806252214992934),(1551,14430126233),(1552,1704081),(1553,1802397),(1554,1121529911972389045),(1556,1094503367748329685),(1557,2744641),(1560,990912328974655622),(1562,1089990971021230278),(1563,8633859902864313901102),(1565,1139544311555875029),(1571,1089975025887764626),(1572,8929066404873044705419),(1574,11437787504121840328726),(1575,8929215044004330766538),(1576,118209849516192),(1577,9150512881256066572303),(1578,103367400792108542938767439),(1579,1089990971021205705),(1580,1089998118048161993),(1581,9150688575523980214422),(1582,599233709255209296722970951818),(1583,599233709292125307270466224332),(1584,13577380161131920351249),(1585,1094477526137757862),(1586,76471531802160004332847150),(1587,136901546647657),(1588,15503908999),(1591,8929061901822569136274),(1595,1135044011537342665),(1597,1139547610493149365),(1598,1139539913106481325),(1599,1139547609687875765),(1600,8929070911221921120426),(1601,1090000867967975594),(1603,842273746773524627),(1604,136905506611381),(1606,69520577260745462375579798),(1608,136904768413865),(1609,136904701305001),(1610,117109666349102),(1611,35063091988392191936053318),(1612,1062978719843696715),(1613,1094498968963309715),(1614,139104597278893),(1616,1094478076094898330),(1617,1139544862318100653),(1618,73450729886136926427529384),(1619,1139547611030405333),(1621,626472622208501129054197973186),(1624,133605092679827),(1625,1121529913046376658),(1629,8486466127797655748697),(1631,8929151952371149299727),(1632,3039575),(1633,1666466560019677234),(1634,24898437182),(1635,4722888963654916128830),(1636,626472622208523650349258932396),(1637,12618090910408166268950),(1638,12618090910408166268998),(1639,100616052621459),(1640,27808651550416138681237526),(1642,139104932528309),(1643,134705812357280),(1644,264950301641537240492568870991),(1645,104575551798932480008347677),(1646,116009685147786),(1647,1139547610829095133),(1648,118211392749703),(1649,2974031),(1651,58639839069354977142194310),(1653,10537353366),(1654,599232499111769452597506064552),(1655,13577380161132188786705),(1656,1058448728716075162),(1657,22482518072),(1658,873792346357121158),(1660,175930451370009),(1663,1058448728715903115),(1665,1026942224498704541),(1666,120410617757883),(1667,102816485294234),(1670,120960977551507),(1671,10537353358),(1672,12550643854),(1673,23287824440),(1674,842273196279382070),(1679,103366643761299),(1680,968382784556294282),(1683,120409074057386),(1684,968374537145409671),(1688,1135011021960085660),(1689,1135011021960126620),(1690,6899906535768877908119),(1691,873796744135131270),(1694,981902926401323098),(1696,113811735707783),(1700,100615448510488),(1708,111829918476942290041921591),(1711,1058470170803388525),(1715,8523269561548874596490),(1716,128107534688406),(1718,32342566145363964701524006),(1721,134706416558269),(1723,100615448510550),(1726,963870386017198219),(1727,824243403734728790),(1728,873799495061913738),(1729,1360178900847943722),(1730,96218006102151),(1731,12802463769505168965646),(1732,837768498281513018),(1733,103366643761291),(1734,1139531665762648237),(1735,133055739748507),(1736,9335169527061367193780),(1739,102816753819818),(1740,76473487157030168680571050),(1741,119858981978175),(1742,100616455323795),(1743,510089935692546072168654520454),(1744,96217603424391),(1746,833262149740863630),(1747,1099011912761753775),(1749,102266326351930),(1751,594281949577737164738304262310),(1752,12322906976431257542726),(1753,55919534564749182701256838),(1754,950362337122140307),(1755,8634062630277010899082),(1757,100066363170832),(1758,100065222320144),(1759,9187577528733475963032),(1760,128655075131455),(1761,968374534997622918),(1767,9335151511563211866284),(1768,128657693171867),(1769,1974499),(1771,1139547611231781052),(1772,8486321992267675230262),(1773,138550679928895),(1774,126456051843135),(1775,819754099772031039),(1776,100066027626524),(1777,1310801),(1779,842270998598467727),(1780,1135028616763613340),(1781,1026937277300359313),(1782,12214452287),(1783,9187564045973885362352),(1784,9335115476166841483452),(1785,76473745654669621260427458),(1786,1085492869287542978),(1787,13087727702),(1789,2810159),(1790,12765628834750780792858),(1792,599232500292500700848365093064),(1795,9150548930945954291766),(1796,74959009283906837427200087),(1797,891813343278465159),(1798,73147945024407458219982998),(1799,134704335896755),(1800,4612208498113751154751),(1801,1080981022584717456),(1804,1103483076057931942),(1806,8597218684474540802242),(1807,8929061902373466046630),(1808,1802321),(1810,873798944500670602),(1811,968376736503939206),(1812,1121514518809747640),(1813,12322888959833724805134),(1814,56523739179593322934091839),(1815,58639839069350577686372486),(1816,117659958689855),(1817,1657386792259280913),(1820,8634067138824709456076),(1822,1080994218401956011),(1823,175929444204591),(1824,9298276039463032750258),(1825,73146875099735434166681735),(1827,10334953487),(1828,8043618171440029876359),(1831,103916131229846),(1832,40213893525859272070707472436092682254),(1833,74055635513298410416554126),(1834,21475762238),(1838,100616052646035),(1839,133602945056915),(1840,8855225365589321138288),(1842,1080981022718935184),(1843,100616052621465),(1844,1099011915244781735),(1846,7158165463547801387146),(1848,1116991675178483832),(1849,11437499272096421175318),(1851,13355924648408021327914),(1852,7932942225441947918491),(1855,13651113095330339184727),(1857,321265438430319699119964784956359499186314),(1858,465521978879489530049099808910),(1859,124806650757288),(1860,8412557571359201657000),(1861,69518621698681124309262435),(1862,1135041812513841332),(1863,8929151952371149840465),(1865,73148092724462484783751307),(1868,16980336848),(1869,1099011914909573335),(1871,68915671624569631903293594),(1872,761937),(1873,1094477526137757831),(1874,68915671629080378624761991),(1875,139104060145781),(1878,101167351849095),(1879,136903225057464),(1881,134156727894211),(1882,626472622208523650349258932401),(1883,2332742055024220950795652145274959),(1884,968376736571383955),(1885,1040432681274720431),(1886,15237528568874922598422),(1887,69823878640316744065187990),(1890,284758551601751309691830812694),(1891,1121521114201645228),(1892,1139513522210095258),(1893,927840490828922958),(1895,8486430115490425069607),(1898,284758551638698843234070356047),(1899,1139547611231748280),(1900,102266795712559),(1902,73148720008353628869181578),(1903,1035926881885814886),(1904,9150620988537844391975),(1905,133605361377430),(1907,8966176069101918019757),(1909,8966135553199758000274),(1910,8043618171438351753274),(1911,2040037),(1912,8486484108109022879815),(1913,16644964481),(1915,6937153602757642903437406078885910),(1917,124806113878154),(1918,1540348726613663766),(1919,1704089),(1923,6863017558368784269427),(1924,56523739197617067829280831),(1925,136351858401343),(1928,8634040080387332194393),(1929,8486484144393913065499),(1930,7158178974346951868550),(1931,10067492891),(1932,1704029),(1937,139102919475402),(1938,118209782218815),(1941,102816619479187),(1943,73450729886136376067539078),(1945,8855473103705027756171),(1946,131953073193023),(1948,8929174493463661822102),(1949,626471110608410154864590667915),(1951,58639839069354975732777094),(1953,842258351731556380),(1954,986406528176316550),(1956,968374536943911051),(1958,1116995522328051832),(1959,599232500292500697545736077446),(1960,111829881547431942942285874),(1961,61481460120781403362351713924120502322),(1962,8966153571994233585811),(1963,599229175598801197092744413318),(1964,73148683042805687247913099),(1965,5132029044302060292531397067882630),(1966,851282596570955932),(1967,133605830647955),(1968,599229174639565999459250823302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1440398eef03a5 0xbe01c80291962 0x5345b38bbf0305 0x32c4129802f028e) (w 0x1447778d030052 0x1e7a00bc039002e 0x25cc12a88850c96 0x104c43f8877094a)) (q (w 0xa626284c10162 0xbe293812912dd 0x21f40d585911102 0xafc2ce89770b32) (w 0x25cc42988850c96 0x41430a4039806e 0x17b4028ca231706 0xa443d89d70072))) (q (q (w 0xa6022801710e6 0xc542cb89fd0749 0xe9201cc03710b2 0xdc18a85a11422) (w 0x45c1c786dc80e7 0x104c24584890236 0x6bc2eb84410b9a 0x2b7c29381290c1a)) (q (w 0x2924039871d1176 0x22fc4ea8bb7125e 0x275c18a83790072 0x22f411689db10b2) (w 0x22e445a88c30fca 0x129445b8889101a 0x32201cc037002e 0x1ce46d88f90c96)))) (q (q (q (w 0x2752050c03713f9 0x2af44fe40b1806e 0x129403989d70432 0x24d41d28037002e) (w 0x249a064c0370b2e 0xe4408a82330196 0x192c4868ee118a6 0x3fe10c8171157a)) (q (w 0xe9401c80c9045e 0x164c03989d7136e 0x5c2528597126a 0x2e1c3cc40c9806e) (w 0x37f4088807b0226 0x26cc524841301a2 0x192c5de8bb70f3e 0x32442e886b10ca))) (q (q (w 0x24d41d285930e3a 0xe401484a50b2e 0x9342f340c9806e 0x4c45c3831d0f56) (w 0x3463e686f11212 0x2e1c1268b5d0e8d 0x34f43e38a33063a 0x31a4068879f11c2)) (q (w 0x32c2d083a50432 0x3bcc01b836508ea 0x93a068c5a1126a 0x10bc06841058432) (w 0x1cc4eb81190826 0xe426084c5094a 0xa42d089350192 0x24b408240d1802e))))) (q (q (q (q (w 0x46420984890e36 0x2184432839113ae 0x168449a80d110ba 0x5c26084c5094a) (w 0xdc0648ef30072 0x1afc0658c4c81a3 0x104c32084730baa 0x41601b84a50f3e)) (q (w 0x44439081311c5d 0x44623985cd17ca 0xfe426e81710f55 0x1034610412b87ea) (w 0x149c0958bf4828f 0xb72095c8ff1212 0x237447087a50a4e 0x2432095c12b0f3e))) (q (q (w 0x51c09588e5020a 0x2af42d281110826 0x275c38e8ef30432 0xa400b84a500e6) (w 0x41606880390192 0x2ef453981470bd1 0x21ac43188670a4e 0x129403989d7020a)) (q (w 0x3440648ef3002e 0x104c3aa4073806e 0x219c29381110bd2 0xe440b8831510d6) (w 0x366c49a8a3b1bba 0x34438e80731b82 0xa425280390192 0x4a43694029806e)))) (q (q (q (w 0x149c42c8ecf1c7e 0x230c4ed88bf1176 0x6ac01740399de6 0x66c47588f913ba) (w 0x275c0a5819d032e 0x1eb2017c4c1098a 0x1ba2039c9010572 0xe4c1ae81f90d2a)) (q (w 0xf7411882150352 0x1ec2d7823307b6 0x32601b87a907f2 0x8ca068c5270251) (w 0x3240d580d118a6 0x24cc5238a7300e6 0xc9c36786d30daa 0x114c10c8147157a))) (q (q (w 0xdc1bc83a51de6 0x38fc06886d28193 0x237447082bf0356 0x11401780c911ca) (w 0xe9401c8ef30a96 0xa42cc85910b3a 0x1e62017c037002e 0x8640a3844305ba)) (q (w 0x218c43389d70a4e 0x3bcc017886b10c2 0x16442ce83a50072 0xdc00b80290b32) (w 0x1324014859d126a 0xdc3bc4029802e 0xe67438bec805f 0x32600b82550051)))))) (q (q (q (q (q (w 0x13f42f6805113ad 0x5c01480c91262 0x192c2cb81ea8053 0x51c1874051910a) (w 0x25dc2d0887d0a4e 0x29cc02888811c7e 0x122438d8717125a 0x22141c882590826)) (q (w 0x32601b887310fe 0x14438e84130421 0x104c13a40518b26 0xdc2d0811912ee) (w 0x25e40898f4881a3 0x1dac4e289411bfa 0x3242eb80d115c6 0x192c1c887bd0592))) (q (q (w 0x2014439887f110a 0x14444082531962 0x13044eb8219006e 0x5c43d84a5098a) (w 0x14602288770052 0x32844b5825319e9 0x2eec281872113ae 0x361c24440c984de)) (q (w 0x7ba068c0370722 0x32438e80f31962 0x1460288029002e 0x416650805f12d5) (w 0x11d418783530d89 0x149c32580f1028e 0x166443e85911102 0x221443d801713ae)))) (q (q (q (w 0xa4028859d12f2 0x94c0f74051808a 0x32427e89d71962 0x1460148051002e) (w 0x35a2064c3071dcd 0x17b44eb861501e2 0x144014804510f6 0x49c7434045802e)) (q (w 0x61c0828303060e 0xbcc217872f01e6 0x3b1c51140f38bda 0x1cbc079871d0192) (w 0x5c0148051008a 0x25c70040299632 0x118a022c02917d2 0xdc2464051806e))) (q (q (w 0x3ce01b848a812f 0x11a2088c0370911 0xdc2354119806e 0x4a601b8464824f) (w 0xf6a095c0370921 0xdc1ee4149806e 0x54601b83d6829b 0x265a0a9c03707bd)) (q (w 0xdc5d64161806e 0x62601b894082fb 0x2ee20c5c0370c81 0xdc1db41a3806e) (w 0x6be01b83a48353 0x89a0e0c03716a1 0xdc18d41d3806e 0x7ae01b8cda83b3))))) (q (q (q (q (w 0x25da0f9c0371371 0xdc3c341f7806e 0x80e01b837a83f3 0x3bf2105c0371ded) (w 0xdc4ca4211806e 0x866089812a806f 0x14ba113c92d063d 0x2e5c30c86350512)) (q (w 0x16142c383510bee 0x112125c8a911ee 0x92c31840458d86 0x4743a4424b8bee) (w 0x1c6a127c7f51106 0x44c6fe8259844e 0x91465f824f05fa 0x16ec0ee852f0436))) (q (q (w 0xadc1468d730c56 0x150447189870c2a 0x275c25c84c909aa 0x1654460863d094a) (w 0x165c42685911216 0x22a432389190532 0xd1c125424f91ee 0x191c48c824f1bea)) (q (w 0x3aca125c8f71152 0x16141a8824f8676 0x9be4fb8c0d0bda 0x354139c2bd15b5) (w 0x9e632388d684eb 0x1f52140c64710d9 0x191c483428d8c8e 0xa5e32388fc852b)))) (q (q (q (w 0x1eca14ec6471161 0xae632388c500f6 0x102c20c826f0539 0x191c462426f9dde) (w 0xb062098126857f 0x135a137c26f09ad 0x92c13785ef100e 0x3541ab827284df)) (q (w 0xb1e1f085ba84e7 0xa0413985250c36 0x221a139c28d057e 0x2eac323803b00b2) (w 0x243c1ad88868077 0x93401d86c90c8e 0x3d5421a8eeb1736 0x1374252816f04e6))) (q (q (w 0x9e414a863d035e 0x9bc4a387750be2 0x251c1a88bef0496 0x16446e985930b2e) (w 0xa5c681824b0b2a 0x243a01dc26f053a 0x3f46f440598c8e 0xa5c14e826f0076)) (q (w 0xec2ca80168077 0x5e125826f053a 0x10645a585911851 0xa74137824b002e) (w 0x163c2dd4017852e 0x26c201dc19303ba 0x3c407680fd86ee 0x221c3a4890e84e7))))))) (q (q (q (q (q (q (w 0xb401283888503 0x4d43238280851b 0xa0614681690226 0xae41408ee301f9) (w 0x5c477f82d904e6 0x164c2cb81af0076 0x186c2f885950b22 0x102c2a089b70c2a)) (q (w 0xa7414b80170d86 0x5e137824b0c7a 0x93c7778df30c29 0x92c13780170bda) (w 0x16d46048e388077 0x3bbc6fa84d70696 0x92e4f685910b2a 0x9be1c889f1119d))) (q (q (w 0x6ba140c3d909ad 0x386430c42b98b42 0x2fbc20842db859a 0x34d411e42dd8c6e) (w 0x152216fc2050272 0x4c467f42eb9ad2 0xc06189803685db 0xc36164864b006d)) (q (w 0x2132187c31704a1 0x28dc736431b846e 0x36616580dd01b2 0xbca18ec825167d) (w 0x9ac05743238826 0x12e425d827a815f 0x4dc0598db6864f 0x171460a812a867f)))) (q (q (q (w 0xd76257865086b7 0xac40dd826b0301 0x253c5fe435f8566 0xdae25d831086cb) (w 0x12821b6cd330479 0x3cec7758311029e 0xdbe650826d0e3a 0xdee3838a490221)) (q (w 0xc4425c826709cd 0x1bcc0a4426782da 0x1c74602836e86fb 0x16fc13f8484871f) (w 0x6121ccc3130b8a 0x87417f826b0b02 0x2b1a1cec1351eae 0xe7e25c8b950d96))) (q (q (w 0xe867158a0318a9 0x9ac79f8e4f04f5 0xea61c88a96874b 0x37421d5c5d91645) (w 0xaca1d7c3f30b36 0x168c49a83b79cf2 0x1a4a1dfc0ef05ee 0xeda1e4c21504fe)) (q (w 0x3c9451d43b781de 0x34cc0c981c48797 0x105c01741c59a62 0xf3620b812a805f) (w 0x49a1e7c73f0aa1 0x138c4e443d39982 0x2c421ecc8a307af 0xf1c1d643db8b2a))))) (q (q (q (q (w 0xf1e6fd8126875b 0x3cc093811315a9 0x1bd437b8a490e12 0x5445eb812687bb) (w 0x1aec35e89b30e1a 0x105c53d8db087bf 0x135c2eb80db07ea 0xa5c59a86150496)) (q (w 0xf6c15f83570b7a 0x164c14a84e304f2 0x2c4400b859100b2 0x3adc06d43e184ba) (w 0x16d426b84a50d86 0x16427183e10a4a 0x164c2c88c77052a 0xa7413c83db057e))) (q (q (w 0x2c4400b85bd052e 0x2b1426b405984ba 0x164c5f480451bea 0x5c2de8c770b2a) (w 0xa5c14e825d00b2 0x95461a40179622 0x279426b84b90b36 0x5c58c8ef31dde)) (q (w 0x3bbc4f284d70e46 0x2c6400b85951de6 0x5c2cf8ca6808b 0x1142ca80599de6) (w 0x36e2ca8ef2808b 0x245a12ac64b1109 0x1654124425d8c96 0x19340a542798b46)))) (q (q (q (w 0xa5e2fb8614852b 0xa245cb821d09a5 0x38f431c829d8c32 0xa541a785f70982) (w 0x100c00b840107fe 0x193448842bf81b6 0x234420b88e087b7 0x8c53b43e18c9a)) (q (w 0x1c342888aed024e 0x1d7c3b08397129e 0x240427185bf0382 0x229447888e11212) (w 0x2802011c8d1104e 0x26646e786190512 0xd4c01143979706 0x3cc038811707e6))) (q (q (w 0x1d843538bab0462 0xe5c2eb85bf0ec6 0xde427181c10716 0x238448487f31202) (w 0x18141f0864d0296 0x130426484a503d2 0x6bc00b84d7098a 0xf6a011c63d0b46)) (q (w 0x1c7401183978a12 0xafc2ca84d70982 0x167c00b804501b6 0x11141f940238b36) (w 0x167c004805300ae 0x186c31582291d06 0x132426286190502 0x1ba02bca2309ae)))))) (q (q (q (q (q (w 0x1864315822900aa 0x92402b830705fa 0x13242628023008a 0x5c06d859509ae) (w 0x280202bc59b0b46 0x151430d42bf8c9a 0xafc326814b07cb 0x36c26284c100ae)) (q (w 0x33542ca84d7002e 0x267a02bc01701b6 0x24042d181af0356 0x219c06a86150a76) (w 0x17e416a82cd0f9e 0x15c15b80db0c7a 0x13140a5804511a2 0x5c26b864d0982))) (q (q (w 0x1afc56542d58b2a 0x49c2d1870f035e 0xd841ed890107c2 0xe2452a80d506a6) (w 0x7840f188670f9e 0xb5450082d105ae 0x18f432688d10296 0x131426080db008a)) (q (w 0xadc00b859509ae 0x18f412c42d580ae 0xf9e18382fc86c3 0x3cc0f581131102) (w 0x1dd41ed83e106c2 0x238426084a5008a 0x193400b84c90fe6 0x185429d859b0e3a)))) (q (q (q (w 0x15c15b802301b6 0x1314326814b05aa 0x165400b84d70982 0xb660b782d887d3) (w 0x24dc440836103d5 0x924114806f00aa 0xf6c1f082d90b46 0xfa42f6862b0c5e)) (q (w 0x66c32688e10fe6 0xadc16a81990326 0x129426284c900ae 0x11400b84d709ba) (w 0x8e2ca802301b6 0x10041ff80590529 0xafa011c5950046 0x186464e82891616))) (q (q (w 0x17dc25e8635172e 0x27b44f24045802e 0x3bbc02284b909ae 0x8e06d8023002e) (w 0x39c2022c64b1219 0x192c3fb40578c96 0x220202cc11d02da 0x19343f940db8c9a)) (q (w 0xd8632688e085ab 0x23421f4c64d0f9d 0x105c1ed43eb8c9a 0xfac00b83610a12) (w 0xfc6202802287db 0x13142ca81470529 0x8c00b84d70982 0x1074095402387e2))))) (q (q (q (q (w 0x83c03185ca852b 0xfc632588ac841f 0x192c3e980d510d5 0xff625c8c5e87f7) (w 0x6740cb819b00ad 0x1006325886a87ff 0x164c201c64b1209 0x103e3268900880b)) (q (w 0x85401080a5168d 0x12c266855705ca 0x138c1ab878f0a22 0x26cc452890103a6) (w 0x2a9c3858af3129e 0x4a43838a490256 0x3c5a010c391082e 0x12e4058a5900e2))) (q (q (w 0x2960b88deb09b5 0x4a6011864d117d 0x49a172c59d035d 0x138c53d441b9406) (w 0x356220ec4170f0a 0x51c12b441f982a 0x1f64088425782e2 0x10861ab841702a2)) (q (w 0x108e1c885991211 0x1052212c3610c9a 0x264095806d00ce 0x1bf437a86711492) (w 0x16840d7807b0292 0x23c4413863d084a 0xd641b084d707ea 0x1eb41ab840f06aa)))) (q (q (q (w 0x13640b682d50c9a 0x72c161806a80cf 0x8cc04d8099063e 0x1bf449686a70ce2) (w 0x6bc1c8807b0292 0x45c2cc85a11212 0x1eb40b682d500ce 0x23c445288270c7a)) (q (w 0x136426b83f50c9a 0xd645ed83e906c2 0x4aa033c357081e 0x5c4033406b8846) (w 0x1ec172406789b2 0x1b66d8814d1212 0x30940f182251d0d 0x142460686c107de))) (q (q (w 0x105c1ed8a2314aa 0xd8477980170826 0x12b436e409988a6 0x261409581110236) (w 0x33c069847b08f2 0x1c2404c812700a2 0x1b437a86f71492 0x1eb4709816d05aa)) (q (w 0x8c31e80670782 0x193447888a5104e 0xd8426c84d707ea 0x293a033cbdb07d2) (w 0x1aa04cc5a10b32 0x292404c80db023a 0x5b403682d50dea 0x135c1fa84d90c7a)))))))) (q (q (q (q (q (q (q (w 0xcd4209864d06c2 0x2fbc60684390016 0x11d44c484730822 0x19c4688ef3002e) (w 0x8c709864d0f5a 0x1ec0f9406b89ae 0x24240d781e90722 0x36c2cc85a105fe)) (q (w 0x315c739824d066a 0xaf414f83db186a 0x1bf443383ef0d7e 0x1b40ac80ef01e2) (w 0x1eb4709806b0196 0x3bcc01180170c7a 0xd8426c84d707ea 0x19c4688bdb07d2))) (q (q (w 0xc1c15f406b8c9a 0x3bcc00b8c7f0c6a 0xa242c182be8133 0x5c31a863115f6) (w 0x17dc30c8b971de6 0x5c20684091bd6 0x135c47988a71de6 0xb4411282be8137)) (q (w 0x303436083ef1912 0x1ac1a98c351446 0x19c468809b1c26 0x3bcc011801717b6) (w 0x2e52033c4d70c9a 0x3d12035c5f90512 0x18dc1838277154a 0x2c9c20884a117de)))) (q (q (q (w 0x28b407884751312 0x135c4798deb0046 0x32742f6864d114e 0x5c033806b057e) (w 0x1ac26c82d91de6 0x26e00b8ef300ce 0x1ec18f8c2b1c55 0x16742cc81af081e)) (q (w 0xfac62783c518be 0xafc64e85ed0136 0x8c31e82b700d6 0x5c03383f51de6) (w 0x135c4798deb0f5a 0x1b82035c64d114e 0x3434627837518d2 0x3abc2088549078a))) (q (q (w 0x8c0358a230c36 0x37ac00b80671de6 0x193445384d711e6 0x434071818c80d7) (w 0x313c1858293080e 0xf1431b84a11a1a 0x3abc0f2841117de 0x8c0b982d70c36)) (q (w 0x64c0ca84d909ae 0x3bcc00b8b970bda 0xc2c4c482dc8137 0x8c2508a5d02b2) (w 0x38e00b84d909ae 0x13c40318db31b5d 0x2c1437081dd03ae 0x3bc1c083851d5e))))) (q (q (q (q (w 0x52c07880e902ba 0x8c07183c5164e 0x17b40c9819509b2 0x37ac7798017172e) (w 0x5b445384d711e6 0x1ac326806709b2 0x16740d581ae81c7 0x103c1ab83df0542)) (q (w 0xadc433859901aa 0x317c1c28eaf1922 0xfac62783c50296 0x17b404d83e901c6) (w 0x18f46f5806b172e 0x23cc4538ef30046 0x19c26b83f50c9a 0x2647ae406b802e))) (q (q (w 0x2e5464e8619172e 0x5c03581750bee 0x19e0338ef30046 0x1ae38589b300d9) (w 0x43c145844d02c5 0x32c06a87cf0212 0xf6c1f0806b024e 0x13541c3838514aa)) (q (w 0xd844eb8ef30c7a 0x1eb41f580670972 0x5c47988a704ae 0x26841ed406b8c9a) (w 0x49c126841307c2 0x1bdc35f8709053e 0xaf406a806d0dfa 0x18f40358eff07d2)))) (q (q (q (w 0x19c25c83611de6 0x229c12b87ad07d6 0x1ae326801711e6 0x2424068807b0571) (w 0xf842cc80998c7a 0x103c29d8a5507b6 0x3bcc433806b06ae 0x12e41b089d7094a)) (q (w 0x95c3d683eb00ce 0x193400b88f3114e 0x13c41f6809880d7 0x103c29d859914aa) (w 0x275c2528ef306ae 0x130432688f3114e 0x5c03384b906c2 0x34c4c2409987d6))) (q (q (w 0x49c23c80a30137 0x33341f485c30222 0xf6c16985d707c2 0x209c52a861b0c2a) (w 0x275c1bc84a511e2 0xd8432688f3114e 0xfac00b80670972 0x45c04d40e39de6)) (q (w 0x1084079812708f2 0x23c441383e1199a 0x229c4eb8379094a 0x12e41b0864d11e6) (w 0x5c03384c905aa 0x142c270839707d6 0x14ec77f840f07d2 0x2c840718525070a)))))) (q (q (q (q (q (w 0x1bdc5248aa70e12 0x1ac04c806d0dea 0x13044eb8ef30c7a 0x1eb403384b906c2) (w 0x5c47988a704ae 0x89c399406b8c9a 0x14ec270840f0a16 0x295415b85090a4a)) (q (w 0x275c779863d1446 0x23cc45384c10972 0x1b600b80670c9a 0x1ccc30c892d1375) (w 0x18f464b850b0bae 0x1d1204ccef30a4a 0x333409381ad08f2 0x1bec386823303a6))) (q (q (w 0x209c39987310d4e 0xf740a9409b91e2 0x159476e838b00ba 0x12e41b084c5094a) (w 0x387a071c01700ce 0x38c4cc82010c26 0x68416d82bf0b06 0x6bc03d809b0a1e)) (q (w 0x26427189090b3a 0xd841bc80230c7a 0xf6c12b87ad0972 0x151429281c3081e) (w 0x5c03389d71de6 0x26632688f3114e 0x2640d7827510cd 0x14941eb89090b3a)))) (q (q (q (w 0xd84252864d0c7a 0xf6c00b80670972 0xa347244099881e 0x38c07e82bf0402) (w 0x132477982d104e6 0xfd477f825707d6 0x23cc45389d700d6 0x12e41ed83e10c9a)) (q (w 0x70c011801700ce 0x3541e380728137 0x6bc03d809b10ce 0x95c3d6863d0b3a) (w 0x185431585f90c36 0x12e41ed83e10132 0xfd477f83e900da 0x193447988a700d6))) (q (q (w 0x5c0338ef307d6 0xe4427181a280e7 0x175c03989090137 0x3bcc20780990c2a) (w 0xfa41f58361094a 0x193403583f51dfe 0x12e403683db07c2 0x6ba039c01700ce)) (q (w 0x26cc2d0815300f6 0x24241c881110e2e 0xf8403985990c7a 0xd84252806d07b6) (w 0x19c12b87ad0972 0x193447988a7002e 0x784013804080db 0x295430d838901ae))))) (q (q (q (q (w 0xd4c1ab840f0a76 0x1ac1fa8eff00da 0x19c4eb8ef304ae 0x193447988a7002e) (w 0x7a464c404187d6 0x6bc03d823102a6 0x16fc27189090b3a 0x1c5435389b30eba)) (q (w 0x1ae3d6871b0e2e 0x167417d82091b3d 0x36c1c882fd1212 0x3cc0f581110226) (w 0xd84252863d00d6 0x103c1ed84c905aa 0xd9c1a98c590386 0x1854317862b0bae))) (q (q (w 0x8c0148c350706 0x1044eb84c10972 0x229c12b80671de6 0x1ae00b864d11e6) (w 0x28c406d811d0085 0x3c4074815910ce 0x1ac20984730196 0x185430d862f056e)) (q (w 0x30d462b838309ba 0xb54020802907b6 0x12e426084c906c2 0x229c479806713ae) (w 0x8c00b8ef30c9a 0x10e31582c68083 0x41c4c386150bf2 0x135c0208017094a)))) (q (q (q (w 0x8c5f48c571c3a 0x2a4c04b40678906 0x6ac1c884a50542 0x21fc43e8df5057a) (w 0xd1c03388530f7a 0x8c2c8859317d2 0x278c31e81af0082 0x19e23980cb002e)) (q (w 0xf460f847301e2 0x4f402085970b7a 0x18543178a3080d7 0x3fc200406d9c52) (w 0x37d40ac84a500da 0x3a41a38349136e 0x11cc5f48e1d01e2 0x165c0d785bd0046))) (q (q (w 0x164c00b85910c7a 0x3a840a4406d8082 0x1a9452486fb1bfa 0x37f2039c3910d3e) (w 0xc1c4e28637094a 0xc7c40986cf0b0e 0x6ac6cb885b0216 0x1cc118823303d2)) (q (w 0x261c3d182b700f6 0x232c46788cd04ae 0x16442c9806d14a2 0x105c209801700d6) (w 0x18f40208597035e 0x1f9c184803e80d7 0x308a01fc017007a 0x5c03380738992))))))) (q (q (q (q (q (q (w 0x3c460f80410b2e 0x1ac01f806d08e6 0xfe20b85bd0826 0xfc033cb19111d) (w 0x387430a403f882e 0xfc4036406b980e 0x294414c805904aa 0x10400b83f107fe)) (q (w 0x37d4309804280db 0x17e477789870832 0x36fc021c0170bee 0xe2204cc017130e) (w 0xb44eb84d50c26 0x24c31b8633004a 0x204c6bf8587060e 0x2a6404c810b126e))) (q (q (w 0x95c01189870b2e 0x223c14c816f007a 0x1d0a012c0171196 0x940204099844e) (w 0x8c021806a804b 0x11cc0788b19183e 0x44c036802500d7 0x104c0208417007e)) (q (w 0x54c3258c52804b 0xfec14f86bb1366 0x9545cd84010886 0x17541c8824d020e) (w 0x6bc2c8871d008a 0x95c039863d0b2e 0xd5c252829902de 0xa452885930806)))) (q (q (q (w 0x10400b8bc71bea 0x8c24183f107fe 0x104c012803b04ba 0xa1c061403f8082) (w 0x17cc22885d1015a 0x1c743ba406d8982 0x101422984830a0a 0x15fc0368df50c56)) (q (w 0x974039829902de 0xfc41ff8017007e 0x10420980250076 0x2b62d984d680db) (w 0xfc0368a510052 0x120c012803b04ba 0x38e2012c0410046 0x126c26b83c50b22))) (q (q (w 0x8c00b822f0972 0x1b625c824a807f 0x37d426b85f7100d 0x89c3b140c39dde) (w 0xbe412685c101ab 0xa34271816917a6 0x3f412388dd04e6 0x165c03585930b76)) (q (w 0x10c317862b0216 0x164430a88df0bae 0x30c4eb84d50a82 0xa6415b816f00da) (w 0x18f4777898704ae 0xec00b80730046 0x1042098025007e 0xcdc79188928087))))) (q (q (q (q (w 0x9420980170086 0x138c1e78110804b 0x228c44989a70722 0x12944eb84b9001e) (w 0x14042a085b709ae 0x2b2021c57f0ace 0xe445d58111094a 0x18ac4dd861c8187)) (q (w 0x18f406186d7015a 0x9401d85930086 0x37d2056c0170082 0x9402180c399be) (w 0x1404449803b0b26 0xa5c05680170082 0x9401d85930086 0x30a056c0170082))) (q (q (w 0x140405688a3052e 0xec2c980430afe 0x2b600b8041004a 0x12e44f682971be9) (w 0x14042c98043015a 0x10401d8017004a 0x2b62c888a28087 0x19c0368893083a)) (q (w 0x175c2818df5113e 0xec26b83f50c2a 0x26c451406d852e 0x16fa04dc89f1126) (w 0x9431e84e301aa 0x30e2eb80410076 0x23741c882590221 0x1294012863d0186)))) (q (q (q (w 0x3ca061c0170972 0x44c2e180d5982a 0xbe417e80db849a 0x21fc12c81ea81c7) (w 0x30c3f888df01c6 0x10642dd81dd048e 0xadc2c8809b04ae 0x9431e861b0b2e)) (q (w 0x129414b803b00e6 0x18bc28185d70972 0x5c020804300da 0x1b602085930c2a) (w 0xd5c64b84e30159 0x184c4c3889f00ce 0x26e29c85250bae 0x224c44f83d900cd))) (q (q (w 0x18c425284b913ae 0x150429c809b0b22 0x10c036852509fe 0x9402080170076) (w 0x13a41de84208087 0x15c23981c714a2 0xc1c1818d8f02b2 0x93413f863305fe)) (q (w 0x5ec0f481ed0ace 0x16fc5d885510b8a 0x41c0d784e304aa 0x18f42c985970806) (w 0xa6403985a70c3e 0x1042de83ff07e2 0x1d7438b8af3002e 0x1141c881110e2a)))))) (q (q (q (q (q (w 0x164425280250086 0x15e021822f0082 0x135c036c5b30c61 0x15e00b804100ae) (w 0x11243c28be914a1 0x37d44d983f50816 0x16fc252875f09ae 0x1141c884e30346)) (q (w 0x175c2c985910806 0x104011822f00ae 0x10c1ff83f1004a 0x37d4224806c80af) (w 0x120c25c803f09ae 0x10c1ff83f100ae 0x2bd201fc0170082 0x10202bc0590722))) (q (q (w 0x159c02b40598b26 0x13044908bc7045e 0xffc1f882990046 0xfc12e80170082) (w 0x8ba02bc043008a 0x37d425284b9020e 0x10431e81af00ae 0x10c1ff83f100e6)) (q (w 0x10412a8597002e 0xd5c20d40578086 0x2eec528878507f6 0x24842f98c3b045e) (w 0x8c26b8df507ea 0xfc414c816f004a 0x97400b804107fe 0x10c0228403007e)))) (q (q (q (w 0x1b602b80590e3a 0x2e6c2cb8a4f0869 0x29441ab8cd107f6 0x130411780290722) (w 0x15c03684a50972 0x9401180450e3a 0xffc1f8829902de 0xfc12e80170082)) (q (w 0x164402180590806 0x337c2dd40258082 0x106107820c807f 0x2cfc021c0b502d1) (w 0x39c008800b0126 0x22e444580c0808b 0x4a4011822d002e 0x37d42fb8bcd004a))) (q (q (w 0x222c45c822d09ae 0x5c01281290046 0x942cb812880af 0x21cc10d8d9880b3) (w 0x7742fc8ab11d96 0x6bc4c38615056e 0xfc31e885900b2 0x22f44eb854109aa)) (q (w 0xec2de80570b22 0x22e44458299045a 0x9445d80170252 0x38c72440598046) (w 0x22cc07e8417051a 0x9cc022843900d6 0x18bc122821b0482 0x185476582d30bae))))) (q (q (q (q (w 0x1640858c7b0c36 0x1304252803b0b7a 0xfc25c88b50992 0x275c2a0829909aa) (w 0x8b402b88b91116 0x5c01281290046 0x5e01281290b26 0xda011c131126d)) (q (w 0xda012c017056e 0x105c093403b802e 0x11600b8250807f 0x31ba02bc935035d) (w 0x21ca02cc00b01da 0xadc65183070602 0x42c5a48ecb0c32 0x1b6050883c80d7))) (q (q (w 0xee427481a509bd 0x1cec0f882610aae 0x1b2039c313143a 0x161c6f8406d8b2e) (w 0x222c0858b491d96 0xadc30d85411172 0x24e2ca801700da 0x21cc03985971079)) (q (w 0x22f42718093060e 0x187c03682c30b22 0x84c45d880d0b4e 0x5c03585ed1182) (w 0x16540858b491d96 0x33142e0406d8b26 0x2fcc41e824d062e 0x164445e84e30b2e)))) (q (q (q (w 0x22ec03687c305a6 0x17b446085d70216 0x165400b859300d6 0x1b618a804480d7) (w 0x1ae2ca806b10b2 0x7e2039c0171451 0x1c340934093895e 0x2b600b8cc68137)) (q (w 0x522060c0171439 0xc6445440c384de 0x208437e40e3911e 0x5c718825081fb) (w 0x41e0b789d281ff 0x136c1fa8afd0c6d 0x43600b81888213 0x135c31a85f713c9))) (q (q (w 0x46e050883e821f 0x365c54c857f0df1 0x1be417c412985ce 0x2dc21a413d85f6) (w 0x4f20a5c447092a 0x6642c88dd315e2 0x28ec429417384d2 0x2b8443141758626)) (q (w 0x5d20d1c86b0c92 0xc4c02241a582de 0x13541c489d68357 0xca41628142835b) (w 0x5d40224143895e 0x72e5668762838f 0x6ec453807719cd 0x105c2718cc683a7))))))))) (q (q (q (q (q (q (q (q (w 0xc0c1838a0083cb 0xac20e9c1b503a6 0x23cc7448a010512 0x6ec03b41eb836a) (w 0x7ce0b0891483db 0xd5c25784170751 0x1c41ce88bf11c2 0x182c0b48a1311a2)) (q (w 0x24442ce890903e6 0xc143f981ed16ce 0x6ec45381eb043a 0x74c48a81bd1202) (w 0x6ec4538ce6837b 0x6f60dd8077037a 0x8f40e9cc871cc1 0x6f45008221043a))) (q (q (w 0x36920f5c289146e 0x74e51b81bd03a6 0xad2025c3910095 0x6f40f581d305de) (w 0xd6a0e9c1bd0566 0x44c484839109c6 0x5a42ce88bf1202 0x1b8404685a30b42)) (q (w 0x105c51b824d04d6 0x23440e98b5311c2 0x6f45ad89110c16 0x1b820e9c1bd056a) (w 0x28dc13582f51b42 0x6f60de81d3056a 0x9f20e9c01704a2 0x39c07686e100ee)))) (q (q (q (w 0x74c15381eb83a6 0x172c1d1826683db 0x8411088e103f3 0x224342847d047a) (w 0x3c46c087cf11a2 0x167445f890901ba 0x8ac45385a30b42 0x2bc48981ed0196)) (q (w 0xbc40e982ab04c6 0x860f5826d1222 0x2bc0108d8b1cd9 0x860f681d3114e) (w 0x229c01082051c49 0x2ccc285402183a6 0xd5c27180b11642 0x74c45382a2841b))) (q (q (w 0xaac0f5420f83da 0x77c30d41d383a6 0x98c17e82211402 0x2240e982af047a) (w 0x2401081ed00ee 0xdea010c20f040a 0x155a03bcccd082e 0x154445041d3974e)) (q (w 0x16ba0f5c32f0666 0x293c6db41ed86fa 0x360209bc011026e 0x18617e8c8100c2) (w 0x2552107c2091b15 0x168430d8549068e 0xe6a113c2a70b2e 0x2a9c5808817082e))))) (q (q (q (q (w 0x614153824d143a 0x35dc136826b0dbe 0x3a2c378422d802e 0x422117c59d0b42) (w 0x1d2c01788b1094a 0x28cc178815902c2 0x19ac11681890226 0x9ac36f8d77030a)) (q (w 0x832084c01704da 0x1b6c37880170cd6 0x42445385930b22 0x1b7c6bb8185054e) (w 0x2872084c26d04d6 0x105c2e28aa70cd6 0x28cc2514161849a 0x138c00b81611126))) (q (q (w 0x167c2cd86db0de2 0x9b436f81091116 0x9ac0c283370672 0xf4c2e241099aee) (w 0xd5c6828817082e 0x9342d0822f0db6 0x61419b83390196 0x1b7c2d1880f1aee)) (q (w 0x3b4084826d04d6 0x22ec7a888b28213 0x58645a88c1117a 0xfa116ce8d0c31) (w 0x329c4f2403f86ae 0x8ce1838d8c845f 0x14ec00689d715f6 0x90600780d70a7a)))) (q (q (q (w 0x237a119c4c50465 0x2102122c8e30af2 0x20fc42488471d8a 0x16d426b4247909a) (w 0xa9c30d86190776 0x92c08580228497 0x42e08482a714de 0x28a2030c06300c1)) (q (w 0x182125c017062e 0x22c00a83f30502 0x8bc2d881f280c3 0x1494222806107ea) (w 0x6243a58a6f0c36 0xa9c1318017062e 0x42400a80090556 0x22e13680f10216))) (q (q (w 0x186c4f2844500c1 0x6bc422863d192a 0xa9c131826d0116 0x168c07880150012) (w 0x1862cf82ab0212 0x38cc28584e30f55 0xd5c3858a73129e 0x3b1445e408b8416)) (q (w 0x912045c08b116a 0x330a0c4c5c3082e 0x38cc3a586191506 0x240c45d87a914c2) (w 0x8c11341f39202 0xaac102823d03be 0x77e1538a6f0212 0x77c3cb8e331079)))))) (q (q (q (q (q (w 0x2a9c5398a1d062e 0x335c0c4815d0ebe 0x4c45c380150bae 0x18430d8525002e) (w 0x9b412682a70212 0x186c29281f30c32 0x1840848131170e 0x93413682a70216)) (q (w 0x22fc18b820c844f 0x89c01089091096 0x186c29281f3002e 0x1840848131170e) (w 0x93413682a70216 0x38cc3798784841b 0x238c48887af1d1e 0x7cc106890b1182))) (q (q (w 0x186c2928131170e 0xa9c084810b00c2 0x24420f9c24d04da 0xfe41ae420d8636) (w 0x212442088510fb6 0x212a113c2370f2e 0x20f2117c017061e 0x3a7c1178227046e)) (q (w 0x1684011882903fe 0x4c45c381f31926 0x424085806114de 0x20fa0f9c263054e) (w 0x524038807b03be 0x38cc1fc874b148e 0x22cc46387a30722 0x14940f988cf11a2)))) (q (q (q (w 0xa9c0308b870c36 0x42409880f10216 0x16c463385c280c3 0x1c2c3838a73154e) (w 0x16644238357024e 0x105c00b879707f2 0x21042cd8b87107a 0x8dc098884d107e)) (q (w 0x934030859d045e 0x42c15380cb04da 0x2b1a030c10901e2 0x186c116853b0d86) (w 0x29bc7998c930046 0x42c00a82a704c6 0x18413680f10b96 0x88413341498212))) (q (q (w 0xe9c1d1814905be 0x3d5c2c085cb02ca 0x3c409880611eb2 0x24131826b04da) (w 0x10e2030c10b0212 0x7fc11441098892 0xe0c1d789368217 0x5265378eaf0a8a)) (q (w 0x5320efc02f1151 0x2a6426941f387f2 0x6dc15a422783ae 0xc0c18382f1051e) (w 0xeba116c313106e 0x8cc31b829b06c6 0x20dc17c813d043e 0x18f464a89e50626))))) (q (q (q (q (w 0x3ca117c8451076 0x17143b08bab1e32 0x2124271822f049a 0x20fc20b822d0b36) (w 0x180c5338167077e 0x4c4096884117aa 0x27944268113026a 0x211441d863d192a)) (q (w 0xc4c41b859f108e 0x8be23e8246845b 0x20fc1cf884f0b36 0x5a44c180cb00c2) (w 0xbec126826b0c06 0x211441d81070f72 0x8b418988370b3e 0x213c1d3822e848f))) (q (q (w 0x1845ea883f0b36 0x180c0b489830196 0xc4c41b824d04d6 0xd94427422f8b3e) (w 0x212c0938c910e16 0xd4c22284e3082e 0xfcc42488410b2a 0x2f54031859b074e)) (q (w 0x20dc0b480cb01da 0x167c423884d0626 0x166c0634255907e 0x8bc22782ff04aa) (w 0x91c1818307051e 0x32543dc89e5045a 0x211441e863d020e 0x41e18988371076)))) (q (q (q (w 0x8b6031836f02c9 0x1c7451f80c71eaa 0x9b4764859b0b3e 0x113c6508b67043a) (w 0x20f4189883704da 0x6fc23340c7820e 0x2f545338b5b045f 0x4d4098812d1dd6)) (q (w 0x41c136844f018e 0x31e41e8313106e 0x2d6c227822f1dd5 0xadc194410784da) (w 0x8be41a863d0562 0x1714271859b1091 0x24b43ae822f049a 0x105c079871b0e2a))) (q (q (w 0x21442578ce1107e 0x1f6c0838847109a 0x4c45ea8a670246 0x44c09a812d1082) (w 0x167c1898837106a 0x2a7c15b8618820f 0x18a41dc85d7109e 0x282c0888627159e)) (q (w 0x1c3c38386771492 0x210c41c87fb1996 0x12bc31e84170196 0x9ec148829c845f) (w 0x213c03082fb05fe 0x1e5c3ed822f08fa 0xe9c420817102da 0x211418988370b7a))))))) (q (q (q (q (q (q (w 0x3c441f87b910a2 0x180c0b28bd50092 0xe3a024c83501ce 0x2efc10e80630b3e) (w 0x1244268b671942 0x3c45ea860302ca 0x20d4189883701ce 0x393c0b6827a8093)) (q (w 0x23c3018f3f04d6 0x1240b18bc902d2 0x20d441d8313106e 0x23c1d286028093) (w 0x5ac06e8bc902d2 0x20ec06381070092 0xc4c41b8835107a 0x23e18b8049862a))) (q (q (w 0x321c40740c78b46 0x582083c08d0476 0x2d6c15a824d0396 0x4d4096880f0376) (w 0xd7c15b810702d2 0x222c31e859d0b42 0x23c18988730c16 0x23c51b80c71bda)) (q (w 0x58618980c710e6 0x11f429381f90115 0x18474488c30486 0x22fc1428221049a) (w 0x165c3428ce705fe 0x22e4445859d047a 0x1f0c065860b1166 0x4c45b388c101ba)))) (q (q (q (w 0x21cc10285a11176 0x39c4078a2f0626 0x8ac6f6816101da 0x81469a80c7011e) (w 0x3b4073880f0262 0x37b4063887302c2 0xaca045c313011e 0x5bc594408f80c2)) (q (w 0x87c56985bb0c26 0x64c5f985cf12d6 0x184c72040c784da 0x89418382210b76) (w 0x173c0c98bf3018e 0x18b42dd40c784da 0x77416881e31c82 0x163c6fa41618b9e))) (q (q (w 0x7540ed85bb0c5a 0x4f4765816118c6 0x164c0b98591018e 0x257c20c85cf0b2e) (w 0x222c45c826d1ba6 0x257c20c84dd0b2a 0x16546e9888b1172 0xc45ad40c784da)) (q (w 0xac60140318066 0x2bc10e892a827b 0x5ce7438a2482c3 0x9b45b3821d044e) (w 0x2e6a0eac28903ae 0x7e60c181870672 0x2e6a117c96b1256 0x2bc05981611df6))))) (q (q (q (q (w 0x75465040af8022 0x58613682b1056a 0x3d7c38c851d1e5d 0x2c05782b502c2) (w 0x4d445a40af84da 0x1b4446287e50126 0x3a1c19080c9060a 0x166c2af896b1b2e)) (q (w 0x5c045851d0e3a 0xad415881d7056e 0x7560b0811304da 0x2bc23a81351dd5) (w 0xc6136803102c2 0x2bc01881310301 0x2e6c19c82b502c2 0x1d42018c26d03aa))) (q (q (w 0x4c409a80ed01e2 0x664183830504f6 0x29b20eac0af04da 0xa141278da71cd2) (w 0x8b2123c1950522 0x2d9c13682ed00b6 0x6bc11b88be845b 0x31c04585a10b3e)) (q (w 0x2d9c11681f8818f 0x4c409a8750845b 0x3c412380c7045a 0x754057826d01da) (w 0x3b411740c78062 0xc601880c7020a 0xad2063c88b1c49 0x1a9c0f480c71b06)))) (q (q (q (w 0x17c04580170316 0x2fca02fc2f905f6 0x6bc02f859f004a 0xff202fc1930116) (w 0x3662063c4b9021e 0x1c7c17f41d58332 0x128420380630eb2 0x8b609c84b9093e)) (q (w 0x5a2047c08f055d 0x93e046824781da 0xb440474255826a 0x134a0dbc1b704b3) (w 0x1240d7417382e6 0x9760988f428093 0x2c32130c5ed0b99 0x31940fb42678696))) (q (q (w 0x9be59781f684d3 0xdd2075c00b01d5 0x4141174273896e 0x9d658c8d20845f) (w 0x2cf213bca970115 0x297c27342818016 0xa2e09a8f58850f 0xcfa146c6430755)) (q (w 0x4409d42938022 0x4ee7778b348023 0x49214cca950115 0x66409441258c8a) (w 0xa764a8808a8253 0x41a14fc1311ec1 0xc5c37541078b46 0xa8e1db8c508543)))))) (q (q (q (q (q (w 0x41a15cc1391d25 0x14f438e41078112 0xc1c1818e86857f 0xb1609c827c8587) (w 0xb1e25684a90d61 0x140447b80290c61 0x3bc446342d38a06 0x2212061c0c3029a)) (q (w 0x175216ac7bd0592 0x20a2138c42f04e2 0x29043608c0d044a 0x96e00b825a85af) (w 0xb6636082251819 0x54a16ec92d1ca9 0x11ba16fce7719c6 0xb9622980670e46))) (q (q (w 0x5360a6872d14c5 0x54a129c253031d 0xd9438542e780e2 0xc067518f2e85df) (w 0xc0e1c285b90a91 0x18da128c08b04a1 0x1e7a182c2210446 0x12942cf888b002e)) (q (w 0xc2645184b91126 0x23a185c2210ee1 0xc4c43881d50a32 0x105c18586130612) (w 0x12e4449821b00ce 0xd441108dd71152 0x130426282230336 0x1aa184c53b060a)))) (q (q (q (w 0x19c44f85491daa 0xd0444988a91146 0x3a9c663406b8a4a 0x88c00b808b082e) (w 0xbf443e430b8442 0x5c01781131e26 0x884045830b09c6 0x12e426484a50436)) (q (w 0x5c43d4430b860a 0x1374480801718c2 0x3b54088871714e6 0xc0c292830b0722) (w 0xc2403589d70a82 0xc140c984a50972 0x8841118dd70336 0x39b4424430b882e))) (q (q (w 0xbf418b86130262 0x370443f86331a3e 0xbf443f430f8626 0xba18dc113023a) (w 0x1fc4187831b002e 0x1ac264821b0616 0x8841118dd70612 0xc140c984a50972)) (q (w 0x3204309808e8617 0x68410b88770c66 0x5c574894f0a1a 0x375c292821b0332) (w 0x237427182210446 0x12e418588df0612 0x2a9c1224217860a 0x142c2eb824d0e56))))) (q (q (q (q (w 0x21dc1ab863305f2 0x138c10b83130116 0x86c18588df11ba 0xc1418485250972) (w 0x85e11082231bae 0x23c6fe81a11839 0xbf464086130226 0x22c44183570c66)) (q (w 0x9166eb85250626 0x3a3a185c01715d1 0xc2c4d98785028e 0x12e4471891107a2) (w 0x51c124430f860a 0x275c18788c10b46 0x240c48583050336 0x91411082231bae))) (q (q (w 0x85c471890b1206 0x275c2a0821b0332 0x88c6eb830900d6 0x64c25284b90442) (w 0x234a10bc19b060a 0x6843ad4245986a 0x184c17c808f049a 0x3fc31984e30bae)) (q (w 0x149401e88cd119e 0xe0c10b8245186a 0x64c184806b13ae 0x1304252821b0336) (w 0x12e411082231bae 0x3546ac406b860a 0x1f9442c8417023a 0x76206ac8b510e6)))) (q (q (q (w 0x1f7442e8853002e 0x25b44a7830a83b3 0x21f420f8110842f 0x76410b88dd14c2) (w 0x21a206aced901aa 0x35448188c1042e 0x33b401e81f71db2 0x3b742cd8c35041e)) (q (w 0x275c29d83830b3a 0xe2c19b85d70c26 0x14940358c830c66 0x86c0cd81930332) (w 0x131426084c9094a 0x12e411082231bae 0x320c485406b860a 0x30206ac38b0722))) (q (q (w 0x85e04b81d99492 0x5442cb8e8f0379 0xc5c4d9826f028e 0xa9c04b80370e2e) (w 0x21a417e82f90226 0xf4400b861b056e 0x5c18a8036812f 0xd5c06a8096828f)) (q (w 0x5c0a380370116 0x6ac441861b056e 0x129410d81c31206 0x22a44eb84b911c6) (w 0x66c11082231bae 0x63a04bc30500d6 0x35c1b481bd8046 0x21a468f82f9054a)))))))) (q (q (q (q (w 0x86c0cd8193028e 0x8841118dd71152 0x47410b4147856e 0x3540a388830626) (w 0x25c2cf861b1182 0x22a447187f513ae 0x1324252821b0336 0x375c03583050972)) (q (w 0x62204bc2210446 0x21042d088dd0396 0x9e41d680a11906 0xbe4126802304ae) (w 0x66c0c9889310ee 0x18542eb84b90436 0x8841118dd7060a 0x1ac30d82b7002e))) (q (q (w 0xe44641831a8143 0x344c07981110716 0x375c01b80170116 0x28420b80d5802e) (w 0x88c18284a50436 0x1ac30d82b70442 0xbe420b80da8143 0x2843ef87e905fa)) (q (w 0x12e426484a50436 0xc1403586150bae 0x86c0ea40a18442 0x36e11082231bae) (w 0x25cc01d82b70c35 0x6ac03580a101b6 0x375c2608433012e 0xc1425c82210446)))) (q (q (q (w 0x37f460a85c0812f 0x167446688cf09c6 0x22c18b883f0b42 0x44c15b824d0076) (w 0x234c17e861b05f2 0x86c04b803d118e 0x175c25c8dd7094a 0x88c110806b0c2a)) (q (w 0xbdc01d4097860a 0x1ac04b861b056e 0xd5c2718bfc80d7 0x1fb43f189d6812f) (w 0x17b45cb40a18992 0x30e07e80c281b7 0xd141a384ef0eb1 0x22d418c88c081fb))) (q (q (w 0x38c449411d9166 0x38e045811d021e 0xe1c0c782a50069 0x10441a08eaf0702) (w 0x135c26c817102b6 0x11cc01180e307a2 0x5c0cd81930212 0x161c64e85d70466)) (w 0x18417e824d1a3e 0xc1c31b821f05f2 0x6b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(6,1026919682631073927),(8,76473192009125538680750227),(9,1026919682631073931),(11,129),(13,96217066496016),(16,1080966727188471920),(17,9335079424828693086347),(18,1515582),(20,1094496220117393614),(23,38689869393186286123597850),(24,133603213631566),(26,626472924439888473217845092525),(27,8590442552),(28,76473745663674068514472104),(29,507960),(30,14362820694),(31,103367400792108542871592982),(32,73148646149317538956542123),(33,98416358219918),(34,62),(35,900821640501395593),(36,11677581358),(37,371416772350995155627658633295),(40,1540279456911474758),(43,12215238702),(44,1089973376687325319),(47,56826413428427738605527118),(48,1121499123834839191),(50,1022419930287661190),(51,1597526),(53,139104932470957),(54,55),(57,3506238),(59,34760011924706101771714630),(62,58639802135330033620893830),(69,639039),(71,1121499123901980838),(73,1032515441575166157706720682010),(74,16712106089),(75,886401642377635721902182555727),(76,24361025592),(77,1932092074401251350),(79,8458388799046729633446774136520730),(80,139103053611036),(82,1026941675548197009),(83,14429577351),(84,66498742218954119836795020),(86,522480785270915134),(87,133603213631635),(88,28186771518),(96,3407934),(97,4746653365566915106095686178291726),(98,16174759999),(99,344407132454281079470421390104618180559036),(100,9335147005211651268781),(102,37783101309053563839307802),(104,32342160285473544417697806),(106,42041886271053798075047204730782023709),(107,1089998668676251814),(108,7158178974346683555903),(109,139104933011625),(117,8486470650642897944723),(121,1558296054712647706),(122,601709588411321238805166506118),(123,109412398870107956041179215),(126,626472622208523650351406588084),(127,14362787926),(130,1094478076094898315),(131,6899906538516516036686),(132,1103514964244193426),(133,71333560175304735051579531),(134,3383358),(136,1558296054712647754),(138,64985297241889629805297678),(140,1540279456911376406),(141,963865986359541816),(142,4908882930625964652860649224257586),(146,37783101309053563839332431),(147,1540278906820018198),(148,9335137971623983227054),(149,1558295504352788506),(155,8634062628076712738963),(157,1135044011537268957),(158,1094477526070321287),(161,29233199626681592791980712730929811912669628866566),(162,4612194984015327518737),(164,344407132271707200249010179025904319185035),(165,121510397894811),(166,299615645461855750389538013198),(168,1504246261309063238),(169,1504245711217672206),(170,601709589665843972449458782402),(171,4612208498113818263615),(176,1094477526070411414),(181,100615851294873),(185,8965928365623847772328),(186,100066296062006),(187,80273610948643),(190,38690238400125904376971338),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(197,28992077886),(198,873791246241448070),(199,873793445264703622),(200,873797843311214726),(207,1026919682631073959),(209,931005871429744064899861381174),(210,100065826299958),(211,1634875391796404316),(212,1504253408134668358),(214,626467785988650769584965820552),(215,11677450286),(216,10846928735012546469894),(217,76171477315281164491440278),(219,1121499123834757255),(222,5132014189021588908510941761650822),(224,32342381650910976496189482),(225,16242229475),(226,5111635216467800335646038409986182),(227,12215124022),(233,4722848421910810181674),(234,9335142475223409205418),(236,2842686),(239,599221918870611130292424392730),(242,316947713149059253364524245054),(243,1121530463741853896),(245,199027308986435),(246,38689795678261537472593934),(247,8966085996559346057350),(249,12322933991431280402446),(250,10994520702001000833034),(251,12483674158),(252,73449143448125039587704966),(257,188022327369750),(261,846820508149126327687409426454),(262,133057014513778),(263,129205234262155),(264,188030850195478),(268,1558330689328922698),(275,68915671633577930871070874),(278,76473708756678423365509259),(279,8965964399369407094918),(281,139101979762861),(283,925743),(288,2821383229065592312338221703088757327256666247),(291,100615649869959),(293,3506223),(295,100617059254407),(296,1048654),(297,64987179269202894015053962),(298,986391135013691527),(299,139103523324049),(300,1121499123834757286),(301,136351656902718),(302,102814740168732),(303,11289668611578937106450),(304,1139547611231699154),(307,1139544312495554773),(308,9334903783343110029358),(312,1094498968694907027),(313,14698520715),(314,118210788909194),(315,27808651527893742229381134),(317,9298001285247925452954),(318,842270998598467723),(320,8486344547653704138899),(322,103916131229862),(323,1053963273782313099),(325,8929282597998741119115),(326,113643639274792352479641625),(327,810743601982406702),(329,8634062628076712550547),(330,12765664862996902658067),(331,139104932921557),(332,299615645461891783584133873686),(333,918844286824349742),(334,2332742054721546701964535277076506),(335,73148092607368896418242694),(336,15975704609036242903054),(337,7932942225992777425031),(348,8929210537654111821963),(349,4722888963653842223154),(351,1121524965713928361),(352,1540347076876484630),(353,1139535512979595432),(354,986391134678147211),(355,122407429003680743806222365),(357,12416393279),(361,9335083945472898482290),(362,1116994972370288697),(363,626472924476817994562544238760),(364,1139547611231649965),(365,136901480063142),(366,29059063870),(367,264948790447315183715521740814),(370,9335079443522538586319),(371,1504280895925338182),(372,10537320590),(373,8855486620552029077654),(374,129205167079563),(375,12655011432248984223814),(377,1099011913835569335),(379,14429921343),(384,73450729886136926427529366),(385,1049465171041722536),(389,3473470),(390,8120680473),(398,8486326530506415587471),(401,1099011912292032595),(403,8154447271714434203802),(431,58639802162356030840946826),(437,9298154429076471185580),(438,623978908149531051570102501518),(440,1035945575865450695),(441,9335169527061702738093),(443,1035945575865442438),(460,503637012723911955489638223225871143288850),(464,284757342233196325944519417870),(471,8154397743114857177230),(472,1053962173263995018),(473,124829523650768629538807846),(481,126941195970631135958482956),(484,2373311824781095194888908734529546),(485,118210050654271),(486,12765664862997775466522),(490,1139544311555612853),(498,136902688047273),(499,1139513521673158810),(503,9335174031209676587160),(507,992862067351006255389415669826),(524,1085492868750647490),(538,981902380739747986),(539,1089988771796639890),(540,1089990970819895442),(545,136351656902713),(551,118209782366271),(559,10478165015062468829203),(607,95667712679960),(614,34760233285634986286137366),(617,1026919682631098536),(631,1117027414004367540),(644,76473745663672971553325268),(655,73450766883216111613165715),(667,13282196226605859799080),(681,96218006110353),(710,1080994218401956012),(745,316947410622388883936128917566),(756,111230030769542853118722102),(757,921139219441970303187357958226),(765,9298262528113656627335),(773,968376736504209471),(808,563012083009683536),(809,14499438098204019736582),(810,623997044361407779714067169424),(811,8929061902373466005673),(815,9335151500564874297500),(821,783706608773414975),(822,3318031),(824,3547409),(827,3547417),(829,3547421),(830,14499591230488700059682),(831,6937183316949163745137512682283054),(834,96218006110347),(836,3285287),(838,3350823),(839,14499591248083033849922),(845,3219763),(855,128106997809320),(856,14942313105852063088706),(857,80273610948675),(864,1139547611231649980),(870,80273610948709),(877,1035908187906162790),(879,1089951383434608754),(881,702641815480746012),(882,1116972981198831736),(888,1053922586415644778),(889,3023183),(893,3514703),(900,3449175),(902,3514711),(908,1859759),(910,15705358563),(911,136355885244595),(924,3383659),(925,3416427),(942,3449203),(948,10738180177),(951,3088753),(957,100616052613262),(962,100949254004974105169363023),(964,34760011924705551143452694),(965,118209178165311),(967,284758853980834210783664201807),(987,684627416971264024),(1024,819735405792378934),(1026,837749804301860922),(1031,927821796849270862),(1033,963869287847886934),(1035,981864992377716826),(1038,968374534997680271),(1049,1134987379708313724),(1067,810743601982406719),(1082,9150548933144977547322),(1167,196819561537603),(1169,3383655),(1174,3547457),(1175,3449209),(1178,12215238719),(1179,76472970648196653763477643),(1183,139104932765880),(1186,36574175471422335722242073),(1191,3481959),(1200,8634098644228005576842),(1205,1094478076094898346),(1209,12483739711),(1212,12483674175),(1215,11745280145),(1217,118209782169742),(1218,2028466290842674116885172300431366),(1221,3023207),(1222,316946806196426614562297086022),(1228,139104596893867),(1230,13208332681419566997542),(1233,14429659278),(1234,963850593868234838),(1237,100065357193279),(1239,21475885115),(1241,3481935),(1259,1139536064882999490),(1264,3481903),(1266,1026937277300465858),(1270,14765744323),(1275,16980418780),(1276,3383639),(1279,100616052523143),(1283,1040432131183337622),(1285,3416445),(1292,16980418748),(1296,102815075868819),(1297,139104933011640),(1301,120409073827982),(1305,102814740168794),(1306,96217603424395),(1307,102816082477195),(1308,14430003350),(1309,102816552321087),(1310,56523739179596072250032191),(1311,8633918497494601515146),(1312,1139547611231699122),(1313,1139540461855793340),(1315,3383631),(1316,3416411),(1317,2842967),(1318,34760011924706101771681818),(1323,2941271),(1324,284757342233196325944452268058),(1326,120960977551547),(1328,8929260079443331440723),(1331,783706608773414958),(1334,1035923583082487942),(1336,102816686727315),(1337,3481969),(1338,3039567),(1340,284758551601733291994249576486),(1356,102816753819802),(1359,3122240455364105195389349438561857214248787978),(1363,3416435),(1373,118207634554904),(1377,12359881541468409315402),(1379,120960977617083),(1383,1711436585998639196),(1396,28455206974),(1398,7302553858654636807934968194465862),(1401,3481963),(1403,76473708765686722736128212),(1405,5132066196407620016681475903127746),(1407,10268885134),(1413,16175038671),(1418,1711436585461702748),(1420,1761475),(1423,1657393389933256784),(1424,3449191),(1428,136351858401432),(1433,16711614569),(1439,8486326530506415587462),(1442,64684431255916228755112022),(1443,163425616307353245215308726278),(1444,139104932520117),(1449,120409141239978),(1453,1094477526070509718),(1454,8043708236831480209423),(1459,1094477526070542490),(1469,124806851911818),(1476,1103503417425625244),(1479,133603012305043),(1481,12550611091),(1483,16712106153),(1484,120410617782426),(1485,1094498968359362743),(1488,720660063086346303),(1489,70730278001252019864174786),(1492,120409141239986),(1493,3514715),(1495,13356005721448725102666),(1497,134702725243050),(1501,1099011914909311159),(1503,8966176068551893532811),(1514,824254399454986286),(1522,14430126215),(1527,1941709),(1529,8486331036855090659496),(1532,118209245298823),(1534,13208413754460270772294),(1535,116010826260627),(1536,1121529913046130869),(1541,133602676686911),(1542,1139547611231781084),(1544,103366642786331),(1552,1704081),(1557,2744641),(1560,990912328974655622),(1563,8633859902864313901102),(1571,1089975025887764626),(1572,8929066404873044705419),(1575,8929215044004330766538),(1578,103367400792108542938767439),(1580,1089998118048161993),(1581,9150688575523980214422),(1582,599233709255209296722970951818),(1583,599233709292125307270466224332),(1584,13577380161131920351249),(1585,1094477526137757862),(1591,8929061901822569136274),(1598,1139539913106481325),(1601,1090000867967975594),(1603,842273746773524627),(1606,69520577260745462375579798),(1610,117109666349102),(1611,35063091988392191936053318),(1613,1094498968963309715),(1614,139104597278893),(1616,1094478076094898330),(1617,1139544862318100653),(1618,73450729886136926427529384),(1619,1139547611030405333),(1621,626472622208501129054197973186),(1625,1121529913046376658),(1629,8486466127797655748697),(1632,3039575),(1636,626472622208523650349258932396),(1639,100616052621459),(1640,27808651550416138681237526),(1644,264950301641537240492568870991),(1646,116009685147786),(1651,58639839069354977142194310),(1653,10537353366),(1655,13577380161132188786705),(1656,1058448728716075162),(1657,22482518072),(1660,175930451370009),(1666,120410617757883),(1667,102816485294234),(1671,10537353358),(1672,12550643854),(1674,842273196279382070),(1679,103366643761299),(1683,120409074057386),(1684,968374537145409671),(1688,1135011021960085660),(1689,1135011021960126620),(1690,6899906535768877908119),(1691,873796744135131270),(1696,113811735707783),(1700,100615448510488),(1711,1058470170803388525),(1715,8523269561548874596490),(1718,32342566145363964701524006),(1723,100615448510550),(1726,963870386017198219),(1728,873799495061913738),(1730,96218006102151),(1732,837768498281513018),(1736,9335169527061367193780),(1741,119858981978175),(1742,100616455323795),(1746,833262149740863630),(1749,102266326351930),(1752,12322906976431257542726),(1754,950362337122140307),(1755,8634062630277010899082),(1757,100066363170832),(1758,100065222320144),(1760,128655075131455),(1761,968374534997622918),(1767,9335151511563211866284),(1771,1139547611231781052),(1772,8486321992267675230262),(1773,138550679928895),(1774,126456051843135),(1775,819754099772031039),(1776,100066027626524),(1777,1310801),(1779,842270998598467727),(1783,9187564045973885362352),(1786,1085492869287542978),(1787,13087727702),(1790,12765628834750780792858),(1795,9150548930945954291766),(1796,74959009283906837427200087),(1797,891813343278465159),(1798,73147945024407458219982998),(1799,134704335896755),(1800,4612208498113751154751),(1801,1080981022584717456),(1808,1802321),(1810,873798944500670602),(1811,968376736503939206),(1813,12322888959833724805134),(1814,56523739179593322934091839),(1815,58639839069350577686372486),(1817,1657386792259280913),(1823,175929444204591),(1825,73146875099735434166681735),(1827,10334953487),(1832,40213893525859272070707472436092682254),(1833,74055635513298410416554126),(1838,100616052646035),(1839,133602945056915),(1842,1080981022718935184),(1843,100616052621465),(1844,1099011915244781735),(1846,7158165463547801387146),(1851,13355924648408021327914),(1852,7932942225441947918491),(1855,13651113095330339184727),(1858,465521978879489530049099808910),(1859,124806650757288),(1860,8412557571359201657000),(1863,8929151952371149840465),(1868,16980336848),(1869,1099011914909573335),(1873,1094477526137757831),(1874,68915671629080378624761991),(1878,101167351849095),(1882,626472622208523650349258932401),(1884,968376736571383955),(1885,1040432681274720431),(1886,15237528568874922598422),(1887,69823878640316744065187990),(1891,1121521114201645228),(1892,1139513522210095258),(1899,1139547611231748280),(1902,73148720008353628869181578),(1903,1035926881885814886),(1909,8966135553199758000274),(1910,8043618171438351753274),(1911,2040037),(1917,124806113878154),(1923,6863017558368784269427),(1924,56523739197617067829280831),(1925,136351858401343),(1928,8634040080387332194393),(1930,7158178974346951868550),(1938,118209782218815),(1941,102816619479187),(1946,131953073193023),(1948,8929174493463661822102),(1956,968374536943911051),(1958,1116995522328051832),(1959,599232500292500697545736077446),(1960,111829881547431942942285874),(1961,61481460120781403362351713924120502322),(1965,5132029044302060292531397067882630),(1967,133605830647955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1908857 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e4063825315f5 0x66c2fb803513da 0x161c63e8c9d0466 0x18dc10f82fd1a3e) (w 0xf8c5d14035860e 0x1c7c63e82330936 0xc1c31b821f05f2 0xd426b84ef0686)) (q (w 0x2402063c199193a 0x244447089091ea2 0x43e2d780e391a2 0x168c11e80851c25) (w 0x5c08740858376 0x95c709410f87ea 0x1d74539810f0b3e 0xa6c18b80b115d2))) (q (q (w 0x6f41a18017010a 0x159c119819b0326 0xbe41268d1f0446 0x161c63e80fd043e) (w 0x13bc1a183070c6e 0x66464e803509ae 0x56462d4085818e 0x66401a84d9010a)) (q (w 0x18dc10f82fd193a 0x32341d74035860e 0x56c0ac86151652 0x1b7a042c19302de) (w 0x1bc440b89a51ea6 0x64c01180851a82 0x2c43ae85a30336 0x22c01a859f0972)))) (q (q (q (w 0x16b4292801707a2 0x2ba43ae8a7301c6 0x93431580170162 0xc1c68f82fd05f2) (w 0x12e42cf8567043e 0xb941e8808b006a 0x347c26084390336 0xd425c821f060e)) (q (w 0x224c0ef888e810b 0x44c04289e505ca 0x87c68f82fd0872 0x129418380170336) (w 0xf4404584b90982 0x79444f4085806a 0x224c03388a31152 0x19e1e8808b13ca))) (q (q (w 0xe0c0a483b107e5 0xadc038861b0d5e 0x12e400b8e3f0542 0x22c2d181af125a) (w 0x9343ae80e307a2 0xb9402f818b0162 0x22c0c982810212 0x12e42eb806707a2)) (q (w 0x66c00b80350982 0x2146c886330b46 0x8cc2cf83070332 0x19c030805e80cf) (w 0x6640428d910b46 0x17e2cd83d1060e 0x160c100820f1db9 0xd425c83070466))))) (q (q (q (q (w 0x154035810a80cf 0x1ac1144055860e 0x18402a897f00de 0x16940fd82f905fa) (w 0xc1c11981991b22 0x17c03380350992 0x205c1c881ec80df 0x6c04683f90de2)) (q (w 0x18647428071020e 0x5c03085a50042 0x30a042cd1f05f2 0x1c4083801b07f2) (w 0x5c5948e850596 0x22a42e9888e8037 0x38b4449888b1146 0xacc73681bb0476))) (q (q (w 0x129400b84730036 0xaac0af823c8037 0x2142d280210036 0x8c17e82f91a3e) (w 0x88c10f8d1f0872 0x64c03785670c56 0x12e426083070336 0x6e02f8067006a)) (q (w 0x266412685d70239 0xbc08982fd05f6 0x222c4eb8c591166 0x66c04588b51182) (w 0x1be25c84a5060e 0x105c0178c110575 0xad40138388810b 0x4b417a835314ce)))) (q (q (q (w 0x59c0b4815109aa 0x34438b80711366 0x3541c883f90222 0x2f5442588490f2e) (w 0xc5c01182570fb6 0xc1c0c98417010a 0x1bc2d084c9094a 0x175c00b805f00ce)) (q (w 0x14ec30d82b70c56 0x13bc0cd89d70036 0x46c01a84c10332 0x13bc29d861b056e) (w 0x6c2d084c10332 0xd40cd89d7002e 0xc5c16e871a804f 0x2344467883f1bfa))) (q (q (w 0xda41208b288187 0x359c0c282a50596 0x44c061802f0046 0x266417c8d1f05fa) (w 0xc1c0c98199004e 0x6c03785a1094a 0x275c00b805f00ce 0x168410680350336)) (q (w 0x9046c840278036 0x3d6c10f81bf06d2 0x66417e89370022 0x168403383070326) (w 0xd40cd89d70036 0x8c412b8b5c8023 0x902017c19b03d2 0x186c0c282a506d2)))))) (q (q (q (q (q (w 0x6646c8853b00aa 0x275c00d8067060e 0x4600880350336 0x16bc3d283f51841) (w 0x347c008856719de 0x29cc4f0802f05f2 0x2384420831715d2 0x168425c8307004e)) (q (w 0xd402f801b00de 0x19ac2e94011802e 0x224c45188a9111e 0x4400780150032) (w 0x1bc2d084b9094a 0xd402f80670036 0x114c6fb4011802e 0x9c62c89d6804f))) (q (q (w 0x12e40cd801b0022 0x10646f74011806a 0x21200dc4c113ae 0x2c64454888f0cd6) (w 0x3c00a80191126 0x175c2cb806b0036 0x441b985871946 0x66c01a84a50972)) (q (w 0x2bfa008c307002e 0x3a8c09e8b2901c2 0x2bc10f81f91bae 0xc1c008896b020a) (w 0xed41de85508023 0x73c0e4850c8033 0x3bbc14480388037 0x9e3608a2301b6)))) (q (q (q (w 0xbe43f84e310f9 0x14da01acdd910c9 0x8942b240398e6e 0xb6401340559a62) (w 0x1b5c00b8cf8804f 0x2e4c51b86da80bf 0x19e0b780dd1b0a 0x4b4037c08d0db5)) (q (w 0x21651b816302ce 0x4b40b4826b1bcd 0x21f46ee8317108e 0x211c51b86db0626) (w 0x2be189887d062e 0x2eac033805f0f95 0x29840b481130256 0x182c46681bb16b6))) (q (q (w 0x22c12a88dd0722 0x2bc046859d11fe 0xc4c43e8317108e 0x3a2415a405f9bba) (w 0x17c482808f05a2 0xc4c43e88eb0022 0xc5c42380af0376 0x19ec0a189071bba)) (q (w 0xe44095871b125a 0x237453088ff0226 0x9545ad859d02d2 0x2bc00e81bb011a) (w 0x2143d4816d0fde 0x207c44e88e912fe 0x182c466808b002e 0xc5c42380670f96))))) (q (q (q (q (w 0x17e6ee831310fa 0x19e1e8801704a1 0x2162a885a90a15 0x236447a8e7f1191) (w 0x1a057c4fb09ea 0x30e13f80a38146 0x390a063cebd0d9d 0x2cc0b040d58016)) (q (w 0x9b45cd8eeb016e 0x10bc28f8476816f 0x39c07686e281b7 0x38e567884e81c3) (w 0x9ea07ec5a11269 0x2f541178131050a 0x9b418b8b5b01da 0xc8c0e0410792f2))) (q (q (w 0x2d9c13d81e90522 0xe4413681050262 0x4b407a41098116 0x41c0df810914ce) (w 0x213425784eb1092 0x13842d087db12f2 0x3f418b861f0676 0x9b422780b681eb)) (q (w 0x41e18b8979109a 0x120c07e80f50b42 0x2124092884a81eb 0x20fc20b85990b26) (w 0x16843ed84af0116 0x45207ac31701ea 0x1f6c257808b0722 0x16644244109862e)))) (q (q (q (w 0x6fc71380710212 0x3d417b80f10566 0x3f418b85a112f2 0x4260b68a3a81eb) (w 0x3442085c0f512e6 0x302c5b38a3f00b6 0x342087c9790246 0x5b468880711bc6)) (q (w 0xc5c4bc883f082e 0x5b41e540d18116 0x2124087884d01a2 0x16844bc83170b32) (w 0x43e0918cea81a3 0x34407a411592f2 0x14c5ea40d18216 0x34440b581630152))) (q (q (w 0x25e4091816d192a 0x2012029c3170c7a 0x2a60b28685011a 0x14a08dc08d13fd) (w 0x42c06884a50b42 0x23417440d181ea 0xc4c090880501da 0x91c40240f5823e)) (q (w 0x42c07381688217 0x3972085c0f50626 0x42c046880502da 0x343a085c9730626) (w 0x25cc07a810b0112 0x42e0448d1081eb 0x3442087c10f01e9 0x49c38589b305ce))))))) (q (q (q (q (q (q (w 0x1bc436f8391082e 0x35dc2ce80b706ae 0x32c07380ed16f6 0x42c305808b021e) (w 0xbfa087c48301ea 0x42407a411d9e12 0x344472e806e8213 0x424085810f02da)) (q (w 0x3342037c0d101ea 0xca207ac2771c8e 0x1d7422f83990036 0x1c54496867b129e) (w 0x5f410a871b0e2e 0xc5431e81c10222 0x22c1c884e3095e 0x4260b885528037))) (q (q (w 0x2bb2085c16f1ccd 0x1cd439d8b2101ee 0x54c35886f50dee 0x12c038847b08fa) (w 0x129c25584e302d2 0xe441ab841701ea 0x6ec51e40f78116 0xd5c3c4410f856a)) (q (w 0x1b7c20b801a823f 0x1b342ce80b70de2 0x2dec6bb8d4902ee 0x182c06884830db6) (w 0xdb200dc0ed01ce 0x4c467382ff0556 0x3b400a8089040a 0x48400d80e08243)))) (q (q (q (w 0x44200dc06f0c3e 0x105c1c887611756 0x269436f86f11ea2 0x386126826b0db6) (w 0x2a64156823502d1 0x167407082ff04f6 0x486305808b02c2 0x2d6c2ce80e1021d)) (q (w 0x3440458121147a 0x6c30f860b00de 0x105c04f40e1895e 0xca4467890b0da2) (w 0xacc01082b7019a 0x18f424181130b2e 0x12bc305808b07a2 0x3842ce81bb16b6))) (q (q (w 0x2340b4861f0036 0x1ed204fc01b01c2 0x1f843f580f70216 0x5843fa859d0fe2) (w 0x3863f7860b0fce 0x171402685e10145 0x54c73b81270b7e 0x26cc57987090eba)) (q (w 0x138c09587170e2a 0x1fd43f884170722 0x740dd8b5b0b3a 0xd5c070811304ba) (w 0x1fbc3eb87e10fce 0x182c00d8a37013e 0x34418a808b0626 0x165c433401b80de))))) (q (q (q (q (w 0x22c0a28dba813f 0x12bc2ce8865013e 0xc5400d8a3b1bc2 0x5c43cd401b80de) (w 0x165c4408145013f 0x120c1898eed0116 0x21fa051c06f0036 0x6c05180e18b3a)) (q (w 0x5bc43a40a38626 0x2a666780a88217 0x22c44080cd01c1 0x33618980a90226) (w 0x1c240a080f9024d 0x3cc38d87150cf6 0x332070c417149a 0x1bc2418eed0b2e))) (q (q (w 0xc4c00d89730146 0x4c47568a668037 0x15c5108e670ef6 0x6c18b89790596) (w 0x105c239883e80df 0x5bc03740a38826 0x29e4107884880df 0x3d3c0c9883f0622)) (q (w 0x98c0d08a6d14ce 0xacc1408ead049a 0x120c0b480a30562 0x211c02b808b07a2) (w 0x28e2de8979062e 0x282c1048d5f0c51 0xe2c1c887071092 0xd5c20b80f5024e)))) (q (q (q (w 0x32c3c58bd5107e 0x211c02b808b0c7a 0xc5c3ed84af12f2 0x3442de81c30036) (w 0x16c02a820e819b 0x212c67981f280ab 0x299c04187970b22 0x3dc1c5884900aa)) (q (w 0x20fc1ab841701ea 0x1c418e82b705ee 0x33414081690146 0x22c31e85bd0386) (w 0x25e4068884700ae 0x12bc30f88391086 0xc5c3ed806f0f72 0x82471240558036))) (q (q (w 0x41c5b381610e3a 0xc5c41d8057109a 0x120c02a808392f2 0x267202ac01b01a2) (w 0x24c0d0883f0e56 0x302c5ad84e1089e 0x18f4241884d020e 0x1f6c06888470116)) (q (w 0x1540988bd50226 0xc5c00d805712f2 0x22c1ab80e08127 0x20fc17b82a28147) (w 0x4c453380930146 0x1ee402a8113025a 0x15c3ed84af00de 0x25e40688317108e)))))) (q (q (q (q (q (w 0x29c4c140558036 0x20fc07880eb1e9e 0xc5c02b808b07a2 0x1be04185bd12f2) (w 0x6c02b84a500a5 0x38a029c055062e 0x282c42482ed00c2 0x49c08f87070722)) (q (w 0xd5c02b80cb17aa 0x105c0458317108e 0x154091808300de 0x120c068801b12f2) (w 0x6c02a811500a6 0x14e3798c608037 0x5ec0bf8e771045 0xadc6798e2a80ab))) (q (q (w 0x182c538890311a6 0x11418a88690b42 0x21c46086df1d1e 0x1c4048808d0112) (w 0x11f414c4087802e 0x21c0b440918592 0xc5416288691c4a 0xbfc2d388a9041a)) (q (w 0x6c47183131106 0x389415a40879232 0x21344348205036a 0x3b242698317062a) (w 0xbec17f821d010e 0xc4c44188a911ee 0x23404486de810f 0x245c04887d08127)))) (q (q (q (w 0x32c06e80611206 0x234c04981690b42 0x2134434860b04d6 0xc4c4418317062a) (w 0x440064087810e 0x167411e8eb5036e 0x98c00d81bb1232 0x21a447186df0126)) (q (w 0xc5409a8131109a 0x2d417a82f1062e 0x169c189888311ee 0x3b40874093810e) (w 0x4b442688690dbe 0x220c18b83150262 0x21e04980870626 0x21e04385971221))) (q (q (w 0x21e04383171099 0x21c19240938316 0x21e00b8093125a 0x24e0fd801103a9) (w 0x3a2466481b504b1 0x28e6e782f91766 0xda053c9b30615 0x39b201bc0170c12)) (q (w 0x14c0f940cd84e6 0x1eec30584be80a7 0x11418983150f7a 0x38e00b89ae81a3) (w 0x168c38c8e9b0051 0x3ce5f7858c81d7 0x105c3e3847d11c9 0x98207bc119024e))))) (q (q (q (q (w 0x127a07cced7057e 0x175404341078972 0x4860aa8086822b 0x2d9c092c06d10d5) (w 0x4e41278c468273 0x49209ec2fd0016 0x49609e86e504d6 0x239407b8cc11ea1)) (q (w 0x34441108311045a 0xaac06e8357047a 0x28dc2cb88d50196 0xbf46248f490112) (w 0x241403388c31a0e 0x1674486824d010e 0x3de17f8139024a 0x2e66db80b91a4d))) (q (q (w 0x221a092c2b918b9 0x10ac043413d8036 0x50e27580868283 0x10e20a3c0170651) (w 0x5c30841498b7a 0x5662de843682ab 0x21a0adc26d010d 0x302c043416b9736)) (q (w 0x5f65df808682f7 0x21a0bfcc0d010d 0x16f457b418996b6 0x6ae00b898c8317) (w 0xa6a0dec267010d 0x5c05841c1802e 0x70e5c780868163 0x317a0e4c0171929)))) (q (q (q (w 0x16f462741cb8b7a 0x7566528086839f 0x31ba0efc5bd1955 0x16f462441e58b7a) (w 0x4ee2de813a83db 0x21a0f9ca41010d 0x2eec043420d9d46 0x86e4b58086842f)) (q (w 0x394a10fcc63010d 0x16f42fd42218b7a 0x8a617980868447 0x320a118c5bd1ca1) (w 0xf5404342338b7a 0x91660080868483 0x19fa0d9c1b3010d 0x16f470642478b7a))) (q (q (w 0x94673480868493 0x21a129c5bd1db9 0x16f432b42579446 0x9762de82b884b3) (w 0x1952133cc9b010d 0x16f479c426d8b7a 0x9de2de8f4e84df 0x21a13cc5bd053d)) (q (w 0xa404342859ebe 0x41608280868053 0x21a064c0c9010d 0xfbc04341ef83de) (w 0xa2e2de828a8513 0x35a02cc5bd00b1 0x2d9c04340d78b7a 0x1062de80408537)))))))) (q (q (q (q (q (q (q (w 0xa8214fc5bd18b9 0x142404342a1802e 0x98613080868547 0x21a0e9c01703a5) (w 0xc404342ad9942 0x5ce0b980868063 0x21a0fcc1f9010d 0x8bc043416182c2)) (q (w 0xae66598086845f 0x21a15dc2d9010d 0x5c67742bf85ae 0x9c61388086858b) (w 0x21a16bc301010d 0x16f405740db81b6 0x3562de80d4815f 0x21a013c027010d))) (q (q (w 0x397c04340b7816e 0x24e2de809285b3 0x14a051c5bd0145 0x3ac0434017802e) (w 0x3ae07c808680a7 0x492043c139010d 0x10c15a40f98b7a 0x6c6ed404381ce)) (q (w 0xcc13a41259b36 0x30ac0a341398012 0x37046cd8db104eb 0x110c1fa803b0116) (w 0x11d414484d706a6 0x2c73281490052 0x4d42ce85a30b2e 0x59c0b889a317f2)))) (q (q (q (w 0x2e5f2808d01de 0xbc417a8a190145 0x62469480a38022 0x165c0778bf90016) (w 0xb82005c1390b3a 0x88c6d282eb0c2a 0x624694828305ea 0x16842cb8bf90566)) (q (w 0x23407789a30272 0x49412d41398016 0xaf429285e88293 0xec3a582b70c36) (w 0x4e40928149021a 0x268c0b880d10016 0x165c04680ef02ce 0x2e5fc81350b46))) (q (q (w 0x34642e801b10d9 0x3be46f801b121d 0x377c20981d90255 0xe4408981ef022a) (w 0x16743788a33101e 0x6440c281870b46 0x4c4005818f031a 0xaf401d410d825a)) (q (w 0x2aec68a8ddf022b 0x4d42d1827701e2 0x6440c7810d031a 0x1684005812d0262) (w 0x11cc08a8aba821b 0x345418a810d0672 0x2c09681311b86 0x8e46da8472821b))))) (q (q (q (q (w 0x4e66e18800822b 0x434074811502d1 0x3a6005806d0272 0x53c0e2862f00a5) (w 0x2240058141158e 0xbfc7a481ed0d0a 0x434074820505fa 0x2c09280448017)) (q (w 0x14e08680e91e92 0x1d5c08ac92d028d 0x149c08485e9024b 0xec18a8ddd10ce) (w 0x369412b80870886 0x168c2d082d30026 0x2c68381ed01be 0x3d2451b80890b2e))) (q (q (w 0x81417e8053060e 0x4a005c10d01d2 0x60201dc243047e 0x14e5fc8a39146a) (w 0x2102043c92d01c5 0x92c2aa808b0722 0x210206fc74100e6 0x38e42881af0036)) (q (w 0x3a6189813d10ed 0x110a05cc2390171 0x5b40e3410982de 0x1e13f8006821b) (w 0x2c208bc1170529 0xe4403b413d8eba 0x62c25284b91082 0x7242cc884901e6)))) (q (q (q (w 0x213c06b847d06a6 0x211416881b903c6 0x15c2c9883f0092 0x1de0d782cb097e) (w 0x4b415a81bf0cd5 0x3a240118a9917aa 0x21140d78077051e 0x31c0a3407780ae)) (q (w 0xb242cc822d1082 0x6e4047884f08fa 0x3745ea84bf0046 0x164c03b8ebf0196) (w 0x15c0d78845107e 0xe4440740578b42 0x4b451983cd0de2 0x344469840778226))) (q (q (w 0x4dc5a98d2701f2 0x4d402483d10082 0x166402b85a101c6 0x4bc09988048093) (w 0x31e25c89f680af 0x9540e5836b19cd 0xd3c1a680c7026a 0x85c04583d11136)) (q (w 0x13f42ce860b0a06 0x377c42b831310f6 0x31e0cd819d032e 0x129407a811301c1) (w 0xe4447e89f70142 0x31c46d801b082e 0x23bc1ab80d90f92 0x182c2ce8edf1026)))))) (q (q (q (q (q (w 0x215c43d82170b42 0x13f4189808b1bbe 0x65c44d85030692 0x286022819b033a) (w 0x79a039c09b00e5 0x2cc21a83470892 0x2ce05083508137 0x4a063c0a10831)) (q (w 0x28400640138142 0x36605081de801b 0x3a22070c0a11be9 0x28475240f38142) (w 0x4de0508ebe825f 0x24da0a0c0a109a5 0x28405241498142 0x8e0508022814b))) (q (q (w 0x67a0c0c0a10359 0x28411341858142 0x63605082be8317 0xea090c0a10241) (w 0x4bc047403b8142 0x74a050c199059a 0xccc19781f703e2 0x22220c7c86f0626)) (q (w 0xcb4039406780ce 0x3a620c8c88d0662 0xcbc196815107ea 0x4f609e85c4832f) (w 0x22bc45281a7175d 0xcbc25284b90b26 0x20e20ccc8a10666 0xd1c090419b846e)))) (q (q (q (w 0x66c45280e11616 0x16640cc85990656 0x65c44440e18b42 0x1cec5d788af0b46) (w 0x2ff4398872b0df6 0x2294199832f065a 0x159c0f541218b2e 0x2ebc45784b902fe)) (q (w 0x65e4508333065e 0x6c4345866d00fd 0xcb428585110a56 0x1b400180010666) (w 0x1bec0a8815307f2 0x65c39e87411642 0x48445585a31112 0x8ac197832d1142))) (q (q (w 0x38444e8597114a 0x3860cd807f8b3a 0x38607085911149 0x56c0e981e91a4d) (w 0xc5c199832f031e 0x1fc41c806d10aa 0x1efa03fc0e11142 0x38840a840e1861a)) (q (w 0x129458588890243 0x92c37d8bab0222 0x20e4198832f065a 0x44603f88910b2e) (w 0xfd44578ac302a1 0xcbc19684d7004e 0xa408888a50666 0x2284018807f07a2))))) (q (q (q (q (w 0x2eba013c06d10aa 0x3b1c00888af0132 0x20e410f8317056e 0x2dc38e87190a3a) (w 0xccc19788a1004e 0x215408888a500fe 0x194188402780da 0x8340ca819304ae)) (q (w 0x86c14d802517e6 0x56c03f80b70abe 0x167441c83170b32 0x960368855004e) (w 0x21540ad80f10561 0x11d2032c02500da 0x166453680330552 0xb4401280270b3a))) (q (q (w 0x9e036885500ca 0x9401380f10569 0x96036885502b6 0x32c524821902c1) (w 0xcbc19680730182 0x6c03688550662 0x2282013c07f1122 0x2ff45d7889d0286)) (q (w 0x4ac38b894f15e6 0xcb40b081b30226 0x22941988333065e 0x1b442a815b0222) (w 0x224445780251156 0x394070403380fe 0x6c013888d0066 0x22440368855115e)))) (q (q (q (w 0x9e01288ab00fe 0xce03680f110a9 0x1cc18b85a11071 0xcc41968033111a) (w 0xbbc10140658196 0x22ac199832d113a 0x32c0198065111a 0xce0128111114a)) (q (w 0xb0c08280db12c1 0x56c15881d70286 0xc1c08240658312 0x9c412086b3030a) (w 0x75c01381bf00ca 0xcc0c4815b0562 0x482032c06d10aa 0x22745fe87310df6))) (q (q (w 0xcbc196802900ca 0x94455807f0666 0x9608888a507a2 0x86c08280111df5) (w 0x1fc01280b70586 0x56c15881d7004e 0x1b442a80330312 0x9603688550062)) (q (w 0x44c09580870e35 0x21bc198832f1306 0x215403f8891004a 0x8640b4402780da) (w 0x1cc06080cb1492 0xcbc1968027111a 0x9443783130662 0x29a013c07f1122))))))) (q (q (q (q (q (q (w 0x9c03881530626 0x21bc197832d00ce 0xccc09e4025804a 0x2152013c0250662) (w 0x842014c06d0542 0x1c2401480cb01e2 0xcb40a986fd0dee 0xa60368855065e)) (q (w 0x59c06580f10321 0x1c403d879d02e2 0x1b442a83170052 0x247a014c83900ce) (w 0x2b40588b21006e 0xc601283310666 0x2e4c6c28a370d65 0x21bc014816f01ba))) (q (q (w 0xce03688550626 0x1774343869b04bd 0x16fc2e281cd0362 0x253c5538511123e) (w 0x11f4028870b0e0e 0x182c44680330f7e 0x2274018831310de 0x140008333065a)) (q (w 0x8ac03688550662 0xc601288ab0052 0xc4019c5a10051 0x2c8404a891e8063) (w 0x227405680b10bae 0xccc43783130066 0xde01880250662 0x144448f81cd0361)))) (q (q (q (w 0x1b40008333065a 0x2272000c0290456 0x1ab434480010b42 0x2c413f8b2104be) (w 0x141998027015a 0xa4012806d0662 0xe2002c03705c6 0x7ac0e6868d0b52)) (q (w 0x2bcc0a885110002 0x16fc3af89b3129e 0xccc197832d192e 0x6012833d0662) (w 0x155c2e281cd0791 0x2a9c288891f03d6 0x1c2c383894f15e6 0x2254199832f065a))) (q (q (w 0x8ac01283310006 0x5a2001c8a10052 0x54c1268071021e 0x1cc43af86fb0b8a) (w 0x1854292850b129e 0x175c00182110196 0x182c44e859d0002 0xcbc19680050066)) (q (w 0xa401283310666 0xb8c03688550c0a 0x64448031006e 0x600085a30051) (w 0x2202001c1b70019 0x161898f350042 0x8615d814b04c1 0x98443b8391023d))))) (q (q (q (q (w 0x52c25c887f0e3a 0x1364054859d094a 0x3c9401e89790116 0x141418a831310a6) (w 0x115c0d0829c804b 0x201411888771b3a 0x234044802100ae 0x44c43f871d00e2)) (q (w 0x25e4054859d02ce 0x3c9401e83570a0a 0x22c18a831310a6 0x25e2010c0250196) (w 0x8443e40258b42 0x2d241898d89004a 0x8618a831310a6 0x214c054811b00ad))) (q (q (w 0x9e4bc83150626 0x168443e82991b55 0x59c16a88750196 0x2214792803d0ef6) (w 0xc4c4bc831510a6 0x3c945d088748053 0x22440280ab02be 0x214c0548029011a)) (q (w 0xc61898979062a 0xd5c52687690741 0xcc38c82848067 0x2d4503887d0062) (w 0x234044815f100a 0x2a4089802900e2 0x3c9401e89790116 0x9c43b831510a6)))) (q (q (q (w 0x3a401080298626 0xfe46d84021804e 0x16740b8887f0f36 0x25e418a8853000a) (w 0xc4c43e83570042 0x8545a340278116 0xe443c78e77022e 0xbc118807900ea)) (q (w 0x16443ef879b10fe 0x114c18b816d02e2 0x29243858af30906 0x21f40458c550e0e) (w 0x26cc01380010626 0x840458c550e16 0x1c3a013c31310fa 0x9d40a94031822a))) (q (q (w 0x5543b78e328067 0xc4c44282d50a4e 0x49471940378116 0x542028c08b0073) (w 0x73c1c581471856 0x221c04584b9052e 0x1440928525163e 0xfe443e835708a6)) (q (w 0x167443f80050116 0x25e443b831510a6 0x39c11040658626 0x3c1c0e5823b019a) (w 0x12e45a4893f0cbe 0x5b4438808b07a2 0x214c4bc859d0042 0x6aa033c3150626)))))) (q (q (q (q (q (w 0x19c44385691666 0x5c43cd83f910fa 0x21fc002808b0042 0xc54429859d005e) (w 0x19415b831312f2 0x5c40b7879b006e 0x22c43e835708a6 0x9c062800510ee)) (q (w 0xc5418988530042 0x9dc0998052804f 0x92413282b30272 0x3c422782f701aa) (w 0xc4c429808b07a2 0x42a029c979062a 0x8ec4bc40658626 0x19c1378db680cf))) (q (q (w 0x28d404583d10b3a 0x25e406a805702d2 0x19e189831510a6 0x14943a58e331b55) (w 0xaa4288861b1246 0xf41ab89790342 0x1e6c18a88530116 0x1b6189802102e2)) (q (w 0x9cc09d826d09ad 0x8f4028806b0a4a 0x165c0fe82b7000a 0x1b416d8d891e0e) (w 0x167401781710f36 0x39c076815d100a 0x21f44bc83d100ce 0xf401380650116)))) (q (q (q (w 0xc4c429802100a6 0x7f411e4051862a 0x214c073815d100a 0x19e4bc83150626) (w 0x1c47a88a7502a5 0x79415a8043049a 0x214c1ab805900ce 0x22c1c883150626)) (q (w 0x3d416386988087 0x35b4089804f03ea 0x11ec02181a1053a 0x5bc03587df0f7a) (w 0xc4c43c831702da 0xe44109841706ae 0x21fc01780010116 0x3a45a48d890b3a))) (q (q (w 0x9c032805110ee 0xc544298053007a 0xc4c43e802112f2 0x3a402b8168804f) (w 0x39b404481bb04ae 0x214c01388710386 0xbe4bc83150626 0xd5c06580310231)) (q (w 0xa0c01e8065056a 0x21f404582f705c2 0x214c010816f05aa 0x36aa018c3150626) (w 0x32c078803d0122 0x21f44bc80310566 0x5bc3de831510a6 0xc618988850042))))) (q (q (q (q (w 0x1943a580f10765 0x68429380371c66 0x21f404588850062 0x840b8879b02de) (w 0xc4c42980c5000a 0x28d44024031862a 0x7cc074826700ae 0x167438e802f054a)) (q (w 0x25e40dd80270062 0xbe18a831310a6 0x186444385d71c21 0xfe401782a904ae) (w 0x1e6c04580c5000a 0x167443f802102e2 0xc5442980270062 0x1852017c31312f2))) (q (q (w 0x135c2eb80670606 0x91425281571b12 0xfe444386510ad2 0x1e6c04580c5000a) (w 0x1c7443f802102e2 0x3b44bc80310b3a 0xc4c4298027005e 0x12e41514043862a)) (q (w 0x6f4120804f831a 0x1c7406280f10086 0x214c01380310b3a 0x10e4bc83150626) (w 0x2c7a027c1bd009d 0x13c4438051824a 0xacc15b82f7059a 0x21fc38e802f0086)))) (q (q (q (w 0x141fc80310b3a 0x9c0b8879b018a 0xc5418988530116 0x25e42d0802112f2) (w 0xae41f280b28043 0x3ac07480571732 0xacc076859d0e3a 0x6d443882d104b2)) (q (w 0x25e418a88530042 0xa6400240278626 0x165c16a803d10ea 0xacc06580dd01e2) (w 0xc544298021036a 0xbe189888512f2 0x27a018c31310fa 0xa401bc313006e))) (q (q (w 0xbdc43a80c5000a 0x21f40138031059e 0xc4c4298021004a 0xdc43e4025862a) (w 0x21d44bc85a10052 0xc5442982d1059e 0x1417b83130042 0x9e18a831310a6)) (q (w 0x2e5a014c0c5005e 0x21f401482af1c1e 0x214c4bc8021036a 0x31401383150626) (w 0x864bc85a1004a 0x7fc0b9829104a1 0x56c10f829b0372 0x2ffc6b38131055a))))))))) (q (q (q (q (q (q (q (w 0x702012c0210672 0x5641a3834b0b42 0x9618b8bff004a 0x213c49782c90519) (w 0x374030877d097e 0x21242528a2b162a 0x2144145828704ba 0x9ac6b3802301c6)) (q (w 0x840248193004a 0x9e18b883f1076 0x7fc0118d2701c5 0x64c01382b117aa) (w 0x168401083170092 0x34d40ff8184804f 0x299c11781310522 0x8341588ebb0372))) (q (q (w 0x8a40ad821f0386 0x8418b8025004e 0x9e2c98004804b 0x5140134025804a) (w 0x89425282331092 0x207413c8a5d0f2e 0x260c071885100ba 0x7fc73c81bf0046)) (q (w 0xacc0bd8d670326 0x2c75c8df7026e 0x114c0788f25089e 0x8418b808b004a) (w 0x53c25c8d308047 0x29b461882790326 0x260c037802b14ce 0x3ae415982d71cf2)))) (q (q (q (w 0x3c4792844f0016 0x8c010831708a6 0x8412e8a2a804b 0x185c0a6884e804f) (w 0x1e5c11983f90c5a 0x22c038808100ba 0x841078209062e 0x21242c8800502d2)) (q (w 0x9c420841714f2 0x211c012883f06ae 0x84098808b062e 0x240118b3f049a) (w 0xa401380e28053 0x349a013c025062e 0x1c3401f88410082 0x212427185110e62))) (q (q (w 0x9c06582ab05da 0x24536819303b6 0x9441f83570042 0x22c0118317108e) (w 0x28ac01040098342 0x94c5218232804f 0x29e442482010b06 0x38c4208307082e)) (q (w 0x3ab4097824d004e 0x245ea866b0562 0x20fc010808b0342 0x8c18b8847004a) (w 0x210420981068013 0x21242718f510b8a 0x1dac14688510b22 0x46438389f9154e))))) (q (q (q (q (w 0x244164847d000a 0x374098824d097e 0x3604157884f0196 0x84004808f0566) (w 0x9441f83571076 0x22c0118317108e 0x12840a78b888013 0x16c031821702ca)) (q (w 0x5f4041829b0e3a 0x299c11781930262 0xc5c10682d703aa 0x2102014c0230042) (w 0x3e4515402b8096 0x8404583d1026a 0x260048028805f 0x8400480e70501))) (q (q (w 0x105c44940098046 0x1bc451e8db714f2 0x16740d0824d02b6 0x3c19c888f113e) (w 0x28dc1af82b30562 0x94011808b07a2 0x3e010800914e2 0x224c2888a57007d)) (q (w 0x5ac6db835709c6 0x35dc36d8e6d0de2 0x29c404583d119ba 0x1c740d080ed0196) (w 0xaac010800919e2 0x8413e8023001e 0xa600782ab0012 0xd5c20b829d1145)))) (q (q (q (w 0x1b6c736859d02d6 0x28cc5bd8cdd1aee 0x68401481130262 0x2453880230116) (w 0xa600780ed0042 0x1b6c2cb80910009 0x4c47a68d771a92 0x32c0048a710046)) (q (w 0x84047800f01da 0x133444940318052 0xce44518db709c6 0x35dc36d859d1c12) (w 0x29c404583d11a6e 0x37407680cb0012 0x8410f808f001e 0xa4157824d0046))) (q (q (w 0x262c04b40378062 0x2443c887cd1c66 0x82a01ec08b0a4e 0x34cc367822d13f2) (w 0x32ec164816d028e 0x84045803d0f96 0x149c1648038807b 0xf446687c50f46)) (q (w 0x59401d80051c5e 0x167411e859701ee 0xdc00a82050112 0x87c15782630062) (w 0x840458029011e 0x32c00480250046 0x2600780dd01da 0x2dc01f8a4b00ed)))))) (q (q (q (q (q (w 0x3b45bd8a330b3a 0xbdc04583d10196 0x8409a81310012 0x1340678006801f) (w 0x49c7a885bf003e 0x1c243ae81531cee 0x1c5c38a89b315e6 0x1dc20b839109c6)) (q (w 0x28cc0bb87b70de2 0x4c418a83d10626 0x22c1ab8021025a 0x13406140078002) (w 0x39dc7a881530b7e 0xc54189839109c6 0x420b808b06ae 0x24345a48002802b))) (q (q (w 0x840778f110022 0x7e00482cb05ee 0x26cc579875d0029 0xf340bc87170e2a) (w 0x22c1ab8391053a 0x11c7054015882e 0x26141bc897f06e2 0x33c5268a590952)) (q (w 0x208c3e687f1003e 0x44c17b801511da 0x7400783570246 0x4d4282859d000e) (w 0xb2c04583d10042 0x25fc3d540238012 0x1f343f8801f153e 0x2bc1c683910726)))) (q (q (q (w 0x292455380550256 0x1c2c383867715e6 0x105c011803f0e1e 0x48c08982f7056e) (w 0x4d42ce8007001e 0x24165808b0042 0x15cc1e1401f8002 0x1a41ca81a90032)) (q (w 0x1a1c329868f0cfa 0x2fc05d837f0362 0x144428581d1017a 0x253c57981030202) (w 0x1c2c38486771366 0xc5c18a820b0e1e 0x138c04583570a0a 0xfe402840198002))) (q (q (w 0x165c049800511ce 0x2844bf800d0f4a 0x22c23e88e5036e 0x2416587c7056e) (w 0x51a006c021026a 0x155a011c009056e 0x194c1ca8153009a 0x142c0e681b10d0e)) (q (w 0x291c49187390a22 0x6406780230d9e 0x1f1c46f84e3001a 0x7c40a88d90fd2) (w 0xc542ce8007003a 0x2416582b7062e 0xd5c0108123026a 0x1e000800f0116))))) (q (q (q (q (w 0x3c003815b021d 0x11f44a240078042 0x3b1c094884f000a 0x75c38e80c91d0e) (w 0xbdc0c480b70342 0x12fc04583570a0a 0xc5c07180090596 0x284001400d8042)) (q (w 0x26141bc80d90007 0x2943cb8a9f019e 0x1c3c0e480110cee 0x129425684a90726) (w 0x845268a5918aa 0x20ec0458357056e 0x7418b87fb1086 0x400482cb097e))) (q (q (w 0x44001884e801f 0x12fc010831708fa 0x30da001c0090596 0x340018a59001e) (w 0x19ac07188410fb6 0xc5c045800717aa 0x4b409a81310226 0x122003c0210246)) (q (w 0xc5c42380e30022 0x8409a800905ee 0x168402f400d800e 0x168436d400f81da) (w 0x3c010812d0262 0x211a006c007001a 0x2dec0c4810f037e 0x340ad80b7030e)))) (q (q (q (w 0x2417b8317000e 0x8409681350262 0x165c051810e800f 0x6c2ce818911ae) (w 0x26946bb88c70376 0x4d40968007107e 0xbdc01083170262 0x3612780078012)) (q (w 0x1f2007c00702d1 0x8400780e7054e 0x20fc006888f000e 0x3e00482f7062e) (w 0x4673b81150e85 0x3400780891689 0xbdc0108317107e 0x1c17f40198012))) (q (q (w 0x223c00780891e2a 0xc5c41f800d0042 0x6200ec00905ee 0x20fc007801d046a) (w 0x3e00482f7062e 0x81400682d903f1 0xe4416f40198042 0xd5c6db8817003b)) (q (w 0x1bc436d833909c6 0x1c04583d10306 0x22a00fc1e9001e 0x149c00b401d803a) (w 0x3cac00f40178116 0x81400680710b42 0x7e00c8021040e 0x1c0048a990041))))))) (q (q (q (q (q (q (w 0xb4404886e48047 0x32c0738d490db6 0x5042cb8169000a 0x6400f80490046) (w 0xc5c00681fb040a 0x1c00482f70042 0x297406f4019801e 0x9ec2dd81810ace)) (q (w 0x72468780c70e1a 0xddc2d283570232 0xbdc04583d1108e 0x32c54c81651076) (w 0x2f54176884901da 0x840038169054e 0xb2c25f847d062e 0x4200fc00f0012))) (q (q (w 0x22c05b884109c2 0x212400482f7056e 0x46010831705da 0x12400883270941) (w 0x78c0f0884f003e 0x18c00982d103ba 0x2a645ea82a703fe 0xbdc010831702d2)) (q (w 0x4600481e9000e 0x5843b58923012d 0x24429380cb02aa 0x2415b80210116) (w 0x4e007847d000e 0x552008c0190021 0x27e4002876b0a4e 0x22c1e882470b22)))) (q (q (q (w 0x211c0078009056e 0x5c43cb401f862e 0x1200bc317002e 0x58c00bc0170b22) (w 0x80442b82d1109e 0xd5c00380210012 0x22c0078317108e 0x321c07c88408047)) (q (w 0xf4442484e3003a 0x1c40f4800905ee 0x4402d8bd502c2 0x1c0108019062e) (w 0x8c045800f06ae 0x16c5ea8071108e 0x7600c83170022 0xb44cc861301ad))) (q (q (w 0x80407c818301c6 0xf440248c871e16 0x20ec00482f70116 0x4402d8bd502c2) (w 0x1c0108019062e 0x4454c801c8023 0x4600380090042 0x28ac0b18071002d)) (q (w 0xb44427847d003e 0xb2c25f829b10ae 0x3c18b884706ae 0xbfc1538a990116) (w 0x2401080070022 0xe2c0388032802f 0x5c112823302d2 0xadc17f82fd054e))))) (q (q (q (q (w 0x84008829b0012 0xc5c4238357000e 0x12a00bc08b001e 0x21040a48f5b0006) (w 0x22c1e880f901c6 0x1c00482f70042 0xc5c424883b001e 0x8414d819302d2)) (q (w 0x3e40154003800e 0xbdc010808b07a2 0x212400780070012 0x213c23e8169062e) (w 0x98c001885705a2 0xa6c0078c87056a 0x12fc01080070022 0x5c42380090596))) (q (q (w 0xbfc0104003862e 0x38c2cc80f8801f 0xc024816907ce 0xf44007826b054e) (w 0xa6c17b83170116 0x8400480070022 0xa9c2ce802e8007 0x2417b8d2704d6)) (q (w 0x1c01080110536 0xb4407940178006 0x20cc0098307115a 0x228c2d0801b0db6) (w 0x3c543db88170b3a 0xa9c2cb8a37000a 0xb2c17f82fd04d6 0x1c01080110012)))) (q (q (q (w 0xe00b8003001a 0xaa4152800d0239 0x1c01080090006 0xc5c13482fa800b) (w 0xa940eb80070042 0x3600280090006 0x38c5d4821d0315 0xa94002800f001a)) (q (w 0xc5c00480070006 0x5c40ba40038042 0xb02002c003062a 0xe2c0138d050196) (w 0x27e4715815100e2 0xfe4162874b148e 0x37741ab859710ce 0x2c07f83150b42))) (q (q (w 0x22c0018021126a 0xc18a81a4800f 0x28ac05c89aa8013 0x4d404583d1146e) (w 0xc49a80210b3a 0x21ac25c817e801b 0xa4c6be8091053e 0x243dd800d0196)) (q (w 0x1c2b3856910da 0x16846ee80051b7a 0x16742cb8dc110ce 0xc5404583d1026a) (w 0x8449a800b01fe 0x2140a840058006 0x1c2c4d9894f15e6 0x165c4338035007e)))))) (q (q (q (q (w 0x21742ce8dc10722 0x142d08ddd06ae 0x24d400580ff062a 0x1e04580030042) (w 0x165c005809b04c1 0x1406885a10e32 0xc49a83150042 0x2440d287ba8013)) (q (w 0x1c004886b001b 0x165c43385a11bba 0xc49a800b01fe 0x219a003c021062a) (w 0x3fc18a886b001a 0xc01089350016 0x24d46ee85970013 0xc49a85a10006))) (q (q (w 0x3e00180fc801b 0x165c38e8ca70545 0x2c006800f0b3a 0xc00280d1126a) (w 0x1d92006c021062a 0x17ac0a881a907ee 0x1c1c21f89b3154e 0xd5c01f804b0e16)) (q (w 0xe446ee8035023e 0x165c6e088670b42 0x187c42f808b0b3a 0x3420b800701a2) (w 0x8449a800b01fe 0xc18a800510ba 0x3772000c6050002 0x42cb80090b42)))) (q (q (q (w 0x381a000c003126a 0x24d40058315034a 0x17a2003c0210006 0x4244bf81a30ede) (w 0x219c2d08ddd0a4e 0x5d404583d10b2e 0x21ac00080cb126a 0x1e00383150006)) (q (w 0x377402581bd0545 0x165c6e087190b42 0x2c07f808b0b3a 0x14068885d126a) (w 0x32c01083150006 0x272004c0070002 0x336409f86fd0ce2 0x3ec1fc80150f0a))) (q (q (w 0x1eec6f08dbd01a6 0x22c0d2810d12fe 0x3fc22b80cb10ba 0x219c2ce8dc10002) (w 0x168465382a31bba 0x34438c80090b2e 0x2c0038005062a 0x1140108003126a)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h79 h95 h108 h111 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3984,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1058,(R u112 Z2042 112),Z3016⟩,⟨⟨(R u79 Z328 79),Z4061,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1311 u30 30),Z2243,Z3491⟩,⟨⟨(R Z588 u16 16),Z4154,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1532,(R u98 (R u82 Z2586 82) 98),Z3703⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z2787,Z3879⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),Z2091,Z3194⟩,⟨⟨(R u1 Z417 1),Z4093,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1366 u59 59),(R (R Z2326 u111 111) u125 125),Z3539⟩,⟨(R u79 Z646 79),(R u32 (R (R Z1628 u24 24) u30 30) 32),(R u119 Z2639 119),Z3763⟩,⟨Z917,Z1886,(R u127 (R u119 Z2850 119) 127),Z3906⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4024,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1212,(R u34 Z2131 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z475,Z4111,Z475,Z475⟩,Z1404,(R u112 Z2367 112),Z3589⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z1730 98),Z2690,Z3808⟩,⟨Z964,(R u34 Z1924 34),(R (R Z2934 u59 59) u61 61),Z3927⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4043,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1259,Z2188,Z3333⟩,⟨⟨Z546,Z4129,Z546,Z546⟩,(R Z1446 u96 96),Z2488,Z3635⟩,⟨(R (R u79 Z772 79) u111 111),Z1778,(R u119 Z2742 119),Z3840⟩,⟨(R u82 Z1010 82),Z1985,Z2972,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3991,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,(R u112 Z2052 112),Z3086⟩,⟨⟨(R u79 Z340 79),Z4079,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1325 82),(R Z2297 u61 61),Z3503⟩,⟨⟨(R Z613 u108 108),Z4158,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1536,Z2604,Z3719⟩,⟨(R u18 Z891 18),(R Z1850 u108 108),Z2799,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1126,Z2097,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4098,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1375,Z2336,Z3553⟩,⟨Z651,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),Z2653,Z3784⟩,⟨Z934,Z1898,Z2871,Z3912⟩⟩,⟨⟨⟨Z194,Z4029,Z194,Z194⟩,(R Z1232 u96 96),(R u98 Z2151 98),(R u63 Z3269 63)⟩,⟨⟨(R Z510 u66 66),Z4116,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1413 32),(R u112 Z2371 112),Z3595⟩,⟨Z701,(R u98 Z1737 98),Z2696,Z3823⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),Z2948,Z3933⟩⟩,⟨⟨⟨Z255,Z4047,Z255,Z255⟩,Z1268,(R Z2195 u59 59),Z3341⟩,⟨⟨(R u79 Z551 79),Z4141,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1470 u30 30) u61 61),Z2513,Z3644⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1782,Z2755,Z3854⟩,⟨Z1023,Z1991,Z2990,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3995,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1075,Z2060,(R Z3096 u59 59)⟩,⟨⟨(R u79 Z346 79),Z4083,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1332 82),(R Z2302 u61 61),Z3512⟩,⟨⟨(R Z617 u108 108),Z4162,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1552 u96 96),(R (R Z2620 u55 55) u59 59),Z3733⟩,⟨(R u82 Z903 82),Z1866,(R u127 (R u119 Z2834 119) 127),Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4015,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1153 u24 24) u55 55),Z2109,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4102,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1390 u95 95) u123 123),Z2348,Z3564⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1668 1) 34),Z2664,Z3791⟩,⟨Z938,Z1903,(R (R Z2884 u24 24) u55 55),Z3916⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4033,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1239,(R Z2166 u108 108),Z3318⟩,⟨⟨Z520,Z4120,Z520,Z520⟩,Z1429,(R u63 Z2399 63),Z3615⟩,⟨Z716,(R u98 (R Z1745 u66 66) 98),(R (R Z2721 u55 55) u61 61),Z3829⟩,⟨(R u18 Z986 18),Z1958,(R (R Z2961 u123 123) u125 125),Z3937⟩⟩,⟨⟨⟨Z300,Z4052,Z300,Z300⟩,Z1280,(R (R Z2218 u108 108) u111 111),Z3399⟩,⟨⟨(R u79 Z557 79),Z4145,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1479,Z2539,Z3674⟩,⟨(R u112 (R u79 Z812 79) 112),Z1793,Z2762,Z3861⟩,⟨Z1038,(R u119 Z2003 119),Z2995,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1100 u24 24) u30 30),Z2077,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4089,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1343,Z2320,Z3524⟩,⟨⟨Z626,Z4166,Z626,Z626⟩,(R u63 Z1566 63),(R u119 Z2627 119),Z3739⟩,⟨(R u82 Z910 82),Z1874,(R u127 (R u119 Z2843 119) 127),Z3901⟩⟩,⟨⟨⟨Z158,Z4020,Z158,Z158⟩,(R u119 Z1171 119),Z2115,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4107,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1395 32),(R u112 Z2358 112),Z3575⟩,⟨Z664,(R u98 (R u65 Z1694 65) 98),Z2678,Z3801⟩,⟨Z952,(R u34 Z1911 34),Z2904,Z3922⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4038,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1248,Z2175,Z3325⟩,⟨⟨Z541,Z4125,Z541,Z541⟩,(R Z1441 u96 96),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3619⟩,⟨(R u79 Z751 79),Z1764,(R u119 Z2727 119),Z3833⟩,⟨(R u82 Z999 82),(R Z1981 u55 55),Z2966,Z3942⟩⟩,⟨⟨⟨Z307,Z4057,Z307,Z307⟩,Z1287,Z2227,Z3452⟩,⟨⟨Z569,Z4150,Z569,Z569⟩,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3684⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2769,Z3874⟩,⟨Z1048,Z2021,Z3004,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3985,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1059,(R u112 Z2045 112),Z3017⟩,⟨⟨(R u79 Z331 79),Z4062,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1316 82),Z2276,Z3495⟩,⟨⟨(R Z590 u16 16),Z4155,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1533,(R u98 (R u82 Z2587 82) 98),Z3708⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z2788,Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4007,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1115 82),Z2093,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z420 1),Z4094,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1367 u59 59),(R (R Z2328 u111 111) u125 125),Z3540⟩,⟨(R u79 Z647 79),(R u32 (R (R Z1629 u16 16) u30 30) 32),(R Z2644 u123 123),Z3765⟩,⟨Z922,Z1887,(R u127 (R u119 Z2852 119) 127),Z3907⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4026,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1214,(R u34 Z2134 34),(R u63 Z3265 63)⟩,⟨⟨(R Z506 u66 66),Z4112,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u32 Z1406 32),(R u112 Z2368 112),Z3591⟩,⟨(R (R Z695 u16 16) u30 30),(R u98 Z1732 98),Z2691,Z3809⟩,⟨Z966,Z1929,(R (R Z2935 u59 59) u61 61),Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4044,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1262,(R Z2191 u59 59),Z3335⟩,⟨⟨Z547,Z4130,Z547,Z547⟩,Z1447,Z2499,Z3637⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1779,Z2745,Z3841⟩,⟨(R u82 Z1011 82),(R u119 Z1987 119),Z2977,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1070,(R u112 Z2054 112),(R Z3092 u59 59)⟩,⟨⟨(R u79 Z341 79),Z4080,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1328 82),(R Z2299 u61 61),Z3505⟩,⟨⟨(R Z614 u108 108),Z4159,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1547 u96 96),(R (R Z2615 u55 55) u59 59),Z3721⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2800,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4012,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,Z2102,Z3220⟩,⟨⟨(R u65 Z437 65),Z4099,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1381,Z2337,Z3555⟩,⟨Z652,Z1659,Z2654,Z3786⟩,⟨Z935,Z1899,(R Z2880 u55 55),Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1233 u96 96),(R u98 Z2160 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,Z1423,Z2380,Z3596⟩,⟨Z704,(R u98 Z1739 98),Z2700,Z3826⟩,⟨(R u18 Z973 18),(R u98 Z1942 98),Z2958,Z3934⟩⟩,⟨⟨⟨Z261,Z4048,Z261,Z261⟩,Z1273,(R Z2196 u59 59),Z3353⟩,⟨⟨Z554,Z4142,Z554,Z554⟩,(R (R Z1471 u30 30) u61 61),Z2525,Z3651⟩,⟨(R u79 Z804 79),Z1789,Z2756,Z3858⟩,⟨Z1025,(R u119 Z1996 119),Z2991,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3996,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1076,Z2064,Z3112⟩,⟨⟨Z349,Z4084,Z349,Z349⟩,(R u82 Z1334 82),Z2307,Z3517⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,(R u63 (R u32 Z1557 32) 63),(R u119 Z2621 119),Z3735⟩,⟨(R u82 Z906 82),Z1867,(R u127 (R u119 Z2837 119) 127),Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1154 u24 24) u55 55),Z2111,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4103,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1392 u95 95) u123 123),Z2349,Z3566⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1669 1) 34),Z2665,Z3792⟩,⟨Z941,Z1905,(R u119 Z2888 119),Z3917⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4034,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1241,Z2170,Z3319⟩,⟨⟨Z521,Z4121,Z521,Z521⟩,Z1430,(R (R Z2404 u15 15) u48 48),Z3616⟩,⟨Z717,Z1746,(R (R Z2722 u55 55) u61 61),Z3830⟩,⟨(R Z995 u24 24),Z1973,(R Z2963 u125 125),Z3938⟩⟩,⟨⟨⟨Z303,Z4053,Z303,Z303⟩,Z1282,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3434⟩,⟨⟨Z558,Z4146,Z558,Z558⟩,Z1481,Z2541,Z3680⟩,⟨(R u112 Z816 112),Z1795,Z2763,Z3866⟩,⟨Z1039,(R Z2006 u111 111),Z2997,Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4003,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1103 82),Z2080,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4090,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1347,(R (R Z2323 u111 111) u125 125),Z3528⟩,⟨⟨Z627,Z4167,Z627,Z627⟩,(R u63 Z1568 63),(R u119 Z2632 119),Z3741⟩,⟨(R u82 Z912 82),Z1877,(R u127 (R u119 Z2846 119) 127),Z3902⟩⟩,⟨⟨⟨Z159,Z4021,Z159,Z159⟩,(R u119 Z1174 119),Z2117,(R u63 Z3235 63)⟩,⟨⟨Z460,Z4108,Z460,Z460⟩,(R u32 Z1399 32),(R u112 Z2359 112),Z3577⟩,⟨Z669,(R u98 (R u65 Z1695 65) 98),Z2681,Z3803⟩,⟨Z960,(R u34 Z1916 34),(R Z2911 u128 128),Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4039,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1251,Z2177,Z3327⟩,⟨⟨(R u79 Z543 79),Z4126,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1442 u96 96),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3620⟩,⟨(R u79 Z752 79),Z1768,(R u119 Z2729 119),Z3835⟩,⟨(R u82 Z1000 82),(R Z1982 u55 55),Z2968,Z3943⟩⟩,⟨⟨⟨Z310,Z4058,Z310,Z310⟩,(R u18 Z1290 18),Z2232,Z3458⟩,⟨⟨Z574,Z4151,Z574,Z574⟩,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3686⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),Z2776,Z3875⟩,⟨Z1051,Z2027,Z3012,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3986,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1063,(R u112 Z2046 112),Z3071⟩,⟨⟨Z332,Z4063,Z332,Z332⟩,(R u82 Z1319 82),Z2277,Z3496⟩,⟨⟨Z597,Z4156,Z597,Z597⟩,Z1534,Z2594,Z3716⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),Z2793,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1120 82),Z2094,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4095,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1369,Z2329,Z3542⟩,⟨(R u79 Z648 79),(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),Z2647,Z3773⟩,⟨Z924,Z1892,(R u119 Z2855 119),Z3908⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4027,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1224,Z2140,(R u63 Z3266 63)⟩,⟨⟨(R Z507 u66 66),Z4113,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u32 Z1411 32),(R u112 Z2369 112),Z3593⟩,⟨(R (R Z697 u16 16) u30 30),(R u98 Z1735 98),Z2693,Z3816⟩,⟨Z967,(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z3929⟩⟩,⟨⟨⟨Z244,Z4045,Z244,Z244⟩,Z1264,(R Z2193 u59 59),Z3337⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,Z1464,Z2511,Z3639⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1780,(R Z2751 u125 125),Z3847⟩,⟨(R u82 Z1012 82),Z1988,Z2978,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1071,(R u112 Z2055 112),(R Z3093 u59 59)⟩,⟨⟨(R u79 Z343 79),Z4081,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1329 82),(R Z2300 u61 61),Z3506⟩,⟨⟨(R Z615 u108 108),Z4160,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1549 u96 96),(R (R Z2616 u55 55) u59 59),Z3722⟩,⟨(R u82 Z901 82),Z1854,Z2802,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4013,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1141,Z2103,Z3221⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1388 u95 95),Z2338,Z3559⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1663 1) 34),Z2656,Z3787⟩,⟨Z936,Z1900,(R (R Z2881 u24 24) u55 55),Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4031,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1235,(R u98 Z2161 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z515,Z4118,Z515,Z515⟩,Z1424,(R u63 Z2394 63),Z3613⟩,⟨Z707,(R u98 Z1740 98),Z2707,Z3827⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),Z3935⟩⟩,⟨⟨⟨Z262,Z4049,Z262,Z262⟩,Z1274,Z2211,Z3388⟩,⟨⟨(R u79 Z555 79),Z4143,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1473 u61 61),Z2537,Z3665⟩,⟨(R u112 (R u79 Z807 79) 112),Z1790,Z2757,Z3859⟩,⟨Z1027,Z1997,Z2992,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3997,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1083 18),Z2065,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z357,Z4087,Z357,Z357⟩,Z1337,Z2309,Z3519⟩,⟨⟨Z624,Z4164,Z624,Z624⟩,(R u63 (R u32 Z1560 32) 63),Z2623,Z3737⟩,⟨(R u82 Z907 82),Z1868,(R u127 (R u119 Z2840 119) 127),Z3899⟩⟩,⟨⟨⟨Z139,Z4017,Z139,Z139⟩,Z1167,Z2112,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4104,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2356 112),Z3572⟩,⟨(R u79 Z660 79),(R u98 (R u65 Z1689 65) 98),Z2670,Z3799⟩,⟨Z948,(R u34 Z1906 34),(R u119 Z2891 119),Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4036,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1242,Z2171,Z3321⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,Z1436,(R u112 Z2476 112),Z3617⟩,⟨Z719,Z1751,(R (R Z2724 u55 55) u61 61),Z3831⟩,⟨(R u82 Z997 82),Z1976,(R (R Z2964 u123 123) u125 125),Z3939⟩⟩,⟨⟨⟨Z304,Z4054,Z304,Z304⟩,Z1285,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3437⟩,⟨⟨Z562,Z4147,Z562,Z562⟩,Z1490,(R u34 (R u18 Z2551 18) 34),Z3682⟩,⟨(R u112 Z818 112),Z1796,Z2767,Z3868⟩,⟨Z1044,Z2011,Z2998,Z3958⟩⟩⟩,⟨⟨⟨⟨Z88,Z4004,Z88,Z88⟩,(R u82 Z1107 82),Z2083,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4091,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R Z1363 u59 59),(R Z2324 u111 111),Z3536⟩,⟨Z628,(R u63 Z1571 63),(R u119 Z2633 119),Z3753⟩,⟨(R u82 Z914 82),Z1880,(R u127 (R u119 Z2847 119) 127),Z3904⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4022,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1176 u95 95),(R u34 Z2122 34),(R u63 Z3236 63)⟩,⟨⟨Z471,Z4109,Z471,Z471⟩,(R u32 Z1400 32),Z2361,Z3578⟩,⟨Z671,(R u34 Z1714 34),Z2682,Z3805⟩,⟨Z961,(R u34 Z1917 34),Z2912,Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4040,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1254,Z2181,Z3328⟩,⟨⟨(R u79 Z544 79),Z4127,(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1443 u96 96),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3632⟩,⟨(R u79 Z755 79),Z1770,(R u119 Z2738 119),Z3837⟩,⟨(R u82 Z1007 82),(R Z1983 u55 55),Z2969,Z3944⟩⟩,⟨⟨⟨Z319,Z4059,Z319,Z319⟩,(R u18 Z1296 18),Z2233,Z3488⟩,⟨⟨Z585,Z4152,Z585,Z585⟩,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3688⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z2779,Z3876⟩,⟨Z1052,Z2030,Z3013,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3990,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1064,(R u112 Z2051 112),Z3085⟩,⟨⟨(R u79 Z334 79),Z4064,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1323 82),Z2291,Z3500⟩,⟨⟨Z608,Z4157,Z608,Z608⟩,Z1535,Z2598,Z3718⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),Z2794,Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4009,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),Z2096,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4096,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1370,Z2335,Z3543⟩,⟨Z650,(R u32 (R (R Z1631 u16 16) u24 24) 32),Z2652,Z3774⟩,⟨Z926,Z1893,Z2859,Z3911⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4028,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1229 u96 96),(R u98 Z2148 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R Z509 u66 66),Z4114,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1412 32),(R u112 Z2370 112),Z3594⟩,⟨Z700,(R u98 Z1736 98),Z2695,Z3817⟩,⟨Z970,(R u98 Z1936 98),Z2946,Z3930⟩⟩,⟨⟨⟨Z249,Z4046,Z249,Z249⟩,Z1265,(R Z2194 u59 59),Z3339⟩,⟨⟨(R u79 Z550 79),Z4132,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1469 u30 30) u61 61),Z2512,Z3641⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1781,Z2753,Z3848⟩,⟨Z1021,(R u119 Z1990 119),Z2984,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1072,(R u112 Z2057 112),(R Z3094 u59 59)⟩,⟨⟨(R u79 Z344 79),Z4082,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1331 82),(R Z2301 u61 61),Z3510⟩,⟨⟨(R Z616 u108 108),Z4161,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1550 u96 96),(R (R Z2619 u55 55) u59 59),Z3724⟩,⟨(R u82 Z902 82),Z1860,Z2804,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4014,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1151 u24 24) u55 55),Z2106,Z3222⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1389 u95 95) u123 123),Z2339,Z3560⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1666 1) 34),Z2657,Z3789⟩,⟨Z937,Z1901,(R (R Z2883 u24 24) u55 55),Z3915⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4032,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,(R u98 Z2163 98),Z3317⟩,⟨⟨Z516,Z4119,Z516,Z516⟩,Z1428,(R u63 Z2396 63),Z3614⟩,⟨Z713,(R u98 Z1742 98),Z2719,Z3828⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z3936⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4051,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1277,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3395⟩,⟨⟨(R u79 Z556 79),Z4144,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1478,Z2538,Z3670⟩,⟨(R u112 (R u79 Z810 79) 112),Z1792,Z2761,Z3860⟩,⟨Z1037,(R u119 Z2000 119),Z2994,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1095 18),Z2076,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z366,Z4088,Z366,Z366⟩,Z1341,Z2311,Z3521⟩,⟨⟨Z625,Z4165,Z625,Z625⟩,(R u63 (R u32 Z1562 32) 63),(R u119 Z2626 119),Z3738⟩,⟨(R u82 Z909 82),Z1872,(R u127 (R u119 Z2841 119) 127),Z3900⟩⟩,⟨⟨⟨Z146,Z4018,Z146,Z146⟩,(R u119 Z1168 119),Z2114,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4106,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1394,(R u112 Z2357 112),Z3574⟩,⟨Z663,(R u98 (R u65 Z1692 65) 98),Z2673,Z3800⟩,⟨Z951,(R u34 Z1910 34),Z2897,Z3921⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4037,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1247,Z2174,Z3323⟩,⟨⟨(R u79 Z539 79),Z4123,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1440,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3618⟩,⟨Z721,Z1763,(R (R Z2726 u55 55) u61 61),Z3832⟩,⟨(R u82 Z998 82),(R Z1979 u55 55),Z2965,Z3941⟩⟩,⟨⟨⟨Z306,Z4055,Z306,Z306⟩,Z1286,(R (R Z2222 u111 111) u123 123),Z3439⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,(R Z1494 u95 95),(R u34 (R u18 Z2557 18) 34),Z3683⟩,⟨Z830,Z1798,Z2768,Z3873⟩,⟨Z1046,Z2017,Z3003,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),Z2086,Z3177⟩,⟨⟨Z386,Z4092,Z386,Z386⟩,(R Z1364 u59 59),(R (R Z2325 u111 111) u125 125),Z3538⟩,⟨(R u79 Z645 79),(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),Z2636,Z3756⟩,⟨(R u82 (R Z916 u66 66) 82),Z1882,(R u127 (R u119 Z2849 119) 127),Z3905⟩⟩,⟨⟨⟨Z186,Z4023,Z186,Z186⟩,Z1211,(R u34 Z2128 34),(R u63 Z3246 63)⟩,⟨⟨Z472,Z4110,Z472,Z472⟩,(R u32 Z1401 32),Z2363,Z3579⟩,⟨Z680,(R u34 (R Z1729 u2 2) 34),Z2683,Z3806⟩,⟨Z963,(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61),Z3926⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4042,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1256,Z2183,Z3331⟩,⟨⟨(R u79 Z545 79),Z4128,(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1445 u96 96),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3633⟩,⟨(R u79 Z761 79),Z1777,(R u119 Z2739 119),Z3839⟩,⟨(R u82 Z1009 82),(R Z1984 u55 55),Z2971,Z3945⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4060,(R Z321 u15 15),(R Z321 u15 15)⟩,(R u18 Z1297 18),Z2239,Z3489⟩,⟨⟨(R Z586 u16 16),Z4153,(R Z586 u16 16),(R Z586 u16 16)⟩,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3697⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),Z2781,Z3877⟩,⟨Z1057,(R u112 Z2039 112),Z3015,Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
