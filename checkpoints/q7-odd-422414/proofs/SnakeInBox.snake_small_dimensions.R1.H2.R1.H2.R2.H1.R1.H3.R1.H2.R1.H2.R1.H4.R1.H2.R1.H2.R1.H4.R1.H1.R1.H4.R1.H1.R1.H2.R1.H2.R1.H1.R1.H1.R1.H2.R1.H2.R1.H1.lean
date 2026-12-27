import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106114751733905) (lf 14967070879) (lf 113260301500446)) (node (lf 1812127763) (lf 172627285327898) (lf 132506990543024) (lf 128655343566906)) (node (lf 50031738740763) (lf 981897982156300426) (lf 3514795) (lf 50031738740763)) (node (lf 88521223381137) (lf 1761367) (lf 3424627) (lf 88521223381137))) (node (node (lf 10134560903) (lf 6863008549520194945170) (lf 1908965) (lf 13825761358)) (node (lf 1237015) (lf 864793395117523100) (lf 1108019665060905138) (lf 15704342595)) (node (lf 8043492070650799079562) (lf 5302181903) (lf 3178789) (lf 8043492070650799079562)) (node (lf 1482915) (lf 9076798001593970114710) (lf 86871082516496) (lf 1482915))) (node (node (lf 10403045515) (lf 101717107957911) (lf 129207851638955) (lf 12885426222)) (node (lf 118209782161559) (lf 1745101) (lf 16712130743) (lf 131955757547606)) (node (lf 1288047087694561294) (lf 132505178595529) (lf 3440961) (lf 1288047087694561294)) (node (lf 15637815465) (lf 1794139) (lf 10939990040) (lf 15637815465))) (node (node (lf 87420906365067) (lf 106115288719513) (lf 925799) (lf 117659958689846)) (node (lf 119307817394327) (lf 14564270279) (lf 1121531563521802424) (lf 1876070)) (node (lf 53330676293663) (lf 1089988771796639890) (lf 3539287) (lf 53330676293663)) (node (lf 1417357) (lf 999919527894007962) (lf 102265050841116) (lf 1417357)))) (node (node (node (lf 1204363) (lf 864788446778294416) (lf 1004422578034032798) (lf 15369224222)) (node (lf 12013707411) (lf 12953542813) (lf 64329148424243) (lf 117660629778496)) (node (lf 102815008792731) (lf 6241787981) (lf 3375385) (lf 102815008792731)) (node (lf 864779649745649808) (lf 1540279456911376406) (lf 3342709) (lf 864779649745649808))) (node (node (lf 13355901063) (lf 7852171315) (lf 7047274567) (lf 786467)) (node (lf 47832447000599) (lf 1441187618644951072) (lf 66528306159701) (lf 13825212494)) (node (lf 1286173) (lf 114912858267791) (lf 3359031) (lf 1286173)) (node (lf 1482925) (lf 66526963769431) (lf 102264245534736) (lf 1482925))) (node (node (lf 13624369291) (lf 1107986125593821334) (lf 1062978719843958954) (lf 14630469678)) (node (lf 100615985488007) (lf 1630279) (lf 1117028513516011702) (lf 15369715802)) (node (lf 999887088878043278) (lf 1080978823225868432) (lf 3178821) (lf 999887088878043278)) (node (lf 1400875) (lf 12765561280206010400794) (lf 113259898847256) (lf 1400875))) (node (node (lf 113810124972175) (lf 106115288703129) (lf 876623) (lf 15369420854)) (node (lf 7969822190145161576596) (lf 15638077641) (lf 2007261) (lf 16643981413)) (node (lf 53328528777233) (lf 7852433491) (lf 3490139) (lf 53328528777233)) (node (lf 3288719399) (lf 53332555816989) (lf 119857237147676) (lf 3288719399)))) (node (node (node (lf 1006706695) (lf 92487031301390908245950482) (lf 1585320401054597152) (lf 136350046027806)) (node (lf 12013756563) (lf 1532061) (lf 1666395090623021106) (lf 15369502784)) (node (lf 102815008776339) (lf 15906480331) (lf 3244315) (lf 102815008776339)) (node (lf 811043) (lf 119311441748119) (lf 3449251) (lf 811043))) (node (node (lf 900803498022609030) (lf 12148170901) (lf 108807456308923179341512744) (lf 15704342563)) (node (lf 87421443301523) (lf 614467) (lf 136905641320661) (lf 128656685744206)) (node (lf 121506840682651) (lf 999913480378695822) (lf 3522871) (lf 121506840682651)) (node (lf 56628540203047) (lf 136903762043093) (lf 9664462864) (lf 56628540203047))) (node (node (lf 918828892453707914) (lf 35737953558553) (lf 132507057873069) (lf 835630)) (node (lf 7895918115861830975622) (lf 118211393151111) (lf 1693419988130136120) (lf 136354072559706)) (node (lf 18144022470673) (lf 50033618214931) (lf 3342663) (lf 18144022470673)) (node (lf 837764100167843978) (lf 122610379350227) (lf 10201382936) (lf 837764100167843978))) (node (node (lf 1187857) (lf 136902151184553) (lf 647215) (lf 136351656640566)) (node (lf 1269787) (lf 99740291179273090748661770) (lf 2015454) (lf 16241279078)) (node (lf 53330676293657) (lf 14564368595) (lf 3490145) (lf 53330676293657)) (node (lf 1450033) (lf 121510733455517) (lf 128653330300956) (lf 1450033)))) (node (node (node (lf 4764852231) (lf 133603213615283) (lf 827491) (lf 12482723875)) (node (lf 10182981059645553156114) (lf 1581229) (lf 135805995344083) (lf 136352327729216)) (node (lf 120409073901723) (lf 15906611405) (lf 3408159) (lf 120409073901723)) (node (lf 1859747) (lf 9076798002144061571270) (lf 3416479) (lf 1859747))) (node (node (lf 5033385995) (lf 1499191) (lf 136904835670185) (lf 16643981347)) (node (lf 100615985504407) (lf 11953940565911115726914) (lf 16712114357) (lf 14362083414)) (node (lf 8117288054694580748428) (lf 62128917192781) (lf 3506491) (lf 8117288054694580748428)) (node (lf 12416524455) (lf 136903762026649) (lf 131951059927056) (lf 12416524455))) (node (node (lf 43433863553039) (lf 66524816023577) (lf 16175177933) (lf 16643981358)) (node (lf 7896026205551422750854) (lf 7047094345) (lf 136905775456473) (lf 16107044960)) (node (lf 35736342749209) (lf 133605361361107) (lf 3359063) (lf 35736342749209)) (node (lf 1417387) (lf 120410684874907) (lf 86871887822876) (lf 1417387))) (node (node (lf 7674638256168252833928) (lf 9150449853405299277976) (lf 132507057856721) (lf 119859250413626)) (node (lf 50031738724379) (lf 129207314800843) (lf 3293443) (lf 136355146301546)) (node (lf 106113677910173) (lf 14832836821) (lf 3309923) (lf 106113677910173)) (node (lf 62126769446929) (lf 14832738461) (lf 10603577374) (lf 62126769446929))))) (node (node (node (node (lf 1138823) (lf 132504104607913) (lf 14967038159) (lf 117658348077086)) (node (lf 3422773267) (lf 12550824107) (lf 132506722107568) (lf 131953878499386)) (node (lf 85232590957988797898440714) (lf 1053955576194228362) (lf 3547567) (lf 85232590957988797898440714)) (node (lf 106113677893785) (lf 1540279456911474758) (lf 3506547) (lf 106113677893785))) (node (node (lf 10134610055) (lf 8929061901273753084066) (lf 1941733) (lf 14362632278)) (node (lf 17044108140563) (lf 1581121) (lf 1099011914909499570) (lf 16107044931)) (node (lf 8043618172539944263826) (lf 114912858300615) (lf 3326245) (lf 8043618172539944263826)) (node (lf 1417385) (lf 1777753) (lf 10939924496) (lf 1417385))) (node (node (lf 11476787339) (lf 1107986675685277862) (lf 129758144512202) (lf 548910)) (node (lf 100615985488019) (lf 1876173) (lf 16577880279) (lf 136353804124246)) (node (lf 87421577519247) (lf 114912858284177) (lf 3506497) (lf 87421577519247)) (node (lf 15637881001) (lf 51133398278171) (lf 10200924184) (lf 15637881001))) (node (node (lf 113809185431691) (lf 136902151184567) (lf 925775) (lf 119858981978166)) (node (lf 119309428072601) (lf 15638012103) (lf 1121531562716496056) (lf 15705350250)) (node (lf 35736342732825) (lf 1089990970819895442) (lf 3359067) (lf 35736342732825)) (node (lf 1941677) (lf 1810525) (lf 105563585773596) (lf 1941677)))) (node (node (node (lf 1335435) (lf 1466419) (lf 1585320401323098192) (lf 10604036126)) (node (lf 10403111059) (lf 1581243) (lf 1666395641519816786) (lf 119859653066816)) (node (lf 120407194837147) (lf 5436448781) (lf 3424537) (lf 120407194837147)) (node (lf 864779649745617040) (lf 1540278906820018198) (lf 3252619) (lf 864779649745617040))) (node (node (lf 84122371432583) (lf 7852204085) (lf 6912794663) (lf 1335392)) (node (lf 47830836371475) (lf 12953460897) (lf 13724904574675183108148) (lf 13825253454)) (node (lf 51129237069845) (lf 999913480378728646) (lf 3408183) (lf 51129237069845)) (node (lf 1876141) (lf 53332287348761) (lf 105562780467216) (lf 1876141))) (node (node (lf 13624500363) (lf 1515577) (lf 129207784521898) (lf 786478)) (node (lf 118208171532423) (lf 56630687948871) (lf 2039929) (lf 14630568026)) (node (lf 999887088878010510) (lf 1728595) (lf 3260741) (lf 999887088878010510)) (node (lf 58827831894059) (lf 1558296054712647706) (lf 117657945423896) (lf 58827831894059))) (node (node (lf 113810124955787) (lf 136902151184565) (lf 876591) (lf 12214648886)) (node (lf 7969822186296669536392) (lf 15638143177) (lf 1941725) (lf 16644874360)) (node (lf 53330676293661) (lf 5973385237) (lf 3318163) (lf 53330676293661)) (node (lf 3288719375) (lf 53332555767837) (lf 10469769244) (lf 3288719375)))) (node (node (node (lf 2617319431) (lf 92487031319405306755432466) (lf 106993846205060452603936802) (lf 376867)) (node (lf 14161240211) (lf 12953493661) (lf 135806129692899) (lf 12885737536)) (node (lf 120407194820755) (lf 13758980237) (lf 3391773) (lf 120407194820755)) (node (lf 1368227) (lf 118211661586583) (lf 3506553) (lf 1368227))) (node (node (lf 900812294115631238) (lf 1515701) (lf 136905372803273) (lf 15704809578)) (node (lf 100615582834835) (lf 680003) (lf 136905641320629) (lf 131955220676686)) (node (lf 121506572230805) (lf 999912930287337614) (lf 3359035) (lf 121506572230805)) (node (lf 100616656707719) (lf 119311441764505) (lf 15369109520) (lf 100616656707719))) (node (node (lf 1171471) (lf 66524816023607) (lf 15906726093) (lf 15704342574)) (node (lf 7896026205551489900690) (lf 117661167575174) (lf 1693419987324829752) (lf 1876064)) (node (lf 35736342749213) (lf 102158438020455122562727954) (lf 3162443) (lf 35736342749213)) (node (lf 1053936882281627786) (lf 121510733439179) (lf 128653061865496) (lf 1053936882281627786))) (node (node (lf 114908697059469) (lf 136902151184537) (lf 7584161873) (lf 105565599039546)) (node (lf 17044376608779) (lf 120410416455883) (lf 3162371) (lf 16643981414)) (node (lf 53330676293649) (lf 14832804051) (lf 3514795) (lf 53330676293649)) (node (lf 35737416622097) (lf 14832853197) (lf 131951865233436) (lf 35737416622097)))) (node (node (node (lf 4764917767) (lf 102816619585683) (lf 860261) (lf 12885426211)) (node (lf 86321931657363) (lf 1581213) (lf 135805995344051) (lf 13825065027)) (node (lf 120409073868947) (lf 1695823) (lf 3440927) (lf 120409073868947)) (node (lf 10773348927599370633250) (lf 8191327264458147414166) (lf 3383707) (lf 10773348927599370633250))) (node (node (lf 9597722763) (lf 1396146674501828630) (lf 1080992018976014504) (lf 16644333688)) (node (lf 118208171548823) (lf 1679561) (lf 9150688575524852891828) (lf 15369683030)) (node (lf 1302559) (lf 53331750363153) (lf 3350935) (lf 1302559)) (node (lf 15637749927) (lf 136903761928345) (lf 136349106503696) (lf 15637749927))) (node (node (lf 25840603750411) (lf 66524279021593) (lf 16175177901) (lf 102266795671606)) (node (lf 1253401) (lf 5436416009) (lf 136905641238745) (lf 16241279072)) (node (lf 53328528793625) (lf 133605361377491) (lf 3408215) (lf 53328528793625)) (node (lf 15906218155) (lf 999920078253867210) (lf 10940022812) (lf 15906218155))) (node (node (lf 1543675923) (lf 1531963) (lf 132507057856689) (lf 12483035194)) (node (lf 32437673615379) (lf 120410416439435) (lf 3326211) (lf 133057014022256)) (node (lf 88521357598865) (lf 16443449557) (lf 3309929) (lf 88521357598865)) (node (lf 106114751766673) (lf 995415378645057692) (lf 100066161770526) (lf 106114751766673))))) (node (node (node (node (lf 1204359) (lf 132503030800529) (lf 14967038111) (lf 119857371365406)) (node (lf 5570256915) (lf 12550758555) (lf 1085497268139327664) (lf 136351925076026)) (node (lf 87421711769747) (lf 1053962173263995018) (lf 3178773) (lf 87421711769747)) (node (lf 106113677861009) (lf 12617969311018801217558) (lf 3277173) (lf 106113677861009))) (node (node (lf 13355835527) (lf 8929043885775664726162) (lf 2007269) (lf 14630469667)) (node (lf 30238650343447) (lf 175926222979104) (lf 1108019114164240562) (lf 117661569302606)) (node (lf 8043618172539944263818) (lf 122609573945547) (lf 3162419) (lf 8043618172539944263818)) (node (lf 1482921) (lf 53332287348821) (lf 9664053264) (lf 1482921))) (node (node (lf 13624270987) (lf 1107986675685277846) (lf 129758144512170) (lf 13825065006)) (node (lf 118208171532435) (lf 1876181) (lf 16577880247) (lf 14630518874)) (node (lf 8191075032088930599054) (lf 132505178595473) (lf 3522881) (lf 8191075032088930599054)) (node (lf 15637749897) (lf 51133398212635) (lf 100065759117336) (lf 15637749897))) (node (node (lf 87420906365063) (lf 101717107875993) (lf 925743) (lf 12214599734)) (node (lf 6789122479188201341064) (lf 13490512009) (lf 1121530463204868280) (lf 16107044965)) (node (lf 53328528777241) (lf 1089990970954113170) (lf 3391835) (lf 53328528777241)) (node (lf 26941189349391) (lf 53332555817045) (lf 113260167282716) (lf 26941189349391)))) (node (node (node (lf 1335443) (lf 63225878470707) (lf 1585320401323098144) (lf 128653464518686)) (node (lf 12013723795) (lf 1532085) (lf 1666395641519816754) (lf 12885688384)) (node (lf 102814874558611) (lf 14027432139) (lf 3490073) (lf 102814874558611)) (node (lf 864779649611399312) (lf 122610110882003) (lf 3375481) (lf 864779649611399312))) (node (node (lf 92919001391241) (lf 12416622771) (lf 1908841) (lf 835619)) (node (lf 47830836371463) (lf 106115221553312) (lf 13724918087123332661300) (lf 15369617486)) (node (lf 10478164982626875818004) (lf 936862535504150670) (lf 3424567) (lf 10478164982626875818004)) (node (lf 1876149) (lf 66526426882073) (lf 113259361976336) (lf 1876149))) (node (node (lf 42333143965709) (lf 35737953558581) (lf 16175177963) (lf 827438)) (node (lf 118209782210711) (lf 98531217785703672605851654) (lf 1693419988130267224) (lf 128657491050586)) (node (lf 999886538786652302) (lf 50033618231379) (lf 3293509) (lf 999886538786652302)) (node (lf 129205167038635) (lf 1558296054712582170) (lf 119856968712216) (lf 129205167038635))) (node (node (lf 113810124955783) (lf 136901614280857) (lf 843855) (lf 128655075131446)) (node (lf 7969822190145161576584) (lf 15638012041) (lf 16376496348) (lf 15704342630)) (node (lf 35736342700049) (lf 6241820693) (lf 3375457) (lf 35736342700049)) (node (lf 3154468879) (lf 53332555702301) (lf 15369207836) (lf 3154468879)))) (node (node (node (lf 1543626759) (lf 102816619602099) (lf 128658163130530) (lf 1335342)) (node (lf 14161436819) (lf 1581237) (lf 135806129692883) (lf 128655746220096)) (node (lf 102815008776331) (lf 14832771277) (lf 3490077) (lf 102815008776331)) (node (lf 1400995) (lf 135804116164759) (lf 3539321) (lf 1400995))) (node (node (lf 900812294652502150) (lf 1482901) (lf 136905372803241) (lf 16107044899)) (node (lf 118207768879251) (lf 811075) (lf 16443662549) (lf 136353267253326)) (node (lf 10537361549) (lf 1712209) (lf 3391803) (lf 10537361549)) (node (lf 92370185240710) (lf 136903762043081) (lf 9664512016) (lf 92370185240710))) (node (node (lf 17043571204107) (lf 66524279136281) (lf 15906726061) (lf 16107044910)) (node (lf 7896026202252887867526) (lf 5436416071) (lf 136905775554793) (lf 835680)) (node (lf 53328528793629) (lf 120410953392339) (lf 3342667) (lf 53328528793629)) (node (lf 1417261) (lf 121510733439131) (lf 131951596797976) (lf 1417261))) (node (node (lf 7674566190327676371080) (lf 136901614182553) (lf 7584161841) (lf 113262180548666)) (node (lf 32437673631771) (lf 129206509478091) (lf 3187075) (lf 131957099724906)) (node (lf 88521357631641) (lf 16443416787) (lf 3539297) (lf 88521357631641)) (node (lf 62126769446959) (lf 121510733389981) (lf 136349911810076) (lf 62126769446959)))) (node (node (node (lf 4765048839) (lf 133603213631667) (lf 958565) (lf 12886237248)) (node (lf 117108525703317) (lf 1482909) (lf 1108019665061036242) (lf 14630469699)) (node (lf 120409073868939) (lf 5436465223) (lf 3490079) (lf 120409073868939)) (node (lf 1384611) (lf 9076798002144061571222) (lf 83572547584016) (lf 1384611))) (node (node (lf 10403029131) (lf 1396146674501730326) (lf 1117020815994978472) (lf 12214255662)) (node (lf 100615582834823) (lf 1745097) (lf 16712130803) (lf 14362132566)) (node (lf 1288047087694594070) (lf 132505178595533) (lf 3375425) (lf 1288047087694594070)) (node (lf 12416589993) (lf 977398781112287384) (lf 85772107743256) (lf 12416589993))) (node (node (lf 25840603750407) (lf 101717107974297) (lf 8855504637150434525356) (lf 105565330604086)) (node (lf 84628054252200188107210772) (lf 7047028745) (lf 1121531563521933528) (lf 16643981408)) (node (lf 35736342749201) (lf 120410953375891) (lf 3424599) (lf 35736342749201)) (node (lf 1450157) (lf 999920078253867162) (lf 10469359644) (lf 1450157))) (node (node (lf 1812111379) (lf 1414162721943142426) (lf 132506990739664) (lf 12483076154)) (node (lf 32437673615371) (lf 129206509461643) (lf 3350935) (lf 136355548954736)) (node (lf 106113677910169) (lf 14564368533) (lf 3285391) (lf 106113677910169)) (node (lf 132504104607917) (lf 14967070935) (lf 102265185058846) (lf 132504104607917))))) (node (node (node (node (lf 1335431) (lf 132504104607889) (lf 14966972575) (lf 10603986974)) (node (lf 10134659219) (lf 102816283967642) (lf 1990771) (lf 113262583201856)) (node (lf 87421711769739) (lf 5436448843) (lf 3277077) (lf 87421711769739)) (node (lf 725166411895472272) (lf 1540279456911474710) (lf 3309941) (lf 725166411895472272))) (node (node (lf 11208417415) (lf 8929061900174174208146) (lf 7047274595) (lf 14631067738)) (node (lf 47830836387863) (lf 175926222913568) (lf 2007157) (lf 119860592590926)) (node (lf 8043618171440365453450) (lf 114912858300559) (lf 3309875) (lf 8043618171440365453450)) (node (lf 1876137) (lf 53332287348809) (lf 100065222246416) (lf 1876137))) (node (node (lf 11476885643) (lf 1107986675685179542) (lf 129758144315562) (lf 14362001454)) (node (lf 118209782145171) (lf 125358554317000) (lf 16577650871) (lf 14630559834)) (node (lf 999887088878043286) (lf 941365585509941392) (lf 3547567) (lf 999887088878043286)) (node (lf 8560118009301034123400) (lf 1558296054712647754) (lf 105563317338136) (lf 8560118009301034123400))) (node (node (lf 113809185431687) (lf 136901614297241) (lf 876647) (lf 12214640694)) (node (lf 7969714099905612644488) (lf 14564335817) (lf 2007277) (lf 16242221170)) (node (lf 35736342732817) (lf 6241820755) (lf 3440987) (lf 35736342732817)) (node (lf 3288719403) (lf 53332555817037) (lf 117658213859356) (lf 3288719403)))) (node (node (node (lf 89070240874630) (lf 63225610002451) (lf 1585320401323032608) (lf 131951999451166)) (node (lf 14161207443) (lf 1532077) (lf 1666395641519685682) (lf 12885729344)) (node (lf 120407060603019) (lf 14832738507) (lf 3522841) (lf 120407060603019)) (node (lf 417827) (lf 119311441748167) (lf 3424633) (lf 417827))) (node (node (lf 110511187435657) (lf 1482931) (lf 66528037642343) (lf 1335398)) (node (lf 47832447049751) (lf 581699) (lf 16712114419) (lf 13825261646)) (node (lf 10478164982626875817996) (lf 999913480378728590) (lf 3506487) (lf 10478164982626875817996)) (node (lf 1026919682631073954) (lf 66526963769369) (lf 119856431841296) (lf 1026919682631073954))) (node (node (lf 86321394720907) (lf 35737953558569) (lf 132507057873101) (lf 1876014)) (node (lf 118209782145159) (lf 118211393167559) (lf 1693419988130267192) (lf 131956025983066)) (node (lf 1318945) (lf 63228026216531) (lf 3342661) (lf 1318945)) (node (lf 129205167022219) (lf 1558295504352788506) (lf 10201333784) (lf 129205167022219))) (node (node (lf 711647915559436422) (lf 106115288604825) (lf 843823) (lf 131953610063926)) (node (lf 7969822190145161560200) (lf 1663051) (lf 2023647) (lf 16107044966)) (node (lf 53328528744465) (lf 7852433429) (lf 3440993) (lf 53328528744465)) (node (lf 3154436111) (lf 14832853205) (lf 10469818396) (lf 3154436111)))) (node (node (node (lf 2617368583) (lf 133602945179827) (lf 133056209641634) (lf 12215148598)) (node (lf 7748434236364146507923) (lf 12953428125) (lf 134706483716307) (lf 131954281152576)) (node (lf 120407194820747) (lf 15906513101) (lf 3359007) (lf 120407194820747)) (node (lf 1466531) (lf 135804116066455) (lf 3187075) (lf 1466531))) (node (node (lf 1812062219) (lf 2007221) (lf 132506789159081) (lf 16107462768)) (node (lf 87421443301511) (lf 630857) (lf 16712114389) (lf 119861129461846)) (node (lf 121506572230797) (lf 53331750412305) (lf 3440955) (lf 121506572230797)) (node (lf 100066766635142) (lf 119311441666201) (lf 128652524994576) (lf 100066766635142))) (node (node (lf 25840603766799) (lf 35737953542169) (lf 130307900154029) (lf 16241279022)) (node (lf 7896026205551489900678) (lf 5973352521) (lf 136905775554777) (lf 15704342624)) (node (lf 18144022437905) (lf 133605092925651) (lf 3342675) (lf 18144022437905)) (node (lf 11879686315) (lf 122610245066955) (lf 136349643374616) (lf 11879686315))) (node (node (lf 7674638256168252850316) (lf 7084382990303170461848) (lf 7583965233) (lf 117660227125306)) (node (lf 50029859676187) (lf 129207314784459) (lf 3227907) (lf 133056611369066)) (node (lf 88521357631633) (lf 14295916693) (lf 3162467) (lf 88521357631633)) (node (lf 62125695688721) (lf 14832803997) (lf 10940039198) (lf 62125695688721)))) (node (node (node (lf 9597689991) (lf 133602945163411) (lf 1876195) (lf 13825064995)) (node (lf 954862087519248530) (lf 1417373) (lf 1108019665061036210) (lf 835651)) (node (lf 6862900449933387776138) (lf 5436465167) (lf 3522847) (lf 6862900449933387776138)) (node (lf 1417379) (lf 9076798002144061472918) (lf 85771570872336) (lf 1417379))) (node (node (lf 13624254603) (lf 1396146124410372118) (lf 1925227) (lf 12482723886)) (node (lf 118207768879239) (lf 1876169) (lf 16712130775) (lf 128657222615126)) (node (lf 1288047087694594062) (lf 114912858316945) (lf 3408193) (lf 1288047087694594062)) (node (lf 11879653513) (lf 1117012018828214424) (lf 86871619387416) (lf 11879653513))) (node (node (lf 43433863667727) (lf 136901614297269) (lf 925803) (lf 113261912113206)) (node (lf 84628054252200188107210760) (lf 14027399367) (lf 1121531563521933496) (lf 835685)) (node (lf 53328528793617) (lf 981902380739747986) (lf 3490135) (lf 53328528793617)) (node (lf 15906250925) (lf 999920078253801626) (lf 100066027552796) (lf 15906250925))) (node (node (lf 3422724115) (lf 172627285393434) (lf 132506990739632) (lf 12483084346)) (node (lf 50029859659787) (lf 129207314768011) (lf 3449251) (lf 136355683172466)) (node (lf 106113677910161) (lf 16443482325) (lf 3359091) (lf 106113677910161)) (node (lf 132503030833297) (lf 14967070927) (lf 105563719991326) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7de0fb81f90c81 0x7dc2d281f50b55 0x7e6232865083ef 0xcba380c2e7058d) (w 0x1bba381c33305be 0x11bc32a41f983f2 0x145a0fcc1f908c2 0x1c1629e85178b36)) (q (w 0x1c1e36a842f0db9 0xa9a384c59b0a79 0x40409e470b8e0a 0x184434281610e1b) (w 0xcfc197470f8da2 0x151628185448e23 0x147415485010a85 0x1c562c8858e8e27))) (q (q (w 0xedc16347178a82 0x1c6628b858c876f 0x163c38dc5910add 0x1c760b084108b1f) (w 0x1c7e36581010cfd 0x1632390c5170ad9 0x166c29947238b36 0x1c8e39185288a67)) (q (w 0xf6a392c2f907b5 0xc34380472786b6 0xd0c16347298662 0x140c28f472b867e) (w 0x1cb624b84428a07 0xcca397c1f50551 0x2bc38647318592 0x91239ac1610e67)))) (q (q (q (w 0x2dc0a547378142 0x1bbe23386ee8e73 0x58439dc101027d 0x1ca639483328e7b) (w 0x1cfe0b0815d0b61 0xe7a292c5970a49 0x5023a0c2df05ce 0x8823a1c15b014a)) (q (w 0x113423e4745845a 0x1d2622684428e8f 0x1c1615387050281 0x19ca3a5c269035d) (w 0x13723a6c29b0522 0x2ec0a3474f8866 0x3a3a8c5f90c8e 0x15cc2b847538c46))) (q (q (w 0x103c3abc5430eab 0x13fe27f852c8eb3 0x158a296c721081d 0x1d762b6875b8b36) (w 0x19ea29ac5990a69 0x189c007475f8522 0x1d863ac82a68c4f 0x3a30ec61d001d)) (q (w 0x9bc3a5462b8c56 0xfcc17983de8e97 0xece1d983b68ec7 0x1aa21dbc757054d) (w 0x48a3b2c62b00d6 0x14a2091c1250012 0x151415341258b36 0x8f4092853c8a53))))) (q (q (q (q (w 0x1da626382448ecf 0x8f43b5c5010a5d 0x1094276476d8a3a 0x16442ae476f8846) (w 0xe243b9c51b0ee3 0x1dde2cd85588eeb 0x13fc28d47798b1a 0x185e30b800e8ef7)) (q (w 0x19c23bec3f3058d 0x1dfe33286610752 0x14723c0c7770ad9 0x1c242ac45018a02) (w 0x1e0e03581488a3b 0x188c0d74785822a 0x152415c46238d76 0x183c23186008d77))) (q (q (w 0x66c27e85228f0f 0x148e26284f089fb 0x51a3c4c2fb07bd 0x1e36088878b8162) (w 0x127a3c7c4af09c1 0x65c1244791884a 0x14d429547938326 0x127a295c23f04fe)) (q (w 0x16642b24795895e 0x1e663ba81408f2f 0x18023cdc2fb07b5 0x1a1a3cec60b08da) (w 0x5023cfc64108e2 0x185400747138e26 0x131c3c9800e8f43 0x1a9423686bc8f27)))) (q (q (q (w 0x1886310800e8f47 0x1b12118c231013d 0x12723d2c5eb01ee 0x6d23d3c41f084a) (w 0xba421e41b58326 0x137a3d4c48108fe 0x9123d5c421084a 0x120a3d6c0b30436)) (q (w 0x1bd23d7c2e705d6 0x117c32946ef8dde 0x1962377c6ef08ca 0x1b5a37ac6470752) (w 0x111a3d8c64b08d6 0xd223d9c1d903c6 0xaa23dac2bd0582 0x16442c047b783e6))) (q (q (w 0x15fe2cd857e8b03 0x1ee606580c5001d 0x1eee35e84c30de1 0x13ca3dec53d0549) (w 0x12a426847bf8b2e 0x1f061d784d08953 0x13ce27a84f30001 0x52227ac2df05a5)) (q (w 0x5e6277810b02f2 0x134a3e1c0290661 0xcba391c23d0e46 0x175a27ac33309ea) (w 0x19023e2c25104a6 0xb1a3e3c63d04a6 0x9543e047c98682 0x66420f84168f83)))))) (q (q (q (q (q (w 0x1f36036814a8f97 0x1f3e02380490895 0x112a3e8c2f90665 0x11123e9c043008a) (w 0x129c27647d5889a 0x1f6622684ec8faf 0x1b723edc2530bfd 0x105a3eec6650982)) (q (w 0x131420b47df897a 0x1df61f7877c8fc3 0xd741f047e387b6 0x2d41cd435d8236) (w 0x83413f47e58766 0x1fa61ba83608fcf 0x1e822a9c5970aa5 0x44c32287eb80da))) (q (q (w 0x52c0a380410c92 0x1b439c47ed89de 0x7cc2dc473989de 0x1a620fbc1f70caa) (w 0xd6c1f047ef84aa 0x1fce1bc82c68fe3 0x1d0618a8741073a 0x10f23fac2cf0655)) (q (w 0x10f623e84810382 0xb1a3fbc06d0665 0xeb426847f986e6 0x13840e1843a8ff7) (w 0x6e40da443b89ba 0x17062e0800e8ffb 0xae400087bf0a91 0x6760ce800e8a93)))) (q (q (q (w 0xa1a3dfc0610291 0xdec27647ff843a 0x105620f84149003 0xcca1dbc3b70819) (w 0xdfc24e48038092 0x1e3e25e878e900b 0x1382403c2f90655 0x1032404c4dd0386)) (q (w 0x203609e880b8e42 0x1fc41ed80f107c6 0x4f2407c35b07fa 0x166428c4811814e) (w 0x105e26184169027 0xf741ed80490605 0x8ec3bd81408607 0x205e101847e902b))) (q (q (w 0xe2440cc7810821 0x159640985649037 0x134c0f8842d0905 0x1042409c2590552) (w 0x3d409e481d8e42 0x29c1d58774903f 0x7c01a48219022 0xcba00fc07900ee)) (q (w 0x103201ac0490082 0x160a3aec3cb0eba 0x15a62b4848b0ae6 0xbc427d853b0aa9) (w 0x5ec0a545558002 0x208e10e849e8b07 0x157a412c4b5058d 0x11b4328476b8ed6))))) (q (q (q (q (w 0x1dee3bd823a904f 0x11b43224829827a 0x157438d840c9057 0x1c6e1a281f88abb) (w 0xe1c416c7730281 0x207640e813c905f 0x2bc3bac7750279 0x17e408385dc9063)) (q (w 0x20aa419c15b02ca 0x73c3ff48358806 0x20d641a8650906f 0xab241cc44d03f1) (w 0x209c322483b8402 0x20fe0ad85c2907b 0xfa4420c2910bb9 0x6cc13282469087))) (q (q (w 0x153e2a782b88367 0x13c2422c47909b9 0x15cc2af4847897a 0x1d2e3a582ac8abf) (w 0xe72298c5470a61 0xcaa424c3990052 0xab2012c32f004a 0x80c241884b8386)) (q (w 0x169403485f8909b 0xcac01282d2909f 0x100c169832c90a3 0x215622982c690a7) (w 0x161a42bc0af0279 0xae4255854d0ad6 0x170c103874a90b3 0x57c0ad86410b4a)))) (q (q (q (w 0x193c30a814f02c2 0x15bc3b883868e97 0x2176047824490b7 0x17e242fc4af09d9) (w 0x1ee405a883f907e 0x1282430c615001e 0xf32431c4b3042e 0x153415c48658202)) (q (w 0x219e14184a08a9b 0x213e0b08173109d 0x52c0828065001d 0x17742d281070f72) (w 0x5ac0b987510bf2 0xe0430a814f02c2 0x11f421a81ae8f73 0xc3c18a822f0f66))) (q (q (w 0x1854257885f0942 0x7e432782c71072 0x3dc420863e90d3 0xcf441548418202) (w 0x20e4434886b887a 0x7e432782c70ca2 0x190410385a490d3 0xf82436c16102be)) (q (w 0xfbc42f486f823a 0x1c242b148718c92 0x3e40b583cd054a 0xa6431f82ef0c82) (w 0x6bc125828f0f66 0x192c40484e10bba 0xf8c1bc83f7045e 0x20e4327861510be))))))) (q (q (q (q (q (q (w 0xf3643484b10942 0x8ea258c2990c81 0xf344384563815e 0x13b21e6c8691072) (w 0xc02384c64907de 0x21c622284430096 0x18fa439c7170549 0x14e4433884104fa)) (q (w 0x57c20885710ae6 0xd1422385a50392 0x7e421e8335064a 0x19242fc864b0dea) (w 0x82c41e83ff080e 0xf34278864f0942 0xbbc22141c99072 0x21a425a81c884fb))) (q (q (w 0x21b40d187a88393 0x7221e6c64f0e96 0x7420e4c4f1106a 0x128c02581d90506) (w 0xcca41ac4450886 0x14c31f82870882 0x50438682c901e2 0x2bc1e68389103a)) (q (w 0x20f6216847e8883 0x5cc15484d303e2 0x170a433c6410f8e 0xab4269817d04aa) (w 0x205c101842d0386 0xa6414a85f9035e 0x147c2ac88670882 0x151c2cd85430b26)))) (q (q (q (w 0x15c42ba856d0ae6 0x20d41f1849b0816 0x20ac1a285a509da 0x18540fc843d066a) (w 0x13bc32888390c9e 0x196432384c50c7a 0x130c25e864b0dea 0x70e41c87090392)) (q (w 0x70c163886b03f1 0x12f432888390c9e 0xbd441241c38392 0x110632784630c8a) (w 0x195421e830d1049 0x70c24984430882 0x72425e88390c9e 0x91401382428387))) (q (q (w 0x22604482308393 0x89a118c1990829 0x64c0db4227832e 0x105621284ba836f) (w 0x742112c1970449 0x6540e941d1832a 0x88e0cb822283a7 0x1172110c1970441)) (q (w 0xffc3b144418846 0x126e0cb874488bb 0x7da25dc3fd0fe1 0x1ac3f541f78546) (w 0x15660cc87de8a3f 0x105a2b8c1990fc1 0x106c21844178332 0x12ae20e84aa8863))))) (q (q (q (q (w 0x12b2178c2b105e1 0x63c10944ad883a 0x8460c782108427 0xb321a9c2b306a5) (w 0x64420942af855e 0xb361ff879a8323 0x1c920d9c0bd0365 0xac42aa441387fe)) (q (w 0x13e627c80008563 0x227dc4fb0001 0x14840cd400189ee 0xae62a582b88337) (w 0x142a27bc5990a25 0x15cc286450b8b22 0x144e2b985148a1b 0x15da287c5470a1d))) (q (q (w 0x162c00045158b2e 0xae62be82b88003 0x153227cc56b09f1 0x14ec27d45218ad6) (w 0x64e0c9800e89f7 0x3a0d0c1a1001d 0x65400741998332 0x65e0cb800e832b)) (q (w 0x3a0cfc19f001d 0x18bc007453b8bee 0x152e31b800e8a8f 0x3a2a6c5db001d) (w 0x18cc00745558c76 0x3e2d1800e8ad7 0x6ba003c007035d 0x340d7400b8016)))) (q (q (q (w 0x106415a8190801b 0x6be0ad88208323 0x126a15ac2c90655 0x1c0cb42418482) (w 0x1ff412444198016 0x13e627c85268ae7 0x149e2688779070d 0x134a2bbc2f310a1)) (q (w 0x3dc42b457d8e2a 0x164622c843c8b17 0x12922cbc3731009 0x17e22ccc49f06ea) (w 0x114182459b827e 0x11022d1c3310656 0x2ac27d444183c6 0xd7a055c141015a))) (q (q (w 0x1c5c26940ad812a 0x7c421685db8552 0x1e822fbc48108fa 0x1856005800d000e) (w 0x18be105834b0941 0x18ce06380cf0f41 0x149a31bc5450549 0xb4c19845278152)) (q (w 0xc1431dc0450006 0x2a41c3470990a2 0x1c9610587368e2f 0x21c2293c2550a4d) (w 0x18dc2b04737889a 0x1d8e032814a8e8b 0xf7404580490f41 0x1e6e1ce884907b6)))))) (q (q (q (q (q (w 0xf6401a80250f41 0x1c5429e88128fbf 0x1e823f0c51b0a2e 0x212a3f2c7e5017e) (w 0x44c3d047eb8382 0x11042764113822e 0x13b23f8c4b70883 0x8dc20a47fd896e)) (q (w 0x15a62b483c6882b 0x190220ac41509d9 0xc3c22148058536 0x185632786149043) (w 0x1f62412c16b076d 0x20ae24b843d062a 0xb1a41ac7810705 0x17721fbc3f707f2))) (q (q (w 0x5540b083f9900a 0xab41378614900b 0x7742404849852a 0x20061bc88009097) (w 0x170a434c1710549 0x1d2c2fc47b98f72 0x5c40b283f88e97 0x1ee60b887b887f3)) (q (w 0x21ae13782690c29 0x21b617182df08f9 0xba624082e908fd 0x12aa43ac2a90c81) (w 0x1272115c4d30456 0x12ae26184b506ae 0x2122115c22b0999 0x5a432085a5040e)))) (q (q (q (w 0xfe42e1814f02d6 0x2126149861487f3 0x114032808f0f41 0x5241ee83df028e) (w 0xa54100861490ef 0x169443cc299055a 0x53c0b581690c82 0x113c17b844290f7)) (q (w 0x190443585c290fb 0x21ae0b5816510f6 0x218406580bf107d 0x80c0fe8848907f) (w 0x131c3e38183055a 0x130c3cd41838496 0x10323cdc3fd06b6 0x742424c2a50eae))) (q (q (w 0x21861ee828503b2 0x1df443687e50735 0x1f961fe864f10c2 0x1f941aa83d30829) (w 0x110c22282f705fe 0x91217bc44d0f96 0x113413e42ff84ca 0x105642d840c84fb)) (q (w 0x1cb6226872d0fb1 0xa1c3f2c22f0449 0x2186436839890b7 0x1d1a43dc52d0279) (w 0x218443fc2e705d6 0x2d43d04861889a 0x24c1b040b5817e 0x87412140bf87be))))) (q (q (q (q (w 0x21c04f4881898a 0x1852043c0ed01de 0xfc41634883851e 0x81c15643f187ea) (w 0x19042d285c304e6 0x53c0b5816902ca 0x1840b785a487eb 0x1d440a4883f0b86)) (q (w 0x53c32385f9028e 0x42c0bb88768ea3 0x8b411348778802 0x12c2123c249048e) (w 0x1f62258c86b02d6 0x113c221486b86ea 0xed41d882c6910b 0xeec1dc82c68763))) (q (q (w 0xde418a8700876b 0x2fe05f83da8e03 0x221e0ad80a71035 0x1d1a444c25f09c1) (w 0xa7c30a488b885a 0xa7c2ee488d853a 0x12cc444488f87d2 0x1df442f4889897a)) (q (w 0x224e3ab84109123 0x225618c831107b5 0xec444a83f310bd 0xb1a44ac35b07fa) (w 0x99c2704897862a 0x12cc10c84a09133 0x226e14883fa8433 0x8cc441489d90be)))) (q (q (q (w 0x1274056849e9107 0xad617782b4815b 0x227e03481770291 0x1d6c1c182b5078d) (w 0x119c32842b58eee 0x20fc0a548a18ca6 0x1d442d2883300d2 0x53c0ad816f0bf2)) (q (w 0x42c03481488ea3 0x5bc2fc85dd0b4a 0x20ce0a7815b02ca 0x1d4241fc3710825) (w 0x147c2cd47518702 0xbcc05f48a380a6 0x1d1c38087d8817f 0x193c23381f90ca6))) (q (q (w 0x13c426b84d90ca2 0x136617a82c689af 0xac42a882b7055d 0x6c01c808109f6) (w 0xe1c1c183c70796 0x3c4089859a8037 0x14c1c1834b07c2 0xcac19780250592)) (q (w 0x2060ed81d08073 0x19e03380630f41 0x44e35d855305e1 0x12b2157c7cb0885) (w 0xade24584910452 0x21d2178c4b7058d 0xada2a8c24b04e6 0x14842c285790322)))))))) (q (q (q (q (q (q (q (w 0xdd420942b78572 0xeac38b455386fe 0x16163f882c68af3 0xb1a05fc2c1017d) (w 0x194a2cdc77d0ffa 0x3cc055465388ce 0xa3430a40ab827e 0x10d417e81d903a2)) (q (w 0x11343a38443088a 0x1564413864503f2 0x9f41e340f38c9e 0x9f6207856d0eb6) (w 0x3bc15681bf0065 0x170c04e873904e6 0x57c0b785dd0bf2 0x156413e814f07ea))) (q (q (w 0x9f204ec5a50c9e 0xb1c04e864102e6 0xd1419e83410b4a 0x1914079833503f2) (w 0xd3c3278559104e 0x194432984bf0c8e 0x3ce1f883de813b 0x191417c88390885)) (q (w 0x193c2ac81bf904e 0x135c278809d0c92 0x147a04ec64b0cae 0x274329427d8162) (w 0xd3c00d409d8ca2 0xfd6021832e8037 0xaba26bc2fd0896 0xde441f42af85de)))) (q (q (q (w 0x154c3be87d88e2f 0x134c23a82a88aa7 0x1ce617a888488eb 0x940e8835d0f41) (w 0x110c22581db09ae 0x24c3ef435d85f2 0x135e17c841307be 0x24c1c188a30e61)) (q (w 0x104c1ef834b01e2 0x163c206438385f2 0xa6414a86148b1f 0xfea3efc84d0e63) (w 0x60c21e87f1857a 0x9542e1844d0fb2 0x193c26684d3094e 0x222c263863d0cb2))) (q (q (w 0x19020c1c56f0e2a 0x10340a787b90fbe 0x1ce4325835d0306 0x7420c1c64f082e) (w 0x219c0ec82fd0516 0x1c5422684450886 0x16942ba856f0a8a 0x60c19a83450816)) (q (w 0x27432c81f9098e 0x13c432784170c96 0x21e20c1c8270c8a 0x9bc398435d830a) (w 0xc8c21e435d86ba 0xa2c3e34323859e 0x109c10684cf0c7e 0x131c31e8569091e))))) (q (q (q (q (w 0x159c38a85810ca2 0x7422b4c649078e 0x1f5c0ec83731136 0xc8c1cd834b0ad2) (w 0x110c17782fd016a 0xe8c22682f7088a 0x7e439c83af0b86 0x195c04e86590306)) (q (w 0x13c432784170c96 0x194432988270c8a 0x60e244823a816b 0xad217bc0af0281) (w 0xcd444542b5869e 0x15b42c6840b099a 0x6c213848a8647 0xb1c2a98649069e))) (q (q (w 0x10b43a3833d0682 0x193c2b78715099a 0x10fc32286130c86 0xc8c2bf875b0eee) (w 0x1fb43a5439b8cae 0xb241c480a10f66 0x191432482f90656 0xcd415a8427829e)) (q (w 0x1ddc1cd840d0816 0x195c41386450646 0xabe15783c6856b 0xe2191c75b069e) (w 0xbe43be8341084e 0x140c3bb83230c92 0x191432785750ada 0x177201cc44d0cae)))) (q (q (q (w 0x7040ee888d07f2 0x102c19a87470902 0x11343ec8039081a 0x209c0fc82b5094e) (w 0x1bd432384f10cb2 0x2284325809d016a 0x27618787f28073 0xbec2fc8751101d)) (q (w 0x30431980cd0b86 0x2d605088270c8a 0x1c4215ac2fd065d 0x2c42e1439b85ea) (w 0x1f221fcc16f0a3e 0xd043fa440b867a 0xaec17a8850884f 0x21fc40082c68917))) (q (q (w 0xdcc0e14569889a 0x8c42cb457f8fb2 0x2114163885f0afe 0x1374219864f067a) (w 0x1240a4457f895e 0x4142ee46338666 0xaac11a80ee8c7f 0x134c12582550b86)) (q (w 0x10b417582ed0c2a 0xba423e820303fa 0x16941fc814681df 0xba41e682070bf2) (w 0x8d64278641029e 0x169428f81690c7d 0xf3411a82070bf2 0x8d6427864105d2)))))) (q (q (q (q (q (w 0x13b4221830f0ff1 0x70c41c84950932 0x3bc3e343cd8c9e 0x10342b7871509a6) (w 0xcc423e8235085a 0x11341e6886d0682 0x130c37a84c50c7a 0x7e432984bd0cb2)) (q (w 0x13c432888270c8a 0x6a01cc64b0072 0x10342b687770eb6 0xc1c07f81128037) (w 0x6a077c3c70796 0x21041e5411388c2 0x118415b42358eb6 0xce407785670b02))) (q (q (w 0xe9411a856d081e 0x193421f8113074e 0xd3c41386130c86 0x44a077c4cb0caa) (w 0x1bbc21f80ef0dea 0x209c30986430caa 0xc8c2b640ef8c8e 0x1d6c1574113881a)) (q (w 0x1ce417884e0846b 0x10cc0f887cb0aa2 0x103c19a87470902 0x193c11a853d0ada) (w 0x1bd422688270c8a 0x44c1d183ab0b86 0x191c32b834f089a 0x8d629085868227)))) (q (q (q (w 0x195c07781131141 0x101c2fc840309de 0x209c32283ff0c92 0x87c1af81c281df) (w 0x1384122887f1002 0x18f42e180a104ce 0x210442b8811027a 0x11343248647095e)) (q (w 0x1f6444683fa8227 0x10b421b84cd094e 0xaec15e83410e8e 0x1cb441587f8843f) (w 0xd2c1e482ef0886 0x196410f81c31082 0x140c3ad87150226 0x10342ba856d0ade))) (q (q (w 0x192420385f90c9e 0x192c07781f9089a 0x209c322840307fe 0x154210fc03909de) (w 0x138428b81f10a7a 0x12bc08985c30902 0xe8c37a83ab0afe 0xffc277844d043e)) (q (w 0x101c2fc84030c8e 0xe407788270c8a 0x201445081f90c96 0x191401c84070bf2) (w 0x104201cc64b104e 0x1ddc1c140ef8752 0x10442ba856d0a06 0xf8c26b83350c96))))) (q (q (q (q (w 0x209c32283ff0072 0x87e20184f08227 0x110c22282fd03a1 0xabe226888f1086) (w 0x19443e581f90ca6 0x191401c864b0c92 0x129c24742b7904e 0xc1e1ff84f085e3)) (q (w 0x6fe3e581bf056d 0x194a15bc317058d 0x1d1a0dfc651037e 0x22340e184370682) (w 0xf8c15787d9092e 0x19240fc83e90bba 0x19143258039037e 0x1f020e1c8a1104e))) (q (q (w 0x17e431e813d0e32 0xe8406580a1016a 0x129c04882cf0f42 0x12ac24e84a5077e) (w 0x3c41d985c30462 0xf74209865905e6 0xe8c44a83db059a 0x193c261879b06b6)) (q (w 0x6fc01c83e30c96 0x209c32281c307fe 0x191c0898652816b 0x44e32881c3016a) (w 0x9cc44181e30541 0x13842e1888d04da 0x12f4257885f1012 0x191c1d186f50756)))) (q (q (q (w 0x192c0df80b50226 0x51a05ac03907c6 0x13c4085817904fa 0x5cc0af86410bf2) (w 0xffc41985c3029e 0x44e1a783868217 0x17e40b0835d0c81 0xffc41985c310ee)) (q (w 0x12c42ee88270c8a 0xe41f180b50386 0x42c2d240398c96 0x70c25885dd0072) (w 0x2d432588270c8a 0x2d606181468073 0x42e1ad82cf0731 0x13c20bcc0a51029))) (q (q (w 0x1a40a541bf8982 0x9ce07c83ca8387 0x64a13ec4c109c5 0xe7a157c027011e) (w 0xa442ef42cd85a2 0x41430b42d187d2 0xce60b586648647 0x1ca21aec2590ce1)) (q (w 0x41c191438386e2 0xe960b486648647 0x21221d3c1cf050d 0x20921d9c3af04b2) (w 0x95c15243bf87d2 0x34005861684af 0x11ac31e43c78cd2 0x1c1e343c98cda))))))) (q (q (q (q (q (q (w 0x197c238863c878f 0x12721fcc3ff079b 0x18f21bdc37b06e2 0xd7a21bc66b08de) (w 0x15b438e448f86e2 0xf7c04983da892b 0x135e05387988963 0x154611884a30991)) (q (w 0xf1a115c2350455 0x9bc15642358cd2 0x176a2bfc201078f 0x7a217c1f5085e) (w 0x7e03c81c505da 0x1e6014839701a9 0x8d20e2c17f0559 0x4fa1cbc26904de))) (q (q (w 0x5a42ec458781ee 0x17763be83dc8b4b 0xaa2309c3410655 0x32c315463d8ece) (w 0x191604681968c7f 0xf841ef8373112d 0x18f2327c2df0c9b 0x1ac319463d84a2)) (q (w 0x1b3c1a285ae8c67 0x194e0fa81f30ca3 0x110a2b9c5730ed1 0x1702040c44b0102) (w 0xcba32ac5cb018a 0x522327c3330c9e 0x89c1224659822e 0x91c0da81a50372)))) (q (q (q (w 0x6d63d586ea834b 0x1ca2113c1f50c79 0xf7a123c371071e 0xe3e437836106e6) (w 0x1bd6001800901a9 0x1b52388c37306c1 0xb8c16947198362 0x1cb6219847c8e53)) (q (w 0x8bc22482830441 0x8be22984ed061e 0x13b41e982830891 0xf5e1eb84f08893) (w 0x126c1eb82830895 0xec417580ad09be 0x127404a822f058e 0x12f41bd84af093e))) (q (q (w 0x884224889c87af 0xdec1eb81ad0846 0x127c24e8095045e 0x1062117c4af097a) (w 0x126c1168421051e 0x8bc270880909ba 0x12bc24f849d012a 0xc44225422d897a)) (q (w 0x17c2d0422f888a 0x15c2d6405980b2 0x199202cc0590c02 0x2bc1c343d78e32) (w 0x17fc0af85aa8893 0x2bc40a474b8d1a 0x1d9e20387cc8ea3 0xd8e1ea837306c5))))) (q (q (q (q (w 0x1824003800b0a75 0x1872304c609001a 0x1a44003800b001a 0x163e2c784d08ed3) (w 0xd7a3b1c17b0ec5 0x78c276479986e6 0x108c1fd84ec8f37 0x1e8621282c3058a)) (q (w 0x11fa22ac4550889 0x157408947b9889a 0x1f1e13882ac8abb 0x11fa3e4c46b0071) (w 0x81430447cd837a 0xbc07347d783fe 0x1f7e11b87d881cf 0x182a3f6c4710c01))) (q (q (w 0x6f424147f588ce 0x11bc2fc47f9886a 0x1fd430647fd8c16 0x110c02581d08feb) (w 0x203e2268805888a 0x209625c823309c9 0x123a415c345030d 0x119430743b18762)) (q (w 0x149e1d685269067 0x17122fcc8330bf1 0x173a419c671075a 0x1b7241fc3a9075a) (w 0x20fe41f85d70756 0x1b0c35c83af0b95 0x1e4c3a94841907e 0x16840b986068f27)))) (q (q (q (w 0xfc028473f8e7e 0x7ec10082349087 0x2c405b861683f7 0xaec16083bc8403) (w 0x212637a8305108b 0x15c22acc41f0ab1 0x107c20b4571883e 0x24e0498362882f)) (q (w 0xe5a1b1c471104d 0x1cfc3a5426184c2 0x15fe0c2857e872f 0x80239fc4bd0f29) (w 0x130443142018172 0x1e56203889e8e97 0x1062213c403084d 0xd043964419801a))) (q (q (w 0x1d8e05b87628e5b 0x18ca085c4030215 0xeac4434633880e 0x15ce2638572904f) (w 0x193a2bbc2bb0aed 0x1406b464f87fe 0xffc40340d381a6 0x42e261810a81af)) (q (w 0x15da123c38d048d 0x5c41d9438d87fe 0x5fc0c280d28767 0x11fc18b83468aef) (w 0x101c27843178906 0x213617c864e900f 0x213e210842308fd 0x178a431c4af09bd)))))) (q (q (q (q (q (w 0x2e40a3486782ca 0x2c006855490df 0x13d2375c6eb000e 0x193a43ac00305fa) (w 0x44c35c487785f6 0x220e36d88798d8a 0x1c005800d0331 0x85420c4885883e)) (q (w 0x222e0538112910f 0xf82419c8330cc1 0x1314250488d87fe 0x22040138244911f) (w 0xb843f94027843a 0x120a3f9c39d0742 0x130c10f482b9056 0xeb405487229103))) (q (q (w 0x83411d472384aa 0xe040658654912b 0x30c06485c08cab 0x2c003856a8187) (w 0x65244bc6e3001a 0x1a9a44dc00d000e 0x188244ec3fd0806 0x1ab4006800b000e)) (q (w 0x11bc23586ec913f 0x228e07a85e89143 0x225a452c13f0e76 0x6543ea88a788d6) (w 0x2c00388a98c2a 0x1852455c885001a 0x22be44b88ad88d6 0xa6426581b51155)))) (q (q (q (w 0x221445441b5852a 0x1cc2454c2950532 0x1c398c6e108de 0x392458c299052a) (w 0xcc1de863301b2 0x11f410382ab068e 0x213c169809f09ca 0xb0c16284210846)) (q (w 0x22a400582bf084a 0x6d426084bf0536 0x6d64588299052a 0xa640da87310019) (w 0x6dc0e341b5852a 0x25a018c0050062 0x5fc2bb83030246 0xdf41b88031068a))) (q (q (w 0x13943d783b5058e 0x88c273845909d6 0x12fc260847f0906 0xa6c14584ef097a) (w 0x1f1c3dc81a7052a 0xc60da8203086a 0x137c04bc4e7102d 0xc60da84350062)) (q (w 0xc5a091c4bd10c5 0x61c04b84e50776 0x6d410184350f8e 0xed427241b78536) (w 0x120c19e847f09ce 0x69c14d8187036e 0x6d421a82030f8e 0x53403c8332830f))))) (q (q (q (q (w 0x101c0ce812700da 0xc03584f480f3 0x53203cc40700f2 0xc1402483271092) (w 0x14aa03cc40700f2 0x174c10681b10152 0x1bdc37686bf0cda 0x11ac340412788d6)) (q (w 0xf740788039024e 0x12fc1de837100f2 0x13ac26f84e5037e 0xcf41a0847f09ce) (w 0xa6c14584070906 0x5f409180310f72 0x80c21a87c7030e 0x1ebc18b4031836a))) (q (q (w 0x80c018809709ca 0x25a018c1b5086a 0x6ba03cc1b5086a 0x20ac35f86b10596) (w 0x1e426f84bf0dda 0x1a042f885d301ea 0x1ee414d828b0dae 0xc40bf87fd030a)) (q (w 0x6d410184350f8e 0x119c23486ae80f3 0x3d608088a2812f 0x25a093c4670cfd) (w 0x5fc0c2829b1056 0x80c21a87c70062 0x151a018c079036a 0x11bc370407988de)))) (q (q (q (w 0x9ac03c8007012f 0x2a0c3c03104e2 0x9ac1388187012e 0x25c00641878062) (w 0xc41358271030e 0xc4138826b0c2a 0x2942e540978532 0xfa43134187815e)) (q (w 0x18aa0dac54d0c56 0x6de005800d000e 0x71e0b481650b39 0x88e07c81010bb1) (w 0x1982135c0f70bc1 0x61e0c385c5014e 0x55e0ab815b0b61 0x6da138c00b001d))) (q (q (w 0x1c2a341b78da6 0xafe370800b001a 0xb2e33881b10de5 0x8f2181c3450905) (w 0x73422a4317815e 0x14f40fa82a6839b 0xf7628b86d9068f 0x115612881590549)) (q (w 0x14ae36b845f0db1 0x15de36c84650c95 0x101c2e5c4710d51 0x1c4a330c6070c2b) (w 0x1372376c1f300ae 0x1ac2389c4250842 0x223a358c47108d6 0x15c09f4731843a))))))))) (q (q (q (q (q (q (q (q (w 0x96443447c78202 0x4260848794902f 0x2a3c5c1050f15 0xbe42584795851e) (w 0x212608387be9057 0xcba012c2f90049 0xbd4223486385f6 0xd7a447c44f10d3)) (q (w 0x15222ccc4a50b32 0xba43be42d785ae 0x12b61b484ac85d3 0x204a451c4670d79) (w 0x5f41e348a9866a 0xc0e21683029163 0x12043d78319058d 0x22ce25b840a8f5f))) (q (q (w 0x64424684ad0921 0x66c27e85150b12 0x66e23786bc8323 0x1134240448d8c8e) (w 0x12b60c386028923 0x193a27ec3790f5d 0x145622587d3008e 0x77e0eb81df088d)) (q (w 0x162610281ff0c45 0x14cc386872504fd 0x404153853d0a2e 0x1c961f187d88c8f) (w 0x1b3a27cc4f90425 0x1ebe27786b3060e 0x1c00581930491 0x1f4e2778887001a)))) (q (q (q (w 0x103c1d483370d69 0x4943de48b5881a 0x42888102916f 0x63c04184f88003) (w 0x138c21a81f88107 0x1dec42b410389de 0x15c382418f815e 0x115e22b844689f3)) (q (w 0x159c270858105e1 0xd3c3ae83cb0746 0x13e2178c4ef01ee 0xffc2e543cb83e6) (w 0x117e22f86ce89f3 0x17cc1d4880b0b15 0xbc437d45118dfa 0x11bc35742f18be6))) (q (q (w 0x1b82382c4710acf 0x2032356c6ad08da 0xffc36846e181ee 0x1dee20688b50752) (w 0x137c1bc82eb0779 0x814241437989c2 0x1eba1dec345086a 0x171226fc47108ca)) (q (w 0x171a1aec7c506ba 0x16fa3d7c7c50fde 0x1f161c081870152 0x140c15481eb0281) (w 0x1fbe20685750a8a 0x722406c1eb0551 0x137c01c41c989de 0x226e005889a916b))))) (q (q (q (q (w 0x1382081c2750205 0x9b627784b904da 0x894044808d01d5 0x9d4404878f096e) (w 0x89613684ef005a 0x2b245cc4ef0e25 0x89420c48bb895e 0xef445a422584da)) (q (w 0xa3c1468419116b 0xbc2364c3ff0d92 0x22e411242f188ca 0xed42298868844b) (w 0x100c25780ad0462 0x13bc3d583b907fe 0x22f60fa86fa90d3 0xfa445fc4650be5))) (q (q (w 0x10641de886905e2 0xa0c11280e30f56 0x624364828f051a 0x82c0a784ef0522) (w 0x101c3fe84070072 0x162c1f4880a85e3 0x1a2c14885e30d93 0x202e0a785ff0cba)) (q (w 0x146c27f8719047d 0x2bc14885eb0b16 0xbc430386c50cca 0xe41ff814f0416) (w 0x202444242f1880e 0x1c6627784af0e7e 0x2306006800b0241 0xffc46083bd03f1)))) (q (q (q (w 0xa3c45c826d080e 0x136626c84429187 0x2406c809f01d5 0x10e426c81d30006) (w 0x138c25b84e70f96 0x226c01682751012 0xa3c38c88c3050e 0x9b4203840309de)) (q (w 0x226a075c3a31172 0x22e446182870206 0xeda0e9c28d051e 0x74c0c4427583ea) (w 0x74e20382f10522 0xef428b83470d9d 0xffc07888c110ae 0x22d444d4347880e))) (q (q (w 0xffc3318347050e 0x22f415343478072 0x145c3b8853d0226 0x139e05788570a36) (w 0x139c33782d104e9 0x3c446083bd10d2 0xa3c20383ff050e 0x9d627787ab051a)) (q (w 0x7d428182f70cdd 0x14c20683b70aea 0xbd442f885307c6 0x8c4002833f08a6) (w 0x1cfc250848f076a 0xeec1ff8403095e 0xb461de84ef0f56 0xedc27381f50cdd)))))) (q (q (q (q (q (w 0xb4445f83e901ee 0xd1c13a889b077a 0x1eac146828f0072 0x53c40587fd09de) (w 0x38e071840707fe 0x6dc2c583bd07b9 0x1a3436286650bd6 0xa340e980e30c0e)) (q (w 0x3ac01c83ff051e 0xbc414884070312 0x215426c40e3829e 0xef421c86ef0f96) (w 0x12dc13e821d0f56 0x74e277826709c2 0x1eac0e9828f110d 0xed20e9c4ef04ce))) (q (q (w 0x1f2c37784d908a6 0x8743d58887077a 0x99c0e983b90776 0xa440c4828f09de) (w 0x64a0e9c0e3080e 0x9b413e81bb0f2a 0x91412181c901c2 0x99c3d587ad03a6)) (q (w 0x6da070c4ef01c6 0x1232071c28f051a 0x1232070c40301c2 0x22dc11d41bb8806) (w 0x198c3458253015e 0x74e0a786050da2 0x17d20fac3250bed 0x14f42c582a904a6)))) (q (q (q (w 0x8fc29781250a02 0x7be05781eb03de 0x7bc3a882530de5 0x19aa0f7c20b08de) (w 0x7be0f7823f88de 0x178c32e83a90d91 0x183a0f7c1ef0d32 0x1cbc26981f10606)) (q (w 0x15bc2a287150552 0x94c1f4840d0aea 0x17ec30885d90752 0xa440c481ef0bfe) (w 0xe41ff814f03a6 0x74e10580e1080e 0x11ac26f844d0d99 0x9d60f9852883df))) (q (q (w 0x9f637e844d0df1 0xb462dc844d0b6d 0x11ac307844d0c19 0x11bc36542f188ca) (w 0x111a19fc3ff0607 0xcfc01c434785fa 0xee61f4801a876f 0x1bdc2f886a10c62)) (q (w 0x18d435183b88777 0xeec22685f30df6 0x65a13ec27d0752 0x111c44282fd0366) (w 0x1bcc1d483bb088a 0x11ac13e828f0506 0xc6c277846508de 0xedc10a821b043a))))) (q (q (q (q (w 0x74c1488039029e 0xd142fb41b381c2 0xea410ac25303a7 0x198c34581ef0d9e) (w 0xa0e23283ff0da2 0x2bc12983e90fdd 0xee61d4866d0be2 0x17cc33783e90a21)) (q (w 0x119417883b9089a 0x8540fc43b988d6 0x1bcc1d483b90cd6 0x856203803908de) (w 0xe423782830d26 0xc5c0d886ca8507 0x198c3458253116e 0x6221dcc6050da2))) (q (q (w 0x101c0a782910506 0x9743e9428381c2 0x73c1a343dd84ca 0x10e623786f2868f) (w 0x28417f44538072 0x129409e8237110a 0x15d41a585030942 0xfa407b840d0eba)) (q (w 0x20e411bc4ef0be2 0x11bc23582f104fa 0xe4203831b08ca 0xf7412242ff851e) (w 0xfa437043dd89de 0xbfe1d482fe894b 0xd1424081ff046d 0x11bc18d86ef0776)))) (q (q (q (w 0x153211bc03908d6 0x17b41ee80bd0166 0xf743d386e689b3 0x1d74050834b069e) (w 0x13641f480f7094a 0x13bc11b8347051e 0x1f5c24842378752 0x11ac307860d068a)) (q (w 0xbfc11b828d08ca 0xe4203814f08a6 0xa0c1db82910312 0x38607084070366) (w 0x12420d9c27b0ebd 0x1b640db8345040a 0xa343d88465051e 0xe407081b30312))) (q (q (w 0xa440c440e1880e 0x124414685888313 0x11ac36086bf068a 0x3840c481b388ca) (w 0x38620184070072 0x11120c4c4030365 0x1c12102c8851136 0x1aca070c03901c2)) (q (w 0x11c43588465089a 0x1c1401c42378072 0x11c423286b28507 0x16ec12985a685ff) (w 0x136617f803888a7 0xa9c15281f308a5 0x139e28b87bc88a7 0x15aa288c1930485))))))) (q (q (q (q (q (q (w 0xa1a294c54708ce 0x153a2c4c89b1182 0x12421f5c3ed07d6 0x2bc1e541df83be) (w 0x153e237860a87db 0x14f414081e7054d 0x79e28c85170a6a 0xcfc33581010e66)) (q (w 0x123401c846f0cfe 0xe40a784070a9e 0xfb42d6458b81c2 0x11c433a46318cbe) (w 0xe42c587048c6b 0x19b608081e68b17 0x4fa350c3350bed 0x1a4a351c1e703d6))) (q (q (w 0x1b9e01c86e188de 0x11bc33f458b8b16 0x1c6607086fb8072 0x191a09fc1e7027d) (w 0x13bc19f81010d46 0x162c133814f0072 0x1a8e01c87050e32 0x1792397c4070a9d)) (q (w 0x1c123afc6a701f2 0xe435187958e5e 0x1e9e23786d48d47 0xc9424047d38072) (w 0x191e27786468faf 0xea42fb83350e39 0x1f1c2dd82d10b72 0x14f42a185170eaa)))) (q (q (q (w 0x1194323824b0552 0x1252323c03908d6 0xea42408517066a 0x7dc2dd82d10e76) (w 0x191c0f881f303d6 0x1c642c5814f067e 0x11ac232848d0d46 0x7b414041f78072)) (q (w 0x79c29e873d0a66 0xe419f8101054e 0x7bc329848083db 0xb460f883ff09be) (w 0x7b40f588a50cda 0x1c640a781f70302 0xa0c3e9803907fe 0x17cc24885f083ef))) (q (q (w 0x107420d84cc867f 0x7dc3978038883b 0x16b40f983be892b 0x10040bd85e50d4e) (w 0x1ad430083a902ea 0x123401c849508e2 0x7dc33081f70d46 0x18d20fbc6e70072)) (q (w 0x79c39e44958806 0x164238889d0202 0x53c24a84050806 0x172c0fb80e10072) (w 0x1660fb84030072 0x14e415381e50501 0xc2c16b41e58a86 0x103c206836b00f6))))) (q (q (q (q (w 0x1d54096812f0e1a 0xfa40f285130a02 0x1aac44e875f0bca 0x17c02d869b0c3e) (w 0x16e1fe840300ba 0x229202ec4711139 0x4041fe805b03ce 0xe40a7863500ba)) (q (w 0x6040fb840301c2 0x100c01c85cb00b2 0x101401c87ed03ee 0x100c3cf81f70806) (w 0x27c074405983ee 0xbb401980050042 0x138c27084b7010e 0x16277810304da))) (q (q (w 0xe40b083ed086d 0xce23785b48043 0x860dd80390042 0x840b086310d49) (w 0xfa42f740218072 0x141d1840d00b7 0x99c0b0803908de 0xe413a8575076e)) (q (w 0x1c2c055400582c2 0xea438e833b07d6 0x1a742f486d10ef6 0x7cc0b086c70c4a) (w 0x81202ec03900ae 0x1f7c19f87470382 0xf8c19a828f089a 0x17c41d4840d0e3a)))) (q (q (q (w 0x5842f685f50be6 0x1bca02fc46b08ca 0x17c1f4840d0752 0x58413a857508de) (w 0x9d42ba83ff00ba 0x161a02ec1610072 0x17435b85e70e16 0xe40f98057000a)) (q (w 0xe401983ff02c2 0x1762b38038800b 0x1641488021000a 0x12440ff8204800b) (w 0x8940754021889a 0xa342c4405f8746 0x1b24147805e810f 0x58401c846f0bde))) (q (q (w 0x10dc0028291076e 0x124202fc0390336 0x8541dc409f868a 0xffc0b080390276) (w 0xe402f82910366 0x17e01c8705000a 0x87401381990b31 0x28443d402789de)) (q (w 0xef444380868157 0xffc09d81f9051e 0xa4427782670f56 0x6a043c00500be) (w 0x1bc4316869f0752 0xa3446040e18de6 0xb438d807481d3 0xf4031828f01d2)))))) (q (q (q (q (q (w 0xf609d83ff0242 0x86c059828f07b9 0xa441ff87a1007a 0xf602c800500be) (w 0x3b4072837d0111 0xae01580bd0392 0x9c0da80e10c4d 0x8c2013c4ef0f5a)) (q (w 0x13bc10e8599106e 0x1b341d483ba8113 0x9f40f740e18df2 0x9c04480e1068e) (w 0x1194237846b0312 0xac27787ad07fe 0x9e14881610072 0xa3c015c4190b11))) (q (q (w 0x1e84013826504ba 0xffc0438291007a 0x17c002813b00b2 0x3413840058506) (w 0xd8c0024027800e 0xf60cb8510800b 0x19fa02cc161027d 0x1401c846f03da)) (q (w 0x40402c405f82c2 0x19fc02f81eb05a2 0xa0c002803908de 0xe42018704800b) (w 0xe2002c00500b3 0x143e9405f89f2 0x21e0278074800b 0x2260b581730b3d)))) (q (q (q (w 0xe2059c0b30a75 0x39620380e18d62 0x14074c7950071 0x1c006854c800b) (w 0x72c14040eb8016 0x40e0b585e481db 0x48622281d91009 0x127424f80950935)) (q (w 0x6262038704827f 0x181c0d9c6150c95 0x1aa423686d4836b 0x7263a685e28377) (w 0x178a002c0050dcd 0x55425241cb82aa 0x79e3eb87b283cb 0x75e0e081d71135))) (q (q (w 0x7ae14c82951109 0x14b42c341ed8406 0x57c2cf41ef87d2 0x10642cc41f782aa) (w 0x7dc2d285a083ff 0x8562118120840b 0x482112c28b0009 0x17aa090c44d03d6)) (q (w 0xa54453415182a2 0x9b600280390532 0x1b220f3c45103cd 0x484002427182aa) (w 0x11942a5412184da 0x2c003800d04db 0xa6414a829b0f42 0xa0c002803907fe))))) (q (q (q (q (w 0x7ba090c2250242 0x17bc2488057066a 0x228430586cb0b6a 0xffc14d820508de) (w 0xa0c1018039080e 0x7e400281210afe 0x56c2e340058fa6 0x5c42df412182c2)) (q (w 0x22140ff422582c2 0x5542de41ff801a 0x5942ec427582b6 0x1af213ac2750b7e) (w 0xc0c25285d1014e 0x9f623780050bde 0x1b042f980a70949 0x119400284df0baa))) (q (q (w 0x100c420827c8503 0x9f6002854f07fe 0x66c2e883ab0501 0x153c13e82630062) (w 0x9d42378403000a 0x1c14370829b000a 0x66e2d980268063 0x71c2de816f0b3d)) (q (w 0xc60c48030838f 0x16fa0c4c89d0d49 0x1672131c15f02de 0x98e13185a102b6) (w 0x179213ac3ab0ba1 0x17ca13ec5c902ca 0x1cfa140c5d502ca 0xc429142d18832)))) (q (q (q (w 0x1f2c40742d78546 0x1dcc38642ed8532 0x4042d443038226 0x50409e80570b5e) (w 0xcee26384f08617 0x7dc2d98293004d 0x1c342f4402782be 0xbb40fc41f7903e)) (q (w 0x20ea16bc8a105ae 0x6542254185830a 0x3ae2f680ea85db 0x1b0216bc28b05ad) (w 0x1e0a19fc5d50756 0x2ec32a4347820e 0x30e05c80c286d7 0x1f421bec2390f89))) (q (q (w 0x5dc42443a387fe 0xede42787a882ef 0x1bb21dcc15d0795 0x1074115415d82ba) (w 0xeee26288228457 0x13f210cc4bd0431 0x5540f743bd909e 0x76e0ed889a83df)) (q (w 0x1b2a16bc2d70f4d 0x19ea1e5c5ef01f2 0x1bc21eec6770752 0x1afa1f5c6f708ce) (w 0x54430343ed9146 0x1a020a8c2050b62 0x119c2f84127824e 0x119c36642058bde)))))))) (q (q (q (q (q (q (q (w 0x18bc13944058d96 0x9ce299875b04fe 0x19fa16bc2d70071 0x6da20cc68308c2) (w 0x111631186eb0752 0x146c228c4290af9 0x48411285fe892b 0x126e0b785aa844b)) (q (w 0x31e10d80c70ae5 0x1e4a10dc17b0f19 0x43c079449f8182 0x166427483de81e7) (w 0xa1c118804b0776 0xfa42ae4287906e 0x131410e82868777 0xbe435742878012))) (q (q (w 0x2ce05c80b2894b 0xf7c1a583e30829 0x18c15a441587c2 0x126e24d85c6899b) (w 0x137e0a7886f0f7e 0x51a040c2f90101 0x13e62e0853b0166 0x178c05c81650b8d)) (q (w 0x1040a781070296 0x72e0e585fe89fb 0x144608380b90b79 0x2ce04580b30b81) (w 0x1282289c4610d25 0x127c2e0453986ae 0x151438a8474893f 0x176a23ac5750ade)))) (q (q (q (w 0x11d4208847708e6 0x68406d827888eb 0x131c24f803d033a 0x5842ec44778702) (w 0x182a0e5c1cb02d6 0x13e224fc69302c2 0x58429d44f982e2 0xbc03a453b8c3a)) (q (w 0x153e23386948a9b 0xe20e7c1cf0fa9 0x1f2c0e785679142 0x19220e7c1f9050e) (w 0xcec0e7428788de 0x153e2a78692839f 0x11da025c04b07e9 0xa4402d40c7818e))) (q (q (w 0x1af437883a90036 0x11c4235862d0d3e 0xb5c01c80c708de 0x1b2a00dc523039e) (w 0x6e00d805b850e 0x207438a853d1151 0x1c34080851b0a2e 0x73e2c882c6818f)) (q (w 0x203c143c1d90fa9 0x159c00d87cb07eb 0x6543ea401b83f2 0x148c00d446b8332) (w 0xb0c188843c8037 0x11de2d1832b0576 0x110a2b9c46f0071 0x11342378471094a))))) (q (q (q (q (w 0x6c0fc80390ace 0x13ac174401b8f96 0x25604a885c85d3 0xcaa00dc5230035) (w 0x1f3c0ca44a58816 0x7e42b3857d8faa 0xfb22bfc7cb0036 0xfa4263875d069e)) (q (w 0x10141f5820509e2 0x1f2c14287d4840b 0x15fc086820507d7 0x43600d80f103f2) (w 0x4341d4833b07d9 0x43600d81f907d6 0x46c08e857d0a51 0x7e43e5801b021a))) (q (q (w 0x1f2c1fa85668037 0x6e00d81f9021b 0x46e024804109e9 0x167200dc5230035) (w 0x1efc102c17302e2 0xcee0a784df0172 0x51c19d84f90c39 0x2d60a7813b016a)) (q (w 0x2d419dc46f093d 0x2d600d82d70072 0x52c0b581710a21 0xfae0a7804109fa) (w 0x3c05981c30c41 0x151c0b9817108da 0xfac09d814f0c3a 0x11b403485e48167)))) (q (q (q (w 0x5ac0b985ef0b3e 0x22c082814b0dc2 0xb5c00d814f0166 0xe2059c0b50072) (w 0x6c16b80b30676 0x2ce1a284cc8037 0x2242f181690b55 0x1ad423686f28113)) (q (w 0x52e20f8214816b 0xcc210ac4b50a71 0x4741c7433b808a 0x45c3c4438f8012) (w 0x92405c827887d7 0x6740c98197007a 0x108c23e41938342 0x1ac15a41978842))) (q (q (w 0xad617d838e84f3 0x1d9a1bec37d0959 0x1544250438f816e 0x10863d7865c87db) (w 0x98c2e781570c0d 0x1b5c0b0869482af 0x12b60b985b684c7 0x174a131c2630c19)) (q (w 0x1b5a266c69502e2 0x5b42d844ad895a 0x9020b6c2050b9e 0x1c4c21d408d811a) (w 0x90626686d6840b 0x1a342f581530c0d 0x1db409e41538396 0xaee15d87f08397)))))) (q (q (q (q (q (w 0x5b60b6849b0d19 0xaa2081c1030d0d 0x3e413942a986ba 0x9ce31b857481f3) (w 0x1aa221dc0bb0b05 0x5842fd41038206 0x2214168449b8cca 0x61c1be85fa85a3)) (q (w 0xdf63b9838a830f 0x9aa266c4bf09e1 0xb32135c13d0e1a 0x342067c403019e) (w 0x1522166c0030012 0x1522042c367010a 0x212a1b6c36d00fa 0x224c3db44df88b6))) (q (q (w 0x37403e813c89f3 0x4dc03a407d8146 0x4de08a83a68147 0x35a043c063010d) (w 0x1a2a170c2e705c2 0xc434643a78226 0x32c062861c8063 0x97612e824489fb)) (q (w 0x72608080f70391 0x144625c823309c1 0x226229cc565079d 0x122c16345498982) (w 0x1c22245c72d0816 0x120424184590866 0x15c41f644598922 0x10821f6c4a30942)))) (q (q (q (w 0x12f445d442186ba 0xc0600483008907 0x113423c8825112d 0x2c003852888f3) (w 0x116c3fc84b9001a 0x1d1c23e84e309ba 0x65c455400d832e 0x159a006c00d086a)) (q (w 0x12e63e584a38faa 0x159a006c4df0019 0x144400644e3889a 0x226c14683f4801b) (w 0xc3c26f83050faa 0x11ec42884ed0c76 0x65c219843509aa 0x13bc25f84590ab2))) (q (q (w 0x1d1c2b3430f801a 0x1ac431430f861e 0x138c396859a88b3 0x65c00684bf071a) (w 0x15c01c400d861e 0x178c34685ab03de 0xac2187c5ff0d16 0x154026807b08ce)) (q (w 0x4bc0968865002a 0x1e9433d826b0b0e 0x1b542f586070b62 0x103c31480e30d8a) (w 0x145c3ad84f70eaa 0xa9429e853f0a86 0x1b5a00ac397061e 0x166c00a404d88ce))))) (q (q (q (q (w 0xcf41a083350e26 0x21ea00ac00d068a 0x166c057868b0392 0x17fc346865d0d12) (w 0x3d43f340558d22 0x1b4c33d86db0b36 0x103c07186070fba 0x14f42a185330eaa)) (q (w 0x130425f8055054a 0xcd42658015097a 0xd141cb833d0682 0x22b423c4015801a) (w 0x1d64152405588b6 0x5414f8769036e 0xd141cb8055066a 0x226c3ea4015801a))) (q (q (w 0x119c0f88897109e 0xa7c3b482bf054e 0x1ee2ba85450f96 0x7c4427859b0055) (w 0xd043b482a1054e 0xae1a28397067a 0x1ec01581d90945 0xcd420785750a8a)) (q (w 0x1f2c1a2839700aa 0x1f54026402b8f1e 0x6dc36a81d9009b 0x92c3c787cb0056) (w 0x1a3200ac00d002a 0x1ee42b3402b854a 0x12dc21a84e5037a 0x3400a81a70816)))) (q (q (q (w 0x1561358678802b 0x8cc146878f0219 0x1560fb805480f7 0x22ca00ac07b0029) (w 0x1f642b340e3884a 0x54086c0e307c6 0x7c43b04015801a 0x16cc42783e302e6)) (q (w 0x4b6348876f0da6 0x4be21a87cd09c9 0xd14096807b1155 0x13ac274812f066a) (w 0x1b543e5804c80f7 0x92c07c87bc809b 0x1b14026878f097a 0x17ac33d877d02ce))) (q (q (w 0x1b82026c68d0b62 0x103c2ba8545054a 0x111c1938145029e 0x8c41108091011a) (w 0xe41b985970942 0x1e3c25e824b0816 0x76402681a909d6 0x13a403d829f051e)) (q (w 0x101c0df8335025a 0x76425c83450682 0x38c3ec404d80f6 0x43402680391142) (w 0x21c2006c00d002a 0x17200ac443061a 0x56431e400d801a 0x29c1c3404d814a))))))) (q (q (q (q (q (q (w 0x56431b405d875a 0x2361a2848080f7 0x179a048c2f91119 0x26c09c40e38522) (w 0x1e3c1da8378821b 0x2fe1ff80be825b 0x4be03484070661 0x204a0dbc201028d)) (q (w 0x10420dec53d0b1a 0x15b420741c98756 0x9ae191814683ef 0xa8634282530ce5) (w 0xac636781010d05 0x4da090c1210d19 0x116c1db41378fca 0x1dac44a41a38346))) (q (q (w 0x2a41c6c389061f 0x103e2b4800c876f 0x109620180690875 0x122a21ac3210711) (w 0xdf409e443b889e 0xd042a9840a88cf 0x11ee17c851488f3 0x1d1a073c18101cd)) (q (w 0x15e20e0c4910382 0x4c4051448b8eee 0x2bc1be82f68147 0xdf638083bc8263) (w 0x4820e6c1cd0acd 0x8942e7860702b2 0x8961d5859c8243 0x1a22189c3131085)))) (q (q (q (w 0xcfc36c43a7874e 0xef62328038867f 0x1a4c30583b90b69 0x12de44082828947) (w 0x165c24e83d10159 0x101c14140ad89de 0x6e4119889a87a3 0xeac0548388893b)) (q (w 0x46e001811a8973 0xc36199830d0661 0x1e420e1c17f0385 0x1ffc0ec849d110a) (w 0x8cc0dc821d098a 0x87426282450492 0x2fe1f980be8373 0x532124c3a90819))) (q (q (w 0xd542ee43f380da 0x108c0ed449d857a 0x108e1fe872683b7 0x32067c4c7019d) (w 0x12dc05644bf812e 0xfae1ff83ea815b 0x1e2a22cc3ff08b1 0x101c1f9417582ea)) (q (w 0xad61ff82b487e7 0x12721bec84f06f9 0x65c21e449d858a 0x860e08020832f) (w 0x212207c097081d 0x2409b40858566 0x8562618214826f 0x6a13cc40704f1))))) (q (q (q (q (w 0xff424e401b8996 0x10f63a283868567 0x221224ec3a90b1d 0x17ea265c28f051a) (w 0xadc19744d58fb6 0x11432642b78e06 0x75c23e40458082 0x8bc22780150902)) (q (w 0x135430840158e6e 0x8be150865a83af 0x19bc34b82530df9 0x13560f1885e8543) (w 0x138e1ef871107c1 0x76e22181db0895 0x1c8a079c2fb01e5 0x1a5a221c4290856))) (q (q (w 0x59c2d844e58a26 0x22604485eb0d1a 0x59e2df82590c21 0xb3c205833b084d) (w 0x13a61a785268677 0x1782102c4bd0409 0x3d433c80f70446 0x88e3b9805c81eb)) (q (w 0x6f2275c4af1011 0xc7438e41bd875a 0x15b428d87710712 0x60c1c343ad8a2e) (w 0x10ea0c1c777024a 0x8cc168443b8582 0x8ce3c784eb0e26 0x4fe25e813f09c1)))) (q (q (q (w 0xb1a0b1c1630bd5 0xdb2168c71705c2 0x70410444e185b6 0x135411942098922) (w 0x113441087368467 0x12bc25e812c89ef 0x19405b8144825b 0x144e01880388a23)) (q (w 0xb5c018451585ae 0x149e16b86e68063 0x1b5229fc3450ddd 0x154635e86f301de) (w 0x1b442eb888b0c21 0x17422a9c6c30dfe 0x11bc378455988de 0x15e601187c28acb))) (q (q (w 0x9223bc40b08ed 0x12c223402587fe 0xb5c0a9404b85fa 0xb2402981308afb) (w 0x15fe1a285788263 0x160e08380610289 0x223c17a81df03a1 0x9d436a41d1867a)) (q (w 0x9d6260855483bf 0x195a04fc207013d 0x7c24242f58aca 0x20200fc1e303c2) (w 0xebc27c408188f6 0x8220f0c17104b2 0x11d20f1c49103ba 0x95411e4209875e)))))) (q (q (q (q (q (w 0x99c2608244890b 0xdfc1b984a089f3 0x15562ac85c286ff 0x1aea2acc3630b91) (w 0xbd22b2c3e507ce 0x101c0e1422d845a 0x173c05488828387 0x124e24982f48b0f)) (q (w 0x140c3bb843505ed 0x10d605785750ada 0xcdc3ef80210b55 0x104434b83e3066a) (w 0x1a1c21a8463081a 0x178c138868b07fe 0x142e340218d22 0x1a2432e80210756))) (q (q (w 0x153c28980590d1a 0x1822010c5ff02a6 0xc7c40d4027804e 0xeac1d681410642) (w 0xd6c17a4321814e 0xd6e26282f4866f 0xbd21d6c4c305e9 0x85c17a4463897a)) (q (w 0x12ce25982f4842f 0xbd2250c4a105e9 0x125c17a44998932 0x12be25782f4892f) (w 0xbd225ac4b505e9 0xd6417a435786ae 0xd86243836086b3 0x13221b2c48706c9)))) (q (q (q (w 0x87417a44bd890e 0x12ee25d82f4843b 0x1f2a261c4870fd1 0x148c17a44c5890e) (w 0x144e42f82f48993 0xbd2291c74b05e9 0x222417a44ab8956 0xdee1bd82f48b13)) (q (w 0x692085c10b05e9 0x121c04941a5890e 0x162e39882f48127 0xbd2091c12305e9) (w 0x224417a42198432 0x16463c782f48b1b 0xad210ac21505e9 0x108c17a42b5890e))) (q (q (w 0x3e607c82f48847 0xbd20ffc1ff05e9 0xfb417a44838906 0x4de243813687db) (w 0xbd2056c0ad05e9 0x6e417a4597908e 0x2fe24380be8373 0x138a2ccc48710b5)) (q (w 0x135417a44e3890e 0x13ae27582f489ab 0xbd2102c20505e9 0x4b417a44b7896e) (w 0x154e2438552825b 0xbd2119c23305e9 0xdfc17a413f827e 0xdfe243858685eb))))) (q (q (q (q (w 0x121e29e81251129 0x183222fc45f0d99 0x9aa2c3c5f102aa 0xd3c111426b8402) (w 0xa2c32e42239022 0x177c0b286648b37 0x197414d85de8b3f 0x1714332817102ca)) (q (w 0x71414a81fa8b43 0x169a0e2c29904c2 0x7ee2d081c5074a 0x17ea0aac1550cc9) (w 0xce432e815503f6 0x98614d865c83f7 0x7ec2ef866502e6 0x39c04d8616874b))) (q (q (w 0x5dc100409b8b06 0x26e33483f70136 0x144405b813301cd 0x26e33483f70136) (w 0x28e28880650145 0x51403a804f0401 0x39c03081b681cf 0x26c38080a30646)) (q (w 0x1433483f7005e 0x26e24d8260805f 0x177c1d285a7005e 0xbe0a785a103f6) (w 0x194191810d0c2d 0x1ce0a4807300c2 0x1ce03987630645 0x1cc03a813501cd)))) (q (q (q (w 0x184032826a80e7 0xa7411a406180e6 0x182016c02d053e 0x53c04d802d000a) (w 0x7142fd402d805e 0x177c19c81550cba 0x167c2e2402d805a 0x5c4332402f805a)) (q (w 0xb42e2829b0cba 0xe942d3402d805e 0x774174402d805a 0x1f2437c402f89aa) (w 0x1960ee81a280c3 0x12fa017c1ab005e 0x11f4380803908e2 0x116c0d5877d0866))) (q (q (w 0xc6c26d84be80e7 0x13143ea80e108fe 0x1cc3cd81dd03b2 0xbe032802f08b6) (w 0x40a039c3fd0731 0x774044808d06c6 0x1d622d8299053e 0x19ec1ee82710bf9)) (q (w 0x26e24685e10cf2 0x13142b981cd0cfd 0x384400840a8147 0x120421f8469097e) (w 0x94c0f881910de6 0xa94153824d049e 0x14dc29985810a7a 0x1a4c31686df0fce)))))))))) (q (q (q (q (w 0x7540d585730796 0xa6414f807508b6 0x28e051820d005e 0x39e1298873099d) (w 0x13541be846d097d 0x1ecc18082208207 0xfec18d823105ea 0x1c0418a84bf027e)) (q (w 0x118c26a84af09be 0x6ac0d482390346 0x9ec051829f005e 0x20f4073410d83ba) (w 0x116c147868503ba 0x19ca073c10d00ea 0x43414c80e7051e 0x774081867e81cf))) (q (q (w 0x4340738133851e 0xcd43ac40e78146 0x4cc1178481054a 0xa3c22d86730cf6) (w 0x92c2c8410d83ba 0x137c29e87010056 0x6ac36285eb01f2 0x116c27683e3021a)) (q (w 0xcd40fb402b88c6 0x17bc36584df01f2 0x194231802b0206 0x13b41f181dd021a) (w 0x116c11c80e7094e 0xa6414f8075005e 0x7b4407402b8146 0x9bc005402f8f72)))) (q (q (w 0x31431f400b84d2 0x1d60b8816280cb 0x155403a88670d19 0x66c0b480ea80eb) (w 0x39e13482990147 0x1634257887f0e9d 0x2252075c44d08c6 0x3e6332867b0152)) (w 0x81c2250b61 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(2,1826969),(3,1026919682631073927),(5,8412584594056007590027),(6,1121528812863488078),(7,657604719695413264),(10,72846451628441025751138484),(13,999899731583770721),(15,72845455270044723861192849),(16,1004408280624365632),(18,1058466322915647623),(19,477899263172476097388490792993),(21,16174653495),(22,12214255649),(23,8892389116996738302124),(24,122607827943471),(25,9664061456),(26,999913480378343563),(28,46),(30,9076626847211648532614),(34,68916963058805820781355147),(37,8707921670763091452043),(38,2398324453952576544793),(42,86446239720617418101612566),(44,1827031),(45,1785946),(46,12618117929806504124441),(47,14967070816),(48,16644915320),(50,968361341193633888),(51,932325396946477102),(57,9076784491345179459782),(58,105563586494497),(60,80273610948655),(61,1950094376537677849),(62,708186330525489717430808944659),(64,8670996659618042208442),(65,282270278373146871828672757766),(66,2028471242300489109506482273075206),(67,62871780292669494613074056),(68,105563586428961),(70,1085497266461343889),(72,1058466323049865370),(73,121510196109427),(74,1108001519159402643),(75,16712081601),(77,539806541522675632447970295863),(78,1026942225639629000),(79,1085496716705669265),(81,54408008319310177917214753),(85,45640528773177699329105946),(86,1099002568859426930),(89,8892389111500119351435),(90,16644685944),(95,986405980031524979),(97,824246153117777944),(99,328052308252839988871399135960322678136854),(103,972895730905047175),(105,963870386419859607),(107,1058466322915647686),(112,1917134),(113,117660294234140),(114,15705301151),(115,477900774182122617140975247393),(116,1826846),(117,9187564045425471873138),(118,1414189110826229786),(119,12987052816778589241376),(121,68916963058804721269842059),(122,8043618172539943247899),(124,767579046122680660263902314521),(129,684626314170916880),(132,932347937874485393),(133,8080646800015688802418),(137,12618090910408166268950),(141,999916778913226891),(144,105563720712225),(145,136904768422002),(146,3383607),(147,15704997946),(150,75264044981721456765763698),(151,936862535235395729),(152,60149335686491133622616095),(155,8670811987840037118067),(165,15772459194),(168,86871888756769),(169,105563720744993),(171,86871620321313),(174,2398328957001978265617),(179,9150296712868308394014),(182,105563317993505),(186,999886538988003475),(187,999886538987937931),(188,16926990841650492131713038),(193,1022573837773095336522956595222),(194,869295894494912657),(195,963870386419859479),(196,1004415972641783886),(199,26296202859679909463449626),(201,614092615507828886501460099206),(202,94018043199622),(203,1117025214578426056),(204,124804368777350),(206,92918531571846),(207,95117554827398),(208,99515601338502),(210,74355800919336319177506931),(215,3579060201952221806617),(217,14966579296),(218,14966063134),(220,842273745968218226),(221,1687648),(222,1020135437826175645975857856537),(223,16711925943),(224,132506923434153),(225,932351236409311377),(227,702645114417979425),(228,12986944724889504055321),(229,16926990787607296603275286),(231,9150670553428688240840),(232,8892389103253648261258),(233,4888645084745856537483413293563936),(235,9150449851754554531870),(237,1058470170803470504),(239,83569729544279),(240,36573585072016539659739153),(241,1085496716772769936),(242,3579078226246335963158),(243,8892389112049875419309),(245,15235293352),(247,3579078221848289452046),(250,40047780573870879387814976770913271840),(252,240),(255,609135416143869414538539761778),(258,9187577558972327592050),(260,36574175444388092634726425),(264,11289920813158069854226),(265,11289920815357093109778),(266,118211795632242),(267,100617462112370),(268,1121511768487010418),(269,8191196629278802469009),(270,102816619585650),(271,16510542031),(273,299616249482075199291347124249),(275,279794095952418218034696757270),(277,7626485626920758319577906935300162),(278,1121525514999611506),(280,1917155),(281,1121531561911189618),(283,1941710),(287,12214255663),(288,1053947876122378273),(291,8412692696942356586638),(292,12987052816778924843040),(299,1441187618443493401),(302,9076622342514657140886),(305,1053947876525031457),(310,1080944184179867695),(312,29319808829440772280672285),(313,194068164837408),(314,9113515811417938247800),(316,1058460275534192779),(318,7600761203479598972961),(320,8855139800492855271457),(321,206),(323,132506923581613),(336,9150666030035837517881),(340,96723215973969593341706272),(343,116009685147786),(344,8855419042361449373723),(345,120410953392282),(346,8080637788417044865139),(347,71637267527380069558861966),(348,14794739153262386675778),(349,121510666248348),(351,98967590600806),(357,1116992771199459367),(358,963857191877664907),(360,8670996655769617293516),(363,1581239),(368,1058466323519627465),(374,8670987639219748421766),(376,130302731477022),(379,10551929453568162258958),(383,16107814959),(385,284753715345052498618726211606),(387,16510574799),(389,708167595791243854139286085654),(390,999912930488664206),(391,12654984380961251581974),(393,111611974221965),(395,11437373169657520111647),(400,29319661214943689786515481),(411,120410953375858),(413,596756015898594085573387427979),(415,1080981568514555993),(419,8191286701821508427915),(425,12470512453668838203410),(427,118211795902578),(428,120410819158130),(429,16577388658),(430,1116992773347090489),(432,963886882650996851),(433,79),(434,981902380672106611),(437,968361341193633816),(438,16617236399593237087901235419493253126),(444,75264709168094750700929176),(445,1108009767711449202),(447,6937123890989139388337624120483895),(449,68916963049799721508454542),(454,284752808613717738307371589654),(455,932333094467477639),(459,105563720646689),(461,8670969627573977489550),(465,1058466322848465038),(467,846816881224440323224990384150),(470,16577650802),(472,75264044968212307621019794),(473,544988887400325145),(474,1121521666105114777),(475,284752808613717738307371589657),(476,292759816382890001),(477,284755528844466903997535723542),(478,113),(479,3579078226248617820189),(483,869291496448458905),(484,15704965174),(486,13825916982),(488,1826975),(491,100062000963623),(501,990912328437588107),(502,74962403881174953736159346),(504,1026942225773822109),(505,932332544376094855),(506,132506923581626),(508,122610244829238),(514,15705260122),(517,1085492868750647503),(519,9187564045425471750222),(521,1058466873409683663),(522,4503237210804313755287719671758870),(523,16577749207),(524,16107651130),(526,206716307021912),(528,1116998272919207993),(529,990912328974811250),(530,968387730009694353),(531,1085485721589465289),(535,299615645461891771489036132384),(536,13282160193960348811304),(538,106690950599804599530684447),(539,1490998),(540,16643981359),(541,616566986015747815726223319245),(542,26599578134321574636158998),(544,1099010266179010764),(545,4464575984432851640345),(546,9150548929847785488473),(548,12617969311018801094687),(552,15532703502249109282872),(553,96723215973965195295186976),(554,1441187618577702937),(555,1058458625931321514),(556,986402681496264843),(558,120410416455834),(559,131957100593242),(561,16712130674),(563,26297162157915841098891286),(565,1085496712611577990),(570,36574175444400737622622240),(571,5030634339535122981103816245108934),(572,8892389114799460065487),(573,8670996659618042208395),(577,9187496482084272898162),(578,11437526291493953937430),(579,11843327641718031310870),(581,15237447501882203758617),(582,1753174),(583,981904030141407378),(584,132506923434160),(585,135806129561714),(586,10588976090494949449784),(587,134705409843314),(588,135804921471090),(590,36574286124867380379582496),(591,864777996719628321),(592,1108019662846050418),(593,7084261372217275047958),(594,72846193346994698733568198),(596,13872496542212319518776),(597,124259244089458),(598,1053921484755968033),(599,16712114290),(600,999920078253801619),(601,136905640812658),(602,16443416690),(603,1761394),(604,12618009843414642122777),(605,986406529451376754),(606,1117028511636701299),(607,136905372663886),(609,1103499570611110003),(610,1859699),(612,14899667058),(613,15235244200),(614,16711925975),(618,136903963025522),(619,26599578080260235488075790),(620,1966286),(624,136128400686889749762659555718424179056646),(625,67103463626397585247453299),(626,16107700288),(627,157784281120800),(628,36574286205931623916429337),(629,1121531561642369138),(633,14351864145614343323654),(634,8191318252860308832390),(635,8892389113700082729166),(636,1121496924475826326),(637,15089733908562725388294),(638,7932964730244871307328),(639,3449143),(640,3514655),(641,3547423),(645,3449113),(646,3514649),(647,3547417),(649,136905037152370),(650,14966775872),(651,3383583),(654,2810177),(655,932332543839166510),(656,14942313105852063088706),(657,1121511768218574962),(658,3186995),(659,1499200),(660,128652659474566),(661,16108044384),(662,1292586425543950368),(664,3547447),(666,3416379),(668,1292583126337929242),(669,58034269170230913495998497),(671,128656887898257),(674,3547457),(675,80273610948710),(676,1121530462130856089),(677,1080944184179867760),(678,62871558931738411075223692),(679,15705047104),(680,12987624838253702152224),(681,6937198168602709920719459677266008),(682,1245208),(684,13825671192),(686,284755528881373903497283764246),(687,3514711),(689,11437373169657520209951),(690,117269494288334069109948482),(691,234),(692,1085496718115152076),(693,1053922586415644778),(696,16577749175),(697,103),(699,1966176),(700,999913480378310791),(702,100615918420001),(703,8892330556454868230279),(706,75264487762133718606119112),(707,8633787881006215995425),(708,1121515066753458290),(709,1098993770350174322),(711,36574286124867380446691360),(712,136903694680178),(715,16711925874),(716,6899902032168378056819),(717,102816551534646),(741,13825212463),(763,596758433233301074223644999712),(764,16107421726),(777,8892330556458291241158),(778,122606217592879),(779,819735405792378934),(789,80273610948704),(793,932353985255563403),(795,238048629948448),(798,19647073926779507122053142),(802,98416425255046),(806,68916963058805820916039834),(807,8412701699742960402574),(808,8043721782266455343120),(812,8191340745017036750987),(822,86743785157537472950042655),(848,596758430023418982762189094944),(854,1876174),(861,14315123807345938333762),(880,12885426223),(883,1572928),(887,1966314),(890,963870386017198219),(893,1523770),(896,125359158403281),(898,1687599),(899,136347026006112),(902,10551947470165694996502),(903,5801383230797183359292692140400662),(906,3449209),(911,981886980193509403),(912,2892063),(914,134156593750109),(916,128107467563142),(917,1026937277300465809),(921,86441553801713007995387935),(922,708131022280062442320593084447),(924,1085496717980852429),(928,609135416291474911569611726998),(929,10551974489564368805902),(931,132506923630800),(932,132506923581642),(936,26296202859679909463449614),(937,963850593868234838),(938,3514721),(939,2892097),(942,29319845736440270149648410),(945,999886538719502471),(946,5866722219609308266574),(951,1876188),(952,3449175),(954,26599578080260235488083990),(955,3383639),(956,3088727),(958,125359158419656),(959,1117010367546597430),(960,2892119),(962,8191286716664982528139),(963,131955221053470),(971,3416411),(972,995415378779332754),(974,13825720350),(975,13825998912),(977,14362984534),(979,786479),(984,1917024),(986,131955691233424),(987,11806208971939372072977),(988,132506923630768),(989,135797337276502),(992,13872496542762679066649),(996,107),(1001,96),(1002,132506923581610),(1004,134156593750236),(1007,132506923532469),(1008,710650428004830577800832614425),(1009,8412715217139449544904),(1013,128106058031264),(1017,609135416291474911569611686038),(1018,15704768542),(1019,8191286724913869873287),(1021,13872496542762007986201),(1022,1294366),(1025,8191286722711960797323),(1027,16510476447),(1030,11806208971939372072975),(1031,1085496717980680364),(1032,10551929440923711389721),(1034,16926990841650492131688462),(1035,1441218407722131481),(1036,1544788004408262688),(1038,29319698112917294823981078),(1043,3579060207452397232153),(1044,16926990841650492131721238),(1045,8670969634721743102099),(1046,1544752266454679566),(1047,26599578134303431016497166),(1048,26599578080272879938953242),(1049,9150548930945954291766),(1050,1589819052812550214),(1055,136349643120727),(1056,136353804386393),(1058,119311374590104),(1062,8670996655768945770638),(1064,8191318253410400682184),(1067,10551929453568162258970),(1068,289712427268365160154757873716),(1072,74357830295411194901184713),(1077,1085496717578248403),(1078,132506990485703),(1082,8670969631422402379915),(1083,8412701699739739078795),(1084,103371201321300480420937750),(1086,1085496717980950733),(1098,11437499272096421175318),(1099,1053941280395296874),(1101,1026919682631098536),(1103,927840490828922958),(1104,1916975),(1110,98967590600811),(1111,128654941454504),(1112,869291496448450713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1eda07cc53101f1 0x10341bf410d8a3a 0xa92099c55f0eaa 0x1f24371413584a6) (w 0x69c456413f8296 0x1ab20a2c1ab035a 0x51437181db05f2 0x1dbc09f829107f6)) (q (w 0xb0c0d3841f035a 0x11bc28f413f858a 0x67c0d0819d057e 0x516047802300d6) (w 0xe5c031853b0c55 0x132415a83648297 0xe1c3bc84d282ab 0x18440b3820882c7))) (q (q (w 0x646201833282cf 0x644031807900cd 0x19e1c880cf011e 0x4fc20184a503f1) (w 0x17c40f787b08323 0x4e43ec87c90d9a 0xcd416b818b0692 0x19c06084030656)) (q (w 0xb0415e80530ffa 0xdcc1ba837706aa 0x1bc01d80410322 0xccc0338391019e) (w 0x40429c403b8806 0x16bc2d4830b00cf 0x228417e854680df 0x33c01d80c188de)))) (q (q (q (w 0x1c3201dc08f0722 0xec01c406780ce 0x1a2c03386728077 0x8c1d18566819f) (w 0x62e01d808f01a2 0x65429482f90895 0x23c0c580bd0332 0x22843ec81f8817b)) (q (w 0xd7c1ba87990072 0x2f601d80bd011e 0xe5c19683430c99 0xbec2be810f0296) (w 0x4fc00182d707fe 0x13c40181388317 0x53c001814b072e 0x4e2027c2d702a6))) (q (q (w 0x13a01fc03f0092 0x1e641af8377000a 0x1416640498316 0x19e2027c03b017a) (w 0x1e5c1e786cd01da 0x15407a85190a6a 0x1bc1dc80ce80ab 0xe402a803f0302)) (q (w 0xd2c05082ef05fa 0x1ff4166804905ae 0x5541af83770f32 0x23c01d80bd009e) (w 0x1560318332807f 0xb5c02a846f0945 0x284027803f0072 0x1294377403f817a))))) (q (q (q (q (w 0xfc1ff82fb06b2 0x20ba027c13f017a 0x1be402987b10752 0xdc42a487c90666) (w 0x28402783610986 0x1ff416680490696 0xfc1ff848d05f6 0xee01d808f017a)) (q (w 0x35c022834103f1 0xfc1ff803b0746 0x20b201dc13f017a 0xd2c327838b00a6) (w 0xf5424682fb0592 0x21c1cb403f827e 0x15f407982df05ca 0xffc16b803f029e))) (q (q (w 0x54c233403f827e 0xfc1ef80f1021e 0xffc16482d70696 0x1ff4050848d05f6) (w 0x132201fc03b0726 0x34401f8365000a 0xec1c9808f0052 0xd941ad81fe807f)) (q (w 0x6840cf8393033a 0x23c01d8029007e 0x21342944045827e 0x20bc3ba805301e2) (w 0x67c3a9819d088a 0x149c31581610342 0x99c01e4049827e 0xb241a580490982)))) (q (q (q (w 0xa4068803f008a 0x2843fe803b0726 0x12fc1a4403b811e 0x34c1da85790636) (w 0xa41ff8023061a 0xd8415e803b01b2 0x161201ec13f011e 0xd8415e803d068a)) (q (w 0xccc1e985790746 0xa41ff8023061a 0x4fc01d808f01b2 0xfe2318232807b) (w 0xc3406983b5007a 0x8c014833307a6 0xec1ff808f01b2 0x20641c3403d827e))) (q (q (w 0x1be436b83a9008b 0x2841cb80498f92 0xa41d1848d0696 0x3642bc83350046) (w 0xf401d83ff011e 0xd2c0508048809f 0x15e419a83a3091a 0x23c06c80230052)) (q (w 0xf601e803b07fe 0xf4024c29b02a1 0x15e41d1853f009e 0x23c06c80230052) (w 0x15e201ec3ff0076 0x3640698349000a 0xd7c16082bd0076 0x1a62027c08f007a)))))) (q (q (q (q (q (w 0x1419940558e1e 0x8c0148003060a 0x364069804f0fb2 0xdd416087990076) (w 0x8e047803d06be 0x8c0fc80050afd 0x23c01d80d901a6 0xee1ca821e8047)) (q (w 0x19c32d40238046 0x102c2bc403d8cc6 0x101c3c2404f827e 0x8c066848c80cf) (w 0x4fc43b835e80df 0xd6c4038022810f 0x2f41f58364817b 0x1cac1b9808f019a))) (q (q (w 0x21a05ec13f0046 0x2f43da835f022e 0x21e01180cd011e 0x8c064808f04d9) (w 0x1ac04340bd8072 0xe12043c023017a 0x1bba067c4110f02 0x2f4043802304f2)) (q (w 0x96413a8242810f 0x30401c40bd8496 0x23c01180c90183 0x3c086838481a3) (w 0xcbc19580690592 0x101c1a580a101a2 0x5c403783ab0072 0x30c2938645017a)))) (q (q (q (w 0x23c01180c9055e 0x15d42a287b681a7 0xcd41a28411001e 0xeac0b880bd01a6) (w 0x30c29386450072 0x8c064808f055e 0x2102007c08700de 0x102c2088371001a)) (q (w 0x5cc16b831b066a 0xd94264400d827e 0x34061c459017b 0xa9c20385430eaa) (w 0x112006c17303e6 0xcd41a2816d0206 0x23c05080c30696 0x33405c82d7080e))) (q (q (w 0x8c007808700de 0x2e40068038808b 0x8c066800f010e 0x2f2006c045011e) (w 0xb24067408785f6 0x21c1978333066a 0x340b685c70756 0x3c035804500e2)) (q (w 0x101c047834b0142 0x8c06680b905ae 0x1d9427a400d80de 0x101c064800d0636) (w 0x360478023019a 0x32007c2fd0f61 0x151409a400d81a2 0x1b741c38561008b))))) (q (q (q (q (w 0x1a341a580a1107e 0x12fc220406f8cca 0x2fc1e982f906e2 0x1c618d836506c2) (w 0xc6c0278371097d 0x1e62043c023080e 0x130c03840bd87a6 0xc4417c844080e3)) (q (w 0x12bc01f84ed091e 0x23c05e808700e2 0x23c1c080d500de 0x3c032406f801a) (w 0x3e011806f091a 0x15e41c383351031 0x28424680d51082 0x8c203808f0696))) (q (q (w 0x23c0604065801a 0x2f4435835e80df 0x1c62b382f9011e 0xbf403880cb08d5) (w 0x1c6011808f0ace 0x151c01c81b1044d 0x152c27e836b0c2e 0x32c006808f0142)) (q (w 0xbf437740878046 0xe0a043c071010e 0x1c437740bf827e 0xb04179835e80e3) (w 0xd9401f80648183 0xa403882f9017e 0x21c06a80bd00da 0x8c203808f001e)))) (q (q (q (w 0x9540b1400f801a 0x173c36c86dd0e0e 0x81403288410cca 0x2fc246834b0142) (w 0x23c06a806d0052 0x1f640068023080e 0xd941af82bd06ea 0xfe04780bd05f2)) (q (w 0xc6c25f80650f61 0x1c43da833080e3 0x8c036840706e2 0x23c00680d50052) (w 0x196032852a80e3 0x13c0328463060d 0x5240bf807106c2 0x1b401f830507b2))) (q (q (w 0x23c06a86f50182 0x8c007800d080e 0x2dc037400f8076 0x193c007c023001e) (w 0xee0118145027e 0x50c00784070665 0x22ba01fc03b0046 0x67c0ce81a10102)) (q (w 0x45c01f80290332 0x8c047803b0232 0xaf4169403b827e 0xe4c047803b06be) (w 0x23c03c403b8052 0x1ac199403f8072 0x8c007803b080e 0x13c3fb803e809f))))))) (q (q (q (q (q (q (w 0xec0078023080e 0x131424c8806801f 0x3411688408077 0x13e01180b70196) (w 0x1b2c0b784610ca1 0x3c41e786c50b9a 0xe1c2ad87970292 0x101c1a580a1009e)) (q (w 0x123405b806d029e 0x8c0658365001e 0x13e1778305011e 0xec02783d90291) (w 0xa42bc8333061a 0x8c203803f00da 0x18ca01dc00f029e 0x53c00686f50726))) (q (q (w 0x36011803b001e 0xaf4169814f0c65 0xec001808f06be 0x3c011800d0176) (w 0x53c2038658801b 0x34011806b001e 0x4fc163400d8076 0x8e09f8740801f)) (q (w 0x1a01dc13f0ef9 0x4fc2b44007827e 0x13e09f8700807f 0x193a032c13f07e1) (w 0x4fc3f1406f827e 0x1e609f824680e3 0xec2043c13f0815 0x4fc04e408f827e)))) (q (q (q (w 0x2ee09f87f2813b 0x73a05ec13f1135 0x4fc25240bf827e 0x30e09f81fe8183) (w 0x11ea064c13f08f1 0x4fc20740cb827e 0x33e09f82b6819b 0x10ea068c13f0675)) (q (w 0x4fc42640d3827e 0x5609f801481ab 0x11da06cc13f0259 0x4fc04040ed827e) (w 0x3ce09f82d08103 0x3aa005c13f0015 0x2a424240eb827e 0x37427080de81eb))) (q (q (w 0x94440641038612 0x109c032410d8072 0x19619b82f90826 0x2ea011c0ab0045) (w 0xd40e8811f0116 0xeb403280910826 0x190a01ac33700b2 0x42a032c69f08de)) (q (w 0xcdc17c807105c2 0x22e1ad830680e3 0x8e1f183350045 0x1a32055c407068d) (w 0xb5c1fc40bb8516 0x8ac25786988217 0x10a41a683e70e4a 0x20741c3840d05aa))))) (q (q (q (q (w 0x1a241d58775074e 0x100c38a87710ada 0x13943cf851b0a2e 0x1a2c080870d0a9e) (w 0x4f2087c0650d26 0xbe425d411789ce 0x47e0ee81e68233 0x4b632581710c81)) (q (w 0x101c30a81710f3d 0x120a096c12d0242 0x8c402c84ef06f6 0x7e209cc4ef09d6) (w 0x1640028845007e 0x4e627784eb0272 0x1941f383e510b1 0x50e1ab839c827f))) (q (q (w 0x8c4175809d08ad 0x48c2c881d901b2 0x27625784d5015a 0x1af2056c4f70fbd) (w 0xc7425c40d983be 0x1e1a091c51b0ee2 0x520a2c411086a 0x92200ac4d9015a)) (q (w 0xc842ea40ad8e42 0x54636c81610d82 0x4c606a813101ad 0x514091831f0e85) (w 0x56c34b82d70cde 0x1acc2ea8151067e 0x48e36c86c10c1e 0x3d20a2c4870549)))) (q (q (q (w 0x8a409f40f58362 0x1c542b684d1081a 0x63c28d851705aa 0x2bc42b8831103a) (w 0x1b9434b82a102c2 0x4fa0a8c6fd0cde 0x134c206822905b2 0x145c38a856d09a2)) (q (w 0x4f440e88290a36 0x54e03284fa827f 0x14820aac0650571 0x19435d416180ca) (w 0x5fe03284f282df 0x20c0c0650455 0x194041400180ca 0x62e032836c8107))) (q (q (w 0x40a0c8c0650ac9 0x118c275406580ca 0x66e105823a8207 0xc82068c40301a1) (w 0xb5c0c9419d82b6 0x4ce1c081328327 0x692037c2fb00dd 0xffc1f081a1801a)) (q (w 0x22c17d80090006 0x3c06881f88347 0x474068c45d0566 0x68a08ec08b056a) (w 0x241ff84e3098e 0x68e08e808b05f6 0xb3c19882e700e5 0x1ce1ff80930076)))))) (q (q (q (q (q (w 0x131c03981a107b5 0xbec004800307fe 0x68c020811d0116 0x1ce1ff81a30236) (w 0x2400180490295 0x126037806b00c6 0x19c43bf88350491 0x4c4164872909ba)) (q (w 0x1ff424680870182 0x126424b831901e6 0x159c02184470196 0xd2c1ef83e306e6) (w 0x34400484e307c2 0x1cc037806b0092 0xe1ff800305f6 0x4c417b83350a59))) (q (q (w 0xe00181f88013 0x19942bb80870261 0xdcc2b387fd0006 0x12341f083df0696) (w 0x1bc035804901a2 0xe03982fb07fe 0x131406783ef0845 0xffc065844710ea)) (q (w 0xc020804705f6 0x2282001c0391142 0xbb2020c0390102 0x66400183ff1056) (w 0xe1ff84b10006 0x5ba021c25500c9 0x8ec254820f02fe 0x97c04a848e808f)))) (q (q (q (w 0x742024c5890a46 0x12e19e844f0096 0x2031c61310a1 0xdc06f807d0022) (w 0x441f3818a8003 0x374206841105b6 0x14bc286875501be 0x5e411d8829006e)) (q (w 0x192035c0a502b6 0x1034208801101fe 0x1d5406f813d0e86 0x2940ad850d0a02) (w 0xf9c244875c8023 0x5fc0aa821301fe 0x26428285070a4a 0xb74009807f06de))) (q (q (w 0x8a40ad80df01ba 0xb64023808280df 0x104407f801707ce 0x15d409e8743081a) (w 0x1bc284850f0a2e 0x1f04269823d0452 0x1ac00885930a5e 0x5e1d7815b014a)) (q (w 0x11e0b6829b038d 0xe01282f90005 0x1834300809f0c1d 0x1f2406d812102ae) (w 0x9601c846508e2 0xe6c03b801f00a1 0x1a41a282070166 0x9f414085f1080e))))) (q (q (q (q (w 0x59406d814f0536 0xe423284710f92 0x5c4349815b004a 0x11a00fc03908de) (w 0x174400fc01f01b6 0xa24407402588de 0x664232854b052e 0x101c01c80ab02ea)) (q (w 0x9601c814f004a 0x942e981750ad5 0x53c0558407003e 0xe3c02340258f92) (w 0x22c2012c14f004a 0xa5c149889f0406 0x156401c847105fe 0xf1a012c01f004a))) (q (q (w 0xa4c01380478406 0x9e0ab814f052e 0xef42dc815f0c1d 0x39a012c025004e) (w 0x53c01281c7008e 0x7f414a80a2804f 0x53c0238027055a 0x16e2013c025038e)) (q (w 0x17ca023c027077a 0x9c0238169077a 0x131400a4025804a 0x294414401581c2) (w 0x1f82013c20d04aa 0x5cc36a4047866a 0x1b52028c6930b6a 0x7c2e5406b893e)))) (q (q (q (w 0x1ae2b9806a80df 0x1641cf80790741 0x1de002817680e7 0x15aa03cc005028d) (w 0x1de03c80b100ee 0x1dc08381050ad5 0x1e6002876280ef 0x12b40b585f100ee)) (q (w 0x53c34a82630482 0x225a03ec29b00ef 0xa5414c800b030a 0x5a42db81650ba6) (w 0x2e03e85f100ee 0x15ac05881c301c1 0x5942e987630016 0x161c03b81690b6e))) (q (q (w 0x174c002807d0be2 0x2e03e85f102ca 0x21203bc0590999 0x112420882d50032) (w 0x1d4401b80af071a 0x14bc3aa855f031e 0x72201bc20d0ac6 0xfb203ec3350eaa)) (q (w 0x15d425385310336 0x135a03fc40d093a 0x10d40e4831d063e 0x104402285748103) (w 0x20e02c848c808b 0x16401c846f01b1 0xffc1b18188810b 0x101c05a408b8782)))))))) (q (q (q (q (q (q (q (w 0x15414885f48127 0x158405385030776 0x1b4404985530c22 0x20c16b80590dba) (w 0xd3c21e4099810a 0x29613981c88147 0xcd42fb844d0809 0x11d405186cf014a)) (q (w 0x19ca055c51504b2 0x2aa058c5ff021e 0x101c00a40ab810a 0x1d2422681f4802b) (w 0x16420484c50fea 0x96430782d70bfe 0x29c16b85ff02ce 0x21404180990156))) (q (q (w 0xc943a440ab802a 0x2ce22685f7098a 0xd3c05382590879 0x1b140d986070d1a) (w 0x20c16b80990156 0x6743084099810a 0x17da055c6990d6a 0x205a060c259046e)) (q (w 0xcd40e485750a8a 0x100405580c10197 0x11d409182d707fe 0x1004055805904b2) (w 0x214041809907fe 0xffc28a81bb05ae 0xa4434240838132 0x9c428185f50e1a)))) (q (q (q (w 0x154c30880a90ac2 0x21436886710126 0x26602c8083091a 0x28c36780b30809) (w 0xd7423a8059091a 0x28e02c8187010a 0x88c080828b0cb5 0x95421085fb0cc6)) (q (w 0x186400b40b3891a 0xf14080841b007a 0x15741dd822302c6 0xc2401b403d869e) (w 0x14bc3aa81330392 0x1b1c3318679112a 0x44a01bc03d0c4a 0x17ec30285fd061e))) (q (q (w 0xeec00b4037806e 0x1a2c30d865d0d1e 0xdc13d828b0bfe 0x10240c380a30166) (w 0x164041848d010a 0x2ea00ac0150132 0x60c33d853d054a 0x13a40c382550202)) (q (w 0x181c36e86650446 0x21400a86c50366 0x5602c8083091a 0x19c430880810d69) (w 0xdc12a83cc806f 0x123400a83ff0802 0xf604280590106 0x26632d80810ce9))))) (q (q (q (q (w 0x640e480650819 0x205407e850d0eaa 0x9c355861f0a5e 0x2041db8895041a) (w 0xdc0c3809907f2 0x123400a83ff0802 0xf404280590106 0x17dc03e8542804f)) (q (w 0x384032c44d026a 0x674091865f07fe 0xffc200803708ea 0x164041848d002a) (w 0x1a1a01ec03d010a 0xf42cd80810516 0x20c2468085004e 0x1e7400a83ff00b2))) (q (q (w 0x6ec00a840107fe 0x3e200ac01507fe 0x9e43c85610176 0x9c1ff806f0071) (w 0x29c16b802d04aa 0x181c36e812102b2 0x54246801f0366 0x9fa00ac08500b2)) (q (w 0x6441a885250422 0xb541c38257081a 0x14d43b8853d0ada 0x146c28b81af103a) (w 0x1a1402a81010a32 0xb5c34c86e90472 0xa4430886d1014e 0x184405381e50bea)))) (q (q (q (w 0x24c36880590d86 0x1c3402380a4804f 0x17da016c2590ffa 0xf612c844d0196) (w 0x1fd409380a7018d 0x16424681f9007a 0x1b3c01e8404808f 0x11d402c848d008e)) (q (w 0x9c28a8259010a 0x162a023c015010a 0x1d7402ac4a70696 0x38c1f480f70b1e) (w 0x1a2435b860304b2 0x1543fd406f85ae 0x1ec2b0859500ba 0xf43fa405584b2))) (q (q (w 0x16403780550bf2 0x5401380470a2a 0x1b0a013c3d1010a 0xda424e40478156) (w 0x54c2ab835306ce 0x3ec02e83890032 0x20440a0877701fa 0x29419a87e1037a)) (q (w 0x15430f86750d66 0x11d404580a7033a 0x14543ce804704b2 0x9c1e083ff0802) (w 0xb5c00a808500b2 0x1c3424a87748033 0x101c30380a70202 0x16435c81bb0daa)))))) (q (q (q (q (q (w 0x1b7412c80850cf6 0x6436282d70d1a 0x9c02a81b4804f 0x1b7402c86b9002a) (w 0x17c16b80190d1a 0xb5c09640198032 0x10ac37940198032 0x9e08088310396)) (q (w 0x9c023c0930c21 0x19c434280a90da2 0xd7402c848d010a 0x4a400b40278032) (w 0x19f404d85fd00ab 0x54202ec65b0c32 0xf402fc60f0562 0x1be1518059091a))) (q (q (w 0x1bc03dc03d0d9d 0x12340138475002a 0x641ae808500b2 0xf3403284d880df) (w 0x1960428059091a 0x641ae806f080e 0xb402f406f804e 0x9c23a82a300ba)) (q (w 0x541ae8085091a 0xb600c8059030e 0x7428580430765 0x115411e84b90a82) (w 0x215c092877701fa 0x29419a87e1037a 0x1814331867908be 0x61c01686250d8e)))) (q (q (q (w 0xd7402c848d010a 0x7603780270032 0x1fc2b6834b0915 0x72013c059081a) (w 0x17d200ec06f01ca 0x11c36881e50536 0x123433886990152 0x10a4218402d80b2)) (q (w 0x5840c0857b08e6 0xe1c206834d07ce 0x1c543b8856d05aa 0x146c28b81af103a) (w 0x196c2fd870d0202 0x95412d86670cc6 0x6bc228866a808f 0x17ec38681010a36))) (q (q (w 0x17e02386630cb6 0x146c09f87150839 0x1743fe870d0202 0x176246805f008e) (w 0x8f420680130085 0x143c298856d01be 0x209c2b0877701fa 0x1b2a009c4b91062)) (q (w 0x181433c80130886 0x17c02e86250d8e 0x12340428187008e 0x21401683d100b2) (w 0x7600e8019002a 0xaa411e81e90071 0x184400885430a5e 0x1b4437486390ce2))))) (q (q (q (q (w 0xf4337401186ba 0xb623a8059091a 0x79436f862d002d 0x9ec01c87fd08de) (w 0x4423a802d00f6 0x1642468085030e 0x4600c835d003a 0x101c05a835d00c9)) (q (w 0xf24008c0190022 0x5442fc40178032 0x215c1788038805b 0xf0c01687e10bee) (w 0xa8c022843d066a 0x9c02c848d08ea 0x5c2028059091a 0x54042818700c2))) (q (q (w 0x4400c835d00b2 0x1a2a008c01101ca 0xa2c34c40158516 0x7400c859a802f) (w 0x1542ff40278022 0x95430d868f0042 0x9c1e8827b0516 0x54008801d002e)) (q (w 0x463e9801d0022 0x197c0ce810b0cb9 0x10043ce8059091a 0x110c357401587fe) (w 0x4095840c802f 0x140c287856d01ba 0x135c00985610eee 0x5c12a84b91062)))) (q (q (q (w 0x2041e086ab0c3e 0x541ff80370f3a 0x12340088401030e 0x6ec04280590032) (w 0x1f4c00f801107fe 0x25404740018aaa 0x1624291825f108a 0x46000805909de)) (q (w 0x1b1433d8101022d 0x92c31b8575081a 0x12bc26a83e306f2 0x4042805909de) (w 0x16427780488027 0x7e440788a0802b 0x106200bc4c50072 0x662628127050e))) (q (q (w 0x21400c830300b5 0x5c02c848d014e 0xe40098030802f 0x54061848d014e) (w 0x409c805909de 0x9441524013802e 0x158432d86730a8a 0x5605381130606)) (q (w 0x198c33c82510289 0x5605380150d16 0x8ea00bc0b10d19 0x1284105843704a2) (w 0x13fc3b883870696 0x4259808509de 0x7622a86628033 0x74386810d0cb5))))))) (q (q (q (q (q (q (w 0x642a0851b0282 0x54053813b002e 0x21402c848d0026 0x13bc04e80c2802f) (w 0x5409c801704ee 0x21402c848d0026 0x1ce406640138002 0x401c81f91142)) (q (w 0x4ec02c84090636 0x4344174015898a 0x64335834b0a82 0x404280110432) (w 0xe423786bd014e 0x47c061401180b2 0x228423786930022 0x13bc204803903f2))) (q (q (w 0x4e4009813b00b2 0x332008c001002a 0x38400084c510fa 0x1643d181bb033a) (w 0x441ff84d90f3e 0x136407580008027 0x4400983ff01c2 0x2008c12d01d2)) (q (w 0x155400881f9012e 0x2b43994001800a 0x4625a8086800b 0x1232009c0010991) (w 0x13c200ac0af096e 0xec00140178002 0x13141fa40198192 0x7e0fc8567003b)))) (q (q (q (w 0x21c07682cf017d 0x8600082310956 0x3a013c2e3032d 0x12c167803f0286) (w 0x41d6802100e6 0x11340138746801f 0xd6c10b825c8043 0x11344308196804f)) (q (w 0x4038402d8002 0xf8c19a80028063 0x1f62001c24901de 0x19b439a4037896a) (w 0x19ac36586d50f76 0x4c01c846f09e2 0xee000801f0df6 0x64064886d00c5))) (q (q (w 0x417c8031089a 0xc411880408063 0x7e400f803b0506 0x4f407884148077) (w 0xec373403d8002 0xec09d806a8077 0x10600081be8077 0xc1d487210079)) (q (w 0x2c3d8400385f2 0x8c209400b8f92 0x7600e81f8807b 0x1c1423781190e3d) (w 0xf8c004404381e2 0x24402983df0696 0x11bc38f80d505f2 0x3c4021848d0e0a))))) (q (q (q (q (w 0x42b3801f0072 0xcdc01e80348013 0xd600083ad0276 0x3c1cf83290041) (w 0xda007c001075a 0x3401680870046 0xd404b803f001e 0x24382804b075a)) (q (w 0x7c0fc85670072 0x25c37940098002 0xa6c2f740038006 0x25c379800507d2) (w 0x2424680030d96 0x7c00a870508de 0x8fc01c856703f2 0xe3e982d70072))) (q (q (w 0x27c38240058016 0x7e40028039004a 0xe37d87d30006 0x7aa002c25509a5) (w 0x261fa802f0fd6 0x64226886d01ad 0xac004400b8192 0x562b381f90013)) (q (w 0x5400cc2d7086d 0xe00187fc802b 0x11bc2e880050de5 0x15bc21687150072) (w 0xf8c155840d0f72 0x124c20b87d91082 0x25c27883f5098a 0x54001817d03f2)))) (q (q (q (w 0xcc2001c5670002 0x40a640058002 0x7e0008148802b 0x6a011c00109e9) (w 0x410d401b8002 0xae00080d2804b 0x12a017c0010b2d 0xc3e940018002)) (q (w 0xc0a780088007 0xe00c856703f2 0x26001803b0ff9 0x661d486a101dd) (w 0xd601c80030dc1 0xb41058215010d 0x3c050800d0476 0x401f8031075a))) (q (q (w 0x123400c87a68003 0xe4226801d0002 0x1d5429e812504a6 0x7e401a81350a86) (w 0xe421c80390e0a 0x1a401080048003 0x11bc0284005868a 0xe40048003000a)) (q (w 0xe438281f90002 0x62000c01d005e 0x4ba001c1350eae 0x42b34009868a) (w 0x3601580cc8003 0x7e41fa8571002d 0xe4000823e801f 0x6c36a4001801e)))))) (q (q (q (q (q (w 0x4450400f8de6 0xc6c00640018072 0x6e1458000801b 0x200ec28d0001) (w 0x4440004021822a 0xb614880008057 0x2018c21d0001 0xa3c0004035850a)) (q (w 0x960128000806f 0x201dc1370001 0x6e4000403d8996 0x10e2cc8000807f) (w 0x2022c1090001 0x15c0f7400180ce 0x17bc36586d50b6a 0x11bc00583450c16))) (q (q (w 0x70401683350e0a 0x131414387d5017a 0xe4450803903f2 0xd43ea401d803a) (w 0x6540214035898a 0x78a01dc01d0076 0x1400a8749064e 0x1dc00b80c5082e)) (q (w 0xa0c0fc801d0076 0x12f200ac0391142 0xa0c0fc8017001a 0x5601c88a1002a) (w 0xe42378041001d 0xb40c6400f802a 0x7c05b80290012 0x74007806d07e6)))) (q (q (q (w 0x7e401a828303f2 0x3e00d80391142 0x3c0174015896e 0x760168074802f) (w 0x7c433882cb0099 0x7e22684910bee 0x17ec30380030c21 0xd140194029889a)) (q (w 0x74c2ce401f803e 0xa40ae801f0bae 0x123422688410dc2 0x540068421030e) (w 0xa0c009803903f2 0x360908567001e 0xb2c2dd81f30c79 0x1d5407a8550803f))) (q (q (w 0x14f42a18335024a 0x2a400f81350bee 0x173a00fc48d089a 0x210400f85d70006) (w 0x12dc002844d091a 0x5c210800d0072 0xa0c373800f0026 0x784332400383f2)) (q (w 0x11342d385f7066a 0x20cc217866f000a 0x17143358671096e 0x108400680390006) (w 0x3c1418013002e 0x7401c88a10dce 0x40c01e40038036 0x2c1414005801e))))) (q (q (q (q (w 0x13c0e0400d83f2 0x8b42898005007a 0xf5a002c44d001e 0x4943aa83170032) (w 0x94c09a853d0a86 0xb42ef4017889a 0x1dfc3318665077e 0x169a00cc005002a)) (q (w 0x640f881f3011a 0x542468439002e 0x113401c86e70506 0x360fc8005001a) (w 0x75c01480150919 0x7e4002800d0bfe 0x159c035800f0026 0x67c189854c800b))) (q (q (w 0xd14000802305a6 0x1a421280450012 0x5ec03c80250506 0x60fc80050006) (w 0x3c3ec801103c5 0x1d5423785508013 0xcd437084530a86 0x113400482bb032e)) (q (w 0xb400080390016 0xa0c00784b7005e 0x2601c88a103f2 0x4004802d0111) (w 0x64c01b80068003 0x9c010802b04ca 0xd6c01f824509f2 0x1400080310172)))) (w 0xd8003001e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h87 h94 h95 h97 h112 h115 h125 h126 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1225,(R u127 Z2424 127),Z3969⟩,⟨(R u1 Z417 1),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2909 u119 119) u128 128),Z4060⟩,⟨Z634,(R Z1900 u97 97),Z3337,Z634⟩,⟨Z814,Z2170,Z3837,Z814⟩⟩,⟨⟨(R u65 Z116 65),Z1282,(R u98 (R u82 Z2583 82) 98),Z3994⟩,⟨Z512,(R u94 Z1547 94),(R Z2961 u125 125),Z4093⟩,⟨Z666,(R u55 Z1977 55),Z3488,Z666⟩,⟨(R u82 Z903 82),Z2222,Z3897,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1370,Z2745,(R Z4019 u87 87)⟩,⟨Z548,(R u98 Z1739 98),(R u127 Z3051 127),Z4120⟩,⟨(R (R Z749 u31 31) u47 47),Z2043,Z3616,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2276,Z3921,(R u82 Z1009 82)⟩⟩,⟨⟨Z328,Z1426,(R u63 (R u55 Z2811 55) 63),Z4039⟩,⟨Z598,(R u98 Z1827 98),(R Z3120 u128 128),(R Z4142 u115 115)⟩,⟨Z787,(R Z2114 u97 97),Z3724,Z787⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2328 u125 125),Z3945,(R u94 (R u82 Z1119 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1229 u87 87),(R Z2430 u112 112),Z3974⟩,⟨(R u65 Z440 65),(R u94 Z1529 94),Z2922,Z4068⟩,⟨Z647,(R u34 Z1916 34),Z3432,Z647⟩,⟨(R Z827 u112 112),(R (R Z2195 u47 47) u59 59),Z3849,(R Z827 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1297 18),(R u55 Z2600 55),(R Z3999 u112 112)⟩,⟨Z522,(R (R Z1631 u31 31) u64 64),Z2968,(R Z4105 u112 112)⟩,⟨Z671,Z1991,Z3572,Z671⟩,⟨(R u82 Z910 82),Z2229,Z3902,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1393 u95 95),(R Z2751 u125 125),(R Z4024 u87 87)⟩,⟨Z555,Z1746,(R Z3068 u115 115),Z4126⟩,⟨(R Z774 u95 95),(R Z2063 u112 112),Z3632,(R Z774 u95 95)⟩,⟨Z1023,(R Z2298 u47 47),Z3928,Z1023⟩⟩,⟨⟨Z335,Z1432,(R u63 (R u55 Z2820 55) 63),Z4043⟩,⟨Z614,(R u98 Z1837 98),(R u126 (R u94 Z3222 94) 126),Z4149⟩,⟨Z792,(R u34 Z2125 34),Z3739,Z792⟩,⟨(R u55 Z1136 55),Z2333,Z3951,(R u55 Z1136 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1259,(R (R Z2460 u47 47) u64 64),Z3979⟩,⟨(R u65 Z449 65),(R u126 (R u94 Z1536 94) 126),(R (R Z2938 u59 59) u61 61),Z4072⟩,⟨Z656,(R u98 Z1937 98),Z3445,Z656⟩,⟨(R u18 (R u1 Z840 1) 18),Z2200,Z3861,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1322 82),Z2670,Z4007⟩,⟨Z539,(R u34 (R u1 Z1666 1) 34),Z2994,Z4109⟩,⟨Z701,(R Z2009 u119 119),Z3579,Z701⟩,⟨Z935,Z2252,(R Z3909 u112 112),Z935⟩⟩,⟨⟨(R Z298 u66 66),Z1400,Z2783,(R (R Z4028 u87 87) u115 115)⟩,⟨Z560,Z1790,(R (R Z3094 u59 59) u64 64),Z4131⟩,⟨Z779,Z2077,Z3651,Z779⟩,⟨(R Z1070 u87 87),Z2303,(R Z3934 u115 115),(R Z1070 u87 87)⟩⟩,⟨⟨Z353,Z1438,(R u63 (R u55 Z2826 55) 63),Z4048⟩,⟨Z618,Z1875,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R Z4155 u115 115)⟩,⟨Z796,(R u98 Z2145 98),Z3762,Z796⟩,⟨Z1182,Z2362,Z3956,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1268,(R u34 (R u18 Z2551 18) 34),Z3985⟩,⟨(R Z484 u2 2),(R u126 (R u94 Z1541 94) 126),Z2952,Z4077⟩,⟨Z660,(R u98 Z1948 98),Z3462,Z660⟩,⟨(R u82 (R u65 Z866 65) 82),Z2217,Z3875,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1341,Z2693,Z4013⟩,⟨Z544,(R u34 (R Z1729 u2 2) 34),(R u126 Z3004 126),(R Z4115 u112 112)⟩,⟨Z719,Z2025,Z3595,Z719⟩,⟨(R u82 Z998 82),Z2265,Z3914,(R u82 Z998 82)⟩⟩,⟨⟨Z310,Z1413,(R u126 Z2793 126),(R Z4032 u87 87)⟩,⟨Z564,(R u34 Z1811 34),Z3105,(R Z4137 u112 112)⟩,⟨Z783,Z2096,Z3716,Z783⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2320,Z3940,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z405,Z1446,Z2897,Z4055⟩,⟨Z628,Z1892,Z3325,Z4160⟩,⟨Z806,(R u98 Z2154 98),Z3773,Z806⟩,⟨Z1202,(R u126 Z2375 126),(R Z3963 u87 87),Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1226,(R u127 Z2425 127),Z3970⟩,⟨(R u1 Z423 1),(R u94 Z1478 94),(R (R Z2910 u119 119) u128 128),Z4061⟩,⟨Z643,(R Z1901 u97 97),Z3339,Z643⟩,⟨Z815,(R (R Z2191 u47 47) u59 59),Z3840,Z815⟩⟩,⟨⟨(R u65 Z125 65),Z1283,(R u98 (R u82 Z2586 82) 98),Z3996⟩,⟨Z513,Z1606,(R Z2963 u125 125),Z4095⟩,⟨Z667,Z1985,Z3496,Z667⟩,⟨(R u82 Z906 82),Z2223,Z3899,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1389 u95 95),(R (R Z2747 u119 119) u125 125),(R Z4020 u87 87)⟩,⟨Z550,(R u98 Z1740 98),(R u127 Z3056 127),Z4122⟩,⟨Z761,Z2044,Z3618,Z761⟩,⟨(R u82 Z1011 82),Z2283,(R Z3922 u87 87),(R u82 Z1011 82)⟩⟩,⟨⟨Z330,Z1427,(R u63 (R u55 Z2814 55) 63),Z4040⟩,⟨Z610,(R u98 Z1828 98),(R Z3122 u128 128),Z4144⟩,⟨Z789,(R Z2115 u97 97),Z3733,Z789⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2329,Z3946,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1235,(R (R Z2456 u47 47) u64 64),(R Z3975 u115 115)⟩,⟨(R u65 Z443 65),(R u126 (R u94 Z1530 94) 126),(R (R Z2933 u59 59) u61 61),Z4069⟩,⟨Z648,(R u34 Z1918 34),Z3434,Z648⟩,⟨(R Z828 u112 112),(R (R Z2196 u47 47) u59 59),Z3854,(R Z828 u112 112)⟩⟩,⟨⟨Z172,(R u18 Z1303 18),(R u55 Z2613 55),(R Z4000 u112 112)⟩,⟨Z525,(R u94 Z1646 94),(R Z2990 u62 62),Z4106⟩,⟨Z678,(R Z2005 u119 119),Z3574,Z678⟩,⟨(R u82 Z912 82),Z2230,Z3903,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R (R Z2752 u119 119) u125 125),(R (R Z4025 u87 87) u112 112)⟩,⟨Z556,Z1763,Z3071,(R Z4127 u115 115)⟩,⟨(R Z775 u95 95),Z2064,Z3637,(R Z775 u95 95)⟩,⟨Z1038,(R (R Z2299 u47 47) u61 61),Z3929,Z1038⟩⟩,⟨⟨Z341,Z1433,(R u63 (R u55 Z2821 55) 63),(R Z4044 u115 115)⟩,⟨Z615,(R u98 Z1839 98),(R u126 (R u94 Z3223 94) 126),Z4150⟩,⟨Z793,(R u34 Z2132 34),Z3756,Z793⟩,⟨(R u55 Z1139 55),Z2342,(R Z3952 u112 112),(R u55 Z1139 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1260,Z2511,(R Z3981 u87 87)⟩,⟨(R u65 Z450 65),(R u94 Z1538 94),Z2940,(R Z4073 u115 115)⟩,⟨Z657,(R u98 Z1938 98),Z3452,Z657⟩,⟨(R u82 (R u65 Z859 65) 82),Z2211,Z3863,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u94 (R u82 Z1325 82) 94),Z2690,Z4008⟩,⟨Z541,(R u34 (R u1 Z1668 1) 34),Z2995,Z4110⟩,⟨Z704,(R Z2010 u119 119),Z3589,Z704⟩,⟨Z951,Z2253,Z3911,Z951⟩⟩,⟨⟨Z300,Z1401,(R u126 Z2787 126),(R Z4029 u87 87)⟩,⟨Z561,(R (R Z1796 u97 97) u115 115),(R (R Z3096 u59 59) u64 64),(R Z4134 u112 112)⟩,⟨Z780,Z2089,Z3661,Z780⟩,⟨(R Z1072 u87 87),Z2307,Z3935,(R Z1072 u87 87)⟩⟩,⟨⟨Z383,Z1439,(R u55 Z2865 55),Z4050⟩,⟨Z620,Z1880,Z3317,(R Z4156 u115 115)⟩,⟨Z797,(R u98 Z2148 98),Z3763,Z797⟩,⟨Z1190,(R u126 Z2363 126),Z3957,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1273,(R u34 (R u18 Z2557 18) 34),Z3987⟩,⟨Z486,(R u126 (R u94 Z1542 94) 126),Z2953,Z4079⟩,⟨Z663,Z1958,Z3463,Z663⟩,⟨(R u18 (R Z900 u2 2) 18),Z2218,Z3881,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1364 u31 31) u59 59),(R Z2696 u115 115),Z4014⟩,⟨Z545,(R u98 Z1735 98),Z3015,Z4117⟩,⟨Z724,Z2029,Z3613,Z724⟩,⟨(R u82 Z1000 82),Z2269,Z3916,(R u82 Z1000 82)⟩⟩,⟨⟨Z314,Z1414,(R u126 Z2794 126),Z4034⟩,⟨Z565,(R u34 Z1812 34),Z3111,(R Z4138 u112 112)⟩,⟨Z784,Z2102,Z3718,Z784⟩,⟨(R u82 Z1109 82),(R Z2323 u125 125),Z3942,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z408 1),Z1447,Z2898,(R Z4056 u112 112)⟩,⟨Z630,Z1893,Z3327,Z4162⟩,⟨Z808,(R u98 Z2157 98),Z3799,Z808⟩,⟨Z1222,(R Z2377 u112 112),Z3964,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1227,(R u127 Z2427 127),Z3971⟩,⟨(R u1 Z424 1),(R u94 Z1481 94),(R Z2911 u128 128),Z4063⟩,⟨Z645,(R Z1903 u97 97),Z3412,Z645⟩,⟨Z820,(R Z2192 u47 47),Z3847,Z820⟩⟩,⟨⟨(R u65 Z127 65),Z1285,(R u98 (R u82 Z2587 82) 98),Z3997⟩,⟨Z518,(R (R (R Z1629 u30 30) u31 31) u64 64),(R Z2964 u125 125),Z4103⟩,⟨Z668,Z1986,Z3553,Z668⟩,⟨(R u82 Z907 82),Z2224,(R Z3900 u87 87),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1390 u95 95),(R (R Z2748 u119 119) u125 125),(R Z4022 u87 87)⟩,⟨Z551,(R u98 Z1742 98),(R u127 Z3057 127),(R Z4124 u112 112)⟩,⟨Z772,Z2047,Z3619,Z772⟩,⟨(R u82 Z1012 82),Z2285,Z3923,(R u82 Z1012 82)⟩⟩,⟨⟨Z331,Z1428,(R u63 (R u55 Z2815 55) 63),(R Z4041 u112 112)⟩,⟨Z612,(R u98 Z1829 98),(R Z3123 u128 128),Z4145⟩,⟨Z790,(R Z2116 u97 97),Z3735,Z790⟩,⟨Z1132,Z2330,Z3949,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1248,(R (R Z2458 u47 47) u64 64),Z3976⟩,⟨(R u65 Z446 65),(R u126 (R u94 Z1533 94) 126),(R (R Z2934 u59 59) u61 61),(R Z4070 u112 112)⟩,⟨Z650,(R u98 Z1932 98),Z3437,Z650⟩,⟨(R Z829 u112 112),Z2197,Z3858,(R Z829 u112 112)⟩⟩,⟨⟨Z184,(R u82 Z1316 82),Z2647,(R Z4005 u115 115)⟩,⟨Z530,(R (R Z1657 u95 95) u128 128),(R Z2991 u62 62),Z4107⟩,⟨(R Z694 u30 30),(R Z2007 u119 119),Z3575,(R Z694 u30 30)⟩,⟨(R u82 Z914 82),Z2233,Z3906,(R u82 Z914 82)⟩⟩,⟨⟨Z262,Z1395,(R u126 Z2781 126),(R Z4026 u87 87)⟩,⟨Z557,Z1769,(R (R Z3092 u59 59) u64 64),Z4128⟩,⟨(R Z776 u95 95),Z2065,Z3639,(R Z776 u95 95)⟩,⟨Z1058,(R (R Z2300 u47 47) u61 61),Z3930,Z1058⟩⟩,⟨⟨Z344,Z1436,(R u63 (R u55 Z2823 55) 63),Z4045⟩,⟨Z616,(R u98 Z1841 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4153 u115 115)⟩,⟨Z794,(R u34 Z2135 34),Z3758,Z794⟩,⟨(R u55 Z1145 55),Z2344,Z3954,(R u55 Z1145 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1262,(R (R Z2537 u97 97) u115 115),(R Z3982 u87 87)⟩,⟨(R u65 Z452 65),(R u126 (R u94 Z1539 94) 126),Z2941,Z4074⟩,⟨Z658,(R u98 Z1942 98),Z3456,Z658⟩,⟨(R u82 (R u65 Z862 65) 82),Z2212,Z3864,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u94 (R u82 Z1331 82) 94),Z2691,Z4009⟩,⟨Z542,(R u34 (R u1 Z1669 1) 34),(R u126 Z2997 126),Z4112⟩,⟨(R u94 Z705 94),Z2011,Z3591,(R u94 Z705 94)⟩,⟨(R (R Z966 u87 87) u115 115),Z2257,(R Z3912 u115 115),(R (R Z966 u87 87) u115 115)⟩⟩,⟨⟨Z302,Z1404,(R u126 Z2788 126),(R Z4030 u87 87)⟩,⟨Z562,(R u34 Z1800 34),Z3099,(R (R Z4135 u112 112) u115 115)⟩,⟨Z781,Z2091,Z3670,Z781⟩,⟨Z1076,Z2309,Z3936,Z1076⟩⟩,⟨⟨Z401,Z1440,(R u55 Z2866 55),Z4053⟩,⟨Z621,Z1881,Z3318,Z4158⟩,⟨Z804,(R u98 Z2151 98),Z3764,Z804⟩,⟨Z1191,Z2364,Z3959,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1274,(R u34 (R u18 Z2561 18) 34),Z3988⟩,⟨Z498,(R u126 (R u94 Z1545 94) 126),(R Z2959 u125 125),Z4083⟩,⟨Z664,(R u55 Z1964 55),Z3465,Z664⟩,⟨(R u82 Z901 82),Z2219,Z3895,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1366 u31 31) u59 59),(R Z2697 u115 115),(R Z4017 u87 87)⟩,⟨Z546,(R u98 Z1736 98),(R u127 Z3045 127),(R Z4118 u115 115)⟩,⟨(R (R Z747 u31 31) u47 47),Z2040,Z3614,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1007 82),(R Z2271 u112 112),Z3918,(R u82 Z1007 82)⟩⟩,⟨⟨Z317,Z1423,Z2802,Z4035⟩,⟨Z588,(R u34 Z1815 34),(R Z3118 u128 128),(R Z4139 u112 112)⟩,⟨Z785,Z2103,Z3719,Z785⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2325 u125 125),(R Z3943 u87 87),(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1468 u30 30) u31 31),(R (R Z2906 u119 119) u128 128),Z4057⟩,⟨Z632,Z1894,Z3328,Z4163⟩,⟨Z809,(R u98 Z2158 98),Z3823,Z809⟩,⟨Z1223,(R u127 Z2420 127),Z3965,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1228,(R u127 Z2428 127),(R Z3972 u112 112)⟩,⟨(R u65 Z434 65),(R (R Z1499 u95 95) u125 125),Z2912,Z4067⟩,⟨Z646,(R u34 Z1906 34),Z3417,Z646⟩,⟨(R Z825 u112 112),(R (R Z2193 u47 47) u59 59),Z3848,(R Z825 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1286,(R u55 Z2595 55),Z3998⟩,⟨Z519,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2965,Z4104⟩,⟨Z669,Z1988,Z3560,Z669⟩,⟨(R u82 Z909 82),Z2228,Z3901,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1392 u95 95),(R (R Z2750 u119 119) u125 125),(R Z4023 u87 87)⟩,⟨Z554,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 Z3063 127),Z4125⟩,⟨(R Z773 u95 95),(R Z2059 u112 112),Z3620,(R Z773 u95 95)⟩,⟨Z1021,(R (R Z2297 u47 47) u61 61),Z3925,Z1021⟩⟩,⟨⟨Z333,Z1430,(R u63 (R u55 Z2817 55) 63),Z4042⟩,⟨Z613,(R u98 Z1836 98),(R u126 (R u94 Z3221 94) 126),Z4148⟩,⟨Z791,(R u34 Z2122 34),Z3737,Z791⟩,⟨(R u55 Z1133 55),Z2331,Z3950,(R u55 Z1133 55)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1251,(R (R Z2459 u47 47) u64 64),Z3977⟩,⟨(R u65 Z447 65),(R u126 (R u94 Z1535 94) 126),(R (R Z2935 u59 59) u61 61),Z4071⟩,⟨Z653,(R u98 Z1936 98),Z3439,Z653⟩,⟨(R u18 (R u1 Z838 1) 18),Z2198,Z3860,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z185,(R u94 (R u82 Z1319 82) 94),Z2652,(R Z4006 u115 115)⟩,⟨Z531,(R u34 (R u1 Z1663 1) 34),(R u126 Z2992 126),(R Z4108 u115 115)⟩,⟨(R Z695 u30 30),(R Z2008 u119 119),Z3578,(R Z695 u30 30)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2242,Z3908,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z275,Z1399,Z2782,(R Z4027 u87 87)⟩,⟨Z558,Z1777,(R (R Z3093 u59 59) u64 64),Z4129⟩,⟨Z777,Z2076,Z3641,Z777⟩,⟨Z1069,(R (R Z2302 u47 47) u61 61),(R Z3931 u112 112),Z1069⟩⟩,⟨⟨(R Z347 u87 87),Z1437,(R u63 (R u55 Z2824 55) 63),Z4046⟩,⟨Z617,Z1852,(R u127 Z3258 127),(R Z4154 u115 115)⟩,⟨Z795,(R u34 Z2137 34),Z3760,Z795⟩,⟨(R u55 Z1148 55),(R u126 Z2361 126),(R Z3955 u115 115),(R u55 Z1148 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1265,(R (R Z2538 u97 97) u115 115),Z3984⟩,⟨Z455,(R u94 Z1540 94),Z2946,Z4075⟩,⟨Z659,(R u98 Z1943 98),Z3460,Z659⟩,⟨(R u82 (R u65 Z864 65) 82),Z2216,Z3866,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u94 (R u82 Z1332 82) 94),Z2692,Z4010⟩,⟨Z543,(R u34 Z1719 34),(R u126 Z3003 126),Z4114⟩,⟨Z706,Z2020,Z3593,Z706⟩,⟨(R (R Z969 u87 87) u115 115),Z2258,Z3913,(R (R Z969 u87 87) u115 115)⟩⟩,⟨⟨Z308,Z1406,Z2789,(R Z4031 u87 87)⟩,⟨Z563,(R u34 Z1810 34),Z3100,(R Z4136 u112 112)⟩,⟨Z782,Z2093,Z3706,Z782⟩,⟨(R u82 Z1103 82),Z2313,Z3938,(R u82 Z1103 82)⟩⟩,⟨⟨Z403,Z1441,(R u55 Z2869 55),Z4054⟩,⟨Z622,Z1886,Z3321,Z4159⟩,⟨Z805,(R u98 Z2152 98),Z3765,Z805⟩,⟨Z1192,(R u126 Z2374 126),Z3962,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1277,(R u98 (R u82 Z2577 82) 98),Z3993⟩,⟨(R Z510 u66 66),(R u126 (R u94 Z1546 94) 126),(R Z2960 u125 125),(R Z4091 u115 115)⟩,⟨Z665,(R u55 Z1968 55),Z3467,Z665⟩,⟨(R u82 Z902 82),Z2221,Z3896,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1367 u31 31) u59 59),Z2700,(R Z4018 u87 87)⟩,⟨Z547,(R u98 Z1737 98),(R u127 Z3050 127),Z4119⟩,⟨(R (R Z748 u31 31) u47 47),Z2041,Z3615,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1008 82),(R Z2275 u112 112),Z3919,(R u82 Z1008 82)⟩⟩,⟨⟨Z320,Z1424,(R u63 (R u55 Z2808 55) 63),Z4038⟩,⟨Z590,(R u98 Z1826 98),(R Z3119 u128 128),(R Z4141 u115 115)⟩,⟨Z786,(R Z2112 u97 97),Z3722,Z786⟩,⟨(R u82 Z1115 82),(R Z2326 u125 125),Z3944,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2907 u119 119) u128 128),(R Z4059 u115 115)⟩,⟨Z633,Z1898,Z3333,Z4165⟩,⟨Z811,(R u98 Z2160 98),Z3833,Z811⟩,⟨Z1224,(R u127 Z2422 127),Z3966,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
