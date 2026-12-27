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
private def s2524911 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 13825065006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 14027432077) (lf 1108019665061036242)) (node (node (lf 113810124955783) (lf 14362083414) (lf 113810124955783) (lf 113810124955783)) (lf 106114751766673) (lf 6241820755) (lf 3424537)) (node (lf 118209782210711) (lf 35737953443865) (lf 51133398278171) (lf 3514795)) (node (lf 8117288054694580748428) (lf 1876169) (lf 135255501324454) (lf 131951596797976))) (node (node (node (lf 11208302727) (lf 12214599734) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 122609439662223) (lf 16443416757)) (node (node (lf 1543675923) (lf 16107044960) (lf 1543675923) (lf 1543675923)) (lf 92487031319405306755432466) (lf 9003002018649834406036) (lf 3309875)) (node (lf 119307280507017) (lf 136902151184553) (lf 53332555817045) (lf 3277173)) (node (lf 18144022470681) (lf 963883583378350214) (lf 9150666052578913616040) (lf 131951865233436))) (node (node (node (lf 1812062219) (lf 131953878499386) (lf 1812062219) (lf 1812062219)) (lf 129204227498123) (lf 132505178595533) (lf 1693419988130136120)) (node (node (lf 86321931657363) (lf 136355683172466) (lf 86321931657363) (lf 86321931657363)) (lf 12416622771) (lf 135804116164759) (lf 3506497)) (node (lf 50031738740763) (lf 12953542837) (lf 14967070935) (lf 86871082516496)) (node (lf 35736342700049) (lf 14027399305) (lf 15906726061) (lf 131951999451166))) (node (node (node (lf 918828892453707914) (lf 14630469699) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719403) (lf 120410953392339) (lf 2023647)) (node (lf 47830836371463) (lf 101717107859607) (lf 66526963769429) (lf 3359063)) (node (lf 120409073868939) (lf 864793395117523100) (lf 16309379299) (lf 85772107743256)) (node (lf 864779649611399312) (lf 120410416439435) (lf 132507057856721) (lf 14630469667)))) (node (node (node (node (lf 1204363) (lf 827438) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 1695823) (lf 2007157)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 6241820693) (lf 3490077)) (node (lf 7896026202252887867526) (lf 101717107974297) (lf 1558296054712582170) (lf 3309923)) (node (lf 1288047087694561294) (lf 125358554317000) (lf 1908841) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 999913480378695822) (lf 16712130775)) (node (node (lf 3422773267) (lf 15705350250) (lf 3422773267) (lf 3422773267)) (lf 133603213615283) (lf 1540279456911474710) (lf 3424567)) (node (lf 7969822190145161576596) (lf 9150449853405433594024) (lf 53332555767837) (lf 3408249)) (node (lf 18144022437905) (lf 5973352521) (lf 7181262891) (lf 10940039198))) (node (node (node (lf 11476770955) (lf 113262583201856) (lf 11476770955) (lf 11476770955)) (lf 1417261) (lf 132505178595473) (lf 136905641238745)) (node (lf 117108525703317) (lf 1515701) (lf 9076798002144061571222) (lf 3195205)) (node (lf 102815008792731) (lf 12550840477) (lf 14967038111) (lf 102264245534736)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 1335342))) (node (node (node (lf 43432789811215) (lf 16241279043) (lf 43432789811215) (lf 43432789811215)) (lf 3154468903) (lf 120410819158163) (lf 3227907)) (node (lf 118207768879251) (lf 1107986675685277846) (lf 119311441764505) (lf 3539287)) (node (lf 8043618172539877081226) (lf 175926222913568) (lf 958565) (lf 10200924184)) (node (lf 811043) (lf 1053955576194228362) (lf 132506990739632) (lf 1876131)))) (node (node (node (node (lf 1006706695) (lf 16241279022) (lf 1006706695) (lf 1006706695)) (lf 100616656707719) (lf 5302214727) (lf 16712114419)) (node (node (lf 114909770817679) (lf 14630559834) (lf 114909770817679) (lf 114909770817679)) (lf 1080969475564863656) (lf 16443416787) (lf 3490079)) (node (lf 84628054252200188107210772) (lf 136902151184567) (lf 121510733439131) (lf 3211631)) (node (lf 87421577519247) (lf 118211393167559) (lf 16175145161) (lf 105563585773596))) (node (node (node (lf 1122313) (lf 12482797626) (lf 1122313) (lf 1122313)) (lf 15637815465) (lf 62128917192783) (lf 16577880247)) (node (node (lf 12013707411) (lf 16242221170) (lf 12013707411) (lf 12013707411)) (lf 133602945163411) (lf 119311441748167) (lf 3391803)) (node (lf 1269787) (lf 172627285393450) (lf 14832853205) (lf 3506553)) (node (lf 53328528793617) (lf 7047028745) (lf 129758144512170) (lf 105563719991326))) (node (node (node (lf 13624270987) (lf 12885729344) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 1080978823225868432) (lf 1121531563521802424)) (node (lf 17044108140563) (lf 1499191) (lf 1777753) (lf 3342661)) (node (lf 102814874558603) (lf 1532061) (lf 53332555735073) (lf 117657408552976)) (node (lf 106113677910169) (lf 58829979607051) (lf 876623) (lf 12483584058))) (node (node (node (lf 43433863667727) (lf 13825212494) (lf 43433863667727) (lf 43433863667727)) (lf 35737416622125) (lf 133605092909203) (lf 3449251)) (node (lf 100615582834823) (lf 1515577) (lf 136903762026649) (lf 3490139)) (node (lf 10478164982626875817996) (lf 581699) (lf 2007269) (lf 10201096216)) (node (lf 1859747) (lf 6241787981) (lf 1990771) (lf 16107462768)))) (node (node (node (node (lf 4764917767) (lf 12214362166) (lf 4764917767) (lf 4764917767)) (lf 819747502366670982) (lf 122609573945547) (lf 16443662517)) (node (node (lf 7674638256168252850316) (lf 136354072559706) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878470707) (lf 14564368533) (lf 3326245)) (node (lf 119307280507029) (lf 106115288703129) (lf 999920078253867162) (lf 3391859)) (node (lf 999887088878043278) (lf 14430101703) (lf 136905372803273) (lf 119857237147676))) (node (node (node (lf 110511187435657) (lf 12483035194) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 53331750395921) (lf 2039929)) (node (node (lf 12013756563) (lf 133056611369066) (lf 12013756563) (lf 12013756563)) (lf 8929061900174174208146) (lf 119311441649815) (lf 3350935)) (node (lf 50031738724379) (lf 12550824107) (lf 14832853149) (lf 3416479)) (node (lf 53328528777241) (lf 15638012103) (lf 16175177963) (lf 119857371365406))) (node (node (node (lf 86321394720907) (lf 133053792796736) (lf 86321394720907) (lf 86321394720907)) (lf 1941677) (lf 63228026216531) (lf 2007277)) (node (lf 30238650327059) (lf 1396146674501730326) (lf 66526963769431) (lf 3162443)) (node (lf 102815008776331) (lf 1581229) (lf 1585320401323032608) (lf 128652524994576)) (node (lf 106113677861009) (lf 113813212455051) (lf 1974385) (lf 13825064995))) (node (node (node (lf 87420906365063) (lf 131955220676686) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688721) (lf 1089990970819895442) (lf 3457297)) (node (lf 118208171532435) (lf 66524816023607) (lf 1117012018962530456) (lf 3375457)) (node (lf 10537361549) (lf 630857) (lf 16577749191) (lf 10201333784)) (node (lf 1417379) (lf 15906480331) (lf 1666395641519685682) (lf 12214255662))))) (node (node (node (node (node (lf 1138823) (lf 14362001454) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 15906611405) (lf 1108019665061036210)) (node (node (lf 711647915559436422) (lf 14362124374) (lf 711647915559436422) (lf 711647915559436422)) (lf 132504104607917) (lf 7852433491) (lf 3490073)) (node (lf 118209782145159) (lf 66524816023577) (lf 51133398212635) (lf 3539297)) (node (lf 1302559) (lf 1745101) (lf 127558517047462) (lf 133051108442136))) (node (node (node (lf 10134610055) (lf 12214640694) (lf 10134610055) (lf 10134610055)) (lf 7046766601) (lf 999913480378728646) (lf 9150688575524852891828)) (node (node (lf 1812111379) (lf 16241279072) (lf 1812111379) (lf 1812111379)) (lf 102816619602099) (lf 1761367) (lf 3326259)) (node (lf 119309428072601) (lf 136902151184537) (lf 53332555817037) (lf 3309941)) (node (lf 18144022470673) (lf 1646665) (lf 1925227) (lf 133051376877596))) (node (node (node (lf 5033385995) (lf 133053390143546) (lf 5033385995) (lf 5033385995)) (lf 129205167022219) (lf 114912858316945) (lf 1693419987324829752)) (node (lf 117108257235091) (lf 1482931) (lf 122609976533143) (lf 3522881)) (node (lf 85232590957988797898440714) (lf 12953542829) (lf 14967070927) (lf 10939924496)) (node (lf 53328528744465) (lf 15638143177) (lf 130307900154029) (lf 133051511095326))) (node (node (node (lf 1171471) (lf 786499) (lf 1171471) (lf 1171471)) (lf 26941189316623) (lf 133605092925651) (lf 2015454)) (node (lf 47832447049751) (lf 100617327796375) (lf 66526963769417) (lf 3408215)) (node (lf 6862900449933387776138) (lf 1581121) (lf 1089999767986790562) (lf 86871619387416)) (node (lf 1335331) (lf 129206509461643) (lf 132507057660081) (lf 14631067738)))) (node (node (node (node (lf 1335435) (lf 1876014) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 5436465227) (lf 66528306159701)) (node (node (lf 44533509398543) (lf 133055269191766) (lf 44533509398543) (lf 44533509398543)) (lf 132503030800529) (lf 7852433429) (lf 3359007)) (node (lf 7896026205551489900678) (lf 136901614297269) (lf 1558295504352788506) (lf 3178857)) (node (lf 1288046537603203086) (lf 1630279) (lf 66528037642313) (lf 10469359644))) (node (node (node (lf 13355901063) (lf 133053121708086) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 999912930287337614) (lf 16712130743)) (node (node (lf 5570256915) (lf 16107044965) (lf 5570256915) (lf 5570256915)) (lf 133602810945683) (lf 1540279456911376406) (lf 3506487)) (node (lf 7969822186296669536392) (lf 9150449853405299277976) (lf 53332555702301) (lf 3424633)) (node (lf 35736342749209) (lf 7047094345) (lf 130307900334283) (lf 10603577374))) (node (node (node (lf 13624254603) (lf 117660629778496) (lf 13624254603) (lf 13624254603)) (lf 3288703019) (lf 132505178579089) (lf 136904835801273)) (node (lf 117110136316053) (lf 16443187381) (lf 9076770979996205891734) (lf 3227973)) (node (lf 120407194837147) (lf 1532085) (lf 14966972575) (lf 105562780467216)) (node (lf 88521357631633) (lf 1663051) (lf 925803) (lf 12214255651))) (node (node (node (lf 43433863553039) (lf 16643981379) (lf 43433863553039) (lf 43433863553039)) (lf 3154468879) (lf 133604958691475) (lf 3293443)) (node (lf 87421443301511) (lf 9076626847213796245654) (lf 136903762043081) (lf 3359067)) (node (lf 1286173) (lf 1441187618644951072) (lf 1876195) (lf 100065759117336)) (node (lf 1368227) (lf 1053962173263995018) (lf 132506990543024) (lf 15704342563)))) (node (node (node (node (lf 2617319431) (lf 16643981358) (lf 2617319431) (lf 2617319431)) (lf 12282306727) (lf 5302214671) (lf 136905641320661)) (node (node (lf 114910844690577) (lf 15369715802) (lf 114910844690577) (lf 114910844690577)) (lf 1080969475564863632) (lf 14295916693) (lf 3522847)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 122610245066955) (lf 3285391)) (node (lf 720663361889681550) (lf 13893181639) (lf 16175145129) (lf 10469531676))) (node (node (node (lf 22541666230281) (lf 113262180548666) (lf 22541666230281) (lf 22541666230281)) (lf 12416524425) (lf 53331750412305) (lf 2023639)) (node (node (lf 10403111059) (lf 16643981413) (lf 10403111059) (lf 10403111059)) (lf 133603213598867) (lf 119311441748119) (lf 3440955)) (node (lf 17044376608779) (lf 172627285393434) (lf 121510733455517) (lf 3539321)) (node (lf 53330676293663) (lf 99135754527527676485877768) (lf 129758144315562) (lf 10603749406))) (node (node (node (lf 11476885643) (lf 15369502784) (lf 11476885643) (lf 11476885643)) (lf 1450157) (lf 1728595) (lf 1121531562716496056)) (node (lf 30238650343447) (lf 31339772796951) (lf 53332287348821) (lf 3162439)) (node (lf 120407060603019) (lf 12953493661) (lf 53332287299617) (lf 119856431841296)) (node (lf 106113677910161) (lf 99740291179273090748661770) (lf 876591) (lf 12885426211))) (node (node (node (lf 81605370723237347941498886) (lf 13825253454) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 35737416622121) (lf 133605361344659) (lf 3514795)) (node (lf 118207768879239) (lf 35737953558581) (lf 136903761928345) (lf 3539291)) (node (lf 121506840682651) (lf 614467) (lf 16577798371) (lf 113259898847256)) (node (lf 434217) (lf 5436448781) (lf 64329148424243) (lf 16241680498)))) (node (node (node (node (lf 4765048839) (lf 113261912113206) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 122609573945543) (lf 16712114389)) (node (node (lf 7674638256168252850312) (lf 827488) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610002451) (lf 16443482325) (lf 3162407)) (node (lf 88520954929289) (lf 136902151184565) (lf 999920078253801626) (lf 3424627)) (node (lf 999887088878010510) (lf 118211393151111) (lf 136905372803241) (lf 10469769244))) (node (node (node (lf 900812294115631238) (lf 12483076154) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 62128917192777) (lf 66528305946681)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 122609976631495) (lf 3375425)) (node (lf 32437673615379) (lf 12550758555) (lf 14832803997) (lf 3383707)) (node (lf 35736342732817) (lf 13490512009) (lf 132507057873101) (lf 10603986974))) (node (node (node (lf 112710479093899) (lf 136352327729216) (lf 112710479093899) (lf 112710479093899)) (lf 15906218125) (lf 50033618214931) (lf 2007261)) (node (lf 47830836371475) (lf 1396146124410372118) (lf 53332287348761) (lf 3342667)) (node (lf 120407194820747) (lf 1581213) (lf 1585320401054597152) (lf 131951059927056)) (node (lf 864779649745649816) (lf 129207314784459) (lf 7584161873) (lf 13825761358))) (node (node (node (lf 113809185431687) (lf 133054732320846) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 1089990970954113170) (lf 3178773)) (node (lf 118209782145171) (lf 66524279136281) (lf 1117012018962432152) (lf 3408225)) (node (lf 121506572230797) (lf 11953940565911115726914) (lf 16577749159) (lf 10201374744)) (node (lf 1482915) (lf 13758980237) (lf 1666395090623021106) (lf 12482723886))))) (node (node (node (node (node (lf 1204359) (lf 14630469678) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 14832738445) (lf 1108019665060905138)) (node (node (lf 927820697673220230) (lf 15369683030) (lf 927820697673220230) (lf 927820697673220230)) (lf 132503030833297) (lf 5973385237) (lf 3522841)) (node (lf 7895918115861830975622) (lf 66524279021593) (lf 1558296054712647754) (lf 3162467)) (node (lf 1288047087694594070) (lf 1876173) (lf 135255501095078) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 15369420854) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 936862535504150670) (lf 16712130803)) (node (node (lf 3422724115) (lf 16643981408) (lf 3422724115) (lf 3422724115)) (lf 100617462112403) (lf 1540279456911474758) (lf 3359031)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 53332555816989) (lf 3252619)) (node (lf 35736342749213) (lf 5436416071) (lf 7181459531) (lf 136349911810076))) (node (node (node (lf 9597722763) (lf 136351925076026) (lf 9597722763) (lf 9597722763)) (lf 837764100167843978) (lf 132505178595529) (lf 136905775554777)) (node (lf 117108525670547) (lf 12148170901) (lf 135804116066455) (lf 3547567)) (node (lf 87421711769747) (lf 12953542813) (lf 14967070879) (lf 9664053264)) (node (lf 53330676293657) (lf 14564270217) (lf 16175177933) (lf 136350046027806))) (node (node (node (lf 17043571204107) (lf 15704342595) (lf 17043571204107) (lf 17043571204107)) (lf 3288719399) (lf 118211795902611) (lf 3162371)) (node (lf 87421443301523) (lf 135801968418983) (lf 66526963769369) (lf 3424599)) (node (lf 8043492070650799079562) (lf 175926222979120) (lf 827491) (lf 10200834072)) (node (lf 319523) (lf 129207314768011) (lf 132506789224625) (lf 786467)))) (node (node (node (node (lf 1335443) (lf 15704342574) (lf 1335443) (lf 1335443)) (lf 30239724199943) (lf 5436465223) (lf 13724904574675183108148)) (node (node (lf 82209907429036952849072136) (lf 136353804124246) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607889) (lf 14564368595) (lf 3408159)) (node (lf 7896026205551422750854) (lf 106115288719529) (lf 122610379350227) (lf 3211625)) (node (lf 122606352326811) (lf 47834058006599) (lf 13282160193960214593576) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 1712209) (lf 2023667)) (node (node (lf 10134659219) (lf 16108003440) (lf 10134659219) (lf 10134659219)) (lf 102816619585683) (lf 1540278906820018198) (lf 3522871)) (node (lf 7969822190145161576584) (lf 1531963) (lf 12839352759550854397980) (lf 3449251)) (node (lf 53328528793625) (lf 5436416009) (lf 129207851638955) (lf 100066161770526))) (node (node (node (lf 10403045515) (lf 119859653066816) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 132505178546321) (lf 1121531563521933528)) (node (lf 954862087519248530) (lf 1482901) (lf 9076798002144061472918) (lf 3260741)) (node (lf 102814874558611) (lf 12550774941) (lf 1004422578034032798) (lf 9664225296)) (node (lf 106113677910173) (lf 58829979623499) (lf 925775) (lf 12215148598))) (node (node (node (lf 25840603750411) (lf 117661569302606) (lf 25840603750411) (lf 25840603750411)) (lf 3154436111) (lf 133605361377491) (lf 3326211)) (node (lf 100615985504407) (lf 1107986675685179542) (lf 119311441666201) (lf 3391835)) (node (lf 51129237069845) (lf 12953526449) (lf 1908965) (lf 102264782405656)) (node (lf 1400995) (lf 5436448843) (lf 132506722107568) (lf 15704809578)))) (node (node (node (node (lf 2617368583) (lf 102266795671606) (lf 2617368583) (lf 2617368583)) (lf 11342766215) (lf 5302181903) (lf 136905641320629)) (node (node (lf 6493974569610265067656) (lf 128657491050586) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1080969475564830864) (lf 14832836821) (lf 3178789)) (node (lf 84628054252200188107194376) (lf 136901614297257) (lf 120410684874907) (lf 3482023)) (node (lf 8191075032088930599054) (lf 14430052551) (lf 16712016073) (lf 113260167282716))) (node (node (node (lf 84122371432583) (lf 117660227125306) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 62127843434513) (lf 2023607)) (node (node (lf 12013723795) (lf 16644874360) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 122610110881991) (lf 3506491)) (node (lf 32437673631771) (lf 172627285327898) (lf 14832853197) (lf 3187075)) (node (lf 18143888220177) (lf 14027399367) (lf 1062978719843958954) (lf 113260301500446))) (node (node (node (lf 13624369291) (lf 128655746220096) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 50033618231379) (lf 1121530463204868280)) (node (lf 47830836387863) (lf 1396146674501828646) (lf 48934106603545) (lf 3342663)) (node (lf 102815008776339) (lf 1581237) (lf 1585320401323098192) (lf 9664462864)) (node (lf 88521223381137) (lf 120410416455883) (lf 647215) (lf 12886237248))) (node (node (node (lf 87420906365067) (lf 15369617486) (lf 87420906365067) (lf 87420906365067)) (lf 35737416622097) (lf 981902380739747986) (lf 3547567)) (node (lf 118209782161559) (lf 35737953558569) (lf 1117012018962530504) (lf 3244381)) (node (lf 10537361557) (lf 680003) (lf 15638225095) (lf 117657945423896)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 1666395641519816786) (lf 16643981347)))) (node (node (node (node (lf 9597689991) (lf 117659958689846) (lf 9597689991) (lf 9597689991)) (lf 3825541159) (lf 122609439695047) (lf 16712114357)) (node (node (lf 7674638256168252833928) (lf 1876064) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92484965266054652776169490) (lf 14832803989) (lf 3309863)) (node (lf 119307817394327) (lf 136901614280857) (lf 999919527894007962) (lf 3506547)) (node (lf 999886538786652302) (lf 13893165191) (lf 132506789159081) (lf 15369207836))) (node (node (node (lf 900812294652502150) (lf 15369453626) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831894059) (lf 53331750363153) (lf 1693419988130267224)) (node (node (lf 14161436819) (lf 133057014022256) (lf 14161436819) (lf 14161436819)) (lf 7852204085) (lf 122609976631447) (lf 3440961)) (node (lf 32437673615371) (lf 102816351084699) (lf 14832738461) (lf 83572547584016)) (node (lf 53328528777233) (lf 14564335817) (lf 132507057873069) (lf 15369224222))) (node (node (node (lf 95118293082253) (lf 13825065027) (lf 95118293082253) (lf 95118293082253)) (lf 26941189349415) (lf 102157552558725185994768402) (lf 1941725)) (node (lf 47832446984211) (lf 101717107957927) (lf 48934106505241) (lf 3162451)) (node (lf 120409073901723) (lf 1482909) (lf 1859683) (lf 133050571571216)) (node (lf 864779649745649808) (lf 129206375243915) (lf 7584161841) (lf 14362001443))) (node (node (node (lf 113810124972175) (lf 136353267253326) (lf 113810124972175) (lf 113810124972175)) (lf 35737416572945) (lf 1744981) (lf 3277077)) (node (lf 100615985488007) (lf 35737953542169) (lf 1117012018828214424) (lf 3440993)) (node (lf 121506572181645) (lf 1679561) (lf 15235342503) (lf 15369175064)) (node (lf 1417385) (lf 14832771277) (lf 134706483716307) (lf 12885426222))))) (node (node (node (node (node (lf 1335431) (lf 786478) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 15906480269) (lf 1108019114164240562)) (node (node (lf 927828394254614662) (lf 128657222615126) (lf 927828394254614662) (lf 927828394254614662)) (lf 106114751733905) (lf 7852499029) (lf 3244315)) (node (lf 7896026205551489900690) (lf 106115288719541) (lf 1558296054712647706) (lf 3195235)) (node (lf 1288047087694594062) (lf 1876181) (lf 135255098441894) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 128655075131446) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 999913480378728590) (lf 2040055)) (node (node (lf 1812127763) (lf 15704342629) (lf 1812127763) (lf 1812127763)) (lf 133602945179827) (lf 12617969311018801217558) (lf 3408183)) (node (lf 7969714099905612644488) (lf 7084382990303170461848) (lf 51133398229021) (lf 3375481)) (node (lf 53328528793629) (lf 7047028807) (lf 7181459499) (lf 10603487262))) (node (node (node (lf 10403029131) (lf 12885450816) (lf 10403029131) (lf 10403029131)) (lf 1053936882281627786) (lf 114912858284177) (lf 136905775456441)) (node (lf 99516339658901) (lf 16443154611) (lf 9076798002144061571270) (lf 3178821)) (node (lf 87421711769739) (lf 1581243) (lf 14967038159) (lf 100065222246416)) (node (lf 53330676293649) (lf 15638012041) (lf 16175177901) (lf 376867))) (node (node (node (lf 25840603766799) (lf 16107044931) (lf 25840603766799) (lf 25840603766799)) (lf 3288719375) (lf 133605361361107) (lf 3187075)) (node (lf 100615582834835) (lf 1107986675685277862) (lf 136903762043093) (lf 3490135)) (node (lf 8043618171440365453450) (lf 175926222979104) (lf 860261) (lf 10939990040)) (node (lf 417827) (lf 981897982156300426) (lf 132506990739664) (lf 1335392)))) (node (node (node (node (lf 89070240874630) (lf 16107044910) (lf 89070240874630) (lf 89070240874630)) (lf 10846892702916925472774) (lf 5436465167) (lf 13724918087123332661300)) (node (node (lf 114908697059469) (lf 14630518874) (lf 114908697059469) (lf 114908697059469)) (lf 864788446778294416) (lf 14832804051) (lf 3440927)) (node (lf 1253401) (lf 106115288719513) (lf 121510733439179) (lf 3309929)) (node (lf 122606352326807) (lf 12027628456416746422278) (lf 16712081641) (lf 102265050841116))) (node (node (node (lf 7305658333200028598407) (lf 105565599039546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653513) (lf 53331750412361) (lf 16577880279)) (node (node (lf 10403094675) (lf 16241279077) (lf 10403094675) (lf 10403094675)) (lf 133603213631667) (lf 122610110882003) (lf 3359035)) (node (lf 7969822190145161560200) (lf 1414162721943142426) (lf 12839366271999003951132) (lf 3473785)) (node (lf 35736342749201) (lf 7047159881) (lf 129758144512202) (lf 102265185058846))) (node (node (node (lf 11476787339) (lf 12885688384) (lf 11476787339) (lf 11476787339)) (lf 1417387) (lf 941365585509941392) (lf 1121531563521933496)) (node (lf 1237015) (lf 2007221) (lf 9076798001593970114710) (lf 3293509)) (node (lf 120407060603027) (lf 1532077) (lf 53332555800609) (lf 113259361976336)) (node (lf 88521357598865) (lf 58829979639883) (lf 925743) (lf 12482723875))) (node (node (node (lf 25840603750407) (lf 119860592590926) (lf 25840603750407) (lf 25840603750407)) (lf 1450033) (lf 120410953375891) (lf 3350935)) (node (lf 118208171548823) (lf 1107986125593821334) (lf 136903762043033) (lf 3440987)) (node (lf 10478164982626875818004) (lf 106115221553312) (lf 1941733) (lf 105563317338136)) (node (lf 1466531) (lf 6241755211) (lf 1085497268139327664) (lf 16107044899)))) (node (node (node (node (lf 4764852231) (lf 105565330604086) (lf 4764852231) (lf 4764852231)) (lf 12282290311) (lf 114912858300615) (lf 16443662549)) (node (node (lf 7674566190327676371080) (lf 131956025983066) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 16443449557) (lf 3309861)) (node (lf 84122774184073) (lf 136901614297241) (lf 999920078253867210) (lf 3359091)) (node (lf 999887088878043286) (lf 13490512007) (lf 16712016041) (lf 117658213859356))) (node (node (node (lf 92919001391241) (lf 119859250413626) (lf 92919001391241) (lf 92919001391241)) (lf 15637749897) (lf 62128917192781) (lf 16577650871)) (node (node (lf 14161207443) (lf 131957099724906) (lf 14161207443) (lf 14161207443)) (lf 8929043885775664726162) (lf 122610110881943) (lf 3522875)) (node (lf 50029859676187) (lf 1414162721943142426) (lf 121510733389981) (lf 3219847)) (node (lf 35736342732825) (lf 14564270279) (lf 129207784521898) (lf 117658348077086))) (node (node (node (lf 13624500363) (lf 131954281152576) (lf 13624500363) (lf 13624500363)) (lf 1417357) (lf 63227757764691) (lf 16443613405)) (node (lf 47832447000599) (lf 1396146674501828630) (lf 53332287348809) (lf 3457353)) (node (lf 120407194820755) (lf 12953428125) (lf 1585320401323098144) (lf 15369109520)) (node (lf 106113677893777) (lf 129206509478091) (lf 1648379043382935598) (lf 1335363))) (node (node (node (lf 113809185431691) (lf 128656685744206) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446959) (lf 1089988771796639890) (lf 3244303)) (node (lf 100615985488019) (lf 35737953558553) (lf 977398781112287384) (lf 3318163)) (node (lf 121506572230805) (lf 811075) (lf 15638225063) (lf 119856968712216)) (node (lf 1384611) (lf 14832738507) (lf 1666395641519816754) (lf 16644333688)))) (node (node (node (node (lf 10134560903) (lf 119858981978166) (lf 10134560903) (lf 10134560903)) (lf 7046766631) (lf 122609439694991) (lf 136905641074869)) (node (node (lf 1204243) (lf 15704342624) (lf 1204243) (lf 1204243)) (lf 92487031301390908245950482) (lf 16443416725) (lf 3162419)) (node (lf 101715094462601) (lf 106115288604825) (lf 1810525) (lf 3539315)) (node (lf 1318945) (lf 14430036103) (lf 136904835670185) (lf 128653330300956))) (node (node (node (lf 1138699) (lf 128655343566906) (lf 1138699) (lf 1138699)) (lf 129205167038635) (lf 62128917192721) (lf 1693419988130267192)) (node (node (lf 10182981059645553156114) (lf 136355548954736) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852171285) (lf 118211661586583) (lf 3473729)) (node (lf 50029859659787) (lf 102816283967642) (lf 995415378645057692) (lf 85771570872336)) (node (lf 53330676293661) (lf 15638077641) (lf 15906726093) (lf 128653464518686))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 26941189349391) (lf 102158438020455122562727954) (lf 16376496348)) (node (lf 30238650327047) (lf 101717107957911) (lf 66526426882073) (lf 3342675)) (node (lf 120409073868947) (lf 1417373) (lf 13060772240729089523746) (lf 136349106503696)) (node (lf 864779649745617040) (lf 129207314800843) (lf 7583965233) (lf 14362632278))) (node (node (node (lf 113810124955787) (lf 119861129461846) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446929) (lf 5973385299) (lf 3375385)) (node (lf 118208171532423) (lf 66524816023605) (lf 1794139) (lf 3490145)) (node (lf 14832345237) (lf 1745097) (lf 135255501324486) (lf 128653061865496)) (node (lf 1482921) (lf 15906513101) (lf 133605898215603) (lf 548910))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e613c827f0ff9 0x9e43a282770e95 0x9fe1de838884f3 0x230e21583b5084d) (w 0x1aec345c73b0d15 0x231e39d86ba918b 0x1e02464c8c506d1 0x232e45f88a109ca)) (q (w 0x6cc466c1410309 0x233e44c87c5108a 0x109a468c04f0105 0x19d436148d38886) (w 0x1b0246ac36b0d87 0x235e348836b0ce6 0x1af446cc72d0e55 0x23761b5863f11b7))) (q (q (w 0x15fa46fc1411071 0x13b41c448e18ac2 0x239639686fc91c7 0x19042ad872b8e56) (w 0x23a60d9855a91cf 0x1c9a475c68b0df1 0x1cec37c48ed8e76 0x1abe39d86ae91df)) (q (w 0x156a478c3350df2 0x23b435248f3838e 0x23d61ef851691db 0x168247bc2f105d1) (w 0x11b428b48f98456 0x23f6011842891f7 0x10a447fc3f504fd 0x110c22383889203)))) (q (q (q (w 0xf661ec83889207 0xba2349c6750d25 0x9dc1b54905855e 0x225c29287a0920f) (w 0x242e0a281989213 0x24361b585df0ab5 0x2332487c38b0855 0x244e0d9891181c6)) (q (w 0x66a48ac0cf05d1 0x3cc266491781d6 0x246e0a081869233 0x2404215491d8366) (w 0x6cc0d787549203 0x7bc159800e923f 0x1a7e39a869e8567 0x1332490c2f905a9))) (q (q (w 0x622491c3b5077a 0xad2492c1ad01a6 0x1abc35d49278582 0x179a495c3311253) (w 0x123447f492d8b72 0x24be308860491ff 0x622498c5b90b5d 0x822462c369118a)) (q (w 0xd4441749338632 0x18cc331493586b6 0x24e63ef800e926f 0x1b0449dc7010dfd) (w 0x1aa249fc559127b 0x1aa616c86718ce2 0x1baa4a0c8eb0ab1 0x250e37c86eb8e76))))) (q (q (q (q (w 0x1ac24a2c6730d69 0x252634689478e72 0x20e24a2c9450de1 0x1f8c007494b86a2) (w 0x253649f83688fc7 0x3a3eac7d5001d 0x1f4400747e78fce 0x253e1cc84228fa3)) (q (w 0x146a499c31f1265 0x238a4a8c53507aa 0x24f41b448e389d2 0x1f9c03f887092a7) (w 0xe243f4800e92ab 0x255e39d86a48fd3 0xda24acc8db0c81 0x255c35d495b8d86))) (q (q (w 0xba24afc2d912bb 0x19cc35549618c6e 0x259634882d912c7 0x259e2b785710cbd) (w 0x1a3c4b4c72d0dc9 0x1b824b6c4ab12d7 0x25c6393896f8e76 0x3a4b9c6710d1d)) (q (w 0x3b409247cd8f9a 0xbe44464975861e 0xe224bbc84b103a 0x136441649798a6a) (w 0x1be24bdc821103a 0x19cc348497d92de 0x231e46386e08d23 0x208442782f91149)))) (q (q (q (w 0x19cc37f855892ff 0x1bfe03f81988ce7 0x1f7c104498182b2 0x1b1c1bd47df910a) (w 0x1f042e687b49307 0x261e2e7858c930b 0x19be0fa866f0d31 0x146a34cc6310cc5)) (q (w 0x3940cb498987c2 0x19424c6c1551317 0x15c4301498f8c22 0x25d60e889749323) (w 0xbba4c9c15d0339 0x1f8a4cac1eb03de 0x265e0ae815902aa 0x180a4ccc9470d4d))) (q (q (w 0x15842d8499b8c22 0x267e39c86ec933b 0x116428349a18dc6 0x1894308864c9347) (w 0x269e2c78888934b 0x3324d4c58f101d 0x5fe166849d02fe 0x108c4d5c0510105)) (q (w 0x25b40c449ad8852 0x5fe056817e935f 0x1efa4d8c3e10a2d 0x1efa4d9c7c10b96) (w 0x21224dac7b50ba2 0x26e63fe89b78baa 0x3a4ddc8d70311 0x265400749bd8f92)))))) (q (q (q (q (q (w 0x1f6c00749958c6e 0x26fe16280cc8fb7 0x27063cd8137111d 0x270e2b585710c01) (w 0x119627484650991 0x27162b685710c9d 0x271e07382ad05d1 0x27261de83c30bd9)) (q (w 0x10ac1de83f508a1 0x174c40749cb8852 0x172c40649cd916e 0x204a4e6c9cd0b9e) (w 0x227a4e7c80309b2 0x274e40389d18ba6 0x275612782590b65 0x275e1bf838308a1))) (q (q (w 0xdaa4ecc39d0851 0x1cb438d49db84ea 0x1c5a4eec6b30e37 0x277e35d87178e76) (w 0x3bc4f0c1c9032d 0x2796116828e93c7 0x1c644f3c7390d4d 0x27ae0a2819693d3)) (q (w 0x222a4f6c42d0851 0xd9a4f7c6330c5a 0x1cd433249f18d76 0x27d6305864093e7) (w 0x1c624fbc4e50c81 0xbe442a47198e72 0x18a444549f99176 0x18bc44649fb8c4a)))) (q (q (q (w 0x24fdc9fb1182 0x662332c6670cca 0x199e330814b039a 0x190a4fec02b0851) (w 0x1e124ffc2d911da 0xcd2500c2f705f2 0x8f44094a039252 0xbe43fe4a05908a)) (q (w 0x11141c44a078ff2 0x282e14c83369413 0x27da33ac6750d6d 0x2040cd46b785f6) (w 0x14c02a85b693ef 0x283e1ef842a941b 0x17a42f583bf089d 0x13c02885b69423))) (q (q (w 0x285617c836a9427 0x197a50bc5b90b61 0x16e432f4a198c12 0x287617c87b09437) (w 0x287e31586291039 0x25e2510c2990bf5 0x288e28b89798a62 0xcc2512c15f0a31)) (q (w 0xb3c32f49999332 0x28a614c8332944f 0x179a515c49108ed 0x57419f4a2d8b22) (w 0x28c613785ec945f 0x190236ec7350db9 0x1cd436c4a338c12 0x28d604089bc8db3))))) (q (q (q (q (w 0x13440281571002 0x28de330819b032e 0x245e3308081122d 0x160a51cc5890c85) (w 0x9d43ad4a3b8b12 0x28fe13b8a3d901e 0x216a51ec2791479 0xa40ce4a4185f6)) (q (w 0x11b428e4a438102 0x291e1cc842a948b 0x2926014802d099d 0x1324525c4950711) (w 0x108a491c3fd1246 0x23fc2664a4d8722 0x293e1cd84ce91ff 0x1bb2528c3b70711))) (q (q (w 0x7f419549e793ce 0x2956040842a94a7 0x1ac635887390dc5 0xa4a52bc4df0c81) (w 0x3a149c29503fa 0xb241b742958ece 0x44f986c68ecf 0x7dc00746c786f6)) (q (w 0x27ce03a819883ef 0xcfa52cc2af05dd 0x125c32f4a5b855e 0x297e33a833294bb) (w 0x298643f81390f2d 0x298e3fc82f70ed1 0x155a532c3b70741 0x10fc2ad4a6792a6)))) (q (q (q (w 0x29ae02a842a94d3 0x2462536c07f0335 0x126c300491991c6 0x263e312898e94df) (w 0x1932538c3df0845 0x19422cfc59f09d6 0x1d1a539c64d046a 0x155a53ac7f900ce)) (q (w 0x29e60c28a7791d6 0x181a53dc0d50309 0x1ce43464a7d855e 0xefc1da85848e73) (w 0x2a064a4833494ff 0x146428b805507d1 0xb5c4b981889507 0xb2412c8208950b))) (q (q (w 0x2a1e3288a730cbe 0x17a24acc95906cd 0x163c2f64a898512 0x2a364be855a9517) (w 0x1ce43764a8f8956 0x1ce6313864e8ddb 0x9bc548c5890bd9 0xc0c1b586431527)) (q (w 0x2a5e475855a952b 0x4d40c24a99830e 0x35426d896c9537 0x11841f34a9d94f6) (w 0x7401e4a9f8712 0x133a550c09d0132 0x109a551c5470732 0x155a552c055009a))))))) (q (q (q (q (q (q (w 0x1b6a553c5071286 0x41e9866d0d72 0x2aa615787fa8db7 0x180a555c5bf0b5d) (w 0x17344074aad855e 0x1d40e78192955f 0x258e4b186e69563 0xb5a559c5b9101d)) (q (w 0x2ad60c2897392e6 0x1b9637288e50aad 0x12a4472c96b0311 0x2a5e54b8184956f) (w 0x38c4b6c96d0309 0x2aee1218a5a9573 0x2af610985930b01 0x158455fc6170c01))) (q (q (w 0x2b0e143836e9583 0x1494562c3510f15 0x25661788958958f 0x844564c31305d9) (w 0x1b46368837a9597 0x198a566c1290ed1 0x3d43b44acf8c5e 0x47e08f809495a3)) (q (w 0xb5c2ab88ef0d49 0x23be06981ad0d4b 0x1ff450381b30d49 0x189433146a58ff2) (w 0x2b560cf819695a7 0xaca56bc7010dcd 0x24cc1b74ad98486 0x1ab636286ac9267)))) (q (q (q (w 0x2b6e263802b0991 0x2b761c5842d0845 0x2b7e21380270845 0x17b4570c23506dd) (w 0xcf41224ae38512 0x2b063168ac0867b 0x2b963a2807d0f55 0x2b9e2ac88eb030d)) (q (w 0x1d140a0843f0362 0x3c03f80770f56 0x1f242138adf00c6 0x2b641224ae98ff6) (w 0x14c19e4aeb809e 0x2bb62df8388867b 0x612560c80b1582 0x1bdc3914aef81c6))) (q (q (w 0x2bc61bd860d0d9e 0x1d143b4828d1265 0x6cc0d881ad0ffa 0x24ce40587c9033e) (w 0x2bce37e89690951 0xbba57ac0b705d1 0x194a57bc5870056 0x2be62cb8581044e)) (q (w 0x2bee2cb82130b01 0x2bf630a82a70c05 0xe24246848f150d 0x146a543c5bf0c22) (w 0x100c2e185b7067a 0x1584233838907f2 0x202c5438ac0867b 0x1b2c1bd45c38f92))))) (q (q (q (q (w 0x84c56c82b48d97 0x2bb64058aec950f 0xb400783e30741 0x16842db857f0b02) (w 0x8620fec1fd04a2 0x15fc2c082a7073a 0x2a1a57fc5a10412 0x15842bf8581073a)) (q (w 0x1be42aa4a8783fe 0x1b84574873b085a 0xe2c1ce84a515b2 0x2bfc543822b0b0e) (w 0x16dc407880b0f92 0xb41d04ae98ac2 0x1624580c57f0b02 0x2c162e688009607))) (q (q (w 0x854583c39d0b0d 0x2ba4584c3e3001e 0x203c2298b0515fe 0x124430189cf1006) (w 0x2bb4235846303fa 0x202c2b085c31582 0x67c2ad4ae98f92 0x1cec21681810df2)) (q (w 0x1b8421380530092 0xe742528aeb001e 0x2a1c11585870716 0x2bfc58485610b6e) (w 0x14943c58b050ac2 0x273c30181fd15d2 0x124c248848f1006 0x1f24576846b08c6)))) (q (q (q (w 0x158456084531016 0x161a0fec5c3101e 0xcd247cc57f11f2 0x2b6411d87fb0282) (w 0x10741ce87ab0b6e 0x180c58285610a96 0x1c0435a8aed0922 0x200c4e784a50dce)) (q (w 0x2b0422981fd0976 0x170c47c838b101e 0x2c0a0fec80b0ac2 0x1824007863d15be) (w 0xcf428d860300a6 0xffc201847308da 0x119c1c483f90b6e 0x150c582433d8ac2))) (q (q (w 0x1b8439d8727067a 0x11b440189cf094a 0x114c3e481fd100a 0xe2c409880f1582) (w 0x202c2b085c311f2 0x163c32641fd900e 0x18b42dc81fc867b 0x12ee308865e83fb)) (q (w 0x170e11d83cb0b65 0x1812370c1c70e89 0xdea373c615054e 0xbb43fc46cf8d9e) (w 0x2a1e28f865e8e77 0x18f2560c51f1431 0x281c1b34ad98e56 0x6cc0e38ae495d3)))))) (q (q (q (q (q (w 0x4dc56287fa95cb 0xda43fe4ac58282 0x1ff4146874495d7 0x1bc2576c1b30362) (w 0x58428e46f18e02 0x2c0e1ac87fc95ff 0x1ff2584c0e305ad 0x14c432f4ae995d2)) (q (w 0x16bc02b83e69617 0xc0c5684b0d8b62 0xd9a568c7fd140e 0x2c463218b0f91b6) (w 0x912197c32f0ff5 0x2c4e02b824f0672 0x1ff450381bf1621 0x2c56216855a9623))) (q (q (w 0x181a58bc399098d 0x1f244ce862d1626 0x1f260fe85610b5e 0x61a589c58f0bcd) (w 0xa4173406980d2 0x2c44df4b1985d2 0xae60f782b88163 0x188a10cc1eb0431)) (q (w 0x7c42b146238ae2 0xade0f782b68ac7 0x91a122c1ed0489 0x7bc15a424783da) (w 0x17262b785c8856b 0x25422d0c56d0b41 0x7bc49349518a86 0x26fe2a08a44924f)))) (q (q (q (w 0x28f24a7c547129d 0x1fc51a4a3d86c6 0x29163188a7c946b 0x2a8a19ec6270679) (w 0x18c452c4a7d8c66 0x16362b3858c94b3 0xf4a306c5690c19 0x15a430743d386e6)) (q (w 0xa860f382a08c1f 0xa7214fc1e7053d 0xdd422f429d83ce 0x11761ba845c88bf) (w 0xe3a107c1e5041d 0x7a42af438f86e2 0x157e2b3898683d3 0x26c2232c0e908c9))) (q (q (w 0x151c52749878a86 0x290e2a58a429363 0x29b22cfc6290b3d 0x3c45654a4f8a96) (w 0x2a8e3158afa94db 0x2be247ac54311e9 0xdcc36d4acb8c4e 0x19ae33580008db7)) (q (w 0x2336c66d0001 0x1a540fa40018cd2 0x7d634b81f48cd3 0xdea34ac6c906f5) (w 0x1b5c1d9437b8d9a 0x175e38885d68767 0x19e2340c72d0d01 0x1c541d946798e2a))))) (q (q (q (q (w 0x1a0e38086828767 0x1a12344c7010d11 0x1cd438246858d8a 0x1b1639a86d28d2f) (w 0x1c1a34dc7350d35 0x1cdc34a46c98e6e 0x639280008d2b 0xdea365c7250d95)) (q (w 0x1bdc335437b8e26 0x1b3637b86ce8cd7 0x19b2351c6b90d45 0x7ac007466d8d72) (w 0x7ee0fd800e83d7 0x3a0f8c1f1001d 0x7b400741e383c6 0x7be0f7800e83db))) (q (q (w 0x3a0fcc1f9001d 0x1ea400746b98fae 0x1b4e3f9800e8d9f 0x3a36bc7f1001d) (w 0x1fdc00746f78f12 0x1c163f6800e8e03 0x822007c743001d 0x2c1044007800e)) (q (w 0x3600682088017 0x7a62b2837703d1 0x2a72104c56b0ac5 0xe2c2114563835a) (w 0x1c1e16f89268acb 0x1c46005800703dd 0x91a389c4030bd5 0x2ec123c33f049e)))) (q (q (q (w 0x1bb40c347158012 0x1a8633586a08e4b 0x1cb632089710951 0x29ba39ac13715dd) (w 0x12443034737891e 0x61c3d547438c06 0x1ea602883ea8f13 0x17223ebc4290846)) (q (w 0x36c33645c984b2 0xcf23f6c18901c2 0x3dc0f847f18c26 0x2dc23a47f381fa) (w 0x29be05e84748fef 0x236e1b588db0c85 0x17ac2f3826f0b12 0x3400389bc953b))) (q (q (w 0x114c3024af98016 0xcaa58dc29715f7 0x2c7652c82e90426 0xba258fc13714f5) (w 0xb9a590c2b101ee 0x23da591c64f0aee 0x38c4dd48f7852e 0x2c9e1cf84ce964b)) (q (w 0x1cb2594c6c306cd 0xc8457c472d81ae 0x141a595c80b0636 0x28d40cc4b2d8dda) (w 0x2cc60c287aa965f 0xbc456883031599 0x35c2544acd8ffa 0x245614b891495a3)))))))) (q (q (q (q (q (q (q (w 0x1fe2396c2fb0e59 0x17d2599c72d0c6a 0x1b343874b358c12 0x2ce62dc8b0c966f) (w 0x198a59dcb290dd1 0x1444de4b3d8c6a 0x2d0603c819a967f 0x146405980551379)) (q (w 0x2d0e2648adb0a2e 0x2b7c4de4b4588c2 0x2a525a3c515154a 0x1a3c34588d90d76) (w 0x2b861188ae09693 0x2d2e0ad81571379 0x197c2e082c915f1 0x202c30d8a730ca2))) (q (q (w 0x17262e4865e969b 0x4c428c4b4f8c36 0x2d4e30d865e96a3 0x188a5aac5bd0bd1) (w 0x9c2674623859e 0x18f42c485e696af 0x2d6628286ef11b2 0x1ff2311c6230cbd)) (q (w 0x2d760d98b5b86b6 0x16ba582cb05101d 0x1b841b44b5f87ee 0x17a42f3826f0896) (w 0x2d862e8880c8dc3 0x9142d84b639002 0x1e2c2fe8ac706be 0x2d625b2c525150e)))) (q (q (q (w 0xf745b283cb07ea 0x114c2b08b0d0b5e 0x204c5b181fd0f92 0x2c325acc811100a) (w 0x7f42b08a1b16be 0x2d6430485d1101a 0x23ca5acc8111002 0x112c36087451276)) (q (w 0x2be2370c5e70dc2 0x10b437048f39016 0x1ff447985930bce 0x2a1c30c835b06be) (w 0x2be6292878b0b8a 0x1ff45b1c1bf14cd 0x9bc12988f306aa 0x179c2f5878b0b26))) (q (q (w 0x171432f83fd0a7a 0x2d9e1e7850496cb 0x23ca5accb591609 0x179c50d85930c32) (w 0x16c41fa83f7047e 0x2da60fe8b0d0b5e 0x113a5b5c5b916c1 0x164c2f485e70516)) (q (w 0x18841c1835f11e6 0x2a1c311878b16db 0x2dac2f8851f0a4a 0x15525b7c8071002) (w 0x1bec2528b71881a 0x2dce377899f12d2 0x10442aa897d0949 0x10465b985050816))))) (q (q (q (q (w 0x200c22c8b0516de 0x198a5b7c801100e 0x188a5b9c7ab0a92 0x20342dc8a1b16da) (w 0x1e2c2e6880f0ba2 0x2004403851f0a4a 0x8842c64b758be2 0x190c1668acc8443)) (q (w 0xa34142858911e6 0x17ac2f387450516 0x1bec2aa842d0866 0x203c377899f11b2) (w 0x2b145b942cd8b9a 0x23ca5bcc50716ef 0x94c5668b7b9512 0x286c311849f0c42))) (q (q (w 0x2df62dc85e91026 0x113c24e828d1599 0x179c5be83fd0712 0x18f432085890bd2) (w 0x2df62dc88131016 0x71426480ef0ed1 0xa343d587fd0a92 0x10cc2f5874515da)) (q (w 0x2dfe2aa8557085a 0x1ff42a481bf0f11 0xd441a386630f16 0x16cc11d83370ff6) (w 0x2df41e584130be6 0x1a4c33a88d90a12 0x2dfc38186fd16ee 0x16e41668b7908a6)))) (q (q (q (w 0x173440785d1101a 0x20044038b6f16ea 0x1042166c8130be2 0x18cc4018b6f88b2) (w 0x201c5ac82cd16ea 0x1ff2166c8051002 0x127c1ad8acd06ce 0x147c4098a870c46)) (q (w 0x18fa5acc5250f16 0x2b3446c821b0b1a 0xd6c1af86bd11e6 0x28645ac849f0c42) (w 0x20342dc8a1b0c46 0x1c342e685d1101e 0x153c29286950f16 0x1ffc404851f0a46))) (q (q (w 0x17c427084e3139e 0x3bc2644acd9026 0x14f41c44b598a92 0x2d6c3c54b758a76) (w 0x2df60d381b316ef 0x1d14137828d15d5 0x10b42198b7f8bd6 0xc7c4794b818ab2)) (q (w 0x2dca5c1c35506de 0x61a5c2c63316fa 0x1a4c56285090826 0x2e1e37c86eb0e06) (w 0x1eaa5b9c63316e6 0x14242298ac516b2 0x1aec20586eb0a0a 0x2e145b98b810ab2)))))) (q (q (q (q (q (w 0x203c40686330b72 0x200456685cd0ba2 0x13943b489cf100a 0xf2c2824acd9026) (w 0x1f242b084530b5e 0x2e1612985ea9703 0x16bc1ee83f5048a 0x7f45868b690b62)) (q (w 0x1744407880d0ac2 0x20445b4c8010b9a 0x201c1668acd1713 0x2b261098ac8859b) (w 0xbaa52ec49514b9 0xb0c1aa8b1101ea 0x23cc27a86330592 0x15dc12685890b26))) (q (q (w 0x16bc2d985eb0bce 0x14f41fb83fd0f16 0x29741c4862309fa 0x17c45b585d1101a) (w 0x134440988071016 0x2c4614288f2959b 0x2b345c44b8b8516 0xb361668b051002)) (q (w 0xd9a566ca5d0c45 0x5144de4b05838a 0x2d765ae87aa9713 0x2dc23c4b8d8a92) (w 0x2e345c7c4cd098e 0x188c319853f072a 0xb342dc837d06fe 0x15fa5c6c9cf09a2)))) (q (q (q (w 0xe543198b918b22 0x1eac56280689727 0x11343a28b8f0a92 0x164438185e70d26) (w 0xb342ac837f072a 0x134427f8409171a 0x1a62dc89cf0c66 0x1a40cf8b730ab1)) (q (w 0x174440689cf0be2 0x4dc392850880d3 0x7540e7878b0f56 0x179c3a28591059a) (w 0x154c205840f0866 0x10242dc8069085a 0x20342e6880f09fe 0x204c27287690ba2))) (q (q (w 0x154e49987aa80d3 0x2dca392c0f50431 0x18cc5ac87ab16fa 0x73c0e8828e9267) (w 0x16cc3d58231049a 0xfdc5c385eb0bce 0xb34311819f07fa 0x24cc27688e309d2)) (q (w 0x17c427f84091016 0x1be43758b7908a6 0x173440785b90c66 0x1e2a499c5d1101a) (w 0x6e45bb4b5986b6 0x1da45b98b79838a 0x164416649339266 0x155c216819f0bce))))) (q (q (q (q (w 0x102449985b90aaa 0x20342e6880f09fe 0x1a45b788030ba2 0xb362c985e680d3) (w 0x188c32f837f16d9 0x1e2c2e8880d0b72 0x203c034851f0a4a 0x1a620485f10b9a)) (q (w 0x23ca499c5611725 0x179a5b6c31f0632 0x2da25b9c3b9076a 0x2abc27f84091266) (w 0x20444e785d1101a 0xefc2f44b6980d2 0x3bc2664b878bd6 0x940108096971b))) (q (q (w 0x10cc0cf85870e8a 0x26f42aa8557073e 0xf741fd83f50df6 0x15845c085af133e) (w 0x1f2423184710712 0x2da45b5862f1016 0x173440780691022 0x173440788111266)) (q (w 0x2aca1fdcb6100d2 0x2c3237dcb610b9a 0x10243e4837d0ac2 0x1044229881109fe) (w 0xfec40186fb16c2 0x16ba1fdcb6900d2 0xaf430644118ac2 0x118c30042bd8c86)))) (q (q (q (w 0x18f2306c62f0c2e 0x158459c42bd857a 0x102457c85d1101a 0x1734407881109fe) (w 0x1a61fd806916d2 0xa9c1fdc6190c05 0x2ace10982ec8df7 0x179c2f48b8b089d)) (q (w 0x1624311837f0706 0x197c30482cf0c7a 0xa345c14af99026 0x6fc0de87fd0e8a) (w 0x2da65bc8769033e 0x18b40fe859111c1 0x164c5b988e096d7 0x185c1ed88f30712))) (q (q (w 0x2674208824f059e 0x18b440585b90cbe 0xe2423387c89707 0x147c5c14b8b9016) (w 0x2dfa5cac5d1101a 0x154621684330aa2 0x156c0df8b0316d1 0x1b2c37a852d0aa2)) (q (w 0x17a2296c7ff1012 0xecc479858904a6 0x49c09480310466 0x1da41c684ab019e) (w 0x10bc2ad819f16f2 0x15140a58518871b 0x1e2c2ad8b7d0f56 0xe34296852b07e2))))))) (q (q (q (q (q (q (w 0x1cc4361896f1276 0x124439987270e5e 0x2be41678497093e 0x10242dc865f0c46) (w 0x20144e788030a3e 0x18f41108640871b 0x26f2110c6950e1a 0x65c0288079016e)) (q (w 0xece0cc85190a36 0x17444068b950719 0x188a1c6c069100a 0xe3423e85b91706) (w 0x1a440285d1101a 0xa1c479438d8a3e 0x10be1ac836f06aa 0x6fc0de87fd0e8a))) (q (q (w 0xd74479447d833e 0x14b631a82e8893f 0x17e414b82d30ff2 0x2aba2a8c2f1019e) (w 0x24cc3e4438d871a 0xf6c2d7469588da 0x125c5a2470d8b76 0x15042dc8a1b0c46)) (q (w 0x203431986950e5f 0x20142e685d1101e 0xe361c6851f00d2 0x11f43fe8b6d0ed1) (w 0x2c9a23ec1bf0372 0x18bc5a146958206 0x2c42593c54108da 0x24b42f587450b26)))) (q (q (q (w 0x24ec2aa842d0866 0x2be431186210e62 0x174440685b91436 0x17342f8880f0812) (w 0xd545bd4621871a 0x9bc1298a670ffa 0x15462a884a895f3 0x11343a281bd15f1)) (q (w 0x16445c3878b125a 0x20342dc89790a72 0x1a4402880b0ba2 0x18841c685cd101e) (w 0x10441ed8b8a8c43 0x18b44708b6b0b22 0x17445c1880c95f3 0x173440786211022))) (q (q (w 0x1d125a1c069100a 0x67c024804f012e 0x15542ab89bd0866 0x1bf41dd83b5072e) (w 0x10442db896903fa 0x114c239850f094a 0x2dca024c38b0ac2 0x2d0c02487c90b72)) (q (w 0x200c2e8880d15f2 0x20441c685cd101e 0x12603488050c42 0x1244028541126d) (w 0x24f42ab404980d2 0x894392438d86ce 0x2e1c48c84cd0b0a 0x25e429a83950b22))))) (q (q (q (q (w 0x150440586330e5e 0x273c2688b610b72 0x204c02484e50ed2 0x25e21cbc069100a) (w 0x18bc59384c7072a 0x1344405839708da 0x1a440289cf0a82 0xba2024caaf0092)) (q (w 0x3944de40698626 0x188634e820e872f 0x1602392c62d0cc5 0x155a1dcc5870772) (w 0xfdc586472f95e6 0x133248cc5610822 0xada579c633073e 0x2c9e19f8af98586))) (q (q (w 0x2d0e218892d101d 0x24b25b5c9410309 0xdaa5b6c3bd0786 0x2ec23b4b7b8d76) (w 0x2f438a4b7f8a36 0x2e0e31688e08e2b 0x5fe096817f025d 0xdfc3198395171d)) (q (w 0x2e562c8892c9717 0x2e5e31882af05cd 0x2e562e88b951019 0x332482c2f11209) (w 0x2b6096812f015a 0x2e562e68b95101d 0x198a024c049100d 0x14cc1c44b998c4e)))) (q (q (q (w 0xa341b745338a6e 0x1eac2a28b989737 0x1225cec8050092 0x16644964b9f9732) (w 0x2e862168431101e 0x15140a581cb0765 0x15fc01682188767 0xb0415c402d8b02)) (q (w 0x85c5d1c2ef05da 0x13442ad4ba581fa 0x11f40df8b02974f 0x8b4588844e88fb) (w 0x16ba581c5e90bce 0x139c1c44b118b76 0x16542bf4ba989d6 0x2eb614c87fa9757))) (q (q (w 0x2ebe2bf83b71601 0x2ec627984f10711 0x2d462298b5115dd 0x9fe24a83fd04fd) (w 0x194c129822d11e5 0x286c2c785e90c3a 0x145a5d9c6270b72 0x2ecc5574b7f96fe)) (q (w 0x256c3fe4bb58092 0x23cc2ad8a890e06 0x2df41378253085a 0x163c2f485e70c3a) (w 0x2ede26885b91436 0x201c0248bb5155e 0xa0c3fe4bb5973a 0x9bc116836b11e6)))))) (q (q (q (q (q (w 0x2abc5dcc2f1170e 0x1934329861d0cae 0x202c4bc85950c4e 0x9fc5ca4bbb8092) (w 0x1c0c3618bbb1016 0x2e843c581a70ab2 0x2ed428f89790a72 0x201c40280491016)) (q (w 0x53c28c4b95973a 0x1874185864e973b 0x2e565ca8b609743 0x198a555c3db1555) (w 0x3545474bb58a82 0xab41774bbb835a 0x2efe1858650977b 0x2ee259ac1e91669))) (q (q (w 0x1ff40e38559127a 0x23cc22682830e8a 0x8b421683fd1606 0x179c28f86530c3a) (w 0x2ecc2c7833d0bd2 0x189c40384090b72 0x29cc24f4b038092 0x2c0e5818aae893f)) (q (w 0x189c2cb83150ca5 0x17a411686529767 0x24b25dcc5b90b36 0x9341474bc18b12) (w 0x26a62e689a89787 0x23ca339c42d0ce5 0x2d825e2c35d06be 0x4045984b039606)))) (q (q (q (w 0x2f143c54b31819e 0xd7c3c54bc78a4a 0x26a40244bc98a4a 0x24b413f8bb69797) (w 0x12440585cd101e 0x2d0a5dbcbcb1606 0xac5324b43885a 0xe2437087fc94cb)) (q (w 0x2db42dc8a5d06b6 0x14943c584d11016 0x15244018b6f155e 0x2e545db8b430f56) (w 0x2f2c58184d11022 0x12d42bf46e1973e 0x2e7c3708209175e 0x12420486271796))) (q (q (w 0x1f22370c8071606 0x15841db8baf0962 0x18545df44b191c2 0x2b2c0164aaf8c4a) (w 0x2d0e23986069607 0x145a5b7c93d0ab5 0x156a5cac40307f2 0xff41c44b9f9276)) (q (w 0x2efe18b8650976f 0x2f2e30a82a90c09 0x189420489a90961 0x12c65b086e10092) (w 0x2d8625d83510a7d 0x12c430889a90c99 0x12602486e10c4a 0x12c61c485c50975))))) (q (q (q (q (w 0x1b863008a6f0c05 0x9122b2c3cb0ac9 0x72c0cc404f809e 0x1eac3c58a6f80fa) (w 0x2f3609881410272 0x1bac25285650a09 0x163c4e6456592de 0x2f461cc857e979f)) (q (w 0x52c5e9c07d0331 0x70c3d5878b0e8a 0x2f560cf81ad0372 0x1e225ebc48d11e9) (w 0x2dfa5ecc063146a 0x9fc50d4bdb87aa 0x1b541bc838e97bb 0x29e053866d0db6))) (q (q (w 0x141428380190086 0x1e221bcc4a9094a 0x114c28e81311696 0x2b7c1c58063094a) (w 0x91236dc423084e 0x23f4266478984a2 0x14ec5a648fd8736 0x1ec03b89bc97bf)) (q (w 0x260c36c83d297c3 0x17ec15d860e87a7 0x186c1c4460f8bea 0xcf43648b348db3) (w 0x183a2ebc80f0bae 0x1b34390870903d2 0x6405346c986f6 0x10e02184a50952)))) (q (q (q (w 0x29e2de82850bd5 0x1c2624d849111e9 0x2c0a390c4db15a1 0xe22568c653062e) (w 0xe0c5ed4b35969e 0x25e45a98388969f 0x23f459f842896a7 0x1fb259fc399129e)) (q (w 0x2f62099c1870266 0x14cc28d47ed8262 0x1eac29c83b297b7 0x6fc0d987450f16) (w 0x39451a4be3838e 0x129400c838e97cb 0x2dc266438f8952 0x2cfe58b8399167e))) (q (q (w 0x2f9e1c485bf0c45 0x13d21bcc45906f1 0x2fa62dc8b6d14ba 0x108a5ebc49517ad) (w 0x2dfc27a827f0726 0x243a5f5c3df17ae 0x2ec4eb84a517c2 0x23d428d8be708a6)) (q (w 0x2f861ef880b12f2 0x2fb638489791435 0x2fbe32185dd06d5 0x1fb2588c3d71621) (w 0xf7c47a851b08de 0x146c05d8b4697e3 0x25e45a3c3df11ea 0x20141ef84230726))))))))) (q (q (q (q (q (q (q (q (w 0x12945ec890e97e7 0x146c22981310176 0x29f2487c3df11ea 0x26f410c846101f6) (w 0xf541f080250712 0x2cfc4a784290786 0x2cfe11583991016 0x178431e89791431)) (q (w 0x155a5fac80b0b12 0xd54479472b8e56 0x2b8e5718bf786b2 0x2fda217c1d9085d) (w 0x2fee2178bf9863e 0x65c09480af1469 0x155a5fec1d10336 0x1cc4402893b17aa))) (q (q (w 0x200459986b708b2 0x4c40c34b338092 0x74428e8bff8f56 0x10ac0bf845300c6) (w 0x2f841c983c10aa2 0xbc440886db121e 0x6f45ac4c0187be 0x10bc3a28c0116b3)) (q (w 0x20141788a0717d6 0x1c5c46c83790c82 0x1bf4349896f0dd6 0x1ffc40587030df2) (w 0x168c02488010f8e 0x18d43fc8b330ed2 0x198c49b8803139e 0x201c4088b991026)))) (q (q (q (w 0x1bac1bc8bf29667 0x176c31e872712de 0x202c5998555085a 0x12440087c70ffe) (w 0x273c40788030b46 0x20445cc8813126e 0x17cc16b4b33900e 0x35c17d872117e7)) (q (w 0x1be44b787030d5a 0x300e07181889803 0x5fc03181d10f56 0x2f841c983c10856) (w 0x5fe1ef86db121e 0x281c5fd874516b2 0x1fe4409880705e2 0x2fe40bf4be18c6a))) (q (q (w 0x124400836b0ffa 0x2fec5ac874482ff 0x2fe45f187fc97f3 0x2f8432185dd02fe) (w 0x20145f58c010ed2 0x25bc37588d906f2 0x1be437e86c30d26 0x1f1c3ff880b0e06)) (q (w 0x204440980491002 0x2e6449b89cf1006 0x1fe440785a3100e 0x15920bfc6630c6a) (w 0x2014393856588b2 0x2f8617d8bd50c86 0x66448b8147072d 0x2b943c587ab0336))))) (q (q (q (q (w 0x2fec3fe81bf0366 0x176c3a28be10ed2 0x15540cf842d087e 0x1fe4599817f0aae) (w 0x124400880f0c6a 0x200c33188111026 0x201c5cc8937139e 0x18f42168bc082ff)) (q (w 0xe5e37c87270aaa 0xe245f683791009 0x16244968441088a 0x202c37e88d90c7a) (w 0x168c40087c70ffe 0x20441cb86eb12de 0x275451b85529667 0x108c1c584ab019e))) (q (q (w 0x67c400880507be 0x155421685650aa7 0xe5c4b78b330aae 0xe5e40880491002) (w 0x1bac4b785a306f1 0x11142a986da8acb 0x159440283df12f2 0x1c0c37c869312de)) (q (w 0x20043e387ff1016 0x2da43c545539022 0x17ac1188253178a 0x155c2aa842d125a) (w 0x18242dc8a1b0aa6 0x204c024817f072e 0x24dc4e788030cc6 0x281a0bfc8071732)))) (q (q (q (w 0x2fda1cbc2f1085e 0x2d2a2a9c5ed0512 0x2bbc3d581d1122e 0x11144bc85190262) (w 0x2d6436dc80b0aa6 0x15442298459100a 0x281c3b4842f0e8a 0x190435b858905e2)) (q (w 0x1a4c02488010c7a 0x236438b896f0e06 0x1be431a87f90dfa 0x260c1d38642885f) (w 0xf442fd866505a6 0x6406e85a5079a 0x116425284a90a0a 0x3762c98bf68033))) (q (q (w 0x33c0718bfd0f55 0x114c1c484a9091a 0x154c36d8441088a 0x202c1788a0701ba) (w 0x17ea06ec6350ff2 0xcc422982d38b4e 0xd1c3fd82990db6 0x190c2c483670ffa)) (q (w 0x1fe4024880101ba 0x281a06ec80d0c6a 0x39459743cd95c6 0x1eac3c58a370296) (w 0x17b42e38aed16d2 0xf3432185890bce 0xf360cf88051002 0x1d140de81c716ed)))))) (q (q (q (q (q (w 0x201406e83cd0892 0x182c60087690032 0x236431a87f9085e 0x19d44b786eb0e2e) (w 0x1be437e86c30d26 0x1f1c3ff88090e06 0x273440680491002 0x245c02a8b888033)) (q (w 0x1e2c3d584270332 0x1ff40df81b315ca 0x2de4216876915c6 0x642ab8555033e) (w 0x124400817f139a 0x200c33188131022 0x201c5cc8937139e 0x376216892c8033))) (q (q (w 0x8620bfc1fd1701 0xfdc52543cd804a 0x23841c9817e87a3 0x16242c2417f8b12) (w 0x66c5be87aa885f 0x2aea2a8c19f019e 0xf8c213455382c2 0x169e30986008b4b)) (q (w 0x179a305c3d711a5 0x11042c7894f07f2 0x234e1eb84228db7 0x2932470c4411411) (w 0x29741c44a09888a 0x1c0a51bc5b916da 0x1ea421448d591aa 0x6623d4c399129e)))) (q (q (q (w 0x1fe2526c42b00aa 0x164c5444a5d95de 0x2aa655487f89577 0x1fe417d83970ed1) (w 0x2b8e1a38ae8872f 0xde200cc7250031 0x155c37c896f0dd6 0xf4e09f83d286f3)) (q (w 0x1984568c58f15a1 0x19842b08ad095d3 0x141c1f683d295a3 0xd1435243d38a0a) (w 0x1e2c15787f901c6 0xa5c0a081370ff6 0x1bac562850687db 0x1bbc38d86c88d4b))) (q (q (w 0x1be42ac843707a6 0xde426b84d30d4a 0x1f1c3ff88090b46 0x18e440784590092) (w 0xf4c4e7837887a7 0x1f1c3ff89cd0b46 0x1be21e9c8030092 0x175a21bc5570aca)) (q (w 0x168c40880490e2e 0x15962c7892c89a7 0x134c37c8559085a 0x10dc26889cf0bb2) (w 0x116402487c70ffe 0x2a9a21bc8031022 0x1b3439144d3958a 0x136c57487688baf))))) (q (q (q (q (w 0x82426984d1139e 0x204422c83d3086e 0x152c3d585471006 0x1244008543100a) (w 0x2a9c021850487a7 0x168c2b0860108a6 0x155c37c86eb12de 0x1f1c3ff86110087)) (q (w 0x5fc31e44378092 0x1f1c3ff80430c12 0x1be437580491002 0x204c2ab86fd11b2) (w 0xf4c4028803086e 0x12440085470a86 0x93c4ce40438cc2 0x29cc18e88f30b82))) (q (q (w 0x136c30887690ca2 0x198402184d1139e 0x12440085471006 0x10e403801907a6) (w 0x2334554417f939a 0x10de14b80d511de 0x35421b8afb0951 0x2d941788bb10ed2)) (q (w 0x1a4c4b7864d0e72 0x155c38186f9179e 0x193221bc6111016 0x184421b84d1179e) (w 0x16a4157832e886f 0xfb457785090ff2 0xbc4519432f852e 0x33c22982e90c0a)))) (q (q (q (w 0x2bbc0c285070ff2 0x1bac46c832f158a 0x1be437e86930cea 0x204c4e785570e06) (w 0x5fc021880d086e 0x200c330880707a6 0x20142a587ab0a8e 0x12440080190a86)) (q (w 0x642a587ab16fa 0x6640380491002 0x27b2021c4d90ab5 0x25bc487417f8716) (w 0x156c38186f90d26 0x147c5a3842d100e 0x12440085430032 0x18f41d58220865f))) (q (q (w 0x88637c87270ab6 0x2e721e9c217160d 0xe742c243ed88e6 0x123423c4437842e) (w 0x17662a3866289a7 0x1a9602488010c66 0x2c5a3e3cac5030d 0x18cc2a384cd016e)) (q (w 0x1a9440148ef8732 0x243e11285848d4b 0x28ce2488497162d 0x2aa605d80b314f9) (w 0x18c03e87c70f55 0x16c41f182448f8f 0x16e45e48ac70b5e 0x2bee2cb8bc695db))))))) (q (q (q (q (q (q (w 0x17d45318b290e3d 0xd6c30482130ffa 0x15742d58a87178a 0x2ec457d857f0b0a) (w 0x189c292878b1016 0x23cc114858494c7 0xe2430e85950792 0x2f245318bdf093e)) (q (w 0x14943c5880b0c4e 0x15fc1e188f88793 0x142c5e68278893f 0x1be436186eb06d2) (w 0x2f1a543c7fd0e06 0x16ac2c3857f0456 0x18f257dc51f0c46 0x1b0c39483690bba))) (q (q (w 0x17d43fe871f0e32 0x15742d58a1906b6 0x202c57d837f11f2 0x64292878b0a3e) (w 0x20443528459100e 0x1776409880f100a 0x2a414e8bcd0e89 0x17ec53482ff05f2)) (q (w 0x1c6437e890d0a16 0x1b8c4b486c3133e 0x1b140f4838f0dd2 0x1b444c186a30d2e) (w 0x12440087ff1012 0x10ec2ad429d88b2 0x1fec3fe8a87053a 0x1244008ac706b6)))) (q (q (q (w 0x14943c585210a46 0x168c22c88070032 0x1a8e56c855a853b 0xf5c1e4829d1025) (w 0x201c00c84230796 0x201440886a508b2 0xa7640780491002 0x2f24563804f0b65)) (q (w 0x12645ff8180809f 0x244047807d169a 0x13c2df84510712 0x147c405842b00c6) (w 0x13e40385250f16 0xfd45318bdf0711 0x189c36483a3009e 0x1ffc404880b0c72))) (q (q (w 0x14943c585210a46 0x20042d188070032 0x1b141c7404f8092 0x18d42ee40919306) (w 0x1f1c1ad842b140e 0x147c4058be713ae 0xe8c40085250f16 0x25bc048858b0c86)) (q (w 0x12400c85230a42 0x204c40788090ffe 0x1a4c37c8717009e 0x201435284590e06) (w 0x156c37e88d91022 0x13e403829d085a 0x177c14ec35b15d5 0x1b0c37e855b0793))))) (q (q (q (q (w 0xe2c25286e912d2 0x64292878b009e 0x20443528459100e 0x1c72027c80f100a) (w 0x1b24048858b95ae 0x1b2630485f88bbb 0x1ca61768213178d 0x38c3b487f9062e)) (q (w 0x25bc25480cf01aa 0x177421d855b0df2 0x148c3ff88090c72 0x17762d184590a42) (w 0x1fe432182f10e51 0x24406780e3074e 0x25bc46c84a9094a 0x1ffc40486f90dfa))) (q (q (w 0xf22394c5210a46 0x10ec04886e90d86 0x177440987290ab6 0x13c330854b0f56) (w 0x20043ff8809101e 0x1e2c29085230092 0x116440380190a4a 0x13e40288110d4a)) (q (w 0x1b0c1e4c26f0539 0x17d42c9871f0bd2 0x286c2ae8609178a 0x147c0278aed0b72) (w 0x201c00c85250f16 0x201440886a508b2 0x862027c0491002 0x89412a88f31742)))) (q (q (q (w 0x156c21685ed0bce 0xe7425289690dfa 0x163c2bf85810716 0x171431145dd8c4e) (w 0x164c51847c78706 0x1ba43618bc7053a 0x1f1c3eb838b094a 0x1774292878b0a3e)) (q (w 0x13c1048019139a 0x1a94408880508b2 0xa760248801100e 0x18d42c382131789) (w 0xe9c321835b140e 0x236425280910716 0x156c37c86fd12de 0x204c3ff8809085a))) (q (q (w 0x2f121d3c8010bba 0x2436292878b0b26 0x17b42c08225178d 0xe9c14e8661121a) (w 0x14842918049139a 0x201c00c85250f16 0x201440886a508b2 0x194a027c04f0412)) (q (w 0xa763138597064a 0x1da44038019178e 0x13c26889cf09b6 0x201c40286a50946) (w 0x1be45d38af2809f 0x2fc44de868b0046 0x11bc28d842b009a 0x2d1c47a83df085a)))))) (q (q (q (q (q (w 0x150c00c851f100e 0xe9e02488010732 0x29240988b310431 0x18cc2a1851914fa) (w 0x25443f6842a8d4b 0x1184237838907aa 0xe642a1880b0d4a 0x26f4026842a8d4b)) (q (w 0xe2401483d512a2 0x13445a288ef099a 0x1a9434586f90ab6 0x2cfc115842d077e) (w 0xe9c1048bd10b0e 0x201c40586330732 0x13c2a180190a3e 0x2d321d3c0491002))) (q (q (w 0x2dfc26889cf0c4e 0x147c40383df065e 0x12440085430032 0xcbe1d38803009e) (w 0x198a352c3931755 0x12440087ed8a86 0x55c3d549bd809e 0x18c0988bd9030e)) (q (w 0x2b8c19987fa940f 0x172c1f882210be6 0x251c35d86f90ab6 0x1ffc404868d0d16) (w 0x115c197880d100e 0x4c440883a71006 0x6428f84530a32 0x13c02488010a86)))) (q (q (q (w 0x26f431388130c6a 0x156c52f87028443 0x1fec2148299085a 0x1eac5a5815d073a) (w 0x1fe41108aef140e 0x200c40389bd0c6a 0x14640988811074e 0x150c00c851f08a6)) (q (w 0x88602780491002 0xe8c29585290121 0x11a40e483890f16 0x1da43d58a35032e) (w 0x1c8428c80cf01c6 0x1a2c4b78a070952 0x147c3ff88091016 0x86250cc8010a86))) (q (q (w 0x160c2f68a63844a 0x20423483890b22 0x146460187ab146a 0x10a4031880b140e) (w 0x1fe42a1842307aa 0xa6416983309017 0xb4e3fc8ae30ff6 0x202c34689470e32)) (q (w 0x1fe44e68a190d76 0x26f431386351026 0x201c214842307aa 0x13c2a180190a3e) (w 0xe9c40180491002 0x2044197880d0412 0x2cf416947fb8442 0x1c644e685dd1026))))) (q (q (q (q (w 0x1ba437186c30cea 0x201c3fd838b094a 0x124400804f0a86 0x203410483a71006) (w 0x1fee1108811065e 0x2fd42bf863505a5 0xe2c2ee84451026 0x1c5c46c84a5139a)) (q (w 0x1bf4361867512de 0x10b42ad87030df2 0x200402788070ff6 0x8241d388030092) (w 0x884408832f101a 0x8845cc89ce8443 0x13c2a18807074e 0x23ca027c0491002))) (q (q (w 0xee4163857f0456 0x1f2430386010726 0x1a940fe42218ac2 0x156a0fec5610976) (w 0x1bf439382bd0bb6 0x1b344b4896f0e46 0x111449640918122 0x17f45e287c90b3a)) (q (w 0x1e2c28f8aed1436 0x10ec04842d38a4a 0x114c40987290ab6 0x1ffc404822103fa) (w 0x148429185f10a3e 0x13c169880f1792 0x12440088070032 0x151c2a588030f56)))) (q (q (q (w 0x12440088050cc6 0x1cea048c04f0c5a 0x8b40c28aef019e 0x17b45e38ac5044a) (w 0x84c52e41fd921a 0x106c2c28bc7158a 0x1eac2a3880303fa 0x17b20fec90d0a96)) (q (w 0x1be42ad842d0792 0x24340fe868b0d76 0x64292878b139a 0x198c0248801100e) (w 0x13c31688050122 0x18445398bc68123 0x7f42ec89ce83fb 0x64027880509a2))) (q (q (w 0x12440088070122 0x18bc31289ce83fb 0x13c403809103fa 0x18b402488010fda) (w 0x2f940cb404f809e 0x1eac331814b0cce 0x67c0e381b10ffa 0x2462a18bd50ed2)) (q (w 0x15440a5c4590951 0x2b945ad41fd9006 0x1d140e38b5a8443 0xcbe2a58b5c85a7) (w 0x7f6331863303f9 0x2eb21d3c8e31719 0xe5c2a882d7158e 0x1ba440987f90d5a)))))))) (q (q (q (q (q (q (q (w 0x198c0fe8b990c6a 0x14943c5832f0a9e 0x2004403804f0032 0x12440082210092) (w 0x64292878b009e 0x5140ca41fd900e 0x20140fe88108443 0x2014292878b05a6)) (q (w 0x7f6403804f0032 0x1c92169c4590949 0x14943c5804f065e 0x1244008019100e) (w 0x1ff20fec80503fa 0xecc3d581b317f6 0x20042a18bd50ed2 0x7f423e878b0092))) (q (q (w 0x201c00c851f009e 0x6404887448033 0x20040fe847d0f16 0x6602788070092) (w 0x12606a8459156d 0x12b2027c0f7032d 0x1f5a048c5051342 0x7f61be83b716da)) (q (w 0x1932197c61d0ca1 0x2a121cbc65f04fe 0x163c2bf43b381a6 0x197c32485e68793) (w 0x18ac331443b8b8a 0x153e076819a88fb 0x66a2a8c5610c05 0x4e428345dd80fa)))) (q (q (q (w 0x192631586528bfb 0x199e01480b703d5 0x1e32394c39b0999 0x206a39dc52506a2) (w 0x1f323a2c8270ba2 0x6fc410478b828a 0x1fee2e787f88f93 0x16da400c3031059)) (q (w 0x123448048058ac2 0x26c41cd84cd1013 0x1e2e0a3878a9017 0xcfa406c1bd1041) (w 0xc0c1c648138486 0x4f4336490d89ca 0x9cc33449bd8276 0x14945b1427184e2))) (q (q (w 0xbf617e836684e7 0x2094006800b0f99 0x209c2e987f8939f 0xef41e1892d140f) (w 0x1fee3fd88289433 0x945314a199432 0x29762928aa6946b 0x1fe24e7c007139d)) (q (w 0x298e40d87f98baa 0x151c5314a878a86 0x281c496858f17d2 0x2b1e2b28a06958b) (w 0x281c563893717d1 0x12343004ac5958a 0x2b143fd4ac7892e 0xe2424b8bdc958b))))) (q (q (q (q (w 0x209450c8ac50882 0x1fe63fd87f91036 0x281a50cc561158d 0x123423a47f98ff2) (w 0x2b6637c88e8958b 0x179a50cc62d1431 0x25f44744ae38aea 0x146c05d851695cb)) (q (w 0x26be06a89ae95d7 0x14123fbc48d0fed 0x2bee2ab8aed9286 0x2c1e28589a10949) (w 0x16dc2d883f907cd 0x13e41bf84fa87cf 0xaf62eb82bc89f3 0xdba27dc825139d))) (q (q (w 0x273e14385d7863e 0x139426d8a1f1059 0x8dc1e38aa0943f 0x13140844aa1813a) (w 0xacc5a144c58056 0x74c1b74b2f8f9a 0xc6418f84fa9663 0x2cfe09b81869667)) (q (w 0x25464a883930711 0x14625a2c1bd0f0d 0x11142114b4792f2 0x17d44f482d89697) (w 0x1934329860905e2 0x131c33384cc969b 0x162410589fe96b3 0x113a4ffc57f0b0e)))) (q (q (q (w 0xedc5a34b5b87ea 0xda25aec4cf0992 0x134c2664a039406 0x2da605a81ee96cb) (w 0x147428d848f176d 0xad25bcc3b516ef 0x2df63038601058e 0x181a47fc8ff0851)) (q (w 0x1fc5264b8188da 0x161c1158218949b 0x11243a942198afe 0x2e2613b8275112e) (w 0x13325c6c1bb06d1 0xe6e1cd89b1091a 0x9d445084490ea9 0x1e242d74b9d84ee))) (q (q (w 0xf0c2c247898b6e 0x2eae1cc8586974f 0x2de62158b79084d 0x8625d6c15b0331) (w 0xa642fc4bb78732 0x2f164e288b49783 0xb525e3c7190bf1 0x15b45e84bc98532)) (q (w 0x23fc53e4bcd8ad6 0x161247fc399148e 0x255c16a4bcf8732 0x3dc49c4bd58d76) (w 0x123c28d4bd981fa 0x42257fcaff08ee 0x11da5eec0030012 0x18144514bdf891e)))))) (q (q (q (q (q (w 0x2f8e2c7858097c3 0x193a548c42d1521 0xb45818227092e 0x2044ec4be58b02) (w 0x2ab63088aac97cf 0xb0c2da83390569 0x2fae2df865f07ee 0x197c28783390b69)) (q (w 0x2fc628986628b6b 0x249c5f883390b6d 0x2ea41e186e10c9e 0x180405e8beb0712) (w 0x189456386110c06 0xad42da8b6097e3 0x2b1c5f882070ade 0x180c30080bd17d6))) (q (q (w 0x1c422dac6110c4a 0x249c160856d069e 0x16d43288a730c9a 0x18443018601017a) (w 0xfe42db45b58c4a 0x1c43a04b618b62 0x19c3a7406b80d6 0x12a2035c06b0f6a)) (q (w 0x6c43a54beb81c6 0x1e525f8c84f0f62 0x2fd641987b5026a 0x16c25fbc22d0c9d) (w 0x247c5f84bf98b7a 0x2a125fdc19f013a 0x1c3694bfd81c6 0x1f425ffc8b10016)))) (q (q (q (w 0x1f4641e800b000e 0x1f42600c459154d 0x152c4fb47d1801a 0x1c00586ce93ef) (w 0x30163de800d0f7a 0x1c005800d0fa9 0x5540ce4c0790a6 0x1cac3204c0981ca)) (q (w 0x5540ac87d48e57 0x3036127833e9817 0x89c16082dd0651 0x30461ce802e981f) (w 0x161a1d0c3b90741 0x15842c04c138ac2 0x2d060e78b40982b 0x197a60bc48f08e9))) (q (q (w 0x14fc32f4c1984b2 0x15c41c283870ade 0x30762e085b09837 0x307e219843f10f1) (w 0x20e40ac81550fcd 0x20e4292878e9843 0x30962dc85e89847 0x309e26884330ab5)) (q (w 0x182372c6e50295 0x100604a809b0802 0x30a61c0856d1601 0xd92615c32106dd) (w 0x174c00c4bd597aa 0xf940a9851a985b 0x30c61c1844e985f 0x30ce03b807b0d9d))))) (q (q (q (q (w 0x301261ac4310ab1 0x49a61bc2850516 0x8946024c398072 0x30ee2f385ed0b8e) (w 0x18cc47085471465 0x30f61678a1a9467 0x1eaa61fc58f0bd1 0x1114620c7b50baa)) (q (w 0x31162ea87b49887 0x310c5ad89d51369 0x312626c86a2988f 0x1f143048a330f6e) (w 0x10b42988b530cbe 0x1eec3de88e10882 0x1efa519c5e90b12 0x14241e585a913aa))) (q (q (w 0x1be433a86eb066a 0x149409c85590e06 0x311c3dd8a330f72 0x94c21687410376) (w 0x1ebc3d8835f0f0e 0x171c6218359069e 0x14241e589d49467 0x156437c86eb136a)) (q (w 0x311e0df85250272 0x145c5a3805502c5 0x1d8c319854108ca 0x1a8c26c84e50f6e) (w 0x1f143de85e90b12 0x14c432f84910c12 0x6fc62387b916a6 0x112422587bb0712)))) (q (q (q (w 0x1ebc3c387b11466 0xd3c1af825306b2 0x171c3de842d1886 0x1a8e11685ec88cb) (w 0x28ce3df85d30f55 0x2d4e11382090b01 0x194a621c2270b01 0x18442cd8bb916a6)) (q (w 0x16bc02b824496a7 0x312e2dc8c478b62 0x19225a9c62716a5 0x2d4c19e4c4d862a) (w 0x1874164865496a7 0x313e2f0865e8cab 0x2d4c602861d0679 0x1a8e351873898a3))) (q (q (w 0x19141048c3b0b01 0x191649686a30c22 0x1eec0e389530ab5 0x1d043d8842d09a2) (w 0x19141378c370512 0x193c31587ac8d47 0x1b0c1b382f105ee 0x254e0e2855b0e06)) (q (w 0x1ec461dc3210e71 0x1d8c3dd861b12a6 0x17a42e28bb10712 0x10b426887bd0d46) (w 0x31446028645077a 0xb2439c46458b1e 0x19162c786450c3a 0xe22351c3cf0a11))))))) (q (q (q (q (q (q (w 0xf0c2d04953889a 0x2e0a325c64b046a 0x1042628c3c3076e 0x1f02629c3d70b7e) (w 0x1eac2dc8c558b9e 0x1b3c1f1841118af 0x314c1c48abf08d6 0x18b43de839d0726)) (q (w 0x1cb255fcc410ac2 0x1bec602472d89be 0x8ac00182410432 0x2e0c2b0862d0b0e) (w 0xaa41224241957e 0x186630c862d0c06 0x161c1158251180a 0x2afc5c185610c5a))) (q (q (w 0x80c30c4c538482 0x1eaa120c2410ac2 0x11942f5461998aa 0x9343d58c5518b3) (w 0x8ac6298241180a 0x2e0c2b0862d0b0e 0x315c2d84241957e 0x109a120c5610482)) (q (w 0x116404847ab87be 0x2afe1df85a08123 0x314e26c84df0ef1 0x314c3c284db1149) (w 0x2204272877498a7 0x21b262bcc53111a 0x228a62dc77309b6 0xae262ec78309b6)))) (q (q (q (w 0x317e17682e7016a 0x3012630c4d910b5 0x1f0a631c35706a6 0x162c2fd4c658482) (w 0x2e022c5c4590296 0x13dc3264b818c5e 0xe042b883870ada 0x1d040e387ba8703)) (q (w 0x187c1c44387923e 0xa0414384fa8c3f 0x247e063812e8503 0x247a4a6c1bf1299) (w 0x1f32633cbb1063a 0x13da634c0e501d6 0xdf61be8c6b8706 0x2f423fbc4b30fed))) (q (q (w 0x17544d44bd18c66 0x2e863158ba09353 0x2f62352c6270d49 0x151c5234bd98202) (w 0x2cce1878b32948f 0x273a5f8c38717e1 0x152c5f349cf83b2 0x266e312899a97cf)) (q (w 0x31a2619c07d1865 0x18ac3734c6981da 0x1a5631a86948dcf 0x2c2a58bc547162d) (w 0x152c5374b0b8c2e 0x28262a38a0894df 0x1c42556c6311559 0x151c1cd4711801a))))) (q (q (q (q (w 0x2d060758b408737 0x2c7a47ec54711f9 0xef40fe4b1f8342 0x29362a58a4c83fb) (w 0x2e923d4c5470f51 0x136c5dd4ba5800a 0x2b465688b989777 0x2fea1d3c549074d)) (q (w 0x151c47f4bfb8306 0x319e1038c6691ff 0x2de2581c6271605 0x140854b798a86) (w 0x18cc58b4107820e 0x2c5e3188b208217 0x2eaa538c54314e1 0x18d45d24b218c66))) (q (q (w 0x2eae3198bb6974b 0x202a486c1c51219 0x19dc039480b8a8e 0x20f43e840738002) (w 0x1f460118b568cef 0x198a5abc549126d 0xf7c5bc4bb78a96 0x1cfc219879498db)) (q (w 0x31c62a2866298df 0x2c32227cc6b089d 0x31ce1c28c6b8ade 0x15bc2f44c758ad6) (w 0xb0c2964c778ada 0x31e6308864e8a5b 0x2c1a63dc145009d 0x31f6213838b0796)))) (q (q (q (w 0x168263fc1b90f21 0x1f7a640c5810772 0x3b40cb4c8386b2 0x15c1268244990b) (w 0x317a643c99d0822 0xb3c3274c89844a 0x1d5421a88709917 0x193c16382e8886b)) (q (w 0x3438042c78c56 0x22d4646c0070016 0xe861d08586991f 0x2202648c3e116f1) (w 0x228c649c88f0296 0x178e2f185ae992b 0x59262cc5c718b1 0x101c0304c978166))) (q (q (w 0x32662e385e8880f 0x1c005800d03e1 0xa8c3884c9b8ad6 0x327e00681ea993b) (w 0x1472650c0d50295 0x18c43024ca38a86 0x2e5c01482e8994b 0x32741744ca7855e)) (q (w 0x1b3a654c0290422 0xedc5254cab809a 0x52a656c4c9099e 0xe2c51d4caf89be) (w 0x9401182ec9477 0xefc1de86529963 0x32ae0118caa9967 0x258265ac0f50ec5)))))) (q (q (q (q (q (w 0x84c64e496181f6 0x32de31a82e905da 0x17625dac62f1769 0x9043df4cb98c5e) (w 0xa6416b4cbb8f86 0xc9c1418c98997b 0xb2c11382e11936 0x194c19e857f0b0a)) (q (w 0x163c31484b70986 0x30ec18d8c9a896f 0xc5464d44c38e72 0x2f9452846298616) (w 0x26fa528c58f1606 0xa52581c05300ae 0xa5207bc0f701fa 0x1c3be800b001a))) (q (q (w 0x1c3824be58efa 0x30ee454800d0016 0x3266006800703d9 0x32fe2a0854710dd) (w 0x3400580070fb5 0x19642f44cc190ea 0x4d43cc4cc38c9e 0x331e0c3891b198b)) (q (w 0xb2664c5d31875 0x285c6644ccb8b1e 0x2c00388f303da 0x23ca666cc9b001a) (w 0x3332479cc3b0ba6 0xd541ac8639178a 0x19645444bc58c4e 0x2f142cd86270c9e)))) (q (q (q (w 0x2f163128c789513 0x2caa63cc1411989 0x16e42e38c3b0ba6 0x2cae54483210636) (w 0x191c595836d0bd1 0xc44665436d9512 0xc6c1908c9b06da 0x1dd2190c3591512)) (q (w 0x1f8a1b6c0e301a6 0x191e37b87e70a4a 0x2cae005800d000e 0x2c00680070fcd) (w 0x6f40dc873c998b 0x4e40a08786999b 0x334609b878e999f 0x1db43d780d51069))) (q (q (w 0x1dac06a881c99a7 0x6b43aa436d86da 0x2c00741a98352 0x331644e8cc499ab) (w 0x17b25ffc00d17fd 0x11b45ae4cd78892 0x38c16c4b5d8a82 0x307611f8c1c99b3)) (q (w 0x1aec66dc27706d1 0x337e34588a119bb 0x338617b81ab06cd 0x2282671cca905d9) (w 0x201a672c89f0b96 0xb62673c8a10b9e 0x251c338833504d2 0x21c2674c68d0d1e))))) (w 0x33b62a58ceb8baa 0x19c4dd4cef8f76 0x147c61e4cf184ea 0x33d62a38cea99e7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,46),(22,1108013066850058408),(33,12987052816778589241376),(36,284753715345052483775252078606),(39,8191178615430451511443),(52,9076622340864785719446),(53,927828394320977935),(57,1582191371073917348503010435743750),(72,34760011924705551143452694),(83,1085496716772614289),(86,534854176828936409132123234440),(88,116560246309013),(110,132506923630673),(123,6752224486891466080280),(131,963870386419859607),(133,118761685926095),(143,458091013175300982749267083404),(153,8296213655892576140887563882962958),(165,12618090910408166268950),(191,999912926259847239),(212,79167052046361),(241,80273610948643),(244,23757406307),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(254,8892330562506611876041),(260,16242262243),(263,1324083581899038726),(268,1108009766436126854),(272,67101286662874168734933134),(288,133606434652190),(290,102266125508746),(291,1053945129088532618),(312,117269494144196338226946082),(313,3579078226248617820189),(316,105562780868657),(319,125359158403281),(320,7121262966551994310710),(329,131954281685136),(330,684627416971264024),(334,136903694557337),(335,11289920813158069854226),(336,11289920815357093109778),(345,1094477525801844870),(346,837769598330101906),(347,1089971177462849682),(348,1089973376486105234),(350,62476170255734852596722090179832643650),(355,9187523484988258820246),(358,132506990543017),(361,12618090910408166268998),(382,1441187618443493401),(400,16712081601),(407,1121531561642492085),(414,136905574195416),(438,963870386016215063),(444,156547503022197383356218251001466475266080),(445,14794739153262386675778),(446,119311374590104),(448,1121531562515153048),(451,86871082803233),(454,3579082729848245256224),(455,103375185250551454533009480),(459,75264709168102998246457553),(461,9076766475296865173639),(464,9076816015442455085190),(467,74357350589983389159514265),(473,16926990841650492131713038),(476,135255098466470),(484,1121531563320557766),(486,100066833784975),(488,1026942225639629000),(489,1108009767040114823),(492,8412670174545636294795),(499,8670987648019868237962),(502,8966117539901095518355),(509,1108019114164002994),(512,435806883542358030672054009992),(515,1067447680156934282),(520,133606502392010),(535,135253219131497),(538,927820695659610193),(539,1108013065574998151),(541,9187564037178396377293),(551,65592121861922765657014416),(558,12470404365078758055954),(559,12470512453668838203410),(562,1085482420772519966),(574,16711925943),(591,74962477695180543994044614),(600,75264598474123358255087816),(603,9187564038827529142423),(605,136905507045596),(609,9187577554575019221164),(610,9113587888804125139090),(617,1089990971155439762),(636,136354006220952),(637,819754099772031030),(662,101167352160406),(665,1026942225773822109),(679,8191178615430451503246),(680,1108019665061109938),(681,8966176086144348250251),(687,1621353595046060072),(689,3579060201952221806617),(690,136905372819664),(709,34760233285634986286137366),(710,1621357445551554600),(719,1121530462063894697),(720,1117024664621220008),(722,8670969628123867496587),(723,9187586567821520969938),(730,1121529913650462902),(737,129758143275051),(740,1099010266179010764),(747,869291496448458905),(748,16510542031),(750,8191286701821508370577),(753,8892389113699277291697),(766,12765561280206010277917),(773,8670969627573977489550),(774,133605831139541),(775,112443752355270242096283730),(780,16107421726),(783,9187582055974079889589),(784,1819479540909793286),(785,1117025764334338260),(788,1121521114201645228),(802,1121528809910419486),(803,8043483057952845250653),(804,1121523865061097655),(805,131957033476281),(810,136904768684213),(818,14351864145614343323654),(819,116009685147786),(820,14315123789751604543522),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,3449143),(825,1932159145617358880),(826,3547451),(827,837768498281513018),(828,3481873),(832,3449113),(833,3514649),(834,3547417),(836,3514653),(837,3383583),(840,3514655),(841,3547423),(842,999917328870596743),(843,3187043),(844,16309272759),(845,3186983),(847,3186995),(848,11326598117525976858630),(849,12765628834750780792858),(850,136904365957321),(852,1896046233139855382),(854,3547447),(855,3383611),(856,2810171),(859,13872496542762679066649),(860,80273610948675),(865,3547457),(866,3187015),(867,2028448957264014187361744988487686),(868,1666466560019677234),(869,14647165200672710262850),(870,14942313105852063088706),(871,711649014735487006),(872,15052993570294320398402),(873,1089951383434608754),(875,1080944184179867760),(876,1121531012692148424),(877,1121528812796502221),(878,3187027),(880,74357941011906633402073300),(882,284755528881373903497283764246),(883,1121529911972389045),(885,3383643),(886,2842911),(888,3514715),(891,702641815480746012),(893,1108019114164019381),(895,8191286701821508403339),(896,1116972981198831736),(898,1053922586415644778),(899,837771247530205330),(900,1103511116020621519),(902,1085496717980950733),(904,1026919683100868776),(905,1085489020191482032),(906,128657021952147),(907,3383667),(908,3416435),(909,3449203),(912,12618009843415447429145),(914,1990878),(916,74357129233564152190124167),(917,36574286124867380446691360),(918,4464634531228745654297),(919,29319845722928921511723030),(922,86441553801710807428620317),(923,1108019114164330709),(924,136905574121656),(925,6899901992032109551670),(929,1108019114164265138),(930,128656686366774),(947,106115020226720),(964,1058470170803519626),(965,6715331001493094449206),(980,8634058129426297249996),(981,8670969634171249090702),(995,1117025764669882573),(996,819690869933482013),(998,819735405792378934),(1000,9076798001593969664135),(1002,864771402066083904),(1003,70730351783723615630491846),(1005,927821796849270862),(1007,963869287847886934),(1009,981864992377716826),(1011,80273610948704),(1012,7822338331537795268742),(1014,16510574799),(1016,1121529914053034197),(1017,1022417731398590602),(1019,119861331779735),(1020,14564114486),(1021,16107618358),(1024,9150404751430072582169),(1026,133606435012778),(1028,68916963049799721508454542),(1029,74357350589985035205591175),(1030,819684821210210321),(1033,1058448728715903115),(1121,999912930287362190),(1122,2398292919958622093326),(1123,2810177),(1124,157784281055264),(1125,1117024659184681049),(1126,10551947470165694996502),(1127,5801383230797183359292692140400662),(1128,770202407363797126),(1129,8670969628123868012742),(1130,1589806406348177440),(1131,1292568830941724704),(1132,3449209),(1133,36573843362462369216593952),(1134,36574286156377732283760672),(1135,837722313356206107),(1136,1085492868750647503),(1137,1026940026482163865),(1138,1544752266454679566),(1139,36574286124865180886564896),(1140,12986944725439260139551),(1141,2892063),(1142,3088695),(1143,118761685901459),(1144,194067762069530),(1145,128654941454504),(1146,1058466873409683663),(1147,1107986123713880115),(1148,74962477695180543993905350),(1149,8966117539901095993546),(1150,9076770979996071747719),(1151,9076825023191532617870),(1152,68916963049800271264268430),(1153,1026937277300465809),(1154,9076892561791169773625),(1155,11806425149669892284448),(1156,8855419025868775497821),(1157,8191075032089131901070),(1158,544988887400325145),(1159,1108013064970969257),(1160,86441553801713007995387935),(1161,708131022280062442320593084447),(1162,1107986675684237335),(1163,9113623905506985975943),(1164,8966180598542350631118),(1165,10551947470165694996494),(1166,86441775180659589822799886),(1167,65288783476248604570755208),(1168,11437526296992653131814),(1169,609135416291474911569611726998),(1170,10551974489564368805902),(1171,837771247731761298),(1172,2629947),(1173,176475576090666),(1174,132506923630800),(1175,1121531563454644402),(1176,132506923581642),(1177,1094507216374522057),(1178,10536615994),(1179,1818839),(1180,963850593868234838),(1181,3514721),(1182,2892097),(1183,1445708812874547232),(1184,1292586425543950368),(1185,2892123),(1186,2842939),(1187,3416379),(1188,2580767),(1189,10536878138),(1190,3579082725450198679581),(1191,118211460325578),(1192,8412701702492075384986),(1193,8892357580805304320145),(1194,5866722219609308266574),(1195,3383607),(1196,6825840306605026451488),(1197,238048629882912),(1198,2629943),(1199,1445686270402805782),(1200,968375087236792467),(1201,2810167),(1202,1292563883072208918),(1203,1876188),(1204,3449175),(1205,2810143),(1206,26599578080260235488083990),(1207,3383639),(1208,3088727),(1209,1292563883072307222),(1210,7121267458605139001480),(1211,9150548936445525671993),(1212,125359158419656),(1213,1117010367546597430),(1214,2892119),(1215,1116998272918749241),(1216,8191286716664982528139),(1217,14315123807345938333762),(1218,131955221053470),(1219,990912328639307915),(1220,8191345281055478464651),(1221,8191075032088930623635),(1222,8191196629828960985235),(1223,136905506881720),(1224,1108019114365698226),(1225,8191340759860443791502),(1226,7932924192900087103622),(1227,842260551895662682),(1228,170978017951786),(1229,136905506963634),(1230,133606502391978),(1231,3416411),(1232,2842967),(1233,12765664863547799822362),(1234,136905507012824),(1235,1121524414682103894),(1236,16712015951),(1237,914317595439652998),(1238,67103057766500567490887814),(1239,26599578080260235488075790),(1240,9076766473647597731975),(1241,131957100101662),(1242,128656686170142),(1243,113262583087151),(1244,13825998912),(1245,19647110820264355939139598),(1246,123615100291544634567647238),(1247,1094495120404332698),(1248,981870487116439579),(1249,135256239546578),(1250,136905708314808),(1251,9076640358562769608851),(1252,132505715417264),(1253,72543740508641409404895374),(1254,1966314),(1255,106114214731921),(1256,15704260655),(1257,1917024),(1258,15772237997),(1259,131955691233424),(1260,999913480378237063),(1261,11806208971939372072977),(1262,3039547),(1263,3039553),(1264,8191070527389791625366),(1265,8191322730068637335705),(1266,864792845160382608),(1267,2842935),(1268,3039543),(1269,8191075032089131925651),(1270,999912930018443345),(1271,16576823382),(1272,226503757856800),(1273,8191075032088930558091),(1274,13872496542212319518776),(1275,932333094467453063),(1276,9150639008432972570679),(1277,135797740027990),(1278,8191291231259122057351),(1279,609134810942670958924904456214),(1280,1116976274834137143),(1281,2398342468351354470426),(1282,1116994970223206443),(1283,15704965174),(1284,1085485721589465289),(1285,11585073224686030372890),(1286,129207784136843),(1287,8670969634171181908110),(1288,8892393606303452627088),(1289,129207784038539),(1290,11806461178466844147744),(1291,132506923581610),(1292,133606435135701),(1293,134156593750236),(1294,7084261359569871495198),(1295,9113511280876987007001),(1296,13651108582383788974135),(1297,8412715217139449544904),(1298,8191345281055680061587),(1299,15839494325),(1300,1414193508872806426),(1301,1103514963975757970),(1302,132506990543049),(1303,986391134678106271),(1304,132506722107441),(1305,15704768542),(1306,100067437764751),(1307,1085496718115152076),(1308,1693481561116835896),(1309,124255954870343),(1310,131951059542065),(1311,1080943079768596527),(1312,9150449786876590481433),(1313,932336942758183047),(1314,1094498968359362743),(1315,118211393175694),(1316,9076798001593969860743),(1317,1026942225639637192),(1318,932353985255563403),(1319,932333094467453067),(1320,616568497394383265095558422710),(1321,9150449853405299318936),(1322,8191286724913869873287),(1323,13872496542762007986201),(1324,1094477526070509718),(1325,1094477526070542490),(1326,29319808829438021958082586),(1327,238048227246106),(1328,8043744272225300602907),(1329,13825916982),(1330,977398780709626007),(1331,3579082729848245190688),(1332,12987016787981636993041),(1333,8191286722711960797323),(1334,1107986124989735047),(1335,932332544577454225),(1336,1058466322915647686),(1337,1121531563521802409),(1338,819734300642762767),(1339,1292586425544015904),(1340,29319845722898681519357974),(1341,10551929440923711389721),(1342,118211594543254),(1343,135253957615782),(1344,157783878352922),(1345,70730351792736862400528588),(1346,16926990841650492131688462),(1347,122610244829238),(1348,136905372475576),(1349,136905372598448),(1350,1544788004408262688),(1351,29319698144468883111936022),(1352,132502963167313),(1353,132505110650929),(1354,7626978365443625745080110658355225),(1355,29319698112917294823981078),(1356,29319698112917294823981070),(1357,10551803340134145040406),(1358,596758433233301074223644999712),(1359,564565645462391544464620978314),(1360,70427603630808318149271692),(1361,136904365760681),(1362,999913480378343563),(1363,29319845736440270149648410),(1364,118211392790675),(1365,129207784661197),(1366,1121529913046163639),(1367,1121529912375042229),(1368,5866758253904959512715),(1369,1107986675685204118),(1370,16926990841650492131721238),(1371,26599578134303431016497166),(1372,26599578080272879938953242),(1373,132506990420137),(1374,1108018014652391593),(1375,1117024664621293736),(1376,15838650461),(1377,869295894494970001),(1378,981904030141407378),(1379,1108019114164297941),(1380,1107986124989735062),(1381,136904366031017),(1382,1117025764334338265),(1383,16309272791),(1384,9187573055923731234969),(1385,16712098014),(1386,999886538786652193),(1387,3514711),(1388,15200554014284406333471),(1389,9076798002144061571207),(1390,999912930286379079),(1391,999913480378728583),(1392,128106058031264),(1393,1085497267803783367),(1394,12654903332112488210463),(1395,29319845686869884500393998),(1396,9187564040477333979289),(1397,999920078253801619),(1398,1589821252104241226),(1399,10551929453568162258970),(1400,289712427268365160154757873716),(1401,999917878961684615),(1402,9076748444953826705555),(1403,9076815998398145806471),(1404,133053122240658),(1405,29319845736440270149992480),(1406,9187586567821520724149),(1407,4908892835657731691631724427624587),(1408,9076843043637826273480),(1409,1094495120404078731),(1410,1441205211435040793),(1411,27506309415048039130251290),(1412,11437373169657520209951),(1413,133606502260949),(1414,8707921672962785788108),(1415,207262304370720),(1416,1085496717980852429),(1417,136905372827856),(1418,1585381974309797920),(1419,1094475876803010707),(1420,1107986675685277831),(1421,1108019665059864627),(1422,41211057943791784802885166961041539222),(1423,10551947485558790660121),(1424,124259244040358),(1425,75264709168098047222538418),(1426,215421213946507966181938552846),(1427,8929066404872709161106),(1428,238048629948448),(1429,68916815309192502525001821),(1430,1292583676697788442),(1431,4990074469669792943508653083770934),(1432,869295894964723857),(1433,869296444452053046),(1434,75264487762133718606119112),(1435,13318999627365622546498),(1436,8892389113699881304268),(1437,188570606698528),(1438,1818807),(1439,10551947455322220896270),(1440,999886538719502471),(1441,9076892583234062663827),(1442,5829873742162616893457),(1443,8412715217139449528474),(1444,710650428004830577800832614425),(1445,8892330556458291241158),(1446,41377211416037469320923458104017076246),(1447,73148203431966121018384589),(1448,5801318858520820594658659476439071),(1449,136905372663977),(1450,1085496718383251629),(1451,1761439),(1452,74357129233564151586283658),(1453,941365585442832528),(1454,74357904050860643079897238),(1455,1062978719844114637),(1456,129207784546474),(1457,3579082729848245190685),(1458,4990071992580751785762063203352722),(1459,12765628834750780817487),(1460,98416425255046),(1461,29319845686869884500394006),(1462,132506923507913),(1463,1445708812606111776),(1464,12986944727638820380743),(1465,132506990485703),(1466,125359158263965),(1467,68916963058805820916039834),(1468,8412701699742960402574),(1469,1855518784363036704),(1470,74357904041848494076903570),(1471,73148203431966121018425546),(1472,1094498968963571890),(1473,133606435258566),(1474,132506990543021),(1475,132506990485680),(1476,65894168840314705865482287),(1477,8929224050653963935945),(1478,1441187618107924497),(1479,609139647531830052522932469958),(1480,1108018014652539078),(1481,132506319511753),(1482,1067475172176052429),(1483,1094477526137757862),(1484,2040030),(1485,1085473625417711761),(1486,7711671320714378879023),(1487,1932097572362125344),(1488,136904768413877),(1489,74357866968201516813566098),(1490,1089973376687267975),(1491,1108004818835259558),(1492,1121521666105204940),(1493,1017931727178743942),(1494,8191340745017036750987),(1495,9076843043638027665614),(1496,1121521666105114777),(1497,136903694672041),(1498,16309248215),(1499,16510476447),(1500,9187586566722613346473),(1501,3579060207452397232153),(1502,9076640358011872919699),(1503,9187586568370605449369),(1504,13651113095329265180727),(1505,864788446711185552),(1506,136905507012792),(1507,1878064824006098994),(1508,11437499272096421175334),(1509,9187586567820447015093),(1510,135255299907791),(1511,1108013066112065702),(1512,127558517186767),(1513,8191286701821508403345),(1514,2398328961401300058150),(1515,1058466323519676623),(1516,824246153117778006),(1517,68916963058801972490772634),(1518,963870386017198219),(1519,1089992620221554834),(1520,9076897078034845024352),(1521,1121531563320557734),(1522,810742502202212376),(1523,114363102126215),(1524,1117025214511390934),(1525,12617969311018801094687),(1526,72846451628437177124905160),(1527,931027628072796158036596424736),(1528,105563720646689),(1529,93696068076206599713513494),(1530,7600896314770914394139),(1531,9187586568371679142057),(1532,1085496717980573866),(1533,62871226962395530910769183),(1534,26296202859679909463449614),(1535,8929251051358054056050),(1536,284755528881373903497283764250),(1537,10551929453568162258958),(1538,810742502202261534),(1539,864790096045736000),(1540,8191196629278802469006),(1541,7084391984856363483200),(1542,102816283992218),(1543,1116998273120755879),(1544,7637699726526800527495),(1545,1108019114768122022),(1546,1108019114768400550),(1547,995415378779332754),(1548,16376365229),(1549,15369715868),(1550,129207784399021),(1551,1080977166776803345),(1552,716157561896435770),(1553,837755298839748666),(1554,132506923630768),(1555,12987485162342279544849),(1556,1108011417582878926),(1557,1121502421899878560),(1558,107),(1559,8670969634721742692491),(1560,959381633421082768),(1561,932325396946477086),(1562,12987016787981905813536),(1563,8892141388778314014750),(1564,65289410570967669760229521),(1565,1053941280395296874),(1566,132506923532469),(1567,136905372827824),(1568,13825720350),(1569,1108013066850082985),(1570,113260301246494),(1571,1062978719843827884),(1572,36574286156395326550442016),(1573,1085496717980680364),(1574,1121523865061089449),(1575,1099010815867715793),(1576,133606435135689),(1577,136349643120727),(1578,131951998918686),(1579,136353804386393),(1580,1085464278830661662),(1581,7896134288640320413774),(1582,1089954680358510679),(1583,74357866968202067710476454),(1584,9150449805020680085568),(1585,869287097663725598),(1586,129203220398110),(1587,75263159357832243644145800),(1588,716156463526002742),(1589,8671001163217602461900),(1590,8670996655768945770638),(1591,7600761199081552486428),(1592,16510574751),(1593,1058471821681836238),(1594,129207985979598),(1595,16175112368),(1596,981870484633411611),(1597,8191178615430451536019),(1598,36890296136796300583487281444680253466),(1599,7084252339176946802713),(1600,9150693078024834056358),(1601,963876435210338390),(1602,8191178615430451511449),(1603,1094504467595215025),(1604,609139646203511338684223201449),(1605,1121531562716233909),(1606,9150611980242568675448),(1607,1116991675178483832),(1608,8412701699739739078795),(1609,103371201321300480420937750),(1610,103372086783084842814472214),(1611,8043492070650799120522),(1612,8412526040113959207050),(1613,124806650757288),(1614,8412557571359201657000),(1615,68915413320611904489603206),(1616,103367400738063698075312153),(1617,986403781008244890),(1618,1099011913835536562),(1619,9076892561791237152903),(1620,609135415000036175628993880199),(1621,5829869268257387700254),(1622,609135416291474911569611686038),(1623,103367622207080622914215958),(1624,1107986675684991111),(1625,1121531561172869304),(1626,7932924197298468274200),(1627,8412557571909225906326),(1628,16309215439),(1629,86869069873182),(1630,11437499272096421175318),(1631,122609975640142),(1632,927840490828922958),(1633,9187586566722411757744),(1634,98967590600800),(1635,86446239585456102966550542),(1636,1053941280395296815),(1637,9187586566722009088168),(1638,684626314707345437),(1639,711654509138894875),(1640,6862891406993494630427),(1641,7896044219949998620695),(1642,564555065922452710034360025104),(1643,1085495067438088337),(1644,11437373169657520111647),(1645,1441214007527989280),(1646,1855545173246074912),(1647,10589512015000772141088),(1648,1441187618577702937),(1649,609135415000036175628993740935),(1650,16108044384),(1651,1966176),(1652,86742604525382159869100054),(1653,13825212463),(1654,122606217592879),(1655,122601989333022),(1656,19647110815760756311769105),(1657,132506923212893),(1658,122609975689263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2524911,get4 s2524911 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2524911 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19325e0c4591781 0x215a67bc5710ada 0x21da13cca3f04f2 0xa4251fc5d50ba6) (w 0x8bc1484cf9845a 0x330267dc099012e 0x329267ec31d064a 0x80c5294ca5855e)) (q (w 0x1eae2a187aa94a7 0x26267fc6810df9 0x61a12dc25b04aa 0x2c12680c14100ce) (w 0xc0c5824d038d86 0x34160a38938960b 0x3c41764d078332 0x17c462f4d09842e))) (q (q (w 0x34360a48a6e9a17 0x1f7a4c5c1451315 0x34461a78d0f8696 0x2762689c34f0015) (w 0x1a6c1074d1580f6 0x345e1ef8aea8d37 0x27ca016c2250059 0xf8433349f3828e)) (q (w 0x2b7e1ef8ade9a33 0x1dc68dc3e1084d 0x1ce62c787389a3b 0x16ec68fc3d70b65) (w 0x3940a281929a43 0x181c3a184748327 0x349610582da9a47 0x62a693c5d1110d)))) (q (q (q (w 0x19424a4c3351292 0x1b1a18dc6150636 0x164c61243a98752 0x34ae5c389789a53) (w 0x30fa696c5250bf9 0x2ec43294d2f8b72 0x34c619285c50b36 0x2532699c6091435)) (q (w 0x6fc4404d358a4a 0x1c0c33a8a289a6f 0x34ee0e885d69a73 0xcf269ec54b10d9) (w 0x341269fc60909a2 0x1d445378b41028a 0x7140e387970eea 0x2c445284d05837e))) (q (q (w 0x3412528c5611706 0x162466b4d058a96 0x16ec2258b129a83 0x22244d386531762) (w 0xe226a1c627110a 0x35162f589c90806 0x294216ac99905a9 0x269c66b49998c4e)) (q (w 0x1a5c0f44a519112 0x2b062dc8ac09a8f 0x16bc2f584190e49 0x21b42dc8561190e) (w 0x174c2ea8889110e 0xb526a4c8030b9e 0xa6416acbd504c2 0x207441a8d491116))))) (q (q (q (q (w 0x24ac1b24bd59006 0xa64495c26504d2 0x20d45ea8d491116 0x212c4bb8803103a) (w 0x352630d88e097ab 0x21b42dc8b13072e 0x173c2ea8889134e 0x174c4438627110a)) (q (w 0x16d26a5c803134f 0x352c5ea4d4d8ac2 0x353e2e9888697ab 0x2aec641c3551905) (w 0x174c44488870b72 0x2f546a8c8030b9e 0x130e2cb84c297ab 0x354e037806d0cd5))) (q (q (w 0xad26aac5cf1111 0x16e42f54d57817a 0x356e1b687b69ab3 0x2de26a2c4951a89) (w 0x284e2db8a1300a6 0x16ca57ec62b15f9 0x254a6aec24d04aa 0xa143ef444b8896)) (q (w 0x17404c49538516 0x233448a83329abf 0xda435d868b0d5e 0x94c3ef4d618282) (w 0x3596164822d1ac7 0x24ec31f8ac10ab1 0xd9c35e86c111b2 0x3564612842d0b12)))) (q (q (q (w 0x3554178888d1aca 0x158437d4ac19102 0x170c28446fb8c6a 0x1aec35786eb066a) (w 0x2dd443f8a6106d2 0x170e28f888512f2 0x170c6b2c44d1459 0x16e4425826f051e)) (q (w 0x298413088f09acf 0x25e45ba85c30ab2 0x359c6ac8b87085a 0x7fc1018c3d0a3e) (w 0x212c4408835110a 0x1f7a2e1c5b91006 0x321c4ce8d29049e 0x2b046444a618b72))) (q (q (w 0x358c5308bd50c6a 0x285c2bb8c5e9913 0x309469487df049e 0x18d42e18a611912) (w 0x212c4018ac117aa 0x17b22e1c8031aaa 0x2af2226c591089a 0x170c6a74a618c6a)) (q (w 0x170e40189a71006 0xc5c2ca84f30c91 0x21b42ea880289e7 0x6cc3db8d05157b) (w 0x170e42588810b86 0xb0c560c2c905cd 0x2d0e1588b429913 0x2f542e1830d1905)))))) (q (q (q (q (q (w 0xdbc1438c829a0b 0x20aa641c5c31a0a 0x1e32682c8591242 0x1a841504d5585f2) (w 0x22642a1887c8d43 0x359e13a8a149ac7 0x300c2ad84330f69 0x1aec360868b1276)) (q (w 0xbe40338b249ad3 0x11642fc4b2584ea 0x35ae1bc8c648bf3 0x198443c87ed112d) (w 0x2c0f582ee9adb 0x198464e800d000e 0x1364219887c9adf 0x335a6b8c5570ab2))) (q (q (w 0x255c4f84cd78b26 0x434381429ae7 0x1cd40388d628003 0xdd425641439806) (w 0x98c00c468786e2 0x79c05486a084c7 0x1ac2a187528153 0x9044d941e780ce)) (q (w 0x358e2e987be8d43 0x25ce071897315dd 0x23126bac5d3104d 0x9044da48c580ce) (w 0x114c268872e9aef 0x198430a8bcb0ca2 0x1e1c2a287989af3 0x9641298c3e9af7)))) (q (q (q (w 0x35fe53b8c029afb 0x1bbc328871b0d91 0x1164553850709a2 0x35e2364c661026e) (w 0x9d44624d79863a 0x349614b8d24918b 0x33aa6c0c0f10fcd 0x172c44b4d838a86)) (q (w 0x136453b87349b0b 0x1cfa6c3c8bf0f42 0x362639a8c0300ce 0x207c2ab88eb167d) (w 0x362e4bd878d14ea 0x35c42ab84d90ebd 0x17442e588789b1b 0x1e9463780429b1f))) (q (q (w 0x36462c7882898df 0x307c3a784310eb5 0x1e8436488bc983f 0x136409b8c008d93) (w 0x1d7c39f87530eba 0x30a62b58c289803 0x331253cc13714f1 0x2f1c3464d938b2e)) (q (w 0x300a5e3cb3f08b2 0x10e4363426384c6 0x150c372884c9b2b 0x216c424885909b2) (w 0x13642a188989b2f 0x13da6b8c5571ae2 0x194432784950786 0x166c14585ec9b33))))) (q (q (q (q (w 0x173c6b64d9b8892 0x20043b54d6d8baa 0x29043b748019402 0x35c3b14a019402) (w 0x2fe2520c4a306da 0x99c0c44bf9847e 0x1c0c361869306d6 0x99c1b54d9d8aae)) (q (w 0x26662c789989b3f 0x6258cc6611631 0x2c64c4da19ada 0x187418e86509933) (w 0x2d40954da38cc2 0x263c30d82b70162 0x198401b832514e6 0x198467b4da59b46))) (q (q (w 0x36a61a787109b4f 0x152c1a881dd1b4a 0x36ae2688da71b46 0x1c426d6c6110dc1) (w 0x36826d2cda31b4a 0xd2c3888daf9b36 0x36c62a18893069e 0x3692364c5cf0d91)) (q (w 0x16fc68f4da59b4e 0x347e2cb8bc48b7f 0x1e826d9c2771179 0x1b242928db58b9e) (w 0x27143888d9b1a3e 0xd3c1a58da50246 0x19841a881dd1b62 0x152c00c8297033e)))) (q (q (q (w 0x191413b87c08d93 0x1e1c292834f14ce 0x67c36487b906a2 0x36ac2a580190a86) (w 0x1cd42928a768d93 0x21341a8879114ef 0x36c60cf87b1102e 0x152c2a18dab0d92)) (q (w 0x7d46a98bc68d93 0x92430488a3013e 0x3694328898f056e 0x226c14b86611b46) (w 0x27e3cd88630fca 0xaa45e2834f1b25 0x25a404f84d1192a 0x1a3c17882f305ea))) (q (q (w 0x1e6c4e0873512e6 0x2084071835103ba 0x1b243dd884f111e 0x150c2a3819f052e) (w 0x59204fc54b0032 0xa740fac00d0016 0x369c6d1854b0a86 0xa7464c4249869e)) (q (w 0x368c1a78249067e 0xade26882499b4e 0x299a179c64518a9 0x14943e082f584ee) (w 0x1b263dc87870c8a 0x92604f83510491 0x366c3458cdd112d 0x150c09881f515de))))))) (q (q (q (q (q (q (w 0x36bc64c4bc78a96 0x150c40f8bc7067e 0x36cc1b44bc78032 0x1a2c4b486bb0296) (w 0x33760718aef0d1e 0x3374414873b05e9 0x4c40fa8d9b1a3e 0xd3c2a58543067e)) (q (w 0xbd633089c50696 0x299c66e82771051 0x347c6da8525026e 0x2f1c17a8c991b36) (w 0x27141a5834f0032 0x67c6d886c90cc2 0xd3c2a580190a86 0x366c66f41238246))) (q (q (w 0x20843cd8cc50e6a 0x48c3dd884f111e 0x150c1a7834b0492 0x152c0ee82b70032) (w 0x27e0cf809f06a2 0x215a091c5971939 0xd3c09142498b9e 0x1344091c649138a)) (q (w 0x48a17ac661062e 0x32da091c661062e 0xd3c3308317138a 0x48e04f8123023a) (w 0x19241158d1303d5 0xb9c58c811d1b46 0x27144e3812305d2 0x27e330809f062e)))) (q (q (q (w 0x48e1a7834b1989 0x27e2a3809f1a95 0xb5a364c5471a95 0x213417c80e31ae6) (w 0x67c3dc8899103e 0xdac17c87a4978f 0x255c34886bb0e6a 0x99c13682db0d56)) (q (w 0x10444604cdd81c6 0x141c28484590796 0x16e4292813719bf 0x22ec3d288bf133e) (w 0x2ff460182f90d1a 0x33762e785d319ba 0x16e42084d4b852e 0xf2c41488271a0a))) (q (q (w 0x173c2e9826d08b2 0x1c0c35685070a12 0x2cfc2ab86f90dd6 0x4dc2ab87030d26) (w 0x25ec416878d0a4a 0x341614b85471a96 0x205c6a5c4d914ed 0x3416682885b0f22)) (q (w 0x190c1378d410f81 0x1b0c46c836b120e 0x14942ab87030dfa 0x1f143c384d905f2) (w 0x77468287b10f5a 0x150c0cf8bc706a2 0xa5c04f854b0032 0x35b42dc8894920f))))) (q (q (q (q (w 0x9d44ad4bc78ba6 0x22fc2dc88ba9a83 0x364e2e785d31aa7 0x369e3ad85b90eb1) (w 0x174c42b85b910a9 0x16e43df4dab8b9e 0x36be2e785d30f82 0x11242f385931b51)) (q (w 0x150c4498d6d178e 0x36c61f185b29b53 0x36a61518da90031 0x1fac6d9c52506f1) (w 0x1fae45c879f10ca 0x22f43f788671b65 0x13643f585b90f42 0x11241664db59aa6))) (q (q (w 0xb3645a88bf191a 0x326c1f18a6d03dd 0x13643f585b10b66 0x36d41a78339059a) (w 0x102433085cf0ba6 0x323615182ad055e 0x36a26dbc38b05a5 0x77400c819f191a)) (q (w 0x152c04f890706a2 0x32362248a9c920f 0x2f1c44b84d905f2 0x150c44c881f109a) (w 0x267c66f4da98b9e 0x50c29281370d1a 0x1f143d28d531176 0x14946ce4143905a)))) (q (q (q (w 0x209c3cf80e305f2 0x14946c34cdf89b2 0x16e46a9c7a11052 0x174c2e78daf19be) (w 0x337e66f87be9b0f 0x348c20e80050431 0x151c33085610822 0x36cc3c6441d8a86)) (q (w 0x36763e588191056 0x36726a9cd530f81 0x337c54e82f9083a 0x50c26c84091b0e) (w 0x173c6a984490ba6 0x365a0a1c54b0032 0x21540718525083a 0x1ec43c888171b56))) (q (q (w 0x10242e98da90286 0xdaa20ec54b0032 0x98e361869304c6 0x12ac321838b085d) (w 0x82c13186e90e66 0x136417c8d7319b2 0x226440f884d01c6 0x772131c6610f72)) (q (w 0x152c0cf8351083a 0x16c2217c907013e 0x2c642bb87e30486 0x323417889c705ce) (w 0x35b444a8449125a 0x150c33085d3178e 0xc4c1848d6e99bf 0x361e1218db09ae7)))))) (q (q (q (q (q (w 0x13641a88cdf03b9 0x150c0cf8899109a 0x241c04f854b0032 0x364c00c4cdf885e) (w 0x173c1a782cc9b27 0xb3600c8d930696 0xb3c64d80cf00d1 0x1a4c3028607030a)) (q (w 0x155c553870308a6 0x19843cf8525026e 0x1a432c855080d3 0x173c2e98daf1b6a) (w 0x642a584090cc2 0x35cc17442cf869e 0x149453c45518cc2 0xb3e26c82ce94f3))) (q (q (w 0x11242f5828500d1 0x174c20489cd0fd6 0x39c37b40698032 0x35ce3ce855101e2) (w 0x11642a889c31161 0x29e455380cf08a6 0xd3c6b98525026e 0x136433080691b0e)) (q (w 0x112461b8d5880d3 0x173c2e987c10f7e 0xb3c034834b1ae7 0x642a5819f059a) (w 0x10bc66f835103ba 0x1a604f854b120e 0x1aec66c826506d5 0x1cd4347868b0ce2)))) (q (q (q (w 0x33c43aa81d50f36 0x67c410897f01c6 0x16e4450409f909e 0x3312166c9d30b9e) (w 0xcb44a542cf8612 0x11241458d58885f 0x173c1a788a1198a 0x774483c34b13a6)) (q (w 0x152c00c8069085e 0x13842718d9480d3 0x61c2ab8559027e 0x37c06c868b1276) (w 0x359c67886bb0d82 0xd440ee40d980ce 0x35641a5895281bf 0x174c44488870892))) (q (q (w 0x1a406f842f8b9e 0x1a62a3854b0032 0x3092270c547085d 0x163c2dc85e70126) (w 0x300a271ca3f1ada 0xa2c2f4494b92d6 0x22c45ff4cdf8b36 0x326c64c85b097ff)) (q (w 0x13fc27180de9b27 0x6425180690a9a 0x173c2dc88789b2b 0x646cbc5d5147e) (w 0x36c66a68a3e9b3b 0x36ce29284d106f1 0x1e5443d88791772 0x1c4442e87d910de))))) (q (q (q (q (w 0x175451f85cf0ba6 0x36c425186611852 0x36e600c834b069e 0xa726d8cdb10031) (w 0x21bc3ca887b1b66 0x174c64c885d0fb2 0x128c3308c290baa 0x36ee2168d589b67)) (q (w 0xcfc1a78db11b65 0x1a40cf8db90696 0x6342a281c90032 0x640348ceb1b2a) (w 0x19846988cde831b 0x36342928c6e99bf 0x10cc5b78d6698df 0x226440f875309b2))) (q (q (w 0x17542e788789a63 0x1d7c17c87469b1b 0x36c66c680189b2b 0x1d3c637893d1acd) (w 0x36ce40d887d10de 0xda41b382751b29 0x31bc38186c31b2b 0x646d9cdb31a62)) (q (w 0x7240e78ceb1372 0x128c034819f0a9a 0x300a6dcc18d0032 0x16742f64dbd80e2) (w 0xa2c548855a8b3b 0x17b46de8c369523 0x190c2ad8589085a 0x1b0434588d91276)))) (q (q (q (w 0xbe41b386bb0d7a 0x34a46604dbd89b2 0x2a741a7834b0126 0x206c43e82f909b2) (w 0x36340cf85d5147e 0x24e4dc80191b3a 0x300c6dfc68b13e1 0x21c4410897f00e2)) (q (w 0x77404987bb109e 0x6346dc854506a2 0x24e00c8069033e 0x2c0c6c1eb05cd) (w 0x3c46714db9800e 0x338e3308317138a 0xd3c3308c29196d 0xd3c6b74dc18946))) (q (q (w 0x306c6e083130612 0x1a42a681c9031e 0x34a2049c0930946 0x3706660818f8516) (w 0x370e2ea8a3f1b1a 0x646e2c34f0696 0xd440ee8dc780d2 0x225a049c0930a8a)) (q (w 0xcfa6e4c7a1026e 0x3626e5c7111932 0x175400c40d985f2 0x37e2a480de9b9b) (w 0x36346e18285187d 0x7d419f4dcf9b2e 0x14a43684dd19932 0x17544364dd38a56)))))))) (q (q (q (q (q (q (q (w 0x24c00c80691bab 0x32742a8406981be 0x1a66e380688127 0x37e2688d7f0ff1) (w 0x163c67882f10ca5 0x198440a874901c6 0x371e13a88c89aff 0x207c3a981e71806)) (q (w 0x282a0f3c54b0a86 0x3534346875d128e 0x1d243ac88cd0282 0x29d4033826b01c6) (w 0x25a40a54a0b8ba6 0x353434784d11086 0x20fc0718c031afe 0x273253ac8151082))) (q (q (w 0x37c19e4d7f9a9a 0x35fc30880191416 0x17145d8833c9baf 0x375c28f89670976) (w 0x1d726ebc6111afe 0x9a419b4dc79b8e 0x38c14c8dd985b6 0xa741af84fa9bb7)) (q (w 0x371c6ed87f91b46 0x1a3c4a386711bae 0x29d40a0891b0d1a 0x173c2e981e71416) (w 0x23126e3c5c30032 0x20843aa8dd781c6 0x77400c819f1b8e 0x377603485c30a96)))) (q (q (q (w 0x1f0458984650c89 0x3774232c5cf1b5e 0xda26eec54b0032 0x251c35d833504c2) (w 0x15926efc68d0d16 0x210441f8de18892 0x35b42248b129bc7 0x24426f2c543178e)) (q (w 0x37a60a08de79bbe 0x37ae4148de1104d 0x174c6f18de51bd2 0x37b62e180190b9e) (w 0x67c2a58ddd08ca 0x1d3a6eec0690032 0x17546f7c81b1bae 0x37ce2e1819f1be3))) (q (q (w 0x21ba6fac5d51065 0x9d421687951a6a 0x1d3c58981c90a8a 0x17546cb8d8d08ca) (w 0x646ee8df31a6b 0x646ee8ceb00d2 0x13fc27180189bef 0x37746fb81cf0a9a)) (q (w 0x377617c8cf089c7 0x1ebc4228b250e91 0x37743a94b25902a 0x5046ef4ddd9132) (w 0x38c6f48ddc9bef 0x10b454e4df98a86 0x24ec3e0855b1bf7 0x359c36085cf1b5e))))) (q (q (q (q (w 0x1f143a084d905f2 0x34026fcc54b1bf2 0x1eb43a382751192 0x152c2a18df9103e) (w 0x1eec04f888e9bf3 0x150c2a58b251bf2 0x170c2718019033e 0x35a46b3409f80d2)) (q (w 0x1f143a087bb09b2 0x36cc6754d6980d6 0x67c6b481c90a8a 0x1e34139881e9b67) (w 0x25ec0e4854504ea 0x36cc41087ad0e8e 0x170c00c809f1be6 0x107204fc4e300d2))) (q (q (w 0x641318cdd052e 0x33a4488441d8a86 0x25fc41c888f1382 0x150c00c80e3083a) (w 0x377c1338186883b 0x207c0a0827319bb 0x208440a897b0f1a 0x150c2e18019083a)) (q (w 0x136417c838c883b 0x1eb43dc852519d3 0x10743c387c50f76 0x2a6a20ec5c30a86) (w 0x17543ca8bf51bbe 0x206a6d9c0e31bea 0x170c6d98df38baa 0x73c20e8c451b67)))) (q (q (q (w 0x67c271809f03aa 0x216204fc0690032 0x376c42b88551332 0x251c33885cf0ba6) (w 0x504488868d0d1e 0x150c2a5884d0f62 0x67c4dc881710a6 0x35646438858883b)) (q (w 0x10b46ed885710aa 0x19c42e785d31b56 0x1a343478a97128e 0x1ec40a0891101c6) (w 0x642a1854b109a 0x216c4dc84d9105e 0x205c00c819f083a 0x27c42785c3105e))) (q (q (w 0x3524496409f80d2 0x20fc2c78739083b 0x27142e785d31082 0x37d418b84e38cc2) (w 0x37f6034809f0032 0x179a6ffc58f1ad9 0x352639c858f1a92 0x19844e2875b1b4e)) (q (w 0x194c6b08dfe9c03 0x35b2701c3170cc2 0xa3a702c6611ac2 0x30fc10984191aba) (w 0x2f1c44a8dff0bce 0x2ec2703c5d30a86 0x155c216851f0876 0x246c34586f911d2)))))) (q (q (q (q (q (w 0x4741768e051c0e 0x9d40338e0309a2 0x67c2e785d31c02 0x198418b89c50032) (w 0x61a21dcdfd013e 0x37843cf4e039bbe 0x50466e8d609c0b 0x337600c86611bca)) (q (w 0x27c18b819f0876 0x2754388443b9bfa 0xba416383db0426 0x192408e8bb105da) (w 0x271451f8d8d0b1e 0x10ec2a68661062e 0x10ee04f80190306 0x34d26fec54b08c9))) (q (q (w 0x34d62ea87b5039e 0x381e43781390f29 0x6421d8dfd1a69 0xb346a488a08877) (w 0x271469ac0190b9e 0x10ec330809f062e 0x10ee21d801919d6 0x321c6a4c4190bd5)) (q (w 0x317a6fec5b90822 0xd7c33b82130626 0xde428f8c23187a 0x20fc421cdfd1086) (w 0x19842e785d31082 0x1f3c2048019033e 0x13642a188371062 0x382e118828e9c13)))) (q (q (q (w 0x1a42e18e091089 0x317a704c43b013e 0x383e6c98e0d8426 0x3846330835f06ba) (w 0xc4c184835f1b25 0x2f1c44a8dfd1c22 0x174c2a188931ada 0x38563308d609c27)) (q (w 0x136454e842d11d1 0x34043af8da70eb6 0x1aec360868b1276 0x173c70a82f106d6) (w 0x2b6270ac0190ba6 0x13642f5868b085a 0x28f43af8da71236 0x3854137827504ce))) (q (q (w 0x27c0cf81dd1c26 0x170c21d8e090306 0x1a400c85d30b9e 0xa1461e8b2a95b3) (w 0x2d8c2f585930a3e 0x225426c8449125a 0x22643cc8d6d178e 0x2cae2a18c1b0ba6)) (q (w 0xcd26d3c4d904e5 0x247470bc6af04d6 0x5041b48ddf0d76 0x17aa595c0191656) (w 0x150c6b68bc71712 0x331c6fb8b8984de 0x2b640ea8b2b04ce 0x10ec2a18e09033e))))) (q (q (q (q (w 0x2b6603480190b86 0x384434582f116f5 0x67c3aa81dd1a02 0x20e444e81830032) (w 0xa141678d6096f7 0x11242f5892d0462 0x223c0cf866116f6 0x37f416688390a86)) (q (w 0x642e788a113a6 0x2e746ac42cf80d2 0x274c45082cf04de 0x27c56c80190b9e) (w 0xc4c2b08e10859f 0x30f41af8cc1188e 0x15340ee8d970a72 0x1984614809f0306))) (q (q (w 0x642ea8d8d147e 0x280a56cc069059e 0x2dee1338a0384d6 0x7545fa8ddf030e) (w 0x60c0cf85d515b2 0x1a400c82cf1bea 0x1e846ac879e859f 0x15a42b3863c95b3)) (q (w 0x18244ac8e108ad3 0x147c2928a1b0f0e 0x1efc12087c306f2 0x173c2e98daf0f82) (w 0x1e9c2a187b90812 0x1f1426c87bd0f66 0x640cf863d8a96 0x10ec04f80690b86)))) (q (q (q (w 0x9d41394959859e 0x73c3ca886f0e9e 0x1ed426c81c90a8a 0x369c3a94df790fa) (w 0x37da6d3c75f0e7e 0x170c00c89590baa 0x33bc167843b00d2 0x194a167c019059e)) (q (w 0xba408e843b8b1e 0x348208ec3170cc2 0x192419b8bb10476 0x215c08e858f052e) (w 0x215418b88530b9e 0x1a344a381410ba6 0x67c2a1884d1a02 0x378442a411d8e96))) (q (q (w 0x4742e785d310ae 0x20bc04f80191372 0x364a04fc069059e 0x30f41af892d0b26) (w 0x147c216885710aa 0x155c2ad8a690ba6 0x340434586f91b56 0x214c0cf874b03ba)) (q (w 0x216208ec183109e 0x116442b88551bfa 0x149455385cf0ba6 0x50408e81d50f22) (w 0x640cf8543109a 0x27c42d84d9105e 0xb3c42780690b86 0x26e204fc2cf1372))))))) (q (q (q (q (q (q (w 0x27c3d8811d8a96 0x12ec707409f859e 0x19842dc835f187a 0xb3e2a38df483bb) (w 0x32fc0a08ddf1239 0x15242a3806b0baa 0x1a400c819f059e 0x151c00c8ceb013e)) (q (w 0x9bc6ac491d813e 0xda412f833492b3 0xea212fc6c10d6a 0x155c24280a107e6) (w 0x5bc0b888cd0ab2 0x97c34486911276 0x32fc70387950a4a 0x1b442e87d910e6))) (q (q (w 0x15042a3806f00e2 0x2862ea8cbe80df 0x15040378ddf198d 0x67c6fa80a10282) (w 0x27c2a380690032 0x64675891d03aa 0x64622809f0a8e 0x26e404f85470a92)) (q (w 0x79a034c09f0a8e 0x23a2037c0190366 0x1c0c04fc4d101ba 0x1bc18b8d410ca6) (w 0x1d4c6b68dff112a 0x150c0d9866110fe 0x61a037c0190ba6 0x38c40f40dd9192)))) (q (q (q (w 0x207c6ee816f90fe 0x33409441718366 0xf1c01d8005003e 0x194c328861b015a) (w 0x7e330829d1b46 0x1aec3c6868b167d 0x6cc67889db01c6 0x375c3fc403b80ce)) (q (w 0x1bc01d82f1003e 0xd4400c81b300d2 0x1164568875c815b 0x1d6c2e985070eb2) (w 0x13444cf86bb19b6 0x149453b868d0d16 0x1d1c39f8d89026e 0x6cc00c80ad0ea6))) (q (q (w 0x2b6364854306a2 0x3360d98def10d9 0x97e3c685251b15 0x3621d4c1b31bad) (w 0x1f7444687970a4a 0x6cc1d4885f1106 0x1d7c6a5873e81b3 0x5c412f80d90ea2)) (q (w 0x640668543015a 0x1e7a056c3510366 0x149421687a10aca 0x7c268855711d2) (w 0x6cc00c85cf0ba6 0x1c0c03780cd862e 0x1be0d980191a82 0x10f46e988c90265))))) (q (q (q (q (w 0x3666b884d911d2 0x1f8443087991132 0x19c13a81b31122 0x8c46c941338032) (w 0x16e461e8ad9125a 0x23a428f842d069e 0x1e843cf84d90aae 0x173c0d9879d0f4a)) (q (w 0x158452241718ba6 0x116426c88c11176 0x1494283855708a6 0x1bcc2e98171026e) (w 0x4cc0d98d410e06 0x646a087030a86 0x232459f41338366 0x1bc099887f0f2e))) (q (q (w 0x6cc00c827500ce 0x174c700406f8a86 0xdaa099c3170b9e 0x19841338c01120a) (w 0x1d4c39f85250366 0x33c3618693167e 0x13642ab8a790e06 0x1cfc29281330ebe)) (q (w 0x150c03787510ea6 0x194a037c1b30032 0x28fc6c6858f013e 0x350438183170cc2) (w 0x21f204fc1b30032 0x3504381809f01b2 0x1d3c3ca84ff04ea 0x21743ec887300d6)))) (q (q (q (w 0x2b4037854d10da 0x640c1806906a2 0x19c466c406f8366 0x300c4dd868f04ca) (w 0x2b60d980e3013f 0x13ec22485bd1625 0xc740568829104e 0x3662e985cf05e2)) (q (w 0x364a099c95d19b1 0x5c62dc8d59050a 0x221a12fc2851abd 0x254a1d4c5d31a86) (w 0xea44448a51063a 0x379400c43a98b9e 0x1216464873487e7 0x1e7c61d85251af1))) (q (q (w 0x332c589856104b6 0x19846bf84491b36 0xfcc00c85d300c6 0x12143d0425b8366) (w 0x24b410444858366 0x11246cd8ccb0b1e 0x99c1f9825b090a 0x38c00c86610b9e)) (q (w 0x13446d282b684b7 0x12161a58dd0856f 0x96a344c61d0e71 0x174c6f5425b80d2) (w 0x96e12d80190b9e 0xada364ce050f41 0x174c3648a77069e 0xfcc0d980190b9e)))))) (q (q (q (q (q (w 0x194a15bc06f06a2 0x173c14e8d9101b2 0x155c26880190cc2 0x149459f868b0df2) (w 0x96c15b881f0f1a 0x1bc1a885430366 0x36603780190752 0x4ce0d9813306d5)) (q (w 0x96e34782650d51 0x50a15bc4491ab1 0x640c182631a0a 0xd4421785430366) (w 0x366037801901b2 0x4ca0a1c34b1b9d 0xbe4056826704da 0x206c436814310fa))) (q (q (w 0x2b6037801901b2 0x108436b81f10791 0x36633080771962 0xabc65381f11a45) (w 0x33c5b541438cc2 0x33ec65b842d04c7 0x4846d143a9869e 0x366c04b809303ea)) (q (w 0x11c1d48449069e 0x150c0c1806902ca 0x642e780d9138a 0x24e18b8661138e) (w 0x90c53c82f5067d 0x338c65b86d7019e 0x27144e389cd069e 0x174c3648661062e)))) (q (q (q (w 0x121206cc0190b9e 0x3641a78d9b193a 0x1b2409b85250126 0x60c2e785d307e6) (w 0x27142a181b30032 0x2b41a88661062e 0x1984684409380de 0x78c26c837881b3)) (q (w 0x36438086d30d72 0x1ec10b8c108243 0x7d20f1c03501e2 0x24241d441f58696) (w 0x7d401b80970892 0x173c09881b3069e 0x59402380770032 0x344a0fac1830a86))) (q (q (w 0x5940fa83130612 0x15420fac5430306 0x7d415680e7069e 0x2b41a885431836) (w 0x2c20fac06900de 0x2c609681250932 0xbd601a80f11632 0x50c32381210fc5)) (q (w 0x3262090c661138e 0x2e5c19f834b0426 0x1faa0a1c34f055e 0xea645d889509b2) (w 0xea46c38db5178d 0x174c27081210286 0x4862a18c1b0b9e 0x4820a1c34b0015))))) (q (q (q (q (w 0xd440d9801905ea 0xd3c3888dd08243 0x306c09083130612 0x150c049835103ea) (w 0x2b4037818300d2 0x646e2806e8127 0x3466a406f8126 0x37340374093800e)) (q (w 0x2b6330892e80df 0x4861a5834f1b95 0x2c6417680210161 0x27320fac66101e2) (w 0x112412f42f58ac2 0x34005816884bf 0xea61428a8a82d3 0xf263308c9b1995))) (q (q (w 0x2ec401c861f0ca1 0x2d521f9c66118ce 0x379c414442f850a 0x12160a085cf0366) (w 0x366c1d4835d0791 0x378c6f284850892 0x173c2e181b31b8e 0x373a1d4c0190ba6)) (q (w 0x363429c8df1187a 0x60c1d4854d147e 0x1bc2e181b30032 0x12162cd86528753) (w 0x12662f58e0b0bcd 0x2ec432884f30db1 0x13863308317138a 0x19244c7822b18bd)))) (q (q (q (w 0x347c70644f38cc2 0x19844e281690c3f 0x5a60c18543062e 0x317c005800703d5) (w 0x19844e2898f09e6 0x19843888db889e7 0xae41158bc48c8f 0x60408c82e905da)) (q (w 0x191c53681f700b6 0x198418b89c509e6 0x8a4092405b8a7a 0x304073800d05da) (w 0x13841ae816900b6 0x198418b89c506be 0x35b40ee8a3e80b7 0x13fc29c8661138a))) (q (q (w 0x60c034805b0a9a 0xea418b806f0032 0x4660f7818c80b7 0x138c00f8de90ff1) (w 0xec3a3401f8366 0x7c53a82f11bd2 0x173c2e981e71416 0x6cc00c80691bda)) (q (w 0x7e037805b0b86 0x2fd440d8ddf15dd 0x17540d981831066 0x1bc2e18019003e) (w 0x2e343cc401f80b6 0x1a2c35d86f9019a 0x380413a8067198e 0x642e785d309c6))))))))) (q (q (q (q (q (q (q (q (w 0xee2a183170366 0x6cc00c8cdd09c5 0x380a01dc3170076 0x60c2ea883317ea) (w 0x60c03580cd8366 0x1a246c641698032 0xec0b4818d9b9e 0x1a402d801f062e)) (q (w 0x323200fc06f0032 0x174c420883f0b72 0x211426c82f90b9e 0x6cc0c18b25102a) (w 0x5040d98de68077 0xde467984fa80b7 0x35644158593050a 0x209c2248dfd125a))) (q (q (w 0x1f2c40c897b1052 0x173c2e98da900b6 0x170c01d8df90812 0x370a01dc1b30032) (w 0x28fc6c6835f187a 0x153429c81b31be2 0x170c00c81830076 0x16c01d8db280b7)) (q (w 0xee0d980190306 0x210a02dc1b31c05 0x2114420883f09b2 0x19843e78831106e) (w 0x384a0b4c5430812 0x7760d980191c2a 0x3564145835d02e1 0x224c6b688950892)))) (q (q (q (w 0x1aea0f3c5d30a86 0x6cc1b4805b1c2e 0x7740f381410573 0x232466341dd8032) (w 0x7745958da700ce 0x173c2e981690a86 0x170c00f803b0032 0x16a0eec1b300de)) (q (w 0x7741338b890282 0x642e785d302d2 0x7c01d85c30366 0x281445d403b80de) (w 0x370c216849882d3 0x24ec1af8c3d11d2 0xae4360851f17ea 0x6cc0c1836914ce))) (q (q (w 0x17544198d8d147e 0x33020eec0191b2e 0x34a4066835f06ba 0x13640ee826f04ce) (w 0x175451f8d8d10fa 0x7c01d85c30032 0x1ac59f401f80de 0xd2c1a787951b86)) (q (w 0xda435d868b06a2 0x151c65f81b30306 0x1d3a01dc0190baa 0x175401d82751b8a) (w 0xee00f85470032 0xae2037c3510f29 0x16e0a0805b04ce 0x28402d82cf0031))))) (q (q (q (q (w 0x7e00f803b0032 0xfca01dcd830031 0x2c4c66285bb063a 0x22742248d9b085e) (w 0x173c4e988a10b1e 0x11241668b1280b7 0x23143aa85cf1142 0x60c2a680e30032)) (q (w 0x7c4408821114a 0x28600f80191b06 0x229418b889d1a69 0x60c2a680a1003e) (w 0x153201dc01f0076 0x229400c818300b6 0x60c1c380191b06 0xec03481a50f36))) (q (q (w 0xa2c66b403b803e 0x33c4483875480b7 0x64410897f01c6 0x2b22050c639003e) (w 0xd244628cc5019e 0x33600c8661069a 0x7d41668d870fcd 0x1aec4ed82f1138e)) (q (w 0x3343cd8b3f0d16 0x19843aa806713a6 0x284447801900d2 0x220401d81830a9a) (w 0x60c2a68907003e 0x646c1801f0032 0xd443cd403b803e 0xee00f803b034a)))) (q (q (q (w 0x2e7413b8d591141 0x37f445140a184de 0x173c4e98ddb1142 0x20e42a1888f0282) (w 0x1a3434789470ce2 0x50400c8aef019b 0xec41c8543111e 0x77600f88811042)) (q (w 0x198417480e71a45 0x7d602c809683cf 0x2282066c0cd0e69 0x331415cc5cf00b6) (w 0x7741c3835f06ba 0x77600f80190306 0x7743cd81a50199 0xec44080191042))) (q (q (w 0x33600f8543111e 0x19844e980a11ac1 0x33141898543111e 0x20e400c835f06ba) (w 0x286066801f0076 0x116419a86b10959 0x79c2db88a30476 0x1dc212838b0afa)) (q (w 0x33c07387e707c6 0xc241618c8905d2 0x112405381e3198a 0x173c4e982b91142) (w 0x223c44080190cc2 0x2841c381dd8a86 0x223c0a080cd0306 0x7c01d88390a86)))))) (q (q (q (q (q (w 0x377c68087548143 0x223c0a0801903ba 0x2843cd81a50a86 0x7c01d8839019a) (w 0xee00c801f19d6 0x28633082351885 0x6400f8cf50075 0x150c2a587b8803f)) (q (w 0x1ed42a2886e8077 0x151440f40cd8076 0x175406641dd8f5a 0x6fc0e3873e8573) (w 0x1ebc2a58df4859b 0x39e07386ce859f 0xea62a485471889 0xfce33083250909))) (q (q (w 0x121617c84d90c85 0x126624a849d024d 0x152c270ca3f0031 0x13ce2a58d8c89c7) (w 0x32640058c9b07cd 0x1e92344c5450a96 0xbe443e46a99aaa 0x152c62a46b19036)) (q (w 0x136453346c99b1a 0x19140df85250f8a 0x152c01d87b70f0e 0x48400389968db3) (w 0x1d4a090c34f0696 0x48466f83f3184e 0x6fc1b486c11276 0x15141a880cd1af6)))) (q (q (q (w 0x1e523eec34f0c8a 0x210e1a887eb8baa 0x299c26883f30791 0xd2c42181bf0a4a) (w 0x151460d87dd069e 0xd441a786d90c8a 0x6fc6de8d688fbb 0x1eb43c387b50f8a)) (q (w 0x2a4424248438f6e 0x22640908d3109b2 0x4862a280cd03ba 0x24ec0908dc318dd) (w 0xda435e86c111b2 0xd441a587eb037e 0x151460d8dd5069e 0x1b2436c87dd1086))) (q (q (w 0xd441a5801f0032 0x13641c64121869e 0x9dc27987c083bb 0x166c1928cc2871b) (w 0xc9613783c90cc2 0xf264218d730e81 0x1ac429281bf03b9 0x1b26437879510fa)) (q (w 0x2c003800d0ded 0x26c02284068db3 0x1b22203c5eb013a 0xf242a2854b0baa) (w 0x1b261a5835104ea 0xdc3608673080d 0x1d440df852506ce 0x21fc3cb89770fbe))))) (q (q (q (q (w 0xc941e485450d92 0x4841378275071a 0x641a58351069e 0x641678069003e) (w 0xea400c4121803e 0x486090801f064b 0x1f041458037080d 0x10b421984310e82)) (q (w 0x149449d80cd0ab6 0x6fc1b48a670d82 0x11246e1438d8f0e 0x1f043a08037080e) (w 0xe34137827704ea 0x301423287c509b2 0xd3c1a8834b0f6e 0xbb411480b0871b))) (q (q (w 0x306c6b785510626 0xd3c1c6854501da 0x64330834b06a2 0xb3c0908069003e) (w 0x641d4801f0032 0x51c55840b1803e 0x13c406481288243 0xb3e2dd8b128453)) (q (w 0x1b5a11ec23d0669 0xcd60058007001a 0x17ea1c6c1bf0f29 0xb521e4c29908b2) (w 0xb5617c82991256 0xe1c3c3835d1ae5 0xb543d6863d037e 0x1efc3e282410f86)))) (q (q (q (w 0x17542e984650f6a 0x170c00f8019065a 0x1c7a1c3c0b1065a 0x17d40e3840792b6) (w 0x157430484590e9e 0x311c1cb887b031a 0x2c4c1378c8719fa 0x198461f8d7d0b1e)) (q (w 0x363451f8d97065a 0xb5440d418d8baa 0x89443d89e518be 0x370c66085611a52) (w 0x19841af835d188e 0x363451f8d97065a 0x23c42ab42d58baa 0x6fc139852504c2))) (q (q (w 0x136416a87951c0e 0x30a4066818d10fa 0xcb42e186610baa 0x16c41278c46831b) (w 0x18046ab860284c3 0x15140c642738cc2 0x7c00c83870a96 0x7c00c83a90162)) (q (w 0x1eec67688068163 0x7e058801f031b 0x4b2058c59b1789 0x7c08e42d58652) (w 0x15841e488588653 0xe5c49643878aba 0xe5e330858f0b72 0x21621d4c9350f21))))))) (q (q (q (q (q (q (w 0x366c66545519a9a 0x3494303463d8cc2 0x174c42a46738b0e 0x7c3eec7fd0d93) (w 0x210e00f89b88fd7 0x16441dc802d0899 0xaa460348c98cc2 0x2ec45a642a98e86)) (q (w 0x11242f3855d0b76 0x9b442b858f0c7a 0x214c33084590b9e 0x151c42588170ffa) (w 0x18f62a88543109a 0x29c417834b180d 0xb6c02d84490532 0x1ab42e7826d10ae))) (q (q (w 0x151c425814b0dd2 0x432478c543109a 0xb040978129006a 0x28643a180cb0556) (w 0x23240538389180e 0x215c02d84491622 0x23c442c85610b9e 0x198431e885b09b2)) (q (w 0x151c42580e310a6 0x1ec4033874b102e 0x2c445d840cb8ffa 0x214c2e7885715d2) (w 0x1a4c0c542ab8ffa 0xe1c0a0863d8e3e 0xd24603438781c6 0x2fc43c88d9b085e)))) (q (q (q (w 0x212c4278c03034e 0x12a2478c7b10a8e 0x1c644b485f51a7e 0x20bc478868d0d1e) (w 0x173c42b858f070e 0x1ff422c82ab0aba 0x212c0718543109a 0x1ec406588170a8e)) (q (w 0x213c19487eb1086 0x1fac2a88069003e 0x5041d442ab803e 0x1a4c601818b034e) (w 0x150c426814b0dd2 0x1ec4065881701c6 0x136403483290fd6 0x151c42582ab10b6))) (q (q (w 0xe1e00f884f1086 0xe221d4c32d1bf9 0x232402d8c1d0552 0x214c3308c0317e2) (w 0x205c3d885471096 0x19ca154c5611622 0x12a425584530716 0xaa4347867112d2)) (q (w 0x173c42b83a9105e 0x13641c388590ac2 0x38c06582ab10b6 0x1fac42185471096) (w 0x1ff442780690cc2 0x7c19487b1102e 0x32e0d3879080d3 0x1e42154c5cd10ad))))) (q (q (q (q (w 0x69c53c42ab8a4a 0x163c20e83968653 0x1ff44298249070f 0xb3e47082ce8753) (w 0x163c32484f11762 0xea43f5441d862e 0x2b221d4c01f1086 0x271c62344f18cc2)) (q (w 0xf8c6ac87d5049a 0x215c2d885af0832 0x1ff433085cf1b56 0x24542fd455181b2) (w 0x19844b4871b0296 0x38443c8464988b2 0x1164429882f1a5a 0x213442c85471096))) (q (q (w 0x361c3ea46738a86 0x1bbc6d58673138e 0x3642a8855d0c92 0x212c26c87fd0cc2) (w 0x213442c885b0a8e 0x35244ea40d98a86 0x17042e7885704a6 0x3641898309180e)) (q (w 0x5443ea40d98ffa 0x1fac06c88428613 0x7c42783a900d2 0x9266fe824881b3) (w 0x151c3fe81e7055e 0x9220f3c5610a86 0x79c1898c07183a 0x3642b087fd0df6)))) (q (q (q (w 0x7c03487eb1086 0x1a61268c98803f 0xc8445d40d98462 0xc7c66241e7916e) (w 0x1c440068d228493 0x1ed4680874e849b 0xd641aa8c9a8627 0x2cfa2a8c2890753)) (q (w 0x1cfa324c5251282 0x49a339c1a70362 0x1c4469147eb8052 0x1524330824c9087) (w 0xb0c1fd424d8a8a 0x326c12648c98cc2 0x1d9c1ac8248849b 0xd54662424986de))) (q (q (w 0x92612482890506 0x8e2323c00d0c8d 0x84c27885930236 0x8e60ec8b9a8237) (w 0x1d9e3398b450e81 0x2a6a478c56f04c1 0x2aec1d44905834e 0x3634483c5b904c2)) (q (w 0x7c00c84e1122b 0x326248ec01f068e 0xf9e64d83e718e6 0x982495c347003d) (w 0x1e6a130c5b90752 0xd5466449358346 0x250600f801906b2 0x37624a9c4410bd5)))))) (q (q (q (q (q (w 0x1a3434789470ce2 0x25760d38a7692b7 0x9864a08261003d 0x344a0c5cf0dad) (w 0xd6c60d800b000e 0x642a1835906aa 0x24ac130891d003e 0x24ae26c895c84c3)) (q (w 0x10fe21f80670c91 0x152c01d85250f0d 0x242403380de932f 0x11944d3829d1c02) (w 0x1d9c2a185470642 0x152c4e7831f06b6 0x37e00c85d30b9e 0x1e7c44a892b104d))) (q (q (w 0x34a20f3c1e70f7e 0x354c6b6492b8512 0x1d9c2a181e71256 0x173c2a589cf06b6) (w 0x98406f80190ba6 0x2f5206fc01f123a 0x151c06f81e7868e 0x20e206fc01f123a)) (q (w 0x24ac1a3889f047a 0x2704577868d128e 0x1d540d188210a86 0x1eec1ad879b139e) (w 0x68e2a388810a96 0x68c4e0c5cf1141 0x98400c891d01be 0xd5432340df803e)))) (q (q (q (w 0xd6c60d81a386b2 0x222421f8750938f 0x200c3cb87b710fe 0xa2408d836e887f) (w 0x7c13080df061e 0x136414e88be940b 0x13c40678a7909a2 0x173c6b687c10f42)) (q (w 0xd6c13089cf0ece 0x152c502801f01be 0x281421f8019123a 0x151c13089cf0ece) (w 0xd6c48e854b0a86 0x46c124443f803e 0x9844e0830f0512 0x10fc403801f01be))) (q (q (w 0x1e040e28856803f 0x6cc0d6876e81bf 0x6cc0e287628237 0x9861c3877e8493) (w 0x1efc3db8c571ad5 0x1ecc4cb84650076 0x151c2e985d50f4e 0x9861308780861f)) (q (w 0x84c694822d18bd 0x30f41a88c071bfa 0x28b21c3c66106be 0x215c1c38b75088a) (w 0x174c2e78dab10aa 0x35426d8a790f22 0x1dbc42588530236 0x150c00f884d0f62))))) (q (q (q (q (w 0x326c42143878a8e 0x1c3f1443f801a 0x187a232c00d0016 0x2acc0d144f18cc2) (w 0x69c3b0461f8cc2 0x6e43c347a7835a 0x1e823d3c7a70ec6 0x2aea3f1c79f1256)) (q (w 0x187a421cd6d178e 0x1f8c4218a79019e 0x306c2e785d30346 0x1c50b86d68347) (w 0x326461d800d0016 0xd540d1830d0752 0x306c2e785d306b2 0x1e8406a8a788347))) (q (q (w 0x7c6b687811112 0x315c0d1461f8b9e 0x7c18785430a8e 0x98426d861e8347) (w 0x68c1888a89134e 0x174c2a3801f061e 0x1e9c2a18c1b0b9e 0x22b419a41a3803e)) (q (w 0xe1c1ad81a284c3 0x1dcc272887c8347 0x2aec1ac8cc0861f 0xc466c68d970baa) (w 0x224c232433586aa 0x11962728844870f 0x26e230fc30b065d 0x21ea0d1c1a3066a)))) (q (q (q (w 0x30f437d851f06f2 0x21740668c5b10da 0x28fc6c683110fb2 0x2b0a066c5d50ba6) (w 0x152c066433583a6 0x33600f81830a92 0x1f8e3ba81c30ea1 0xc42421c7570125)) (q (w 0x1cfa183c54b060e 0xc4666687610386 0xc1e2a28307138d 0xc341ad83350621) (w 0x47400f80cd060e 0x94420840cd8346 0x11943b6411d900a 0xc1e65f886c8347))) (q (q (w 0x75e14381d71855 0x156418784311195 0x70c3b143358aae 0x6b439e44118362) (w 0x1e52208c4110e82 0x1e82232c7730372 0x317a39fc7810372 0x18d43f6491d9912)) (q (w 0xd5c1a98386932f 0x266e388899a870f 0x23324d3c0670091 0x38324e3c14b12d6) (w 0x2fd24e7c1ff0c6a 0x28160c4818500e2 0x1d22505c49f0999 0x61403387530282)))))))) (q (q (q (q (q (q (w 0x40c0f84a2d8312 0xc4c4374a5181f6 0x2f3450543139066 0x34644a74a0b8732) (w 0x23e455f810b1716 0xe645e68bd1093e 0x12445c7449f9902 0x133247cc3990216)) (q (w 0x1c64f4a6d8732 0x33459e4a758016 0x308c41b4a7786c6 0x17ac1fc87d694f3) (w 0x24a3ebc399129e 0x6c4339875706a6 0x19ce2e787808127 0x1d5e54d88cd0f31))) (q (q (w 0x16da544c1d91585 0x1e7436c4a9183da 0x1e0426d88888db3 0x1bfe0a386fe9563) (w 0xf2559c59509ed 0x25604a80990782 0x32aa1e0c07f0339 0x3b407b4ac38322)) (q (w 0x29061688a4081ef 0x283a47fc63311fd 0x7240c94a0f8a86 0x27ce0e589f28327) (w 0x2d72163c30b058d 0xb242964ac98c5e 0x2b463138cca8a5b 0x33c2462c1af1189)))) (q (q (q (w 0xc5427841af835e 0x23e62a388f889e3 0x127a505c5471415 0x15a415e449f8a8e) (w 0x15843168600857b 0x2b0e0598ac295b3 0x2f2a574c631194d 0x7fc2784b118c4a)) (q (w 0x23e631988f889e3 0x1922592cc771a89 0x18cc5054649834e 0x127e319849e9417) (w 0x2d92595c37f1861 0x32623e8c7d1004e 0x4e452e425184a2 0x2cfe19089cc94bb))) (q (q (w 0x27025a2c0fd13ed 0x1a1c42f4b4d94ee 0x340f583a096ab 0x21c21d0c0070016) (w 0x7ba5aec8a10b9a 0x136441c4b65855a 0x24d43dd4835906a 0x1d623b3c7670eaa)) (q (w 0x6843cd493580ce 0xccc58d85fc8343 0x127a5c4c6af0dd6 0x2f445908a0b0456) (w 0xc3618689ce893f 0x1f7c64784d91989 0x2e2e0318a0e9417 0x22fc44484d91141))))) (q (q (q (q (w 0x2e6e41a8844971b 0x29a25e3c5251131 0x9243d84a698362 0x70c3a54bcb8236) (w 0x30060e7898c97eb 0x50a608c15317b5 0x14943724143869e 0x308e03e819c983b)) (q (w 0x69c3c8814d0611 0x39a184cc0b0f62 0x52437b40e781da 0x147c3974c0b82aa) (w 0x1cbe28e851b08a6 0x1dba613c0770b49 0xf7c3c44bf597ea 0x32e06587b09857))) (q (q (w 0x13642e186370991 0x2f644ca4c3189a2 0xdc005499582ae 0x3116156833e9887) (w 0x1bf436188d917dd 0x176c46d4bef8e06 0x177e5f7855b0bbe 0x213246dc6311685)) (q (w 0x6cc3c342ab8556 0x1ed2065c0cb037e 0x14625a1c8490366 0x6cc3674bef8a72) (w 0x32c184814d188f 0x311e62387d4829b 0x321262fc039012d 0x93c50b4c678392)))) (q (q (q (w 0x19746954c6f9896 0x2bd605e8af48cbb 0x2652639c8e10845 0x181a4cac4a302b6) (w 0x1cf2643c0b90176 0x302a646c1c7038a 0xc261848159037e 0x53606581510299)) (q (w 0x1bda0a8c449184d 0x6f43a54c0b837e 0x214a64fc2cd0f22 0x10a2653c7bd0366) (w 0x112468e4cab8892 0xd9c47b83329963 0x29c247bc6c10d6a 0x283a65fc3df16ee))) (q (q (w 0x11e44d84cc3873a 0x1f421cdc0050736 0x15ac4784479800a 0x161432582ea8fa3) (w 0x17fe31b8b210bfe 0x10a2325c15b0781 0x58457f48f180a2 0x56c4c449b18012)) (q (w 0xbbc076832a9313 0x7dc0f581ef0232 0x2a9428d41ef83f6 0x18d40f74aff87c2) (w 0x169603f85a4998f 0x23bc5ac81f11641 0x118c08548ef8732 0x27764ee8a2896b3)))))) (q (q (q (q (q (w 0x356a4d8c3e11361 0xf8c4774a419482 0x1ea2664c8fd129e 0x27da1fbc94f07ee) (w 0x7dc64047a981d6 0x2f9c0f88be703d6 0x5540ac86d683d7 0x332e31686049903)) (q (w 0x22da500ca01102d 0x1332666cd8f0b9a 0x141a013c0270046 0x23343768cd58282) (w 0x1de40d487ba99af 0x2d0c43841a98822 0x227c0d988548823 0x336e0e387589687))) (q (q (w 0x1dfa66ecb430f7d 0x27fa66fc855038a 0x15ac6354ce385f6 0x336e66d889e98d7) (w 0x1d52677c6150679 0x323664687790382 0x33d642485d110a9 0x3312389c3fd0e25)) (q (w 0x333443b4cfb86a6 0x2d438348779b1e 0xff42028aa08e0f 0x19342ba8600880b) (w 0x2d9e5b387be999b 0x1e5266fccdf113d 0x33f6438886f1a5a 0x213c3cd81a50f75)))) (q (q (q (w 0x33545b340cb8196 0x21c42e8889e96cf 0x25964b281849a03 0x2e1a682c01f1795) (w 0x183429f4d098b72 0x346648c85610806 0x21c449985cd1141 0x138444e8d1916ea)) (q (w 0x19a617f86689a3b 0x21bc68fc5cd112d 0x1be43758cd51a4b 0x1c44162812b066a) (w 0x303c1e38453097a 0x2e0c56c86030456 0xe542e086570772 0x24642b082411266))) (q (q (w 0xe242a4862f0a3e 0x346429e8c6b0a76 0x9062708d1d159e 0x2b3c2a48d051a39) (w 0x2fd442742418482 0x2e244f842c5991a 0x223c427879b199e 0x1c1c05643358196)) (q (w 0x7c1934395897a 0x333426545c18592 0x2d9c42644cb8c5e 0x1b0c375836719fa) (w 0x307c2ac87030df2 0x14fc1b08253080a 0x76c2658453091e 0xcd42e08aaf062e))))) (q (q (q (q (w 0x29cc326851f0b1e 0xe54178862f0c22 0x1524065832d131e 0x2dd42cc89cc866b) (w 0x18443268cf7066a 0xcd656782410c5e 0xcd468c859516e9 0x9043088cf70c9a)) (q (w 0x249c48f42418c5e 0x346427042b5856a 0x906120835b066b 0x21221cacccf0665) (w 0x314427e438d871a 0x132e6288d00880b 0x33d427ec80106d5 0x16141128c9b054e))) (q (q (w 0x195c12a86010c0a 0x9fc59285e704de 0x1b0c1e188771386 0x13445e585570e06) (w 0x2dd429e88e30996 0x18bc25789c3066a 0x90456784b50a92 0x238c24a84050a3e)) (q (w 0x12bc4e183350a7a 0xd6c3178241159e 0x12bc39243c3866a 0x19d419982970c0a) (w 0x1e6c09c86a30de6 0x18443178871113e 0xe3421880de880b 0x141a218c5570aaa)))) (q (q (q (w 0x19d466783951636 0xe5637c86eb0e06 0x15241ca8b130861 0x13bc268862f0e4a) (w 0x101429f840307fa 0x9041e18611092a 0x130c38843958a3e 0x2b3c25780ad0c02)) (q (w 0x18bc1ca835506b2 0x184424a853f070a 0x2c921c2c2410786 0x299c137853f07fa) (w 0x147c26887990372 0x13bc3bb8495111e 0xe5642682410786 0x225c13bc2770031))) (w 0x147c4268a67072a 0x1ddc3cc81b909a2 0xf0c1c2888f09de 0x3958482)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,46),(15,1826969),(19,9076798002144061022343),(22,9076843043635678552231),(29,122609438769182),(33,12987052816778589241376),(36,284753715345052483775252078606),(39,8191178615430451511443),(45,132505044066449),(52,1026919682966642856),(53,927828394320977935),(55,113262247657500),(57,1582191371073917348503010435743750),(72,34760011924705551143452694),(73,58337017233051122510602271),(74,435805674616520401644369838214),(79,1764730584649793254458840997609486),(80,124259780731049),(83,1085496716772614289),(84,282270278373146871828672757766),(86,1121529912845025458),(88,1121529914052772009),(101,105563720744993),(102,1004403328727646255),(108,1049464069583937707),(110,2398292919958622126094),(111,8855301930079440609313),(115,6752197464743073595422),(123,824246153117777944),(131,963870386419859607),(133,118761685926095),(140,9076626847211648532614),(141,864774697848676383),(142,133606435012781),(143,458091013175300982749267083404),(144,5866771764703841624203),(145,12550733920),(153,240186664156269352916145717279),(161,125356876300427),(165,12618090910408166268950),(166,58035339135439730027274273),(168,8892389111500119351435),(180,1117021362931564587),(183,8043744286519219970071),(184,72846451628431127596040337),(191,999912926259847239),(198,14966063134),(199,132506923114641),(201,716158662683549838),(208,702614320642777113),(209,9150422813660022513722),(212,86871620321313),(215,2398328957001978265617),(235,1121502421430018193),(238,36573585126071831024304160),(241,932345738448478343),(243,117660697673814),(244,23757406307),(245,614092617278828933957412864138),(246,94018043199622),(247,614092615507828886501460099206),(248,124804368777350),(250,62870046285209169762017416),(251,92918531571846),(252,95117554827398),(253,99515601338502),(254,8892330562506611876041),(260,16242262243),(263,1324083581899038726),(268,1108009766436126854),(272,67101286662874168734933134),(276,75263491412736369298186390),(284,1085473625417654417),(286,1414189110826229786),(288,73450397984372782437875771),(290,102266125508746),(291,1053945129088532618),(292,711652310518341665),(294,73450656261288018413158559),(296,1067478468093370536),(301,10588683330128273858582),(303,72845418363038630533013646),(304,1080962878159519856),(305,45640528773177699329105946),(312,117269494144196338226946082),(313,73753441132048326315131060),(315,7583834161),(316,1080969473349263407),(319,125359158403281),(320,7121262966551994310710),(329,131954281685136),(330,684627416971264024),(334,136903694557337),(335,11289920813158069854226),(336,11289920815357093109778),(340,131954280882240),(341,8043645193034236928064),(345,1094477525801844870),(346,4381461043096104420541146531512456),(347,1085496716705530001),(348,122601586679838),(350,7626485626920758319577906935300162),(354,105563317993505),(355,1121523862846480534),(358,702640713217089569),(359,75264524660125465115746509),(361,12618090910408166268998),(362,41210449345230768672792641907717226632),(377,1121490875818827806),(378,16309420259),(382,1441187618443493401),(387,1004415972641783886),(388,58035339139943329654644769),(390,1089977225179488425),(391,9150512885652569923662),(392,702645114417979425),(393,5801308950768048777645503533146144),(397,9187586567820849717429),(400,16712081601),(402,14967037982),(404,3579078226246335963158),(407,1121531561642492085),(410,8966113035201688486044),(414,136905574195416),(438,963870386016215063),(444,156547503022197383356218251001466475266080),(445,14794739153262386675778),(446,119311374590104),(448,1121531562515153048),(450,4929204956426936753499414171705403),(451,981890832914423898),(454,7600923335265207566369),(455,103375185250551454533009480),(458,4929204956426936753499416588156987),(459,9187577559523358703839),(461,74357867112334299826929799),(464,609135416439017334012080652456),(467,74357350589983389159514265),(468,15235293352),(473,16926990841650492131713038),(476,135255098466470),(480,8191286701271417012363),(481,74962366929142210520268859),(484,111829881506892948957519927),(486,100066833784975),(488,1026942225639629000),(489,1108009767040114823),(492,8412670174545636294795),(499,71032435610616092207415434),(502,8966117539901095518355),(505,9187564038827596390553),(507,8634071641874916573391),(509,1108019114164002994),(512,435806883542358030672054009992),(515,203963769421856),(520,927847086958428193),(526,75264524660125464780005529),(535,1085496718383227025),(538,927820695659610193),(539,1108013065574998151),(541,1121531563320475832),(543,609139949984645883962880000168),(549,1085492868750647441),(550,132504641470609),(551,65592121861922765657014416),(558,12470404365078758055954),(559,12470512453668838203410),(562,7600761203479598972961),(572,609139647531830051968814014599),(574,16711925943),(578,113643491624268673533354039),(588,8154420235271450837128),(591,9150675063626324959439),(600,75264598474123358255087816),(603,9187564038827529142423),(605,136905507045596),(610,9113587888804125139090),(617,1089990971155439762),(624,1917134),(625,15705301151),(632,1121518915245498537),(633,131956361912367),(636,136354006220952),(637,819754099772031030),(638,96723215973969593341706272),(662,12282405014),(665,1026942225773822109),(679,8191178615430451503246),(680,132506386440369),(681,8966176086144348250251),(687,1621353595046060072),(689,3579060201952221806617),(690,136905372819664),(692,206716307021912),(709,34760233285634986286137366),(710,1621357445551554600),(718,1085481872895901865),(719,1121530462063894697),(720,1117024664621220008),(722,8670969628123867635851),(723,9187586567821520969938),(730,1121529913650462902),(735,129206509478058),(737,117660630597718),(740,1099010266179010764),(747,869291496448458905),(748,16510542031),(750,8191286701821508370577),(751,36574175444400737622622240),(753,8892389113699277291697),(764,13651113095329869389874),(766,12765561280206010277917),(767,40380168687602660638472565512914387094),(773,8670969627573977489550),(774,133605831139541),(775,112443752355270242096283730),(780,16107421726),(783,1121531561642483893),(784,1819479540909793286),(785,1117025764334338260),(788,1121521114201645228),(798,1670852505929695246),(802,1121528809910419486),(803,68916999794653686249390248),(804,3579078221848289452046),(805,8191340770855560069259),(810,136904768684213),(814,1085492869354709168),(818,14351864145614343323654),(819,116009685147786),(820,960678044181140015910979174434),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,3449143),(825,131951596265496),(826,3547451),(827,837768498281513018),(828,3481873),(832,3449113),(833,3514649),(834,3547417),(835,188022327369750),(836,71032804622058760063746207),(837,3383583),(840,3514655),(841,3547423),(842,999917328870596743),(843,3187043),(844,16309272759),(845,1751925546499235846),(847,3186995),(848,133606770196510),(850,136904365957321),(852,9150404801458388541468),(854,3547447),(855,3383611),(856,9150512902143969075257),(859,13872496542762679066649),(860,80273610948675),(865,3547457),(866,3187015),(867,2028448957264014187361744988487686),(868,128655745876015),(869,14647165200672710262850),(870,14942313105852063088706),(871,711649014735487006),(872,15052993570294320398402),(873,1089951383434608754),(875,1080944184179867760),(876,810742502202245148),(877,1121528812796502221),(878,3187027),(880,74357941011906633402073300),(882,284755528881373903497283764246),(883,1121529911972389045),(885,3383643),(886,2842911),(888,3514715),(891,702641815480746012),(893,133606434857141),(895,8191286701821508427915),(896,1116972981198831736),(898,1053922586415644778),(900,1103511116020621519),(902,1085496717980950733),(904,1026919683100868776),(905,132505983885488),(906,128657021952147),(907,3383667),(908,3416435),(909,3449203),(912,12618009843415447429145),(914,1990878),(916,74357129233564152190124167),(917,36574286124867380446691360),(918,4464634531228745654297),(919,4503237210804313755287719671758870),(922,86441553801710807428620317),(923,1108019114164330709),(924,136905574195384),(925,6899901992032109551670),(927,8855139800492855271457),(929,1108019114164265138),(930,128656686366774),(939,86446239585456102966550550),(947,86871888756769),(964,1058470170803519626),(965,6715331001493094449206),(979,711654513232846881),(980,932333094467477639),(981,1058466322915647630),(995,1117025764669882573),(996,819690869933482013),(998,819735405792378934),(1000,15772459194),(1002,864771402066083904),(1003,596757829287337019965366198448),(1005,927821796849270862),(1006,15705047104),(1007,963869287847886934),(1009,7895891089862395871265),(1011,80273610948704),(1012,7822338331537795268742),(1013,65288156192370657376403591),(1014,16510574799),(1016,1121529914053034197),(1017,1022417731398590602),(1019,119861331779735),(1020,14564114486),(1021,16107618358),(1024,1116992773347090489),(1026,133606435012778),(1028,68916963049799721508454542),(1029,74357350589985035205591175),(1030,819684821210210321),(1033,1058448728715903115),(1050,963872582959571002),(1057,810742502202146832),(1083,16108044494),(1121,999912930287362190),(1122,292759816382890001),(1123,2810177),(1124,133605831205045),(1125,1117024659184681049),(1126,10551947470165694996502),(1127,5801383230797183359292692140400662),(1128,770202407363797126),(1129,8670969628123868012742),(1130,1589806406348177440),(1131,1292568830941724704),(1132,3449209),(1133,1094498968963309715),(1134,36574286156377732283760672),(1135,837722313356206107),(1136,1085492868750647503),(1137,1026940026482163865),(1138,1544752266454679566),(1139,36574286124865180886564896),(1140,12986944725439260139551),(1141,2892063),(1142,3088695),(1143,74357129233564152190025862),(1144,8191291231262612177035),(1145,128654941454504),(1146,1058466873409683663),(1147,1059751029318375721667783819290),(1148,9039994587088768655567),(1149,8966117539901095993546),(1150,9076770979996071747719),(1151,1026938926433222798),(1152,68916963049800271264268430),(1153,1026937277300465809),(1154,10551974491763392094230),(1155,132506923311290),(1156,8855419025868775497821),(1157,8191075032089131901070),(1158,544988887400325145),(1159,1108013064970969257),(1160,86441553801713007995387935),(1161,708131022280062442320593084447),(1162,1058459175083261999),(1163,9113623905506985975943),(1165,10551947470165694996494),(1166,9076888057641853968550),(1167,65288783476248604570755208),(1168,11437526296992653131814),(1169,609135416291474911569611726998),(1170,10551974489564368805902),(1172,2629947),(1173,132506923311273),(1174,132506923630800),(1175,1121531563454644402),(1176,132506923581642),(1177,1094507216374522057),(1178,8633724803119682150415),(1179,1818839),(1180,963850593868234838),(1181,3514721),(1182,2892097),(1183,1445708812874547232),(1184,1080944184179867695),(1185,2892123),(1186,2842939),(1187,3416379),(1188,2176904968926251892750),(1189,12654858277971051143182),(1190,3579082725450198679581),(1191,118211460325578),(1192,8412701702492075384986),(1193,1085497266461581488),(1194,5866722219609308266574),(1195,3383607),(1196,132506923434033),(1197,86742604520875811462660118),(1198,29319808829440772280672285),(1199,1445686270402805782),(1200,968375087236792467),(1201,2810167),(1202,16926990787607296603275286),(1203,1876188),(1204,3449175),(1205,2810143),(1206,26599578080260235488083990),(1207,3383639),(1208,3088727),(1209,26296202859679909463449626),(1210,7121267458605139001480),(1211,9150548936445525671993),(1212,125359158419656),(1213,1117010367546597430),(1214,2892119),(1215,1116998272918749241),(1216,8191286716664982528139),(1217,14315123807345938333762),(1218,131955221053470),(1219,990912328639307915),(1220,8191345281055478505611),(1221,8191075032089131950227),(1222,8191196629828960985235),(1223,136905506881720),(1224,1108019114365698226),(1225,8191340759860443791502),(1226,8080642278820653785222),(1227,14698537143),(1228,75264598474127207082614966),(1229,75264598415575460902961320),(1230,133606502391978),(1231,3416411),(1232,2842967),(1233,12765664863547799822362),(1234,136905507012824),(1235,2332702436106670014641409597054993),(1236,16712015951),(1237,914317595439652998),(1238,67103057766500567490887814),(1239,26599578080260235488075790),(1240,73148203427459772142018699),(1241,131957100101662),(1242,128656686170142),(1243,113262583087151),(1244,13825998912),(1245,19647110820264355939139598),(1246,123615100291544634567647238),(1247,1094495120404332698),(1248,16106913839),(1249,135256239546578),(1250,136905708314808),(1251,284753715345052498618726211606),(1252,132505715417264),(1253,72543740508641409404895374),(1254,1966314),(1255,1089973376754573481),(1256,15704260655),(1257,1917024),(1258,15772237997),(1259,131955691233424),(1260,999913480378237063),(1261,11806208971939372072977),(1262,1670898687632924698),(1263,3039553),(1264,8191070527389791625366),(1265,8191322730068637335705),(1266,864792845160382608),(1267,2842935),(1268,3039543),(1269,8191075032089131925651),(1270,999912930018443345),(1271,16576823382),(1273,999886538987937931),(1274,13872496542212319518776),(1275,932333094467453063),(1276,9150639008432972570679),(1277,135797740027990),(1278,8191291231259122057351),(1279,609134810942670958924904456214),(1280,9150449851754151936057),(1281,19647221500737044600799247),(1282,5801279234161443803717103689916438),(1283,15704965174),(1284,1085485721589465289),(1285,9150548929847785488473),(1286,129207784136843),(1287,1058466322848465038),(1288,8892393606303452627088),(1289,71032804635591001771688075),(1290,11806461178466844147744),(1291,132506923581610),(1292,133606435135701),(1293,134156593750236),(1294,7084261359569871495198),(1295,9113511280876987007001),(1296,13651108582383788974135),(1297,8412715217139449544904),(1298,8191345281055680061587),(1299,15839494325),(1300,1414193508872806426),(1301,1103514963975757970),(1302,708167595791243854139286085654),(1303,986391134678106271),(1304,132506722107441),(1305,15704768542),(1306,100067437764751),(1307,1085496718115152076),(1308,1693481561116835896),(1309,124255954870343),(1310,131951059542065),(1311,15705161775),(1312,7896026205551489114135),(1313,932336942758183047),(1314,1094498968359362743),(1315,118211393175694),(1316,9076798001593969860743),(1317,1026942225639637192),(1318,932353985255563403),(1319,932333094467453067),(1320,1022435325195247754),(1321,1116998273120706712),(1322,8191286724913869873287),(1323,13872496542762007986201),(1324,1094477526070509718),(1325,1094477526070542490),(1326,29319808829438023770046493),(1327,238048227246106),(1328,132506319249577),(1329,13825916982),(1330,977398780709626007),(1332,12987016787981636984849),(1333,8191286722711960797323),(1334,9076798002144061546646),(1335,932332544577454225),(1336,1058466322915647686),(1337,1121531563521802409),(1338,1026919682631073959),(1339,106115153797167),(1340,981886983817895994),(1341,10551929440923711389721),(1342,118211594543254),(1343,135253957615782),(1344,157783878352922),(1345,70730351792736862400528588),(1346,16926990841650492131688462),(1347,122610244829238),(1348,869295894494912657),(1349,136905372598448),(1350,1544788004408262688),(1351,29319698144468883111936022),(1352,8670987639219748421766),(1353,132505110650929),(1354,7626978365443625745080110658355225),(1355,29319698112917294823981078),(1356,29319698112917294823981070),(1357,10551803340134145040406),(1358,596758433233301074223644999712),(1359,564565645462391544464620978314),(1360,70427603630808318149271692),(1361,136904365760681),(1362,999913480378343563),(1363,29319845736440270149648410),(1364,118211392790675),(1365,129207784661197),(1366,1121529913046163639),(1367,1121529912375042229),(1368,8855401009271242760281),(1369,9187528006731908677784),(1370,16926990841650492131721238),(1371,26599578134303431016497166),(1372,26599578080272879938953242),(1373,132506990420137),(1374,14362984534),(1375,1117024664621293736),(1376,1107986125795246246),(1377,85222285762590),(1378,981904030141407378),(1379,1108019114164297941),(1380,8966144560948835467414),(1381,136904366031017),(1382,1117025764334338265),(1383,16309272791),(1384,1121528813534494888),(1385,16712098014),(1386,999886538786652193),(1387,3514711),(1389,9076798002144061571207),(1390,999912930286379079),(1391,8670969634171249090695),(1392,128106058031264),(1393,1085497267803783367),(1394,12654903332112488210463),(1395,29319845686869884500393998),(1396,1094477526137757831),(1397,999920078253801619),(1398,1589821252104241226),(1399,10551929453568162258970),(1400,289712427268365160154757873716),(1401,999917878961684615),(1402,1108001519159402643),(1403,9076815998398145806471),(1404,133053122240658),(1405,29319845736440270149992480),(1406,1121529913046130869),(1407,8191345281055546007691),(1408,9076843043637826273480),(1409,1094495120404078731),(1410,1441218407722131481),(1411,27506309415048039130251290),(1412,11437373169657520209951),(1413,133606502260949),(1414,8707921672962785788108),(1415,207262304370720),(1416,1121529911972421813),(1417,136905372827856),(1418,1585381974309797920),(1419,1094475876803010707),(1420,1004403884255756423),(1422,41211057943791784802885166961041539222),(1423,10551947485558790660121),(1424,124259244040358),(1425,75264709168098047222538418),(1427,8929066404872709161106),(1428,238048629948448),(1429,117112015798416),(1430,1292583676697788442),(1431,4990074469669792943508653083770934),(1432,869295894964723857),(1433,869296444452053046),(1434,75264487762133718606119112),(1435,13318999627365622546498),(1436,8892389113699881304268),(1437,188570606698528),(1438,1818807),(1439,16712024257),(1440,999886538719502471),(1441,1053947873034772511),(1442,932345738918355079),(1443,8412715217139449528474),(1444,710650428004830577800832614425),(1445,8892330556458291241158),(1446,131954348843055),(1447,73148203431966121018384589),(1448,5801318858520820594658659476439071),(1449,136905372663977),(1450,188030850195478),(1451,1761439),(1452,1094493471136981199),(1453,941365585442832528),(1454,16107815008),(1455,1062978719844114637),(1456,129207784546474),(1457,3579082729848245190685),(1458,842273747645841542),(1460,98416425255046),(1461,29319845686869884500394006),(1462,132506923507913),(1463,1445708812606111776),(1464,12986944727638820380743),(1465,132506990485703),(1466,125359158263965),(1467,68916963058805820916039834),(1468,8412701699742960402574),(1469,2398342467800927518735),(1470,74357904041848494076903570),(1471,73148203431966121018425546),(1472,1094498968963571890),(1473,133606435258566),(1474,132506990543021),(1475,132506990485680),(1477,1058466322848464911),(1478,1117024663345430617),(1479,609139647531830052522932469958),(1480,1108018014652539078),(1481,132506319511753),(1482,1067475172176052429),(1483,1094477526137757862),(1484,2040030),(1485,1117010367815032890),(1486,7711671320714378879023),(1487,1932097572362125344),(1488,136904768413877),(1489,74357866968201516813566098),(1490,1089973376687267975),(1491,1108004818835259558),(1492,1121521666105204940),(1493,1017931727178743942),(1494,8191340745017036750987),(1495,9076843043638027665614),(1496,1121521666105114777),(1497,136903694672041),(1498,16309248215),(1499,16510476447),(1500,9187586566722613346473),(1501,3579060207452397232153),(1502,9076640358011872919699),(1503,9187586568370605449369),(1504,111829918476942290041921591),(1505,864788446711185552),(1506,136905507012792),(1507,9150566911255912357917),(1508,11437499272096421175334),(1509,864778000075071521),(1510,135255299907791),(1511,1108013066112065702),(1512,127558517186767),(1513,8191286701821508403345),(1514,117660227911766),(1515,1058466323519676623),(1516,824246153117778006),(1517,68916963058801972490772634),(1518,963870386017198219),(1519,1089992620221554834),(1520,9076897078034845024352),(1521,1121531563320557734),(1522,810742502202212376),(1523,114363102126215),(1524,1117025214511390934),(1525,12617969311018801094687),(1526,72846451628437177124905160),(1527,999919527893639322),(1528,105563720646689),(1529,93696068076206599713513494),(1531,9187586568371679142057),(1532,1085496717980688557),(1533,62871226962395530910769183),(1534,26296202859679909463449614),(1535,1089970077414260850),(1536,8191196629278802469009),(1537,10551929453568162258958),(1538,810742502202261534),(1539,864790096045736000),(1540,8191196629278802469006),(1541,47153494035810483368894497),(1542,102816283992218),(1544,68916963058801972490772619),(1545,1108019114768122022),(1546,1108019114768400550),(1547,995415378779332754),(1548,16376365229),(1549,15369715868),(1550,284755528844466903997535723542),(1551,1080977169931051089),(1552,716157561896435770),(1553,8191286701271417012369),(1554,132506923630768),(1555,8670969628123867521163),(1556,135255299899598),(1557,8670987648569691291786),(1558,107),(1559,8670969634721742692491),(1560,4503214924862473048370571058618457),(1561,932325396946477086),(1562,12987016787981905813536),(1563,8892141388778314014750),(1564,65289410570967669760229521),(1565,1053941280395296874),(1566,132506923532469),(1567,136905372827824),(1568,13825720350),(1569,68915413320603656676008073),(1570,842273747041992851),(1571,58034269170230913495998497),(1572,36574286156395326550442016),(1573,1085496717980680364),(1574,1121523865061089449),(1575,1099010815867715793),(1576,133606435135689),(1577,136349643120727),(1578,131951998918686),(1579,136353804386393),(1580,1085464278830661662),(1581,7896134288640320413774),(1582,1089954680358510679),(1583,62871558931738411075223692),(1584,9150449805020680085568),(1585,869287097663725598),(1586,129203220398110),(1587,8191178614880561479833),(1588,716156463526002742),(1589,1058471821144867020),(1590,8670996655768945770638),(1591,132506923581626),(1592,16510574751),(1593,72846193346994698733568198),(1594,129207985979598),(1595,16175112368),(1596,981870484633411611),(1597,8191178615430451536019),(1598,36890296136796300583487281444680253466),(1599,7084252339176946802713),(1600,8855279415932480438384),(1601,963872585577275478),(1602,8191178615430451511449),(1603,1108019114163789971),(1604,135252212621478),(1605,1121531562716233909),(1606,83572547919905),(1607,1116991675178483832),(1608,8412701699739739078795),(1609,103371201321300480420937750),(1610,103372086783084842814472214),(1611,8043492070650799120522),(1612,1026919682631098536),(1613,124806650757288),(1614,8412557571359201657000),(1615,864776900026572833),(1616,103367400738063698075312153),(1617,986403781008244890),(1618,1099011913835569335),(1619,1031429878388105249),(1620,609135415000036175628993880199),(1621,8892330556458022346894),(1622,609135416291474911569611686038),(1623,103367622207080622914215958),(1624,8892330563055696093323),(1625,1121531561172869304),(1626,7932924197298468274200),(1627,8412557571909225906326),(1628,16309215439),(1629,86869069873182),(1630,11437499272096421175318),(1631,581900735427187533923858563226),(1632,927840490828922958),(1633,1058466322848006279),(1634,98967590600800),(1635,74960485190077466081837190),(1636,74357608875932216695849167),(1637,134156727763122),(1639,711654509138894875),(1640,6862891406993494630427),(1641,7896044219949998620695),(1642,12765561280206010277919),(1643,27808651527885493341773846),(1644,11437373169657520111647),(1645,1053921484755968033),(1646,1053947876525031457),(1647,1053947876122378273),(1648,1441187618577702937),(1649,609134810942670958924837101590),(1650,16108044384),(1651,1966176),(1652,36573585126071831024295968),(1653,13825212463),(1654,122606217592879),(1655,1121529914053034165),(1656,19647110815760756311769105),(1657,132506923212893),(1658,128656686448704),(1659,136905708314840),(1660,1080969476101775532),(1661,869289297358069856),(1663,2892057),(1664,15705161824),(1665,1950111969327906841),(1667,4503224818710384533219968612876374),(1668,132506923376816),(1669,74355800923858063028699251),(1670,932347937874485393),(1671,963873136138584150),(1672,117660294905942),(1673,1026923531458642059),(1674,999913480378261639),(1675,8670969634721743102099),(1676,73450914506718744699060380),(1677,8191340771408537043083),(1679,131956025802831),(1680,1085496716705767594),(1681,74357904041852894002430098),(1682,131956026753114),(1683,128657222451279),(1684,132506923172009),(1686,12765583798204147130397),(1687,136905372819632),(1689,132506923532405),(1691,963817603619627037),(1692,1589833894340255770),(1693,869291496448450713),(1694,1004420375318806606),(1699,26106216547),(1702,136905507037366),(1703,128657222451247),(1704,14362878038),(1708,132506923434160),(1710,129206173704365),(1712,4989928379744481791789301168865311),(1713,128653464035358),(1714,132506990485649),(1715,96718529974000387191210001),(1718,131956361347119),(1719,564568062428483462197262221462),(1722,128655074705455),(1723,133604488495134),(1726,16712081581),(1728,6752197464743610499168),(1730,131956025942106),(1734,16107814959),(1737,8707921674059747000488),(1738,96723215973965195295186976),(1739,15906488367),(1740,75264709168094750700929176),(1742,1941710),(1743,11806208971939372072975),(1744,16107954266),(1750,75264709163593900121309396),(1751,130302731477022),(1752,1966286),(1755,12618469225971206258775),(1757,132506923171921),(1759,157784281120800),(1760,72846451529336542094041166),(1761,927840490828734511),(1764,8855419025868774957083),(1766,79),(1767,1121509568993697839),(1770,117661569302575),(1775,10588723864723809107994),(1785,113261911916591),(1789,596758430023418982762189094944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2524911 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc1ca83211a3d 0x1bca1c2c3c3070a 0xd6c28288531a06 0x1df422982f1079e) (w 0x21d44e189c51152 0xe145ba889d1126 0x13ac277862f0a3e 0x34641c2c2410786)) (q (w 0x14f46358b74872b 0xf0c2758385072a 0xa2c33b42418482 0xacc1234385850a) (w 0x85c0818a58872b 0xf3e2a489e28787 0x329410984bd14b1 0x20cc2e8883e8807))) (q (q (w 0x2102218c241080b 0x346421844af8b9a 0x155c00f81a2897b 0x9bc1b586c11276) (w 0x1c0a0d1c8391a12 0x210461a84c39652 0x15243d781b30346 0xbe425e8b75159e)) (q (w 0x20cc41e851f105e 0x20e442288150862 0xd6c25e41a38482 0x10c46a681a3097b) (w 0x132e2e688288347 0x22821c6c38d10e1 0x1eb2275c7a1037e 0x68a2ccc8210366)))) (q (q (q (w 0x266a0d1c33506a2 0x1a640d143359936 0x344c32d84028b83 0x180e1578b1c8807) (w 0xe5430180fb02c9 0xf0c00f834b0806 0x170460d85490c5e 0x10c41a881a30862)) (q (w 0x12ba1cacd1902cb 0x2dd412088331266 0x594120883d072a 0xe541a88d18872b) (w 0xd1c25e816582ca 0x2abc33b416582ca 0xd7c5ba8ba90b3e 0x346441e86110a7a))) (q (q (w 0x5940d182410862 0x263c3fb82e88483 0xabc652834f0c52 0x904308862f155a) (w 0x22ea0b2c1a302ca 0x2b9a0d1c87d0ba2 0x1562120c4130816 0x1a4c37c8187081e)) (q (w 0x90428486f30dd6 0xe564b384b08483 0xf0e1b68a410f59 0x1ed2201c96b0959) (w 0x104e436881b17fa 0x334218dc6250635 0x622218c185119a 0x8c23c44af80ce))))) (q (q (q (q (w 0x151c01388ee88f3 0x12c630d833c804f 0x30fa25ec2cb064d 0x1dc214459f8b8a) (w 0x151c08187288b83 0x195e09a81868c07 0x1a8e00180090209 0x2ae24080ab0d8d)) (q (w 0x1b1e24480a30d8d 0x2e12383c46f14f9 0x95454547298b8e 0x2dbc4ed42559626) (w 0x20f62de8c3e8efb 0x612449c54714d9 0x28e06881110146 0x2d040cb81450da5))) (q (q (w 0x1d436940d18242 0x112c04b412180f2 0x71c068875c9233 0x7143c181bf0f46) (w 0x3460cf81b30f86 0x45e08b80c91231 0x14ec5ba844b18bd 0x3ac4f986d29233)) (q (w 0x1e8c3ae80d101ca 0x6fc0e387c30f06 0x21ea068c1b3038a 0x24ce40889278baa) (w 0x266e07580e50da5 0x22f44e1c5cf1021 0x3441ad885893c7 0xa3408f823893e3)))) (q (q (q (w 0x1d40cc804713c6 0x6f43c1875d1336 0x67c4f887a30372 0x22f2023c0d110b2) (w 0xc645ff411f8b9e 0xd6c3d1499b863e 0x27c63e189e3834e 0x11e0688859008e)) (q (w 0x21640cf819713e1 0x21624f8c04701a2 0x24ca4f1c0d113c6 0x1340a286d30102) (w 0x173445e46d38336 0x21ec1ac899b0472 0x1e8c0de875d00fa 0x278c3e1819b0da6))) (q (q (w 0x34442c819f13e2 0x4840cd40d1808e 0x1d743d18197028a 0x6b40e181b90f86) (w 0x67c02380d10f06 0x3460bd8096808f 0x16ca090c1591025 0x11c451417b87fe)) (q (w 0x7d603b81f4808f 0x8e602c81470301 0x1e0a1ffcb5117d5 0x65a369c1c5003e) (w 0x152c5cc47a383a2 0xef41db8a708f87 0x24ce4a185089027 0x2132369c6d31145)))))) (q (q (q (q (q (w 0x1c5c2fd49438296 0x278e31a85869337 0x24ba4cdc99b0df1 0x334427492f8c4a) (w 0x198410b8af693e3 0x299e201818a9483 0x1984229845917c1 0x194c65984f694db)) (q (w 0x166c2f4822d003e 0x2fdc2f64aad8cc2 0x12aa567c6610b36 0x11642854ad992c6) (w 0x1874164865095cf 0x27745e04af78cc2 0x2c6e32287c493bb 0x142a58ecd0f0b85))) (q (q (w 0x18ac5df46ed8dda 0x2d4614c8840964b 0x1de25b3c96b0951 0x200450049a7934e) (w 0x2dbe3128dac9403 0x2e16313858f1601 0x2e260a086ed1235 0x18745a98d7d1981)) (q (w 0x1a943f44bbf867a 0x3400580070b8a 0x238412a8b131936 0x2d4c2b8861d177e) (w 0x346a258c33d0962 0x19c00c457180fe 0x2efe1b3884e8fd3 0x10c63ab8431106d)))) (q (q (q (w 0x1d5e00280fd1745 0x2c362d783f51619 0x15fa30fc62b0c3d 0x2122580cb01076a) (w 0x3542544be18d62 0x297c38f4bf589be 0x21da52fc1410bf6 0x6ac53d4bf78ac2)) (q (w 0x303e0d58b2897ff 0x16541dc82dd0ca5 0x29943294c1b8cc2 0x11242f54a6585da) (w 0x317e4ed8018986b 0x328a635c5591101 0xd443cb4ca387be 0x320e0cf8c82999b))) (q (q (w 0xc7c3ba81b91101 0x300449c4cd18f2e 0x33f600f8b4113e6 0x320a682cd371095) (w 0xd1466843418682 0xd043ef828706de 0xa1e0cf8c830686 0x33f43db43419a0a)) (q (w 0x22040e281b30eea 0x170c42583410f2e 0x64c6834287850e 0x7c0d887b7033e) (w 0x1f8c3a881bd0f2e 0x2f520c9c2871102 0x24e40268c67068a 0x1edc00f898b0326))))) (q (q (q (q (w 0x212c0de87970362 0x22043f18751038e 0x25d20c9c19f050e 0x52400e8bd502ea) (w 0x64c07587a30336 0x212c3cb87b7003e 0x71c0de87e30362 0xa1c3a8819f1102)) (q (w 0x5d60118126803b 0x6020c9c5930bd9 0x173c40142878182 0xd0e1648c8a8683) (w 0x17b60ff82030521 0x269456784d11629 0x741a78611163a 0x193425e86528fc7))) (q (q (w 0x25d62a18b4e897b 0x142258ec5250a11 0x117436681310a4e 0xa5c14d847f067e) (w 0x1c3c36e85f70bea 0x18fc1d7858d0e16 0xf2c42f88830c82 0x286c28f8c6a875f)) (q (w 0x22344bb83af0c12 0x1bac38b88d91276 0x1aec35e86c116a6 0x10b41fa8369146e) (w 0x24b4137884b0f2e 0x164c6948abb06a2 0xd2c1a787df0436 0x222c442881d003a)))) (q (q (q (w 0x16e45ea85b30aba 0xebe1a088890412 0x179c137858911b9 0x1c2443f445d8bd6) (w 0x156428f85251436 0x21b449d88e11102 0xda42ea87970d82 0x164c496842d06a2)) (q (w 0x212c1048885003a 0x343c5ea447f84de 0x142423f8d288a13 0x8fc1a088891006) (w 0xd1c1048bd5075e 0xd1c42543af97aa 0x1b0c5cc888d1ace 0x7429285590e06))) (q (q (w 0xf7c20c887f199a 0x1d44216881d17aa 0x222455e88810892 0x200c2e988870682) (w 0x22242e988871262 0xebe1d788030682 0x221a23fca350851 0xd0444485d3125a)) (q (w 0x2f521d7c3af1006 0x22241d785931a22 0x152c21443af8682 0x23846ea450980fa) (w 0x221400e865908ba 0x185c44689770c12 0xebc1a088890c22 0x117640181e71096))))))) (q (q (q (q (q (q (w 0x220400f890d0ee9 0x353a293c51f0e4a 0xebc40185271436 0x79c42583411112) (w 0x198c3f188808a4f 0x149c44689fb0b36 0x741b386c11276 0xebc0f3884b0be2)) (q (w 0x149e5ea83411112 0x149c17880b112ed 0xd0444487df08ba 0x2f541a581e7075e) (w 0x2fe2058cbd5069e 0x79e2e988870ac2 0x2fac65e863b1781 0x25a437986ad01c6))) (q (q (w 0xd0622c86ef0e36 0x65a1d7c5cf1051 0x150c392445d98d2 0x1aec3938a948a4f) (w 0x17de50f85568b37 0x160e31682090b05 0x52a30bc4db0ab5 0x18ee26d855b12fa)) (q (w 0x2c7232cc9330ab1 0x16e431146dd8272 0x1c263c581968de7 0xd9c13d827d0cd1) (w 0x10f44c1427b86d2 0xd3c130427d8872 0x40c36b46698696 0x5bc3dc470b81f6)))) (q (q (q (w 0x20ba0b7c2d30956 0x210238dc84505f2 0x213a3a8c8970282 0x189c21d411b8236) (w 0x48657c81208877 0x32f23f1c62d1829 0x2076255880392c6 0x28dc258488381ae)) (q (w 0x24ce1de845091bb 0x6124bbc4150955 0x2fb44704a1f8806 0x1140304a35888a) (w 0x284e1ef8a12952b 0x24b255dc1d51871 0x230a55ecd590462 0x18cc4494af987be))) (q (q (w 0x4a41e28a4a9127 0x9bc69443c5824a 0x2c764b787209497 0x272068c17301a1) (w 0x100c601417383b2 0x6ac08d41d981c6 0x2f2c3bc87bb0237 0x22042c5888e969f)) (q (w 0xd3c64d458b9146 0x18ac4f185850b2e 0x2d9401582e30546 0x2f2e26d873c9783) (w 0x5ea4a1c9431095 0x8245f1417b87ea 0x2f5617182af0c56 0x16cc1ee8a370875))))) (q (q (q (q (w 0x2f045ea82430b72 0xb7e16f862b138a 0x621eecab11141 0x1f0c6c64bd58b9e) (w 0x1f0e16f8bd5101e 0x227216fc2df1b61 0x10d4450480f994e 0xf8c1044435983e)) (q (w 0x4125f6cb21148e 0xc60ac01f0a8e 0x2f043e182df0cc6 0x222216fc62b055a) (w 0x1f043d08781163e 0x1aec34585cf1ada 0x32c2a3827906d6 0x271418b83808f87))) (q (q (w 0x32e40b243818c56 0x143437049c5976a 0x143633087370c02 0x20ca300c6e5112d) (w 0x34f2370c8410b9a 0x2d3400c47378a92 0xc342b08a60963f 0xc341ac8cc4861b)) (q (w 0x6458f85d3113e 0xd5400c8a77068e 0x89c1648c98861b 0x125c4e484f694ef) (w 0x12aa24bc7390876 0x2d3626d8b1f81ae 0x10a25dac2131779 0x177260fc42b07ea)))) (q (q (q (w 0xb7c1764c3983a6 0x31ae22984a485bf 0xe6423880fb099d 0x326c4c844718c62) (w 0x18c452d824f14ee 0x26461648227055e 0xd9c42d8a570edd 0x1a3c34588d90d76)) (q (w 0xba44c882ee94b7 0x25d24c8c2af0c62 0x14d43e349758a6a 0x320e46c84848f8f) (w 0xb9a645c4d90aad 0x67216fc62b05be 0xc5416f4c998102 0x15bc12842118422))) (q (q (w 0x26b62e089ac84a3 0x39a668c5390195 0x150c65840e781e2 0x23ee2a088fa9963) (w 0x46a301c6370c05 0x2714286411b821e 0x192e2a1864a8a1b 0x11a4c4c5431311)) (q (w 0x152c1e040478da6 0x15c62a185708783 0x262a11cc1cb0471 0x152c64c46d38392) (w 0x2bfe2a18afe9317 0x9a4d8c5431361 0x2af40b840278c66 0x28160c18a0482e3)))))) (q (q (q (q (q (w 0xbb2477c54711dd 0xc4d64c998c56 0x2ae1ba80aa935b 0x5ba2fbc1c30bed) (w 0x24090416f8946 0x17fe2ff8a7c8243 0x246208bc1d5022d 0x18ac532491983aa)) (q (w 0x1f5e2a387d694cb 0x30522d2c54b0b49 0x18cc4774c158a96 0x32fe2a18cbe91df) (w 0x17fa664c5471991 0x9d406e45ff8732 0xc6400340dd80ce 0x2cec2544cfd863e))) (q (q (w 0x341e26c872a9a0b 0x34261a7834b1935 0x1e6a50eca1d0f59 0x31d40054d0f8272) (w 0x1445bb43e787ce 0x6843bc4c75809a 0xb0c38841a18f4e 0x34462a384e08e23)) (q (w 0x344400c8c3d1b19 0x179a4e2c547138a 0x16ec58685eb01b2 0x271406ccb3916c2) (w 0x344400c8d8d0ac2 0x15042a38dcd10ea 0x21bc0a08832938b 0xcac3234b0d8f6a)))) (q (q (q (w 0x28743e24b61861a 0x1c6e38d8814943b 0x20a442b82f9117d 0x344e2e688be9a23) (w 0x12ea68cc42d04a9 0x2f7c28e44bb84b2 0x9442db4bdf8a36 0xf8460842518b5e)) (q (w 0xb6c4b184ac8b5f 0x105e20b85e292c7 0x35322e1cd510b85 0x6ec3aa45e38df6) (w 0x6ee64f879b109e 0x181a608cafd0b69 0x14645b480b303e2 0x11b456d83e50992))) (q (q (w 0x24ba64fc9c511f6 0x1f1268dc0bb0172 0x32d268ec7630606 0x23c45044cb58202) (w 0x1eea1c8c39111c2 0x271423848f18f4e 0x25164a28a2888e3 0x22ea396c4590e59)) (q (w 0x282642a8827142a 0x20dc09b8ccf0f1d 0x25ac5fa4a1598f2 0x2a5654a809a92d7) (w 0x29ca596cb2d0309 0x137c2cd4c798c22 0x333e14481928b37 0x213268fc9471451))))) (q (q (q (q (w 0x30ea695c77705ee 0xf9e66083e70ba2 0x1612698c21305bd 0x2e5e1098b97046a) (w 0x6963e081a50f41 0x34d63e284df0ec5 0x253c214805111dd 0x21f247ec63311fa)) (q (w 0x10344744d379a26 0x1be434789690956 0x26842fe4d3d8d16 0x12a22fec4590296) (w 0x26864b7895717e6 0xcd2167c383059d 0x263c63c8cf70592 0x321e2b08c86866b))) (q (q (w 0x271423184e90991 0x1de40df876e99ef 0x6dc3cd4d3f8ec2 0x20844b987ba8f37) (w 0x350e3e38a369a83 0x204e5eb88130711 0x162449685db10ad 0x10b427287330c86)) (q (w 0x35261d686c69a8b 0x44416c801500da 0x1ab449281850226 0xfc46a286930d0a) (w 0x211c428855b0aae 0x34c08d84e50fa6 0x249413682d880db 0x1b438186930d5a)))) (q (q (q (w 0x216c3b780d30032 0x234a036ca01102e 0x3cc3ea411b8882 0x2af414740f381d2) (w 0x18b46094d459ab2 0x3186630884e9827 0x352e31789c50cc5 0x2ce219ac4bb0669)) (q (w 0x2b4259cc5b916be 0x2d7e5f18c3f044a 0xd0622c834119a9 0x335650c8c510711) (w 0x6523f5c0350fd5 0x626a7c07901d6 0x354e1868d5193e2 0x2d3a6aacbd510ad))) (q (q (w 0x355e186819f168a 0x27c26adc1410a15 0x6459e89f1861a 0xf4e31a83d29abf) (w 0xa8c1954d678412 0xbbc17680350466 0x49a119c30d005e 0x259c38842a3891a)) (q (w 0x67c5a28bf08e23 0x13642524d69861a 0x317e3618c5e9ad7 0x35c63ad80670f81) (w 0x359e10b8a591acd 0x1c606834d192d 0xa45e082df0616 0x265c2a580031ace)))))))) (q (q (q (q (q (q (q (w 0x2f0659e83810422 0x2e5c52982c916c1 0xf4c2b6820915d2 0x1984186839d086e) (w 0x2f0459e8ae9803e 0xbbc11a8c9c96c3 0xcaa5e0c56d05da 0x10dc18682350592)) (q (w 0xcae59e801f0cc2 0x2cf419583391631 0x16cc2f084508657 0xce620c83bf02f6) (w 0x164c2f5834f051d 0x1243e045e1861a 0x35c43c08889117a 0x642f08d6d0b9e))) (q (q (w 0x1eea2f0c01f18ae 0x223c4518881134e 0x294c5e049a78eaa 0x1782529c30d05da) (w 0xcac19c84250b56 0x35a42a58a530046 0x2cf43308437003e 0x2d8410b839d1826)) (q (w 0xd343e1432b87a6 0xb7c2c7862905e2 0x85c21b83d30656 0x152c3308d5f061a) (w 0xcae59e801f0032 0x22643c28ca10f89 0x225a19cc88d1182 0x22f43c088890c76)))) (q (q (q (w 0xb9c14b85cf0b16 0x355c62b8235172e 0x265c2168449157e 0x15740f184370032) (w 0x85c11980cf07a6 0xcac1ce863500f6 0x32bc60786e88b17 0x222444b87c10606)) (q (w 0x16ae45e88bf0f02 0x29c0038c9d1581 0x304c2e785ab00b6 0x3f42c589d915d2) (w 0x78c119856d019e 0x18d410b839d086e 0x1ec4cb8d5f0032 0xd3c65440a78656))) (q (q (w 0x78e053862b05be 0x78c185834f000d 0x29a0f1c0a70422 0x3262053c1e30702) (w 0x78e10b831701e2 0x1f043a88bff0f01 0x18ac2c784368423 0xcae31587ec8467)) (q (w 0x294457985ff0735 0xf4c10b80030a8e 0x8cc17a83d28703 0x116406a8b6687a7) (w 0x225c3e087810422 0x78c5ea83dd117a 0xf4c10b87571abe 0xcac1c080a70b86))))) (q (q (q (q (w 0x27f20f1c62b0466 0x124c15142118046 0xa8e2a18ade8467 0x2642195cc1906c1) (w 0x291469180bb016e 0x31121b0c2af0c62 0xe062db81f102be 0x328a1e9c6351769)) (q (w 0x32a21bc0b70166 0xe2c5a6458b861a 0xe2c03181d88b57 0xf1c11b85a08bc3) (w 0x51c03a8194846f 0x17fe03e88fe878f 0x1d5e53a8c9b17c5 0x2f4459085e508fd))) (q (q (w 0xa4405447f8732 0xf365908bab079a 0xf422f2cc1f0711 0x108c47e83f718a2) (w 0xfde0b28399138a 0xfdc470827f16b1 0x72c1e3416582ca 0xe645e685e487ef)) (q (w 0x17964e2810b08c6 0x59a380c62b0e01 0x15843168c87141a 0x1f0e1058b2082cf) (w 0x22e247ec62d18e1 0x175440849918ba6 0x283614682b693fb 0x173c4c889071179)))) (q (q (q (w 0x17ba522c3471022 0x95e12c82571542 0x230212cca131855 0x35644c845ef89b2) (w 0x230426884b09427 0x222c4fd8cc894a3 0x1e0c2688c5d09ca 0xc0c2b288c093f7)) (q (w 0x1b0c4ac836b14a7 0x21640e285570e06 0x30f40b84959948a 0x264445889590a3e) (w 0x204408f84491022 0x270c25888bc823f 0x47c26884e51182 0x204449387830812))) (q (q (w 0x29145298858823f 0x249e40885d31172 0x190c2438b370abd 0x155c2b288c10c82) (w 0x1af436088d91276 0x10f44fd892713b6 0x22bc434842d0872 0x291442c8783038a)) (q (w 0x270c45e811f0eba 0x121e40885d31172 0x71418184e50ef9 0x159422088dc8efb) (w 0x22e4243877d1182 0x1e0c40888b10ba6 0x47c3ae8a4510b2 0x121e43d89c3117a)))))) (q (q (q (q (q (w 0x23042448af10c81 0x27ec2b28557022a 0x21a42168439087a 0x236401981f3115e) (w 0x1b0449d86bd0d02 0x1d7443d89db1322 0x27f42438301038a 0x1e0c08f89c3117a)) (q (w 0xce52288591022 0xcc3be8a510ab5 0xc044ed86c11276 0x270c45e89fd090e) (w 0x20440e2811f0eba 0x228c3c18a4510b2 0x35641298d448067 0x156c2f7888a822b))) (q (q (w 0x1b0449d89371732 0x216402388a306d2 0x9d4019801f148a 0x10b452288591022) (w 0x22f4224887a823f 0x47c3ae85cf0baa 0x9bc509411f9022 0x20442e788bd023e)) (q (w 0x2304242882a83e7 0x2e6459e89ef0b12 0x23644c88663125a 0x22f40f983690d7a) (w 0x11c45188110b9e 0xcc00f8a4510b2 0x13942ef4033823e 0x47e17d82d8808f)))) (q (q (q (w 0x286a0f9c4df163d 0x18ac17444398cba 0x163c5804487862e 0x103455c448984aa) (w 0x17be1c98b4a89bf 0x1be4255817f0ab5 0x5fe347868b12d2 0x1ff2118c231121d)) (q (w 0x4e43c8475d861a 0xe461bf83908f07 0x345414a814514dd 0x1dcc3bf844902a2) (w 0x173c2ea85d30f02 0x37343b948118ed2 0x2046408854b1057 0x216626884bd18a5))) (q (q (w 0x260a434cc130065 0x34fa43dc5210a46 0x1de412483631022 0x16d40194249991a) (w 0x2f2412e83308b6b 0x2e04019425d8532 0x19ce33987689023 0x1da2445c5d10efd)) (q (w 0x1dca3b4c77f0ba6 0xd4c5f248a38baa 0x62457c1d706ae 0x189c2c048b199d6) (w 0x1e0406b88288b03 0x22f62a58c389173 0x23063bc80d71929 0x228445c89090c01))))) (q (q (q (q (w 0x1c9639280328c03 0xca487c543168d 0xb42c046078c0e 0x18f41e4402d8c4e) (w 0xca31ec0e30282 0x33bc3ab4927925e 0x8d4097492f84aa 0x24ba11bc2370b42)) (q (w 0x10b442d876f07e6 0x2dac26884d909b6 0x205c09b80e312ba 0x215c3ae884d0556) (w 0x33d42e585d30a86 0x1ec433080cb10aa 0x213c42588530f22 0x25dc60143f3938a))) (q (q (w 0x1c0c37c869312de 0x5c43a545a181c6 0x147c2168433187a 0x17342ab855b10ae) (w 0x21342a188490b42 0x5c6429879112ba 0x5c426d801f0edd 0x2714427884b102e)) (q (w 0x1ec406583f31aa2 0xfce693886c82e3 0x19845fc8593087d 0x10ce2b089c51192) (w 0x1dba0c9c2250325 0x6b463148538492 0x1e9c0d481d7115e 0x24e0498c04915f)))) (q (q (q (w 0x2e1461f85bd0411 0x10542078a8e8b7b 0x35426d8d3d0312 0x24be4ce8032882b) (w 0x1dca4acc01f0ee5 0x1cde00f873701ae 0xca236c46d0065 0x18bc01946318c62)) (q (w 0x189631280328c5f 0xca153c2a70065 0x181401946158c2a 0x15862b080328c0b) (w 0x822159c2b30065 0x184401942098be2 0x118e23180328c23 0xca233c4670065))) (q (q (w 0x17c423b446b88d6 0x11ee2f8847a88ef 0xca239c4730065 0xabc019462d8c5a) (w 0x184e3098032855f 0xca158c2b10065 0x17c45154977937e 0x1a6634c80329323)) (q (w 0xca4ceca590065 0x17c431146e78dce 0x26fe2f88b8e8c47 0xca3f8c7f10065) (w 0x2e0c019460d8c1a 0x27be58b80329387 0xca3a1c7430065 0x17c45d249fb9616))))))) (q (q (q (q (q (q (w 0x284e2f88b7e93fb 0x2b32515caaf0065 0x2b1c0194a458be2 0x286650c803294a3) (w 0x2e8a1f6c3ed0065 0x2cbc0194a538be2 0xfee1fd803294b3 0xca550cca50065)) (q (w 0x2c440194aaf978a 0x2b065be8032957f 0xca563cb030065 0x263c0194ac99592) (w 0x1bee37d8032931f 0xca566cafd0065 0x26640194adf9a9a 0x201640280329333))) (q (q (w 0xca574cd770065 0x2b401946a18d42 0xbd617a8032815b 0xca139c2730065) (w 0x934019411d823a 0x127e2f8849e849b 0x23e248ec5f11239 0x17c44e748f98be2)) (q (w 0x236e46d8032939f 0x11e23e3c5f10f8d 0x17c41cd44798be2 0x26c62f889b08737) (w 0xca47dc8fb0065 0x10fc0194afd99de 0x2c0e5b78032887f 0xca585cccb0065)))) (q (q (q (w 0xe5401949a5934a 0xc6e18d8032872b 0x1bca464c8c90065 0x1f8c01946f38be2) (w 0x79e0f380328fc7 0x482293c5270065 0x32e401941218be2 0x143628680329623)) (q (w 0x25d2569cad30065 0x17c459349758be2 0x134e2f884d2962f 0xca58cc5f117d9) (w 0x17c45ef45a78b4e 0x12ee25d8032963f 0xca593cd1b0065 0x30440194b2f993e))) (q (q (w 0x2d1e63c8032966f 0xca4e2c9c50065 0x352c019447188e2 0x5960b280329697) (w 0xca5accc870065 0x59c0194b6199aa 0x269e2f889a682cf 0xca19cc5f10671)) (q (w 0x179401948fd91fa 0xcd619a80328bcb 0xca2a9c5530065 0xd840194b6799ee) (w 0x2dbe2f88d4286c3 0xca460c5f11181 0x10cc019417182e2 0x16f62f885bc8867))))) (q (q (q (q (w 0xca2f8cbf70065 0xb9433140338bc6 0x152426642e5803e 0x1f40a281ba899b) (w 0x152c0cf819b032e 0x2df65e388a48bc7 0x32f25bfc58f10ed 0x22625c0c6bb12ae)) (q (w 0x22625c1c88f09b2 0x25f41694b8f9242 0x149426c8c8b172f 0x2e966c288949747) (w 0x2ed64528d2d0f49 0x2f0641385cb1051 0x9224f6c06313d9 0x69c3df4bc5838a))) (q (q (w 0x31a43844bc78f3e 0x29ec22c896a8e13 0x2f361a3881692d7 0x2f7e3c681b91041) (w 0x205c5f6c35b0f19 0x1dac41081c50372 0x2cc41aa828097ef 0x1d1a140c3591666)) (q (w 0x20365fb8281101a 0x1eb2598c1a71041 0x1f2440b8b31101a 0x2cce1ad8816901b) (w 0x20343c68821038e 0x2aec06087cc97ff 0x27cc63440c1878e 0x3064128b750182)))) (q (q (q (w 0x353c07581771575 0x3064128b750182 0x3466a7807901a1 0x65404b805918d1) (w 0x5dc03a845c82ef 0x30413f80d10f16 0x7c4128b750072 0x3462cc8b328183)) (q (w 0x1e345ff87470182 0x3060cf8bf7101a 0x1e43c582870f99 0x23e0cc808f00ea) (w 0x23e0478b410f15 0x23c04b817902ed 0x1d403c8708811f 0xd7427d4079811e))) (q (q (w 0x1e201bc03706be 0x67c0688037003e 0xa043d640378182 0x1e343e48b31102e) (w 0x2f7c3b54037806e 0x7144104079806e 0xdc3b5835b102e 0x2ffc3a3403780f2)) (q (w 0x94c32e4037806e 0x1e2047c4bb00f3 0x30b445d4079840a 0x340462481a28183) (w 0x16240dd88fb0162 0x10b4470844b16b6 0x24bc5c387290bd2 0xd64129824f0c12)))))) (q (q (q (q (q (w 0xb4403c835f1832 0x23c2e389fb040a 0x9741b24079840a 0x1b0c00c816905f2) (w 0xa6433a83310d5a 0x3064304863e811f 0x1ccc45d865d05f2 0xd3c102808f185a)) (q (w 0x94c2e385e90b12 0xd643ee80791afa 0x346616883e811f 0x296a047c34f011e) (w 0x38c3318a05003e 0x28d41af834f18b2 0x93c2d885730e52 0x171c21c86090bd2))) (q (q (w 0x35f41298205011e 0x2c463883590032 0x93c2d8857305a2 0x94c04785c70bd2) (w 0x5de2a084c682d3 0xb4400c85d517c1 0x5a463880ca82f3 0xe24248817702f2)) (q (w 0x2dbc2b985750872 0x17a404785b1146a 0x94c1278b870e52 0xd646be87c706be) (w 0x1e62e3820500f2 0x6ec61a8dcd0719 0x171c1ac835f04a6 0x5a62ea838c811f)))) (q (q (q (w 0x1eba0bbcb731721 0x20dc41c883512ba 0x5e616880b10f1e 0x20e212ec7831099) (w 0x182432f851f0ab2 0x1b0446c893b0c7e 0x1c6c41783670d7a 0xa062f48589108a)) (q (w 0x28a42ac8d0f111d 0x1aec36086af1276 0x156409c8d38850f 0xd9c5df884d0f22) (w 0x4e444c4287850e 0x28a412e86a905f2 0x25fc2ac87030cea 0xa0428f82d1050e))) (q (q (w 0xd3c1298729085a 0xd6403c835f1afa 0xa1e16885c7011e 0x21241c6cb0f0c7d) (w 0x223a1e3cbe110fa 0x1acc44c884d1906 0x2e3a21cca2913ba 0x1c5c19885f904d2)) (q (w 0x365435d89570d5e 0x2c421c825d0032 0x37341e388f9186a 0xa1c5228c190c12) (w 0x10b42c482810532 0xd3c12987290bd2 0x1e42e382d11afa 0xa061ac835f011e))))) (q (q (q (q (w 0x3043ee82f90719 0x17a42c48359011e 0xa042e3824f125e 0xa1e12985c7187e) (w 0x17ac1b3842d127d 0x20bc41c8d7d0e36 0xe36129834f0b8e 0x2364199848504b9)) (q (w 0x1c0c37e80c10cea 0xd6428f838d0ab2 0x181414b842d011e 0x24bc2f48589091e) (w 0x14fc0b280b1049e 0x18b41af85eb07fa 0x1e42e3865f04a6 0xa041438609040a))) (q (q (w 0x93c49789d305a2 0x263a0b2c2810b8e 0x59212ecbbf05e2 0x154462541659afa) (w 0x17144a94287984a 0x26d42e88b42871b 0x17404e43c78822 0xa2c2ce405d850a)) (q (w 0xe41ae805d001a 0x203c5a78b750896 0xff629d819f17e2 0xf1418c831f0019) (w 0xff61ad83fc878b 0x22743de81a70f39 0xe2401c81728873 0x2c2a0b9c28d0896)))) (q (q (q (w 0xd1c3c783418682 0x2da407480b70f2e 0xc843d28009000a 0x117406183c488bb) (w 0x5cc24d85310f32 0x1176004851f00c2 0x5e227dc28d0e25 0x3a400e83470682)) (q (w 0x223c45283c516d2 0x30c247849b0a62 0x68422e8173034e 0x18421c80050a3e) (w 0x240cf876709f6 0xc3401b8321011e 0x2c2a1a0c3fd0196 0xd1c0bc84d90bfa))) (q (q (w 0x33c5b480e9003a 0x126c29883c50f72 0x1e9c0b980c3091e 0xd0458d87bb0f0e) (w 0x23c21c84fb00c2 0x32c3b3830d006e 0x67c002800907fa 0xd409743418a3e)) (q (w 0xc7c00543c599fa 0xd54621431f8632 0xf14367831f025e 0x2a521fec495093a) (w 0x112c1c481730072 0xd043dd87a707fa 0x1d9c27d828d0872 0xff6065808f033e))))))))) (q (q (q (q (q (q (q (q (w 0x1bda22ec31f06dd 0x100224dc7e7034e 0xd40b984990046 0x68422e80610936) (w 0xa3427d808f07fa 0x67c06587670872 0xff61ad81738682 0x28fa200c44d17e1)) (q (w 0x4ba0fecb6d03fa 0x301c06381fd0592 0x10041458019003e 0xe402e85390366) (w 0x67c0b98bf1169e 0x4be164891e818f 0xe402e828b198a 0x1f9a02ec19f02e6))) (q (q (w 0x5f402c81270046 0x67c02e8bfb0136 0x112c0638b4f0072 0x14f41a0838917e2) (w 0x1761fe81730a76 0x31c02e8b6d13a5 0xff45f883890896 0x1760b9853d0a76)) (q (w 0x14f41c48b6d1465 0x31e02e81730a76 0x1646198175010d 0x21e04e809b02fa) (w 0x31c043812f186d 0x2fc45a7844b0072 0x1741c48341033e 0xd6c0b9853b0a7a)))) (q (q (q (w 0xd6c653403982e6 0xe60b98039113a 0x68202ec3b7174d 0x152c2ee40878306) (w 0x2760e2879a8137 0x214c04e8c7f109d 0x210c0de86d8813b 0x49e18c8359018f)) (q (w 0xe22097c01f10a5 0x18b42dc89fb02ee 0x1f320b9c5610e1a 0x316a0bac14f02a6) (w 0x36c20bbcab10b9a 0x132c40d417d8642 0x13844958db08343 0x7f41aa83e683fb))) (q (q (w 0x7f62a2854b06b2 0x208441c80d71979 0x1be45b882d28633 0xb4e37786eb12d2) (w 0xd065e489e90791 0xede63b8d7d0ead 0xff62a58dcd12b1 0x1f52200cc0b0fa9)) (q (w 0x10e600787e7038e 0xb4e22c82d30a0d 0x11764208a5d0f41 0x126668084d90345) (w 0x1e8441489451a59 0x167c1c4449b9082 0x2d4c42c449d89ea 0x132e0588c570b1e))))) (q (q (q (q (w 0xeda27dcc5f0dd1 0xede5d9843b0616 0x1d52283cc5b10e1 0x36ec3be45319796) (w 0x28fc3b9874f10fa 0x33ac6a88d8d0baa 0x643308d8d076e 0xede0fe801f0a96)) (q (w 0xc620bbc4cb02ed 0x231c4ed43198d5a 0x1d3c39b82f70296 0x21bc42487731036) (w 0x6467581770baa 0x152433083b70162 0x7c16285450a96 0x2cac24e417783fa))) (q (q (w 0x30a46d889c91516 0x15240bb84f90cc2 0x1d5a0bbc54b003e 0x2cac1af8623155a) (w 0x45461e87951b2e 0x21741bc851f0a4a 0x30b42ea8a3f0fb2 0xb1415c86611852)) (q (w 0x15246ea42b999d6 0x175428343b78a96 0x60c14983b70572 0x7f400f854b0a92) (w 0x23020bbc01902ee 0xa4e56b893b0aae 0xe5a15cc4f30031 0x30a451f8dcf0c3a)))) (q (q (q (w 0x5dc2a580190cc2 0x1b9215cc2b90a92 0x21c451381c50a3e 0x17546cb8dc310de) (w 0x37cc14080d71372 0x363462b80190162 0x152400c82b907fa 0x7c0fe85450a96)) (q (w 0xd7c6e142b982ee 0x147c2928a270f2a 0x217443881c506f2 0x17546cb886f0fb2) (w 0xe5e6ea8c57185a 0x16f21dbc285092d 0x5dc1cb8d8d089a 0xae46a88549003e))) (q (q (w 0xff62a2854b03fa 0x5dc1fe82851b19 0xb7c4e742858a96 0xa461488cf9044a) (w 0x163c1458ba10ead 0x35441cb8c290522 0x7f400f81770572 0x19842a285490a96)) (q (w 0x18a45c2428b850a 0xe82148c497089a 0x30a418a830b0c52 0xa2c1488d8c8743) (w 0x152c2a48397050a 0x35440bb801f0a8a 0x6445181fd0572 0xd9a0bbc01f0a96)))))) (q (q (q (q (q (w 0x30b445441fd85f2 0x18cc44242858fa2 0x259c28f882519d2 0x22741a8879d037e) (w 0x8041428347180e 0x189c45a8205040e 0x15144c942018c6a 0x21d420b857e840b)) (q (w 0x17542f38c771152 0x15bc2b6856b185a 0x198a100c0190402 0x4041e042078836) (w 0x8045ea88ac850b 0x1fb458f862c8403 0x199c0f88b210517 0x2dc011854300fe))) (q (q (w 0x311c3f342918a1e 0x11ea15ccbf100ee 0x2b0c6168cbb163e 0x8c05b86cf00a2) (w 0x1df45cc87c4872f 0x253c2168741196a 0x643d886cf00a2 0x2dc0118c15072e)) (q (w 0x78c69a4051861a 0x11ea1cbc6cf01ce 0x34121e0c6991362 0x2f141cb81e31a3a) (w 0x114c06786a3020a 0x1eec3db830d0f62 0xff600f8397816e 0x11ec20bcc2d1975)))) (q (q (q (w 0x25c4321449d816e 0x10b454744cb8952 0x10ac21384d90716 0x10740288bf10f8a) (w 0x173c3df87c102a2 0x1edc18680cf185a 0xf8400c87bb07fa 0x8041cb80e7093a)) (q (w 0x19441708b1881cf 0x11a1fec077072f 0xe5a023c7c51a3a 0x1f0402383fd00a2) (w 0x2d3c3dd8cb50f62 0x118c24880f5061a 0x130405b86030d9e 0x15621fec0e70966))) (q (q (w 0x1e1c292841d95da 0x12c02a842d0302 0x77c21584290796 0x12fc2a3845300a2) (w 0x2dc25986030d9e 0x3d41868b4f0f76 0x11843dc848f0926 0x11242e0449d81ce)) (q (w 0x1b3c25f8547093a 0x2dc07384b30c06 0xf6463943fd87fa 0xf6610085470722) (w 0xff41ec83e31365 0x2dc25986030d9e 0x10aa1ecc0e7097e 0x151c1ec87bb00a2))))) (q (q (q (q (w 0x1092028c0e7097e 0xf6402880771206 0x180c25f86cf07fa 0x80405b80e70966) (w 0x39e2a3842a80a3 0x180c073807711dd 0x20144e640e78966 0x39c259860311a2)) (q (w 0xf66100854718e6 0x151c1ec87ed137d 0x274a1ecc4c10966 0x30b444a879f0c92) (w 0x77c22881811436 0x151c211842d061a 0x18c02880e701ea 0x124c230838306fe))) (q (q (w 0x1341ec848f0922 0x12cc3018083008a 0x1162a3842b01ce 0x28b4073c1410dd9) (w 0x1b2207ac7530e92 0x180c18688ef07c6 0x17920efc0450966 0x3d21bfcb1914fe)) (q (w 0xdfc17188c5067e 0xf8402b805503be 0x2fc41e5845311de 0x13040228429061a) (w 0x33c02884b30c06 0x39c46640578a8e 0x26ac02b801881cf 0x15e02284b30c06)))) (q (q (q (w 0x77e259860311dd 0xb8e42680e7105d 0x12cc2a3837f0851 0x15c03b82e10982) (w 0xe5c24f41df83be 0x82424884c10966 0x10a4481844908c6 0xf8c02b80770a8e)) (q (w 0x77c08c8201008a 0x2dc25986030982 0x20fc0a08a96808b 0x30b44e98c57112a) (w 0x21a41f58425085a 0x78c23a847b0706 0x18d42c381f1014e 0x29fc233838880af))) (q (q (w 0x283c1088c1f0412 0x80401185870a86 0x8c078805703bf 0x33c31a858703e2) (w 0x199c0228051016e 0x6cc6c08b4e80af 0xc3405b8d5f00ae 0x111c5bb405780a2)) (q (w 0x54c15c8bf1084a 0xc342a183e10b16 0x602078c2010006 0xae45f8805914d6) (w 0xc34065819f0006 0x12c02a81808573 0x124c00f82b88097 0x3c60788c1708ea))))))) (q (q (q (q (q (q (w 0x11402b801f0d45 0x225411e88368573 0x1a344a3899f0a16 0xb8a11ec431142a) (w 0x12c0ea80f5118a 0xf2c1f18019047a 0x3c41868453019e 0x124c60b80510d46)) (q (w 0x15c15c83c108ea 0x2152025c0b7008a 0x3d600c8c2d118a 0xc3407a8c2d0eb1) (w 0x75603b842a81eb 0x234440240f581ea 0xc0ea80f50856 0x33c23d82b90096))) (q (q (w 0x2dc028804500ae 0x119c63989cc8097 0x15c025854307c2 0x136455b40f58402) (w 0x10ac45d806313a6 0x26442468b25185a 0x114c06780f508ee 0xf8402886a301e2)) (q (w 0x12c2a183c10b86 0x3c602280b700ae 0x1342228b1f05e9 0x283c538825918ea) (w 0x150c1f083c101e2 0x2dc02280570096 0x18c47240458402 0xe2c2298b79095a)))) (q (q (q (w 0x80428885c307c2 0xeec0fa8bf08097 0x67c2c585af076a 0x8042a1830d0096) (w 0x54c0658a1e8097 0x114c025851b0262 0xf842a1838b061a 0x30b449a404b8b86)) (q (w 0xf0402540578032 0x2dc02880cf0a86 0x1a62025c045097e 0x6cc42b40f1803e) (w 0x3c623d80f081eb 0x3c20eaca3d06d1 0x2dc01581050096 0x10fa025c045097e))) (q (q (w 0x12fc0fb847b0c62 0xac02581fb03f2 0x3c610080b7008a 0x31b40facc2d0e09) (w 0x2adc4b680630262 0x7e449c81f71416 0x357c3f381b303f6 0xc5c08c423d8402)) (q (w 0xe2c229823d0c56 0xac082804b01e2 0x33c0288045097e 0x12bc3ac4045816e) (w 0x189419a404b8f7e 0x3c654684a880a3 0x114208cc4490b91 0x26441df8119189e))))) (q (q (q (q (w 0x143c0ef85830c5a 0xa4108842b183e 0x8c0158a0f0a86 0x46602280b7021a) (w 0x12a211ec8cf10b5 0xa443442b995ca 0xc23a838307d6 0x434011802b0856)) (q (w 0x2dc08c847b008a 0x1160228107003e 0x114083c4c10bb1 0x21346958cf0808b) (w 0x1ec2086c81f0ea6 0x39c40a406d80da 0x23841084119903e 0x152c4c042e18402))) (q (q (w 0x170c1e08bd885c7 0x114080854b016e 0x8046488474866b 0x18c45db804486ff) (w 0xe5c4c4847a872f 0x240c24780b70202 0xdfa1cbc201008a 0xe5c4eb847502b6)) (q (w 0xdfe0228101016e 0x11407e80b71281 0x1fc1bf43978032 0x129a1bfc045072e) (w 0x27321dac55b12fa 0xe5c1bf80450b4a 0xc0c38082e686ff 0x340c37442e785e2)))) (q (q (q (w 0x114c067838b094e 0x2da4173833509b6 0x3f433380f71abe 0x1fcc4f180b7008a) (w 0x315a07bc0450cce 0x23842ad848d0962 0x8040e38409085a 0xe5e23d869885cf)) (q (w 0x24ec17383bb8ae2 0x9d41b4854b0d82 0x14c40784275838e 0x114c2168449058a) (w 0x152c05b80cf0776 0xcd408080ed061a 0x3c602280f706fe 0xdfc07682750031))) (q (q (w 0x2dc022810101ee 0xf841cb427581e2 0x10b41c583b485cf 0x136c17384270856) (w 0x22413a82c50ede 0x33c07b807f01e2 0xc342a580b708a6 0xcd4022810101da)) (q (w 0x129c18184fa8113 0x124419e8c53114a 0x11244708755091a 0xcd422980cf084e) (w 0x213c204895506fe 0x2240768779061a 0x2dc022854b01fa 0xf8c4e940f18402)))))) (q (q (q (q (q (w 0x3f405b80890fce 0x112416240f7808a 0xe2c07b842701e2 0xdfc076830d0a96) (w 0x2dc07e808912aa 0x10aa078c409008a 0x25543f380f105ce 0x102407e81010112)) (q (w 0x226022854b016e 0x1ba4078c6c303f9 0x33c62988a50952 0x3de410884f08a6) (w 0xf7c24684b10b91 0x11ec23b89750a1e 0x123425840fd8812 0x1142a5840905c2))) (q (q (w 0xb9e2878c1684eb 0x172207ec99101f9 0x197c56283f907be 0x9d407e861100a2) (w 0x42407b80b705ce 0x3de04480b70946 0x11407b8b570161 0x10b454640f78112)) (q (w 0x42462b82110952 0x2dc22980cf0162 0x3f604480450a96 0x12cc02280ff11dd) (w 0x2eac1048b108423 0xf8c02280ff0112 0x189c0ef42118422 0x152c60f80fd07d6)))) (q (q (q (w 0x114040802901ee 0x2240848bdd0056 0x202213ac211016e 0xf5423a43358402) (w 0x14407e437f8706 0x9d41ef833508f6 0x42417380810056 0x152c05b80f70422)) (q (w 0x21a207bc089008a 0xac01483df08f6 0x84605b80890212 0x102425880fd13a5) (w 0x9d44eb842884eb 0x114040854b091a 0x2dc04481090056 0x3f607e8ce484eb))) (q (q (w 0xb8407e86250fd9 0x6640e9827508ee 0x20410883eb0a2a 0x2dc0848bdd06fe) (w 0x11407b80890a96 0x18b421f40f7820e 0x11ec0fc81f703f6 0x3ac05b83df07c6)) (q (w 0x80402280f701de 0x41e2a5872481fb 0x11407b80ef08f6 0xf840fa4109816e) (w 0x3dc07580fd0212 0x2de407bc045016e 0x152c28d82910402 0x86207ec0f7008a))))) (q (q (q (q (w 0x1142a5842b0046 0x152c21541098112 0x3f4022819101ee 0x7ec12c88f28323) (w 0x7c40fac1f903ee 0x5740ad81910056 0x80402280b701fa 0x11ec083804481fb)) (q (w 0x64625f80b701fa 0x10ac011807f03e1 0x152c05b862d0212 0x42602280f70322) (w 0x11ec215807f004d 0x3f43fb81910212 0x1142a580b701ee 0x11d43168742804f))) (q (q (w 0x3f651780f788f6 0x3f40fa81f101ed 0x1145d581ed16d2 0x80404480b703e2) (w 0x66428a847a81ef 0x15841f540fd8c5a 0x3f40ef858708f6 0x199c013819f016e)) (q (w 0xac60f842b01fe 0x1142a580f70102 0x2f7425f8a4c81ef 0x3dc013819f0112) (w 0x11ec3924089808a 0x224077854b016e 0x152c5d64089808a 0x11403f8027033e)))) (q (q (q (w 0x2402013c0f70112 0x8042a384b909d2 0xe0c1ed8a12808b 0x3be10083888113) (w 0x248a07bc20111c5 0x8044bc40fd8402 0x6461008a9e8213 0x320efc2011201)) (q (w 0x804005400d8402 0x1e10080068017 0x2cd20fac2011751 0x80451b41f78402) (w 0x7ee100827e83f3 0x2ec2108c2010a65 0x8041d342758402 0xa46100880a84ff))) (q (q (w 0x2de2170c20111fd 0x80451142e78402 0xdfe1008950866b 0xf421c1c20111c1) (w 0x80465643898402 0xe9e1008cb6872f 0x26621dac2011591 0x8046b743bb8402)) (q (w 0xf061008d92877f 0x191a1e8c2010d11 0x80412643d98402 0xfe61008bda849b) (w 0x50a1fec20118e5 0x80465f41438402 0x112e100844a888b 0x45a21fc201087d)))))))) (q (q (q (q (q (q (q (w 0x80448c41178402 0x1a6100806888a3 0x28d2231c2011205 0x80446e44678402) (w 0x11de1008a7488eb 0x16ba23dc20114ed 0x80416744938402 0x12761008c6c859f)) (q (w 0x2d8206cc20101b1 0x8041e644a78402 0x12b61008756879b 0x962257c2010bfd) (w 0x80440942598402 0x10ce10084328967 0xe4225cc201121d 0x8041e243918402))) (q (q (w 0xc7e100831e878b 0x47a0b9c20102e5 0x149c680411f81ae 0x12fe22989268403) (w 0xfc40888d490225 0x42c01388928983 0x218a279c85f0217 0xbdc6cf44fb89b2)) (q (w 0xd1c42345118032 0x20c400f87710a22 0xdd41b881d91222 0x1a4c361854310c2) (w 0x217c07186870dd2 0x7c3b845118a8e 0x1ffa288c511035a 0x144428ac85d0baa)))) (q (q (q (w 0xddc510451190c6 0x2f5c1fe437786ea 0x15840b28c4a8a4f 0x14c61968c2d10ca) (w 0x14ce1ba83731ab5 0x62c25980e309e5 0xcdc11d826b1a42 0x1c7c33a86930532)) (q (w 0x21843ff85d510ba 0xddc38e86f10a66 0x8ee61688650a62 0x123c108839307f9) (w 0x4d4651851b0f26 0x21841ef823b0262 0x1bc42ea885d0a66 0x219429883770e3a))) (q (q (w 0x8ee3ff8511185a 0x7643c981a710c5 0x253c1c9885f0422 0x18c247838307fa) (w 0xf7c24e8ca30a36 0x2194288837506e2 0xe6429343fd985a 0x299a247c3df0216)) (q (w 0x1ae4071839d1716 0x584247815f10be 0x175442e83fd0262 0x30b4432837506e2) (w 0x8ec41887ff0a22 0x10a4224874c87fb 0x218a259c06300ce 0x2af400644f38362))))) (q (q (q (q (w 0x3454293c6b90692 0x1d340a88449069a 0x2194259818909e6 0x20c43ff8511185a) (w 0x1e4c37486930476 0x1b8c4cf850b026e 0xdcc25180e316aa 0x12ce1fe886106ea)) (q (w 0x544224834d0a4d 0x211a279c4f30e9a 0x764133834506d2 0x1e4c259839d09e6) (w 0x1b0c4cf850b026e 0x38c5aa86e90dc6 0xdd41b983710946 0x8ec41887ff0a22))) (q (q (w 0xff44308c2d10ca 0x42c08d81f883b3 0x21940ec885f0732 0x217208dc511185a) (w 0x1ffc08d81d98baa 0x46c08387b28237 0x2c040c987e2820f 0x1514464843307a2)) (q (w 0x46c3d981070e4a 0x21942b08bf90c5a 0x1eca083cb4b185a 0x1e4a0c9c11b16ae) (w 0x1364583813906ba 0xdcc1b88b3710d6 0x218c43080d906ea 0x217c392854b0a8a)))) (q (q (q (w 0x158408388310326 0x46c3d98c2d10ca 0xc7414084ac820f 0x21ac313843b053a) (w 0x35c3b8886309b2 0xdc4252868709a2 0xddc38e8ad706ea 0x1b6c5224193820e)) (q (w 0x8ee08585b903f2 0x1ecc0c98b5710bd 0x6fc43141938236 0x1b0c1a881fd0f26) (w 0xdd41b884a50dd2 0x211c42f8b9910d6 0x41c0bb8937068e 0x64c418811b0f66))) (q (q (w 0x217c5cc886b09f6 0x1ecc0838177126e 0x98c07e41078236 0x46e30980ee81fb) (w 0x41c0c9c5cf10cd 0x173c3ff41078ffe 0xdc46b5426390ce 0x173442e428186ea)) (q (w 0xc766168864853b 0x20641bbc6310fd9 0xa76433829d020e 0x1ecc28f842d01f9) (w 0xb340988995154a 0xf844c3849312ee 0xc3442383911962 0x218c08388190c62)))))) (q (q (q (q (q (w 0xc23689c5053a 0x174440288648007 0x1744432405580aa 0x2b1c02a897707ca) (w 0x7e2001c00310ba 0xa743188b2f07b6 0x15647d81071032 0x11b408386951031)) (q (w 0xfd457140fd938a 0x236c1f484cf172a 0x3f435c847101f6 0x206431888fb00aa) (w 0x11b44e2829d020e 0x14dc0b140558006 0x40c1da899d072e 0x206431886b91492))) (q (q (w 0xc23689c5020e 0x14d41cb400380aa 0x18c402a800301f6 0x11b44e281071032) (w 0xed434a89948007 0x271423680030202 0x1a62001c1071032 0x15608388190a8a)) (q (w 0x3f6140897d1915 0x406083847d1031 0x40414ec5430a29 0xa8c57f86b88203) (w 0xa742ea885d1a2e 0x23a421687ff063a 0xa0428f896f0df2 0xc42f84d901fa)))) (q (q (q (w 0x211c02a87b30366 0x218c0838819061a 0xc080886a8007 0x1562c789a48007) (w 0x3f61ba83730839 0x34003800b0d71 0x14943c9835d06be 0x218c3a681c701fa)) (q (w 0x206418688470896 0x10b40018861020e 0x10fc64d860c800f 0x14943c9835d06be) (w 0x218408388190c62 0x136442f400b8006 0x1ecc076855516ce 0x1bac0d98bc50df2))) (q (q (w 0xdcc005850501fa 0x18c4186884706ea 0xc43081071032 0x21ac00388630007) (w 0xc72003c42d00aa 0x20640038a610ac2 0x2cf440c4007820e 0x1a6440c400b820e)) (q (w 0x1a46ac4055820e 0x158453086fb142e 0x1c07ec31d00d3 0x2172003c1071032) (w 0x84c2e88585040e 0x286400188650b26 0x1c08388190c62 0x152001c863085a))))) (q (q (q (q (w 0x21ac00184f5138a 0x2942001c007077a 0xe5425d8aaf0c52 0x7ec1de80030b1e) (w 0x1c08388190c62 0x41c07e88188007 0x1bfa001c2630006 0x5dc00540078a96)) (q (w 0x10ec131400b8006 0x136c4358771062e 0x217c252828109a2 0x41c40c837506e2) (w 0x18c4b482e100ab 0x14cc5c480cf0dde 0x6cc1ba837301ce 0xc34423800b0f66))) (q (q (w 0x3f643181071032 0x1eac3a684490325 0x2c3d9806300ce 0x4c42f783f88203) (w 0x40432b81870f26 0x123c02a86e90d26 0xf7c2a185cf10ce 0x1ecc0d980fd10c2)) (q (w 0x206418688470016 0x7644188863020e 0x42c0fd894e80ab 0x41c4cb881881fb) (w 0x11da080c5d510ba 0x84c164879306be 0x2ef415689610a4a 0x29f426884d315f6)))) (q (q (q (w 0xc1ba83730216 0x211c00587b30366 0x206431a8863061a 0x219a0c9c861020e) (w 0x2eec2e7842d0aca 0xdc45cc801f0ee2 0x76600587b310c6 0x2e8c0fdc3510f25)) (q (w 0x6cc1b881d910d6 0xc34423800b0f66 0x41c40c886110c6 0x175442e819310be) (w 0x2e00180550202 0x2cf203bc0771265 0x40608388190a8e 0x217c048852503f5))) (q (q (w 0xc1b983710202 0x175442e805510c6 0x2182001c00b019e 0x175442e8003132e) (w 0x1ffc18e81071032 0x2e1a3884e8007 0x1561c983d701dd 0x17444148173104d)) (q (w 0xc342a1881b0b9a 0x4064e2854c8123 0x61a083cdbf0309 0xd2c1e0419391ae) (w 0x7662dc8d29069e 0x199c0c885910b09 0x18cc56d839f15e6 0x7ee23080ee8323))))))) (q (q (q (q (q (w 0x1ff2103ca810309 0x26e2131c807038a 0x2d3c2a58ced038a 0xbb41e1426384c6) (w 0x1612140c661019e 0x198418a821314ca 0x50410342138b2e 0xa762cb8aae840f)) (q (w 0x7dc567841b09c1 0x161402e84f7092a 0x19843088b4706fa 0x7c14e8227046a) (w 0x2944581405d938a 0xbd20fbc9c50cc2 0x271400f837d03f2 0x19845a381f700ba))) (q (q (w 0x7de2b08aca80bb 0xc291852115e1 0x6de0db836683f3 0x22820e0c1c113b5) (w 0x33c17042359212 0x255c66c82d90162 0x9b4133836b0d76 0x9e446a429d80c6)) (q (w 0x228421684630ab6 0x134407b84e911a6 0x2c400f88930732 0x33c06980e30f02) (w 0x26ea156c82906c6 0xab412dc18904b6 0x344441489cd053a 0x72c11042ad86c6)))) (q (q (q (w 0x38c14e809e8443 0xb3659c8c3c813f 0x152c6e6801f0a0d 0xd3421f42ed8a92) (w 0xc764e286610692 0x1a3c4b4840d1699 0x156c2d089848693 0x313411582de869b)) (q (w 0xb3406c422b862a 0x204446d893881b3 0x1cba166c2b314b2 0x228425188b907ba) (w 0xdc62318c2685bf 0x10ac2118077098d 0x42c277849e80ef 0xdd630d80ee86e7))) (q (q (w 0x22821c8c62d16b1 0xe563d087c1034e 0x4c46ef8b7b0cad 0x57c3d088410f82) (w 0x53c0ab8857034a 0x256c57741a58032 0x20a4444829901c6 0x6946c6830d0e0e)) (q (w 0x1f0405981310032 0x2ce0af884102ae 0xe44392854310ed 0x55c0a783950166) (w 0x2284465872a8167 0x22fc17d851f117e 0x6b4450414f8f02 0x249c0a7415f8f82))))) (q (q (w 0x1e04302860902be 0xed407c80e9016a 0x11cc05985190c5e 0x3a60e781d4816b) (w 0x3e623980b317dd 0xe5454d88eb1915 0x147c45080f90f42 0x210423980b30a32)) (w 0x22243e080e3117e 0x2b4c41488fd016a 0x2d417a88da816b 0x16b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(1,67),(3,932333094467510411),(5,12550144064),(6,98967590600851),(7,657604719695413264),(12,46),(14,14362001441),(15,1826969),(19,14161666199),(22,1121523865732169905),(25,136904969724018),(27,12214255649),(28,132505983500321),(29,122609438769182),(33,12987052816778589241376),(34,8006855315719552426126),(35,5030428816701378991707253570256921),(36,284753715345052483775252078606),(37,708172430461504676964849680406),(39,8191178615430451511443),(40,136903963377778),(42,1058462474557808839),(43,128652524380175),(45,132505044066449),(46,1121518917392867442),(52,1085496716772696178),(53,927828394320977935),(54,614089290961820442122248790080),(55,113262247657500),(57,1582191371073917348503010435743750),(59,40878629198401404446771811061901869195),(60,132505849405495),(67,85772107784223),(68,71032583247640519962632307),(71,16174653473),(72,1004423126379806774),(73,477899263172476097388490792993),(74,435805674616520401644369838214),(77,932333094467453073),(78,105563586494497),(79,4198909424426730561756729945882655),(80,124259780731049),(81,708186330525489717430808944659),(83,963884132261617799),(84,282270278373146871828672757766),(85,2028471242300489109506482273075206),(86,1121518916856070258),(88,14362787926),(89,1080984317495238768),(90,72543740517637060364746864),(96,16644915320),(99,54408008319310177917214753),(101,105563720744993),(102,1004403328727646255),(104,15704997946),(108,1085496717980942542),(110,2398288416358994755601),(111,8855301930079440609313),(115,27506087995559712257204246),(116,96722920731492676010516512),(119,14228750536),(120,1950125163467431968),(121,7932964726946336424000),(122,8855301908088200896543),(123,119311441690777),(126,121510464970954),(128,1004422577496768626),(131,2398328948755641090070),(132,14832853192),(133,14497276111),(134,36225357558438977451441559272291557398),(138,1085496716772769936),(139,596734554919356978718689050764),(140,4422025862299828705672540457263126),(141,1121531011081502834),(142,129206173671538),(143,11437526309087280939033),(144,8670811987840037118067),(145,12550733920),(147,477900774182122617140975247393),(151,122608431669272),(153,240186664156269352916145717279),(161,12550733963),(165,12618090910408166268950),(166,58035339135439730027274273),(168,8892389111500119351435),(178,16174653495),(179,8670951601627307663474),(180,927847086823956513),(183,846816880043695580120248672326),(184,8228112634874803667008),(185,132506923524210),(186,8080493645739030790198),(187,14966579315),(188,539806541522675632447970295863),(189,129206643695786),(190,16711794881),(191,5821601264192622597786457839239190),(198,14966063134),(199,132506923114641),(200,4888610425147422568008700360999047),(201,19647110820264355939172366),(208,131955221250102),(209,136355147006072),(212,86871620321313),(215,2398328957001978265617),(219,1441187618644795417),(221,105563586428961),(224,11806208971939372015633),(234,1441283831818100768),(235,1121502421430018193),(236,132506923262128),(238,36573585126071831024304160),(239,8191331766408306016398),(241,136903090692231),(243,72845676680513201189339183),(244,23757406307),(245,614092617278828933957412864138),(246,94018043199622),(247,614092615507828886501460099206),(248,124804368777350),(249,12618117929805699014681),(250,136903762043084),(251,1121525514328416370),(252,289712427268423716297037643828),(253,986406530055766216),(254,1441218405574565920),(256,128657558224992),(258,986391133402873998),(259,3357573156885045174294),(260,15705333875),(263,1324083581899038726),(264,121510733349021),(265,9187482969085830422697),(268,1108009766436126854),(272,67101249760374973569048718),(276,75263491412736369298186390),(277,1121515067021910185),(280,135253219221673),(281,7859263322892843270280),(282,1080983767806247005),(283,614090803631881119930512515220),(284,8117283551094550700171),(285,8892389110401145102451),(286,5801383230797404846343258486087702),(288,29319845736435318991872026),(290,102266125508746),(291,1053945129088532618),(292,83567246057496),(294,8228058599376662290546),(296,1058470170803470504),(298,136905372598445),(299,72845455270044723861192849),(300,1058470171944542394),(301,160949132097927575430135726094),(302,96723253020602121612689440),(303,72845418363038630533013646),(304,1080962878159519856),(305,1004408280220704793),(312,117269494144196338226946082),(313,73752813929218680074698866),(314,136903761952921),(315,7583834161),(316,1080969473349263407),(317,960738189015586725192555298833),(318,117269494288329120636485649),(319,9076766470348458942617),(320,67405510478732725683683351),(322,7933032297433958400139),(323,8892389116996738302124),(325,67103463626400337247813778),(328,9076766471994505019527),(329,71284273369143989987072704177043333152),(330,684627416971264024),(334,4198909417777306507974944032546831),(335,11289920813158069854226),(336,11289920815357093109778),(337,1058466322915647623),(339,100617462112370),(340,131954280882240),(341,8043645193034236928064),(342,5030631855493097532009655514169375),(343,102816619585650),(344,100617327632498),(345,842271545871089778),(346,4381461043096104420541146531512456),(347,1085496716705530001),(348,240186967199498103152007438358),(350,7626485626920758319577906935300162),(354,105563317993505),(355,1121523862846480534),(358,4990032377591656243930216415281206),(359,1121528814138679501),(361,284755528881373903497284149274),(362,41210449345230768672792641907717226632),(367,39881343110758281534143908020627365920),(368,118211392749710),(369,932347937941610635),(370,100617327796377),(371,986402131404865678),(374,14966579289),(377,1121490875818827806),(378,16107987058),(382,1441187618443493401),(387,1004415972641783886),(388,58035339139943329654644769),(390,1581239),(391,9150512885652569923662),(392,702645114417979425),(393,5801308950768048777645503533146144),(396,1072112295786884207889086873625),(397,1121515067424546930),(398,8228229744408839561330),(399,869296444452053131),(400,16712081601),(402,14967037982),(404,3579078226246335963158),(405,9003002005453882687644),(407,1121531561642492085),(410,999919527894008008),(412,6937198168602709920719459677266008),(414,136905574195416),(416,284755831075917288663650066470),(417,136905708339381),(420,86744006617557646042390553),(422,39881018441144200543546180694014615584),(432,8338910223695779127410),(438,963870386016215063),(440,8670969630322890776715),(441,8855455087107763282035),(442,136905641001160),(443,120410416275570),(444,156547503022197383356218251001466475266080),(445,14794739153262386675778),(446,119311374590104),(447,986404880519848090),(448,581898014606079509675604263046),(449,132505379938511),(450,8892168412026620747834),(451,981890832914423898),(452,121510599155912),(454,132505044361392),(455,103375185250551454533009480),(456,129203019341938),(458,1080950782457413665),(461,74356981655103561014501491),(464,75264709032978513596440748),(467,842274297670369430),(468,15235293352),(471,131953609588783),(473,16926990841650492131713038),(475,75264524565525681067458705),(476,135255098466470),(477,9187564045424062283890),(479,67404514350056843261575318),(481,963870386419859479),(482,534848433988481306033139097735),(483,1053955575388553249),(484,111829881506892948957519927),(486,9076816015992278139048),(487,968361341596418201),(489,842273746974851219),(492,8228076619823291138216),(494,1080981568514555993),(499,981897980545433768),(502,8191345281052122964082),(505,128657223434326),(507,8191070527389523124363),(508,8191340768109532520602),(509,1108009765295243378),(511,56830298138663674387236916285111795743),(512,58034195383254618657792033),(513,1292580927314640918),(514,128656686399546),(515,203963769421856),(520,927847086958428193),(521,4340945741489597362302450498011150),(522,29319661214943689786515481),(523,10604134430),(535,1085496718383227025),(536,86446239720617418101612566),(538,131955220938833),(539,1058466322848080019),(540,7084207329024163233825),(541,136905372663992),(543,74356981650585119456821362),(546,8670956116774760267930),(549,132505379938449),(550,132504641470609),(551,65592121861922765657014416),(552,72845934799811251266502796),(558,4868238865723254535751849076211744),(559,12470512453668838203410),(561,116562259992721),(562,7600761203479598972961),(563,1085496717511106767),(565,117112149532786),(569,120410684416114),(570,1121528814138654798),(571,98967590600871),(572,74357129242571347149774963),(573,101716369694887),(574,16711925943),(575,72846119560020053162639537),(578,113643491624268673533354039),(579,1121496924475826326),(580,75264709154586700598067373),(587,9187564033877646639256),(588,1117021364273487959),(589,39880612852391082047912050042128187418),(590,1058466322848104590),(591,9150666048729750560883),(595,129207180558450),(598,9187586566718921998504),(599,968387730009669777),(600,136905372663886),(603,9187564038827529142423),(604,986403781008228506),(605,136903963025522),(606,616568497062287809880083726488),(607,136901143969875),(608,209530010150096005081521412084636491548285924710367238),(609,194068164837408),(610,9113587888804125139090),(613,36573843362474465589395478),(614,9076770979995400265878),(617,981904029939548275),(623,217903744039531901117022855194),(624,1917134),(625,15705301151),(629,1080949679992610849),(632,1121518915245498537),(636,136354006220952),(638,96723215973969593341706272),(643,963883580156223566),(644,936862535235395729),(646,1099002568859426930),(662,12282405014),(679,8191178615430451503246),(681,8670956105778502656114),(687,1621353595046060072),(688,15772442738),(689,3579060201952221806617),(692,206716307021912),(704,136904768766118),(710,1621357445551554600),(717,1020135437826175645975857856537),(719,136905372573872),(720,106690950599804599530684447),(722,1058460275534192779),(723,9187586558474799693938),(725,12618469216075332902937),(730,1121525514999611506),(735,129206509478058),(737,14362820694),(740,1099010266179010764),(747,869291496448458905),(751,36574175444400737622622240),(752,60149335686491133622616095),(753,7637816825065451446305),(758,131954281717937),(759,1085489569880162505),(760,131956630732914),(763,871584445541320659455812247569),(768,39881261889498400266438196853694193696),(770,1108019662846050418),(771,1108009767241400434),(773,8670969627573977489550),(775,112443752355270242096283730),(776,16712114290),(777,136905641074802),(778,136905640812658),(779,12986944724889504055321),(780,16107421726),(783,136903694672053),(784,1819479540909793286),(785,1117022464725647475),(786,16712130674),(790,2023538),(797,284755528844462396549617623062),(798,284755831075917288663582760974),(802,1121528809910419486),(805,986402128519151755),(810,136904768684213),(811,10551803340134145040398),(812,29319845736435871566266394),(818,14351864145614343323654),(819,116009685147786),(820,131953946067056),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,3449143),(825,16107372568),(827,837768498281513018),(828,3481873),(832,3449113),(833,3514649),(834,3547417),(837,3383583),(840,3514655),(841,3547423),(843,3187043),(845,1751925546499235846),(847,3186995),(848,131951999467550),(849,963857191877664907),(850,136904365957321),(854,3547447),(855,3383611),(856,9150512902143969075257),(859,13872496542762679066649),(865,3547457),(866,3187015),(867,16617236399593237087901235419493253126),(869,14647165200672710262850),(870,14942313105852063088706),(872,15052993570294320398402),(873,999886538988003475),(875,1080944184179867760),(878,12765583798203610259485),(880,131955221282874),(882,284755528881373903497283764246),(883,1121511768218574962),(885,3383643),(888,3514715),(889,9150670557277515841651),(898,1053922586415644778),(901,8855405529915917942896),(904,120958292951208),(906,128657021952147),(907,3383667),(908,3416435),(909,9150449853955188408377),(912,12618009843415447429145),(914,1818738),(917,36574286124867380446691360),(918,36574286205931623916429337),(919,4503237210804313755287719671758870),(922,86441553801710807428620317),(924,136905574195384),(925,6899901992032109551670),(927,8855139800492855271457),(929,1108009767442727026),(930,128656686366774),(936,8855419042361449373723),(942,12281446446),(947,86871888756769),(948,15704719384),(958,36573585072016539659739153),(964,1058470170803519626),(977,8191223650876633850006),(980,932333094467477639),(981,1058466322915647630),(993,124259244040231),(995,1117025213437550707),(1002,864771402066083904),(1003,72846414689910834073297072),(1005,927821796849270862),(1006,15705047104),(1007,963869287847886934),(1009,129208186880114),(1011,80273610948704),(1012,2080514063),(1013,65288156192370657376477319),(1014,16510574799),(1016,1121528812863660146),(1020,14564114486),(1021,16107618358),(1024,1116992773347090489),(1025,12654984380961251581974),(1038,284752808613717738307371589654),(1045,13825671192),(1054,1121528814138425517),(1065,105563317084184),(1076,129205905178738),(1083,16108044494),(1085,117269494288334069109948482),(1089,284752808613717738307371589657),(1093,128653061644312),(1097,118761685901462),(1111,9187347830307059146785),(1112,1687648),(1116,8855256894083166822423),(1118,932351236409311377),(1120,6937123890989139388337624120483895),(1121,999912930287362190),(1123,2810177),(1125,1117024659184681049),(1126,10551947470165694996502),(1128,770202407363797126),(1129,8670969628123868012742),(1132,3449209),(1135,837722313356206107),(1139,36574286124865180886564896),(1141,2892063),(1142,3088695),(1144,711654513232322590),(1146,1058466873409683663),(1147,1059751029318375721667783819290),(1150,14698143858),(1154,10551974491763392094230),(1155,132506923311290),(1156,8855419025868775497821),(1157,8191075032089131901070),(1158,544988887400325145),(1160,86441553801713007995387935),(1161,708131022280062442320593084447),(1162,1058459175083261999),(1163,9113623905506985975943),(1165,10551947470165694996494),(1166,9076635854963142344819),(1168,11437526296992653131814),(1170,10551974489564368805902),(1172,2629947),(1173,132506923311273),(1174,132506923630800),(1176,132506923581642),(1179,1818839),(1181,3514721),(1182,2892097),(1185,846816881224440323224990384150),(1187,3416379),(1188,2176904968926251892750),(1189,12654858277971051143182),(1190,3579082725450198679581),(1191,118211460325578),(1195,3383607),(1198,29319808829440772280672285),(1199,1445686270402805782),(1201,26297162157928486757777430),(1202,16926990787607296603275286),(1204,3449175),(1205,299616249482075199291347124249),(1206,26599578080260235488083990),(1207,3383639),(1209,26296202859679909463449626),(1210,986405980031524979),(1213,1117010367546597430),(1215,1116998272918749241),(1217,14315123807345938333762),(1218,131955221053470),(1221,932332544376094855),(1222,8191196629828960985235),(1223,136903694680178),(1229,1589833896957722674),(1232,1022573837773095336522956595222),(1233,12765664863547799822362),(1235,36225803712029135902605249849139257376),(1236,16712015951),(1238,8191291231262276305035),(1239,26599578080260235488075790),(1240,8080637788417044865139),(1243,113262583087151),(1244,13825998912),(1246,123615100291544634567647238),(1248,16106913839),(1249,129208187142258),(1251,284753715345052498618726211606),(1252,132505715417264),(1253,72543740508641409404895374),(1254,1966314),(1255,837770698042974323),(1256,15704260655),(1257,1917024),(1258,15772237997),(1260,999913480378237063),(1261,11806208971939372072977),(1263,3039553),(1264,8191070527389791625366),(1266,864792845160382608),(1267,2842935),(1269,8191075032089131925651),(1270,999912930017943567),(1271,828762947421626482),(1272,122607827943471),(1273,999886538987937931),(1274,13872496542212319518776),(1275,932333094467453063),(1276,9150639008432972570679),(1278,837770146676269171),(1279,609134810942670958924904456214),(1280,1116998272919207993),(1281,19647221500737044600799247),(1283,15704965174),(1284,792356587177400500631468638240),(1286,1085496716705669265),(1287,1058466322848465038),(1288,8892393606303452627088),(1289,67103500542410331765948531),(1290,8043618172539943247899),(1291,132506923581610),(1293,134156593750236),(1294,9150449851754554531870),(1298,8191345281055680061587),(1299,15839494325),(1300,1414193508872806426),(1301,1121515066753458290),(1304,132506722107441),(1305,15704768542),(1308,1693481561116835896),(1309,124255954870343),(1310,131951059542065),(1311,15705161775),(1312,1017936123614609543),(1313,932336942758183047),(1315,118211393175694),(1317,132506923114545),(1319,932333094467453067),(1321,74355800919345115539062899),(1322,8191286724913869873287),(1323,13872496542762007986201),(1326,29319808829438023770046493),(1327,34760233285631685872205855),(1329,13825916982),(1331,26297162157915291007500302),(1332,12987016787981636984849),(1334,73752703046042770454798419),(1335,932332544577454225),(1336,1058466322915647686),(1337,1121531563521802409),(1340,981886983817895994),(1341,10551929440923711389721),(1342,118211594543254),(1345,70730351792736862400528588),(1346,16926990841650492131688462),(1347,122610244829238),(1348,869295894494912657),(1351,29319698144468883111936022),(1352,8670987639219748421766),(1353,132505110650929),(1355,29319698112917294823981078),(1356,29319698112917294823981070),(1358,596758433233301074223644999712),(1360,1098993770350174322),(1361,136904365760681),(1363,29319845736440270149648410),(1364,118211392790675),(1365,129207784661197),(1368,8855401009271242760281),(1369,9187528006731908677784),(1370,16926990841650492131721238),(1371,26599578134303431016497166),(1372,26599578080272879938953242),(1374,132506923434153),(1375,1121511768487010418),(1376,74357276780479199505956978),(1378,981904030141407378),(1382,1121520564311597170),(1384,1121528813534494888),(1386,999886538786652193),(1387,3514711),(1388,1400667868462891030),(1390,999912930286379079),(1391,136904969732210),(1392,128106058031264),(1395,12765664862997775466522),(1396,113260301795358),(1397,999920078253801619),(1399,10551929453568162258970),(1402,1108001519159402643),(1403,136904164704437),(1404,8670969634171181932686),(1406,1121528812863398002),(1410,1441218407722131481),(1412,11437373169657520209951),(1413,134154512908402),(1414,8043708259925788049435),(1417,136905372827856),(1418,1585381974309797920),(1419,6899902032168378056819),(1421,1085462078800461854),(1422,15237447501882203758617),(1423,67103463626397585247453299),(1424,124259244040358),(1425,75264709168098047222538418),(1427,136899600736370),(1428,238048629948448),(1429,117112015798416),(1430,27808651527870649867649046),(1437,188570606698528),(1438,1818807),(1439,16712024257),(1440,999886538719502471),(1442,932345738918355079),(1444,710650428004830577800832614425),(1445,1761394),(1446,12618009843414642122777),(1447,105563720712225),(1448,8855274888140710928435),(1449,136905372663977),(1451,1761439),(1454,16107815008),(1455,9187586566722680537270),(1457,3579082729848245190685),(1458,842273747645841542),(1461,29319845686869884500394006),(1462,132506923507913),(1469,2398342467800927518735),(1470,1117012562409136157),(1471,136904903041230),(1472,11843327641718031310870),(1473,1117012560395837527),(1476,27506087995559712257204238),(1478,1117024663345430617),(1481,132506319511753),(1483,13023919280029776404550),(1484,2040030),(1485,1117010367815032890),(1486,7711671320714378879023),(1487,1932097572362125344),(1488,136904768413877),(1490,131957100593242),(1493,1017931727178743942),(1495,9076843043638027665614),(1498,104581233684353502224728123),(1500,9187586566722613346473),(1501,3579060207452397232153),(1502,9076640358011872919699),(1504,131957100298294),(1505,864788446711185552),(1507,8633787881006215995425),(1508,11437499272096421175334),(1510,102816551534646),(1511,1108013066112065702),(1512,127558517186767),(1513,8191286701821508403345),(1514,113),(1518,963870386017198219),(1520,9150512907648506642489),(1521,1121531563320557734),(1522,810742502202212376),(1523,114363102126215),(1524,1117025214511390934),(1525,12617969311018801094687),(1526,106115086336028),(1528,105563720646689),(1529,93696068076206599713513494),(1530,12618117929806504124441),(1534,26296202859679909463449614),(1536,8191196629278802469009),(1537,10551929453568162258958),(1538,810742502202261534),(1539,864790096045736000),(1540,8191196629278802469006),(1542,102816283992218),(1543,1950094376537677849),(1546,1004416526491730054),(1548,16376365229),(1549,75263971203753460492591283),(1550,284755528844466903997535723542),(1552,716157561896435770),(1553,8191286701271417012369),(1557,8670987648569691291786),(1558,107),(1559,8670969634721742692491),(1560,4503214924862473048370571058618457),(1565,1053941280395296874),(1566,132506923532469),(1567,136905372827824),(1568,13825720350),(1571,58034269170230913495998497),(1573,1085496717980680364),(1578,131951998918686),(1579,136353804386393),(1580,1085464278830661662),(1584,1116998266677551168),(1586,129203220398110),(1587,8191178614880561479833),(1589,1540347076943732806),(1591,132506923581626),(1597,8191178615430451536019),(1598,36890296136796300583487281444680253466),(1600,8855279415932480438384),(1602,8191178615430451511449),(1604,135252212621478),(1605,12987052816778924843040),(1607,1116991675178483832),(1609,103371201321300480420937750),(1613,124806650757288),(1617,1058466323049865370),(1621,8892330556458022346894),(1624,1085487920612253835),(1625,1121531561172869304),(1630,11437499272096421175318),(1632,927840490828922958),(1633,1058466322848006279),(1634,98967590600800),(1635,74960485190077466081837190),(1638,117660294234140),(1639,132505111371945),(1640,995415927058317345),(1641,7896044219949998620695),(1643,27808651527885493341773846),(1645,1053921484755968033),(1646,1053947876525031457),(1647,1053947876122378273),(1648,1441187618577702937),(1649,609134810942670958924837101590),(1651,1966176),(1652,36573585126071831024295968),(1653,13825212463),(1657,132506923212893),(1658,128656686448704),(1661,869289297358069856),(1663,2892057),(1664,15705161824),(1666,26599578134321574636158998),(1667,36574286124867380379582496),(1668,15235244200),(1669,74355800923858063028699251),(1670,932347937874485393),(1672,9150666030035837517881),(1673,136355548954703),(1674,999913480378261639),(1675,8670969634721743102099),(1676,136905372311633),(1679,1878064270491967514),(1682,131956026753114),(1684,132506923172009),(1687,136905372819632),(1688,1121499123901980841),(1689,132506923532405),(1691,136355549659256),(1693,869291496448450713),(1694,710606902247952746125117874198),(1696,450657930411919904025178538010),(1699,26106216547),(1703,67101286662872519668801671),(1705,14966775872),(1706,16107700288),(1708,132506923434160),(1710,129206173704365),(1712,4989928379744481791789301168865311),(1713,128653464035358),(1714,132506990485649),(1718,131956361347119),(1722,128655074705455),(1726,16712081581),(1734,16107814959),(1738,96723215973965195295186976),(1740,75264709168094750700929176),(1742,1941710),(1744,16107954266),(1751,130302731477022),(1752,1966286),(1755,12618469225971206258775),(1760,72846451529336542094041166),(1764,8855419025868774957083),(1766,79),(1767,1121509568993697839),(1775,10588723864723809107994),(1785,113261911916591),(1789,596758430023418982762189094944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2524911 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc316865b0c09 0x240028519016a 0x368205ac4730166 0x21e205ac0b509fe) (w 0x10543c040f99b9a 0x53e45081b31112 0x2f40afcca31399 0xd1442b41a58166)) (q (w 0xace3e083950366 0xb9c03188a11806 0xe5e34880b30f82 0x3bc1dac6a51719) (w 0xef6229846917d6 0xacc2ac89ed1805 0x24ec34885431142 0x12e21e0c51f0f82))) (q (q (w 0x2b5c25583b50166 0x222441487c101c6 0xed605a83df0412 0x28941da838b0781) (w 0xef441485431112 0x2d41ea83df0412 0x222441487c115ae 0xe5e4148889072e)) (q (w 0xed621685591141 0x67c1da837f0845 0x2dc234851f032e 0x150c059851d0a36) (w 0x91a1cbc3971276 0x241cb83df034a 0x2b5404141a58166 0xe4c5388447076a)))) (q (q (q (w 0x150c0598009000a 0xb9c05b851f0212 0x266a173c0b30a1e 0x30ac22982e70aba) (w 0x244e68d171946 0x210414c85430166 0x127438a40b5816a 0x2cc00480050106)) (q (w 0xe9c23d82ee85cf 0x75436081a50c6a 0x275419f846f016e 0x2f4059871507be) (w 0xc343d182de834b 0x1c541ef81a510ae 0x2dc2a180b305ce 0x29c20d2c46f1112))) (q (q (w 0x114c38a849d0bc2 0x81603e820485bf 0xe0412783d304c1 0x14123852d07be) (w 0x2f405b80b30012 0xb7c15988a0848f 0x2cc23182050f82 0x11bc4448469016e)) (q (w 0x692102c2471052 0x2cc10282e715aa 0x2b520d2c0b70a86 0x69405a42058166) (w 0x276c49e83b4848f 0xba42be82f114e2 0x20a4102863505de 0x345c12380830a3e))))) (q (q (q (q (w 0x215c4e6849d1856 0x150c0598009000a 0x69400c80bd016e 0x2d441440b78eb6) (w 0x2d60d280b7061a 0x118c4e6837f14e1 0x57c0598469016a 0x2d66d880b38166)) (q (w 0xd341a4840f1249 0x6b442b830d1052 0x21e43c0814f07ba 0x2de45088890f82) (w 0x1464044846901dd 0x2e645c640bd8422 0x103c4a584aa829f 0x2e041b3415f881a))) (q (q (w 0x228409c849a834b 0x81619681c90f42 0x91e17a85b51399 0x24240df8c8b117e) (w 0x22843d087a310ae 0x93e4f080e5016a 0x1f407285e303a9 0x3a20eac6c310ae)) (q (w 0x36c40ea8195033e 0x1b0c07287a310ae 0x53c1bc40e98e06 0x178c0e488a11212) (w 0x102407287ef131a 0xc05a88971112 0x210410281968393 0x225c22c85d30392)))) (q (q (q (w 0x222407287a3016a 0x3a412741c98032 0x652074c88901ca 0x3a20cac1cf00fa) (w 0x224a074cdb10392 0xf3c48441c981ca 0x276c360893b0aae 0x13bc4508d11038e)) (q (w 0x6543ad81c909a2 0x2d407480191b62 0x3a607287a310ae 0x1e8442b84d116c5) (w 0x228444980b51212 0xa941728d0a832b 0x18ac18b82b116ca 0x7260048005090e))) (q (q (w 0x1e8442b8b8d16c5 0x72405a88a11212 0x1e8c42b8a3d032a 0x319c02781cf01ca) (w 0x73c0ce808501d2 0x2400280e9009e 0x24ec47b408581ca 0x6fc61886350aae)) (q (w 0x215c3d088411212 0x121c45088bf061a 0x2ec05c813101ca 0x51405a80051902) (w 0x2d411a40b9810a 0x1d6a074c085028a 0x13ac0de8857117a 0x2120cac8a10f42)))))) (q (q (q (q (q (w 0x11720e4c8891552 0x128c3928459029e 0x39444b81950392 0x51405a80051902) (w 0x4a20a7c8a1010a 0x4a62688b8d0646 0xb4c0b3c16710ed 0x4c444b84a30252)) (q (w 0x2222094c8791142 0x3940e88129126e 0x2d40028c81015e 0x53c0748085028a) (w 0x1b742058558815f 0x28a435a86f11276 0x2bc42b84eb02ce 0x3a4450814f10f2))) (q (q (w 0x21043d080b91052 0x2140988c81028a 0x7c05a8897000a 0x7044638b4c810b) (w 0x20a410c82f70716 0x215c3ad8b3d0032 0x1e0400281cd0396 0x36342a5862d05ea)) (q (w 0x2145a588890032 0xbc40db40af9142 0x1e0418689ef10ae 0x16ac10c40b9810a) (w 0x1b0c4b780b91052 0x24242ab87030df2 0x140cf80af0f42 0x222431682f50f02)))) (q (q (q (w 0x22840428b4b1562 0x1cfc2ab40af816a 0x31425040b99212 0x295c02a860908d6) (w 0x22fc27c878905f6 0x155c28f85b506a2 0x1be405c87270012 0x8641c58b4d12de)) (q (w 0x1e0444480050c5a 0xe442a5804f1052 0x2144508b4b1562 0x29bc3ad4055816a) (w 0x1be405c80550386 0x8641c58b4d12de 0x2ac4057804f1052 0x2d2c2a588a11112))) (q (q (w 0xbd46c6862d0722 0x2d40028019139a 0x37a02ac0850f02 0xc0c30740af86b6) (w 0x1b8c361871906d6 0x1c8c0f4838f0dd2 0x9f436686970d8a 0x22e2062c003087a)) (q (w 0x1df431d88bf08fa 0xd6c42b8279018a 0x30b41bc85230a42 0x22ac3f7875b0032) (w 0x2ac40bb84590f02 0x2bc6d884091112 0x2d444b808500aa 0x5146d88a6f0006))))) (q (q (q (q (w 0x308c6d840af9142 0x1b9422e80cf02aa 0xf74484873f02ee 0x222422c80851142) (w 0x2bc05a889700aa 0xc340f0804e818b 0x5dc22e860102aa 0x222422c88a107ba)) (q (w 0x1d6c0da80b5112e 0x3143d080850f02 0x1565ab8055015e 0x12fa042c0d50651) (w 0x21041998beb052e 0x2424028835109a2 0x25a434689470a3e 0xd9c42b40af8d1e))) (q (q (w 0x1aec4c782f10646 0x13441ee8aef0d16 0x1a2c37c80af0aae 0x2be44488a115de) (w 0x19042ab82bb03f1 0x1a2c1d288d90df2 0x2ae454b89730d1e 0x34440d980e315de)) (q (w 0x22fc41488ab10ae 0xaec1d581f8816b 0x1be432086430aae 0x2ad4347868b11b2) (w 0x19aa062c185152e 0xc33640df8006 0x4a600186ca81d3 0x1b320a7c00306f5)))) (q (q (q (w 0xc4c141678006 0x6d600186d0832b 0xde20e0c0030cc9 0xc4de41c38006) (w 0x72e00182bc8393 0x2a2000c0030001 0xc36340a98006 0x1ce001807283ab)) (q (w 0x13020f4c00310f5 0x17433140038006 0x81627f86250cd2 0xb5a11ac323131d) (w 0x2a8c0a1424f852e 0x50e3858b4b093e 0x90c1f1817b00ed 0xe644d681430412))) (q (q (w 0x2d2c07c8027182a 0x1c2c08180fb0c6e 0x3e619685c280ef 0x2be207dc62717c5) (w 0x60c50a41038a86 0x5ee3198bce8287 0x169a043c08711e1 0x189c25642438c4a)) (q (w 0x536184814c84c3 0x2d7a0f3c1e70b85 0x151c23f427d8c4e 0xace0d68414854b) (w 0x7ba15ec17715bd 0xc342fb41ef861a 0xb7e31583a085a7 0x2202172c30d198d))))))) (q (q (q (q (q (q (w 0x128c14942e79182 0x13441a880b88527 0xd446e440b98216 0x1a4c1708063030e) (w 0x29f205cc0b90e06 0x2282177c10b09a6 0x118c46940b98172 0x3dc00482090106)) (q (w 0xb84177837309d2 0xe6c05c83990216 0x18dc5a5854700ee 0x24240e140778f82) (w 0x102444b87ef1142 0xd4461680771112 0x192c013851c8107 0x2e61f0854302b6))) (q (q (w 0x1efc3ac80dd10a9 0xc2607e851a85df 0xf842a189b102c2 0xc2458f416186ee) (w 0xddc1f080090a86 0x1341f08a46862f 0x30b4177433f862e 0x9642e48cb10196)) (q (w 0xb0c16482eb0afa 0x6405c830d0656 0x12444ba81530262 0x145c013842b1426) (w 0x150c1bb8161067e 0x2e618b804d07c2 0x18d405c88c30211 0xf842a18317009a)))) (q (q (q (w 0x38c2018aee8173 0x150c1f0830882c3 0xbac004828a85d7 0x1d9a145c3e10a86) (w 0xa2c0ad81531962 0xbac2e7839485d7 0xa2c0ad81530032 0xbae229833482a7)) (q (w 0x174c3df8daf0b65 0x56c1f080530032 0x58450340538516 0x230c098833508a6) (w 0x54c2a1842b0716 0xf8452380b100a6 0xbbe14580b9009a 0x230c09882eb02c1))) (q (q (w 0x14c0a9842b0716 0xf8405c8a470162 0x14e2a1828b009a 0xbbc0298467075d) (w 0x64145804d084e 0x1362a183e10172 0x1342a18d171521 0x150c575804d03e2)) (q (w 0x2e617d800280a7 0x27d414d81c10329 0x2bd4562415385ae 0x58651586e70616) (w 0x65617c8bf30c81 0x39c4a385a9066d 0x99c00c428b8d1a 0x28c00880008537))))) (q (q (q (q (w 0x752000c0410226 0x156c1d680110a46 0x24ec08981110aae 0x2ad402086ab0d06) (w 0x34c0d683b305ae 0x4409f80028147 0x61449285570ab6 0x1a0c348893b0226)) (q (w 0x2a9a0eac0d3035a 0xa8409f85230be6 0x19f434f81c1029e 0x29424580bf0cf6) (w 0x44c08883b10026 0x2a2052c2bb035a 0x5429183ab02a6 0x24942ab855b027e))) (q (q (w 0x1a143458703030a 0xb6415d80a50cfe 0x1cc435586b70c86 0x6b406980a303aa) (w 0xa6c1b540a389ca 0x1a0c34586c10312 0xc3442b81ad0cfe 0x1240088002814b)) (q (w 0x1dc44486e50c76 0x1fbc45585d510f2 0x13940d680a50226 0x6427f8751027e) (w 0xbd41b040118f82 0x1f043a880111696 0x1f040d6810709fe 0xc42008c30d10ae)))) (q (q (q (w 0x1dca03bc2c506b6 0x14a052c87d05f6 0x1f02054c2a307be 0x6a43df87b5141a) (w 0x1754616810f169e 0x18205fc0190b9e 0x544305809904ae 0x152c03e8449051a)) (q (w 0xd6c232873f0f3e 0x30b40dc810f033e 0x2fc00c85cf0baa 0x242c3ea413f835a) (w 0x1f4224815117ce 0x27442b8cdf0a96 0x43c0cf813f1372 0x642e78c2d038a))) (q (q (w 0x1da05fc1ad017e 0x3205fc0bf021e 0x1e041a983571256 0x67c00380bf052a) (w 0xd14625410f8b9e 0x7c42e786d706ae 0x152c00c80070da6 0x43e00c819f021e)) (q (w 0x43c3bf86d30e09 0x67c003854b017e 0x1ea403b410f985a 0x34ea03bc19f021e) (w 0xd5c1a98cc10512 0x20ac00c85d51b1a 0x175a03bc0bf00ee 0xd4c049810f8512)))))) (q (q (q (q (q (w 0x24e0d4819f06ae 0x2f543ad81b10f81 0x49a03bc0770126 0x67c03b8311021e) (w 0xa0c1aa80c68127 0x67c087809306de 0x1d6a049c0770622 0x1e82063c09317aa)) (q (w 0x24c06381bd17aa 0x3942f1407780ee 0x67c00387a9001e 0x17543a781bb17e2) (w 0x1dc05f88530032 0x1ea42f187d4801f 0x2fc40cf89b9149e 0x1f5400389b88127))) (q (q (w 0x71c04980eb01ca 0x214c5f881bb001e 0x3e05f819f00ee 0x7c2ea89eb0f29) (w 0x1f6a049c0e50032 0x11440c040c79b9a 0x51c02c83f7022e 0x67c00c85d50f2a)) (q (w 0x24c063812f00ea 0x2d0202cc853033e 0x26e40df8059025e 0x16600780bf10a6) (w 0x36c2049c5611581 0x14ec11c405980b2 0x31e2a583710192 0x2b9c17889e71791)))) (q (q (q (w 0x225c1e58125094e 0x32410587eb003a 0x9fc507842b0262 0xd46a78463005e) (w 0x34541ce891701d6 0x210402a80c70dae 0x182c68680190b9e 0x1f42a5854f006e)) (q (w 0x2f5427540c7833e 0x2fc4298d55018e 0x66a063c059001e 0x67c0a8840101ca) (w 0x152c5f380bf10a6 0x3c063844900fa 0x394110411780b2 0x4940f88c4a824b))) (q (q (w 0x2f9c08b825f1a1a 0x1f406381510892 0x3c0cf80590a96 0x311a02cc0bf10a6) (w 0x31e0a884491a2a 0x31c5ea80f50f81 0x1042063c059001e 0x16406380f59b9a)) (q (w 0x20bc0d987ae818f 0x49631683fa822f 0x2472093cb511051 0xd44602822d044a) (w 0x14943c3851f144e 0x4be12987bb0f72 0x4fe2cf81f50679 0x36c42cf81f50875))))) (q (q (q (q (w 0x171c23b414f8a8e 0x34bc10480fb0142 0x53c61f813f0596 0x151c2a085490202) (w 0x3ee0698ab48143 0x2862a380a11b61 0x4fe2a3835d0f29 0x19520a7c5471b61)) (q (w 0x1a2c37c855709a2 0xb1c40d80d3030a 0x10ea0a8c58f07ce 0x19841168231096a) (w 0x54c129815082a7 0x90400f8773096e 0x28419285410a8e 0x151c0374151829e))) (q (q (w 0xc940a881371b9a 0x151c6e68b0c82a3 0xc4a0c0c5490a82 0x1c0c58986930896) (w 0x139c0fa85570b76 0x15042a4854709a2 0x90400c8a3f0962 0x53c19285470302)) (q (w 0x3734437415182a2 0x66e2a085470303 0x4fc3ca835f07cd 0x642a085470baa) (w 0x54c0cd81510a4a 0x151c45880a1029e 0x3ee17d80fa8143 0x64a09fc5471161)))) (q (q (q (w 0x175458683031406 0xa6407d414f865a 0x53c6a9881b01f7 0x17543b9887d161a) (w 0x4041378019003e 0xc942a485410a8e 0x2a620a8c32d0142 0x53c6ac8267085a)) (q (w 0x2c3407d881b019a 0x36343b9830f10fa 0x6400f85d5147e 0x2d22066c32d0202) (w 0x24a40fe414f885a 0x54406641539452 0xc942a485410a8e 0x20ca066c13f0142))) (q (q (w 0x24343b941519b9a 0x28443e813f003e 0x151c6e6830d1092 0x34c19480a28327) (w 0x7c3b9830f014a 0x1f6443e81931036 0xc942a38dcd10e6 0x604066813f0142)) (q (w 0x1ba050c5470a82 0x2840c085251b9a 0x151c09f80cd02a2 0xc54698406f8a82) (w 0x32407740a189e2 0x151c0d6882a819b 0x546037801f027e 0x7c0a880bf0ec5)))))))) (q (q (q (q (q (q (q (w 0x1be2a4806f027e 0x181209fc3210ce5 0x24da0a8c2cb0582 0x114085419380de) (w 0x134c267404585c2 0x20e20cdc06f099a 0x2fc6754117822e 0x264117803c838b)) (q (w 0x285c382403d812e 0x7fc2f68094812f 0x26600f89f2812b 0x65a0e3c01f1319) (w 0x26438241ff803e 0x1c1204cc1ff01ca 0x26604c8147028a 0x2640a2c01f1681))) (q (q (w 0x337c66d81bf0f3e 0x2660cf885519ba 0x2a2461d414786b6 0x1dfc1aa8359063e) (w 0x2640de87590372 0x13820dfc1470f3e 0x6fc38280e5117a 0x1d640dc877f1682)) (q (w 0x1e7c5e38099037a 0x6e43bf801f028e 0x30ea04cc1470f3e 0xc34413835502ca) (w 0x27340e8810f028f 0x51e6678146821f 0x22ea0dcc35b0f3d 0x620dec4d9046a)))) (q (q (q (w 0x19c419b82db04d2 0x2bbc346868f128e 0x64c44380e30132 0x20fc14c810f0f7e) (w 0x6e20dfc30d104e 0x43c3df81bf026a 0x347c34641bf907e 0x88609a890503ff)) (q (w 0x156c1d280170155 0x104071881d17d6 0x24ec56b897317fa 0x10614c8b090d56) (w 0x51a055c347037d 0x2a5c0a3c9cd085a 0x64c44380e30132 0x43c3df830d104e))) (q (q (w 0x20fc1ad879f026a 0x43e08787bf068e 0x2ac0c981bd110d 0x185a055c10f09a2) (w 0x4d6216810f9276 0x1824356824f1615 0x6f62ab8d070e06 0x185c206840f135d)) (q (w 0x1a6c0f441bf8b42 0x190c1d680130446 0x1c9c089811f1916 0x25bc34286ad0df2) (w 0x35c0f98a8f0dd2 0x1a4c025411f85f6 0x59c387855e8097 0x35c0c988868447))))) (q (q (q (q (w 0x2ac3bf830d104e 0x156c67f8112844b 0x88e11183ab0762 0x1ccc47e805b0095) (w 0x88c32189cd147e 0x182460c8c3b0436 0x89427282fb0032 0x2ac3bf8b3f1176)) (q (w 0x229c04c830d104e 0x149444a852b0a52 0x12e0dc851f06aa 0xbec025814711cd) (w 0x1dfc59f88bb09ca 0x26418688270156 0x221c1c581f28097 0x82c2c4817b0b0a))) (q (q (w 0x25bc46c82d90c86 0x1be437e862d0d5a 0x12c2ab8a3f0e06 0x89427282fb0032) (w 0x2ac3bf8b3f1176 0x12e04c830d104e 0x268416c87c3110d 0x28fc38186f90d5a)) (q (w 0xbec00c85570e56 0x2cfc45d822509ca 0xc3441380ab0efe 0x51e02582090132) (w 0x251c088816d1451 0x32f435586a70d06 0x5ec1a3883e82f7 0x6e4112804b028e)))) (q (q (q (w 0x2cfc45d82fb09ca 0xc3441380ab0efe 0x3c4381404b8132 0x10b454940ab8ab6) (w 0x1c9c2ad8a090c86 0x1aac4ab893b0d76 0x22dc31c82d1197a 0x12c42a80990bbe)) (q (w 0x86c2af801881e3 0x2f2410f858c828f 0x51c61d834b107e 0xfc40b381650e1e) (w 0x190c4fa855b0756 0x1b044ab88d91276 0x22dc45386bb0d7a 0x12c42a80990bbe))) (q (q (w 0x51c0fe8854828f 0xb6a0a3c04b0132 0x35f41ee417b8532 0x6e60378c5717aa) (w 0x10242588bd507b9 0x1344176821b8a9a 0xf7210fc06f18ae 0x198427085cd1772)) (q (w 0x1dcc0378c5709a2 0x6e45f2821f0a86 0x6e60378c570c3a 0x134462b81770435) (w 0x30645f2421b80de 0x87e3308a7315ee 0x86c111c5950211 0x6e410f86610c9a)))))) (q (q (q (q (q (w 0x896268806f18ae 0xbd2116cd090a19 0x14342a684090962 0x315c0dc821f044a) (w 0x1dca112c4d100de 0x1934112854b1352 0x1bc62b81b90cc2 0x193410f822309a2)) (q (w 0x315c26886610372 0xeec1ee41b980de 0x88e308822c843f 0x8ac51587df0976) (w 0x136c03780b10b86 0x1bc2688c570372 0x1461118050844b 0x1bd418081b70a5d))) (q (q (w 0x6d409482fd0cde 0x335c34583ef0d76 0x39e06a80e7119a 0x1aec103824b06d1) (w 0x2d3c46680e70d16 0x35444d87e5109e 0x373428340e78f76 0xb04536412980de)) (q (w 0xc6c30a80e70ca2 0x39e03788810cc2 0x1a2c35d830d04b9 0x1bc44080d5119a) (w 0x6de3dd8839111e 0x644e985cf043d 0x6e42a58225036e 0x86c0378c5709a2)))) (q (q (q (w 0x21a0dbc1290a86 0x10fc0db8b4f06ae 0x1344330883901ce 0x223c62b805d0a96) (w 0x89444084d509ba 0x1bc09485430436 0x86c02e80510372 0x1bc62b81290a86)) (q (w 0x52c44c40e789a2 0x1b6036884e8253 0x6de03783510b85 0x6dc3cb85251219) (w 0x2204186884b10fe 0x373418341b780de 0x22340db84ff0a86 0xd443d241b780de))) (q (q (w 0x3543498c1d047a 0x5dc19c87c50dd2 0xc3403788a51132 0x34120dcc0e7036e) (w 0x130c30b420788b2 0x87e61688948437 0x86c2168a9d0b72 0xc0c2ef8207112e)) (q (w 0x3012111c0e71aa6 0x16e461e812f1a52 0xd7c519851f0cc2 0x1e1c18687b103ba) (w 0x1f043dc845914ba 0x334c3d880470606 0x6e411180d5061a 0x5dc07381b700de))))) (q (q (q (q (w 0x8c45e185b2825f 0x2a7420d84190892 0x76633081d90b72 0x225c18680e7043e) (w 0x39c18185df040e 0x4bc0dc81b71aa6 0x24c20eec06f0a9a 0x76451942238832)) (q (w 0x1ec402387c10606 0x1bc2a681dd01aa 0x6e407381b7061a 0x3412023c177025e) (w 0x213c22c80d50606 0x11c44781770f76 0x39c0db830d0372 0x21f415987c4808f))) (q (q (w 0x367454e412f90b6 0x1b0c58241b98606 0x77621686170e06 0x150c2a2812f0372) (w 0xc0c2ef80b7061a 0x150c2a2812f00de 0xc3407381b7008e 0x11c2a18d531162)) (q (w 0x23341a88844808f 0x1ba44ae86930f4a 0x5dc19c87c501ae 0x2c40738899105a) (w 0x166a0dbc06f008e 0x32f410d8957085a 0x5bc4b7859a8373 0x8244ff838b0836)))) (q (q (q (w 0x225c0dc883703b2 0x2c43308207103e 0x20042ef836300de 0x6e603783c301ce) (w 0x25ac0a083471029 0xbec50087ad103e 0x1f3c05142078162 0x140c0a085670232)) (q (w 0x1b9460e896b0996 0xfc4020411988b2 0x1aac49d82930c2e 0x224440f8837197a) (w 0x52a020c1190fc2 0x1eb43dc87af1006 0x307405140418082 0x21343e9881710a2))) (q (q (w 0x10419683470f62 0x15341e181b9040e 0x1bc02380b101ce 0x2a020c177036e) (w 0x268441c86bb06ce 0x1cb41e182fb0282 0x1eec452882112d6 0x39c020888f02ee)) (q (w 0x10603780470162 0x20b43e281bf10f9 0x6de17d8a628233 0x1042a185450232) (w 0x39c03780470162 0x20540df88328373 0x185c0018556840f 0x4f4341893b002e))))))) (q (q (q (q (q (q (w 0x21cc3ec86ab150a 0x220c65e829901f6 0xf0c1038a87037e 0x1042a185450232) (w 0x39c03780470162 0x4d436040038372 0x3ee2dc81fd153a 0x2dc40d854309c2)) (q (w 0x151408c85df0566 0x11c05880410a86 0x2de0dc80e700de 0x2f340df83471091) (w 0x2c40738003016e 0x1042a1806f008e 0x103408786aa8007 0x3102023c883197a))) (q (q (w 0x1042a285430006 0xe02085431162 0x324c374800b0631 0x2de0e280188083) (w 0xdc17d80410a86 0x2d3c0d580d5061a 0x2fc0bb87bb114a 0x39c0378003003a)) (q (w 0x1a7c14f83328007 0xbf42ab81e908b6 0x1aec37c83a50952 0x158c54b894712d2) (w 0x504346868f0d16 0x22cc1688845047a 0x226406a830d10b6 0xca43d283510f8a)))) (q (q (q (w 0x1bc44687c501aa 0x373443e40419132 0x106020854b021f 0x354008822300d1) (w 0x86a09acc650ac2 0xc0c20b88cd029e 0x105c41f80d5029f 0x1bc2e180e7185a)) (q (w 0x1f0406a80108357 0x1bc2e181350356 0x4618180e70bbe 0x86c2168069043d) (w 0x1bc2e18011112e 0x4618180e70bbe 0xc0c2dc81dd1539 0x1040088d5280d3))) (q (q (w 0x46001810101ce 0x4d630484531541 0x149409b872b154e 0x21fc3db8303199a) (w 0x295a0d5c30d1096 0x1ba43998bf5026a 0x28ca09ac303181e 0x6ac09a86a100d2)) (q (w 0x1040088d5300de 0x362008c0e70006 0x152c6d880418ac2 0xc008854b09c2) (w 0x158452082cc8023 0x154c15782d10cc2 0x22320d5c06f0b86 0x6ac1f9412f825e))))) (q (q (q (q (w 0x341a0d5c54300de 0x1b7c22f84810906 0x2fd4255801701d2 0x6244b7813d0276) (w 0x10b45a4859b14f6 0x1f6441988790436 0x6ac06a82b3026a 0x2ba409783030bbe)) (q (w 0x13fc2a185451aa6 0xc073806f0022 0x28e44e14011861a 0x25b4347838b11b2) (w 0x3a606a8141119a 0x1bc440812f831a 0xc3442788a50606 0x39c41c89d3111e))) (q (q (w 0x34020c6c0110006 0x4d43dd854b0ac2 0x2204001818d06c2 0x4442788a500de) (w 0x5cc4504135861a 0x150c10088710b9a 0x460018011026a 0x98a05bc54b016d)) (q (w 0x27fa008c011061a 0x82c43441358ac2 0x50455c89650716 0x152c0208d36831b) (w 0x22640c681ab8f8a 0x20b442280d70182 0x1bc058800301ce 0x28a0c6c0111002)))) (q (q (q (w 0x5e43d780a382d6 0x5ae40a87cf1076 0x5e63e087510169 0xd8c03780b100d2) (w 0x77603488968373 0x6342ef80030372 0x2004073806f0162 0xe2c08f41b98022)) (q (w 0x1040d0411f99c6 0x3634455811e8343 0x19840d080fb0be2 0x3ee2ef806f0162) (w 0x2c407d80411171 0x3ee07385df00de 0xc0dc854b0302 0x47e0c680111002))) (q (q (w 0xd8c0b5814f02f1 0x39c058818d0bbe 0x1bc1e180031002 0x2e4486414f8022) (w 0x2d3435e801b0d02 0x25bc09e8ce105b2 0x2d242cd8aef12ae 0x20dc5d2821b085a)) (q (w 0x1f8444887b9103e 0x2c407383c3029e 0x634008880100de 0x114c58e414f823e) (w 0x5e62ab81bd0df2 0x47e08f84e3029d 0x2264194835b0f49 0x20b442d80d70356)))))) (q (q (q (q (q (w 0x16320a7c06f0162 0x59c0e5870f0bb6 0x12a42ab84550a46 0x23644b486f9074a) (w 0x1a3c3458563152e 0x20543d688cd0282 0xbec1828823103e 0x205407487ac831b)) (q (w 0x15a2074c18d103e 0x50434780c511b2 0x3160b58417119a 0x5ae05880e9031a) (w 0xb642ab80130171 0x1a1435686f90226 0x2eec374896f027a 0x4d2009cb4d1572))) (q (q (w 0x4d61c580b98cc2 0x22443dc88370026 0x634074816b0fc2 0x1bc05880e70786) (w 0x5ae00881b681d3 0x295c15f83ad03f1 0x44408985570ad2 0x25bc34286f90e4e)) (q (w 0x35c5a68a8f0dd2 0x2c406b8113826a 0x5ac0d0818100de 0x39c0a780e90a96) (w 0x3a608f80110006 0x2c40c680c5140d 0xf0c060821f00de 0x1bc008800301ce)))) (q (q (q (w 0x31607484e301d2 0x13f416c82650031 0x1f140ea86c10d56 0x226445987f5105a) (w 0x1a441440e99002 0x1a62ef806f0162 0x77403781130161 0xf0c07485df00d2)) (q (w 0x1bc058800301ce 0x3ea034c0111002 0x1a42a5810f1002 0x152c0c080110006) (w 0x44503806980d2 0x2d605a86a081d3 0x2a745778daf0031 0x10b428080b51692))) (q (q (w 0x177c1b180ab1a0a 0x2c40bc806f0162 0x304074821f00de 0x1bc00180e70786) (w 0x138c03480111002 0xd1c426406980d2 0x2d61a3885a8157 0x1a406280111799)) (q (w 0x5c405187b081d3 0x28e17d87d310a2 0x3a406b82fb0225 0x2c400180e7016a) (w 0x1a4062806f0022 0x33d42a580a281d3 0x3a45e680b5068e 0x31419680110006))))) (q (q (q (q (w 0x31403480ab00d2 0x223c097883880d3 0x208417d806f0162 0x27c00c40a393a6) (w 0x4043dd806f0162 0x22c42a5800b1042 0x229441082fb0146 0x4400180e700d2)) (q (w 0xacc04888168017 0x2ba403780b11036 0x4d2034c5430a8a 0x5b42ab409185f6) (w 0x1a1437c81110002 0x4c374896f0d26 0xbec5a68ab9135e 0x404884e08003))) (q (q (w 0x6fc27f88730fb2 0x1a42a1811915d2 0x2c400585450786 0x39c001806f0022) (w 0x600585431162 0xa5c3a1400b817e 0x17c35680ef05ae 0x106c0f9803d0dd2)) (q (w 0xe2c1ce83930842 0x21c0d485610172 0x35c0cf86610202 0xdc00588a505f6) (w 0x1bc00880b10002 0x405b80e70006 0x461ad80868007 0x40018545169e)))) (q (q (q (w 0x1db2000c00b13a6 0x1a4c466800386a2 0x1bc3ba814b0dd2 0x407383290ec2) (w 0x176c49687808017 0x115429181cb0b12 0xe9421684a90aae 0x2a5c46c89690df2)) (q (w 0x504347868b12da 0x2c0018013919a 0x1d8403787750f0a 0x407387770652) (w 0xd7c4e787108007 0x297455387610a3e 0x1164073876d0282 0x2e03780010eea))) (q (q (w 0xba4005834f074d 0x1d8c067866105e2 0x2e03783c30002 0x1d84473853b1a65) (w 0x2a7452e842d0706 0x1e040ec85b90eda 0x39c22c800b0bbe 0x43b787750f0a)) (q (w 0x9c400c400b80de 0x1d943bd86611ac2 0xa5201ec2af0eda 0xf40e0803f042e) (w 0xbfc14082e90562 0x1e143b2866105e2 0x38406d83c3019e 0x1bc00087750ec6))))))))) (q (q (q (q (q (q (q (q (w 0x10b4261855a807b 0x177c3c085b9153a 0x1e14073800b007a 0x153400180010ede) (w 0x1dbc03787790492 0xe00087770ec6 0x4005c5431055 0x624207855a807b)) (q (w 0x12a201fcd3d0b42 0x23643388969032a 0xe01e800280bf 0x15142e680410f01) (w 0xc0bb854b0ee6 0x10b45cf40038002 0x7fc009403d8d82 0x1d8c1e189110282))) (q (q (w 0x1dcc2a1854b0eee 0x1e143ba80e71b9a 0x1db43bc830d0ed6 0x40378003068e) (w 0x1dcc2a580108027 0x400180131b9a 0x41a000c0010ed2 0x155c44788390282)) (q (w 0x36641788b290e06 0x198430884bb0a3e 0xe00080e700de 0x95439c86130705) (w 0x2b45938ac48023 0x4e606806f00a2 0x185456682a71645 0x1bc33082df07b2)))) (q (q (q (w 0x14660d80ee8083 0xedc21d8cb3089d 0x4037866104aa 0x1bc330816080d3) (w 0x15845d781f68123 0x27e03786610b2e 0x377c20f80950e91 0x9142db80dd00c2)) (q (w 0x10c40a186a30032 0xd74174857703b6 0x366461e82c31912 0xcbc30e8ba106fa) (w 0x15340f1866107b2 0x186000818300de 0x11dc006810514a5 0x18204ac06f0cc2))) (q (q (w 0xc2c6a985c301aa 0x1bc2a681e3012a 0x1722030c0010306 0x2e846cc837d0b1e) (w 0x1bc330861d0c3e 0x25403080010616 0x60c037854d03c6 0x18600080a10002)) (q (w 0x20dc4208d190c75 0x28e6be8d6c812b 0x28c4e380951071 0x407380190b9e) (w 0x18403785c301aa 0x6400189f080c3 0x24421f85c301aa 0x402e806f0cc2))))) (q (q (q (q (w 0xbdc1b3406180c2 0x1ba440a882f0d86 0x25606a814b138e 0x207c41b82f70349) (w 0x25606a8095109a 0x54414e8453156d 0x209c42a873905ee 0xcc00c8c2d139a)) (q (w 0x25430a80d50cc2 0x407385c300c2 0x28e0c1806f0a9a 0xa5c3fc82f705ad) (w 0x114c0a886050ca2 0x198433889690952 0x2ae000861501ce 0x2152056cbd51081))) (q (q (w 0x50405785cb0006 0x1bc0008ba51782 0x1a941eb811a8007 0xc2b0811d04e6) (w 0x198421f8011015a 0x1534000805d064e 0x28c06a818300de 0x1bc2e18061012a)) (q (w 0x4141df400381ce 0x1bc1a580a1001a 0x20f2030c00103c6 0x10642bf82091aba) (w 0x9542c780958836 0x18400c85cf0106 0x1bc2a680e70cc2 0x18600180010306)))) (q (q (q (w 0x4330858f0685 0x12417b829c8107 0x2c46b6882910ae 0x20c051c5cf00de) (w 0x60c037854d0032 0x15a057c0e700c2 0x18ec024842d125a 0x98402d89a7021a)) (q (w 0x64051858f015e 0xdb4058800101ce 0x60c037854d00c2 0x39c6be80a28093) (w 0x153402480190002 0x126030818300de 0xb242468ab30c9d 0x198430a8abf15ee))) (q (q (w 0x1e7a030c06f0002 0x79c4e98895010a 0xbd42b0843f063a 0x39c33083610122) (w 0x64616806f00ba 0x8146b640858002 0x18421f83270022 0x198400c85cf010a)) (q (w 0x4024805d0006 0xe0c1806f0a9a 0x150c00c80831b19 0x6bc3a740498006) (w 0x163c034842f05e2 0x373c3a740618002 0x84c40d82f7035e 0x124030c06104c2)))))) (q (q (q (q (q (w 0x26e42ea8a3f1b1a 0x1bc2e180d50032 0x12600185430002 0x363443680d500c1) (w 0x644dc85d5147e 0x403780490696 0x2b7a001c0030a86 0x129c121860700a2)) (q (w 0x158412883db0a26 0x1262a18661013e 0x62028c1771881 0x20e101806185e6) (w 0x1f04129838d08e9 0x6461685cf0f7e 0x28460284090002 0x1c82042c1770002))) (q (q (w 0x2143d682f71676 0xec3dd84590106 0x5dc3db87b100a2 0xee001800100de) (w 0x170c02082af0025 0x402e806f0162 0x155c17884c28027 0x184425d851f1b32)) (q (w 0x4073806f0cc2 0x1466a98dcd10e2 0x1bc33084891b61 0x17c2041c05d0082) (w 0x17402080831afa 0x1060008ae90a8a 0x13dc1b5826f1391 0x544055848d0d7a)))) (q (q (q (w 0x12f432780d705ee 0x2dfc67a88770e8a 0x1bc33086150066 0x2ba42a2805d0026) (w 0xc01d80410002 0x20e15e88768027 0x4c1f3832700d2 0x2ba42a2805d0082)) (q (w 0x4e01d80030002 0x9bc62c82770f81 0xbc438186c306d6 0x12ec28f8d990aae) (w 0x39c03786610c22 0x2020c7bb0002 0xec02086a10c8a 0xc009854b0f62))) (q (q (w 0xd6c218400384c6 0x52c3748693068e 0x1bc18680b101ce 0x1bc18683c300c2) (w 0xc846d083590002 0x91a009c0030002 0xee000830d0642 0x20a009c0130006)) (q (w 0x4009854b0642 0xa009c003061a 0x5f4000404186aa 0x4e00180130a86) (w 0x6a41ab81d719f5 0xc00088af010e 0x1860bb80138026 0x10421f83590005))))) (q (q (q (q (w 0x402e806f0cc2 0xe009854500c2 0x4e00086610685 0x70c292835d0ec1) (w 0x4c2c787810b96 0x1dd420487650002 0x39c001877700de 0x1cf43f48ab68027)) (q (w 0x39c050805b0786 0x1d8c03787750002 0x952020c00302ee 0x163c0208be5012a) (w 0x19cc00180010cc2 0x1ddc2a684590026 0x1bc3ba88530ef2 0xf0a009c00302ee))) (q (q (w 0x403780cf058e 0x2e001800a8083 0xb7430240138026 0x161430987f1091a) (w 0x954193841b0706 0xc3308be50022 0x1092008c0010b1e 0xe0c03183eb0726)) (q (w 0x123455b800909ee 0xdf40a88453158a 0xcc57e80410e72 0x1d8c08080110c2a) (w 0x1bc3ba80e70cc2 0x4c02e800310a6 0x222a008c0010b1e 0x400980338066)))) (q (q (q (w 0xc9a020c0030ee6 0x104126806900a2 0xc42980110a96 0x19cc000801300ba) (w 0xcc00040118006 0xce2a180030ee6 0x42e880490efd 0x4401985430ee6)) (q (w 0x1db2008c0030026 0x4e3ba89c7068e 0xf0c009800b0eed 0x1d8c00088af061a) (w 0x39c3bc801102ee 0x42000c00300de 0x1a72000c0010076 0x223a001c20f01be))) (q (q (w 0x22c039400b91be 0x4ec09e836b0086 0x2ad435e86fd002e 0x2f84209805f103a) (w 0x38c01f87d910fa 0x10a008c2990162 0x7f2009c5a102be 0x17c09440338d7a)) (q (w 0x25a44a1803b92d2 0x22cc0f48b2c807f 0x135c07184590282 0x3e44bd8b8309b2) (w 0x2264019884c8083 0x3e407189c7007e 0x12661e8c048067 0x162432188ed1791))))))) (q (q (q (q (q (q (w 0x600f800080a3 0x271a00fc0e302f5 0x15a4459405d81c6 0xda45258c8e80c3) (w 0x326a034c35d06be 0x2cf2037c35f144e 0x7f440d40838002 0x3f2042c84910fa)) (q (w 0x42c11d8b6d0712 0x17d41378406810f 0x286c03786091a52 0x2e6c0e1851f14f2) (w 0x168c3e7882f1072 0x170c22c855d0b72 0x5046ef891a8117 0x2460a0801916f6))) (q (q (w 0x40318cab00ad 0x25a46db842280af 0x2a6434783cb085a 0x11640a0891b1712) (w 0x433140958002 0x25cc0c985c2813f 0x2c3440d8be10532 0x2866e681831066)) (q (w 0x38c35e8b9b0075 0x20bc422881503fa 0x136401940a38b86 0x24440b884f10b6) (w 0x21c2e180a3010e 0x1db2048c0830142 0x1f5c069844101ee 0xe6415284d113fe)))) (q (q (q (w 0x205442286330216 0x1624518836a8147 0xae426586bd085a 0x211441c8b9b00be) (w 0x170c22c85c301c6 0x20bc40a871b0146 0x24410480830142 0x2f442c983cc80bf)) (q (w 0xa2a051c2090c66 0x22ec489829901c6 0x504452885b105a 0xbe46a040ab88b2) (w 0x2be4bd84d90532 0x2d60008c7d0851 0x19436181c104f5 0x112402187470e06))) (q (q (w 0x25403180b5085a 0x208c3e580db01c2 0x2bc02e89c71042 0x19622c81410306) (w 0x213c04ac4d900b9 0x170c0558065102e 0x284048805f0146 0x4392405f8106)) (q (w 0x402f872480cb 0xcc5c185c280bf 0x20dc6e6886f010e 0xce02f8083103e) (w 0x2f44268820b00a1 0x7f2028c10b1642 0x170c58489570d76 0x21bc019820900a2))))) (q (q (q (q (w 0x213444c82f91b9a 0x20dc041881f0532 0xce000872500be 0x31ba02fc1830821) (w 0x301a037c5b900de 0x24602d835d06be 0xe46628c3d13a5 0x60c5f8808f00b6)) (q (w 0xcc0d98dcd00be 0x2fc402f80cb0122 0xce0c18dcd0066 0x344c0a081531051) (w 0x206a02fc5cd0066 0x50402f887d02a6 0x349401980830dc2 0x42c5cd405f8066))) (q (q (w 0x18c54c408f89a2 0x136408585c28123 0xab400c40a189a2 0x17e041805f0066) (w 0x17452f8d470081 0xa6445285c308b2 0x2f5402f4041905a 0x6cc0198ce680bf)) (q (w 0x1344048405f80be 0x3552048c10b008a 0xce032803300be 0x1f8c1dc80cd046d) (w 0x17e25385610c5a 0x45429c8b2b0c45 0x25343ca40a38b72 0x1bcc2ea851f10e2)))) (q (q (q (w 0x454051842d1656 0x16e4508826f0032 0x19da051c0330f8e 0x42461e83851a52) (w 0x20542dc80791aca 0x1e605180830066 0x4c4087815314c5 0x3bc50d84910a32)) (q (w 0x1f1c2dc8d650212 0x20c05180790002 0x1e60328db10066 0x2a2051c0010bdd) (w 0x14a055c4670212 0x28c05540af8212 0x1e401980a387be 0x2d62e782ac8157))) (q (q (w 0x20c05580b78032 0x137c54b407980f2 0x1364071872f0262 0x1d7440b81930b86) (w 0x213c42d8033136e 0x2ae00080791092 0x644264846f0fa9 0x431980f701e6)) (q (w 0x136407180128173 0x205c03680b90b86 0xf6c1f289b70eba 0x216c01981830156) (w 0xaa403c8849109e 0x242009c0791092 0x13b4222842d0262 0xf7c0858399129e)))))) (q (q (q (q (q (w 0x2a5c56e8ab88123 0x1364071872f0262 0x205c03680910b86 0x213c42d81830106) (w 0xcc00983df00f2 0x60c07a40138002 0x111c21140798026 0x8ca055c0010726)) (q (w 0x14c5098027006a 0xf7c055821111ea 0x64c0cf803300f2 0x4c5f880cb169e) (w 0x17a013c0010306 0x1e62b082171556 0x199c10a812505a9 0x2aac253805f056a))) (q (q (w 0x18b403c80930ac2 0x1f9c01a817300bf 0xcc6688c2f07da 0x2fc40658b4f033e) (w 0x9c00981b30306 0x63c60340798002 0x14e45f88c3d06be 0x4c03c81830196)) (q (w 0x311c01a805f0066 0xcc29c8c2f07da 0x2fc45a780cb033e 0x1e4009884f0306) (w 0x42009c001004e 0x1d146808a3f0932 0x422013c1830b86 0x82420280271726)))) (q (q (q (w 0x21dc04180330026 0xcc0c18cd10026 0x1f1c0fd8a82804f 0xd61048b930002) (w 0x60c2e184d90021 0x28fc0418745006a 0x21dc0d18d01080a 0xf1c01380130066)) (q (w 0x4c67a80130306 0x1fe417c80508023 0x4c06040278216 0xd600980d08067) (w 0xcc04182f9140d 0x38c07840518026 0x30b444f882709b2 0xd401385c300a2))) (q (q (w 0x82400880330106 0x38c11040118026 0x4400987dc8067 0x2a2008c0010e4a) (w 0x322c021851f085a 0x614098872e806b 0x45cc40518002 0x1e60e481b480bf)) (q (w 0xb6c10e81e50005 0xe14c8cbd0276 0x281a028c8eb00a1 0x114c1c74093861a) (w 0xfe465186d50746 0x38409881c90f1a 0x25bc0c481870cae 0xd438186f90d26))))) (q (q (q (q (w 0x170c204809307be 0xc344bd882d0f96 0x2ec19a40a98002 0x40c1ce817502c6) (w 0x24c1ef8a0f093a 0x60c18680a900c6 0x1882049c001009a 0xe9400d83f102ce)) (q (w 0x12ac2ad855708ae 0x12a00dcab700c2 0x114c6514061985a 0x157419b85fb0262) (w 0x2a600c825904d2 0x1c64338801f00c2 0x300c346868f128e 0x2ae04982990b86))) (q (q (w 0x4c4029851f16d5 0x1eac24e839d085a 0x18c03083df141e 0x170c04980e30156) (w 0x186186882080a7 0x7a049c05313a5 0x251c38c86710152 0xa64601868d0d1e)) (q (w 0x40c1ce80ae8153 0xf7c0548063141e 0x170c02980610126 0x186025889e80a7) (w 0x142029c05300c9 0x20e41ef803509b2 0xc3440a80e301a2 0x24dc02988450b86)))) (q (q (q (w 0x1e419b40518002 0x9a410683a507e2 0x7c255855b1916 0x251c33889690df2) (w 0x1a34347868b08ae 0xa640718c03156e 0x2b5c1ff405389b2 0xb6c10886ab0d22)) (q (w 0x1ac136828d089a 0xa6426c879500a6 0x206c43e803301c6 0x17546c688730fb2) (w 0xce0008183061a 0x1be400f821d0035 0x1a2c46c867112d2 0x38c6018a850d1e))) (q (q (w 0x24ec534401b8532 0x4f400180730d56 0x2b6416d40038276 0x6200ac015002e) (w 0x5e2e180510066 0x1684071815f0ab5 0x5c41988151736 0x22c42e18051061a)) (q (w 0x4032893700a2 0x116452e8bec802f 0xc34019c97b103e 0x225c04a88be80a3) (w 0x5fc0018aee80e7 0x17403180150fc2 0xa6407184090036 0x136402040038002)))))))) (q (q (q (q (w 0x172c2e780031706 0xc342e1805100e6 0x2b40008017126e 0x2052001c0010e4a) (w 0x562e1830d0066 0x2b5c214838b02dd 0xb6c3a986ab0892 0x14c031826d00ce)) (q (w 0x1743f088911132 0x414c80e30306 0x24ac6798c9a8037 0x116466b816518de) (w 0x30b4025801b1706 0x54071830d0032 0x6e2e180170006 0x333c33b8c3d01a1))) (q (q (w 0x147c37c855b085a 0x52c372816512de 0x38c00d8837011e 0xc00b85c3002a) (w 0xe00087250326 0x28fc49583a901b1 0xc00c80171b1a 0x5613583368007)) (q (w 0x642e780031141 0x5c48389d2802f 0xe0008b990006 0x1b5c03b807b1985) (w 0x1342e780b31142 0x5e4e680190006 0x2e340a58d1f0dc5 0x21043a888970037)))) (q (q (q (w 0xdc07180170b9e 0xc0c9801d061a 0x77c09640338032 0xa401080250452) (w 0x431385870432 0x299c13689628043 0x1ab400f402981c6 0xf2431e871f04da)) (q (w 0xa41c580210aba 0x11640d6813f0646 0x1d4444b88a1072a 0x60c2e78841024e) (w 0xdc0c9801d033e 0xcc00c830d0006 0x5e00c8d8d002e 0x86616809913a5))) (q (q (w 0xa600b80030146 0x1f6c24683570789 0x64c0cf80bd0a32 0xce00080c9185e) (w 0x1a444a380150315 0x252200ac6ab0d4e 0x5400f826904da 0x3bc0198131002b)) (q (w 0x1e5422682110112 0x1dcc03b81a7051a 0x38c01481c510e2 0xdc14c8193003a) (w 0x8400c85d5061a 0x7e0008003002e 0x14c141070d 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,106115354591263),(3,932333094467510411),(5,981886979790856219),(6,98967590600851),(7,9664471073),(8,136352328269855),(9,1117021913090572319),(10,2332692523820462961291476695466006),(11,1080970025924190239),(12,46),(13,337599989166164918475628481448699945500694),(14,14362001441),(15,8080543201275165499423),(16,1916961),(19,559613885157567938748651937851),(20,65893578368900794929111067),(22,1121523865732169905),(26,871580820129416288927610495008),(27,12214255649),(28,132505983500321),(29,8539508527287539113596986302324758),(30,1445770385861312544),(31,69955653855569445169670854628402978838),(33,12987052816778589241376),(34,118211392774286),(35,156546007458148055864755836975851614969878),(36,72846451592382538562387998),(38,14698537099),(39,8191178615430451511443),(42,131952066846832),(43,8892384599653549858831),(44,1058451476219437089),(45,132505044066449),(47,249),(48,15705055338),(50,114),(52,792356587435848558704423608352),(53,927828394320977935),(54,74962071650612846938751040),(55,8892389110399198625949),(65,183),(66,96723216082077982483136544),(67,1085496717242654835),(69,22655962938328564344403412572800360883194104856608),(72,581898015085784911087025782815),(75,72846119325794934757310570),(77,932333094467453073),(78,105563586494497),(79,246),(80,932347385568043097),(81,132506923524303),(82,9150512885651294593079),(83,963884132261617799),(86,16107651130),(88,14362787926),(90,614090802672497231485666066463),(91,74962256185607572202717215),(99,8670969619323680464929),(101,105563720744993),(123,119311441690777),(129,1058466322848489614),(133,14497276111),(138,1085496716772769936),(139,864793393640194081),(144,8670811987840037118067),(145,12550733920),(153,240186664156269352916145717279),(161,981886983817388059),(162,87421443252359),(163,4746383463504526401794694638403639),(166,7084391982655930638369),(178,16174653495),(180,927847086823956513),(201,215),(205,609132393718567844382959091827),(210,34759015656393339046199318),(221,105563586428961),(225,19109802615014329022975860717952188448),(227,842261101920067731),(245,614092617278828933957412864138),(246,94018043199622),(247,74962477438437426713411718),(248,124804368777350),(250,136903762043084),(254,1441218405574565920),(260,15705333875),(300,1058470171944542394),(301,160949132097927575430135726094),(314,136903761952921),(316,1080969473349263407),(318,1121528814205943990),(322,7933032297433958400139),(323,8892389116996738302124),(328,9076766471994505019527),(341,8043645193034236928064),(347,1085496716705530001),(354,105563317993505),(359,1121528814138679501),(361,871584445947149029077422383121),(369,932347937941610635),(370,9150409306712719835270),(371,846816881224260179240432631863),(390,1581239),(410,999919527894008008),(416,284755831075917288663650066470),(442,136905641001160),(448,581898014606079509675604263046),(449,132505379938511),(468,15235293352),(471,131953609588783),(484,111829881506892948957519927),(520,927847086958428193),(538,131955220938833),(539,1058466322848080019),(540,7084207329024163233825),(558,4868238865723254535751849076211744),(570,1121528814138654798),(572,74357129242571347149774963),(573,101716369694887),(578,113643491624268673533354039),(587,9187564033877646639256),(599,968387730009669777),(600,136905372663886),(610,9113587888804125139090),(644,936862535235395729),(688,15772442738),(704,136904768766118),(722,1058460275534192779),(735,129206509478058),(737,14362820694),(768,39881261889498400266438196853694193696),(780,16107421726),(790,2023538),(797,284755528844462396549617623062),(802,1121528809910419486),(812,29319845736435871566266394),(828,3481873),(837,3383583),(855,3383611),(856,9150512902143969075257),(859,13872496542762679066649),(865,3547457),(873,999886538988003475),(875,1080944184179867760),(880,131955221282874),(885,3383643),(888,3514715),(907,3383667),(914,1818738),(922,86441553801710807428620317),(925,6899901992032109551670),(1006,15705047104),(1014,16510574799),(1020,14564114486),(1021,16107618358),(1116,8855256894083166822423),(1118,932351236409311377),(1125,1117024659184681049),(1128,770202407363797126),(1129,8670969628123868012742),(1132,3449209),(1155,132506923311290),(1156,8855419025868775497821),(1162,1058459175083261999),(1163,9113623905506985975943),(1168,11437526296992653131814),(1179,1818839),(1181,3514721),(1182,2892097),(1195,3383607),(1199,1445686270402805782),(1207,3383639),(1213,1117010367546597430),(1215,1116998272918749241),(1218,131955221053470),(1221,932332544376094855),(1232,1022573837773095336522956595222),(1233,12765664863547799822362),(1243,113262583087151),(1248,16106913839),(1253,72543740508641409404895374),(1254,1966314),(1256,15704260655),(1260,999913480378237063),(1263,3039553),(1266,864792845160382608),(1275,932333094467453063),(1276,9150639008432972570679),(1278,837770146676269171),(1283,15704965174),(1287,1058466322848465038),(1291,132506923581610),(1293,134156593750236),(1294,9150449851754554531870),(1309,124255954870343),(1311,15705161775),(1313,932336942758183047),(1315,118211393175694),(1322,8191286724913869873287),(1329,13825916982),(1371,26599578134303431016497166),(1374,132506923434153),(1384,1121528813534494888),(1392,128106058031264),(1395,12765664862997775466522),(1414,8043708259925788049435),(1418,1585381974309797920),(1419,6899902032168378056819),(1421,1085462078800461854),(1423,67103463626397585247453299),(1424,124259244040358),(1430,27808651527870649867649046),(1442,932345738918355079),(1449,136905372663977),(1451,1761439),(1454,16107815008),(1458,842273747645841542),(1470,1117012562409136157),(1478,1117024663345430617),(1483,13023919280029776404550),(1484,2040030),(1486,7711671320714378879023),(1493,1017931727178743942),(1498,104581233684353502224728123),(1502,9076640358011872919699),(1513,8191286701821508403345),(1514,113),(1518,963870386017198219),(1523,114363102126215),(1524,1117025214511390934),(1528,105563720646689),(1536,8191196629278802469009),(1537,10551929453568162258958),(1539,864790096045736000),(1540,8191196629278802469006),(1552,716157561896435770),(1558,107),(1566,132506923532469),(1568,13825720350),(1578,131951998918686),(1579,136353804386393),(1584,1116998266677551168),(1589,1540347076943732806),(1591,132506923581626),(1597,8191178615430451536019),(1600,8855279415932480438384),(1602,8191178615430451511449),(1607,1116991675178483832),(1613,124806650757288),(1652,36573585126071831024295968),(1684,132506923172009),(1691,136355549659256),(1706,16107700288),(1713,128653464035358),(1722,128655074705455),(1734,16107814959),(1738,96723215973965195295186976),(1752,1966286),(1760,72846451529336542094041166),(1785,113261911916591),(1789,596758430023418982762189094944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2524911 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x64c00e80e30029 0x5618680370532 0x16c00a80290285 0x7c00180170032) (w 0x3c00580148053 0x2e00f80190006 0x2c0148b0d0029 0x60c00c85d5003e)) (q (w 0xadc419400b8006 0x6414680210baa 0x2c41c81b10e92 0x439280170006) (w 0x2e61680608007 0x65a00ac00117a5 0x5e0008157086e 0x27dc04084c5141d))) (q (q (w 0x96400b81f1122e 0x5e026830d0fda 0x31bc1438ae10751 0xa60018618803f) (w 0x2a019c00b0146 0xce0198041802e 0x225c22c835b08b9 0x642e788a1171a)) (q (w 0x449b8b990b86 0x198c019862d0097 0x59400f40338002 0x1eb200fc00b0066) (w 0xc3400f80030082 0x40258724803f 0x7e005801f120e 0x36c2019c0031309)))) (q (q (q (w 0xf9458f401f803e 0x26000800902b6 0x7e0058907003d 0x15e402a8a550dad) (w 0x198c00c82590b9e 0xa400083df009a 0x18045ab85c28083 0x7441868bd51196)) (q (w 0x45cc801f039a 0x146268810a8097 0x273401480410095 0x1ada019c0330053) (w 0x1dcc05280d71342 0x22e417d80468083 0x236402085cd0f02 0x34dc2ad86f90dfa))) (q (q (w 0x2e6449b85c318ae 0x10d40e8830d0dc2 0xa400f803303a6 0x1940148b5d0002) (w 0x10aa005c00b120e 0x40ce40298002 0x10600081968067 0x272a023c0010331)) (q (w 0x4027404b8002 0x14e00088d2809f 0x276202ec0010669 0x460440618002) (w 0x1de0008c7a80e7 0x321203cc00108f1 0x4600407b8002 0x23e00086d28113))))) (q (q (q (q (w 0x31a049c001163d 0x14462b40018002 0x760c9801c80a3 0xc00c890718a9) (w 0x16541ba8650812b 0x2c04a80208133 0x25400b8914812b 0x5e00c800b033e)) (q (w 0x22f409880cf0035 0x2104450800f002a 0x64c0cf8d8d112e 0x19400b800b003a) (w 0x241c00c85cf012a 0x2e005802100be 0x3e2ae83c90ac1 0xc3400c80a3075d))) (q (q (w 0x209c00c8df30016 0x2c200ac00b061a 0x1bac03281931346 0x27c18682d30df2) (w 0x5440f85250272 0x7343c68821102a 0x7443b581d30e8e 0xc3d68037003e)) (q (w 0xe616830d0016 0x1741c5896f18d5 0xd40818a0f0df2 0x2e04084d907be) (w 0x5626c8dfb0085 0x5e2dc81fd127a 0x5c00dc1930161 0x59401c8048802f)))) (q (q (q (w 0x5e1688016803f 0x355201ac059109d 0x1fc0f540398006 0x24ec2ad804b085a) (w 0x1b04050810b0732 0xc13c836b1b1a 0x12631988a100aa 0x6946c680cf095d)) (q (w 0xc0098c550092 0xe405685cf05f2 0x82c51d40498032 0x2484252800f090a) (w 0x255c4b7871711b2 0x11640fe86bb0d7a 0x2c6c6404b8532 0x12c44b80090dae))) (q (q (w 0x228402480b1171a 0x315416885cf00aa 0x2b400180130032 0x173c45f40098072) (w 0x2600c80090017 0x6462a80591381 0x2600480030026 0x301a01cc3df0125)) (q (w 0x2c540b28abd187a 0x70c38e851f1276 0x1574051884d0792 0x1f4c41785a318de) (w 0x21c05880a10006 0xb4442785d5136e 0xc42d80090032 0x28c04588368093)))))) (q (q (q (q (q (w 0x20cc0018c6f010e 0x248413483308097 0x7f435d89570d5e 0x1a45da405d8532) (w 0x1c7c38e86c30de2 0x2c444c84590792 0x17443e80870146 0x12c0248c6f0aba)) (q (w 0xb4400c80090baa 0x12e22485088093 0xc08b80591071 0xd601a87b080bb) (w 0x2fc4208805b003d 0xd041328364803f 0x175443880a3111e 0x3c38f86c312fe))) (q (q (w 0x16443880a3111e 0x15742ea8035003e 0x17400e801918de 0xc00980090092) (w 0x73c5ee400985a2 0x260048064801f 0x189c13a80990ca5 0x2602f80088027)) (q (w 0xd74603401d939a 0xc00487dc803f 0x9c67480b0806b 0x1941688209028e) (w 0x22ec05088bb13f2 0x174c51f89d1107e 0x6401a80090006 0x125a013c0090042)))) (q (q (q (w 0x2d4c113801303ea 0x9f4568802d0b8a 0x824009c58f0b02 0x74013800905a2) (w 0xb3c23a400980ca 0x9e3fc84b0803b 0x1eb2016c0c30255 0xc00880090106)) (q (w 0xd600487fa8023 0x170c1c58b970085 0x291c014842d112e 0xf8c2d2807f009a) (w 0x2842e780550dae 0x27f44e080110032 0x2c01a80110032 0x3652005c0650032))) (q (q (w 0x182402d85f513be 0x31bc50d806f0aba 0x1164292851f0f1a 0x170c051881f0386) (w 0x6420487f90216 0x1f2c00188170b46 0x10e004882d0142 0x2084021856118dd)) (q (w 0x2e041800b0012 0x20c0058009140d 0x274076809a8017 0xb92021c19f0376) (w 0x2d140218077000e 0x440058037033e 0x9a001c0090006 0xd400480030812))))) (q (q (q (q (w 0x1e204801c8007 0xa42001c0830005 0x37ca005c08101fe 0x20c00c80030012) (w 0xa004c32d0007 0xd2c0014011868e 0x9e11f8002803b 0xa01ac15d0005)) (q (w 0x524001403782b2 0x1260aa80028087 0xa02cc3510005 0x71c001405d8676) (w 0x1de39d800280df 0xa004c0091841 0xd3c001407380e6 0x22e5de800280ff))) (q (q (w 0xa049c1230005 0x320400140898112 0x2660908002812b 0xa04dcb170005) (w 0x29c00140a18702 0x29e0a68002814b 0xa054c2e30005 0x29c004400396ca)) (q (w 0x205c39a884c8013 0x285c00e8c9a814f 0x2c4099889e8157 0x2154009839913f2) (w 0x99c51f89cd00ae 0x82400c85d304da 0x945d540578022 0x1dfc05880451642)))) (q (q (q (w 0x27e412d80d301c6 0x442e98a3f10aa 0x6402b89cd0026 0x35d400c8d630412) (w 0x543dd40258032 0x443d880870f6e 0x1b0449d8c410b72 0x191458d8a1d03fa)) (q (w 0x9400887b102ca 0x21200ac01918aa 0x6242ea868b0d76 0x15c071801a80af) (w 0x323a00dc0190022 0x2166948057803a 0x370200dc01b0029 0x6c038806b003a))) (q (q (w 0x940b280150032 0x6e00c8d8d00be 0x2342035c0111aa9 0x1e42df80530886) (w 0x213c02280f70122 0x17c00a801100da 0x42c1cc80250c66 0x6404380b50036)) (q (w 0x17c00d8015004a 0x16c00f8790808b 0x19c347874b014e 0x11646308ab7007e) (w 0x1ac0b280a3109a 0x6c01280110032 0x11405880e300be 0x2dc00d401f802a))))))) (q (q (q (q (q (w 0xfe00f801500be 0x1e9409b8b7d1659 0x7f444c806908b2 0x38c601868b0d76) (w 0x1d7c02d805680a7 0xbe44af81fc80af 0x14c033826d00ae 0x7c01f81650146)) (q (w 0x17c02280b101c6 0x9400c80150036 0x70a00dca63002b 0x1f2c410897b00ee) (w 0x20a4051881f0162 0x17c01285a317aa 0x1fe400d810b0812 0x242200ac083002a))) (q (q (w 0x22845c681c300b2 0x6e44b88890fde 0x10dc045847b05d1 0xc050802703da) (w 0x32a001c3df009a 0x56008801500b2 0x66a00fc1ed0135 0x3c0234025873e)) (q (w 0x26a007c0750066 0xa42c382090b5a 0x141ce8a430102 0x1404c86d6800b) (w 0x3c044801e800b 0x64c02c81bb013a 0x67c02080470046 0x4450400f802a)))) (q (q (q (w 0x62e7802100aa 0x33c075863b0f01 0x2f9c4c58897085a 0x18cc0f680b10072) (w 0x54002809b0132 0xc142801a800b 0x292001c0150dae 0x1431a80030016)) (q (w 0x1962001c8a1002a 0x2f9c014842d0796 0x225c4848081073a 0x4c401a8043012a) (w 0x1544e688a10006 0x174c2e78d8d0baa 0x402f80150032 0x7a000c0150032))) (q (q (w 0x92001c0150132 0x3fc02480350c66 0x3ac62b803a800b 0x11246ca400b819e) (w 0x20400c800700c2 0xfac0144007802a 0x6e030839d0882 0x21f440d86b1002d)) (q (w 0x642ea8a3f00be 0x44db88710106 0x200bc0190baa 0x2eaa00fc017010e) (w 0x7e00b801f0412 0x21341558c610385 0x17542e987d3109e 0xb41c140218032))))) (q (q (q (q (w 0x45414789e5045e 0x39403781cf010a 0x1fc00b805109b2 0x96000801500be) (w 0x16c55e803d1b29 0x32013cc3d001a 0x1b0c00e8d9500b6 0x9c28f85570e06)) (q (w 0x8400b807f004a 0x402f801900b2 0x34a44f2812a801b 0x23406180930062) (w 0x1d542168383173a 0x1bc0e78063022a 0x5c00c80e500e6 0x76000801500fe))) (q (q (w 0x19e400e8c5705cd 0x7f435d86bf12de 0x840068821114a 0x17c0588be900b2) (w 0x400180a30002 0x33a2001c01f002e 0x27e445d84d9028e 0x274441388550026)) (q (w 0x7c05880030412 0x20c00c85d30002 0x2e005881e8007 0xac025805903c1) (w 0x2044c5804701d6 0x5c00080150006 0x7c40f680968007 0x3600a8049006e)))) (q (q (q (w 0x8bc573800b005d 0x1af42bd8d290dd6 0x1c50b80ab0d76 0x27c03f802100ba) (w 0x17c02180350262 0x2041ce80290796 0x3400280a50162 0x400c85d3002e)) (q (w 0x20400d80150006 0xc01b8035001a 0x5400c85d3002e 0xe00780018002) (w 0x1ec0f780750589 0x17c0018635009e 0x67c02080470046 0x5a2001c0150002))) (q (q (w 0x5400c80030086 0x23c21c40038002 0x8c03e81bb058a 0x67c0548041008e) (w 0x2740a28008800b 0xc00280430376 0x19400880150002 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h55 h59 h87 h94 h95 h97 h112 h115 h125 h126 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2524911 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4022 u87 87),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),(R u98 Z1944 98),(R Z2959 u125 125)⟩,⟨⟨Z344,(R Z4115 u112 112),Z344,Z344⟩,Z1222,(R u34 Z2122 34),Z3434⟩,⟨Z557,Z1411,Z2283,Z3763⟩,⟨Z719,(R u98 Z1737 98),(R (R u115 Z2642 115) u119 119),Z3936⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4041 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),Z2002,(R u126 Z3010 126)⟩,⟨⟨(R u1 Z408 1),(R Z4137 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1260,Z2166,Z3560⟩,⟨Z600,Z1438,Z2330,Z3847⟩,⟨Z778,(R Z1794 u97 97),Z2699,Z3957⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4061,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1059,Z2040,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z486,Z4165,Z486,Z486⟩,(R u82 Z1316 82),Z2212,Z3618⟩,⟨Z634,(R u94 Z1527 94),(R u127 Z2420 127),Z3897⟩,⟨Z794,(R u98 Z1838 98),(R u126 Z2788 126),Z3977⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4083,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u55 Z1133 55),Z2091,(R u127 Z3258 127)⟩,⟨Z530,Z1375,Z2235,Z3716⟩,⟨Z664,(R u94 Z1547 94),(R u115 Z2525 115),Z3918⟩,⟨(R Z829 u112 112),Z1893,Z2897,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4026 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),Z1958,Z2965⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,Z1226,(R u34 Z2135 34),Z3456⟩,⟨Z562,Z1423,(R (R Z2300 u47 47) u61 61),Z3773⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),(R Z2009 u119 119),(R u127 Z3050 127)⟩,⟨⟨(R u1 Z423 1),Z4144,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1268,(R (R Z2193 u47 47) u59 59),Z3575⟩,⟨Z614,Z1442,Z2342,Z3859⟩,⟨Z782,(R u34 Z1810 34),(R u55 Z2716 55),Z3962⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4067,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1076,Z2047,Z3111⟩,⟨Z498,(R u94 (R u82 Z1325 82) 94),Z2219,Z3633⟩,⟨Z647,(R u94 Z1532 94),(R u127 Z2427 127),Z3902⟩,⟨Z804,Z1850,Z2802,(R Z3982 u87 87)⟩⟩,⟨⟨⟨Z309,Z4097,Z309,Z309⟩,(R u55 Z1142 55),Z2097,Z3321⟩,⟨Z542,(R Z1390 u95 95),Z2253,Z3724⟩,⟨Z670,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),(R Z3922 u87 87)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4031 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,Z951,(R u55 Z1970 55),(R u126 Z2992 126)⟩,⟨⟨Z388,Z4125,Z388,Z388⟩,(R Z1230 u87 87),(R u98 Z2151 98),Z3465⟩,⟨Z588,Z1427,Z2309,Z3820⟩,⟨Z761,Z1777,(R u115 Z2679 115),Z3946⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,(R u82 Z1009 82),Z2019,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1277,Z2198,Z3591⟩,⟨Z618,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u126 Z2361 126),Z3863⟩,⟨Z786,(R u34 Z1815 34),(R (R Z2748 u119 119) u125 125),Z3966⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4071,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),(R Z2063 u112 112),(R Z3120 u128 128)⟩,⟨Z513,Z1341,Z2223,Z3641⟩,⟨Z652,(R u126 (R u94 Z1536 94) 126),Z2450,Z3907⟩,⟨Z809,Z1872,(R u63 (R u55 Z2820 55) 63),Z3986⟩⟩,⟨⟨⟨Z320,(R Z4105 u112 112),Z320,Z320⟩,Z1184,Z2106,Z3333⟩,⟨Z546,Z1394,Z2265,Z3739⟩,⟨(R Z695 u30 30),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3926⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z2912,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z964 u87 87),Z1986,(R u126 Z2998 126)⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,Z1248,(R u98 Z2158 98),Z3496⟩,⟨Z595,Z1432,(R Z2325 u125 125),Z3835⟩,⟨(R Z774 u95 95),(R u115 Z1789 115),Z2690,Z3951⟩⟩,⟨⟨⟨Z185,(R Z4056 u112 112),Z185,Z185⟩,Z1021,Z2026,Z3071⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1286,Z2205,Z3613⟩,⟨Z628,(R u94 Z1478 94),(R u126 Z2365 126),Z3875⟩,⟨Z790,(R u98 Z1828 98),(R u126 Z2781 126),Z3971⟩⟩,⟨⟨⟨Z275,Z4076,Z275,Z275⟩,(R u94 (R u82 Z1120 82) 94),Z2076,(R u126 (R u94 Z3221 94) 126)⟩,⟨Z524,(R (R Z1366 u31 31) u59 59),Z2229,Z3661⟩,⟨Z658,(R u126 (R u94 Z1541 94) 126),(R (R Z2459 u47 47) u64 64),Z3913⟩,⟨Z820,Z1882,Z2859,Z3993⟩⟩,⟨⟨⟨Z331,Z4110,Z331,Z331⟩,Z1192,(R Z2115 u97 97),Z3395⟩,⟨Z551,Z1401,(R Z2272 u112 112),Z3758⟩,⟨(R u94 Z705 94),(R u34 Z1719 34),(R u115 Z2634 115),(R Z3931 u112 112)⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),(R Z4017 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4023 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),(R u98 Z1948 98),(R Z2960 u125 125)⟩,⟨⟨(R Z347 u87 87),Z4116,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1223,(R u34 Z2125 34),Z3437⟩,⟨Z558,Z1413,Z2285,Z3764⟩,⟨Z724,(R u98 Z1739 98),(R (R u115 Z2643 115) u119 119),Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z986 18),(R Z2005 u119 119),Z3015⟩,⟨⟨(R u1 Z411 1),(R Z4138 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1262,Z2170,Z3561⟩,⟨Z610,Z1439,Z2331,Z3848⟩,⟨Z779,Z1799,Z2700,Z3958⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4062,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1069,Z2041,(R (R Z3096 u59 59) u64 64)⟩,⟨Z489,(R u94 (R u82 Z1319 82) 94),Z2214,Z3619⟩,⟨Z643,(R u94 Z1528 94),(R u127 Z2422 127),Z3899⟩,⟨Z795,(R u98 Z1839 98),Z2789,Z3978⟩⟩,⟨⟨⟨Z300,(R Z4085 u112 112),Z300,Z300⟩,Z1135,Z2093,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z531,Z1381,Z2240,Z3718⟩,⟨Z665,Z1606,(R Z2539 u97 97),Z3919⟩,⟨Z830,Z1894,Z2901,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4027 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,(R u55 Z1961 55),Z2968⟩,⟨⟨Z363,Z4121,Z363,Z363⟩,Z1227,(R u34 Z2137 34),Z3460⟩,⟨Z563,Z1424,(R (R Z2302 u47 47) u61 61),Z3793⟩,⟨(R (R Z750 u31 31) u47 47),Z1746,Z2664,(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),(R Z2010 u119 119),(R u127 Z3051 127)⟩,⟨⟨(R u1 Z424 1),Z4145,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1271,(R (R Z2195 u47 47) u59 59),Z3578⟩,⟨Z615,Z1446,Z2344,Z3860⟩,⟨Z783,(R u34 Z1811 34),Z2732,(R Z3963 u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4068,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1077 18),Z2053,Z3117⟩,⟨Z501,(R u82 Z1329 82),Z2220,Z3635⟩,⟨Z648,(R u126 (R u94 Z1533 94) 126),(R u127 Z2428 127),Z3903⟩,⟨Z805,Z1852,(R u63 (R u55 Z2808 55) 63),Z3983⟩⟩,⟨⟨⟨Z310,Z4099,Z310,Z310⟩,(R u55 Z1145 55),Z2100,Z3325⟩,⟨Z543,Z1391,Z2257,Z3733⟩,⟨Z671,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3923⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1903 u97 97),(R (R Z2909 u119 119) u128 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4032 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u115 Z952 115),(R u55 Z1974 55),Z2994⟩,⟨⟨Z399,Z4126,Z399,Z399⟩,(R Z1232 u87 87),(R u98 Z2152 98),Z3467⟩,⟨Z590,Z1428,Z2313,Z3823⟩,⟨(R Z771 u95 95),(R u115 Z1778 115),(R u115 Z2680 115),Z3947⟩⟩,⟨⟨⟨Z158,Z4053,Z158,Z158⟩,(R u82 Z1010 82),Z2020,(R u127 (R u115 Z3061 115) 127)⟩,⟨⟨(R u65 Z443 65),Z4149,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1280,Z2200,Z3593⟩,⟨Z620,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2362,Z3864⟩,⟨Z787,Z1824,(R (R Z2750 u119 119) u125 125),Z3967⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4072,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u94 (R u82 Z1113 82) 94),Z2064,(R Z3122 u128 128)⟩,⟨Z518,Z1344,Z2224,Z3642⟩,⟨Z653,(R u94 Z1538 94),Z2453,Z3908⟩,⟨Z811,Z1875,(R u63 (R u55 Z2821 55) 63),Z3987⟩⟩,⟨⟨⟨Z323,Z4106,Z323,Z323⟩,Z1187,Z2109,Z3337⟩,⟨Z547,Z1395,Z2269,Z3741⟩,⟨Z701,(R u34 (R u1 Z1666 1) 34),(R u115 Z2622 115),Z3928⟩,⟨(R u18 Z891 18),(R u34 Z1918 34),Z2922,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4038,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,Z1989,(R u126 Z3003 126)⟩,⟨⟨Z404,(R Z4133 u112 112),Z404,Z404⟩,Z1251,(R u98 Z2160 98),Z3498⟩,⟨Z596,Z1433,(R Z2326 u125 125),Z3837⟩,⟨(R Z775 u95 95),Z1790,Z2691,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4057,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,Z2028,Z3087⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),Z2207,Z3614⟩,⟨Z630,(R u94 Z1481 94),(R u126 Z2374 126),Z3881⟩,⟨Z791,(R u98 Z1829 98),Z2782,(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z282,Z4077,Z282,Z282⟩,(R u82 Z1121 82),Z2077,(R u126 (R u94 Z3222 94) 126)⟩,⟨Z525,(R (R Z1367 u31 31) u59 59),Z2230,Z3670⟩,⟨Z659,(R u126 (R u94 Z1542 94) 126),(R (R Z2460 u47 47) u64 64),Z3914⟩,⟨(R Z826 u112 112),Z1886,(R u55 Z2865 55),Z3994⟩⟩,⟨⟨⟨Z333,Z4111,Z333,Z333⟩,Z1196,(R Z2116 u97 97),Z3412⟩,⟨Z554,Z1404,(R Z2274 u112 112),Z3759⟩,⟨Z706,(R u34 (R Z1729 u2 2) 34),(R u115 Z2635 115),Z3932⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),(R (R Z2938 u59 59) u61 61),(R Z4018 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4024 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),(R u98 Z1949 98),(R Z2961 u125 125)⟩,⟨⟨(R Z349 u87 87),Z4117,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1224,(R u34 Z2132 34),Z3439⟩,⟨Z560,Z1414,(R (R Z2297 u47 47) u61 61),Z3765⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1740 98),(R (R u115 Z2645 115) u119 119),Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),(R Z2007 u119 119),(R u127 Z3045 127)⟩,⟨⟨(R u1 Z414 1),(R Z4139 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1264,(R (R Z2191 u47 47) u59 59),Z3572⟩,⟨Z612,Z1440,Z2333,Z3854⟩,⟨Z780,(R u34 Z1800 34),(R u55 Z2712 55),Z3959⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4063,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1070 u87 87),Z2043,Z3100⟩,⟨Z492,(R u82 Z1322 82),Z2216,Z3620⟩,⟨Z645,(R u94 Z1529 94),(R u127 Z2424 127),(R Z3900 u87 87)⟩,⟨Z796,(R u98 Z1840 98),(R u126 Z2793 126),Z3979⟩⟩,⟨⟨⟨Z302,Z4093,Z302,Z302⟩,(R u55 Z1136 55),Z2094,Z3317⟩,⟨Z539,Z1382,Z2242,Z3719⟩,⟨Z666,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3920⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,Z2904,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4029 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,Z934,(R u55 Z1964 55),(R Z2990 u62 62)⟩,⟨⟨Z378,Z4122,Z378,Z378⟩,Z1228,(R u98 Z2145 98),Z3462⟩,⟨Z564,Z1425,Z2303,Z3794⟩,⟨Z754,Z1751,(R Z2670 u51 51),Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),Z2011,(R u127 (R u115 Z3055 115) 127)⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1273,(R (R Z2196 u47 47) u59 59),Z3579⟩,⟨Z616,Z1447,(R Z2354 u62 62),Z3861⟩,⟨Z784,(R u34 Z1812 34),Z2745,Z3964⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4069,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z2056,(R Z3118 u128 128)⟩,⟨(R Z510 u66 66),(R u94 (R u82 Z1331 82) 94),Z2221,Z3637⟩,⟨Z650,(R u94 Z1534 94),(R Z2430 u112 112),Z3904⟩,⟨Z806,Z1860,(R u63 (R u55 Z2814 55) 63),Z3984⟩⟩,⟨⟨⟨Z314,Z4103,Z314,Z314⟩,(R u55 Z1148 55),Z2102,Z3327⟩,⟨Z544,(R Z1392 u95 95),Z2258,Z3735⟩,⟨Z678,(R u94 Z1643 94),(R u98 (R u82 Z2583 82) 98),Z3924⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4034,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u115 Z953 115),(R u55 Z1977 55),Z2995⟩,⟨⟨Z400,Z4128,Z400,Z400⟩,(R Z1233 u87 87),(R u98 Z2154 98),Z3488⟩,⟨Z591,Z1429,Z2320,Z3830⟩,⟨Z772,(R u115 Z1780 115),(R u115 Z2681 115),Z3949⟩⟩,⟨⟨⟨Z172,Z4054,Z172,Z172⟩,(R u82 Z1011 82),Z2021,(R u127 (R u115 Z3062 115) 127)⟩,⟨⟨(R u65 Z446 65),Z4150,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,Z2201,Z3595⟩,⟨Z621,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u126 Z2363 126),Z3866⟩,⟨Z788,(R u98 Z1826 98),(R Z2751 u125 125),Z3969⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4074,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z2065,(R Z3123 u128 128)⟩,⟨Z519,(R (R Z1363 u31 31) u59 59),Z2227,Z3651⟩,⟨Z656,(R u126 (R u94 Z1539 94) 126),(R (R Z2456 u47 47) u64 64),(R Z3909 u112 112)⟩,⟨Z814,Z1880,(R u63 (R u55 Z2826 55) 63),Z3988⟩⟩,⟨⟨⟨Z328,Z4107,Z328,Z328⟩,Z1190,(R Z2112 u97 97),Z3339⟩,⟨Z548,Z1399,(R Z2270 u112 112),Z3745⟩,⟨(R u94 Z703 94),(R u34 (R u1 Z1668 1) 34),(R u115 Z2623 115),Z3929⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4039,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z972 18),Z1995,(R u126 Z3004 126)⟩,⟨⟨Z405,(R Z4134 u112 112),Z405,Z405⟩,Z1256,(R u98 Z2161 98),Z3505⟩,⟨Z598,Z1436,(R Z2328 u125 125),Z3840⟩,⟨(R Z776 u95 95),(R u115 Z1791 115),Z2692,Z3954⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4058,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1038,Z2029,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1303 18),Z2209,Z3616⟩,⟨Z632,Z1490,(R u126 Z2375 126),Z3895⟩,⟨Z792,(R u98 Z1836 98),Z2783,Z3974⟩⟩,⟨⟨⟨Z287,Z4079,Z287,Z287⟩,Z1130,Z2086,(R u126 (R u94 Z3223 94) 126)⟩,⟨Z528,Z1369,Z2232,Z3697⟩,⟨Z660,(R u126 (R u94 Z1545 94) 126),Z2488,Z3915⟩,⟨(R Z827 u112 112),Z1888,(R u55 Z2866 55),Z3995⟩⟩,⟨⟨⟨Z335,Z4112,Z335,Z335⟩,Z1199,Z2117,Z3417⟩,⟨Z555,Z1406,(R Z2275 u112 112),Z3760⟩,⟨Z715,(R u98 Z1735 98),(R u115 Z2636 115),Z3933⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z2946,(R Z4019 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4025 u87 87) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u98 Z1950 98),(R Z2964 u125 125)⟩,⟨⟨(R Z352 u87 87),Z4119,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1225,(R u34 Z2134 34),Z3445⟩,⟨Z561,Z1421,(R (R Z2299 u47 47) u61 61),Z3767⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1742 98),(R (R u115 Z2646 115) u119 119),Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),(R Z2008 u119 119),(R u127 (R u115 Z3049 115) 127)⟩,⟨⟨(R u1 Z417 1),Z4143,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1265,(R Z2192 u47 47),Z3574⟩,⟨Z613,Z1441,Z2338,Z3858⟩,⟨Z781,(R u34 Z1802 34),(R u55 Z2713 55),Z3961⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4065,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1072 u87 87),Z2044,Z3106⟩,⟨Z497,(R u82 Z1323 82),Z2217,Z3632⟩,⟨Z646,(R u126 (R u94 Z1530 94) 126),(R u127 Z2425 127),Z3901⟩,⟨Z797,(R u98 Z1841 98),(R u126 Z2794 126),(R Z3981 u87 87)⟩⟩,⟨⟨⟨Z308,Z4095,Z308,Z308⟩,(R u55 Z1139 55),Z2096,Z3318⟩,⟨Z541,(R Z1389 u95 95),Z2252,Z3722⟩,⟨Z669,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3921⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4030 u87 87),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z940 u51 51),(R u55 Z1968 55),(R Z2991 u62 62)⟩,⟨⟨Z383,(R Z4124 u112 112),Z383,Z383⟩,(R Z1229 u87 87),(R u98 Z2148 98),Z3463⟩,⟨Z565,Z1426,Z2307,Z3799⟩,⟨Z757,(R Z1769 u51 51),(R u115 Z2678 115),Z3945⟩⟩,⟨⟨⟨Z139,Z4050,Z139,Z139⟩,(R u82 Z1008 82),Z2016,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z437 65),Z4147,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1274,Z2197,Z3589⟩,⟨Z617,(R (R Z1468 u30 30) u31 31),(R Z2355 u62 62),Z3862⟩,⟨Z785,(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),Z3965⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4070 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u94 (R u82 Z1107 82) 94),(R Z2059 u112 112),(R Z3119 u128 128)⟩,⟨Z512,(R u94 (R u82 Z1332 82) 94),Z2222,Z3639⟩,⟨Z651,(R u126 (R u94 Z1535 94) 126),Z2448,Z3906⟩,⟨Z808,Z1866,(R u63 (R u55 Z2815 55) 63),Z3985⟩⟩,⟨⟨⟨Z317,Z4104,Z317,Z317⟩,Z1182,Z2103,Z3328⟩,⟨Z545,(R Z1393 u95 95),Z2259,Z3737⟩,⟨(R Z694 u30 30),(R (R Z1657 u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3925⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),(R Z2911 u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4035,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u115 Z963 115),Z1985,(R u126 Z2997 126)⟩,⟨⟨Z401,Z4129,Z401,Z401⟩,Z1235,(R u98 Z2157 98),Z3495⟩,⟨Z593,Z1430,(R Z2323 u125 125),Z3833⟩,⟨(R Z773 u95 95),(R u115 Z1782 115),(R u115 Z2682 115),Z3950⟩⟩,⟨⟨⟨Z184,Z4055,Z184,Z184⟩,(R u82 Z1012 82),Z2025,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1285,Z2203,Z3596⟩,⟨Z622,(R (R Z1473 u31 31) u61 61),Z2364,Z3868⟩,⟨Z789,(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125),Z3970⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4075,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u94 (R u82 Z1119 82) 94),Z2067,(R u126 Z3220 126)⟩,⟨Z522,(R (R Z1364 u31 31) u59 59),Z2228,Z3656⟩,⟨Z657,(R u94 Z1540 94),(R (R Z2458 u47 47) u64 64),Z3911⟩,⟨Z817,Z1881,(R u55 (R Z2829 u51 51) 55),Z3991⟩⟩,⟨⟨⟨Z330,Z4109,Z330,Z330⟩,Z1191,(R Z2114 u97 97),Z3385⟩,⟨Z550,Z1400,(R Z2271 u112 112),Z3756⟩,⟨Z704,(R u34 (R u1 Z1669 1) 34),(R u115 Z2624 115),Z3930⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z974 18),Z1999,Z3007⟩,⟨⟨Z406,(R Z4136 u112 112),Z406,Z406⟩,Z1259,(R u98 Z2163 98),Z3553⟩,⟨Z599,Z1437,Z2329,Z3841⟩,⟨Z777,(R u115 Z1792 115),Z2693,Z3956⟩⟩,⟨⟨⟨Z194,Z4060,Z194,Z194⟩,Z1058,Z2031,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z484 u2 2),Z4163,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1308 18),Z2211,Z3617⟩,⟨Z633,(R (R Z1499 u95 95) u125 125),(R Z2377 u112 112),Z3896⟩,⟨Z793,(R u98 Z1837 98),(R u126 Z2787 126),Z3976⟩⟩,⟨⟨⟨Z288,Z4081,Z288,Z288⟩,Z1132,Z2089,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z529,Z1370,Z2233,Z3706⟩,⟨Z663,(R u126 (R u94 Z1546 94) 126),(R Z2511 u51 51),Z3916⟩,⟨(R Z828 u112 112),Z1892,(R u55 Z2869 55),Z3996⟩⟩,⟨⟨⟨Z341,Z4114,Z341,Z341⟩,Z1202,(R u34 Z2119 34),Z3432⟩,⟨Z556,Z1407,Z2276,Z3762⟩,⟨(R u94 Z716 94),(R u98 Z1736 98),(R (R u115 Z2641 115) u119 119),Z3935⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z2958,(R Z4020 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
