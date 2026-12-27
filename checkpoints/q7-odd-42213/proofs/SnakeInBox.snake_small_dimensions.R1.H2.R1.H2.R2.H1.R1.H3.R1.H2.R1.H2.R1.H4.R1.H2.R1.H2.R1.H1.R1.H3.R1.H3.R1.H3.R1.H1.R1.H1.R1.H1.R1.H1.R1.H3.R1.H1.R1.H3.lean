import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2711946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (lf 106113677861009) (lf 56630151012359) (lf 16712016103)) (node (node (lf 9887797121271134789636) (lf 139648446742556) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906349229) (lf 53331750395921) (lf 8892402629997261095088)) (node (node (lf 99516071190675) (lf 136354743648356) (lf 99516071190675) (lf 99516071190675)) (lf 29140413874196) (lf 1810525) (lf 141304358969569)) (node (lf 102814874558611) (lf 139100905971885) (lf 53332690051153) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 1026919682631049348) (lf 1695949) (lf 139104396091621)) (node (node (lf 13892722831) (lf 123157516910646) (lf 13892722831) (lf 13892722831)) (lf 11879702671) (lf 6107603027) (lf 2072757)) (node (lf 30238247673863) (lf 12282282134) (lf 68725718491165) (lf 9482770506747171700928)) (node (lf 6936696433977169445004) (lf 12953575611) (lf 6913040483) (lf 3309875))) (node (node (node (lf 4764852231) (lf 125353990062096) (lf 4764852231) (lf 4764852231)) (lf 127005875298439) (lf 14027432077) (lf 69826438291503)) (node (node (lf 1204243) (lf 139650862661696) (lf 1204243) (lf 1204243)) (lf 11215908654132681342992) (lf 51682885648406) (lf 68727732019293)) (node (lf 118209782161559) (lf 35738222026805) (lf 121510330736797) (lf 3227913)) (node (lf 999903581619536014) (lf 1581121) (lf 486445941139210276) (lf 3342661))) (node (node (node (lf 13745036271623) (lf 131951596797976) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 4058707078566841466894) (lf 1080995317645164718)) (node (node (lf 29139004465171) (lf 138552693194836) (lf 29139004465171) (lf 29139004465171)) (lf 16174686353) (lf 136904298930389) (lf 69827176546398)) (node (lf 119307280507017) (lf 95507501207548606221221916) (lf 140202833862875) (lf 3293463)) (node (lf 10805813401) (lf 1153027620231151792) (lf 130857454854342) (lf 3162451)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (lf 29140078338053) (lf 1468229558850871302) (lf 1117024664621465828)) (node (node (lf 112710479126669) (lf 116560312827956) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 12396644407632502292496) (lf 1007699)) (node (node (lf 86321931657349) (lf 138553901154406) (lf 86321931657349) (lf 86321931657349)) (lf 103366241058964) (lf 68725718605909) (lf 141304358772929)) (node (lf 33537319477275) (lf 1564735) (lf 53332622934096) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3277179) (lf 11074117765) (lf 11074117765)) (lf 56628540137479) (lf 5436448837) (lf 132507057627309)) (node (node (lf 927837190414786694) (lf 136351656640566) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 12470404365078758055954) (lf 2039929)) (node (lf 47832446984199) (lf 4094124083) (lf 105181121517887267174711324) (lf 3162371)) (node (lf 8117414155484147122316) (lf 140200686117047) (lf 57731139264549) (lf 3309885))) (node (node (node (lf 2582715319200744800263) (lf 138548129792016) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 15637717129) (lf 14832738445) (lf 13503521126143398363182)) (node (node (lf 1812127763) (lf 1867876) (lf 1812127763) (lf 1812127763)) (lf 11879702673) (lf 122610110881943) (lf 68727664902236)) (node (lf 12282159239) (lf 68723570860085) (lf 1826911) (lf 3244301)) (node (lf 53328528777241) (lf 35738221944865) (lf 57731273252903) (lf 3293511))) (node (node (node (lf 9731907719) (lf 98966515908636) (lf 9731907719) (lf 9731907719)) (lf 4094009381) (lf 14966972615) (lf 62129856946257)) (node (node (lf 29139004497941) (lf 126458199326806) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 1117015867454570708) (lf 141304358887647)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 15101321431) (lf 3326235)) (node (lf 10805780625) (lf 1153027620096835744) (lf 130857387475110) (lf 3342675)))) (node (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (lf 1315106069726666756) (lf 127008023044231) (lf 62129722662957)) (node (node (lf 112711552966797) (lf 126455917625396) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 132505178595473) (lf 679987)) (node (node (lf 117108257235077) (lf 139654083887216) (lf 117108257235077) (lf 117108257235077)) (lf 34638307581975) (lf 68725987057749) (lf 141304224686305)) (node (lf 51131384602653) (lf 69823350956087) (lf 141302345490649) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 85771570872336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1324114369164140550) (lf 7315497029) (lf 1135037413527748780)) (node (node (lf 1771031555610981269512) (lf 116561118134336) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 8781505959783715618958) (lf 50583239802900) (lf 8523849851)) (node (lf 10268893331) (lf 4228341787) (lf 123709890977949) (lf 3252619)) (node (lf 12819112087) (lf 12819325111) (lf 59930430971973) (lf 3277119))) (node (node (node (lf 13355786375) (lf 100065759117336) (lf 13355786375) (lf 13355786375)) (lf 127554490237064) (lf 6376005711) (lf 132507192058063)) (node (node (lf 10134659219) (lf 2064508) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 122060287959190) (lf 68726725247036)) (node (lf 1253401) (lf 68723839311925) (lf 69825498701911) (lf 3178773)) (node (lf 35736342700049) (lf 35738154827808) (lf 61029808136231) (lf 3244363))) (node (node (node (lf 10268778629) (lf 116558702215196) (lf 10268778629) (lf 10268778629)) (lf 7315365933) (lf 14966972559) (lf 508967238281003056)) (node (node (lf 46732801155093) (lf 125359358771296) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 1117015867454554264) (lf 140754602934462)) (node (lf 972865490711117960) (lf 139100906021021) (lf 140202699612375) (lf 3326241)) (node (lf 15100813457) (lf 55531042021381) (lf 66528037642343) (lf 3293533)))) (node (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (lf 12148056197) (lf 647245) (lf 68726792429613)) (node (node (lf 9731956871) (lf 105565330604086) (lf 9731956871) (lf 9731956871)) (lf 7449600047) (lf 132506252353681) (lf 2040021)) (node (lf 7822230220957683957892) (lf 34088551759894) (lf 68725987057693) (lf 141303956250817)) (node (lf 86322065875085) (lf 11732417495893935570990) (lf 9445746397716005191840) (lf 3260721))) (node (node (node (lf 2617319431) (lf 1179664) (lf 2617319431) (lf 2617319431)) (lf 12282290311) (lf 3984911095072614285324) (lf 62129856897071)) (node (node (lf 7674566190327676371080) (lf 126456722931776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688721) (lf 990910679573102740) (lf 8523833403)) (node (lf 12282175639) (lf 12685107355) (lf 123709890928797) (lf 3326211)) (node (lf 855771900466610318) (lf 140200551833775) (lf 486445941139456068) (lf 3178821))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 483375) (lf 5302181903) (lf 140203773452495)) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 119311441764505) (lf 69827243663455)) (node (lf 17593863946260) (lf 33538661785629) (lf 12913153249393756520526) (lf 3162391)) (node (lf 10625612834976674545680) (lf 141300197728433) (lf 495453140528185382) (lf 3178833))) (node (node (node (lf 42333143965709) (lf 126454307012636) (lf 42333143965709) (lf 42333143965709)) (lf 11879686285) (lf 62128917192783) (lf 132507192107217)) (node (node (lf 46732801122309) (lf 138553498501216) (lf 46732801122309) (lf 46732801122309)) (lf 29140480991253) (lf 6376087635) (lf 141304359002353)) (node (lf 1270064576834265106) (lf 106115557073053) (lf 14967038159) (lf 3309861)) (node (lf 123705863938201) (lf 116561924366468) (lf 136904835916005) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (lf 123708011454617) (lf 56630687883271) (lf 16175145189)) (node (node (lf 86321394720901) (lf 100067638165556) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 62127843418129) (lf 9445818464106941382832)) (node (node (lf 117108257235091) (lf 138553766936676) (lf 117108257235091) (lf 117108257235091)) (lf 270245118056103956) (lf 53332555817045) (lf 141304358969537)) (node (lf 12550627475) (lf 139100905971869) (lf 53332690051105) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 1794255) (lf 132507057823917)) (node (node (lf 113811198713999) (lf 125356540198966) (lf 113811198713999) (lf 113811198713999)) (lf 16040468655) (lf 5704933395) (lf 1876181)) (node (lf 47830433718279) (lf 104465886920854) (lf 105180088500219139439820828) (lf 9482770506747171569856)) (node (lf 8117288054694580748428) (lf 140200686117051) (lf 194620404039779) (lf 3326259))) (node (node (node (lf 2617434119) (lf 126453501706256) (lf 2617434119) (lf 2617434119)) (lf 11879637129) (lf 14832738501) (lf 61029808201775)) (node (node (lf 1543675923) (lf 1736788) (lf 1543675923) (lf 1543675923)) (lf 11216124835161333678124) (lf 47834259308566) (lf 68727732019261)) (node (lf 12282159251) (lf 35738222026781) (lf 139103053717661) (lf 3293449)) (node (lf 1318945) (lf 35738356260913) (lf 1062977070777794724) (lf 3162439))) (node (node (node (lf 13745036271621) (lf 136349643374616) (lf 13745036271621) (lf 13745036271621)) (lf 3288703013) (lf 14027448519) (lf 1144046262788145326)) (node (node (lf 46731190509587) (lf 139652204838996) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607889) (lf 123709622493337) (lf 69827176546366)) (node (lf 119307280490633) (lf 95509714830349899919622172) (lf 15101321435) (lf 3326231)) (node (lf 10805813393) (lf 1153027620231151776) (lf 130857454854310) (lf 3227987)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 127008023109831) (lf 1941613)) (node (node (lf 112711552868493) (lf 117659824472116) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 12396716465226540220432) (lf 1007667)) (node (node (lf 99516339658901) (lf 139653412798566) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 51133398294557) (lf 141304224751857)) (node (lf 51131384569883) (lf 35738356244535) (lf 53332622934048) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3309947) (lf 13221601413) (lf 13221601413)) (lf 1324087980348203014) (lf 6241787981) (lf 139104127393965)) (node (node (lf 26940249612301) (lf 138550679928886) (lf 26940249612301) (lf 26940249612301)) (lf 12819226767) (lf 1744981) (lf 17249018073)) (node (lf 10256632912558071889926) (lf 4094124059) (lf 105181121531399715324264476) (lf 3187075)) (node (lf 8117414157133615890572) (lf 12953575599) (lf 59930162520133) (lf 3326269))) (node (node (node (lf 9597689991) (lf 139647641436176) (lf 9597689991) (lf 9597689991)) (lf 96768164659336) (lf 15906480269) (lf 13503584177088541343790)) (node (node (lf 3422740499) (lf 1884262) (lf 3422740499) (lf 3422740499)) (lf 16174686383) (lf 122609976533143) (lf 68727664902204)) (node (lf 14429642887) (lf 68723570860061) (lf 53332690034775) (lf 3293453)) (node (lf 35736342732817) (lf 35738289143856) (lf 61029808365639) (lf 3342663))) (node (node (node (lf 10268778631) (lf 100066027552796) (lf 10268778631) (lf 10268778631)) (lf 3020201997) (lf 16040714439) (lf 62129856946225)) (node (node (lf 46731190542357) (lf 131955757547606) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 1008925627905638552) (lf 141304358887615)) (node (lf 972865490711134356) (lf 139101174472891) (lf 140202833862863) (lf 3211553)) (node (lf 12953329817) (lf 1613893) (lf 1908841) (lf 3178845)))) (node (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (lf 12148121765) (lf 126458200178887) (lf 68727060930637)) (node (node (lf 918828891648401540) (lf 131953475846196) (lf 918828891648401540) (lf 918828891648401540)) (lf 3154436111) (lf 132506252353741) (lf 67076786634802)) (node (node (lf 117110136316053) (lf 139654889193596) (lf 117110136316053) (lf 117110136316053)) (lf 34088551858214) (lf 53332555767837) (lf 141304224686273)) (node (lf 2213753419977885646860) (lf 69823350956079) (lf 141302345441489) (lf 3326251))) (node (node (node (lf 1105927) (lf 98965710602256) (lf 1105927) (lf 1105927)) (lf 12282355879) (lf 5167947789) (lf 1957999)) (node (node (lf 2951623176328392572936) (lf 117660629778496) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1450033) (lf 46734747664404) (lf 8389615707)) (node (lf 100615582834835) (lf 8254906427) (lf 121510733455517) (lf 3260675)) (node (lf 14966595735) (lf 140200551866551) (lf 59930430971941) (lf 3309887))) (node (node (node (lf 10134610055) (lf 105563317338136) (lf 10134610055) (lf 10134610055)) (lf 127555161342088) (lf 7449747535) (lf 132507192058031)) (node (node (lf 10403094675) (lf 2080894) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 118761685827734) (lf 17249050845)) (node (lf 18143619768341) (lf 35738221912093) (lf 69825498701903) (lf 3227925)) (node (lf 53328528744465) (lf 106115691421873) (lf 495453140528414790) (lf 3260747))) (node (node (node (lf 10268844169) (lf 117658213859356) (lf 10268844169) (lf 10268844169)) (lf 3984766962290204639244) (lf 16040714383) (lf 508967238280806448)) (node (node (lf 29139004465157) (lf 126458870415456) (lf 29139004465157) (lf 29139004465157)) (lf 11289668611578937106450) (lf 6376104027) (lf 1153061708313116862)) (node (lf 1270046982634954770) (lf 106115557138605) (lf 14967070935) (lf 3178789)) (node (lf 15101075617) (lf 1459212463857246212) (lf 66528037642341) (lf 3342685)))) (node (node (node (node (lf 2483200005) (lf 3260783) (lf 2483200005) (lf 2483200005)) (lf 15369412773) (lf 745549) (lf 13429734148748914294828)) (node (node (lf 96216999387271) (lf 1490998) (lf 96216999387271) (lf 96216999387271)) (lf 4058562945784431820814) (lf 1080987069898670284) (lf 2039989)) (node (lf 1237015) (lf 104465886920854) (lf 68725718556749) (lf 141303956119745)) (node (lf 103914386186389) (lf 11732696719620923932718) (lf 9445746397716005126304) (lf 3309873))) (node (node (node (lf 4764803079) (lf 116557896908816) (lf 4764803079) (lf 4764803079)) (lf 15503646887) (lf 14027432133) (lf 69826572574799)) (node (node (lf 7674638256168252850316) (lf 131954281152576) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 1761367) (lf 8255135803)) (node (lf 14429659287) (lf 12819325083) (lf 139103322218701) (lf 3350935)) (node (lf 999887088542466190) (lf 17114325175) (lf 486445941139456036) (lf 3227973))) (node (node (node (lf 13356032135) (lf 123155503644696) (lf 13356032135) (lf 13356032135)) (lf 163831125229612) (lf 7449862223) (lf 140203773452463)) (node (node (lf 15944596496403) (lf 126458065109076) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607917) (lf 136904298930391) (lf 69827243663423)) (node (lf 13745371906056) (lf 68723570810925) (lf 12913288357932669026382) (lf 3211543)) (node (lf 10625756950164750401552) (lf 141300197728417) (lf 131407277777095) (lf 3211601))) (node (node (node (lf 9887652997286160605188) (lf 131951865233436) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 15906250925) (lf 53331750412305) (lf 141303419363505)) (node (node (lf 83417800140907063963435012) (lf 139653010145376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661720085) (lf 8255168603) (lf 141304359002337)) (node (lf 10537361555) (lf 139101174472877) (lf 17114587351) (lf 3326245)) (node (lf 106113677893777) (lf 125358017388676) (lf 15638257893) (lf 3293535))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (lf 123708011454609) (lf 1468229559387799623) (lf 16712016101)) (node (node (lf 95117487743109) (lf 105565196386356) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488437388) (lf 62128917192721) (lf 9445818463007429755056)) (node (node (lf 99516339626131) (lf 139653278580836) (lf 99516339626131) (lf 99516339626131)) (lf 32988905898004) (lf 68725987057755) (lf 141304358904033)) (node (lf 981886983818403986) (lf 139100905906333) (lf 53332689952801) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 30239724199943) (lf 14631420108) (lf 139104396091597)) (node (node (lf 13892706439) (lf 126456051843126) (lf 13892706439) (lf 13892706439)) (lf 12819226791) (lf 6107619411) (lf 1876149)) (node (lf 47832447000599) (lf 1531963) (lf 105181121531399715726983196) (lf 9482770504547611443392)) (node (lf 8117414157133615939732) (lf 106115691372719) (lf 1876069) (lf 3178813))) (node (node (node (lf 4764917767) (lf 131951059927056) (lf 4764917767) (lf 4764917767)) (lf 15637733513) (lf 13758931085) (lf 69826438094895)) (node (node (lf 3422724115) (lf 1753174) (lf 3422724115) (lf 3422724115)) (lf 11216124826914795126800) (lf 51682885550102) (lf 68727731888189)) (node (lf 14429642899) (lf 68723839311931) (lf 139103053652125) (lf 3326217)) (node (lf 18143888220177) (lf 35738356260897) (lf 1892455) (lf 3211591))) (node (node (node (lf 1188959098322862084) (lf 138548666662936) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4094042157) (lf 16040730831) (lf 1974385)) (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497320592) (lf 136903762026649) (lf 69827176415294)) (node (lf 119307817394313) (lf 95509714816837451367415836) (lf 123710025162959) (lf 3244315)) (node (lf 12953329821) (lf 9445602264933595480224) (lf 1071984270166769830) (lf 3277139)))) (node (node (node (node (lf 9798992004) (lf 3228009) (lf 9798992004) (lf 9798992004)) (lf 55528894275589) (lf 118211393151111) (lf 68727060930661)) (node (node (lf 95118293049477) (lf 123157382692916) (lf 95118293049477) (lf 95118293049477)) (lf 3288719375) (lf 132506252353743) (lf 811091)) (node (node (lf 117108525703317) (lf 136355548954736) (lf 117108525703317) (lf 117108525703317)) (lf 34638307680295) (lf 68725718605853) (lf 141304224751841)) (node (lf 33537319477269) (lf 69823350956091) (lf 53332622835744) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3342715) (lf 11074183301) (lf 11074183301)) (lf 1324114369164197927) (lf 7315529805) (lf 1080994217999302828)) (node (node (lf 44533509398537) (lf 139650191573046) (lf 44533509398537) (lf 44533509398537)) (lf 16040583343) (lf 51132995510293) (lf 141303956185305)) (node (lf 10256777027746147745798) (lf 8254890043) (lf 123709890978005) (lf 3195139)) (node (lf 10805797015) (lf 140200686117039) (lf 59930162520101) (lf 3211583))) (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (lf 127555161342116) (lf 1695823) (lf 13503584176538181550126)) (node (node (lf 5570224147) (lf 1966192) (lf 5570224147) (lf 5570224147)) (lf 106114751783057) (lf 122060287959238) (lf 68727664771132)) (node (lf 14429905047) (lf 35738221977645) (lf 69825498701915) (lf 3162383)) (node (lf 53328528777233) (lf 35738289143840) (lf 61029808365607) (lf 3162443))) (node (node (node (lf 84122371432581) (lf 105563585773596) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 13893165199) (lf 62129722499121)) (node (node (lf 29138736029701) (lf 138552827412566) (lf 29138736029701) (lf 29138736029701)) (lf 3959873587) (lf 1117012018962530456) (lf 140754603065566)) (node (lf 972861642219094152) (lf 103916399665309) (lf 15101321423) (lf 3244321)) (node (lf 15100813465) (lf 55531042086981) (lf 62129454243941) (lf 3244381)))) (node (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (lf 11611185285) (lf 117661570228358) (lf 68727060930605)) (node (node (lf 1216014783430656015) (lf 138550545711156) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 7449468967) (lf 123709085556881) (lf 2072825)) (node (lf 99516339626117) (lf 34088551858198) (lf 68725987057741) (lf 141304224555201)) (node (lf 3394345040695296950284) (lf 69823216705591) (lf 9445746397716005191888) (lf 3178801))) (node (node (node (lf 1006706695) (lf 100065222246416) (lf 1006706695) (lf 1006706695)) (lf 11745419399) (lf 7315628109) (lf 69826572574823)) (node (node (lf 2951695233922430500872) (lf 123158187999296) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 35737416622097) (lf 414377900465750036) (lf 8389615675)) (node (lf 118207768879251) (lf 4501284810151336230938) (lf 139103053766813) (lf 3293443)) (node (lf 14966841505) (lf 17114325179) (lf 57731139018789) (lf 3326271))) (node (node (node (lf 11208351879) (lf 1245208) (lf 11208351879) (lf 11208351879)) (lf 127555161325704) (lf 6375989319) (lf 140203907735759)) (node (node (lf 10403111059) (lf 117661971955796) (lf 10403111059) (lf 10403111059)) (lf 11879686289) (lf 122060220711062) (lf 1153060608667254972)) (node (lf 18143619751945) (lf 68723839311917) (lf 69825364451415) (lf 3293461)) (node (lf 53330676293657) (lf 106115691421857) (lf 495453140528414758) (lf 3293515))) (node (node (node (lf 684626317392527492) (lf 123155772080156) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686309) (lf 8781650092566125265038) (lf 508967238012370992)) (node (node (lf 46731190509573) (lf 131956428636256) (lf 46731190509573) (lf 46731190509573)) (lf 1482805) (lf 6241869907) (lf 140203706269886)) (node (lf 1270064574820999186) (lf 106115557138589) (lf 17114587355) (lf 3195173)) (node (lf 88521223381137) (lf 1459221259950268420) (lf 13282196226605860044900) (lf 3211615)))) (node (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 15369281669) (lf 745551) (lf 13429788193594314162220)) (node (node (lf 113809185431687) (lf 116560447045686) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 1080978823360118928) (lf 2072805)) (node (lf 30238247673875) (lf 12752183462) (lf 51132995575837) (lf 141303419248833)) (node (lf 103914386186381) (lf 11732696719070832541742) (lf 9445746397715736690848) (lf 3195187))) (node (node (node (lf 1543626759) (lf 117657408552976) (lf 1543626759) (lf 1543626759)) (lf 15503515783) (lf 14832771277) (lf 69826572574767)) (node (node (lf 7674638256168252850312) (lf 136352327729216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446957) (lf 52232641372183) (lf 13946306041455445753914)) (node (lf 100615582834823) (lf 104466222637210) (lf 123709890863261) (lf 3178761)) (node (lf 999903581619568790) (lf 17114325167) (lf 468429893160960036) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 125354526933016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 6375989263) (lf 140203773255855)) (node (node (lf 29138736029715) (lf 131955623329876) (lf 29138736029715) (lf 29138736029715)) (lf 12953460881) (lf 123709622509721) (lf 69827243532351)) (node (lf 17593863946248) (lf 68723570810909) (lf 12913288357382577635406) (lf 3227927)) (node (lf 10625756967207516209176) (lf 141300197630113) (lf 128108608413863) (lf 3293521))) (node (node (node (lf 9887797112474236461060) (lf 136349911810076) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12684992677) (lf 62127843434513) (lf 9445818464107210014928)) (node (node (lf 83418980732527781374738436) (lf 126459138850916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 32988906012708) (lf 4501428942933745877018) (lf 141304359002305)) (node (lf 12550643867) (lf 139101174472861) (lf 17114587343) (lf 3162407)) (node (lf 123705863938193) (lf 1630279) (lf 136905372803303) (lf 3318163))))) (node (node (node (node (node (lf 141838207991812) (lf 3309923) (lf 141838207991812) (lf 141838207991812)) (lf 1351717) (lf 1468220762757849094) (lf 16712081641)) (node (node (lf 95118293082253) (lf 1474612) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 12396716473473078771788) (lf 1007715)) (node (node (lf 117108525670547) (lf 131956831289446) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 53332555816989) (lf 141304358904001)) (node (lf 1286173) (lf 9298023808194401697964) (lf 53332555735073) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 1679437) (lf 139104396091565)) (node (node (lf 13892968591) (lf 131953610063926) (lf 13892968591) (lf 13892968591)) (lf 11745419407) (lf 5839151123) (lf 1745077)) (node (lf 47832446984211) (lf 4228358203) (lf 105181121531399715726917660) (lf 9482761497348356702400)) (node (lf 8117414157133615939724) (lf 12953575607) (lf 57731139264581) (lf 3277117))) (node (node (node (lf 4765048839) (lf 136349106503696) (lf 4765048839) (lf 4765048839)) (lf 11879620745) (lf 15906611405) (lf 13503584177088541540430)) (node (node (lf 5570207763) (lf 1835104) (lf 5570207763) (lf 5570207763)) (lf 12953460911) (lf 122610110881991) (lf 68726792364093)) (node (lf 118209782145171) (lf 33539064504349) (lf 9298154428528259072156) (lf 3195149)) (node (lf 35736342732825) (lf 35738356162593) (lf 61029942616135) (lf 3227975))) (node (node (node (lf 1188963496369373188) (lf 139648178307096) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 7315267629) (lf 14027448463) (lf 62129856946281)) (node (node (lf 15944596496389) (lf 125358687682646) (lf 15944596496389) (lf 15944596496389)) (lf 3691421747) (lf 136904298930329) (lf 69826371108926)) (node (lf 720660063086346376) (lf 106115557187765) (lf 140202833862871) (lf 3293467)) (node (lf 15100813469) (lf 1153027620231053472) (lf 127558852591782) (lf 3293523)))) (node (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (lf 1315079681447600132) (lf 127007486173319) (lf 62129722662989)) (node (node (lf 112710479093893) (lf 125356405981236) (lf 112710479093893) (lf 112710479093893)) (lf 7449485359) (lf 123709085573265) (lf 811059)) (node (node (lf 99516071190661) (lf 138554572243056) (lf 99516071190661) (lf 99516071190661)) (lf 34638307680279) (lf 53332555767885) (lf 141304224751809)) (node (lf 51129505521685) (lf 35738356211759) (lf 53332488618016) (lf 3260715))) (node (node (node (lf 13221798021) (lf 83572547584016) (lf 13221798021) (lf 13221798021)) (lf 1324114368627269638) (lf 6241755205) (lf 1135039063399170220)) (node (node (lf 44533509529617) (lf 1572928) (lf 44533509529617) (lf 44533509529617)) (lf 16040452239) (lf 50583239802948) (lf 140754200363224)) (node (lf 10256777044238822162438) (lf 4228341811) (lf 139103322218715) (lf 3227907)) (node (lf 14966595739) (lf 17114341567) (lf 55531981545509) (lf 3244351))) (node (node (node (lf 11208302727) (lf 98966247473176) (lf 11208302727) (lf 11208302727)) (lf 1044931881714614408) (lf 5436465223) (lf 140203907735783)) (node (node (lf 3025491222364862709779) (lf 2031736) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132504104607919) (lf 999917878962077846) (lf 563017030879117372)) (node (lf 118209782145159) (lf 35738221977629) (lf 53332690001999) (lf 3293455)) (node (lf 53330676293661) (lf 35738289045536) (lf 56631493189671) (lf 3195211))) (node (node (node (lf 9731907717) (lf 1277980) (lf 9731907717) (lf 9731907717)) (lf 4094009357) (lf 16040845519) (lf 508967238281003088)) (node (node (lf 46730922074117) (lf 139652339056726) (lf 46730922074117) (lf 46730922074117)) (lf 3691405331) (lf 1117015867454570648) (lf 140754603065534)) (node (lf 972865490711134344) (lf 139100906021045) (lf 17114603743) (lf 3293473)) (node (lf 12953329809) (lf 46734412128261) (lf 66527500755045) (lf 3277149)))) (node (node (node (node (lf 2483134469) (lf 3211631) (lf 2483134469) (lf 2483134469)) (lf 15369347237) (lf 126457663250566) (lf 68726792429645)) (node (node (lf 1216014783430647814) (lf 139650057355316) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4228243471) (lf 132505178579089) (lf 2040037)) (node (lf 117108525670533) (lf 30239925518358) (lf 53332555702301) (lf 141303956250849)) (node (lf 3394471143134332092428) (lf 69823216672815) (lf 8302034753247350751392) (lf 3211569))) (node (node (node (lf 1543577607) (lf 105562780467216) (lf 1543577607) (lf 1543577607)) (lf 15503581351) (lf 6241755149) (lf 62129856897103)) (node (node (lf 6493974569610265067656) (lf 125357211287616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446959) (lf 50583239688212) (lf 8523833435)) (node (lf 10268893319) (lf 12819341499) (lf 123709890928845) (lf 3318163)) (node (lf 10403111055) (lf 12819292335) (lf 59930162274341) (lf 3350935))) (node (node (node (lf 13355835527) (lf 116558433779736) (lf 13355835527) (lf 13355835527)) (lf 385069) (lf 7449731143) (lf 140203907735727)) (node (node (lf 84672462880915) (lf 123159530176596) (lf 84672462880915) (lf 84672462880915)) (lf 16174686381) (lf 123709622509781) (lf 2089087)) (node (lf 144128933447761928) (lf 68723839311901) (lf 69825364418639) (lf 3326229)) (node (lf 53330676293649) (lf 141300197744829) (lf 468430992672604198) (lf 3342667))) (node (node (node (lf 1155085) (lf 125354795368476) (lf 1155085) (lf 1155085)) (lf 12685025453) (lf 1712209) (lf 508966138500743216)) (node (node (lf 46732801187861) (lf 136354475212896) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834773) (lf 8255152219) (lf 141304359002361)) (node (lf 1270064576834273307) (lf 139101174472885) (lf 140202699579599) (lf 3227941)) (node (lf 106113677893785) (lf 117111747289221) (lf 1621357445551800420) (lf 3244383)))) (node (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 181425459019852) (lf 13429788191944442740780)) (node (node (lf 11745239183) (lf 117659958689846) (lf 11745239183) (lf 11745239183)) (lf 12819243183) (lf 5839167571) (lf 2072789)) (node (lf 47830433718291) (lf 12752183446) (lf 68725718556701) (lf 9482770506747171700960)) (node (lf 103914386137229) (lf 106115691405495) (lf 9445746396616225063072) (lf 3227955))) (node (node (node (lf 2617368583) (lf 123154966773776) (lf 2617368583) (lf 2617368583)) (lf 127005875364007) (lf 15906513101) (lf 69826438291535)) (node (node (lf 7674638256168252833928) (lf 138551351017536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 51682885648454) (lf 2072701)) (node (lf 118207768879239) (lf 1548349) (lf 139103322218653) (lf 3211529)) (node (lf 999903581619568782) (lf 9371810785588751548590) (lf 486444291670442020) (lf 3293509))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (lf 12483674284) (lf 7449731087) (lf 1144046262788341934)) (node (node (lf 46730922074131) (lf 136353669906516) (lf 46730922074131) (lf 46730922074131)) (lf 16174817457) (lf 136903762043033) (lf 69826438225983)) (node (lf 17593863929864) (lf 68723570745373) (lf 123710025195735) (lf 3277079)) (node (lf 10625756967207516209168) (lf 869299194305052832) (lf 131407143297191) (lf 3342673))) (node (node (node (lf 9887797121270329483268) (lf 138548935098396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992653) (lf 62128917192781) (lf 9445818464107210014896)) (node (node (lf 86321931657363) (lf 131956697071716) (lf 86321931657363) (lf 86321931657363)) (lf 32988906012692) (lf 122060556427418) (lf 141304358969585)) (node (lf 14698127515) (lf 103915996946589) (lf 1843297) (lf 3211559)) (node (lf 123708011454621) (lf 56630687948871) (lf 16175145191) (lf 3342687))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24561ff854f097d 0x245e45285f1114d 0x45410f837f0611 0x45410c83089233) (w 0x247635886e49237 0x12ba48fc49f0981 0x248e36489218d12 0xe8e1d183ad04bd)) (q (w 0xbfa492c6890dc9 0x24a6173892781e2 0x562495c5770999 0x1dcc108492d81e2) (w 0x1c394872b125f 0x24ce09281589263 0xc5249ac6350dc5 0x158c21249378d16))) (q (q (w 0x1a4426049398ada 0x24f6083800c9277 0x12c249fc2e70629 0x4ec2684941893e) (w 0x404087800c9287 0x251e09b800c928b 0x3a417f49498262 0x1e0e40e87829297)) (q (w 0x253647c81f3117d 0x97a4a7c1ed02dd 0x5ba1d0c3a10756 0x16842e943ab83d6) (w 0x254e27288c292a3 0x231a4aac855119e 0x21544abc8cf09ce 0x256e41387ce92b3)))) (q (q (q (w 0x230a4aec3bd04bd 0x23124afc8c709c6 0x22d24b0c8c709ba 0x258e0b781ed0756) (w 0x22b24b2c68d097d 0xc6a4b3c3af074e 0xeec18f49698776 0x25b6460889912d7)) (q (w 0x13424b7c6b10dc1 0x1a2437049718ad2 0x12ca4bac4bf12e7 0x1ac43714977893e) (w 0x25ee109825e92f3 0x1ac44bec3910dc9 0x260611e805c92ff 0x6e24c1c5ef11e1))) (q (q (w 0x44c438498583c2 0xb4c12f498790d2 0x262e17383009313 0xa4e14b82930625) (w 0x6ea4c6c2df07d1 0xe241e7498f83c2 0x264e37b88d29323 0x230c089c113110d)) (q (w 0x265e31086d4932b 0x19fa39bc7370ec1 0x1a7c444476185be 0x1ff43ea49998d42) (w 0x266e12d841f0f22 0x221a4cec2390641 0x2686467899f8d36 0x25d622c845f12e9))))) (q (q (q (q (w 0xc224d1c2df07c1 0xe2418f49a58426 0x7ac1d783e6934f 0x96c39d87929353) (w 0x26ae11c831a8f27 0xebc0e049ad874e 0x26c611c805c935f 0x5a24a1c57b1285)) (q (w 0x208c3ae49b383c2 0x42c08688888ebb 0x18d43734987930e 0x14cc2a08424936b) (w 0x1d8e39d8762936f 0x1b524dcc27504bd 0x23124ddc5450c4a 0x26fe46789bd89be))) (q (q (w 0xc6a4e0c17b01ad 0xecc12f49c38466 0x271e2888864938b 0x22124e4c3a7063d) (w 0x9524e5c88d0406 0x15a426749cd85be 0x274635b86e4939f 0x10924e9c1eb02cd)) (q (w 0x1a4425949d58a6a 0x1e463c8825a93af 0x27660f6856f0b39 0x9524edc17f0375) (w 0xf9a4eec2d30426 0xb5c34249df85be 0x15bc4d749e18c4e 0x4d400649af83e6)))) (q (q (q (w 0x4cc00649e3827e 0xdf41f449e5827a 0x102c46249e783ee 0x14641ae86cc93d3) (w 0x27b62bd88d293d7 0x4444f7c1030019 0x27ce35886cc93e3 0x23724fac3910625)) (q (w 0x22c446c87190c1a 0x27de36686cb0a22 0x4244fcc0ff0019 0x27f6084817093f7) (w 0x205a4ffc69105fd 0x1924500c41f12b6 0x2816345897c9407 0x1cba503c55113ea))) (q (q (w 0xe0412f4a099046 0x28243e8436f86de 0xbf21c0c41f000e 0x208c3e84a0985ce) (w 0x283634385ba9417 0x13fa507c551097d 0xf3a29ac17f0a6a 0xb9c1894a118722)) (q (w 0xdc41c2825e9427 0x27562a289d486e3 0x7040dd833b077d 0x1ce639d8738877f) (w 0x1cee257868d0b71 0x285608a81050019 0x1b2250bc49f097d 0xe445094a198d62)))))) (q (q (q (q (q (w 0x144c07b84b09437 0x287e1cf83e2943b 0x1052510c57b0dd9 0x16c2bd8a2388d2) (w 0x228c30688a6944b 0x118c3148424944f 0x1bb2314c6830cfe 0x19f2512c5df144a)) (q (w 0x227213dc68304f6 0x9ec3184a298476 0x1a642754a2b8cfa 0x4942624a2d8d5e) (w 0x18543654a2f8aa2 0x28ce33586ca9463 0x227251aca071135 0x28de111823b1436))) (q (q (w 0xf9c51cc3790741 0xf8a51dc1e507d2 0xb4c12f83a106d2 0x28fe0f28a3b147b) (w 0x8dc4f58a4190e2 0x12142c64a438d62 0x28dc52188b0948b 0x238c34c869b1112)) (q (w 0x28f251bca250d32 0x3ac4344a3d83ca 0x291e50d889a9487 0x1cc43c6c78d04b5) (w 0x2332524c0070e5e 0x177430688af0ec2 0x21da3b0c60b0bbe 0x1a525c8b7147e)))) (q (q (q (w 0x292a397c7310e5e 0xd7452382370ec2 0x88c11d86c90d9a 0x267c46986b10a22) (w 0x1a4425847318d2e 0x10fc31847618602 0x6f2523c67f0d06 0x18344664a4b82fa)) (q (w 0x1cc451b4a4d9192 0xd443664731944a 0x293e3c98820946f 0x226a528c4310d91) (w 0x28dc4cf4a538476 0x97a52ac5110d62 0x5f40d34a57846e 0x296e078898a94b3))) (q (q (w 0x1b2252ec3f11191 0x23244668a5f8c1a 0xb741ef4a618d62 0x144438c8a6094c7) (w 0x1cc452a8697115e 0x298634582fe94ab 0x299651b835101e2 0xd44533c2e705fd)) (q (w 0x3c4457889b14d3 0x1c0c4694a6b910e 0x1a6c11d8a6b14db 0x1cc6398885514aa) (w 0x1b2252ac703115d 0x1b22535c4b10d12 0x14445354a6f8d16 0x29ce34385b894e3))))) (q (q (q (q (w 0x97a3e8c7d1083d 0xdb412f4a7586ce 0x29de436836d86fe 0x12bc53cc6890d99) (w 0x29f634a88d094f7 0x15d453fc17f09fd 0x2a0e28984b69503 0xc02542c0eb10dd)) (q (w 0x1c2c4664a8781e2 0x290e0788a429513 0x1ca4395873d00c9 0x121441c4a8b800e) (w 0x1cc63988a7c951b 0xcf2547c0830355 0x7244364a9182fa 0x1a2c3724a9383aa))) (q (q (w 0x1cac3948006952b 0x1cae0bd81bc8e53 0x12c254bc3a707bd 0x4942614a998a26) (w 0x2a76289858a9537 0x285a54fc1c90b15 0x1ac452f4aa18aa2 0x144407889409547)) (q (w 0x2a9e288858a954b 0x227a554c5490b15 0x5fc2124aab9436 0x19241c68a4e955b) (w 0x2abe37086e50532 0x230a558c2e7062d 0x1a4418b47318e62 0x3b40af4ab38986)))) (q (q (q (w 0x2ade0f283de956b 0x1cc255cc54909a1 0x5ec0d247318d32 0x2af623684149577) (w 0x1b3255fc0870175 0x2b0e17f8ac18d16 0x2702562c3890de9 0xed437a4ac7820e)) (q (w 0x2262565c25f1593 0xd5c3684acd8476 0x2b4603680b8959f 0x126a569c11b02cd) (w 0x110605e80b70882 0x88c55582231469 0x28d638788ae8937 0x2aae0b880711291))) (q (q (w 0x7840b54ad582d6 0x3dc17f4ad793f6 0x220256dc35d15b3 0x46c56d8a0f15ae) (w 0xb9c02d83fd0986 0x2b5a56ec6ab093e 0x27ec0f08aab9556 0x16c56e8adb10e6)) (q (w 0xb9c3558a7d0e62 0x27ec121817095bb 0xcfc1ae83df10e2 0x22c41c481eb13ee) (w 0x16c1118a070dca 0x154435886ab0d2e 0x281e34c88d511c6 0x281a56fc0d30375))))))) (q (q (q (q (q (q (w 0x281e53e873115ba 0x27da56ec6991185 0x1a5c1e0886f06ba 0x16c3558ad70d32) (w 0x2b8656d888093ef 0xb9c4fb88af12fa 0x25f602d86ab15ae 0x15244be86b115c1)) (q (w 0x16c09d84d115ae 0x281c56e82e70d56 0x8ec44d8a7d0e62 0x25f652786488d57) (w 0x27de30a835b0d95 0x256e20f895b0fe9 0x20c568455d8aba 0xe1e19c8386940f))) (q (q (w 0x2e414e82791595 0x70c13cc073017a 0x5ec038800c9597 0x46c0dd816715a3) (w 0x16c4fd83fd0986 0x118c2368acb1062 0x127c02d841508d2 0x75c0e781c3118a)) (q (w 0x2b5e15380a89597 0x344a4817b0375 0x11a4231846d140e 0x1aac2ef8aca940f) (w 0x7a413c4acb8e62 0x1054234846308da 0x1cc435585df00b6 0x2b86242858e84f3)))) (q (q (q (w 0x233453e85111072 0x1aac37f8acb04f2 0x2b2e1ae886c84f3 0x1aac3818279115d) (w 0x1c0c34c88b084f3 0x2af2571c2790d56 0x1a2425f4abd80b6 0x21c4503883a95cb)) (q (w 0x281e0e181cf03ae 0x7a441d82bf07a1 0x70408d8ab295cf 0x281c509838915ce) (w 0x88c34c88dd082a 0x2af41a8805b07fa 0x9e435586ff0e62 0x28a2503ca7d15c6))) (q (q (w 0x281e13c8a070d32 0x9e4503869911a9 0x250a13cc05b1446 0x1cc4355827909be) (w 0x75c2c74279933e 0x29d2503c4850d57 0x126c4454a2386e6 0x28a646983fd1542)) (q (w 0x28a44608aa11165 0x126c4714a2987fa 0x126e51488891162 0x14642c581c3037d) (w 0x235447188710aa2 0x28a628889f29113 0xce44448a7591a6 0x11b42348369066e))))) (q (q (q (q (w 0x7342c54889867e 0x20ec2a88ab38a32 0x29d446a88e310e2 0x9f413b825500e6) (w 0xcfc444825f06f2 0x7dc51e83e884ef 0x222c550889684fb 0x2a84439488986ba)) (q (w 0x230c53a88891102 0x1bb424d827704fa 0x1abc26f841508d2 0x16c1fe869b0d32) (w 0x29f439885df0bba 0x9de11d823704f2 0x234a13cc4e70d5d 0x11b4556427d944a))) (q (q (w 0x126e49c81c1037a 0x9f44698701118d 0x4e418f427d84ee 0x1cc628f86cc8bbb) (w 0x147c4a0488986ba 0x19fa51ec0f7144b 0x13aa55ec683087e 0x1a342e944eb8816)) (q (w 0x3ac4354ae38986 0x2ba60758a2495cf 0x1b82053c0a7037d 0x147c2584aeb8c6a) (w 0x2bbe2b284cc95db 0xc22578c55f0999 0x97a13ac3e904ea 0x224a579c36906f2)))) (q (q (q (w 0x15bc3784af58c9e 0x2be62d085d495ef 0x25b2398c6b10e61 0x16c190496d8236) (w 0x81c1844afb80b2 0x2bfe235866295fb 0x2c0631f86411335 0xf9a581c68d0bad)) (q (w 0xe945794b05859e 0x287a583c3e707d2 0xb6c167825f15e6 0x1a1c2e94a1f960e) (w 0x12d61f684b49613 0x1672585c48d0b39 0x15942ce4b0d8ad2 0x18343654b0f891a))) (q (q (w 0x5bc011816a9623 0x2c562fe86ae9627 0x42c1844b178e2e 0x2c6e14e83e69633) (w 0xf8c1f482d90741 0xe9416d825e963b 0x2c7e1f183e9073e 0x130a590c23f0639)) (q (w 0xe7c12f4b039606 0x2c961d4831c9647 0xc22593c4d709a1 0x692594c023004a) (w 0xa7c4dc4b2b82fa 0x2cb657e85c09373 0xf8a39cc739000d 0x288a597c33f0712)))))) (q (q (q (q (q (w 0x2c6c18e4b31859e 0x9041904b1b874a 0xf9c1d28a229667 0x27c0e04b3587d2) (w 0x27161dc89c4966f 0x167259cc51f0da1 0xa941904b3b88ee 0x159c26842a5863e)) (q (w 0x88c1c4831a967b 0x19c25a0c6e7167f 0xcfc57e4b438c6a 0x2d1631986f495fb) (w 0xedc18d82a70381 0xa7614e831a854f 0x21325a3c5a10bad 0x2d2619f83750e62))) (q (q (w 0xf9a5a5c3a9063d 0x97a5a6c1f30742 0x2bb25a7c37b06d6 0xa8c3774b5181ee) (w 0xa741f34b53969e 0xe9c18d429d874a 0x2d5e1ab886e96ab 0x282c3dd4b5991a2)) (q (w 0x184c505c3f5083e 0x4e44b54b5b8c1a 0x2b244ae86f096bb 0x2cc458f4b5f8c9e) (w 0xb6c1f44b35966a 0xed43784b6186e6 0x2bb44874b6384be 0x15456b4b6590f6)))) (q (q (q (w 0x26b60a489ac80ab 0x126a4b6c12512d9 0x7bc58e449b83ce 0x12d628d84b495af) (w 0x2d4a4bac55712e9 0x1cd40034b1d87b2 0x1cb639680068e6b 0x96a003c733000d)) (q (w 0x1e2c12d47338f12 0x96e3c7825a8f13 0xbca3c5c79f05e5 0x1e84179478f8f3a) (w 0xbce3d182f28f3b 0x107a3cfc7cd083d 0x1f4c20f47a18f9e 0x1f363ea841e8f47))) (q (q (w 0x12a220fc7d7083d 0x1f8c25447cf8fce 0x1f563f284a88fa7 0x12a23ebc7e90951) (w 0x20142d144a98fc2 0x1f8e40485a28fc3 0x168a3f2c8030b45 0x20042d147e7900e)) (q (w 0x1fa641486bc8b47 0x1af2400c82d0d79 0x20943a646bd9056 0x1d6641287588e9b) (w 0x1f0a3bec8250ef9 0x209439947c3904a 0x1e7e412879e8e67 0x168a254c8250951))))) (q (q (q (q (w 0x209c3a345a3904a 0x1dd641387748e8f 0x1e22396c8270e59 0x209c3c74789904e) (w 0x1e8641387a08f1f 0x1d023f2c8270fc9 0x208c3a947419046 0x1dde41187768ea7)) (q (w 0x1eea3c0c8230f01 0x208c3e347bb9046 0x200e411880c8f8f 0x1f4a3c5c8230f15) (w 0x208c3f047d39046 0x201640e881a8fc3 0x1e623dec81d0f79 0x20740034799903a))) (q (q (w 0x96e40e825a800f 0x1d0a3d1c81d0f45 0x1ff43a547438ffa 0x1d3e3fe874e8e97) (w 0x1d9a3aac7fd0ea9 0x1ff43b747678ffa 0x1efe3fe87be8edf 0x1f723e4c7fd0f91)) (q (w 0x1ff43f847dd8ffa 0x1fee3fe87fa8fe3 0x1f3239ac7fd0e69 0x1ff43e747cd8ffa) (w 0x1ed63db87b48f9f 0x1da23bdc7b70ef5 0x1edc3c347698f6e 0x1d163db87448f0f)))) (q (q (q (w 0x1eaa3abc7b70ead 0x1edc3b847ab8f6e 0xbce3db82f28ee3 0xc021e9c3d31639) (w 0xd4443f47b78d1e 0xba452447fd869e 0x8ec2f3480785d6 0x18d45a08af89013)) (q (w 0x206e4e2831e901b 0x19fa40ec34f07a1 0xf3a411c5ff0c9e 0x17cc4534825857e) (w 0x17cc46448279146 0x240c2f9890e9053 0x17bc2f989069057 0x2c761d786f0905b))) (q (q (w 0xeb41f34b418af6 0xf4e5a783d316a7 0xf8c16682d91645 0xe941f34b2387d2) (w 0x2c8c5a782cd16cf 0x2da61e983e29647 0x1b225b5c7b907e5 0xe025b6c5bb0d0e)) (q (w 0xbfa5b7c4a30942 0xb3412f4b7193ae 0x47439742d985b2 0x2dd61c483de96e7) (w 0x107a4e8c54d13a1 0x5d25bbc47908fe 0x1adc3704b798192 0x19ba5becb7716f7)))))))) (q (q (q (q (q (q (q (w 0x15345bd4b7f8c1e 0x2e061768a4896f7 0x35a29ac5730a69 0x2e0e082817b028a) (w 0x4bc5c2c0070ebd 0x1f34409861e970f 0x2e2e21884b69713 0x4745c6c2ef0629)) (q (w 0x2e460a689c8971f 0x15342c54b939152 0x1bc25cbc503172b 0x7c25b4b998af6) (w 0x2e7634883149737 0x1e9a5cfc5ab0d25 0x2e861b287a784b6 0x2e525d1c6fd1681))) (q (q (w 0x78c4364b958a0e 0x36c39a4837906e 0x168431a85d2974b 0x2ea62db8676974f) (w 0x1bc25d5c68b0625 0xebc1f24bad8dfa 0x1ed435c8398975f 0x26404380b69763)) (q (w 0x2ed623f858e9767 0x2dca5dbc45b0cdd 0x18d43374b738242 0x2eee288858e9773) (w 0x23645dec6b11621 0x1e941b04bbf91c2 0x2f0e1968bc18e66 0xfa41ef83a90e3d)))) (q (q (q (w 0x18342888b6c978b 0xe6c12d87b0978f 0x1b225e5c3271793 0xfea5e1c6d11786) (w 0x1b321fdc4450056 0x52c0064bcd8d6a 0xa3c3714bcf828a 0xa3c3734bd18516)) (q (w 0x203c30e4bd38516 0x2f5e1338bd58f3e 0xa2c1448bab17a1 0x2ebe3838bae9757) (w 0x2f66245879f0fb1 0x1bb230ec2670c39 0xeec3784bdb8df2 0x2f7e1d486f097bb))) (q (q (w 0xa2418c4be18e0e 0xca43494be38516 0x2f9e2d0869297cb 0x1cea5f4c2650da1) (w 0x2f325f5c61707da 0x7bc5d74bed868a 0x2ebe0f28bae97df 0x2be25f8c0450bad)) (q (w 0x16ea5f9c28f0512 0xfb45b74bf58b42 0x21fa5fbc4b1096e 0x2fc25fcc37706ea) (w 0xeec5cc4bf18086 0x1876216861c9733 0x1a0a5fdc57b1225 0x16842dc46838c9e))))) (q (q (q (q (w 0x226438988a697fb 0x10d42e04bff9156 0x36c2944c01885e 0x1e8c39787ef01be) (w 0xe6437140db8fa2 0x2f5e21a8bd69807 0x1b92602c7931029 0x22ea603c38d0d72)) (q (w 0x2442604c6f90dfa 0x302660488c10e26 0x243c45f87071225 0x10d42dc4c099812) (w 0x30362d08bf09817 0x154c2c684530dc1 0x30461c683cc981f 0x1b04609c5ad0d25))) (q (q (w 0x305e53986ca982b 0x2fa260cc431083d 0x193c3934be984ce 0xc8a60dc6f10dea) (w 0x15242674c1d829a 0x10a4216873a983f 0x307e1fe8c1e8e77 0x1b92058c0970161)) (q (w 0x1ae43714c218aa6 0x309632a86ec9847 0x1244328840b08e9 0x248a23ac5790142) (w 0x2c722bcc429085a 0x204c30d46518e0e 0x189c1424b1d8f9a 0xd545244285810e)))) (q (q (q (w 0x30461a28c10984f 0x178a614c393079d 0xe7211fc653047e 0x271437847b18f62) (w 0x30b6603899a9857 0xc52617c4a1095d 0xe8c3774a05940a 0xf92618c70705b6)) (q (w 0x1b22619c2e303de 0x2d8a61ac4af0b62 0x30de37886ed055a 0x30e62a9854d0f99) (w 0x30ee2a9854d0fa1 0x163a61ec14d12d5 0x14642c54c3f8902 0xb6c167825e9883))) (q (q (w 0x310e1ba830885b7 0x1b22622c4290b71 0xe445024c478d66 0x1bb41568660940b) (w 0x195451542ad8de2 0xb4404f80ba9893 0x2c861db8b2085a3 0x97a5f9cbf3079d)) (q (w 0x2b24625c2d70596 0x101a626c64f0d02 0x1efc4094c4f808e 0x74628c61b07ea) (w 0x248a629c4b104e2 0xc4a491c61707da 0xc5a62ac38f044e 0x1cd45b98c578452)))))) (q (q (q (q (q (w 0x174a62cc7910f1a 0x313262dc453089e 0x1bc0064c4d8bfe 0xaec1e84c5d80d2) (w 0x3186119831c98bf 0x83a631c5710999 0x3bc25b4c6584da 0x9f42f14c6787e2)) (q (w 0x1b2a634c6d70bc2 0x11ac20b4c6b86a2 0x14b42124c6d8bb6 0x7246204c6f8a6e) (w 0x1c3af812a98e3 0x1d7e0e78a9c800f 0x6f40dd82ab0151 0x31d631a896e98e7))) (q (q (w 0x9d263bc60d0ce1 0x9d638483a306e6 0x2d9a5b4c3a916d1 0x2c7c1b58b4f05b6) (w 0x2c7e280859885b7 0x105a618c64f1861 0x134c2b28c7980a2 0x4ec4b8456589a2)) (q (w 0x1834368497189ba 0x5042684c7b86a2 0x2da637e8b6898fb 0xb6a63fc6fd0ddd) (w 0x11a420b42db8e26 0x5ba640c4d309a2 0xe8c1f14c83826e 0x5c2643cb61190b)))) (q (q (q (w 0x30d2644c16b009a 0x1ee41fa4c358d62 0xde41ef4c8b8e52 0x178413b85e2991b) (w 0x424036816684ef 0xda416c8a3a991f 0x17e62fc82769923 0x1182649c63b0dc1)) (q (w 0x324456b4c9592ea 0x1bcc1518af295af 0x28ec0f283af07c6 0x325e38186f09923) (w 0x134a102c2051645 0xafc33a4b23829e 0xd545f483d09933 0x2e3c1138b809937))) (q (q (w 0x12c25c0c319062a 0x26e264ec4f309f2 0x26e61f483e30676 0x56264fc07113f9) (w 0x328e0e48ca181d2 0x2a0a652c1d502b1 0x28cc3714a8381d6 0x147c1ab89f29467)) (q (w 0x32a62a8875e994f 0x32ae37982af0381 0x166a3f4c25b0fd1 0x86c1844cad8932) (w 0x32c632786ec995f 0x1bca4a1c4d91285 0x1b52659c6550ad6 0xb7c4f34cb586fa))))) (q (q (q (q (w 0x32de16f89a893cf 0x7ac0b54cb98e0e 0x26e64dc83089977 0x32f632a857d0de5) (w 0xf8a65fc7770421 0x11a42694cc183d6 0x1cc0b3446989a2 0x102c4954cc383d2)) (q (w 0x331e1a883cc998b 0x3326273871b0d5d 0x332e159838907cd 0x3336266805909a1) (w 0x1352667c3511251 0x79c2cc4cd18296 0x33562a8897e99a7 0x291266bc34f05fd))) (q (q (w 0x103426a4cd983a6 0x33761d083de99b7 0x1a4a66fc35d05fd 0x71c1e64ce185ce) (w 0x339609b816699c7 0x25e266fc2e719bd 0xdd46574ce78c6a 0x7fc1ba81a499d3)) (q (w 0x4d408080d699d7 0x18be141862e99db 0x13fa677c3910795 0x7b42ce4cf18ac2) (w 0x33d6101859c99e7 0xc52518c3551461 0x33e61738cf78722 0x1ac43494cfb824a)))) (q (q (q (w 0x125c04480be99fb 0x33fe173894a892f 0xf32680c2070b85 0x4ec0b44d03839e) (w 0x341e20b84cc9a0b 0x34260fb810b0349 0xf32685c511095d 0x182c33b4d0d869e)) (q (w 0x344614a864a9a1f 0x5aa689c23b0641 0x7e40b34d1583da 0x60e0c1833c9a2f) (w 0x1c14210848d1891 0x346649d83169893 0x260268dc3b51521 0x198a4c0c4110132))) (q (q (w 0xb1c4c44d1d8546 0x194c165867e9313 0x130a165c6d506e2 0x13cc20f4d1f893e) (w 0xe5c4cd4d21886a 0xa541154d23872a 0x2d02692c5d30bae 0x3e439c4b418e12)) (q (w 0x144453d4d2781ca 0x2b7e0688ade9a53 0x1bba0c2c33b0309 0x24ec18a4d2b938a) (w 0xcdc12f4d2d824a 0x6c39c8d209a5f 0xbf436682ff0d96 0x34ce09c831a9a63))))))) (q (q (q (q (q (q (w 0x8601480210495 0xa601680230495 0x26ca403c80705fd 0x6140dd49b3826e) (w 0x34d635889ea830b 0x5aa69bc35b0d99 0x7c0034d3989d2 0xbfc18282e705d6)) (q (w 0x17ec4044d3b895a 0x34fe65f878c9a7b 0x349c6a0c4fb1001 0x173c34982ff123e) (w 0x9b43684d43893e 0x107c3c8851b1a8b 0x3e40728d270e6a 0x11546a182ff05fa))) (q (q (w 0x347c2e7869309f6 0x1fa26a1c91f093e 0x13ec6a1834d06a2 0x347c24f85cf0d26) (w 0x11cc33047e9923e 0x351417e42af855e 0x11c2614d4386b6 0x10226a2c129062e)) (q (w 0x1f3435e4d47889e 0x352e1d28c609a93 0x26722eec3890bb9 0xd5c1e64d4d829e) (w 0xedc18d4d4f838e 0x25ce4b984c09aa3 0x26026a9c64f0ddd 0x1e8c3ea498180d2)))) (q (q (q (w 0x355e109824c9aab 0x356635885510dc1 0x1b2a6adc5111281 0x7ac66e4d5d8c36) (w 0x288c1d18b049abf 0x277a582cc8716c2 0x11ac20a4c878752 0x1ac0b34d618bc6)) (q (w 0x17fc1294d63827a 0x359e0a984c49acb 0x31a26b4cd611011 0xa0c3164d6b8c9e) (w 0x143c5da462d8896 0x1943a28b76976b 0x35be35b86929adb 0x283a6b8c1490381))) (q (q (w 0x35ce607844f0d12 0x5c22fec5fd1ad5 0x189c36a4d6b80e2 0x189424986849aeb) (w 0x35de1be89ba8c4b 0x6ac25c86a307f5 0x35ee305867c9af3 0x18ba6bcc33f1af1)) (q (w 0x19b430e462f8896 0x19b637c8d528c3b 0x2d1a6bbc7131aed 0x17bc57c4b478bde) (w 0x30362f78c0c9afb 0x2602171c2e317dd 0xdd468449818296 0x2e9e2f68ba697df))))) (q (q (q (q (w 0x248a5fac5ef17e9 0x2c64049238a36 0x2c163838b049a13 0xb2a102c7150409) (w 0x146c5f542cb8bfe 0x1cee215873a97d7 0x107a2bcc51b0af1 0x2e926bfc5030a1e)) (q (w 0x18b40d540e781ce 0x15ac376462d8daa 0x8341804ba58cb2 0x360e37d86ec9b03) (w 0x204a656c7051959 0x13b42cc4d858fba 0x1cd431e87909b0f 0x1a2c17582e90dc2))) (q (q (w 0x362630885b70602 0x362e19383290625 0x56a6c6c06b0019 0x2d744894d8f824a) (w 0x13026c8c8651156 0x8e41284d93823e 0x2408c4d9580d6 0xffc1c040098016)) (q (w 0x247c25f811f1b2f 0x1e843fa855a9b33 0x367630785b89b37 0x367e09382ef062d) (w 0x368628d8a51095d 0x12bc366801d184d 0x1d4407d4c278962 0x4040b54da38e52)))) (q (q (q (w 0x80c0b84da5826a 0x26241f34da789c6 0x15f42ba84249b53 0x36b6154824a9b57) (w 0x23326d7c5190da1 0x4c40064db19052 0x36d652686d09b67 0x2c426dbc65b0de9)) (q (w 0x12144664a0d941a 0x49c0948da29b73 0x159c26a4dbb824a 0x124c29e859a9b7b) (w 0x13d427c85889b7f 0xa2414a86749b83 0x324e3448c929b87 0x2c926e2c3af15ed))) (q (q (w 0x99c5c44b258476 0x1f526e3c66f0cea 0xd543664dc989f2 0x317e0e88c5e9b97) (w 0x34ba053c3bd014d 0x68c0d282ab04fe 0x4b213fc1bd131e 0xaae18a83130086)) (q (w 0x133e0268051099d 0x16ec21886111335 0x1554370498f8b7a 0x24dc3714d2f8d6e) (w 0x373e3e584089b9b 0x266a6e8c3ef0965 0x249a6e9c5550aae 0x123c212492785d2)))))) (q (q (q (q (q (w 0x1bec5ee4dd5892a 0x1634215858a9baf 0x376e1a889f29bb3 0x3776300860511f9) (w 0x377e39a8785045d 0x266a6f0c7a30fdd 0x178a15dcbd90576 0x107a6f1c23b0bf6)) (q (w 0x1cc0b74de59a4e 0x1e041154de783ea 0x155c3734de98f1a 0x2fdc27b8d489bd7) (w 0x15443734bf78d26 0x37b6035816e9a93 0x37c64f28def801a 0x284a620c1cf1881))) (q (q (w 0x6aa6f9c227072e 0x9320d4c1a9035e 0x6aa0d7c253004a 0x5a2140c2830502) (w 0x148a267c13f099e 0x24c26fac79f0fd6 0x37de17e82ff0036 0x266c4bc82951425)) (q (w 0xd2428d85091a46 0x11443374df986b6 0x201a6fdc63b0dc2 0xc14091801304c6) (w 0x179a6fec15902be 0x368a6ffc23d0822 0x152c3e84e018186 0xa3c3244e038a9e)))) (q (q (q (w 0x147c07b8ac29c0b 0x38264e286f49c0f 0xc52705c34f15b1 0x1052706c2e7024a) (w 0x1f1c2044e0f80a2 0x10446684e118fa2 0x384e14a822e99a3 0x31da70ac1410641)) (q (w 0x3c40ad4c778c6a 0x386630a899a9c2f 0x17926d3c1111b4d 0x49468c4e1b87fa) (w 0x373e39c8dce9c3b 0x387e18b86911535 0x59a710c4a70d25 0x49c2604e238212))) (q (q (w 0x4d4081816c9c4b 0x38a60a0816e9c4f 0x28162a881251409 0xc4a715c4510701) (w 0x2e7454d4e2d952a 0x4e44a74b9d824a 0x9a413885ba9c5f 0x38ce09d81669c63)) (q (w 0x38d61a0834d0f25 0x299263bc5ed18ed 0x4a45814e378a22 0x7541e74b038806) (w 0x1acc28486c89c73 0x2bde1dd8af69c77 0x5a271ec1410635 0x105a63cc4d318f2))))) (q (q (q (q (w 0x18e44cd405b80b6 0x390635886ca9c7f 0x2c02721c39119cd 0xe9c60e4e458a0a) (w 0x1844307899a9c8f 0x392e02b84169c93 0x393607680dd18b1 0x1e32727c3a707cd)) (q (w 0x3741c04e5196e6 0x395617482fc9ca7 0x395e2a9863f0dc1 0x2a1c18080ed07e5) (w 0x15a426b85969cb3 0x397660687349cb7 0x30ba72dc5391cb5 0x4946924e5f8a12))) (q (q (w 0x39862d08c0d097a 0x2d1a563c143158d 0x3c45b84e638806 0x399e1c68c229ccb) (w 0x39a6307873b0ced 0xc72735c2950f25 0x146c3644e6d8446 0x1acc27986c89cdf)) (q (w 0x247c0a989409ce3 0x16342828b769ce7 0x48c39c4e758b16 0xd243654e77823e) (w 0x16dc17e4e798d6a 0x39f6132899a9cf7 0xf2a73fc0590829 0xfac4bb4e81857a)))) (q (q (q (w 0x3a160ea8cc69d07 0x47c09180150e71 0xe470f4e8782be 0x5da70fc1250076) (w 0x1e243bf41778662 0x3a2621586768663 0x19ba745c3890799 0x3a3630986c90856)) (q (w 0x2c9a747c60d0cdd 0xcc41174e91829a 0xe4c1c687908663 0x18d458489349d27) (w 0x2c266068d1e926b 0x107a74ac49f1b41 0x14fc65a4e9788ae 0x88c18c4cb58e2a))) (q (q (w 0x3a6e38489a89d33 0x175274ec10b1a71 0x18d45758e9f8d0e 0x42c08d8d389d43) (w 0x1c47114ea3923e 0x30fe28a8c3e9d4b 0x1e32753c54b083d 0x8a45814ea98716)) (q (w 0xa4414c85d49607 0x3ab6088816c9d57 0x59a5c2cb850555 0x9c433b4eaf80e2) (w 0x382c3488a1c9d63 0x26ce27489b29d67 0x19d275ac0f90e5d 0x209275bc45b08a2))))))))) (q (q (q (q (q (q (q (q (w 0x1147004eb983a2 0x375e2b78dd69d77 0x3af61e7818d0795 0x130a75fc6fb0de1) (w 0x3b0673b87390806 0x3b0e2bc86130ced 0x1e7419783290795 0x1a4c3618bf49d8b)) (q (w 0x1ea47628365041e 0x1cd41938e310ef2 0x54c60683cf07a2 0x302c25743658b42) (w 0x13dc34946c387da 0x3b1622b896e9817 0x2c22763c557097e 0x7440324b098806))) (q (q (w 0x1e8c3f785269d93 0x32743f985269d97 0x10bc26184bf1cee 0x3b3624f84b10966) (w 0x12fa767c41d0a4d 0x18347654ed19a8e 0x18d45a183ff1a5e 0x15bc6564b43974e)) (q (w 0x142435986cc995b 0x113c28187d09da7 0x163425f8dd90b16 0x18643654ed5893e) (w 0x3b661c78b809daf 0x22044358b4b10d9 0x22646eb88c09db7 0xcbc3ce4edd916a)))) (q (q (q (w 0x22ac4e488be9dbf 0x14c429e84249dc3 0x1fac22a879e9dc7 0x10bc64e85271d9a) (w 0x3b3624f84b10966 0x564772ce771afd 0x127c25885830a9e 0x7140bb80ce9dcf)) (q (w 0x1ce40328b8f05de 0x387c20f87690e8a 0x363c64e842f07e2 0x115425884b31266) (w 0x49448f849f1536 0x1c5429f8d869dd3 0xebc5d64eeb83fe 0x348c7188ed69ddb))) (q (q (w 0x1fac2934eef8aaa 0x203c35a8d5c9de3 0x14243cf899b1abb 0x3bd635a86ca9de7) (w 0x1a4a77bcb551155 0x3bcc77845cd8b9a 0xc8444c4ef18f3e 0x3be61c886e29de7)) (q (w 0x282a77dc0151915 0x130c0ad8455002a 0x3bfe00a815e9dfb 0x12cc2588ee70b06) (w 0x327477e4ee7893e 0x12c4259842f123e 0x174418c4f01893e 0x1b1c1824f039b9a))))) (q (q (q (q (w 0x1e9e3d383629e0b 0xe62783c1910609 0x25bc48e83270532 0x1cd43ce4f0993e6) (w 0x1ac474a841e9e17 0x163a786c5550aae 0x82c1824f0f83aa 0x13dc74b4f11869a)) (q (w 0x1cd474986e50dce 0x3c41f88f111cee 0x3a5e091811f085e 0x56c0ac803b1d91) (w 0x3b263a28e770986 0xbac2d08cfd1d99 0x19439c8409038a 0x130c0ad81590076))) (q (q (w 0x1f443a28e770f8e 0x12c42178557083e 0x3c425983f1193a 0x1c246c34f13893e) (w 0x107c3da83989e2b 0xd5476b4f178532 0x2f9e5f384089daf 0x1f4439c87c70196)) (q (w 0x25bc3588457083e 0x375c4284f19808a 0x3c763828d869e37 0x3c7e44d8dd711a5) (w 0x226a790c29915f1 0x172c3494f2396ba 0x107427b8d2f0812 0x3c9e5ae88a09e4b)))) (q (q (q (w 0x14244cd83451de1 0x3ca61a28ef49de3 0x3cae1bb871507d1 0x80c7958e9b1225) (w 0x3cae19686929d37 0x2192796c4571c21 0x3cc64278f2f8d42 0x2cfe7508b3f1369)) (q (w 0x3cce1cf83a504bd 0x14741c04f35863e 0x20e279bc0f50a16 0x32b60fc88cd195a) (w 0x3ce622784570cdd 0x115c79dc6b7083d 0x3b2a79ec6e70dca 0x1b9437386b708ae))) (q (q (w 0x3d061d383e29e7f 0x1e327a1c63d0dcd 0x3d1648e835b072e 0x1a7a3c09900b9) (w 0x1f327a4c0c301ea 0x2a543708edf08ae 0xc9c3724edf8d16 0x113c2c64f4b8d72)) (q (w 0x1fbc3de83f49e9b 0x1f9a3dec42f0a4e 0xffc2d147ef8f9a 0x1a4c1fa8a0b0f72) (w 0x1ef621787bd0d8a 0x1f427a7c7e70d25 0x21ba7a8c51b0a12 0x39527a9c8c70a7e)))))) (q (q (q (q (q (w 0x10647674e558692 0x12cc2178c8a9d9f 0xcb44004f558962 0xa5c04b44f789ee) (w 0x3d5e35088f8812f 0xccc3494f59911a 0x7475d4f5b8626 0x127c48f84af097e)) (q (w 0x1bec37c88f49d77 0x23fc37c8bdc9ebb 0x22827afc69d1146 0x79c6c34f6197ba) (w 0x3d9621886769ec7 0x3a2676584351d11 0x3a227b0cf6111f5 0x107a744ceb709e6))) (q (q (w 0x2eb27b2cb771eca 0x1c5447d4bad8752 0x1bf437d88b49ecf 0x3da47b388c09ed3) (w 0x33e09380ce9ecf 0x3d827b4cd8710b5 0x153c2ab88f91ece 0x18d47a74f678a92)) (q (w 0x1efc3bc4f4f8db2 0x3c9c42d47bf87ea 0x220c5ef88849ed7 0x38c79b4f6d912e) (w 0x221437e8f6c9e6f 0x49c5c64f6d912e 0x3dbe00e8dce971b 0x9d6101827507c5)))) (q (q (q (w 0x3d6a7b8c2ed0d25 0x3bb444b4f5b85da 0x10a42c74f73910a 0x368c39c81cf083e) (w 0xbb47954f75803a 0x3dde06180069e57 0x288a7bcca230611 0xebc37983e30cb6)) (q (w 0xa8c5114f7b8e12 0x1c24101827507ce 0xa8e35a8f7084eb 0x216a7b8c01d1415) (w 0x23d27bec1eb03e6 0x21d27bfc8a117c2 0x1bca7c0c1f70406 0x1c7459a427584ea))) (q (q (w 0x23ea7c1c87b166b 0xacc1ef4f6b9ed6 0x3e1e3848c909f0b 0x3e264358b5d1101) (w 0xf427c5c4551b35 0xe3c3c84f8d83b6 0x2db457e86d09f1f 0x28641798b9e95fb)) (q (w 0x22d47bf88fa85e7 0x3e4632788a69eff 0x2e7a7c9ce3106c1 0xdd41f146c18d82) (w 0x21843828f68973f 0x3dcc44a4f9590ce 0x244c7bd89089ee7 0x3db444a4f7b91f2))))) (q (q (q (q (w 0x3c6e78d88669edb 0x3de257acaf51121 0x50c119800d0432 0x26b45a5831d01b2) (w 0x219442883a71ab6 0x3b0420f4f7990a6 0x12c425780df07da 0x241a7cbc49f18ce)) (q (w 0x3e6645288b917c2 0x20dc0f781e51061 0x20d41ba82e2906f 0x22bc59288a710d6) (w 0x9a410742e39f32 0x3e6e3068bc70da2 0x22fc4558b251211 0x5740e982e31f36))) (q (q (w 0x1cbc73b84c30076 0xfb43e8841f0eee 0x12bc7cb80eb01be 0x152424f8c670962) (w 0x3de42a5854f05ea 0x8ec7cb890a85c7 0x22b446083a7063a 0x152c2a782e310ce)) (q (w 0x268c32b8a2285c7 0x3e6c43087070de6 0xfc41f687d10eee 0x219c43283af1a16) (w 0x16ea4d1c2f510a6 0x1b34107867517aa 0x3e4c12b828b0532 0x1a3c176839b0b0a)))) (q (q (q (w 0x1ddc3da87ab0d16 0x107c6a2831902ba 0x3844023803b0fa2 0x12bc7cb8a9b07da) (w 0x49477380eb01de 0x153c2a582e31346 0xb8e17a8549093e 0xebc58d8a2307c5)) (q (w 0x3dac4288f7d0e12 0x25424d1c85310ce 0xfb46cd845508b6 0x2e7a58dc49f095e) (w 0x2f560f38709075e 0x2e7a779cacd1de5 0x3bcc384896703ca 0x3b6c7478f7f1f32))) (q (q (w 0x2e7e075811b1dc2 0x259c5928f910de5 0x3b6e1dd831c9d1f 0x130a779c94d1ef5) (w 0x1154228845b173e 0x12c425783ed1b36 0x2e7e2a4849f1636 0x3c2c3c282590455)) (q (w 0x25442ea84030e6a 0x398c785422b8b42 0x8ac3258259052a 0x12c40628ec11042) (w 0x168424f869318ce 0x168411586928c97 0x398e16f8e4e8457 0x23e27b5c2f50c95))))))) (q (q (q (q (q (q (w 0x259c379870914be 0x3de452f88be9ef3 0x12c4062822b0c66 0x168424f869318ce) (w 0xf8c1638a228457 0xbd41158f6a9ef3 0x3a3e3848e8e8457 0x3a3c44c8acd1db5)) (q (w 0x22fa747cf7f1f32 0x8ac7478a5f1de6 0x15245cf841d09f6 0x22041038c428457) (w 0x250406c80eb16da 0x7cc59a89110c1a 0x244c45688fb1182 0x8ae17189a30456))) (q (q (w 0x1c244d1cf7907cd 0x216c7be8b9f875e 0x21fa621c85310ce 0x3c825eac8f917aa) (w 0x18645c08791061a 0xbb43d28f930d9e 0x100c34987290e6a 0x23d2186c1250b42)) (q (w 0x268c367c7090e0e 0x57418c81c30712 0xc346e78e1f008e 0x319c09282f517aa) (w 0x12c406f80eb1536 0x22fa4d1c8af093e 0x3ac4d18a5f17aa 0x26324d1c49f0962)))) (q (q (q (w 0x7cc1ba89110e3a 0x23ec460888114be 0x366c27d89a31226 0x2a6c07583ed08aa) (w 0x8ac62184b1095e 0x1cba115c49f05c6 0x130c07a80e30806 0x127c5f584b10fa2)) (q (w 0x268e17d86d085c7 0x1c1c4308bc70c1a 0x356c07b884d1922 0x277a747c865109e) (w 0x290c44981e50e0e 0x1ddc7cd49df81e2 0x225468583ed1c06 0x3b9c07880ef13be))) (q (q (w 0x152424f89671d1e 0x35146f249df8456 0x342c6ad82e707da 0x379624f8865109e) (w 0x1a3c1768f930d99 0x38443d58d450d16 0x2fac68f841f1f2e 0x49407880eb112a)) (q (w 0x153c24f8de51dce 0x3c47734e8f8a96 0x3a3c4ef888510a6 0x1c245ef49df8456) (w 0x2232747c85b10a2 0x25040788a431f0e 0x14c42124e8f9d1e 0x21847ca8dbf0caa))))) (q (q (q (q (w 0x11442ad4edb90b6 0x3b6c306866f1ce2 0x2d44693884d0ffe 0x1bcc6a286330962) (w 0x3df41d7870905ce 0x12ac432885b109e 0x1524354849f0976 0x297c1868af49db7)) (q (w 0xebc38484fb0de6 0x115444a888d1b36 0x3c407580df07da 0x319c25884af1536) (w 0x152424f8e8f1db6 0x12c2186c9df0456 0x221442989df81e2 0x225c4ef886695eb))) (q (q (w 0x3b6e1638af29d1f 0xea438483e707c6 0x220c4468ef383fe 0x3a3a790c0f11486) (w 0x127c1158af5061a 0x186435a87928457 0x288c36886cd050e 0x3410c8309067e)) (q (w 0x7ac69c8131026e 0x12ac68583ed083e 0x15fc354849f0976 0x302465b890e861b) (w 0x3e6c468430d861a 0xfc41f68e030eee 0x127c06c830d095e 0x8ac2a5854f05ea)))) (q (q (q (w 0x2c1447a430d9282 0x9d61d782749813 0x5447be86cf1812 0x2bf63068afc9813) (w 0x3a6c1d787091ef1 0x3df46048afd11f2 0x3644a04c0982a2 0x8ac2a4830d1812)) (q (w 0x30261738d44861b 0x21ea74dc7071199 0x324644980f71922 0x152474d8cb7996e) (w 0x2f1c4d18f9a9d37 0x380c3bb88d10c1a 0x3a6c25783f107da 0x2504186822b093e))) (q (q (w 0x32de3678cb69d37 0x39c46cd8451176d 0xfb44688bb78c1a 0x152424f8cb7095e) (w 0x25041158e9b061a 0x3024693422b915e 0xb7c5b08b4c861b 0x8ac4694cb78e3a)) (q (w 0xfa41b983a28457 0x288c6424e9b87ce 0x321674d82c705a6 0x21ea4d1c9a316d9) (w 0x218465780eb06ea 0x282a74dc0d911fe 0x6345e14f6b976a 0x1b443378be9051e)))))) (q (q (q (q (q (w 0x745058b5b1d86 0x2fa67b585851787 0x742a5854f05ea 0x21da761c49f1a16) (w 0x21740758c8503ca 0x3b0c74d87070d4a 0x32bc0758bf89d37 0x36474d890310ca)) (q (w 0x241274dc49f0962 0x8ac74d8ec38d4a 0x7940f988749d37 0x23c467488749ef3) (w 0x310c0758f79173e 0xdd44404ce981b2 0x219c48280eb195e 0x3a6c1158ce901b2))) (q (q (w 0x195c5794ce99282 0x1c1c16f86f3175e 0x2a444c44e9b875e 0x7941d78bc51523) (w 0x1ad42188e18978b 0x2bcc36686d1050e 0xc347b24f7b867e 0xf7c5e282b310a2)) (q (w 0x127c685857f0d52 0x3dc42681e5075e 0x21847bd886110ca 0x342c07b884d1d36) (w 0x2f1624f8865109e 0x342c74d8be91125 0x290c07780f1112a 0x127c2a7854b178a)))) (q (q (q (w 0x3e1c42d4bc58a92 0x3dc426849f1d1e 0x3a3c5e28549109e 0x2fa61158ce9093e) (w 0x3dea74dc5491d35 0xe8a7bdc33f1da6 0x3dfe1f183e905a6 0x115474d88931ef6)) (q (w 0x1c240ff84af1536 0x3c840788895111a 0x8ac5e28be91486 0x250424f8ce91d1e) (w 0x2fa635288fe978b 0x127c2578bc31205 0x747b585850d4a 0x127c2a7854b095e))) (q (q (w 0x1c2413a4bc385ea 0x33a635288f084eb 0x152406c82751786 0x9d465c8be884eb) (w 0x7dc54883de84eb 0x10c45054a91875e 0x342c548833f0da2 0x243c24f854f0a96)) (q (w 0x2f0c3678c909787 0x224c07b80f910f6 0x350c6fb46cf8a92 0x272c07b8f809787) (w 0x9d465c86ce9397 0x2b52367c22b178a 0x70c06c84ab09d2 0x324615c81d897d3))))) (q (q (q (q (w 0x12bc00e8be91ed5 0x12ec2bf854f0a96 0x8ac5e286a9093e 0x2a4443a46cf8d9e) (w 0x21ba548cf7f0e12 0x46c0b584e91f0e 0x10c46cd84550986 0x12bc36686d109f6)) (q (w 0xcfc35484bb0956 0x2a4624f85491522 0x2a4447c8f8710fd 0x272c44380f70a92) (w 0x36411582750d9e 0x188c2e1422b978a 0x234a13ac603042e 0x8ae45789410456))) (q (q (w 0x1b3e3b68c910f19 0x272e20c841b0ab5 0x12ac4468eeb1485 0x2f164c483de9523) (w 0x8ae11585491dd9 0x26225f4c0f11521 0x7ac4d48f7f06d6 0xe8c6d44c918dfa)) (q (w 0x1bf41e98f7e9d37 0x3c8610b825487a7 0xdac5a7898916cd 0x8ac4694b679e82) (w 0x19e4316422b915e 0x166c36a869d1b06 0x2940c281c08c5b 0x313445240a5826e)))) (q (q (q (w 0x228c5b68f970c16 0x21420c2c8ab10a2 0xcf233cc88301e2 0x6b640d825f035a) (w 0x21745b6cb0910bd 0x306c44380f11a4e 0x3b02626c6a90782 0x127c427889101be)) (q (w 0xc3624f830c9ed7 0x2dcc0ae8e1f0e5d 0x19e4186884f01be 0x1cbc0948be29ef7) (w 0x3e1e1c78b8d079e 0x23447c8cc9b0f21 0x195c12f83251f33 0xf0435487270dea))) (q (q (w 0x35141768792864b 0xf3c1e6872f04ca 0x3e1c1928389171a 0x1614701841f0f9a) (w 0x153c2bf85490852 0xc9624f84af0a96 0x282a7cdcf0f10a9 0x1bd431988cb15f2)) (q (w 0x3e7618e82230476 0x10a41928185138a 0x81c1098f9b08ee 0x153c2a483090d4a) (w 0x12bc00e80d90a96 0xf043938941093e 0x107a0c2c57f0d52 0x10a42c28e031ef6)))))))) (q (q (q (q (q (q (q (w 0xc9600e854b0a9e 0x302407282e71785 0x21946f2884f06a2 0x153c33c83251e1e) (w 0x127c25789410a96 0x282c2d28c4c864b 0x3e6c214841f003a 0x153c2a483250776)) (q (w 0x250424f84af0a96 0xe2c7cc4bc38afe 0x250400e8f87079a 0x127c25784290f9a) (w 0x3a2c2148f9c989b 0x16147018c4d1136 0x6147cd833f0852 0x152c2a785491786))) (q (q (w 0x250424f84af003a 0x2f0e5f68f90830b 0x2f0c4684c4d9f0e 0x7444d8de59f0e) (w 0x3dee5f88d249d17 0x380c3e68b5d1d15 0x152c2a784290b0a 0x61424f84af1282)) (q (w 0x1af430c86d09f23 0x173c3c88f710d26 0xe3c1c583c5045e 0x141778b8d1b3e) (w 0x1f343a9878101f6 0x742a5854f1c06 0xfb446442ef839e 0x86404180309f33)))) (q (q (q (w 0x3e641778f229f37 0x1a9469c811b0986 0xbd47c8858f0386 0x12bc06c84bb0956) (w 0x15fc3548941093e 0x3e46115818502a2 0xf327cec5b70421 0x3e7e5e183d10516)) (q (w 0x220c4558fa186a2 0x3e1c5e188949f47 0x12bc00e8fa3061a 0x1f345ae8941093e) (w 0x10a42c28e03083e 0x127c257854b0a9e 0x1cc27481709787 0x3e1e06c84ab106a))) (q (q (w 0xbbe6dd82ef0985 0x12ec20f8f87061a 0x152c2a7857f0d52 0x54424f84af003a) (w 0x3e1e0eb81cf0386 0x22ac7d1c3510da1 0xf1449b4fa59106 0x36ec7d3ce950da2)) (q (w 0x12bc218801d112a 0x3e8c4684fa9893e 0x3e1c2188fa51f52 0x2d740e7849f095e) (w 0x25047c88bc30b1e 0xbba0c2c22b030a 0xec26142ef839e 0x37c73b815d0e72))))) (q (q (q (q (w 0x31327c8c49f03aa 0x21944288fab85de 0x380c20f87cd1f22 0x12bc00e854b0a9e) (w 0x1a9442e4fad893e 0x3ebe1f684291e1e 0x15247d78bdd1f59 0x8ac4a0849f095e)) (q (w 0x12ba7d6c2f5030a 0x3a2e4a0849f1d16 0x4dc0398f9b0019 0x34e47c488350262) (w 0x3a2c0e181cf03ae 0x15fc35484bb0956 0x12bc1f5894101b2 0x746f24e8b893e))) (q (q (w 0xbbc4a0849f095e 0x153c70187cd1d16 0x127c257801d0a96 0x54417a822b1282) (w 0x1a9445142ef9f5a 0x12bc2188fa69bcb 0x37944688e8b893e 0x163c0e18d390236)) (q (w 0x12ac17783ed0852 0x3642bf86a90976 0x127c11584af1282 0xbbe7d68b5d1f5a) (w 0x1fa27c4c68b05f9 0xc5c7b7838f0716 0x330c08d84c3127e 0x30241738fa31092)))) (q (q (q (w 0x10c47d28fa901ca 0x163c0e781d71f0e 0x3642a783251786 0x127c257894105de) (w 0x6142a48bdd0456 0x219451b884e830b 0x3e44214841e85df 0x127c257801d1e1e)) (q (w 0x1f347d543259282 0x742a5854f1c06 0x1fa41f68ec28fd3 0x244c24f84af05ea) (w 0xc3460c8fa28fd3 0x244c45687e9112e 0x127c2578941030a 0x8ac2a7854b064a))) (q (q (w 0xb8c6068f748fd3 0x784485888101c6 0x4e44828d391a26 0x36440c288670d4a) (w 0x1aa425d84ab05ea 0x12bc4a080d90afe 0x153c2a58325093e 0x38e3f4830b0456)) (q (w 0x3e8466181d71095 0x219c48988970272 0x152c19280d9030a 0x250407187e90a9e) (w 0x10c47d147e98456 0x1fa448988970f9a 0x152c25780e3030a 0x38e115849f0a9e)))))) (q (q (q (q (q (w 0x226c0c2ca9b10a9 0x127c0718d9b08aa 0x1c145af88a48fd3 0x37945138afd0c96) (w 0x86c17a88a110a2 0x1b3419f83090426 0x373a51bc94101b2 0x2fb470f8c271db2)) (q (w 0x2d7e24f84c31b96 0xc640238b811b9d 0x2d7e5af815d078a 0x36ec261885501be) (w 0x1b346e58357146e 0x38c11585491ce2 0x127c257801d05ea 0x1fa427d841d1282))) (q (q (w 0x1cc41c47e991a2 0x70c5c0c167146f 0xd5c39a8f9f0396 0x46c0618dbb0252) (w 0x36417a84550986 0x250424f84af003a 0x1ccc1c783189787 0x3ec6d18751008e)) (q (w 0x173c3c987e29833 0x367c349838f0b56 0x130c60c80c5171a 0x3b4c6e583571b76) (w 0x2f0c6cd84fb1ce2 0x38c1158bed1136 0x127c257801d05ea 0x23445e1c1511282)))) (q (q (q (w 0x1fec62647e98fd2 0x36ec2ad8e8b0fee 0x106400e86d106ae 0x127c25784310836) (w 0xbd46f288d11833 0x313624f84af07da 0x13ec7698dcb16bd 0x2a6c09284551b36)) (q (w 0x22b45e1886701be 0x8ac62687e91226 0x127c257801d01c6 0x17ec45247e99282) (w 0x115422d85c30ba6 0x81c2db8d9b1146 0x3b4c345868705fa 0x3e941a8860b0d9a))) (q (q (w 0x12bc1f580e31106 0x2d7e24f822b0fd2 0x350c17e85b71bed 0x30241738fa306a2) (w 0x127c25784b101ca 0x1fa45af88871787 0x3e8c60c4b5f8456 0x38c5af84311f4a)) (q (w 0x8ac3f484af0962 0x98c1e547e9893e 0x8ba5afc2fd1bee 0xc5c1c78c198b9e) (w 0x1e42626c4bd062a 0x23426d1c341069a 0x25ac48547e98fd2 0x344c3e083f51636))))) (q (q (q (q (w 0x1154261811b1cee 0x12bc00e80e31b36 0x242e3f48941093e 0x1c14319866f11fd) (w 0xc241098c2b1c12 0x241447886d1067e 0x242c1f684290862 0x38c2a486a510aa)) (q (w 0x127c257894101b2 0x2464615490b8fd2 0x3040fc8d63001a 0xbd406c80fb10de) (w 0x32c44654b1b82a2 0x23343828b1b05c6 0x12f420f8757118e 0x74071854908aa))) (q (q (w 0x2bf424f890b095e 0xb8e3f4894101b2 0xc841118b471195 0xb8c261811b1a26) (w 0xb8e46987e9093e 0x1a941718b5d1209 0x2322171c90b0fd2 0x2c6e1f6890b8d4a)) (q (w 0xb8e24f84af05c6 0x5741e283c90535 0x191c023803b0082 0x48c40c878d0986) (w 0x16ac3498f0b0f16 0x2fb406c8afd0c96 0xbd424f84af003a 0x250406f8dcb0d9a)))) (q (q (q (w 0x5240a1800c8c8f 0x191c482896b0c97 0xc2418588550432 0x364366833f0d4a) (w 0x2d7446946479282 0x13ec73886471033 0x8ac3f482e3083a 0x216c078888c85c7)) (q (w 0x3e8c1a88e7a8c8f 0x3826177884f0d16 0x22441dd823b0645 0x116c26189510236) (w 0x38240788d9b08aa 0x250425780e307da 0x127c1718e8f0456 0x17ec42f4e098fd2))) (q (q (w 0x116c10385d30b86 0x366c30582fd08aa 0x1a2c3438fa306a2 0x38c177884f10ba) (w 0x127c11584af07d6 0x322a73dce0905c6 0x366c22a84c30246 0x740718e7b01be)) (q (w 0x38244a0849f095e 0x3a2e3ff89ca9cf7 0x3b0e1fe8d3d1ed6 0x3b0c2618e771d15) (w 0x10c47d1884f111e 0x1fa40718e091cf6 0x250424f84af003a 0x221a071c2e30456))))))) (q (q (q (q (q (q (w 0x13ec1778e0981e2 0xb8c115894101c6 0x39ee7c486cc81c7 0x3e8c1a88e8b8b6e) (w 0x2d7444b4ec3910e 0x38e3f480e305c6 0x350c17e87bf0421 0xd4421886cd0d16)) (q (w 0xb8c76180e31f46 0x127c4a084af003a 0xdb448d40e38456 0x5240a18233001a) (w 0xb8e1dd896b063a 0x38c46847e990fe 0x153c2a5832481c7 0x3b0e35080e2864b))) (q (q (w 0x3b6630186210b85 0x31341c586bd0d25 0x140628b8d0986 0x16f2626c0fb1b76) (w 0xef46554f0f8b42 0x3dae19288549957 0x224e43080f11125 0x290c42680f7109d)) (q (w 0x14fc37d8f629edf 0x152435484bb0956 0x21727b1c6471ede 0x3d8a7bac88f01e2) (w 0x3b0c2588e8f1ed6 0x3d8e071849f0456 0x326dbc3bd1b6d 0x5f40bd825f011a)))) (q (q (q (w 0x32046c1ab034a 0x694041817b1366 0x31324d9c1e10356 0x107c3a98781061a) (w 0x153c24f8e030f9a 0x1afc0c38f990a96 0x127c25884af003a 0x38c7b1889b02a2)) (q (w 0xc344434f6b8456 0x12c425783ed083e 0x152c2a7849f1d86 0x223c75988769f0f) (w 0x3b0c44d8f6b1f0e 0x1a74071488f8456 0x3acc437488f911e 0x8bc7ad878c9ed7))) (q (q (w 0x254415b82bd0b56 0x114422d8eb70cde 0xa543384f8788aa 0x1e341c782b71426) (w 0x16bc17e8341069a 0x366c27d86930b56 0x8ba7c3c2e71f0e 0x3d6c22a845b12a2)) (q (w 0x13ec35e8d9b04b2 0x18b235ec7850d26 0x3e1c7ae88c71ea6 0x1af42d782fd067e) (w 0x36407186bf0a92 0x1ffc4e5872f030e 0x302439a8785061a 0x12c407284af003a))))) (q (q (q (q (w 0x226c17381e1093e 0xfd47b1888f0456 0xc343e087ff1396 0x12c4257801d110e) (w 0x226c447849f1d86 0x223e07b886e8d7b 0x12c435e89cb910e 0x193235ec49f1d86)) (q (w 0x2d8a326c66f056e 0x7b443a4f5b9956 0x1af44694f6383c2 0x97c04884248d7b) (w 0x6ac0d2817d02fe 0x36dc32c837113aa 0x3e1e5ae885493ab 0x7a44184325864a))) (q (q (w 0xdc46ba4f9983c2 0x191c449853f138a 0x1bc41dc84b11ede 0x20ca6bac49f1eba) (w 0xdc475c862d03fa 0x20ce37d853f109e 0x70c0fe8825105d 0x20cc07883710c5a)) (q (w 0x1bec37883890772 0x3647b786470a7e 0xc945ae8d751282 0x3b0c071822b0a92) (w 0x78469c422b8d7a 0x32192c57f0272 0x2b4413f43b982f6 0x358c419c13902ce)))) (q (q (q (w 0xc9447d81f90a7e 0x12c406c80f71102 0x1af41158e8f112e 0x12ec25580e31d86) (w 0x38e2a486a9093e 0x3bc0ae8e1f01b5 0x36e4558865024a 0x36a115c0ef1f21)) (q (w 0x160c28884f30d42 0x36e071854f0a1e 0x246c1ba8c4d117d 0x4c409b800d001e) (w 0x21fc45581e11a72 0x54406c86a90976 0x1af6007800c864b 0x12ac06d86a10649))) (q (q (w 0x144c288857f093e 0x1e1c28784f30f9a 0x153c0718d7f0eae 0x1a84773886481b7) (w 0x82192c0e30a22 0x29c0df82a100aa 0xdb40ce8083077a 0x1c410c891b0062)) (q (w 0x34e40988137001a 0x1a8443f810b03c2 0x36c25983eb064a 0x1aa424f84bb0956) (w 0x144c288857f0a92 0x1a843f4402181c6 0xc607185130a22 0x29e0a886a11b21)))))) (q (q (q (q (q (w 0x2a6a010c0310041 0x2a6c4264031893e 0x2edc6f240db90d6 0x22840f38f1d114e) (w 0x36c0c285490d52 0x12ec2558d9b08aa 0x146c2798501093e 0x193474440db81c6)) (q (w 0x3c744028ec1121e 0x79c45f87f90ffe 0x1aa425d8bd50ab6 0x23e443285010a92) (w 0x3b2c215843510fe 0x12cc07780df09e6 0xc422a8ecb085e 0x12ac06d88ab10ca))) (q (q (w 0x36e07184f3093e 0x22ac4328f8b0061 0x13cc06d851f0a3a 0x36e01086a101c6) (w 0x146c0c2c6a111a1 0x8407184f31b36 0x340bd8c72833b 0x59c038807300d6)) (q (w 0x46c2268f630216 0x21bc2a484551a3e 0x36e06d8021033a 0x38c06d851f0309) (w 0x67630685c081b7 0x88c11d85d911e5 0xeec22a845b063a 0x38c279851b1b36)))) (q (q (q (w 0x847ab802101b6 0x366c22a8d1e8543 0x146c279896b0236 0x8606d802101c6) (w 0x21fa192c91b0019 0x46c4b5464d8d42 0x20160e187f982b2 0x2e7c45f81c70ff1)) (q (w 0x19340758dd7100a 0x840538f3105c6 0x8606d830b0542 0x13cc288851b1b35) (w 0x29e018845501c6 0x3dfc1b483791d35 0x3fc4a340db8e12 0x8444342a18212))) (q (q (w 0xb8e04f80b68043 0xda637d83710c59 0x5721bcc23b055d 0x4f44d5462d80c2) (w 0x1fe6757800c827b 0x20160718511118d 0xbd433c8ee710a1 0x2e340bb80ce912f)) (q (w 0xc04259801f0e5e 0x127c60482e7061a 0x18cc64c41778ed2 0x214c37a89ab90c2) (w 0x78c0f286f9105e 0x3c44328bdd0776 0x1be44d5882e95a3 0x2f741dd81e30dea))))) (q (q (q (q (w 0x794773886510a6 0x225c2c0854915a2 0x380c2a78d7f02ee 0x38c27985130a1e) (w 0x2db46e349ab8042 0x1bd4430863313aa 0x21945ee83bb0df2 0x152406c80f11a4e)) (q (w 0x35fc0bb88970b02 0x144c2878e030a9e 0x26ac01080e309e6 0xc04174898e9357) (w 0x19d42db85ab056e 0x214c4308dc70cde 0x1bd437e86f90c66 0x3b9c4328bdd0776))) (q (q (w 0x153c2a4849f0966 0x263c4d58f6e931f 0x380c6bf8177112e 0x153c28985810a1e) (w 0x8417a80e309e6 0x3ba40928f00912f 0xfc434e88f0931f 0x127c25988f91d9a)) (q (w 0x207415b8dfc9357 0x3d9c7ae81c7069e 0x23e42a48d9b1ec2 0x12cc217898f1356) (w 0x127c44b885b0c8e 0x8417a80e309e6 0xdc40464897900a 0x2c2434e88a2811b)))) (q (q (q (w 0x7840468db7114a 0x23601988ab10d6 0x19d419382990739 0x26ae15f882507a2) (w 0x3646938b5d0119 0x5dc40285010a92 0x153c6bf850f0fa2 0x13cc0108513112e)) (q (w 0xd045fb49d581c6 0x229417f85a115a3 0x1be43978cb105d6 0x12cc7af88a707e2) (w 0x2b4417f4b6d9156 0xfc42d0872f05d6 0xba41ce4ad18966 0x26cc19f83cd05fe))) (q (q (w 0x12ac5688dc70c72 0x1404354849f0976 0x1cc07184f30fa2 0x21c0be825e873b) (w 0x18e61b881ab034a 0x7841ce88a51b6e 0x2db44d5883510d6 0x127c2a4850113aa)) (q (w 0x20144558c911132 0x5dc2c085830f6a 0x153c6bf850f0fa2 0x13cc0108513112e) (w 0xb5405b439d81c6 0x5f40cc83bd04be 0x4dc04c81bb0382 0xe7407f8109001a)))))))))) (q (q (q (q (w 0x2db44d5883500e6 0x160c2c08549093e 0x21ac0f089d50f6a 0x20144558c911132) (w 0x35fc28787d102ee 0x13cc28988970a9e 0x23209bc02101c6 0x21ac09b803313f6)) (q (w 0x5dc40285010a92 0x153c6bf850f0fa2 0x13cc0108513112e 0x26b4006408d81c6) (w 0x2320ccc8bf026f 0x225a046c89716ba 0x12ca0ddc08d1e4e 0x156c21787ff1a4e))) (q (q (w 0x1fb21cec4f31b36 0xe7476787f302ee 0x5de24f8c0909e6 0x5dc7058c911169) (w 0x23447c81bb05ce 0x840718805112e 0x22640f38f14811b 0x79c06d41bb90d6)) (q (w 0x46c4b581ba8ab7 0x127c25d84ab0986 0x115428085490d52 0x38c279851b1b36) (w 0x2fa0ddc08d0afe 0x1094048806f1baa 0x26404f825f001a 0x20bc0be817b02fe)))) (q (w 0xafc0e081bd0566 0x15247ca83bb1d6e 0x24ba048c44d0afe 0x1b2c39485b704da) (w 0xbfc182868b003e 0x3c4091811f1cca 0xfdb 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1992356458997280194564),(4,954862087519248519),(16,631387505663442293449156108340),(20,96768164536453),(24,391859901523484697),(42,113260906021007),(45,126457663250599),(70,631417124530566858743036436565),(72,104913370678480522235692188426616633982282266871312327667494690840),(75,1216014784571498502),(82,549711271537550547573542109319),(83,2555893131643775212485741625401369),(88,5476443726140886613743508215889926),(103,26297162090371741957390355),(109,1148541612990922909),(113,38085627898353250938314837),(115,1823973793681547270),(137,117108257234996),(155,106115154198660),(158,104465886814343),(187,20937856190116480767862648492599451676),(193,104466222637203),(194,1482876),(204,9297983252154631028800),(206,4612194982366663966756),(212,8228238752157111845004),(214,77076031609957966455079073),(215,127555161342085),(221,2843551925429618915557396352207180002977300508),(258,1139534413736370321),(277,123616244115806033954414613),(287,1085495069048758447),(301,220455974060076),(314,132506520682669),(315,1121527164670107745),(316,1153058409375604889),(317,9445818464106941382829),(318,1121523314164293758),(319,549711874266452900061037904020),(320,8744747577974843482260),(322,626470504595802700874704461969),(329,30239925592079),(334,9445602261084432236694),(336,86321931673749),(337,563003834994483255),(338,12282355862),(339,999899734335553686),(341,84023517582450822507331602),(342,9445881515601102094542),(343,131957436235919),(349,2271852729299684337512623165022254),(357,77380587593334832286630045),(360,8892267488468502978700),(364,106115355779217),(365,1139543209829392544),(369,6494042131851214160008),(375,76168968148202393189228568),(377,4560675277313570407386146054045632500519567378),(390,15089828512194930057237),(402,846776246285254790),(408,3763397025106856566790),(434,741805673227817892937659226268038112766603813564167897092),(436,5172640914601323059104852424761492),(438,103915996954781),(439,139100905971886),(440,139100905914525),(444,1080995314490728591),(448,3320765255821304053764),(451,9298023808193998979227),(462,2555821323263072959526340707917830),(464,12953575596),(465,140200686117036),(469,972883632652992648),(476,86322065752196),(479,628940642424331266672850813070),(489,140204712665248),(509,15302434957),(527,224306412503116),(544,594278926303732231058777817224),(564,118761685901462),(570,1085494518219399313),(587,72845344589573134576918664),(589,8301953676907440742550),(596,14351972260597132320786),(602,4612140928724500062228),(615,67103352950413652806238343),(629,69823731201487537983512728),(635,15053110685878018875453),(666,139102919516317),(685,140202833617053),(686,4649007398023202455628),(690,8486515702584237539465),(700,68725181653069),(721,213861857525859),(742,4501505510174120886311),(750,12282175551),(764,1121527164602982497),(766,140204444623079),(782,1639378441399312433),(786,77380587593332632860598448),(788,633898146676441616215547707565),(790,144128933447737351),(791,138554573168781),(796,76472675441732034132869265),(803,8264952076524132671509),(805,12282159236),(806,99516272312348),(808,140203907596481),(822,1148557009375518910),(828,6715425574331791884309),(833,77380661380308928101482672),(853,436899746759057425),(862,9798991877),(864,37782953708079925550424114),(865,3837377684775725842509),(871,8032113996839893140672429026410520),(916,213856219611140),(917,8191210140627708854419),(918,216055242866692),(919,218254266122244),(920,572025877857533981),(921,213858904293420),(922,222652312633348),(923,3318039),(924,224851335888900),(925,468429892288651341),(928,3252489),(929,3318025),(930,3350793),(931,3219725),(933,3318029),(934,3186959),(935,3318031),(937,3252501),(938,3318037),(939,3350805),(940,3186967),(942,3252503),(943,436900846606229533),(944,414377898519330836),(945,3350807),(947,3318043),(948,3350811),(951,3318049),(952,3350817),(954,3219749),(955,3252517),(957,3350821),(958,3186983),(960,3252519),(961,3285287),(963,3350823),(964,216057927548972),(965,14646976032994075500562),(966,217707194990636),(967,14499402080404399087634),(968,222105241501740),(969,224854020571180),(972,3285297),(974,14905230450026009223186),(975,213861052039244),(976,216060075294796),(977,220458121805900),(979,37479061866046405432672284),(981,3350845),(984,14757962747159199006766),(986,3350847),(987,54429382639636),(989,3252549),(990,1115167943809529880737083957033292312701272068),(991,1319609671501783044),(993,3187015),(995,3252551),(996,3318087),(998,222657145061452),(999,14942268070955837972498),(1000,217709342736460),(1001,14647120165776485146642),(1002,14757800630218742456338),(1003,15052948535398095282194),(1006,3318097),(1008,218259904036963),(1009,224307217989731),(1010,216060880781411),(1011,222108194734179),(1012,9408974485315430350876),(1014,37782141979264944403849239),(1015,3763586205431351590988),(1016,3318109),(1020,5903647236803349594246),(1021,3318111),(1022,1134992872366907445),(1024,15053110685878018850874),(1025,3252585),(1027,18135842856281024290144260),(1028,127558852591799),(1030,453131393782666687868767608926),(1036,12282175614),(1037,140200014872726),(1038,292763116058705949),(1041,9445881516151260635312),(1042,508942496181780497),(1043,8855464076159304409142),(1044,125352446664809),(1045,9298240002412830990441),(1046,1080990362527146085),(1049,549711875115016639899826815110),(1051,88514981232656),(1092,563017029335293981),(1095,85767611654165),(1097,8855247886883912065045),(1157,1482852),(1162,463924093772251215),(1163,8855473083358559150134),(1164,99517413433477),(1165,103366241001605),(1166,69827377741886),(1167,51682885672982),(1168,67626139820100),(1169,68726255427661),(1170,69825297276990),(1171,382838957635182617),(1172,382838957366747161),(1173,1148536666665377990),(1174,382835107532316694),(1175,1747451633954234372),(1176,3689546993467687747588),(1177,391843406298685460),(1178,4685981958661636407358),(1179,67624126308374),(1180,15101321420),(1181,51682885394454),(1182,959353042293014660),(1183,34088551882774),(1184,50583374045204),(1185,140202162692249),(1186,99516071190662),(1187,84122774159492),(1188,10268893316),(1189,270245118056046617),(1190,1134995625105686592),(1191,1013428673683046536),(1192,495453140528439366),(1193,136903761535060),(1194,119305065365528),(1195,119307280253024),(1196,119305065463832),(1197,192970331111500),(1198,140200551858348),(1199,119307280056404),(1200,119307280056406),(1201,7969682573058013659200),(1202,54432134520902),(1203,106115690905654),(1204,140200014823574),(1205,17114259606),(1206,7084117225690567483415),(1207,69827377872990),(1208,15101255833),(1209,572017632124526614),(1210,69824827482127),(1211,47834460618772),(1212,69827377872958),(1213,102266729513125),(1214,33854018585804027250196524),(1215,572025878461554743),(1216,127008022601863),(1217,8412724170455587283040),(1218,7010469897823791005838),(1219,689132662241525788),(1220,12953534641),(1221,30240126828564),(1222,1153054008711544992),(1223,391859900516605972),(1224,105007722922016),(1225,141304224751742),(1226,84122639433780),(1227,9445872508951536042172),(1228,16979230772),(1229,3320765255823988736044),(1230,12282151047),(1231,2039860),(1232,983092),(1233,37782916828106975730901013),(1234,103366241132692),(1235,12282150975),(1236,1153061705292841113),(1238,12953510023),(1239,1148541612990840974),(1240,7305734894393693896839),(1242,572019281996005438),(1243,121510330744989),(1244,77378373745324965554774164),(1245,9445872508949925167261),(1246,136903761535062),(1247,119307280253014),(1248,86321730322579),(1249,104465886994582),(1250,140200551833772),(1251,9297843613625530097688),(1252,12953510038),(1253,98966516178965),(1254,1085495066498465928),(1255,1013428677844189334),(1256,69825498669118),(1257,869278850789572744),(1259,46733808001044),(1260,9445881507353825247385),(1261,8191340745016902598798),(1262,1044941228570157192),(1263,414377900465627161),(1264,9445872508951737270445),(1265,118207768879236),(1266,100615582834820),(1267,9445872508949119606937),(1268,127007486173270),(1269,563017030140600349),(1270,14967038078),(1271,959350843269759108),(1272,117108257235078),(1273,69827377725500),(1274,571992890495352870),(1275,563017031214342189),(1276,707149264137011332),(1277,86321931657350),(1278,7969714102104837128325),(1279,45633759518740),(1280,201766424133708),(1281,33854018585810625662386222),(1282,4685909891719199383577),(1283,508960090381361169),(1284,32989040255012),(1285,3689754181594427990020),(1286,37783101313563761207377956),(1287,572010484829143110),(1288,571992890495336480),(1289,34088551882790),(1290,99516339626118),(1291,51682885673030),(1292,69827377856604),(1293,571992890495377446),(1294,436895898602479645),(1295,9445818439364641030301),(1296,140754603065559),(1297,106115557138606),(1298,562997787881611284),(1299,8855464076159572877366),(1300,572025878663045180),(1301,633901471333153050184327495884),(1302,9445854489604888641688),(1303,4685909891719534927897),(1304,563017031214440493),(1305,38388007008284184792236081),(1306,141304224751680),(1307,10268778512),(1308,106115691421853),(1309,140750441808029),(1310,562997787881807901),(1311,140750441791645),(1312,9445687834974842683420),(1313,810733700538114069),(1314,508960090515308561),(1315,633901471333153050184327233708),(1316,2140029502323630850052),(1317,8191210155471317213334),(1318,131956697178221),(1319,201764276387884),(1320,563017029805252677),(1321,15503515702),(1322,141304358969408),(1323,127006076666023),(1324,8117414171977224265868),(1325,382836208453320729),(1326,125350030385157),(1327,563017031214735452),(1328,67623992074260),(1329,869299194304921745),(1330,4612100396326712680473),(1331,32989040254996),(1332,562985691240636436),(1333,563009333223923732),(1334,141303955857534),(1335,68726725247027),(1336,563009333559468052),(1337,554002134774620228),(1338,1143983031339098172),(1339,7084401004151520624668),(1340,68725651431484),(1341,563000536661000252),(1342,2039932),(1343,122060556427421),(1344,140202498285725),(1345,436895897662758937),(1346,85767611424789),(1347,382835108740366361),(1348,141304224751728),(1349,81073589989720068),(1350,79172421296209),(1351,66497856775238581375606917),(1352,2821381864612527194945883393933995807716089877),(1353,864776896871931929),(1354,69825297104947),(1355,869298094457880736),(1356,436895898602283028),(1357,391858252256043033),(1358,436900846605959197),(1359,436900847075696665),(1360,572010484829167686),(1361,572025879736918108),(1362,4612122915425703338009),(1363,563003286044188704),(1364,122602056810528),(1365,7969714102104837226630),(1366,113263389155483),(1367,314473646348514927369418973228),(1368,30240126844950),(1369,563003286043729937),(1370,238708374114467845),(1371,869299194305052829),(1372,118761685434463),(1373,8117414157133615890579),(1374,9445818464106941358256),(1375,62870636653085369849487502),(1376,68725651243059),(1377,563000534983155732),(1378,140203706269759),(1379,117110270566547),(1380,140203706269883),(1381,7084252354570109820981),(1382,1040437078246555702),(1383,563009333223759901),(1384,36264914492017705939151899893075955024157212835846),(1385,720660062952030231),(1386,118757994471572),(1387,140750441652369),(1388,382838957232504861),(1389,562996686222671901),(1390,2039892),(1391,999887088206897294),(1392,508960090381090833),(1393,4058752127208035762198),(1394,67626274054214),(1395,6715317451105014849557),(1396,562997787881611289),(1397,572024230469492830),(1398,562996688168656916),(1399,1013428677844263110),(1400,1013430327178879174),(1401,106115557081245),(1402,58035080853966462424596544),(1403,140754602959031),(1404,495453140528439334),(1405,13356163207),(1406,54709354136819870991163484),(1407,1144046262788087982),(1408,38387490413869084560539692),(1409,468430991934283783),(1410,1148550409084117152),(1411,9445602261084499345565),(1412,4464575992130507022343),(1413,77380144799411771631329440),(1414,9445746394417134698656),(1415,77380144799408473029337248),(1416,563017031214735420),(1417,972865490711134341),(1418,1153058409979633880),(1419,1121528813870391512),(1420,846776246755106969),(1421,99511507198021),(1422,33853944789827131569438764),(1423,9445746397715736297565),(1424,15503646895),(1425,972895730301067399),(1426,140203236270263),(1427,1013431976379195542),(1428,103366240837765),(1429,8117414171977224265876),(1430,56826191909834379527757892),(1431,1153027618216861757),(1432,1085473625753428145),(1433,127005875159175),(1434,8892344059559316725920),(1435,8191210148874247389329),(1436,563009332753956893),(1437,9445746397715736297553),(1438,1148541614534877334),(1439,55313890842610679671480414),(1440,140202833797313),(1441,172882219850902846332884718291346161795100),(1442,140202632265839),(1443,544992186539229222),(1444,477901983587539548993162485784),(1445,140200686051478),(1446,1153045212618424492),(1447,139101174472878),(1448,562996688168853533),(1449,9445881489758954578080),(1450,106115154362518),(1451,85770296107069),(1452,138548934615101),(1453,37783101318059662709923844),(1454,17114259609),(1455,247607655189311302961954177030),(1456,9445818439364506919072),(1457,1153061707238981804),(1458,76171181775500138817142804),(1459,1153060605781270688),(1460,1148557006153900192),(1461,1747442840008957956),(1463,3136320334185749331972),(1464,382843355748802580),(1465,1787959290313760772),(1466,869298093987987519),(1467,1837530776884428881),(1468,1270064574820999191),(1469,69826371133531),(1470,123315119582654135588864081),(1471,4169459613798752714829),(1472,720660063086346256),(1473,118209647976595),(1474,212944427136656475319624056836),(1475,3173083187703512612868),(1476,37480722248671019093557292),(1477,490942942623146004),(1478,47832917008403),(1479,34088551653395),(1480,14429986999),(1481,1117010918040862774),(1482,572010485097168925),(1483,572010485097603104),(1484,140754602877111),(1485,414377897445457925),(1486,391851654649405465),(1487,1148541612991094944),(1488,37478951172067865758367772),(1489,140204712845505),(1490,1153061707843379407),(1491,572019281996062790),(1492,34155991781788153232621605),(1493,69822679752751),(1494,1148557008100139191),(1495,9408924951217557602461),(1496,123617351082568498106777646),(1497,53199119357155448965890183),(1498,508960089911697440),(1499,311998673001211376987674501196),(1500,4685981960860727042128),(1501,563003285440167968),(1502,572025879736918076),(1503,76170739305852197136924732),(1504,19345063877848428137775132),(1505,37782326455726625455005749),(1506,869299194305134752),(1507,37783101295547713162223652),(1508,4648867771589467684908),(1509,4648867771589669011500),(1510,68725651243067),(1511,14429642884),(1512,69827176046639),(1513,69825296998447),(1515,37480832969669508069965873),(1516,4132476041012858945552),(1517,1148557009375576286),(1519,1153061707239137463),(1520,1148550411030372535),(1521,30239858483222),(1522,549493036112388155),(1523,807173781578177826368549961734),(1524,344406965895083886101792406486083472400405),(1525,563007134804648013),(1526,68725651284027),(1527,8117436686676624883865),(1528,468430992672219143),(1529,31435871794158843363450912),(1530,544994935452770340),(1532,869298644079050780),(1533,1135029716073300092),(1534,486445941273698372),(1535,9482446177196128600118),(1536,468429892825489444),(1537,787368252881775604444546121774),(1538,200664764760108),(1539,69825297129531),(1540,391858251249393671),(1541,441403896880578610),(1542,544992186538844167),(1543,572024229395554336),(1544,572025876515348512),(1545,4501496501875354517541),(1546,37782953708079925550268453),(1547,4612172464368527114300),(1548,10847131410740076142598),(1549,631425591512805177070622081214),(1550,118210252169382),(1551,972895727079120967),(1552,572024229395554366),(1553,69826370846779),(1554,1153061708514443471),(1555,20771662115917615945649282286008549382),(1556,571992890025566240),(1557,1153061707239055532),(1558,314465183056012789434441646124),(1559,50583642480708),(1560,1148550411634352305),(1561,9445818439365111021713),(1562,38388006931716396070641746),(1563,140754602934444),(1564,1824027674583752780),(1565,1783495277937418316),(1566,17114521783),(1567,563003284902903825),(1568,563003286044024861),(1569,6678405971101893525528),(1570,3984965149814424215629),(1571,68726725247067),(1572,77078319244940828349309135),(1573,16174760113),(1575,1468220762757849127),(1576,33853944789819434383802372),(1577,2271899776764091374508365482336317),(1578,463906499438460975),(1579,463901001544548359),(1580,2089231806845254059076751080964100),(1581,468430992672694351),(1582,9799082121),(1583,292766964148019217),(1584,12752183471),(1585,1148538315999994054),(1586,1315111018065862660),(1587,454914145603756037),(1588,1148554810150944999),(1589,563017030878896181),(1590,131407277514886),(1591,123709890928846),(1592,563003286043729945),(1594,572025879736934494),(1595,4686036006804967432240),(1596,569517707998561897618575900820),(1597,4612194980716792520757),(1598,999917878961954969),(1599,1148557009173881022),(1600,1035946675980648582),(1601,972865490711019655),(1602,1153061705292882080),(1603,9445881516148374560928),(1604,972865490711117959),(1605,3689691126247949647876),(1606,7121298993149721706653),(1607,5903665252851260727429),(1608,140204712665241),(1609,572019281391935567),(1610,38387453479846891496267846),(1611,1148554809076883646),(1613,563000535318634528),(1614,52232909922324),(1615,972865490979594373),(1616,238708374383042582),(1617,436878302859436054),(1618,436884899660742676),(1619,572025877857574941),(1620,4685909891720541642781),(1621,9445881505701805949078),(1622,77077323026144019138609168),(1623,125906699329684),(1624,1153061708514517214),(1625,9445881516150522241214),(1626,1139540463197888669),(1627,1085491218207908000),(1628,140203907358873),(1629,972883632652992660),(1630,1153061708514320574),(1631,1787984030600568836),(1632,1153027620231151769),(1633,84122707067025),(1634,1148544913069760719),(1635,562985691710398496),(1636,1121523865665151129),(1637,1153027618216861745),(1638,122060287959175),(1639,4612068860133533720601),(1640,127008492937351),(1641,9445746397716005191837),(1642,4686035998007800373303),(1643,292763116192899092),(1644,508960090515251217),(1645,999917328668999815),(1646,869298093988085920),(1647,562980193548083220),(1648,549493036112338997),(1649,292768064666312729),(1650,720660062952030343),(1651,572025879736934462),(1652,123157449834592),(1653,68010194790009567702106260),(1654,968373436022988947),(1655,571992890830938160),(1656,1148541614803345562),(1657,9445746397715736690841),(1658,77379554490087314971697305),(1659,571992890495352854),(1660,571992890495377430),(1661,4685864843627626668057),(1662,572025878730129458),(1663,270246217769000985),(1664,1062977070777794597),(1665,436884902144081949),(1666,7969961801733610045576),(1667,8486502191785355886726),(1668,1035946675980648595),(1669,563003285440184388),(1670,292768064196575261),(1671,1067415241073754160),(1672,13503584177088541343783),(1673,15503646870),(1674,1013428673683046548),(1675,8301741982433502462088),(1676,423386197419933718),(1677,140200350539933),(1678,1144046262788145329),(1679,47834460635158),(1680,1837528577726980174),(1681,38386715538020300621275180),(1682,88859885128367218314625030),(1683,1842018980395655174),(1684,563003285440069692),(1685,1153061708312797356),(1686,423386197889835033),(1687,69826371084375),(1688,2535603286540910613948541442342918),(1689,104465886920857),(1690,572025878662783005),(1691,563017029805056045),(1692,614085967227608350223638904980),(1693,230282539526668469289428901894),(1694,127008962560183),(1695,3689610048812018343940),(1696,15053110685878018891834),(1697,563000534513369133),(1698,391858251249369095),(1699,1468229559052197894),(1700,572017632325853246),(1701,12953510063),(1702,14429905031),(1703,562985691710201881),(1704,100617059352726),(1705,1153061708514517182),(1706,27204004159657838140555282),(1707,1044934631164846246),(1708,572025879535558743),(1709,563003285574426644),(1710,960679253549839124742575448108),(1711,869298093988085913),(1712,8560329699376254730374),(1713,824246703007891591),(1714,1085494515601817736),(1715,3468379737510098706453),(1716,8560329699375180988550),(1717,972865490711117957),(1718,279803768650400330518922051588),(1719,572011034853392434),(1720,8191210153272293834887),(1721,4685909891720273322016),(1723,1139543210634780829),(1724,66498890031599139232579645),(1725,9445818464106941382765),(1726,544996034964398118),(1727,1837521980522930254),(1728,454892702778163205),(1729,1148557009174143198),(1730,2990417),(1731,5192910944804581875748044407046296),(1732,21103786615272209530562675806100832260),(1733,33539064520742),(1734,84122438541444),(1735,391843405828882440),(1737,423386199231766547),(1738,1044935729871003783),(1739,255042852133805447216663412740),(1740,17115717215089039464917264092310323204),(1741,4649011904371877331020),(1742,4169432590551519699012),(1743,47832447107091),(1744,563017029335531597),(1745,1819489987679658030),(1746,7969961813278951940243),(1747,8301994206003068993669),(1748,1153027620231135392),(1749,17114587340),(1750,1076457079710187656),(1751,563009333559263261),(1752,131956697145449),(1753,84122774061188),(1754,1080989263283847228),(1755,140203236507823),(1756,131947905556497),(1757,26296165952668867930267652),(1758,1148541614467629206),(1759,77380144799411770892746909),(1760,53332421533776),(1761,508963937866604583),(1762,140754602959041),(1763,2515298598550983041090666382344268),(1764,14757823148216879308818),(1765,563017029805154349),(1766,572017629976780822),(1767,3763487110841554223108),(1768,382851053470777349),(1769,38386900045993434027507756),(1770,123709689569425),(1772,53332622811168),(1773,572025878327337013),(1774,136904834859108),(1775,3763342978061292322820),(1776,191870819483724),(1777,130857387729079),(1779,972863841443692689),(1780,2140065532221906542598),(1781,572017631654699070),(1782,972865490711134343),(1783,7969714099905612628100),(1784,7969817686545534173316),(1785,572013781216305199),(1786,29017651170518961356374044),(1787,30225359338372845508116486),(1788,314474552341826793549437788213),(1789,4686022496006420889679),(1791,127558852731015),(1792,15717068780757343856017412),(1793,1783478785128718412),(1794,13503521126143398363185),(1795,562996686692458525),(1796,98961750958101),(1797,382841706011574301),(1798,391847256133115929),(1799,117661570228361),(1800,3763541157889266212870),(1801,1324119320187691014),(1802,118209782268057),(1803,382835107062530056),(1804,309519165997544756920166334510),(1805,1071984270166507591),(1806,423386197419933721),(1807,391843405828792327),(1808,549493036447842323),(1809,5903665252851260653701),(1810,423386199232012307),(1811,7969961830870668173448),(1812,7969961814378463568008),(1813,28715308994614063085436932),(1814,572008833883758630),(1815,1013428675696337032),(1816,468429893160902701),(1817,968361891083747464),(1818,1842007985816510510),(1819,4612122914324849532953),(1820,436884902143983641),(1821,68726725238869),(1822,968378385771577497),(1823,279808000370424894123485380652),(1824,69827377856572),(1825,4686036006804967137335),(1826,2576175538225075449395465706487852),(1827,118210453495974),(1828,34156176249234388490338350),(1829,126457663250575),(1830,2089231806845364757556692634509333),(1831,1153027619761291424),(1832,17531453733450004876681220),(1833,222852783928994738480156295172),(1834,68723436593188),(1835,572024229798355023),(1836,97925795604661681705484313),(1837,8302003224201131196573),(1838,122408203811973330150506500),(1839,68725584339012),(1840,5963328036398969960842355181559831),(1841,1153054008711504032),(1842,382843355748802585),(1843,69826370871355),(1844,4169432590550647283760),(1845,1842033274382549031),(1846,12752183335),(1847,563017030879060045),(1848,68726725271643),(1849,3468402264857574121497),(1850,15053106176229332729888),(1851,1842020078028251140),(1852,68726724976693),(1853,563000534983155748),(1854,27203708975711765798461486),(1855,117661570228375),(1856,508942496182009901),(1857,108307734503444),(1858,4612122903329531928601),(1859,123615875099830626728206356),(1860,307043285734533586578026397724),(1861,37782953708079374922121269),(1862,4612235519711716900941),(1864,1013431976379195575),(1865,1819524072808636460),(1866,563017029469773901),(1867,1416234809803246058619917554695154723790725143),(1868,91813382119446),(1870,5030592243528567699611490844876950),(1871,554003234286264358),(1872,4685981958661636603942),(1873,337597330710413529868020391946088576901205),(1874,720662262310944901),(1875,15052980065543490486348),(1876,14610114074992051601452),(1877,468430992672546863),(1878,7969952790685863182469),(1880,4169432579004164341805),(1881,436895897461628957),(1882,14647097629632178044934),(1883,508963938873499696),(1884,508942496181723153),(1885,232760535889618931535023636501),(1886,292768063861006357),(1887,1148557008301703358),(1888,123616465476733266517180420),(1890,572025878461669447),(1891,572025877991931983),(1892,123615875158395563825856516),(1893,37480242601799905253621788),(1894,2515256504055548257719871319736324),(1895,12839492374438441771036),(1896,98531217857769513719308294),(1897,68725584339004),(1898,14610258207224705490976),(1899,563017030409134125),(1900,1139543212245418148),(1901,106115557105821),(1902,9334917261701163778102),(1903,2576098779594782961546606078746642),(1904,1134989577791471670),(1905,123709890871453),(1906,240188478356786131135161884676),(1909,5132063715993626837453504102244504),(1910,140204712902849),(1911,1416267481562991595131506756624639025998192695),(1912,1393949038025841815693552814304866024695365660),(1913,1148541612991111325),(1914,68726724984891),(1915,9298028299147228971062),(1916,572024230267854903),(1917,3689691126247949672454),(1918,16617276999079299553541270503644381204),(1919,310765968152494085),(1920,3689740674640413638676),(1921,4685936904520669257750),(1922,4612176961917619044372),(1923,3431333108283651366932),(1924,96114288695359378257608758),(1925,17531416866987303042596868),(1926,15053115190025522962517),(1927,468430992873914404),(1928,454899300049461268),(1929,314467298897634611162333487129),(1931,274849892430330134443007098934),(1932,21104029984378296954341960026960355332),(1933,9335065894784531349528),(1934,42374172999981008267325882664245002392),(1935,139103321440310),(1936,1044961019443912840),(1937,17114013750),(1938,6612379995671306050116424070217734),(1940,68726725025851),(1941,441397847553171511),(1942,4095636601008636354566),(1943,99516003876888),(1944,83571205636120),(1945,106115691372716),(1946,106115154411670),(1947,3431477246561202905094),(1948,508966138500735047),(1949,1837538475210555468),(1950,15053115172981817532478),(1951,2576173057811192995662985037332508),(1952,1153027620096893088),(1953,572019281391763503),(1954,980486899120903332527761449013),(1955,7305658333200229924999),(1956,25691666045788415471034374),(1957,69825297096763),(1958,436900846203625504),(1959,1000293939306824141793743487026),(1960,1783494178157273166),(1961,139103052759068),(1962,30226281806164425760096260),(1964,123153624596532),(1965,9445881505701604622486),(1969,88520954478620),(1970,1010193228048634083570570797104),(1972,42540326452410889806135926146932146200),(1973,702614873888530485),(1974,67102024384000181699788852),(1975,810733705034899477),(1976,3689754181594427990037),(1977,8191165085937522180148),(1978,8412526029114077519893),(1979,1992356458997481521156),(1980,106113677393948),(1981,88859885128367218314625047),(1982,106113677393944),(1983,1153061705292939424),(1984,869283249036984348),(1985,557131355101541100043935547420),(1986,869299194304921649),(1987,17114259480),(1988,67623992074276),(1990,713082479246396761392130752528),(1991,14905261980171605827628),(1993,6409498956811092008436259306766364),(1994,2765598695638565657214180729754052746445324312),(1995,255046176864339887379362463769),(1996,88520953921552),(1998,10773389469341865779204),(2001,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711946,get4 s2711946 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711946 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213442881e70121 0xd4468f811b0fda 0x12ac6cd84550376 0x13cc28086a90976) (w 0x146c046857f0042 0x9941b1409181c6 0x1dc40ef82e9016a 0x57c18083050f56)) (q (w 0x5400f80190fe6 0x12cc228845d1d9e 0x3c47668001073a 0x15fc01080e3093e) (w 0x3c6c43241bb811a 0x1ccc118829a873b 0xf241e2834d0efa 0x116c3f582e90ba6))) (q (q (w 0x1edc182845508ba 0x3b2c293815f0602 0x10bc00a801f0002 0x3c425981bb1d9a) (w 0x13cc24f8091073a 0x2342bf802101c6 0x25340f98edc8123 0x3bb444c41bb8afe)) (q (w 0xde437942319156 0xeec3848b55135e 0x2eb476e4379917e 0x6ec78e823106f2) (w 0xad440e41bb8afe 0x64c135880700fe 0x1cbc3a4876502f2 0x71c4938305003e)))) (q (q (q (w 0x48c08f81bb069e 0x366c22a84c30236 0x12ec255839d0966 0x14042a486a9093e) (w 0x3dc046857f09e6 0x24428e851f0042 0x36c44c407f81c6 0x15fc7b18b5d10d6)) (q (w 0x80c0fc886c8123 0x1fe791807e8327 0x6ee44c83d31155 0x3da2118c0e51bed) (w 0x2134429870903fe 0x140435484bb0956 0x36c45743798afe 0xde406dc19310de))) (q (q (w 0x1524071807f014e 0xaf46fb4379811a 0xe761a88bb71d6e 0x12ac42681e71f29) (w 0x14042a486a90976 0x130c093839d014e 0x13cc6cd837908aa 0x302417380e30a36)) (q (w 0x2342bf807f093e 0x305460b47718042 0x9ac13180b48f6f 0x32b43db8df7100b) (w 0x19c1ce877110de 0x49c07c87290e7a 0x130c53382fd1a76 0x1154228845d06a2))))) (q (q (q (q (w 0x146c0538d9b06f2 0x15fc07184f30a02 0xb9c24f8c09011a 0x1a4a053c02100fe) (w 0x29c0bb43799832 0x1fc046857f01c6 0x16bc108408d8042 0x1ca440087730d26)) (q (w 0x62c1ac80cf0e72 0xbfc259801f068e 0x23407b851f1316 0x8403f8c0905ce) (w 0x8607184f3093e 0x1fe1db83b104bd 0x234a046c5a11a49 0xdf47a040218042))) (q (q (w 0x5f45e240a783fe 0x38e3f488aa819f 0x25b20bbc11b123d 0x39cc003418b9696) (w 0x12fc2c5801d008a 0x247c4a080c3095e 0x1a840714007893e 0x1982071c5130a22)) (q (w 0x11bc16382df164a 0x1bf41be8c7f07c2 0x221444a88690752 0x144c0718f6d1106) (w 0x12ca071c0070a22 0x127c1158e771dfe 0x16342278d7e8457 0x3cc40ea839d8456)))) (q (q (q (w 0x1444071891f097e 0x1e010849f000e 0xea440d82d31919 0x3dbc33c81c30236) (w 0xbd46ad8aa7123e 0xb1c16981ac81c7 0x206a0d6c3a907c2 0x1bf40d6837b02ee)) (q (w 0x21941e9885110ca 0x127c57a80e313be 0xdf40d640e385ea 0x21944268b690dfa) (w 0x16320bbc85110a6 0x39dc6cc87cb1a8e 0x48c0e1815f002a 0xc7a1d8c49f097e))) (q (q (w 0x6ec1e9c96d12ce 0x247c08d84b30762 0x140c24f817701e2 0x38c28785130a22) (w 0x3dda071c021000e 0x1144a0817781f2 0xec648f849f097e 0x21540ea839d13bd)) (q (w 0x1c071891f097e 0x247a003c021093e 0xe7642a80e3824a 0x12c42c581cf1d75) (w 0xe740034771893e 0x70c69c40078042 0x12ac4a080d90b16 0x46c2bf86a90976)))))) (q (q (q (q (q (w 0x13dc34947e9923e 0x3d5427bc7390b5e 0x32444684801803e 0x8400387e90a22) (w 0x20760f08e9c8fd3 0x262a3f4c7e9115d 0xb9c53384b31002 0xbfc6c084f69003)) (q (w 0x9ca27bc4b30602 0xd34308820b057a 0x1f434986bb0f1a 0x1d242458c550b42) (w 0x1f7c6e7841f05ce 0x113c1d8872f1916 0x30c00e8d270852 0x12bc3b881cf03ae))) (q (q (w 0x1142c589410b12 0x1f648f849f097e 0x12ec43f881d1129 0x1aa440e42738236) (w 0x247c08d88870afe 0x12ac25d80070042 0xec435088688763 0x15fc35484ab04e6)) (q (w 0x1f42898511123e 0x8400381510fd2 0x1f428888d084e7 0x1c0a880210fd2) (w 0x12fc02281768763 0x384235dc49f0c23 0x163476a844f15a2 0x1a7441c88c903ae)))) (q (q (q (w 0x12ac35d84e91bce 0x5442bf86a90976 0x127c25f80450236 0x5a603981688d77) (w 0x70c0eb84e91072 0x36407c872f1daa 0x12ac35d81271002 0x46c2bf86a90976)) (q (w 0x11428785110a06 0x9cc24f84bf123e 0x54401087e900fa 0x144c43783b1000e) (w 0x1c0a887e900fa 0x33a444640078042 0x9ce573885080fb 0x2e7a0c5c11b0315))) (q (q (w 0x228444c888303e6 0x2d2c0c588528763 0x8448f83b10236 0x310c427418b800e) (w 0x1c010818b01c6 0xec61018b9e8317 0x250406c8b9f1a71 0x7ac35484bb0956)) (q (w 0x1aee48f811b115e 0x147c7c08ea310e9 0x12ac35083b111f2 0x9fa1d8c6a90976) (w 0xec4457427f82f6 0x84003818b0d76 0x25ac44d418b910e 0x21321d8c91f0236))))) (q (q (q (q (w 0x841d846bb942a 0xe76010839d0763 0x127c25881511e91 0x3af414483128e93) (w 0x18643c68749071e 0x1b34218868b1916 0x3d41ab872f0da2 0x12bc5f680c31d76)) (q (w 0x12fc02281510962 0x21d23a4c91f093e 0x1aa425d84ab103a 0x342b7827e8ee3) (w 0x59c03580710236 0x147c280886f0236 0x2006085886e8fd3 0x1fa628f8f630fd2))) (q (q (w 0x1dc240ec2b31321 0x147c48f811b0fd2 0xe740c288870e92 0x221c01080070316) (w 0x1d261a887ec8317 0x23c23b8c01f1ea9 0x231a3f4c8f31a7a 0x27ec69c4869800e)) (q (w 0x1a4c2d787bc912f 0x12fc00f86c50a12 0xbfc5a884b10966 0x5440bb46c59316) (w 0x1b2c2db8f548f7b 0x12cc34582eb003e 0x25b624f82ff060a 0x9ac13180b51f19)))) (q (q (q (w 0x113c22c8df700ce 0xbf469d8f510f6e 0x1dac3de82e71786 0x3e4396872f0e7e) (w 0x2d441a8896d0186 0x9ae0228151093e 0x11661a6820b05f9 0x1cfe6fb83410f21)) (q (w 0x5da1e9c11b07a5 0x1ede022817781e2 0x32ac1b447bd897e 0x3dc06d43698a7e) (w 0x2646434839d0316 0x1c241d482d307cd 0x21a451280909357 0x1b12048c991073a))) (q (q (w 0x8424f809105ce 0x2464c8818b000e 0x46c40d89ab115d 0x6ee0f681bb123e) (w 0x7c13484f71261 0x262c17f84b10966 0xb9c604891f024e 0x127c4c880910376)) (q (w 0xe74434818b0042 0x6ee05a81da8123 0x234437d856f06d1 0x3d8c06c811b04d6) (w 0x247c434849f097e 0x62c07b80210122 0x3dc437839d000e 0xd3c69d41db8316))))))) (q (q (q (q (q (q (w 0x1b1668988ca86d3 0x13dc00f834d1261 0xb9c093898b05fe 0x76c25884b30762) (w 0x247c25f804504d6 0x1c0c5839d0122 0x1e4698021093e 0x2d3a010c5131101)) (q (w 0x35fa048cf41053a 0x62e0ea858b0456 0x76e1c782b7079d 0x8ae1b88b2b04bd) (w 0x2e34135c291045d 0x113c20f429d9b3e 0x16345cb8dd91cee 0xe762a8815301de))) (q (q (w 0x2a9c75d818d13e5 0x213c79785510a22 0x283c2a8891f073a 0x22fa0c6c49f000e) (w 0x356c0c243b18d42 0x2cb20c6c887031a 0x2c4452f833f095a 0x32dc42e88610c1a)) (q (w 0x36442d8f7d0d4a 0x297c2808cea89ef 0x3445388a302f6 0xdd448d8cb7195e) (w 0x9ce06c82731142 0x18642d58be506c1 0x12bc50c89f307ea 0x8ec18e43618d62)))) (q (q (q (w 0x21e44c8c3a710d3 0x246c1dc81a49357 0xd8428089ab06ea 0x3b04397803304e6) (w 0x3c343e887a90f72 0x155424f87cd0f3e 0x37c06c8e950aae 0x13dc5748f7901de)) (q (w 0x9ce003818d0d62 0xc9227bce771e19 0x344c590814314ee 0x1ce443688b90066) (w 0x2ba406f80ef1d82 0x9cc42988991e1a 0x672139c007093e 0x21741038a5f095a))) (q (q (w 0x2d2406c8caf0612 0x216c7be8cb710c2 0x33c0d243258d62 0x21da4d9c375135f) (w 0xe2477789b30d4a 0x1a3c1b083190a02 0x3de439c8d45008e 0x2ba454d80df01de)) (q (w 0x63424f8325024a 0x1f343d48f0d01b2 0x155c139879f0f72 0x1c2aa86b11d2a) (w 0x3bbc35288b686c3 0x3514023868f0632 0x2a6c06f80ef0e72 0x3c341b08853024a))))) (q (q (q (q (w 0x3a542ab849f04e6 0x33a139c0070d62 0x26ce10983618742 0x27561ba8309034a) (w 0x168467383271f25 0x2d944d588771622 0x21d44358b350d4a 0x27547bc86b10d7e)) (q (w 0x1f343d484b10a02 0x1ac474a8557093e 0x1c5128f790aaa 0x6fc02981bc93ab) (w 0x92a029c3610742 0x8f42f4840f1c1e 0x1b8c452840f8c66 0xb4c1ef838919ce))) (q (q (w 0x32dc45380530426 0x152425d88a1001a 0x45409b83750d62 0x2b460038f79020a) (w 0x2a5c43b82b31685 0x3440064ae78d4a 0x26241198b550052 0x26ac57383671446)) (q (w 0x21ac59a89ad16ca 0x1afc4ea8ad110ea 0x127c25886b11d2a 0x9cc512818d1ef2) (w 0x26cc18449ab800e 0x217a4d9c37519d6 0x348c67386e3081e 0x14c130821305a6)))) (q (q (q (w 0x246c4d98105001a 0x213465b837510c2 0x3de44d5898f10b6 0x15542a4818d0976) (w 0x28943588e950aae 0x127c13984b10a02 0x5241524053800e 0x5f40bd825f001a)) (q (w 0xc2448d81a50426 0x22e41788ec0881f 0x2c8436086191ba6 0xcfc53b86cb050e) (w 0x1a9445b83f1081e 0x21b428086b1093e 0x8e40a4832085e3 0x41408a800d081f))) (q (q (w 0x263c0f3889905e2 0x14c45a885310da 0x12cc2588a251e1a 0x3a540c6849f04e6) (w 0x692029c0070d62 0x14c443427386c2 0x112416e809280a7 0xe8413981a107be)) (q (w 0x864326827386c2 0x2fe47bc83090426 0xbc40758f2e85e3 0x2532178c3b101b2) (w 0x50c0cc43618d42 0x86435088ab1e6a 0x22aa224c3090426 0x11241bb8a231a96)))))) (q (q (q (q (q (w 0x1936797898f0893 0x35f24d5c6a11155 0x18470886351cda 0x71473b81570986) (w 0x39a474483f1083e 0xacc16e88490966 0x243c1d38a971282 0x127c3508b351206)) (q (w 0x3cbc00385570aaa 0x3440cc41578d4a 0x26241198ef70052 0x1a840ab83671446) (w 0x19341b08f591356 0x263c0c6805305e2 0x63402982f11e5e 0x2a444274029915e))) (q (q (w 0x263c5b3888281a3 0x225438a81f301a2 0xa44468885109e 0x15240c686a90976) (w 0xe5c1bc402980a6 0x14e18a83170dba 0x1cbc3d78f511e11 0x114061832501de)) (q (w 0x1ac43708457123e 0x34624f8007097e 0x1c06880e30649 0x55e06c844881a3) (w 0x55c0ccc0e31e5d 0x346014818d01a2 0x1b0434985cb0fcd 0x1b847a58ef5065e)))) (q (q (q (w 0x172c70841578d62 0x115c78b418d8d26 0xbc624f84bf0dc2 0x55c178830f0319) (w 0x1b8402284570f9a 0x146c28484b3097e 0x1ac448e8941123e 0x3b820c6c007093e)) (q (w 0x634350891f0236 0x6340cc802901a2 0xc7a068c02901a2 0x247448f83890236) (w 0x214c07188990762 0xa6014800701a2 0x2d9a053c715014d 0x221a068c71503e6))) (q (q (w 0x4e479a40298052 0x3e0a0ccc3090426 0x1b2c43a88770c1a 0x66419f83750e62) (w 0x1ac42a881eb0d4a 0x91c4a489d28333 0xc2410c82131abe 0x339c3f382a285e3)) (q (w 0x183430a8d231ba6 0xa1c43a8cb710f6 0xdd451187310d96 0x7ac24f82f1067e) (w 0x15543588e950f9a 0x15440cc889b0aae 0xbc60c28199800e 0xbc2187c37711a1))))) (q (q (q (q (w 0x20040cc42f181b2 0xa40c282f1144a 0xbc60358ce48333 0x22ba13fc13104fd) (w 0x90c0b341998332 0xe9c09c8d3307be 0x6660cc8886864b 0xfa4197c2d30741)) (q (w 0x26245a643619982 0xec61bd836b06f3 0xa2224c71506c2 0x91c1ef461583d6) (w 0x1cc4437464d8612 0x59c326833f06ea 0x247448f83890236 0xa40cc8615000e))) (q (q (w 0x59c1d0864c8d83 0x247c18482130236 0x66430a86c1061e 0x1ac12540298052) (w 0x6340c24235846a 0x22bc0cc802901b2 0x17447094029910e 0x6361c88dcd0632)) (q (w 0x8bc3c287c90811 0x174414a80470333 0x127c2618dcd0632 0x174414a8198861f) (w 0xe443738e2d08ae 0x247c24f84bf008a 0x1fc6304199800e 0x185648d891906da)))) (q (q (q (w 0x3b22326c1490019 0x1b0624f84ad07e2 0x16f40778619041d 0x168436084b30b72) (w 0x192c68988f31f2e 0x3c3443a877b0c2a 0x1554014849f15d2 0x1c2a8807d0aae)) (q (w 0x1c2a886a111f2 0x1cb43bf818c9003 0x2e3c18c80ef008e 0xe44092898f0062) (w 0xa442d88011142 0x1ce20c6c0070aa2 0x3bf2400c0df01de 0x3c342aa89410d82))) (q (q (w 0x1c3588e95093e 0x282c5f682f28d83 0x1b0406f80ef095a 0x127c78685570aaa) (w 0x1c35880291d2a 0x1a4c062879c85e7 0x282c5f68a190b56 0x1f34358801d095a)) (q (w 0x3430a884c8b57 0x3430a886e8f3b 0x127c2d584af0a3e 0x1e7230ac5570aaa) (w 0x18542598a2505e6 0x1ac40148e95093e 0x226c0a48143000e 0x16e400d8c649093)))))))) (q (q (q (q (q (q (q (w 0x217442f85a10b7a 0x694153836c909f 0x185443c817b03ce 0x213c40080330806) (w 0x16ac25785010a3e 0x155c2aa8549093e 0x1dec3588e95031a 0x1a9400380291e1a)) (q (w 0x26743ce46159a26 0xfc420187390182 0x344c352885d10be 0x18542598a2505e6) (w 0x1c24f84c31e1a 0x2422179c89b1092 0x1e7668986158d42 0x612424c6a11205))) (q (q (w 0x71c77f42f385e6 0x10bc20f8ecb1d92 0x213a442c9410966 0x127c78685ab0ef6) (w 0xa474a85570aaa 0x13da427c0070d62 0x1a94003884f01de 0x226c179811b1a26)) (q (w 0x217c606808c909f 0x5f44bd408d90ba 0xa9c1b681a50612 0x25ee352887703ce) (w 0x1e1c04684f707e2 0x12cc51285011e1a 0x152424f884f1282 0x1a9425e818d000e)))) (q (q (q (w 0x226c179811b1a26 0xf34194878e811b 0x1dfc36f86d90d26 0x185473089510b42) (w 0x12f424f81531092 0x2347978885023e 0x46c44d86a51a26 0x1544014849f05e6)) (q (w 0x23600385570aaa 0x1c1c88557061d 0x339c3208ef0831b 0x634092885485e7) (w 0x1aea046c08d0052 0x12ca187c851081e 0x2972207c49f0d82 0x103c73b84f78d4a))) (q (q (w 0x10bc20f8a25061e 0x12cc2ab85551282 0xc3e003849f01b2 0x21540e38e8702b1) (w 0x107c2a8830f1d96 0x155c2aa8941085e 0x1c24f80d90966 0xc3c4c78854861f)) (q (w 0x236014808d01b2 0x16aa187c63d0dc5 0x103e3588e95093e 0x31600280c517cd) (w 0x400d8f0f0811 0x1a9446480c501f6 0x4e468940c582a2 0x1ac406284c28b57))))) (q (q (q (q (w 0x15542ab87a10f8a 0x4ac00080fa818b 0x12bc28f80c50186 0x155c2aa849f081e) (w 0x1d8c3ab86b11d2a 0xa404681511e1a 0x4e44bd40c5800e 0x16ac465407d80fa)) (q (w 0x30409c87f8881f 0xfc420784030e72 0x130c44d8d6300fa 0x3203ecf63093e) (w 0x306035886f04fe 0x1f408d816700e2 0x12cc51285011ec6 0x127c78680c51282))) (q (q (w 0x23400385510a92 0x31603f8d3280fb 0x21ba03ec07d0309 0x17ec12846bb944a) (w 0x1aec0c246c1847a 0x23403e80d90216 0x1404060816680fb 0x7407a84af1ec6)) (q (w 0x1fe2060c00f093e 0x2c6c25740f585e2 0x1ce46dd841f1e6e 0x4a408d849f0182) (w 0x107c27b87388183 0x3044a084b3085e 0x2e342a88549093e 0xa40c681290722)))) (q (q (q (w 0x15542ab808d00fa 0x24d446540c1800e 0x86c76c86c1119a 0x1ac1f588d114ba) (w 0x1ce4437851f001a 0x2504259842f083e 0x3640858101021e 0x2e3425e81290182)) (q (w 0x23403e8391031a 0xa424f85550aae 0x3d44613407d800e 0x247409583930eba) (w 0x12fc0228c070d62 0x236003891f093e 0x1a8420788d107fe 0x54424f84bf1136))) (q (q (w 0xa403e891f0186 0x6142848f188183 0x127c25f890b07e2 0x3044a084b3085e) (w 0x1c03e891f093e 0x107c0778e768183 0x1ac474a808d0a12 0x127c25980c3095e)) (q (w 0x25bc22b8007123e 0x236003849f097e 0x16847928bd70b71 0x1f2c1ff8365101a) (w 0x200430a8f0b1092 0x3cbc68980ef01d6 0x11408d8c070d4a 0x12cc06184af097e)))))) (q (q (q (q (q (w 0x1b0a0c2c91f093e 0x6144d5418d8b42 0x1f404680070182 0x12b4613408d8052) (w 0x32c76f41858186 0x142470885cb0d26 0xe4c22b81851282 0x1ac448e896f1d2a)) (q (w 0x127c25f8045180e 0x6160038029123e 0xffc2d08d6f1f2d 0x127c352879d1092) (w 0x11408d8f771356 0x127c25f801d095a 0x747858007123e 0x12fc0228c070186))) (q (q (w 0x1c014891f093e 0xd9603e808d030a 0x103e48f811b0f39 0x3c9227bc3f11091) (w 0x3b247858d990f96 0x1a94797840f09ee 0x127c25f8045180e 0x1f40c280c1123e)) (q (w 0xa41b28941085e 0x23644d808d000e 0xffc57586b71d95 0x23408f8854830b) (w 0x66403e80c1123e 0xa6443802900fa 0x1f669e8aff1bc5 0x12fc0c581d51e99)))) (q (q (q (w 0x7ac16d408d893e 0x30645a88f911ea 0x21ba0c5c1ed0891 0x3d8c1b2cd631066) (w 0x22ba207c0d901ee 0x103c25944f781a2 0x15442a48029093e 0x59a2e5c0070a02)) (q (w 0x185606c80f71ec6 0x172e24f85cb095d 0xf2a35dc26d05f9 0x27dc74986e30cd6) (w 0x1b0635883510d96 0xf2a361ce9312f1 0x215236cc6e31c0a 0xa424f84b301e2))) (q (q (w 0x34442945cb8b96 0x172c44d478f90ca 0x1e76246859a8b97 0x1c7450f47f98e22) (w 0x344c45c8879101b 0x1fc525825e9067 0x2bcc06781bc9093 0x33a442c3a7109f)) (q (w 0x1c4445f40cf95e6 0x16dc179490b8e3a 0x1b8c36c86cb060a 0xe2413083510d82) (w 0x4f411c80c5115e 0x42407f800d135a 0x1ac428f886f06ca 0x7b421784ad0a02))))) (q (q (q (q (w 0x1cbc58488ca85e7 0xbac00f8d131416 0xa41a78e0b060a 0x13dc21787d1095a) (w 0x4e417988d11d96 0x1f342a885490052 0x155c21787a1102e 0xbce00385550b96)) (q (w 0x374c1b2cbd10795 0x22ba27bcf111d26 0xcfc1a880d9064a 0xa400389f31282) (w 0x3dc7a9840e864b 0x7b419288d11282 0x1c2a885490052 0xd444b642f385e6))) (q (q (w 0x27ec01989ad116a 0x3d8c43a8d3901b2 0x127c25d84ab16a2 0xbcc09c80290d52) (w 0x23ca192c0070aa2 0x344c39c8a0b1612 0x382c18282eb003e 0xfd2207c41f069e)) (q (w 0x3431a8d7d001e 0x88c11d80d311e6 0x22d41d38b55037a 0x1ee4003840f0182) (w 0x4e469c80090f3e 0x12ac0c384bb0d52 0x22d2069c02905ea 0x3b2c06981eb081e)))) (q (q (q (w 0x152401484ad085e 0x154409c85570aaa 0x3d8c69c40d3800e 0x250406c80f7081f) (w 0xbcc09c832501a6 0xa435484bb0956 0x34e2e580070aa2 0xbce38e82df1475)) (q (w 0x213a069c0d31135 0x3c4c0144325854e 0x205e42a80070aa2 0x50c40b86bd07e9) (w 0x3a543cf87b90292 0x1c2aa85570d62 0x9b400f8f9c902f 0x213e1a886cb060a))) (q (q (w 0xa9c426888510a5 0x25b631e8670910b 0x34945e88833120e 0x1b1c3478dd31a26) (w 0x1fb472c835b0692 0x3c04000801f097a 0x205c4428f1307ea 0x127c5a885510a92)) (q (w 0x3a543cf87b90f0e 0x12b442785550aae 0x34c3588f0d0ef6 0x205e00380290b96) (w 0x7cc419c1e710d9 0x213c24f8b51102e 0x1ac4786877b095a 0x205e01485cb000e))))))) (q (q (q (q (q (q (w 0x3c4c780811b0649 0x216c43a83a71ef2 0x12b44278817116a 0x1ac406985510a92) (w 0x1dec24f802916a2 0x205e2e580071e1a 0x79c4068b5b10c1 0x216c426885301f2)) (q (w 0x277c4a08a1905de 0x15542a882f5102e 0x1afc06985cb0aae 0xa40038b510d62) (w 0x13dc1fa42ef893e 0xc1434582e9003e 0x12b4014834f1c16 0x10bc3cf87b90f9a))) (q (q (w 0x13de00385550aae 0x5400f8f071569 0xa47898f011cee 0x10bc20f84ad0aa2) (w 0x1ee600385570aaa 0x13dc3dc878f10b5 0x15542a8842f1d96 0x34c2e580070aae)) (q (w 0x277c42a42ef85de 0xa406982ef093e 0x229c38e8d8685df 0x1b1c3c88bd112da) (w 0x1fb444c835b0692 0x79c3588f010e92 0x10bc4358ecb0f9a 0x277c78987b90a02)))) (q (q (q (w 0xbbc45088510cf2 0x127c25d84ab01a6 0x152401482f50d52 0x1c2ab85550aa2) (w 0x13dc76540d38b96 0x155c2aa8551085e 0x1cbc7a842ef800e 0x12cc25780e501f2)) (q (w 0x55c427839889ef 0x1e843e687770f5a 0x3a5425685091ea2 0x115c27b82990d62) (w 0x127c25f804512de 0x39407c8a4882af 0x27cc2588d371e96 0x25bc022829902ae))) (q (q (w 0x1ac448e891f097e 0x34c0148007093e 0x22e4053890882af 0x22ba2e5c23b10f2) (w 0x12ca048c8d10122 0xa424f891f0f7a 0xbac792474981a6 0x1cdc3e487cd0256)) (q (w 0xd344658e9307fe 0xe2418d8d3b0476 0x15fc21783691e7e 0x12fc022811b02a2) (w 0x1c54457412b893e 0x22ba048c8d10122 0x46c09580910406 0x34c0148007123e))))) (q (q (q (q (w 0x21ea048c74902ae 0xc12053c2db014e 0x3d540af801f078a 0x127c74b811f1df6) (w 0x4ae022842f095a 0x24e23c7c56d0849 0x79c19f8f691376 0x21844268d3b0e22)) (q (w 0x12ac79f812b10ca 0x10bc28086a90976 0x2a523dcc0450afe 0x11470583690256) (w 0x3a8476784088f7b 0x3a4c6f487c90fe2 0xe4c0958d3b069a 0x301c3de8f3f0f72))) (q (q (w 0x15fc2178029000e 0x247c24f84bf008a 0x242c50f47b981a6 0x1fb643f890f03ce) (w 0x22bc3f68f79014d 0x3ce46e740a78afe 0x34f445b83f11b12 0x1c429811f1172)) (q (w 0x12fc02283fd0052 0x1e4a3f6c91f093e 0x97c31e86b904c2 0xe9437386e51e7a) (w 0x1fb418d8389073e 0x1c05381850b96 0x46c2bf842f095a 0x29e24f84bf123e)))) (q (q (q (w 0x243c4a6890b1cc5 0x61645780d10afe 0x2bac20f82911761 0x1fb44da83ff1d42) (w 0x1d2421784ad000e 0x172e069849f097e 0x1e243f6c7ad0731 0x2f4c13386b9101b)) (q (w 0x3ce433a86e10dce 0x2cfc708844f08ae 0x1ee4053850b030a 0x247c08d84bf008a) (w 0x55c0698007093e 0x2460488749085e 0x29e0d782210499 0x23ca0c2c2110601))) (q (q (w 0x2c04373450b8b1a 0xd3469d47b99d26 0x1ee621787cd0f72 0xe240f0813d112d) (w 0x12ac28188751e7e 0x1ee209ec6a90976 0x142a3dcc04507fe 0xbfc18d83c50476)) (q (w 0x1b84373868b0712 0x1ee4708844f08ae 0x12b46038369027a 0x11408d8151085e) (w 0xda638989e6827b 0x22bc46888cd10de 0x142c50e80c08a17 0x2cfc36240c1893e)))))) (q (q (q (q (q (w 0x46c25f813d0182 0xa4003849f123e 0x2443a4815701a6 0x216c0958f3e8183) (w 0xf1469d412b885e 0x113c22b858d0dce 0x140c04687b91c22 0x10bc60387bd0256)) (q (w 0x247c24f84bf008a 0xb7c3898a3a811b 0x234443788cd115e 0x1d2404688c70a26) (w 0x55c04880c10052 0x1c7a095c00701a6 0x270c1f383df169e 0x19d40e183890566))) (q (q (w 0x113c22b858d0dce 0x19942e58b3f1c22 0x23446385030256 0x10bc0ab86d70d52) (w 0x127c25f80450236 0x2440608029123e 0x226c00380d30e92 0x19d466586e6811b)) (q (w 0x247a048c44f08ae 0x12c44ef80d30c22 0x236014808d093e 0x1022060c2690421) (w 0x1b743e486930b9e 0x14c18b83150f0a 0xf3a029c557097a 0xe445d582930376)))) (q (q (q (w 0x2d7c1a6873e81a7 0x34c117818d0257 0x1db439e877f00ce 0x1cb439a842b086e) (w 0x3e4765872f0e52 0xe4450d84b309ee 0x34ea09ec2e71c16 0x155409e82ef1bf2)) (q (w 0x14c26181270aae 0xa400382e71812 0x34c209ec08d093e 0x55e17386b11bf2) (w 0x185466180710125 0x32d41be82810356 0x109c468886f115e 0x36407b8f631d96))) (q (q (w 0xe02049c57f0a02 0x12cc180842f003e 0x4f40ab8093031b 0x14c261811b024e) (w 0x302417385550aae 0x2340148007093e 0x13da049c1510afe 0x164446888cd0122)) (q (w 0x3413f844905e6 0x32ec30a82f100e2 0x3dc7b1886f115e 0x2462bf84b301b2) (w 0x1cbc3c683971e79 0x3d2c00f82690e72 0x10bc69d83010377 0x49c04882ef895a))))) (q (q (q (q (w 0x285c0cc891f0236 0x302417381510126 0x2340148007093e 0x3bac7b740918a02) (w 0x21940c680938956 0x4f4093885302ae 0x155c02980310986 0x1aa425d85490aaa)) (q (w 0x302417382f5000e 0x15fc014808d093e 0x25bc22b84f68063 0x24c213893880a7) (w 0x14c76788651d96 0xc343e587f31e4a 0x1aa425d84b301ee 0x127c60482e705ea))) (q (q (w 0x49c1778a170afe 0x285c0cc891f10a6 0xb9c048803101c6 0xa4003849f1812) (w 0x15444634031811a 0x246018800700a7 0xc0417f842f0375 0x2d209ec2e70966)) (q (w 0xbf20abc26f04ca 0x1e340ec8157100a 0x25d41cb83950b1a 0x143c6bf8f3d089e) (w 0x55e3b68a1705ce 0x19c0ab840f0c8d 0xc3439787290e7a 0x4f406c80f701f2)))) (q (q (q (w 0x66448f811b024e 0xc404880e3142e 0xbd435484bb0956 0xa4003849f1812) (w 0x34c0954031811a 0x19ba048c2e70722 0x24c43240d39e9e 0x34c285885b10a6)) (q (w 0x10cc21484310122 0x3c3420f806707da 0x15242a885550aae 0xb9c17a86a90976) (w 0x3dc25789df000e 0x1cbc3b68735061a 0x302407c87290e7a 0x127c01884b101ca))) (q (q (w 0x3d12048c029011a 0x34e48e89f3072a 0x103c457844911a1 0x112c212412b9ec6) (w 0xdf42b685630352 0x2194049853f196a 0x4ac42d88531ede 0x35ba049c0d90956)) (q (w 0x351c1fa841f0b42 0x24c2c4844f0852 0x66448f811b01a6 0x1f043e58091142e) (w 0x3dc07c830d0e5e 0x277c25784b101ca 0xbd435484bb0062 0x1c24f8c0905ce))))))))) (q (q (q (q (q (q (q (q (w 0xc82003c08d0052 0x3b6c58340298236 0x4e468a40319e82 0x23dc34d888c811b) (w 0x18046b085e68123 0x7e4273816a8127 0x4ae00388ce81a7 0x12fa09ec8870d36)) (q (w 0x55e24f891f073a 0x6360f2871b0061 0xa640ccc2711781 0x6ee2a48b448353) (w 0x9ca137c551123d 0x9ce1ba891b134a 0x97a177c6530bc5 0x4144e043819a36))) (q (q (w 0xe7621f859a820b 0x2eca207c1d3108d 0xe0c58c444980d2 0xa7e14f81c089ef) (w 0x36ca285c1fb07bd 0x1aba2c8c0d305e2 0x184630385cb8e2e 0x36ca30ac51f0d91)) (q (w 0x297a329c16b1912 0x1444366473f94e6 0x180432d8c688e93 0xe061b683808f73) (w 0x36ca3dec0711b19 0x34c6448805993e 0x1444258481783f2 0x42c1b68308909f)))) (q (q (q (w 0x225e1c889b4910b 0x20e247bcd1d0bc1 0x2f444b6490b83a2 0x24e60238dce921f) (w 0x11224a0c26f11a5 0x184c70c444985aa 0x25d61d78c96929b 0x19c24bdc2950dc5)) (q (w 0x18424cec67708a6 0x19646c149a589ce 0x26b617c85bc9357 0x16e21b2c39306c9) (w 0xd4458886870c1a 0x3e8c25682fe9367 0xb9c30683511366 0xd445308c6a9367))) (q (q (w 0x275609e80f113a7 0x3fc006806b1905 0x21ec2c8cc9f0b22 0x139c2bf88891ec6) (w 0x277e15b896c9113 0x4f41a88b111111 0x279e35888d29113 0x1c5c46648899112)) (q (w 0x4f41a88b10944b 0x279e3808a2513ce 0x289609e83511779 0x23422c8c1f90b21) (w 0x17924f3c12b13ce 0x36344a745e58c66 0x327c329813901fe 0x329c43b84e703f2))))) (q (q (q (q (w 0xbc427388048ca7 0x79c06c8f7501a6 0x20164f388c881a7 0x1bd24f3c6590829) (w 0x24a157c1c1055e 0x7c5b840938476 0xe440948b5e94e7 0xbd4072867905ce)) (q (w 0x3fc6f74a7786a2 0x1a5c4024a918212 0x16dc7d148058256 0x14441a88d2905fa) (w 0x75c2454ad185ce 0xc5c22a893895cf 0x24e624f84c3123e 0x2bd64508cf911f5))) (q (q (w 0x28a44828ad11159 0x1bfc09c8af506a2 0x232a514c11b027a 0x26cc47a4af58c02) (w 0x2332583c8a111e2 0x2c2609e851118f6 0x28a409c8b071192 0x28a609e812b100a)) (q (w 0x29d2583c5111bb5 0x2014463813d06a2 0x21046dc86aa94eb 0x2c2456180d91986) (w 0x231c288813d06a2 0x20145148a750dfe 0x201446346ab8256 0x20165808af88dff)))) (q (q (q (w 0x1bfc09e8e3710a9 0x2bec00646ab8d56 0x1aae35588d08dff 0x3a92514c0390bad) (w 0x1a5c3554a7583c2 0x3fc43646ab8256 0x2c4c0358a3d001a 0x28f60f6894f011a)) (q (w 0x2bee28d85091335 0x1aac095871b115d 0x15b402a4b09918e 0xf7c0de81b905ba) (w 0x2d544e18af3019e 0x12ca02ac1ff074e 0x1a4c52d80cf8b5e 0x1ac417380f1093e))) (q (q (w 0x2c6635588ae8373 0x2f2a58dc33f16e9 0x3834590c3170522 0x2cb6602861a9657) (w 0x234a59ac13910a9 0x2c625a1c7030aa2 0x250259acb351392 0x4ac58c87030236)) (q (w 0x36e42c449419612 0x7ac28880d91702 0x2c6438c8b431ab6 0x2a9a5a1cb090256) (w 0x16242a8848503b2 0x9bc094872d0ed6 0x356c56d80e501f2 0x214443382e70aa2)))))) (q (q (q (q (q (w 0x2cd446689411686 0x2c24355813d0a22 0x4ac58c87190e06 0x74c570426f91a2) (w 0x9bc55288d08d57 0x292a137cb09027a 0x12342124941876a 0x2b862b78b1e9497)) (q (w 0x1f2584ced10b11 0x393a58cc23b1aa2 0x124c2cf4b1f83d6 0x2cd600389588b3f) (w 0x1cba5a1c1490125 0x100c3498f5105d6 0x232c26185a107fe 0x5245b8809314ba))) (q (q (w 0x3c424f84bb0236 0x29941a888c90d62 0xba44024093827a 0x232c13085a10d26) (w 0xc7c689822300fe 0x299428480930642 0x1ac445788c9096a 0x184459a80f1093e)) (q (w 0x4f4095857f0d2e 0x33ec44d409391a6 0x269409e8855115e 0x22b225ac0930256) (w 0x12d443388c1199e 0x4ac4d2813d0126 0x4ac4d288548127 0xd44494889a896b)))) (q (q (q (w 0x22bc137813d15ee 0x24e4688093096a 0x22244308a2510cd 0x21743298904896b) (w 0x4e451e44b5896a 0x4f425a885309ce 0x194e30086ae896b 0x4ac34b80930969)) (q (w 0x9161228320896b 0x377225acf870969 0x23fc48288a31c86 0x139c35786051112) (w 0x29da402c12b04de 0x219c4288cf9144a 0x2144534813d10c2 0x2332402c13d100a))) (q (q (w 0x21da444c89b1366 0x3dc17a888901a6 0x3d8c57040d3827a 0x15fc24f8b511586) (w 0x139c34b80d306a2 0x215409e812b04de 0x24c25a88af100a 0x29344ea40d391a2)) (q (w 0x34c09586970126 0x15bc6694093915e 0x24e04988d081a7 0x231c42a8b071031) (w 0x12d604988af027a 0x4f4402ce37118d 0x12d604984b5115e 0x4f44638ad11135))))) (q (q (q (q (w 0x222634b88c89033 0x12d4049812b1032 0x5ba049c8d1115e 0x33242738203048a) (w 0x234c2a48bde848b 0x21bc19f8731123e 0x46c4f28c9f1e82 0x231c42a8203048a)) (q (w 0x28ea122c00712b2 0x12d60f583611db6 0x1aba398caf31efd 0x2066003895915ea) (w 0x234a4d9c49f19f9 0xb9c2d089b31b8a 0x231c09e809304de 0x9bc12288191136))) (q (q (w 0xfa2122c12b0126 0x1cc240cc1f715e6 0x2874437873183ee 0x18cc6ac88d30f72) (w 0x2bd424f88cb04ee 0x2bcc0f28f7e9367 0x219c3dc8a1d109a 0x217c13b86331ab2)) (q (w 0x217e24f8af51366 0x234a4d9c2df163d 0x226c1738cfd1352 0x168424f82df1366) (w 0x18d46ac49a990be 0xeb416383e69367 0x26cc46983ad8e62 0x233450e886f03ee)))) (q (q (q (w 0x215442f849f1352 0x24c137813d048a 0x6bc11042458256 0x1cc65a8886e84df) (w 0x1cc20c6c49f031a 0x226c0dc88d30ab6 0x4f424f88c7031a 0x213c122812b0126)) (q (w 0x4f424f824501e2 0x63630286ae8127 0x234404988890255 0x6e60fb83ac8127) (w 0x2922122c4031b2d 0xff42f243ad8452 0x3d5400f84b28bcb 0x75c41247318602))) (q (q (w 0xc041a68210904b 0xfc4772485f85fe 0x3c424f84b30962 0x26a423c858c9353) (w 0xe2c7c749a983aa 0x27961d08da893ab 0x7ac1b0837b06d6 0x28f60318e76944b)) (q (w 0x7542a889a902b1 0x1fc19149a981e2 0x1234249842494ef 0x2dc43b8830495a3) (w 0x2b8600983048ee3 0x1e9a57ac2e71c15 0x2cd61938b1f84d2 0xb7c3138f3307c1))))))) (q (q (q (q (q (q (w 0x6b60d68b669693 0x24c095870d118d 0x24c2a88992969b 0x4aa4c9c12b169a) (w 0x247a544c0931512 0x17743734b5f9326 0x21544c986c50c6a 0x4ac38588cd1136)) (q (w 0x234c5af811b0126 0x177609580930dee 0xb241108aff0bf1 0x94c128805d05aa) (w 0x344658099047a 0x379c356889714ea 0x21bc41c80ff00e6 0x2a244128f991702))) (q (q (w 0x4ac38586f705ea 0x2d7c08d89930126 0xe4409e8b4d1952 0x1c3c45788550bba) (w 0x1bdc469812b0126 0x3d5202ec12b0126 0x127c4d484b31dfe 0x56408f81231512)) (q (w 0x2d3402e80f103aa 0x24c37b88d3027a 0x28d4049405d8256 0x26c202ec12b00ba) (w 0x1a5409542218132 0xcbc1f140938126 0xcbe0f28a3b0257 0x127c50e45dd86fa)))) (q (q (q (w 0x17e42ee886e8bf3 0x4ac1f445dd915e 0xec60f983b10257 0x1774457805d118e) (w 0x4aa09ec13d00ba 0x1a54467412b83e6 0x17e61bd83a08bbb 0x1f2a356c2c707c1)) (q (w 0x127c2588b091a4e 0x70c47b83e48d8b 0x113c6f5858d0712 0x140c708844d08ae) (w 0xff402286c50a1e 0x127c2a88a0f123e 0x289442a46f78dae 0x23d42f988f08e17))) (q (q (w 0x225e32d85e28e1f 0x1c4c2ee869d1b61 0x1b8209ec13d0e16 0x283c1f785031e5a) (w 0x1cc47aa84b10d16 0x226a1f7c49f12ee 0xcbc43d470b9692 0x140409286d50e16)) (q (w 0x127c50e84b1123e 0x1d20abc157110e 0x344c12981af009a 0x294c44d88c7040a) (w 0x17ac0a880e31196 0x292a026c2df000e 0x18844cb86850a5e 0x17bc46386251192))))) (q (q (q (q (w 0x1c2f582df009a 0x34407188a6809b 0x1a840ab804d11ea 0x1d609588f4809b) (w 0x224403e83a50d59 0x5440788f750cf2 0x220c37b891680fb 0x5620abc0070bd6)) (q (w 0x3bfc64542058386 0x48c08f862192ee 0x70c2c5850f040a 0x38c03e815716ce) (w 0x199400385f10be6 0x1a7441341578dae 0x12c2102c0e3000e 0x3de424f86210a3a))) (q (q (w 0x70c0ac8123023e 0x55c102851d96ce 0x17c433286d700fa 0x1a8407180070be6) (w 0x38c44d404d809a 0x24a203ec8d3035a 0x234a060ca5b0182 0x13403e4157835a)) (q (w 0x1f60a88be8809b 0x1c4c585b512ed 0x2782102c887035b 0xf9429783a11496) (w 0xb7c31281f31b0e 0x54425d84ab118e 0x15442a480070bd6 0x1342a88075009a)))) (q (q (q (w 0x147409588a080eb 0x152425d807d131e 0x1c2f9804d0aa2 0x263a03ac6a100ea) (w 0x1afc2a48f7301e2 0x1a5409e8075009a 0x55c44d404d8bba 0x4f42ee8075009a)) (q (w 0x29a026c6a10d2a 0x81444d40758466 0x17ac2d2898900ea 0x228a03eca43000e) (w 0x26244c7869d00ea 0x1c2f58b4f00fa 0xdf4521836b06f6 0x4f42ee804d06ee))) (q (q (w 0x263c4c88bfe809b 0x5442f9882d1126 0x15443234075800e 0x1f60a8898f01c6) (w 0x171c1f787e91141 0xff4398868b0dc2 0x247c25f8123023e 0x221c0298007093e)) (q (w 0x1afc03a807d1c12 0x1c5438985dd027a 0x23f2029c6a1009a 0x234a03ac8ff0be2) (w 0x136029804d0dfa 0x225a029c0f10359 0x22ba03ec25f14ae 0x195c695404d809a)))))) (q (q (q (q (q (w 0x179209ec371070a 0xed44ae41578446 0xdae09c816e840b 0x266a1bdc7351b45) (w 0x18ac36a43ef85d2 0x19d21b8c37104be 0xadc6d1451d8dbe 0x188631b8e3e8a5f)) (q (w 0x31f2312c109151d 0x1c246e2462b89b2 0x19e626c8e268caf 0x321a356c1e71cb5) (w 0x1be409e46f78e0e 0x2e00580a4827b 0xf4a052c1eb06c1 0x1414e43618616))) (q (q (w 0xf4e1ca8c22853b 0x3bea385c1e5135d 0x78c22447318076 0x1fa61ae8e068893) (w 0x32da005c4230015 0x3fc13f489383e6 0x9ce0f2827284ff 0xd821d8c7150761)) (q (w 0x17cc57e43618dae 0x225e2f680928e2b 0x39fa47bc5ed00b9 0x378c69e8d1308d6) (w 0x1fc59b884891ff 0x73c0ea884c922f 0x263e542885492bb 0x298214fc29f077d)))) (q (q (q (w 0x1b9c0bb83bf878a 0x113c22b858d0dc2 0x15442608a0f008a 0x140c7084177893e) (w 0x130402286c50a1e 0x15445078177093e 0x55c3734177893e 0x140e2a88a0f1c5a)) (q (w 0x127c0bb86c58722 0x1f20bbc0070bd6 0x17842ba8c4b0c52 0x19b43278cb1076a) (w 0x1c2f588d30df2 0xff468f46298bba 0x8ec53b88090236 0x232a336c0070bd6))) (q (q (w 0x177400389938bde 0x18a631488c9132f 0x231a4c1c98311e5 0x179a4d4c5c502ee) (w 0x127c4468a0f07fa 0x26a411d80070bd6 0x12bc69085be9353 0xbec20f868707da)) (q (w 0x34bc3738deb0dc6 0x377c5d5829519de 0x30245c680f91a4e 0x22841c88a1b035a) (w 0x5de2e2849f02ee 0x16fe44186c51119 0x5dc47886c51145 0x1c2f5849f0b7e))))) (q (q (q (q (w 0x177402686291352 0x1b54313866c82ef 0x16d42808305067e 0x1c24f89770962) (w 0x189c06245bf8bba 0x272c7a988550596 0x15fc2df80f701e2 0x5dc443823b0e22)) (q (w 0xa1c313822a818b 0x377c0f68f530596 0x36407b80f91396 0x6b46048b8d10aa) (w 0x226c1c880531436 0x1c442bf85c5093e 0x13431480c502ee 0x265c46488870bba))) (q (q (w 0x12fa026c69d1192 0x1a8402640538b8e 0x3164c988c8809b 0x1a03ac82d00e9) (w 0x1a7402685dd1b62 0x23342f888ca809b 0x6b609184c082ef 0x165a115ce930799)) (q (w 0xb425c42cb891e 0x171e6b9858c8b7f 0x3a4c1e6852f079d 0x20c08b81aa8a5f) (w 0x6dc6ea80b88c4f 0x2840e041b782fe 0x9b413186768c53 0x1b1612d87b08cdb)))) (q (q (q (w 0x3a4a3d8c23b1ad1 0x1124006482d857a 0x28605084248893 0x134441c69f1185) (w 0x20c0f381b6911b 0xd0c1a98790836f 0xf3441683d0932f 0x129435b84fc905b)) (q (w 0xcfc54b49a98aaa 0x16f600a85bc935f 0x14bc41682571b45 0x14be0348f4684af) (w 0x17a2416c2e905fd 0x13144b983fd0c66 0x18cc70d8b9c8bd3 0x49474c81251b9a))) (q (q (w 0x27862538dde9363 0x387c13483270661 0xc5c6c78a670522 0x494173898b1c1a) (w 0x34640ab8972946b 0x41c55d4157945e 0x13041cb89e0820f 0x27860928d2d1a32)) (q (w 0xd34182826307a1 0x154409281569487 0x1544492850282af 0x298602384c48a07) (w 0xf3253ac129062e 0x10b43384a8583aa 0x13434f88d69513 0x346453089e0951f)))))))) (q (q (q (q (q (q (w 0x4f44dd49e1824a 0x27c1de82b0827b 0xb2632d82370592 0x1554530c4a50981) (w 0x1ca43a880fc9577 0x2c262538e2495fb 0x130231cc1e30c71 0x2cde57e8f77094e)) (q (w 0x2d525a4c0e10e69 0x2e25a6c1390476 0x4444a340b98132 0x35ac00649478206) (w 0x2d9611d8d3296bf 0x25a25b4c0f31b01 0x3a449949698272 0x2dd61038bf496db))) (q (q (w 0x26aa2b0c5611961 0xb3c5a749ab8ad6 0x2eb61ca8790973f 0x2bf25d8c5170b1d) (w 0x4e45aa4b099612 0xf3415e89d496ab 0x11fc5d84bb387a2 0x14a66f085289763)) (q (w 0x10925dbc0991ae1 0x15442e344918922 0x1b8414c86488b8f 0x2f0e34489250c93) (w 0x12fc26080451c21 0x2f560658692978b 0x299a512c7131449 0x2dda0c8c191031e)))) (q (q (q (w 0x141e2c6858b0a0e 0xf7a5ebc6351a5d 0x2bf25eec233169e 0x76c4cb4be58036) (w 0x2f9e3e68bb39766 0x221a1f7c3ef05fd 0xe2c1984be98d4a 0x2fd649f8317071e)) (q (w 0x2f9a5fbccbd0849 0x37439c4bff9762 0x75442a4c1581da 0x309e3e487849833) (w 0x16f655a820d0b79 0x310e00980150b81 0x313634e85c50189 0x22da632c69d0189))) (q (q (w 0x24c2639c8b90bde 0x290c18282eb0246 0xd3c07482ff02b2 0x2b86570815e98f7) (w 0x31ee1a780e918f6 0x31fe45d85f3116d 0x265a641c3910799 0x1a3c7554c8781ce)) (q (w 0x3246241866e991b 0x226a64bc893110d 0x1a844434c9981a2 0x5bc0818d8c993f) (w 0x7b409c808d1626 0x27bc0b54ca989c6 0x3c0c5ce49ef9626 0x32b60e38d0c973b))))) (q (q (q (q (w 0x32be09184030989 0x31ea65ac4a71b25 0x100c5714c7b838e 0xe444d84ae38246) (w 0x32de689889a9363 0x226a57ec0c315f9 0x75c41849b19362 0xe543724831839e)) (q (w 0xd0417e4cbd8d72 0x377c3bf820d0f12 0xc540948459045e 0x33061738a13171a) (w 0x1aba665caf307c1 0x16c18d4cd389b6 0x13346668c6c80b7 0x159c38086af0dda))) (q (q (w 0x135c2664c6d89b6 0x33a62a486e699cb 0x33ae1c4814d063d 0x332a4ffc9ff0961) (w 0x31aa665c23305be 0x15b41654cfd8c16 0x316c22889648597 0x343638e8e6292cb)) (q (w 0x2a257cc22715f1 0x6f44c284710096 0x1bec156404b82c2 0x58666684168153) (w 0x11c634882eb0ee1 0xf561ea89c3169d 0x1dc62a9863b0dcd 0x17824c2c5331501)))) (q (q (q (w 0x33fa540c6590816 0x4ec65d4d1586ba 0x34ae46289611a37 0xbc46b58db31975) (w 0xc343f18ce09a5b 0x34c635885f10be6 0x15446988cd1136 0x3dc4e580db05e6)) (q (w 0x62c46883c105ea 0x36c202ac49f000e 0x221c06dc6a51126 0x156003813100aa) (w 0x156c4668d3111a5 0x36c44389cb05e6 0x1c40b381391136 0x1c24f8055001a))) (q (q (w 0x2344696895f12b2 0x3640c582f11a56 0x15642a88c703da 0x36e4b785e5097d) (w 0x460ae801102b1 0x4c61aa83451ba5 0x1e320c5cc3f083d 0x3afa2adcc9b17da)) (q (w 0x2c2459b45e58ace 0x257e282841e9127 0x12c401b801516dd 0x2c260ac815f096e) (w 0x57401c803b0bad 0xadc5ec4b37981a 0x2f8c1e74d2b856a 0xbb401c8a4897c7)))))) (q (q (q (q (q (w 0xc5418c801102ba 0x2272008cb8f17c6 0x187a524c89f009a 0x2dfa30fc793102a) (w 0x2bcc4384b7f88fe 0x2c5e2738b1697c7 0x287e0fb8719143d 0x343257bc70115ed)) (q (w 0x136c3084d0d83e6 0x1a2c67e85c29a5b 0xd4418282ff040e 0x34c61a882fc99fb) (w 0x37d2699c3510795 0x256c2ac4d39886a 0x34ee2b38d8292b7 0x16dc25c85010da1))) (q (q (w 0x3e45c24d4787d6 0x266a6a5c2e701ca 0x11cc37a4d5188aa 0x39475a44738382) (w 0x358e25184b09ac3 0x1eac1b14d6981ca 0x35be23184168f57 0x35c63c487970581)) (q (w 0x313e2ea8c4f0ba5 0x12e2623c505188d 0x159c5934d738a72 0x35d621e8598964f) (w 0x2bb26bec52d0b31 0x1b4253cc51f14f2 0x7441e84d89895a 0x1fc42914d8f857e)))) (q (q (q (w 0xe445198cee9b23 0x15540d64a338d62 0x3742918735094a 0x1fc407680f101d2) (w 0x364e0788a34835b 0x273a6cbc03902b5 0x13524e7c4dd0276 0x3bc39a4d998af6)) (q (w 0xaa43314da981be 0x25d2154c5e70bc2 0x82c7c449758af6 0x2b0a6e2c9f706b6) (w 0x266a6e7c35d01d2 0x14341a5835f121e 0x138c6b94dd78a42 0x15b40f6800a9ae7))) (q (q (w 0x157e2af8ccc8017 0x130a2b6c7051961 0xd7c3654cb18d12 0x2c426edc793129a) (w 0x1ac450c8dfb1bae 0x42c68b4dd78c1a 0x377606e872c9a2f 0x2fce2d08eab17e5)) (q (w 0xc0a069c70101a5 0x2d4448943039582 0x163a6f0c04d093e 0xbc2df4de58a2a) (w 0x2fc23380b6805f 0x3b6c197446783f6 0x1a2c588432f9476 0x178423784cc8b7f))))) (q (q (q (w 0x14cc23384249bcf 0x102c57744678a82 0x167e29b859e95df 0x37ae138826707a1) (w 0xc126f7c389127d 0x1b2a6fec0e906ba 0x3b0422a8e7b1a42 0xbac49d80ed0986)) (q (w 0xbf4182868b0d22 0x381e753858a9277 0xb12704c2e71a61 0x1cd43cb81230c5a) (w 0xf3414587910f12 0x78413f4e0f87a2 0x68c1c381aa84ff 0x2c865908314870f))) (q (q (w 0x320a6b9c10d1ae5 0x40c3de4e1386ae 0x163a70cc16f02d6 0x1b2a70dc5110af2) (w 0x31dc15983e9067e 0x292a63bc6b10c1a 0x18ec57d452d8a5a 0x30ec35b8aea9c4b)) (q (w 0x2bae3e287c70f42 0x1342713c14d1a25 0x7cc63b4bcf979e 0x2c8e2088b229c7f) (w 0x2062727c57b0ca1 0x2f0240cc1f716a6 0x5a9c395072e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(4,954862087519248519),(5,1013423726082072711),(8,19647332212725034982252566),(16,9371648620262064889941),(20,12282282007),(23,990910679572848773),(24,1153027619761160349),(37,4401753353801517744990785513848969),(38,16979255381),(41,4095650118955552137298),(42,106109314727957),(45,8486430124843791212694),(46,141294224203861),(58,1080990369707925609),(62,1148545463831969964),(63,12819292332),(70,1013428675696337044),(72,123153356161076),(73,6980034645),(75,1216014784571498502),(80,119860458823823),(82,140750441906329),(83,8560316169884131492006),(84,77078356133924276428062926),(88,5476443726140886613743508215889926),(92,7674566190327542120583),(96,88255274563518880117104644),(98,126459139006569),(103,3726688205987186515988),(104,139103321989303),(105,9408960997608910422173),(109,574473999819390250738065793106),(113,423386199433338905),(115,1823973793681547270),(122,720660063086346386),(130,99516339634323),(131,8117526762517664342163),(137,117108257234996),(149,140752589430972),(152,314474552415622775944287592494),(155,106115154198660),(158,77380661434357069687218333),(171,70126220505421030774726681),(176,8486502191785355886791),(180,7969714099905612644497),(187,131956831363177),(193,104466222637203),(194,88255274419400942658158596),(197,123315045723609250320875537),(198,140754200338648),(200,418865005472260125),(201,1013398437112578076),(204,32945590042491546430193692),(206,4612194982366663966756),(212,274855634311405921422960656412),(214,8214690355266556165292223898001429),(215,127555161342085),(219,68007870329103000978653317),(220,1153061705292685465),(221,140200484135007),(237,508942495712141344),(258,17114325164),(272,7305734894393895223431),(277,14905541204448148553760),(280,247613699744590872965927837702),(282,792729752691744903),(287,1085495069048758447),(290,31133160660864922755940356),(299,14905541230836763238432),(301,220455974060076),(309,1324114369768120326),(311,70126110063690805182513317),(313,106115020071060),(314,132506520682669),(315,1121527164670107745),(316,1153058409375604889),(317,9445818464106941382829),(318,1121523314164293758),(319,999920074092650643),(320,8744747577974843482260),(322,626470504595802700874704461969),(329,30239925592079),(334,1324114371378864147),(335,628940642424331268322118254734),(336,86321931673749),(337,563003834994483255),(338,12282355862),(339,999899734335553686),(340,9372026980913873797318),(341,84023517582450822507331602),(342,9445881515601102094542),(343,77077876473537963310186646),(349,2271852729299684337512623165022254),(356,140203236122769),(357,8302025743848468381841),(360,8892267488468502978700),(364,106115355779217),(365,1139543209829392544),(369,6494042131851214160008),(375,1085495069048692902),(376,87971199090823),(377,132506252222621),(385,4612100382582011887636),(390,15089828512194930057237),(391,572024230469156911),(402,67102504287608916336156822),(407,17181450397),(408,3763397025106856566790),(432,9408663684156731105303),(434,572024227247915055),(436,1139543209829179545),(437,972878135564640392),(438,103915996954781),(439,139100905971886),(440,77380587498742194661343389),(444,1153045212618506412),(445,19647295310230786880356356),(448,1148517422460141725),(451,5111711971772587458231506138464396),(462,77379997225459182223335584),(464,12953575596),(465,140200686117036),(469,972883632652992648),(470,255033179546521786635035754500),(472,16980385985),(476,86322065752196),(479,4538191810746502094868),(489,69826370822199),(490,9334921799941246689430),(503,222852783929026279072388710420),(509,15302434957),(519,9150233644883486449689),(527,224306412503116),(544,594278926303732231058777817224),(548,779209056996958340),(556,454899300049502253),(563,547233879785268492816664854664),(564,118761685901462),(568,30226281707103378114510854),(569,9408839390521353044118),(570,1085494518219399313),(584,1085487370991141009),(587,72845344589573134576918664),(589,8301953676907440742550),(596,14351972260597132320786),(602,140750441652377),(615,67103352950413652806238343),(629,69823731201487537983512728),(635,1139510222534189209),(641,70126220505421030774784055),(643,15053052124237509427229),(645,7121298999746992775313),(654,38387564205351728073662512),(660,37480131907821365579317276),(662,8892344074954493010124),(663,891803995751981191),(666,139102919516317),(685,14610384306913283522592),(686,4649007398023202455628),(687,1013430327178879111),(688,9445881516150925041883),(690,8486515702584237539465),(694,1148550411634614494),(700,68725181653069),(712,1121520016770179225),(719,77380144799408472895103136),(721,213861857525859),(725,15503646873),(734,31435797993665150559920133),(735,563012082606768179),(739,572010484829118496),(741,1121528813937500376),(742,4501505510174120886311),(750,2072696),(754,1148557008301646014),(756,8523143429417253658646),(764,139101174489277),(766,140204444623079),(776,136905372737752),(778,563017030879059997),(782,1639378441399312433),(783,37480722248663321169739820),(784,34156250045217882449068076),(786,66497856775238581711151237),(787,66498779238544706290983045),(788,8191286718314249896081),(789,999917329071923353),(790,144128933447737351),(791,138554573168781),(796,9335043388883103547537),(803,8264952076524132671509),(804,906210496653181138927253831743),(805,12282159236),(806,100615448576132),(808,140203907596481),(809,140754200355032),(811,17114603713),(822,508963937866588197),(828,968391028141875336),(833,77380661380308928101482672),(853,508960090381033489),(854,1013428127954239645),(861,490925348289396781),(862,9798991877),(864,14905541237437054328885),(865,14905541237436853002284),(866,4648863265240792809516),(871,8032113996839893140672429026410520),(876,7423676388582859890083266424193084),(891,1148550409084133536),(895,109413689081988),(901,8117436691626507608212),(903,8855464099249048592480),(906,54709354136824269641654364),(916,213856219611140),(917,8191210140627708854419),(918,216055242866692),(919,218254266122244),(920,3689691127350883926025),(921,213858904293420),(922,222652312633348),(923,3318039),(924,224851335888900),(925,468429892288651341),(927,37783101313563761207640132),(928,3252489),(929,3318025),(930,3350793),(931,3219725),(932,563017030140862524),(933,3318029),(934,3186959),(935,3318031),(937,3252501),(938,3318037),(939,3350805),(940,3186967),(942,3252503),(943,436900846606229533),(944,414377898519330836),(945,3350807),(947,3318043),(948,3350811),(951,3318049),(952,572019281593229374),(954,3219749),(955,3252517),(957,3350821),(958,3186983),(960,3252519),(961,3285287),(963,3350823),(964,216057927548972),(965,14646976032994075500562),(966,217707194990636),(967,123710025187532),(968,222105241501740),(969,224854020571180),(972,3285297),(974,77380144799411771899764896),(975,213861052039244),(976,216060075294796),(977,220458121805900),(979,37479061866046405432672284),(981,123617240136390028231540764),(984,1044962121505759366),(986,3350847),(987,3136266277794537988117),(988,140204444541103),(989,3252549),(990,10268852361),(991,1319609671501783044),(993,3187015),(995,3252551),(996,3318087),(998,222657145061452),(999,14942268070955837972498),(1000,217709342736460),(1001,14647120165776485146642),(1002,14757800630218742456338),(1003,15052948535398095282194),(1006,3318097),(1008,218259904036963),(1009,224307217989731),(1010,216060880781411),(1011,222108194734179),(1012,68725181423645),(1014,14462535618802949210158),(1015,3763586205431351590988),(1016,3318109),(1020,76473450434700800018735264),(1021,3318111),(1022,1134992872366907445),(1024,1842018978516606982),(1025,3252585),(1026,8264704341708907126809),(1027,18135842856281024290144260),(1028,127558852591799),(1030,2361467000100808409132),(1035,9187491977381308211348),(1036,9445881489758954430617),(1037,140200014872726),(1038,105015239254048),(1041,9445881516151260635312),(1042,508960088569397265),(1043,8855464076159304409142),(1044,125352446664809),(1045,9298240002412830990441),(1046,32989308690452),(1048,702640713217089569),(1049,1013415480079679516),(1051,88514981232656),(1060,67102135280663800793243798),(1063,563003285440184340),(1071,88255274473445787856699396),(1076,15503704247),(1089,2072660),(1090,815247201072816281),(1092,2039908),(1094,2072663),(1095,85767611654165),(1097,232759024621407228233905127428),(1099,508963389520404565),(1147,9482135417276229935189),(1151,127008962691255),(1157,79169199546393),(1159,4686022496006420889647),(1162,463924093772251215),(1163,67102135271650004267352209),(1164,99517413433477),(1165,103366241001605),(1166,69827377741886),(1167,51682885672982),(1168,67626139820100),(1169,68726255427661),(1170,69825297276990),(1171,382838957635182617),(1172,382838957366747161),(1173,1148536666665377990),(1174,382835107532316694),(1175,1747451633954234372),(1176,3689546993467687747588),(1177,391843406298685460),(1178,4685981958661636407358),(1179,67624126308374),(1180,252566065286988412263367589892),(1181,309516142871203859368608210966),(1182,959353042293014660),(1183,34088551882774),(1184,9408839379524223475862),(1185,140202162692249),(1186,99516071190662),(1187,117108257251477),(1188,10268893316),(1189,270245118056046617),(1190,37783101318059662709833774),(1191,1013428673683046536),(1192,495453140528439366),(1193,136903761535060),(1194,119305065365528),(1195,119307280253024),(1196,119305065463832),(1197,3542202753600629358668),(1198,702645111263600673),(1199,15053106167432971141196),(1200,119307280056406),(1201,7969682573058013659200),(1202,3837386685927398170694),(1203,106115690905654),(1204,140200014823577),(1205,17114259606),(1206,4685981960860726591535),(1207,69827377872990),(1208,15101255833),(1209,572017632124526614),(1210,140204444410049),(1211,47834460618772),(1212,69827377872958),(1213,572024227046481959),(1214,33854018585804027250196524),(1215,572025878461554743),(1216,127008022601863),(1217,8486529217774857560160),(1218,140202431127709),(1219,689132662241525788),(1220,12953534641),(1221,30240126828564),(1222,1153054008711544992),(1223,85772108210197),(1224,15503728823),(1225,126451958227045),(1226,84122639433780),(1227,1819489987679600669),(1228,16979230772),(1229,3320765255823988736044),(1230,508966138500735024),(1231,2039860),(1232,983092),(1233,37782916828106975730901013),(1234,136905372737689),(1235,12282150975),(1236,572007736318550042),(1237,1148557008704381135),(1238,31435797993673398306627605),(1239,869295345208918077),(1240,70126220753135502954602521),(1241,4686036006804967399511),(1242,572019281996005438),(1243,121510330744989),(1244,77378373745324965554774164),(1245,9445872508949925167261),(1246,136903761535062),(1247,119307280253014),(1248,86321730322579),(1249,104465886994582),(1250,140200551833772),(1251,9297843613625530097688),(1252,12953510038),(1253,98966516178965),(1254,1085495066498465928),(1255,123709488152729),(1256,69825498669118),(1257,563009331411722260),(1258,1819489987813892140),(1259,46733808001044),(1260,9445881507353825247385),(1261,8191340745016902598798),(1262,1044941228570157192),(1263,4685981960860726730799),(1264,38387158331941710465277956),(1265,118207768879236),(1266,1153027619962585248),(1267,9408915964910768808070),(1268,127007486173270),(1269,563017030140600349),(1270,14967038078),(1271,7969952794534355320966),(1272,117108257235078),(1273,69827377725500),(1274,571992890495352870),(1275,563017031214342189),(1276,707149264137011332),(1277,86321931657350),(1278,7969714102104837128325),(1279,414377898989232148),(1280,201766424133708),(1281,33854018585810625662386222),(1282,4685909891719199383577),(1283,508960090381361169),(1284,32989040255012),(1285,3689754181594427990020),(1286,37783101313563761207377956),(1287,572010484829143110),(1288,571992890495336480),(1289,34088551882790),(1290,99516339626118),(1291,51682885673030),(1292,69827377856604),(1293,571992890495377446),(1294,436895898602479645),(1295,9187564022332707283097),(1296,140754603065559),(1297,106115557138606),(1298,139104395731097),(1299,8855464076159572877366),(1300,3837386691973973352455),(1301,633901471333153050184327495884),(1302,9445854489604888641688),(1303,4685909891719534927897),(1304,563017031214440493),(1305,4686036006802416959543),(1306,3763527634444456501268),(1307,10268778512),(1308,106115691421853),(1309,140750441808029),(1310,15089828479207433445385),(1311,140750441791645),(1312,9445687834974842683420),(1313,292763115857379348),(1314,508960090515308561),(1315,633901471333153050184327233708),(1316,1139528367697477686),(1317,1085491219885859020),(1318,131956697178221),(1319,201764276387884),(1320,563017029805252677),(1321,15503515702),(1322,141304358969408),(1323,127006076666023),(1324,8117414171977224265868),(1325,382836208453320729),(1326,125350030385157),(1327,563017031214735452),(1328,51683154124822),(1329,869299194304921745),(1330,4612100396326712680473),(1331,32989040254996),(1332,562985691240636436),(1333,563009333223923732),(1334,141303955857534),(1335,68726725247027),(1336,563009333559468052),(1337,3136216737647807332357),(1338,423386197420032007),(1339,100616858026134),(1340,562996686692261908),(1341,563000536661000252),(1342,2039932),(1343,122060556427421),(1344,1148545463832207567),(1345,436895897662758937),(1346,436884902144081945),(1347,382835108740366361),(1348,4169459613797410512944),(1349,81073589989720068),(1350,79172421296209),(1351,139103254085719),(1352,7969714102104837243029),(1353,864776896871931929),(1354,69825297104947),(1355,869298094457880736),(1356,436895898602283028),(1357,391858252256043033),(1358,436900846605959197),(1359,436900847075696665),(1360,572010484829167686),(1361,572025879736918108),(1362,4612122915425703338009),(1363,563003286044188704),(1364,122602056810528),(1365,7969714102104837226630),(1366,113263389155483),(1367,314473646348514927369418973228),(1368,30240126844950),(1369,563003286043729937),(1370,238708374114467845),(1371,869299194305052829),(1372,118761685434463),(1373,69825095983126),(1374,9445818464106941358256),(1375,62870636653085369849487502),(1376,68725651243059),(1377,563000534983155732),(1378,140203706269759),(1379,117110270566547),(1380,140203706269883),(1381,7084252354570109820981),(1382,1040437078246555702),(1383,563009333223759901),(1384,132506252427473),(1385,720660062952030231),(1386,118757994471572),(1387,140750441652369),(1388,382838957232504861),(1389,562996686222671901),(1390,2039892),(1391,999887088206897294),(1392,2213847997219260760069),(1393,4058752127208035393543),(1394,67626274054214),(1395,831929559901757939104627564577),(1396,562997787881611289),(1397,98834371735454046510235724),(1398,562996688168656916),(1399,1040455223477985487),(1400,1013430327178879174),(1401,106115557081245),(1402,382841706145816605),(1403,140204444491959),(1404,4058752127208975163439),(1405,37782363340203724858834988),(1406,25388475337674377253666820),(1407,1144046262788087982),(1408,38387490413869084560539692),(1409,468430991934283783),(1410,1148550409084117152),(1411,4686035998007666155573),(1412,27808430148951556166459412),(1413,77380144799411771631329440),(1414,9445746394417134698656),(1415,77380144799408473029337248),(1416,563017031214735420),(1417,972865490711134341),(1418,1153058409979633880),(1419,1121528813870391449),(1420,9372026980363983577238),(1421,869291495843684413),(1422,33853944789827131569438764),(1423,37479061866046405432614940),(1424,38083524775852071021019158),(1425,1040450275608289415),(1426,140203236270263),(1427,1148541614467752086),(1428,103366240837765),(1429,20937105661722705870220209271324483606),(1430,33853944789819433645621292),(1431,1153027618216861757),(1432,1085473625753428145),(1433,127005875159175),(1434,37479061875055253954797596),(1435,299612925378856203508879925255),(1436,563009332753956893),(1437,9445746397715736297553),(1438,1148541614534877334),(1439,55313890842610679671480414),(1440,140202833797313),(1441,1121523315171057815),(1442,140202632265839),(1443,544992186539229222),(1444,14942101406429315383300),(1445,140200686051478),(1446,127006546518169),(1447,139101174472878),(1448,562996688168853533),(1449,314456115116164926995905740828),(1450,106115154362521),(1451,85770296107069),(1452,138548934615101),(1453,37783101318059662709923844),(1454,17114259609),(1455,7969714099905478410374),(1456,9445818439364506919072),(1457,1153061707238981804),(1458,127006345191577),(1459,1153060605781270688),(1460,454892702778236933),(1461,1747442840008957956),(1462,3209981195944173215769),(1463,3136320334185749331972),(1464,382843355748802580),(1465,1787959290313760772),(1466,743160466218213477),(1467,1837530776884428881),(1468,1270064574820999191),(1469,69826371133531),(1470,123315119582654135588864081),(1471,4169459613798752854093),(1472,720660063086346256),(1473,118209647976595),(1474,212944427136656475319624056836),(1475,3173083187703512612868),(1476,37480722248671019093557292),(1477,490942942623146004),(1478,47832917008403),(1479,34088551653395),(1480,14429986999),(1481,1117010918040862774),(1482,572010485097168925),(1483,572010485097603104),(1484,140754602877111),(1485,414377897445457925),(1486,38387195193890916597440534),(1487,1139543209829441713),(1488,37478951172067865758367772),(1489,140204712845505),(1490,1153061707843379407),(1491,572019281996062790),(1492,34155991781788153232621605),(1493,69822679752751),(1494,14905541203348301398060),(1495,9408924951217557602461),(1496,508960089374457885),(1497,14905478154053029724189),(1498,508960089911697440),(1499,8191210153272293859463),(1500,4685981960860727042128),(1501,563003285440167968),(1502,572025879736918076),(1503,76170739305852197136924732),(1504,19345063877848428137775132),(1505,110621398472192531379150926),(1506,30831076793430702073430092),(1507,37783101295547713162223652),(1508,4648867771589467684908),(1509,4648867771589669011500),(1510,68725651243067),(1511,122060287959172),(1512,69827176046639),(1513,69825296998447),(1514,549493036112076819),(1515,572019281995980887),(1516,4132476041012858945552),(1517,1148557009375576286),(1518,76471679389622293513953440),(1519,1153061707239137463),(1520,1148550411030372535),(1521,7822288785896458846236),(1522,25388807397082652290990086),(1523,279801652587471656091822325789),(1524,1876020),(1525,563007134804648013),(1526,68725651284027),(1527,8117436686676624883865),(1528,468430992672219143),(1529,3837386693622905561120),(1530,252559415088166880182555295750),(1531,9445881516150052454590),(1532,869298644079050780),(1533,1135029716073300092),(1534,486445941273698372),(1535,279803768650386846661162041373),(1536,468429892825489444),(1537,787368252881775604444546121774),(1538,200664764760108),(1539,69825297129531),(1540,391858251249393671),(1541,441403896880578610),(1542,544992186538844167),(1543,572024229395554336),(1544,572025876515348512),(1545,4501496501875354517541),(1546,1842001386330562566),(1547,4612172464368527114300),(1548,83569393803297),(1549,631425591512805177070622081214),(1550,118210252169382),(1551,972895727079120967),(1552,572024229395554366),(1553,69826370846779),(1554,1153061708514443471),(1555,2679079),(1556,571992890025566240),(1557,1153061707239055532),(1558,314465183056012789434441646124),(1559,50583642480708),(1560,1148550411634352305),(1561,9445818439365111021713),(1562,38388006931716396070641746),(1563,140754602934444),(1564,1824027674583752780),(1565,1783495277937418316),(1566,17114521783),(1567,563003284902903825),(1568,563003286044024861),(1569,486445941138726917),(1570,3984965149814424215629),(1571,68726725288027),(1572,77078319244940828349309135),(1573,16174760113),(1574,139096341946471),(1575,98531513050719486512644174),(1576,33853944789819434383802372),(1577,2271899776764091374508365482336317),(1578,463906499438460975),(1579,463901001544548359),(1580,2089231806845254059076751080964100),(1581,468430992672694351),(1582,9799082121),(1583,292766964148019217),(1584,12752183471),(1585,1148538315999994054),(1586,139103656943721),(1587,454914145603756037),(1588,1148554810150944999),(1589,563017030878896181),(1590,140204444491991),(1591,123709890928846),(1592,563003286043729945),(1593,8486529200182671515712),(1594,572025879736934494),(1595,633883636688441236072824627301),(1596,569517707998561897618575900820),(1597,3689740663647176466457),(1598,999917878961954969),(1599,8855464081656862548032),(1600,1035946675980648582),(1601,571992890830938144),(1602,1153061705292882080),(1603,19647295278696244109811718),(1604,972865490711117959),(1605,3689691126247949647876),(1606,468430990323638319),(1607,5903665252851260727429),(1608,4169459615997977272337),(1609,572019281391935567),(1610,38387453479846891496267846),(1611,132506252222516),(1612,139103321989174),(1613,563000535318634528),(1614,52232909922324),(1615,2072628),(1616,238708374383042582),(1617,436878302859436054),(1618,436884899660742676),(1619,572025877857574941),(1620,123709353812121),(1621,9445881505701805949078),(1622,292768064196550681),(1623,463922444504342535),(1624,67625804152854),(1625,9445881516150522241214),(1626,51682885181459),(1627,15503376438),(1628,140203907358873),(1629,972883632652992660),(1630,69825297080375),(1631,1787984030600568836),(1632,252570296601189082355875618862),(1633,84122707067025),(1634,1148544913069760719),(1635,562985691710398496),(1636,1121523865665151129),(1637,77380144655278989154508957),(1638,122060287959175),(1639,4612068860133533720601),(1640,127008492937351),(1641,1153058409375604951),(1642,4686035998007800373303),(1643,292763116192899092),(1644,508960090515251217),(1645,999917328668999815),(1646,869298093988085920),(1647,562980193548083220),(1648,549493036112338997),(1649,292768064666312729),(1650,1013431976379195590),(1651,572025879736934462),(1652,122604070223934),(1653,14429904959),(1654,968373436022988947),(1655,571992890830938160),(1656,1148541614803345562),(1657,9445746397715736690841),(1658,77379554490087314971697305),(1659,571992890495352854),(1660,571992890495377430),(1661,4685864843627626668057),(1662,70126147029208501911461908),(1663,270246217769000985),(1664,1062977070777794597),(1665,436884902144081949),(1666,7969961801733610045576),(1667,8486502191785355886726),(1668,1035946675980648595),(1669,563003285440184388),(1670,132506252222647),(1671,1067415241073754160),(1672,13503584177088541343783),(1673,15503646870),(1674,562980193548083225),(1675,8301850071023783952520),(1676,423386197419933718),(1677,972895729965277332),(1678,1144046262788145329),(1679,47834460635158),(1680,1837528577726980174),(1681,38386715538020300621275180),(1682,88859885128367218314625030),(1683,1842018980395655174),(1684,563003285440069692),(1685,27203819665191654117482543),(1686,136905372737751),(1687,69826371084375),(1688,562985691106394148),(1689,562985691710398512),(1690,572025878662783005),(1691,563017029805056045),(1692,32946770778245046251143196),(1693,1148557009174143191),(1694,127008962560183),(1695,3689610048812018343940),(1696,15053110685878018891834),(1697,563000534513369133),(1698,391858251249369095),(1699,534854477731978009061391564837),(1700,572017632325853246),(1701,212951378718396210410770571270),(1702,14429905031),(1703,562985691710201881),(1704,28715308972093318854197292),(1705,1153061708514517182),(1706,27204004159657838140555282),(1707,1044934631164846246),(1708,572025879535558743),(1709,563003285574426644),(1710,960679253549839124742575448108),(1711,869298093988085913),(1712,1787975784867209222),(1713,50583239294995),(1714,1085494515601817736),(1715,3468379737510098706453),(1716,50583239565331),(1717,972865490711117957),(1718,279803768650400330518922051588),(1719,126457864577158),(1720,2361444477154332344336),(1721,1013427027301343385),(1722,77379554490087315038904480),(1723,1139543210634780829),(1724,66498890031599139232579645),(1725,9445818464106941382765),(1726,77379554490088964776173728),(1727,1837521980522930254),(1728,454892702778163205),(1729,1148557009174143198),(1730,2990417),(1731,5192910944804581875748044407046296),(1732,4612172453921019101205),(1733,33539064520742),(1734,84122438541444),(1735,508942496047505425),(1736,122407281429727605179383836),(1737,3763527650937265365017),(1738,1044935729871003783),(1739,175654130839355399),(1740,140202162569366),(1741,4649011904371877331020),(1742,4169432590551519699012),(1743,47832447107091),(1744,563017029335531597),(1745,1819489987679658030),(1746,7969961813278951940243),(1747,8301994206003068993669),(1748,1824004580007124998),(1749,17114587340),(1750,1076457079710187656),(1751,563009333559263261),(1752,131956697145449),(1753,84122774061188),(1754,1080989263283847228),(1755,140203236507823),(1756,131947905556497),(1757,26296165952668867930267652),(1758,1148541614467629206),(1759,77380144799411770892746909),(1760,53332421533776),(1761,508963937866604583),(1762,563012082606710829),(1763,2515298598550983041090666382344268),(1764,14757823148216879308818),(1765,563017029805154349),(1766,572017629976780822),(1767,563000534513197081),(1768,382851053470777349),(1769,38386900045993434027507756),(1770,123709689569425),(1771,4686036006805034541085),(1772,53332622811168),(1773,8295815049779761416236850053759005),(1774,14499379546461262888964),(1775,3763342978061292322820),(1776,9371513490831961399325),(1777,130857387729079),(1778,563003285104599072),(1779,8560329700476840435910),(1780,2140065532221906542598),(1781,59927746158624),(1782,972865490711134343),(1783,105007051874326),(1784,7969817686545534173316),(1785,572013781216305199),(1786,29017651170518961356374044),(1787,30225359338372845508116486),(1788,314474552341826793549437788213),(1789,4686022496006420889679),(1790,562979092895604761),(1791,127558852731015),(1792,15717068780757343856017412),(1793,1783478785128718412),(1794,13503521126143398363185),(1795,123314012683421475182051360),(1796,562985691240636452),(1797,382841706011574301),(1798,391847256133115929),(1799,18610956671574681050394325957069651972),(1800,3763541157889266212870),(1801,4686035980413466574877),(1802,118209782268057),(1803,382835107062530056),(1804,972894628239057046),(1805,563003285440143392),(1806,423386197419933721),(1807,391843405828792327),(1808,549493036447842323),(1809,5903665252851260653701),(1810,2576175538829833489089161882615852),(1811,15503909047),(1812,7969961814378463568008),(1813,28715308994614063085436932),(1814,572008833883758630),(1815,1013428675696337032),(1816,468429893160902701),(1817,968361891083747464),(1818,1842007985816510510),(1819,4612122914324849532953),(1820,436884902143983641),(1821,68726725238869),(1822,968378385771577497),(1823,633893309312483261971052683365),(1824,69827377856572),(1825,4686036006804967137335),(1826,2576175538225075449395465706487852),(1827,118210453495974),(1828,34156176249234388490338350),(1829,126457663250575),(1830,2089231806845364757556692634509333),(1831,140203907539137),(1832,17531453733450004876681220),(1833,222852783928994738480156295172),(1834,68723436593188),(1835,572024229798355023),(1838,122408203811973330150506500),(1839,68725584339012),(1842,382843355748802585),(1843,69826370871355),(1845,1842033274382549031),(1847,563017030879060045),(1848,68726725271643),(1850,15053106176229332729888),(1851,1842020078028251140),(1852,68726724976693),(1853,563000534983155748),(1854,27203708975711765798461486),(1856,508942496182009901),(1857,108307734503444),(1858,4612122903329531928601),(1860,307043285734533586578026397724),(1861,37782953708079374922121269),(1862,4612235519711716900941),(1864,1013431976379195575),(1865,1819524072808636460),(1866,563017029469773901),(1871,554003234286264358),(1876,14610114074992051601452),(1877,468430992672546863),(1878,7969952790685863182469),(1880,4169432579004164341805),(1881,436895897461628957),(1883,508963938873499696),(1884,508942496181723153),(1888,123616465476733266517180420),(1890,572025878461669447),(1891,572025877991931983),(1897,68725584339004),(1899,563017030409134125),(1905,123709890871453),(1913,1148541612991111325),(1916,572024230267854903),(1922,4612176961917619044372),(1928,454899300049461268),(1935,139103321440310),(1936,1044961019443912840),(1937,17114013750),(1940,68726725025851),(1941,441397847553171511),(1944,83571205636120),(1945,106115691372716),(1946,106115154411670),(1949,1837538475210555468),(1953,572019281391763503),(1957,69825297096763),(1960,1783494178157273166),(1961,139103052759068),(1965,9445881505701604622486),(1969,88520954478620),(1970,1010193228048634083570570797104),(1973,702614873888530485),(1976,3689754181594427990037),(1980,106113677393948),(1981,88859885128367218314625047),(1983,1153061705292939424),(1986,869299194304921649),(1988,67623992074276),(1996,88520953921552),(2001,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711946 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a58ac7191629 0x2bac62740a784ba 0x26341678af295d7 0x39662a8891c859f) (w 0x396e38d84db0ca5 0x318a730c5670ad9 0x53426a4c6382c2 0x2d4e1c88b529cc7)) (q (w 0x315a495c4631255 0x24dc77c4c5797e2 0x37a60238de8926f 0x2f6a054c5670151) (w 0x1b922bbc6550aee 0x7541e846498c92 0x1b240d4896e97b7 0x1ac448e89f3064e))) (q (q (w 0x13e40638d548353 0x13e620884d2818f 0xc82641c1d51905 0x1c44f14d55828e) (w 0x24f608b893c9cd3 0xe622e0c2690b81 0xa647a5899b06aa 0x1ecc35886e512de)) (q (w 0x14cc53f4e6d8f9a 0x17fc11d824e8a67 0xf561ea83e094ff 0x320c1f0c265079d) (w 0x39ce0ea83910022 0x296205dc0990175 0xb3616682d915e6 0x165a16cc2650021)))) (q (q (q (w 0x131c37a4a5983fa 0xac22283f8898f 0x21bc08588548057 0x3b46ee4445910e) (w 0x39fe09d83aa9bbb 0x262a4b2c44f12c9 0x2ad655a80ed0026 0x3dea743c01507e5)) (q (w 0x3a3e26284bf0d1a 0x1496295841b0a49 0x14ae458835710e1 0x3a5e42b804d10b1) (w 0x222c4768adb10e5 0x2b6c437488b91aa 0x365246ac8c311a2 0x206e2fd881b042e))) (q (q (w 0x9046cac0590641 0x116c2798a028483 0x1b94371828f0cd6 0x1ac463584350796) (w 0x266a74cc35113e6 0xf34368828b085a 0x3a6e64d8bed07a2 0x9aa0ccc3270331)) (q (w 0x2802613c409184e 0x27cc36586d9086a 0x1ac436684f30d62 0x1b664bc891d08b6) (w 0x28065a38d1112a1 0x9ae18a826b062d 0x293e7028bab149d 0xd541e582670d95))))) (q (q (q (q (w 0x247414c896e8797 0x7b4273836a9a23 0x3a462b48e9086d7 0x18921d2c3a51385) (w 0x7ac178462583ea 0xdc62a283709387 0x379a239c57d08e5 0x11c61345458816)) (q (w 0x245e0f18916984f 0x31e2166c1fb0599 0x17cc6eb4c7988d2 0xaee69582ba9baf) (w 0x2ffa59bc5ef166d 0x26246ab4bff839e 0x8ec434839f1e66 0x56c3988d1e873f))) (q (q (w 0x25dc24f84b1085e 0x33f67418cfc8e63 0x34ae00385eb01e2 0x33f600385eb19f9) (w 0x3e8c73d860b1a01 0x12b61a883eb095a 0xa063178281070d 0x12c2317c01f07e9)) (q (w 0x30ba680c4af1ee2 0x14247698e3b18a6 0x1582629c49f0836 0x4c46ae45618e0a) (w 0x1b0c320879f1602 0x14c4b746c38f9a 0x317e1aa8c5e80a7 0x38ec62985b1185d)))) (q (q (q (w 0x3a4a617c0070a12 0x1ac474c8c6b0c32 0x15b62b7856c9aaf 0x25da61acc351a01) (w 0x48c73b880107e2 0x1584568827a9abb 0x2b4638285eb0c9e 0x124c1fc802704a9)) (q (w 0x188c13a82170d0a 0x17ac56880c505ae 0x1c25582050e0a 0x9e2b787050de2) (w 0x170c07b82070ec1 0x140429e844710de 0x36c435288870bd6 0x34f412087b0842f))) (q (q (w 0x21bc5a888d08483 0xa0406c8cfc84eb 0x10fc2cd8709115e 0x364c42a81f9042e) (w 0x226c13a85c511a2 0x1a9444385eb0482 0x127c0138db102ee 0x85e25d8007009a)) (q (w 0x34c445787090371 0x215410b85c3040e 0x221c17382751b26 0x23442e2849f0d4a) (w 0x5dc120889b009a 0x9c25d85eb1b62 0x7e42764217800e 0x8c213ac59b0b2a)))))) (q (q (q (q (q (w 0xdfc44382e71812 0xcfc19c807d04c2 0x21bc0f381a30356 0x25dc06c84af0a3e) (w 0x36c42d285eb093e 0x226c02688d102ee 0xac2218007004e 0x904255821707d6)) (q (w 0x17ac0138db102ee 0x2fa2015c4bb000e 0xaa03ecdb10fd2 0x14c4678402b8ade) (w 0x178432c842502fe 0x1f443784bf07fa 0x17ac0bb802b11a2 0x1c013804d093e))) (q (q (w 0x9d40fe849c842f 0x14c419186eb0b32 0x11ac40d842509da 0x8ec6f187b100b2) (w 0x15c4ed42319a7a 0x2fa202bc415084a 0x178c11182419426 0x126c1c480570cb2)) (q (w 0xff468f811b03ce 0x1f443782311136 0xac10b854911a2 0x1342f58db102ee) (w 0x9c35484bb0956 0xe241204057800e 0x9066d88aad037a 0x9d66d882e717d1)))) (q (q (q (w 0xc5c0f3811b0481 0x1784111865904ea 0x8c444d80570bce 0x85c2a4807d10de) (w 0x36c40bb88d10056 0x13425584bb004e 0x9e00385eb0d52 0x1f347a881731351)) (q (w 0xe543f387e10ece 0x367c13a83130d26 0x17142d2849f0446 0x12ec3d8889b0d62) (w 0x23440bb8db10bd6 0x1a4a015c007009a 0x155413a80578fde 0x1ec444d802b01b6))) (q (q (w 0x36c42d285eb0976 0x3a5403e81770b8a 0x1344688ec70d62 0x2c62015c49f000e) (w 0x15c173889b0292 0x36c2aa86a5110e 0x3a54763802b047a 0x234c2d285c50d62)) (q (w 0x1346d8817711a2 0xae00385eb093e 0x1f3203ec4bb11fd 0x1f444d42178aaa) (w 0x36c763821680fb 0x1ac474a86930fce 0x171400385eb093e 0x8c602688d0842f))))) (q (q (q (q (w 0xb9c11e85a5042e 0x221c01388d300fa 0x364178407d8d4a 0x169c5ea872e842f) (w 0x79c10b897714ba 0x147c6ae886f10aa 0x30d43e8841f1a3e 0x3b1c2aa88c91c22)) (q (w 0x8f43588e9501b6 0xcc03e88d111a6 0x1c2f5849f009a 0x347a03ec5c5004e) (w 0x1f44708872f0196 0x46c0948cb681b7 0x2cc1e481dc842f 0x6ac41c8077016a))) (q (q (w 0x9fc00681090c4a 0x10401d815b10aa 0xcfc06d82171a3e 0x16c42d38e410d26) (w 0x23242e2897714ba 0x147c437876b0a02 0x1e843ed8487186a 0x19943588e95185e)) (q (w 0x13400388d11d8e 0x355c4574041893e 0x4002805501f6 0x20244d888ae80ab) (w 0x1540a88d870e3a 0x12ec10b8d1f07fa 0x1f3446485eb0956 0x1043cf87510a02)))) (q (q (q (w 0x30d428f886f03ce 0x17145e285490d52 0x199461786b11d2a 0x127c02688d11d8e) (w 0xac03e800711a6 0x1af202ac57f004e 0x215470081dd84fe 0x384469388011a3e)) (q (w 0x21bc0f3804100aa 0x107c280851f0a92 0x15fc6178c35178a 0x1f42e2802b0cca) (w 0x234c76386b11d2a 0x13400388d1004e 0x15543244041893e 0x212202ac821083e))) (q (q (w 0x4e411f821784c2 0x3384720889b0c36 0x21bc07d8f6305ee 0x15244bb868f101e) (w 0x15c3cf87570a3e 0x1546808bc51416 0x21543588ec71d2a 0x127c2bf88d318a6)) (q (w 0xac33280070bd6 0x1042d285c5004e 0x2fa207dc001000a 0x3ec091873101e2) (w 0x3ee02085a5000a 0x22bc0f3871d0b31 0x20042a48be919fa 0x30d420f8bc50a02))))))) (q (q (q (q (q (q (w 0x21bc3588ec71d2a 0x127c00388d318a6 0x1714013802b0cca 0x13b407d80410b4a) (w 0x2ba425d84ab02a2 0x774437423f8d52 0x140428f854901b6 0x3a5461a8bc500ae)) (q (w 0x314c42a86b11d8e 0x1c07d823f11a6 0x9c0158665093e 0x1042d2807d0b8a) (w 0x15679d80548083 0x106026804111a1 0x1a944438d2b115d 0x12ec0a88d870e3a))) (q (q (w 0x152428080c50956 0x21bc465805303ce 0x1ac474a8c350a3e 0x19944c98c531d8e) (w 0x127c01388d30056 0x10402688d10d52 0x85c3614057800e 0x343409c88af054a)) (q (w 0x232c02981e70a92 0x3a5461a851f10de 0x264c6298ec70d62 0x9c469802b0cca) (w 0x10402688d1093e 0x15e02b8855000e 0xb9c1868df905fd 0x226c5f4849f1d8e)))) (q (q (q (w 0x314c61a841f00ae 0x23443588e951d8e 0x10406288d31326 0x127c013802b0cca) (w 0x2822013c007009a 0x1061ad8e4104da 0x25346ed85231431 0x1e7c3f5841f0d62)) (q (w 0x1acc27986cc80af 0x36e2b384cc80fb 0x200207dc04d11b1 0x7760af815d0242) (w 0x22f445880271165 0x8fe0878d6a842f 0xa64334845312f9 0x24744b785891602))) (q (q (w 0x9d61ae894a8483 0xc52140c13f0019 0xc22178c329064e 0x138406942f7821e) (w 0x159c666430d8a72 0xca62e489388647 0xce62b48d751619 0x256a1f5c61f0cdd)) (q (w 0x115476243f9993a 0x114c228896e882b 0xa4414c85d88887 0x126e2b18d7c890f) (w 0x167229ec70119a5 0x133221ec599087a 0x3a44455416182c2 0x170e09d816e8b4f))))) (q (q (q (q (w 0x188e0e882bf1421 0x5fe0bf853109fd 0x350227fc5d112e5 0x172461345318666) (w 0x49c6cf8b8d1a3e 0x15d43784127800e 0x172638386828aeb 0x2cf2324c3891a05)) (q (w 0x2ffa341c4dd026a 0x57c03182c50ee2 0x1ccc39a80e70f2a 0x28444e88bab132e) (w 0xd0c1a98121023a 0xe440ea8c831ce6 0xdee55a837a81cf 0x1352342c1211bbd))) (q (q (w 0x1a14007800d0822 0x2e0c6c58cbd0a92 0xe445c7887f1742 0x225408d890904ca) (w 0x39cc090837b01ce 0xe445c78c8311da 0x28140ea8a111756 0x1af64f484248d0b)) (q (w 0x20847028bb51331 0x8bc3bf87870f42 0xcb46c58e671842 0x9944e886851742) (w 0x2eac739812106f6 0x320c1c88b8f1422 0x1b0e2e280e703aa 0x266c4a685150d91)))) (q (q (q (w 0x25e41a28c21149e 0x171436186eb8d62 0x9941c889d11756 0x1b0e64181d51422) (w 0xe444e88bab0dd5 0x14bc42146eb84ca 0x381421282bf081a 0x343d08821084e)) (q (w 0x8bc007877f0f0e 0x399c61082231bbe 0x2e8429a832d1b16 0x21e45c186eb0d0a) (w 0x274450288e91122 0x4841bd811b04ca 0x2e3c5088bab1ce6 0x39c0ea8c830722))) (q (q (w 0x1d8c15540e78d86 0x1284251841f1a46 0x2ddc6f2437b8d22 0x39d42a7854b083e) (w 0xa0c22586308a5f 0x18647188e408507 0x27cc0c481a88897 0x154428289a90b16)) (q (w 0x6a62a88d108313 0x19d2342ce6b1041 0x2bc20ddc5890376 0x1e7c5b546c3882e) (w 0x1cc60ea8bba8dd7 0x28aa1fbc3f70971 0x36a43c8475788d6 0x1e866f58e408ed7)))))) (q (q (q (q (q (w 0x1ac450c81990d99 0x340a78d128333 0x8ec16f8d55035e 0x3a6c2c747b18bfe) (w 0x1f865a285d28fb7 0x14542c4842d0d91 0x1fae1c787328fcf 0x2fc05e80890141)) (q (w 0x1fbe0f082e100e6 0x172240dc7070371 0x28622e4c2df0bfe 0x2962421c6331af6) (w 0x108c15648918a72 0x19d41338d70912b 0x40c65d48ff8cde 0x11b62368e4a9273))) (q (q (w 0x1b841ac84531a45 0x12842148a67124a 0x3dc50e84b70d12 0xf9a229c5130b12) (w 0x252e38c83e31662 0x2c2a4c9c7bd04a9 0x15ac3ce49978ad6 0x1e7651188868ad7)) (q (w 0x221a4ccc4550ba5 0x10bc52849a986ee 0x276e34f88d09363 0x1baa4f4c11d18b1) (w 0xe5419a46eb803a 0x2382502c6b905da 0x1e4c2984a0b8a26 0x3aa2298c3330dba)))) (q (q (q (w 0x1d5407e8b8d071e 0x6c10887790eee 0x224e53a88928eab 0x375207dc69f01f5) (w 0xb8a511c6ad130a 0x240a166caf3059a 0xfda07dc0fb19aa 0x4fc27c42e38a6e)) (q (w 0x254c34d89ca89f3 0x233424f84b1143e 0x26fc02688d10a22 0x14de4a986a912ae) (w 0x2352167c2cf1475 0x221c173804d096a 0x254c466871909ca 0x12d634d86a9137e))) (q (q (w 0x12d625a85371135 0x233438c86070d5d 0xddc4c644b5896a 0x2d841d0894a86ef) (w 0x174451745378e32 0x221c29b88cc9297 0x22562b888948a6f 0xb7c1f4833f1585)) (q (w 0x234428880f10e32 0x14dc34c88c30d2a 0xfa625a8855119a 0x23445a882cf10dd) (w 0x230c462804d093e 0x184438c84e109b6 0xfa44638537119a 0x7cc5c88a2c859f))))) (q (q (q (q (w 0x181c1ae8a671136 0x7ce53e80e90e32 0x12d40f981e510dd 0x154455341f3859e) (w 0x12d40f98854859f 0x5fa0f9c8cd133e 0x2ad45b9417f8ac6 0x14de5d5829a87d3)) (q (w 0xe5c1498641044e 0x1a7c02688dc8e33 0xe6c1a48a6692a7 0x1f3412287b301da) (w 0x1a2425283ff0fce 0x38342608cb5098a 0xb9c0928317044e 0xbc41488b1e8f67))) (q (q (w 0x31424abc317062a 0x1b442db89bf8862 0x3e42578d431cf6 0x14443a48ac30d12) (w 0x16dc62844af85ce 0x262c53584b7003e 0xc5c14883ac9397 0x38aa1d6c2e7127e)) (q (w 0x128400a84290242 0x5642c7815f0946 0x3ac54c8a83153a 0x163a50fc1c90a26) (w 0x14645604a2b88a2 0x2a2a516c27506ba 0xe7c03a4a3b8026 0xbac71040758bd6)))) (q (q (q (w 0x293e2b38c2a873f 0x3902223c4470c61 0x3c43b0463186ba 0x23bc01388e28ec3) (w 0x21cc013887094a3 0x23a401388da94b3 0x2a6668688cc9507 0x2a5a556c41512f9)) (q (w 0x2bca560c3a515e6 0x14644378139074a 0xf7c19f88d313e6 0xb6c46886f705be) (w 0x231c46681eb074e 0x1a9c44343a59532 0x2ba61be8c3295a3 0x7240e9886f1072))) (q (q (w 0x2e444624af18e26 0x2d9a585c58b0aa2 0x56408d82df07aa 0xf561d38af10e26) (w 0xf54578c0f11105 0x231c42a86a1110e 0xe9c665831c87ab 0xf54468851910de)) (q (w 0x7ec01846a1918e 0x23341d286a08063 0xba460241fb9532 0x1a8672082ff0c36) (w 0x266c3c487ed1841 0x1a8635886a10692 0x19162a9864512dd 0x39043f6c26d0609)))))))) (q (q (q (q (q (q (q (w 0x19143e84b0d86b6 0xbac10688070e5e 0x26ba58cc2ff060a 0xb7c28c886f03ca) (w 0x231c1d283d511a2 0x2c724d7c8cd1532 0x191658686a10c8a 0x2cdc58085830dc1)) (q (w 0x191458c88691196 0x390417f868f05d2 0xc2c1e08b0d135e 0x1ac42828515074e) (w 0x23440fd870711a6 0x2a6446388cd07aa 0xac2322c3a510aa 0x2bcc04f86330466))) (q (q (w 0x160c1ef883912de 0x146443781c303a6 0x2cdc2a88bc28563 0x16b417c86930fa6) (w 0x2cdc46546a181ba 0x1a8417e868f10d2 0x26be35188c88d43 0x14444618e410d42)) (q (w 0x1ce43e6881f0fa2 0xb7c1588c0f083e 0x1c1c46986b1074e 0x231c28a850503f6) (w 0x233454c83d511a2 0x215432280dd01da 0xcfc38541fb874a 0x21bc28083a703f6)))) (q (q (q (w 0x23341ea88d10a32 0x191406c8a99118e 0x70c55441fb874a 0xac638386f717be) (w 0x1ac4366833f156d 0x21bc16f82b111a6 0x21541d381fb145a 0x23341d283d511a2)) (q (w 0x2ada0fdca99118e 0xe9c1ba82b185be 0x2f840d98b4a8c8b 0x2c2c46941b3960a) (w 0x21bc0e485190366 0x23440fd88870c8a 0x231c1d2885507aa 0x186a0d9ca99119a))) (q (q (w 0x7ee216848b1b0a 0x62450c87e70481 0x1ac44f9835f0696 0x87c17b41898a32) (w 0x247458d89f2843f 0x144428c88708483 0xd2e6ec852885ef 0x56a1afca8f11c9)) (q (w 0x145472243a5825e 0x16602c81c087ab 0x249a322c0ed1ca5 0x3746fb46a18682) (w 0x3c418246f785fe 0x1c2e45788c306a2 0x239240fc0f112ed 0x79c1c34977809a))))) (q (q (q (q (w 0x223644688c4951f 0x2aa631381070019 0x1e4a55bcc3904ad 0x1344394b0586aa) (w 0x18345064b0b90e2 0x223644688d0941b 0x2c6644d8b431a25 0x2c6658c8e271135)) (q (w 0x2cc60268ccf11a1 0x23425a1c5791335 0xbba5a2c04d1ab6 0x152c53042ef846e) (w 0x8dc163824c94c3 0x1cfe306873e96c3 0xfde21289b707ed 0xc5c6ef803902b9))) (q (q (w 0x7540928e0d071e 0x171407680dd05ce 0x49465288af1632 0x23325b3c8af1632) (w 0x2d9c4cf4b6b8bfa 0x2a945b68a4096cf 0x7245f18f7e9483 0x23445528a410386)) (q (w 0x1a6c34c88870f72 0x234c5b386950e06 0x28fc4264a419632 0x28fc0dc88d4947f) (w 0x255438186bf0fd2 0x194c3dc86990d52 0x1a6c44382e70e06 0x322455549559632)))) (q (q (q (w 0x2aae0f080d9147f 0x2f3a14ec29d01f9 0x6c39a4b678af6 0xbfc22c89d50252) (w 0x284c18b8d9f05fa 0x297c4444b6d85ce 0x14444aa88d30d62 0x7cc34a88d115ba)) (q (w 0x215466488c692ab 0x23aa4aac9550c02 0x21ea5c6c859162e 0x16462738b170b22) (w 0x2c5e358849f19c1 0xd4458b85a91411 0x202c3f28ce0962f 0x1ac42facb170bea))) (q (q (w 0x2184049856d11a6 0x1aa45a8859110a6 0x2c6434d88870b8a 0x25545c68add093e) (w 0x1aa42fa80928b23 0x1ac424f8b190b8a 0x267c47a85fd11a6 0x2b742c888e5116a)) (q (w 0x27cc469459192aa 0x34e77180d28beb 0x1aa43808959174a 0x234c58b80929017) (w 0x2c6456e880b162f 0x2ef4469480b910e 0x180442c82790e02 0x1c0458b4b5186a2)))))) (q (q (q (q (q (w 0x2d44405884d04f2 0x231c56e86011c16 0x221c58c82e70b22 0x164634b887684f3) (w 0x2172380c0d9102d 0x1644380880b8d2e 0x164656e888701ee 0x299c2c884e71015)) (q (w 0x9e444383511632 0x2554457869b118e 0x78451f427994fa 0x2b0c06c886f0b23) (w 0x1444173835115b6 0x1a6c4438b19115e 0x2b744aa869511a2 0x12b4464470184f2))) (q (q (w 0x14441a88ac314f6 0x1444368860d1017 0x27cc4698b6b06a2 0x2b74288860106a2) (w 0x22bc13c8817933e 0x10c6a54a3f92aa 0x33e450d830114f7 0x1c0256dc2e70722)) (q (w 0x28fc468804d137a 0x205c429470195ba 0x1c0474b886512aa 0x9e613c8add0956) (w 0x1c061c88ce90999 0xb9c18a8a7b0625 0x255608d84d4902f 0x5c40fa87fd05f9)))) (q (q (q (w 0x81c10a802d05ca 0x3403881af04a2 0x1334268827d026a 0x17f463487b90dd2) (w 0x2c6417383c111a6 0x37fc26f86af0d2a 0x177c053402d8c02 0x286a053caff1a3a)) (q (w 0x29c10ac5e30446 0x180434b88870552 0x852128cb190dae 0x85658c802d0c02) (w 0x3409a8ce909a1 0x19ec38085df035e 0xe4412882150c66 0x1abc6ff8545005a))) (q (q (w 0x1a6c443885509be 0xb613c86011632 0x215426f8b15115d 0xaa20d7c02d04f2) (w 0x6bc52a80a7814e 0x1a5c357869b04ee 0x215426f8545005a 0x22d20d7c2790c02)) (q (w 0x21540d7802d12e2 0x396c463402d84f2 0x9e40d7802d042b 0x6be4bb88d6805b) (w 0x1342128c28109a1 0x2a8a128c251026a 0x351c50642798a22 0x14a213ec60d182e))))) (q (q (q (q (w 0x6fa154c58d09e6 0xe020dfc09f077a 0xb960df81a1010e 0xef6459835710e5) (w 0x22ca2efc6b712b5 0x1cba2fec8b1009a 0x36e4422467b971e 0x1c0634889f48d5f)) (q (w 0x1b423dcc63b1299 0x134462484596b2 0x27d24dec8d112ef 0xd3c67f4a0d8662) (w 0x29561a08330947f 0x2c6253dc1f3115d 0x2344016899f1a2a 0x15140534b178d2a))) (q (q (w 0x2d465b9893e8a8b 0x267c0168e37115d 0x15125b5cadd14fa 0x194c58a82770e06) (w 0x15164cf82f50c02 0xc5a329c35b0f19 0x11bc2f3822312aa 0xbd40a880a709d6)) (q (w 0x2d82053c57f05ce 0x29c58c426f84de 0x151434c899f005a 0xb1c13740a78c02) (w 0x9da12ec25d046e 0x7ca053c601014e 0x1a5c4ba80a70cca 0x70c2cc40a796d6)))) (q (q (q (w 0xe444f98cc70a02 0x20cc2cc426f86a2 0x15a4577826f1dc6 0x136c4cf8b190e2e) (w 0x2efc46e426f90de 0x9bc4578351199e 0x1a54468802d1632 0x34a10ac215133e)) (q (w 0x136c10a88d3198a 0x1a5c463869910de 0x29e4628b17014e 0x24ca069c0dd02b1) (w 0x267c34c88c301e2 0x856053802d1632 0x2c6405381571481 0x55e01688c70c02))) (q (q (w 0x97438d8af30255 0x4ae300899f05ea 0x230c437830d11a5 0x2c6459881c719f6) (w 0x854053899f005a 0x1a6409588d4805b 0x267c173802d115e 0x55c34b8b190d2a)) (q (w 0xd6c35d86ca805b 0x4ae66a88ae814f 0x22bc34c8b311185 0x1a6c443866503e6) (w 0x55c57b889a82af 0x34b43088959118a 0x23120abc57f0d52 0x1a5c29e88c9112e))))))) (q (q (q (q (q (q (w 0x1a64461802d1196 0x230a0abc157119a 0x31b434c88c50126 0x234a0abc1570bd6) (w 0xb446588cd18ea 0xbfa10ac54902ae 0xb9c70989f3031e 0x854468418f86ae)) (q (w 0x305c6c482fe842b 0x9be4bb88c284bb 0x184210ac6950429 0x85213bc21509c2) (w 0x14c46842158c22 0x2314026849f0126 0x9dc461821509b6 0xb42a488cb11a6))) (q (q (w 0x36fc525421582ae 0x14040f3817f0b36 0x26843f48a6510de 0x199438b81f3115e) (w 0x15fc3548959042a 0x136c462804d11a2 0x1c2a13bc4e11186 0x1f443dd881f0c5e)) (q (w 0x142428d8c750aae 0x24c2f683c114ca 0x1a9444388d31186 0x232c04985ed1192) (w 0x21ba049c8c3005a 0x183463b861503fe 0x24c457871b1112 0x23443588277119a)))) (q (q (q (w 0x256446288c3009a 0x15fc35484db09c2 0x55c469802d1196 0x21bc0ff8c7684ef) (w 0x29340498615115e 0xb44658611119a 0x234435885a504ee 0x55c46988c3009a)) (q (w 0x13447b88cc809b 0x9dc01688cb0c22 0x1f1c7a8404d9186 0x2a8c63a8455189e) (w 0x23445d386350bda 0x168438b870d119a 0x256a049c02d1196 0x142428d8c7508aa))) (q (q (w 0x29f44668aa3174e 0x234c01688cb0afe 0x7fe461804d02ae 0x584210848d0ead) (w 0x7fc3038695099a 0xb402688c50126 0x9dc0ab88d3042a 0x2e9a026c5a51186)) (q (w 0x232c46284cd07fa 0x7e42a34093805a 0x108c21085950b3a 0x17459d8bb883ff) (w 0x17b4526809303da 0x269434a88cd11a2 0x8542d2804d10aa 0x55c469802d1196))))) (q (q (q (q (w 0x1a9c44488c304ee 0x1a5c58888c8809b 0x13444383510d62 0x234413b8611119a) (w 0x1360ab88d30d2a 0x1c6c0c68e3f1191 0x2334468804d115e 0xb446586110d2a)) (q (w 0x13613b815711a6 0x17630685bf04b9 0x24e4538d8f1069 0x395c551851515d5) (w 0x18d435885ed0b42 0x63624f8d0a82af 0x221a10ac38b0fd5 0x185c3e8425d86ea))) (q (q (w 0x3cc6a2872f1bee 0x1b4434486b301c2 0xd746a186cd14ce 0x153c2c4427785ce) (w 0x1b342278ae4861b 0x1caa1bac35d04ee 0x7941d7857b028a 0x1b242d88d00889f)) (q (w 0xc5a237c49f1d2a 0x74237868b0652 0x6345a281271a3e 0xa8a093c511000e) (w 0x8a43b543178b9e 0x2e7c1f14329844e 0x16dc25b43e787ce 0x24746918e6c88df)))) (q (q (q (w 0x155c1cb8056899b 0x25bc4bc83d31d1a 0x2a1a270c6b11a5e 0x3c4347868d019e) (w 0x2dc0288d6e819f 0x1462368087157e 0x24da05bc7a11d25 0x15ec61b44eb8722)) (q (w 0x42e08588868a7b 0x318a2a2c3511585 0xfba2a3c4230ae2 0xf341e8828b1486) (w 0x1656282858a87df 0x1bda2cec3bb0ae9 0x27dc1a482e9177a 0x14741e745bf8d62))) (q (q (w 0x24942e88a0e8a3b 0x3a452145d19a92 0x98c7c445ed838e 0xd346f583d118d6) (w 0xdfe1bf88868c03 0x221a109c213110d 0xd9c44346119232 0xdce1b9888686cf)) (q (w 0x221a184c309110d 0x45444346159236 0x46617a8118822b 0x221a080c101110d) (w 0x864443410f821e 0x86e10d88868433 0x221a183c307110d 0x277444343838706)))))) (q (q (q (q (q (w 0xdb61b688868c5f 0x221a34dcb29110d 0x2e0c443436f86de 0x1a9e5fc88868d4b) (w 0x221a359c9b9110d 0x251444346bb99da 0x1c365f788868e17 0x2238bcda5110d)) (q (w 0x1c54443400985ea 0x191e17a86468e2b 0x221a1c0c381110d 0x32144434105820a) (w 0x9ce13988868e57 0x221a3abc885110d 0x345c44344f789ee 0xe1e17a83868ed7))) (q (q (w 0x221a3d0c2f51115 0x8fc44347eb942a 0xdde1bb8886847f 0x221a03ac075110d) (w 0xbd4547421f843e 0xb96172888685eb 0x207e1f889d71b01 0x4c2598691150d)) (q (w 0x13742a34015802a 0x22161738ad89067 0x1b8c48e845b12b5 0x2dcc0ad48878d62) (w 0x3e453983049117 0x229e1e98c58912f 0x39c41938bd11cf9 0x25e47208dfb0ce2)))) (q (q (q (w 0x23763588e8d12de 0x162213bc51904ed 0x146413b854f06ea 0x266c1f6873e84ef) (w 0xdd63068e3b15f6 0xdb239fc3451609 0x23720dfc2e5037e 0x79c6df42e58c1a)) (q (w 0x13866ac84e091ef 0x23b22b8c5710dd9 0x169e47088f90b4e 0x1bb64688c99118d) (w 0x24661c98397115e 0x144425b89b11395 0x2e2c4e5491b8d62 0x296443e493794d6))) (q (q (w 0x12dc218837a928b 0x10d430d437b8962 0x10c61a886cd18d6 0x26324aacc0f1335) (w 0xf9e38983e70bf2 0x28242fcc215125d 0x34a207cc0f9102e 0x14442a28351095a)) (q (w 0xa5414c8a12895b 0x1ad43068d3e8533 0x24be3668d430da2 0xd661a383591ca1) (w 0x22aa4acc68b0d95 0x27824bbc86b06ba 0x49470e8a2f09fe 0x39b227fc0ed0aa2))))) (q (q (q (q (w 0x15444b9498d8fce 0x6262a8818892e7 0x32ca05bc0b70799 0x4941cc49b98e0a) (w 0x15425287b50982 0x30444aa40559406 0xf4428a850504ce 0x27cc63581d506ca)) (q (w 0x1652133c6b106a2 0x9b433847b58a9a 0xaf61a682bd05fa 0x3d0a4aac3411059) (w 0x4540d549cb8726 0x98c50449d78106 0x283e26e8c7c93bb 0x1d860788f050ec1))) (q (q (w 0xf3240bc0f1102d 0x1f1462743e187c2 0x308c37187890d0e 0x2f441448e9e942b) (w 0xc641128bc09483 0x284a525c12105e2 0x24fa112c397044a 0x3e252cca130086)) (q (w 0xd442a282e71a86 0x15163458d4281f3 0x2c22539c3911a05 0x34a2214c4b70852) (w 0x14441a88fa31d16 0x38d415a8e3894fb 0xfbc01b80651d26 0x24b40af8f11103e)))) (q (q (q (w 0xad60ea8b9701e2 0x12da1f7c2710b81 0x153c09345c18d8e 0x8c45a28dbb123e) (w 0x207e02688ce824f 0xe7629d839d0da9 0xcc229dc2190611 0x29646ef4a8f94b2)) (q (w 0x140618bf4957f 0xe7421240c385ce 0xe5c4bd8a12873b 0x1854630836c92f7) (w 0x2b6618f864b0c2b 0x3a3473383931ba5 0x28c431a8ce718ea 0x155c64a4ae58d62))) (q (q (w 0x172575c4430c7e 0x15a438f4af786a2 0x79422783e5037a 0xe4474c4b0582f6) (w 0x4740908728962b 0x385c01c826a962f 0x1dcc3be8b171562 0x1045d64b198182)) (q (w 0x282c43f4b29872e 0x14444614a0b85ee 0x178c4f385e69677 0x2d8603f8c1c93cf) (w 0x2dae24281cd0b1d 0x228444e8027113d 0x2e2e1738b189707 0x2e36097800300c9))))))))) (q (q (q (q (q (q (q (q (w 0x30a2314c1e90c51 0x107c05b873f17a2 0x75c61f87b50f9a 0x42c13940b78d62) (w 0x25840878d1a84e7 0x97418447b5918a 0x344b08716973f 0x1c5e0f588c50f6a)) (q (w 0x1ed60f5813f1bd9 0x231c10184dd1bd9 0x1c5e4628717027e 0x87a5cfc10b173d) (w 0x2a34357421f86e6 0x2a360f58e328d5f 0xa021bbc71306ed 0x91c19e816701aa))) (q (q (w 0x84c1d183df1312 0x9740fb8b9f0a76 0x36b437a40d58216 0xe8c264879d07b2) (w 0x8640388d6b0a76 0x4d409f800d043e 0x197420b421f8e56 0x15ec37a84d50cb6)) (q (w 0xf7a140c79d07ae 0xc2410982470746 0x87c0b3806b0502 0x1044330421f8e56) (w 0x15ec37a84d5081a 0x8d2140c3df058e 0xa043ce830707b2 0x404006813f075e)))) (q (q (q (w 0x4fe395821f021e 0x8040e186af0b1d 0x234406a82f7027e 0x1c5c65c8ad1193e) (w 0xbdc2fa40d5918a 0x86429d8b9f067e 0x2dba09fcad1021e 0x2fac72b803314ba)) (q (w 0x3425884b70d62 0x265446988c91196 0xcfc18480d90202 0x27342ff86030bea) (w 0x2b4417b80d5027e 0xcfc6af421f8e2e 0x84c11ac2f70bea 0x2b4416f821f0503))) (q (q (w 0x357a10fc71701aa 0x86c0628a5706ce 0x17ac317825504a6 0x59a10dc2df043e) (w 0x86c08581f713c6 0x231438b80d5027e 0x86e64f88d0827f 0xa04184413f827e)) (q (w 0x87e0808ad105be 0xb7c10f83730469 0x3413988d115a2 0x1c4035871701aa) (w 0x4fe0f58377027e 0x9740fb86b30e19 0x15fc38f8a0b0216 0x144c437421f8a02))))) (q (q (q (q (w 0x327c10f42359186 0x29210fc6a915a2 0x1c7c10f85f5067e 0x327c46886a90afe) (w 0x29638b80d5027e 0x268206acb131b19 0x50415240a5814a 0x6360c68230827f)) (q (w 0x357c00681831311 0x84c29d89c30742 0x9c46741838612 0x29438d8ad11186) (w 0xd9c1b98378843f 0x279210fc21f0306 0x7ac0c1836706e6 0x2b4417b89f284e7))) (q (q (w 0x26a4468825d067e 0x8fc6d942818306 0x60c13983db1976 0x12ec56884e91386) (w 0x9cc536821f014a 0x60e10f88c70502 0x60a10fc5f1000d 0x2bb4222423f932a)) (q (w 0x8c40a8818301b2 0x296052823f093e 0x60e1188d5b118d 0x231a11fc02d1195) (w 0x223c258404d809a 0x144438180a50372 0x8fa0dcc49f009a 0x6e446982739366)))) (q (q (q (w 0x3520dcc04d096a 0x7ac09d8e7f1a12 0x342206ac4df005a 0xa0626f802d026a) (w 0x6e406ac0d51189 0x6e411880d48373 0x251c1d540d59186 0x7ac06a84e502e2)) (q (w 0x344a489388373 0x13940dc806b00e2 0x2a0421240d581aa 0x208c2e485ff087e) (w 0x193c38385711862 0x193c1d786ee8373 0x125c21243078e0e 0x1bbc40e8abc867b))) (q (q (w 0xc9e1938c2286cf 0x57c08e81211515 0x116c4be437382b2 0x1a2c54a8ef906ef) (w 0xe8e48c830e86f3 0x201a1d5c42d0bbd 0xdc1e685ed0516 0xd3c0af815907a2)) (q (w 0x3ac53c43d781d2 0xf663098bb881d7 0x29641edc01b15f9 0x8cc1c0440d927e) (w 0x5240a1800d0c22 0x5261dd896b063a 0x218a119cb5d12ba 0x12d6013843f933e)))))) (q (q (q (q (q (w 0x216425a8ad110ad 0xc7c119885b029a 0x6aa119cb5d0776 0xeec30a44b58fd6) (w 0x2512264c8750c96 0x5240a68ad1133e 0x7540e3896b0992 0xeec43441498466)) (q (w 0x211c013883a8467 0x13c19044c9907a 0x13222b8c13909cb 0x44c4a281cb0442) (w 0x104c2b8816706d6 0x70c0058b3312e2 0x330c264400b8272 0x139c26e89450396))) (q (q (w 0x2c385808d09c6 0x1ef43b5400b8272 0x2c09c810b1382 0x20fc0e588748017) (w 0x9415287571062 0x70c087816700da 0x32012c1390016 0x42c0b384e51382)) (q (w 0x72c661883e80db 0x4e4012806d10ea 0x2342046c00b0386 0x353446b81af194e) (w 0x2340898101001a 0x70c47d806d10ea 0x9409c800b0292 0x73c0a884448017)))) (q (q (q (w 0x59c0eb8a36804b 0x2c01281390386 0x1a6c0db81a08017 0xb4447540258106) (w 0x9419f836d1622 0x234403f86b1063e 0x327c308808311ce 0x2e2036c11517d2)) (q (w 0x21c082800d009e 0x192c18f832100fe 0x13e461802700da 0x158c2cc8c9f0e41) (w 0x12642128ee309da 0x1324027848f092a 0x74435481c314a2 0xf040a4800b10aa))) (q (q (w 0x1bfc731404f95a2 0x1a9418f807f0c22 0x13e027814d0ad2 0x1b641781d5107d) (w 0x2360e881d710b5 0x1fc3088d4d0019 0x5260a686a5063e 0x1fc30881050891)) (q (w 0xff44044105863e 0x1c68f85eb1306 0x68456888d68343 0x2394082811b17d2) (w 0x1b40a4885503aa 0x13e005804f011a 0x13c04881d5087d 0xedc56c40918016))))) (q (q (q (q (w 0x192c08a80248293 0x2440e1814906da 0x13c005843e804b 0x96012804f9216) (w 0x960128105009d 0x215401281c710dd 0x1a7c524400b8016 0x13e2158df4804b)) (q (w 0x3662048c07d0b29 0x29479841058276 0x1b6046806c822b 0x15aa046c1f5191d) (w 0x50c4e041498e0a 0x68655282308287 0xfda0d7c2cf0461 0x7c416541cb822e))) (q (q (w 0xa9655382308443 0x293a142c3850509 0x9e411842cb8e0a 0xb3e0168c1a84f3) (w 0x2aa2168c64115f1 0x20c233436b83c6 0xfde1478a40876f 0x12a209c63d0f71)) (q (w 0x17bc500404b82ca 0xd96358836482cb 0x6fa0f7c1ef0599 0xffc57541bf83c6) (w 0x560778014859b 0x2c12215c5a1166d 0x474069443f828a 0x112600384e081a7)))) (q (q (q (w 0xb661e782d90799 0x1d842db85c11cc9 0x1b1c2dd446781e2 0x125618083050d1e) (w 0x8aa24cc14d1581 0x2eba115c1d118be 0x2c3440644c985be 0xbb414a837889c3)) (q (w 0x1f6a1bcc3150632 0x1f62c7845100fa 0x13966238a190ab9 0x10ac5f9872f0ab5) (w 0x32f422b80548857 0x6a46ac8a2f0fce 0x1ac42a88cd51cb2 0x3be476b837888af))) (q (q (w 0xc021bcc6b10722 0x139e076815b0026 0x32276c2e114fd 0x385a2b1c0711aaa) (w 0x92a2b5cc0d0072 0x1bc05f45718476 0xf5a042c08505aa 0x71c074834f15c2)) (q (w 0x8fe11f88ce87af 0x163c2c685531afd 0x1dcc00182108b2b 0xd3439b8733025a) (w 0xbfc1808da30682 0xc4c40b83150452 0x15ec157412d85ce 0x16ee0f083158276))))))) (q (q (q (q (q (q (w 0x4f22e0c5111f45 0xb7405f413d8df2 0x2a6c2e78ab08b93 0x5aa2e7c68d024a) (w 0x1c46d341038206 0x40e09981028bbf 0x17a22f6c5df1be1 0x842014c23b0052)) (q (w 0x395417f85e98036 0x1dd43c4834905d2 0x8e40a7831a8c07 0x134c234805a829f) (w 0x134e1a68e8080b7 0x185606e82eb0601 0xee01d804502b5 0x3852022c18101ad))) (q (q (w 0x3ca41ba40d78476 0x1a7c47c41818c1a 0x50402d462f86ba 0x192e1c482ce80b7) (w 0x9f232ec0711d59 0x1c3c330ca6701b2 0x50445086a311e2 0x27c434f816d11f2)) (q (w 0x258a317c8f50c5e 0x307c49a469b80d6 0x43c29d46b3936a 0x14ee11d8562821f) (w 0x9522b1ca9102d5 0x28cc36c46ef85ae 0x8ec6b246ff8722 0x7c00e898a8e17)))) (q (q (q (w 0x371473c8bc8803b 0xd24416470d8c1a 0x130c22a84c08e1f 0x1c6e0998b4a8e2f) (w 0x1cae1c9864112f1 0x25444b78eab1aa1 0x1ac42d08b010dc6 0x1dae2a88cae8ec3)) (q (w 0x23ec45a81b911e5 0x5345a5479d91ea 0x197408d8ab08f73 0x19e4125800d0446) (w 0x17fc177424b89b2 0x46c49f8f1e85df 0x232c4a883fd1b7a 0x18cc2f283891192))) (q (q (w 0x22c232ec0c51a76 0x12340ff46798762 0x159c1918d0683ff 0x254434281648647) (w 0x11ac1914165968e 0x159c26b8ce50de6 0x1bce2718cf48d0b 0x16622afc55f0d85)) (q (w 0x80c379859f0a5a 0x2c3c212452d89c6 0x17b219cc3390936 0x40e27182030206) (w 0x1e3a19cc4d70671 0x126e296859f0936 0x226a296c20309c6 0x2d74012459f987a))))) (q (q (q (q (w 0x167e35487270b3e 0x1aa4278857b09a1 0x9bc2cf889b029a 0x2312137c6a90e4e) (w 0x5dc461859f800e 0x2274003889e8bdb 0x226c1378b988d87 0x29541e6426f8bda)) (q (w 0xe242698a1314b2 0x241c43c81db0b76 0x93e304824e89a7 0x20e42d2820700e6) (w 0x4b4111898b0566 0x284c40b83cf104a 0x233443785bb0712 0x54435484d318aa))) (q (q (w 0x134e75984bb05ce 0x1cc16a85a5049d 0x232c41c8c55025a 0x205c111898b040e) (w 0xabc1c482051426 0x15ec26981c303ae 0xb9c0a886a90276 0x3ac2096c8c30976)) (q (w 0x4b4457424f84ca 0x144407c412d84de 0x54446880f994fa 0x4b609688c689a7) (w 0x17b22ddc1770b3d 0x11140b3412d825a 0x1f403981e906ae 0x5442c7858b0d5e)))) (q (q (q (w 0x182610987568bdb 0x73c7ad8cab10de 0x27b409d85ed0386 0x327c39388d10a22) (w 0x1b5c3548007118a 0x22bc09688c302ee 0xd344f4412d918e 0x7543508ab5125a)) (q (w 0x232c42a8c551252 0x22bc46185ed85ce 0x1bce463826f025a 0x60407783f51cbd) (w 0x11443dd8b090aba 0x2a9c398855b1936 0x76c64f88d10a22 0x233442a81d5176a))) (q (q (w 0x4b437986d7000e 0x22bc461817704de 0x1f42c5412d918e 0x23440c0c3510a22) (w 0x8443bb881084df 0x319425688d08ab7 0x1bce0628be90bd6 0x10944dd83850a79)) (q (w 0x1be42bb886f0a6a 0x327c00388c515ea 0xb84039833c870b 0x14f66c68166867b) (w 0x11144a481e10d4a 0xd5c08788c510de 0x14442c5807d067e 0x4b41c2826f11a2)))))) (q (q (q (q (q (w 0x9be0038f2302a2 0x20e42bb85350679 0x1c09688c510de 0x9bc0e781d70386) (w 0x1c2698f22867b 0x1cc719433d867a 0x23140a884451072 0x70c0eb81cf067a)) (q (w 0x9be379800704de 0x109444d813d10dd 0x2fda19ec5770a8e 0x2c2c09e83bb0b3a) (w 0x17b437c833d004a 0x1aa4278812d1d66 0x27a209ecc9f04de 0x10ac4df433d9486))) (q (q (w 0x397c71d80df01de 0x232c42a855d1612 0x326c2c7858b08a2 0x144400386651c36) (w 0x4f436b88d11832 0x234206fc26f025a 0x2fa4062412d98ca 0x37e37980de827b)) (q (w 0x230a137c4f51815 0xeb206fc8af01be 0xe2c4ea85f91cba 0x38241a88601079a) (w 0x37e06f88c6870b 0x1bec054892b13b1 0x36468243ad89ba 0x11163de84dd14ce)))) (q (q (q (w 0x34ec29f84650b35 0x11962b386fb0152 0x11ac2bf896101b5 0x231446880a91a76) (w 0x7f423240a9804e 0x32b475c886f1072 0x233445780a910aa 0x231446885e50712)) (q (w 0x111444d40a9804e 0x1a0c0fc87bd1c52 0x9c462857f12c2 0x36e1a887e910de) (w 0x11c431084010ba5 0x146c1368b5b0d1e 0x39944e982ff060a 0x215407886a114ca))) (q (q (w 0x233457b889701b6 0x232c0bb83511da6 0x2a606f88af0152 0x2d7a06dc3ad11a1) (w 0x137408581f9099e 0x22404e8424875b 0x375404ec0bb017a 0xabe2b382ae8803)) (q (w 0x2f4043809b04bd 0x22542af85930176 0x26e03484010846 0x340df806f036d) (w 0x2ee35285670296 0x79c0dbc14b055d 0x2ec15741bf8fd6 0x2120dfc1e7037e))))) (q (q (q (q (w 0x12d40068ee3091e 0xb5404d4085810e 0x6fc10283b5010a 0xc62042c1e70d4a) (w 0x231204dc1530652 0xdfc102432992e2 0x3ac4378085037e 0x363c64f883911a2)) (q (w 0x22bc054832910aa 0x37c01388c5119a 0x36c1d68b56837f 0x36e2b388af0d06) (w 0x29344648b750611 0x2fa44688b590fd6 0x231444d8c9f1a9a 0x816465833f004e))) (q (q (w 0x56441c80611b51 0x1fac08d80bb02ba 0xf144ea81b7055e 0x79c01388c50712) (w 0x3ae404288388177 0x23445ac83550176 0x36c42a8205193e 0x233446281bf067e)) (q (w 0x37c01380a9115e 0x1a7432e40859186 0x231406f86d711a2 0x1092054c0df004e) (w 0x20cc0ff81f9087a 0x2ee2b3870509ba 0xbfa06dc55b0861 0x24a442a80bb111e)))) (q (q (q (w 0x119c4df41b785ce 0x3c4732889713a6 0xb2c507826110aa 0x19942b381b71136) (w 0xd4435f80df010a 0x37c01388c50152 0x26e42ba84248153 0x2a410d41b78e0a)) (q (w 0x70c5ac83cc8153 0x7fc1c48425087a 0x137441980bb0de2 0x37c2b380850e0a) (w 0x109205dc0a90d7e 0x1c1447b817f184a 0x3ac43741bf8ace 0x21442a81bf16b2))) (q (q (w 0x2ec05486bf01be 0x21606f8027118a 0x230a054c6090701 0x6ea042c8af010a) (w 0xc5205dc3df0566 0x37e04281eb075e 0x2140ddcb911135 0xb4c1638380837f)) (q (w 0x7e61d781e507be 0x7fe3538c9f10fe 0x214102cba311a1 0x1a3462b8c8a855f) (w 0x12c42338613003a 0x3c45358d63096e 0x231c46688550a22 0x9741ef42cb85ce)))))))) (q (q (q (q (q (q (q (w 0x20e441b886f05ba 0x14443558a1f075e 0xb2c46388cd10aa 0xabc0df88cb0782) (w 0x393c042817701be 0x2d0404240df810a 0x27f206fc8c301be 0x37c2dd41bf83ee)) (q (w 0x1c6c1038992855f 0x9dc1ae889b0606 0x2064288886f01ee 0x8c438382df118e) (w 0x60a07bc0070bd6 0x231407b885501e2 0x230c06f8085055e 0x3de01388c2810b))) (q (q (w 0x21606f8085118a 0x37c462813d000d 0x24da042c8c3010a 0x217a06fc2e71a86) (w 0x12cc287801f0f7e 0xfa40ac413d8962 0xabe3938b988307 0xb2e3878b2d13a5)) (q (w 0x1b1435a80db1ca9 0xb1461f82cb01da 0xf3414586030f2e 0xd440ea860117b6) (w 0x18042c18d428597 0xc5630b8fa28607 0x1c3c17f8c8d0d89 0x1d5418188928653)))) (q (q (q (w 0x29a4704801b05ce 0x3ae1ab80ea8607 0x36721bfc2130ddd 0x36453843ad87da) (w 0x26745a18676876b 0xef459c43e99c76 0x21fa1dec6a9128a 0x100647c88ab143e)) (q (w 0xbee5e382fb14e1 0x2312218c2dd0a15 0x9740fc443d804e 0x56451e815e83f3) (w 0x1c3c1ad8d3e888b 0x2ec2232ca671316 0x388c00644678392 0x41413f84110f7a))) (q (q (w 0x7842bd813b0da6 0x22ba208c6a90e4e 0x104443784719d66 0x176c0824411918e) (w 0x41642a84111442 0xdc2247c69d11a1 0x250429a84250822 0x36dc42a813b03c2)) (q (w 0x21bc4688a810af6 0x21425d847101f2 0x214082889b115e 0x46c2684105918e) (w 0x15ec1b8c0f1194a 0x231c354815109e2 0x26f2082c105115e 0x41404285fb095a))))) (q (q (q (q (w 0x10446d8859e8823 0x4164578105118e 0x3072208ce3711a1 0x11c6042823b0776) (w 0x36544f344b5820a 0x133e11d85fb0bce 0x36c4003896910b1 0x2232267c23b099e)) (q (w 0x22bc26788c71c6e 0x4160428105096a 0x21544b0813b1679 0x12d608280270afe) (w 0x26ac0bf81e70739 0xcfc468886f0df6 0x226c4948ccf15ea 0x41404284b50ace))) (q (q (w 0x41401388c5115e 0x41401388c508e2 0x76436780b4820b 0x11fc21980670526) (w 0x2882033c791176a 0x193c468817f8df2 0x3e446341d9810a 0x226c06b885481f3)) (q (w 0x21408281d901f2 0x2fec1b840f98976 0x193c36b817f11f2 0x3e40a884f1100a) (w 0x22bc04281050d52 0x1ef4625870a81f3 0xc8418e81330766 0x38dc44d88550476)))) (q (q (q (w 0x231c25789bd010a 0x41433289bd06a2 0x10f207cc8af01f2 0x21408280f91cc2) (w 0xea411d8c1c81f3 0x131c265816e820b 0x2bcc1ef82430dea 0x7dc2f185e1046e)) (q (w 0x214082889a82df 0x81407c410581f2 0x97c09d894082ff 0xf7c1f182d30dd2) (w 0x7dc0b7865b15e6 0x2e6c5c541d9875e 0x10c43574205950e 0x5bc32d8af30176))) (q (q (w 0x2ee1d785fb03ee 0x232452682fb00b9 0x3c4102405d919a 0x169405d816f90aa) (w 0x144417385c500ba 0x7640b7405d919a 0x235402e85eb0be6 0x5fc35f8511119a)) (q (w 0xb9c07c80850b8a 0x2c6202ec8c7020a 0x29c425b860d003a 0x2ee173851101e2) (w 0x226a082c05d1379 0x3e4042816f964a 0x7ac06c8ad482ff 0x1aa427488c5168a)))))) (q (q (q (q (q (w 0x2ec42c41d9918e 0x1cf403340bb91d6 0x1ca439a8c8b0546 0x3942f987e30eda) (w 0x21846938d61003a 0x2a946a2818d168a 0x350c05d8007093e 0x19e3f482e70a22)) (q (w 0x216c3238a3511c9 0x4140bf81d900ce 0xf0404285c500ba 0x3e4042830701f2) (w 0x19e5a0843c80bb 0x86c02ec0f900ba 0x39611d85e28177 0x144c3af8a2b17cd))) (q (q (w 0x2b41e74105976a 0x107c3e681dd13aa 0x2fa056c1d508f6 0x5fe0f1808705aa) (w 0x38ca056c4810159 0x1c54420807303ea 0x183442241d98216 0x281c35f81d91192)) (q (w 0x293427241d98a22 0x1cc45538e1b08f2 0x12ec0ec885503aa 0x1745f488cd0a22) (w 0x76646380bb115e 0x162c184833f00f9 0x1cc268883102c6 0x2a412f821306fe)))) (q (q (q (w 0x4ec2bd8ac905de 0x2a632785110bfe 0x1a04159864b1c71 0x11442ae8e3b0c16) (w 0x162c70d84770a92 0x193c36b81d50e62 0x21520b1c5110bfe 0x327c25d81630152)) (q (w 0x76402e88af0436 0x26f4054c8c7010a 0x36ec530812682c7 0x18341da8714824f) (w 0x8cc44d41d98a22 0x16c45674205810a 0x2d1452e88c9024e 0x23142888007031a))) (q (q (w 0x2a402e820517d2 0x2a646388af02c6 0x226c08a8a1f03fd 0x21402e80a9164a) (w 0x49e0fc8876822b 0x287c09381d91199 0x226c08a8be910aa 0x1740548b25014a)) (q (w 0x2a418388c7010a 0x36dc1c040a9810a 0x3ac43741158c22 0x271442a8611115e) (w 0x353406b831d001a 0x17444d823b1aaa 0xfa206bc0bb010a 0xafc62f81d103b6))))) (q (q (q (q (w 0x45400641279e52 0x1a9409388391302 0x215452680eb10de 0x159c4b888af119a) (w 0x2ec06b8be91b62 0x2314054805d010a 0xef205dc0a9004e 0x85c1b381c3034e)) (q (w 0x19f430580270d52 0xcec19b87050926 0x312c2238d530506 0x124c55e827b0cfa) (w 0x23445f48c49084a 0x15843828e61193e 0x21405d864f0bfe 0x2a403380a900ba))) (q (q (w 0x103410a875080bb 0x230a033c01b01fa 0x18342f4405d80ba 0x1e4c7948e550e1e) (w 0x14bc30082b70ef6 0x2a61a881d517b6 0x82c05dc0c300cd 0x27ec56940d78606)) (q (w 0x3f6111823d1562 0x9dc70480d714d1 0x1a24604833081af 0x37145888b6d1cf2) (w 0x34c42fc83510c1a 0x2674244411585ce 0x58e0a0831e824f 0x636288846f14e1)))) (q (q (q (w 0x69e36682710d91 0x2f320ecc0a510b9 0x76445b41f98692 0x7fe445878c83b3) (w 0x1bc4268811b1bdd 0x82e2068e08840b 0x329210ac94300b9 0x7541738c55067a)) (q (w 0x8ce34f805c8437 0x29a211bc6a90e4e 0xe24378420b8416 0x3d6a11ec6d713da) (w 0x46c0f184d500a2 0xb645ac82b31072 0x8f45428e39104a 0x21540ea89ed0466))) (q (q (w 0x8dc36b88cd1136 0x14645788c7042a 0xaba02dc4d900b5 0x14602886a90466) (w 0x1a403783b90345 0xb8424b85410112 0x68e10a885480d3 0xd5c620851900f9)) (q (w 0x299c1a0821a80fb 0x232a10dc1d5156a 0x29a455a80dd070a 0x8de0ea88d11136) (w 0x10941c486550de9 0x1b40a98069127e 0x3b44c283850386 0x29a443a80d901ba))))))) (q (q (q (q (w 0x23cc45088f9147e 0x14402e869f046e 0x2342036c1a302a2 0x2b4402e42378466) (w 0xab2036c06d047b 0x105c73142438dfa 0x28fc356887e84e3 0x21aa13dc8bf1156)) (q (w 0x88444885011b9e 0x24e44c83510126 0x24c110cac5127d 0x360c13d8b270236) (w 0xc8c672846308d6 0x1740d1805109ae 0x2b44028805d1d22 0x37242e6405180ba))) (q (q (w 0x11b402c84168127 0x1a8c38688c880b3 0x46c49f8ab10522 0x79402c84d504f7) (w 0x2344516886f075e 0x17436b88c71136 0x14412181a30782 0x9ec2394059919a)) (q (w 0x28b443781e5075e 0x2334463889b11a2 0x17436b80590d3e 0x1660d180510782) (w 0x1c24378820512cd 0x17436b805909ae 0x1ee4028405980a2 0x14602e8ad100b2)))) (q (w 0x19c02cc1cf00f9 0x36dc5b182610186 0x214c704835114ce 0x12ac432885b10a2) (w 0x1aa439385c500ba 0xcf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,66527433515093),(4,954848892909838389),(5,100609676443681),(8,19647332212725034982252566),(10,382835107062423557),(14,37936842579973),(16,9371648620262064889941),(18,139102583701558),(19,123703179010133),(20,1040432127760121943),(21,1144046254868324437),(22,2040039),(23,990910679572848773),(24,1153027619761135761),(29,39034340671495),(32,572025875844210733),(34,842259452048605331),(37,537323407446460821657103761545),(38,2039904),(39,29017651170518961557717020),(40,9408920467961177366649),(41,38388006931717495716503634),(42,11601918239147480104742537701976965884848447537177),(43,21104030014089462360109902238228889646),(44,68725986828317),(45,8486470664937018941593),(46,17114497145),(51,2843688057320036421347134951557539019484471320),(52,72845639868082703123513489),(54,5172583969057284454200448715268161),(58,72543961761470703555387444),(63,12819292332),(66,140203169316985),(70,707149264204210309),(72,563003285842657312),(73,66463874518071261215460302063141183506),(75,1216014784571498502),(77,2089298657723290842374773225496597),(78,539804727765020336780639010951),(80,119860458823823),(82,12953264180),(83,563017027187785773),(84,37783101264014817041489945),(86,1967616586453945731687391428812817),(88,5476443726140886613743508215889926),(91,4686035998007196393489),(92,7674566190327542120583),(93,16949360829613213912511339015381909525),(96,88255274563518880117104644),(98,126459139006569),(99,28715161434176124608938005),(103,454917993894682649),(104,139103321989303),(105,247727118711201811),(106,16711688345),(107,2535553769544134258031175299145752),(109,2535603291679657026567956389470212),(111,37783064348007571302817812),(113,423386199433338905),(114,130857454854327),(115,4685932415214894374937),(117,562996687027806233),(122,720660063086346386),(123,123709286195287),(124,9408794346274111004725),(125,68913457641441880074362935),(126,571978776706479850621759840309),(128,84122639949876),(129,1013427027100229785),(130,279803768650418371858553634845),(131,8117526762517664342163),(133,86321931657268),(135,103364361756724),(137,117108257234996),(138,170159960874930894455067215619193787744260),(140,7822122130718134927413),(147,6815169433920674243140822487138320),(149,7084121750183130882103),(150,126452159684713),(152,314474552415622775944287592494),(155,106115154198660),(158,2028481146425487631770130080636948),(159,118209782341785),(161,100615851245715),(164,9408924968811891384480),(167,118210252169351),(171,38388006967746293205311574),(176,1035949974583173326),(177,118210252169369),(178,20937795382504471522075606384950853676),(180,7969714099905612644497),(183,140203236270134),(187,131956831363177),(191,936843840786145416),(192,4612122914324849532960),(193,14646962521644095184916),(194,88255274419400942658158596),(196,38388006895679900590964765),(197,123315045723609250320875537),(198,4612140935321770827796),(199,4686035980413466746909),(200,418865005472260125),(201,1013398437112578076),(204,314474552304838721562902642716),(206,4612194982366663966756),(208,436896998315434009),(211,68727664771117),(212,572025878663061551),(214,8214690355266556165292223898001429),(215,572010484829167648),(217,106115153993840),(219,1148550411231789246),(220,1148550411634532545),(221,14429986870),(223,7969862720892540354693),(229,8043753310768690602117),(236,1026875694917255192),(237,508942495712141344),(238,15089819488501457166344),(247,66498041373283707463499912),(249,16711688304),(252,68725651234869),(253,33853944789822183766851600),(255,143617668984422439949571260420),(261,309510399661912958936715329560),(265,11611185204),(266,140202162200697),(267,9150598488138068787264),(268,11074052148),(269,31133418816191216807518228),(271,544997684231725141),(272,9408911456352667607062),(274,571987392802971655),(277,122106193817057960447385617),(280,8322211925),(281,17114833017),(282,116558702321757),(283,17113776249),(286,17113751604),(287,983142),(288,58337164770965571198763100),(290,31133160660864922755940356),(293,4361245480440631997371145244827701),(295,508963937866719277),(296,999917878961709188),(299,14905541230836763238432),(301,220455974060076),(302,106115556941876),(307,4686035998006323879961),(309,10847144912743133528070),(311,53882311630898),(312,8486502191234995904646),(313,9187050574587093590103),(314,562979093835128857),(315,4612122915423690072093),(316,4685981957011966451797),(318,534854477731978015660810477628),(319,999920074092650643),(320,136903627317395),(322,76473450213997476484194449),(329,30239925592079),(332,61026586763311),(334,48854727042712331440346830928112427012),(335,628940642424331268322118254734),(336,86321931673749),(337,563003834994483255),(338,436900846740611104),(339,999899734335553686),(340,2515258979331053215718157349814300),(341,84023517582450822507331602),(344,1085473625820594333),(346,4561052333271556646016106291161959330040160281),(349,277325772619590373231521382449),(350,34156213156219589218418733),(356,140203236122769),(357,2555893128923544553395338852343833),(358,572025879065714767),(359,77078319199900433626169534),(360,4685941425715099918383),(364,2398355982997856133142),(365,1139543209829392544),(369,8302007727800557142149),(370,4686036006805437218917),(375,16175128751),(376,33539064520726),(377,132506252222621),(378,5111724359635903771192778510401589),(379,954848891298914397),(385,20771215915286340538450540156099461144),(388,103365100077108),(390,436899747228942415),(391,572024230469156911),(394,4612140932572455116853),(395,37782732261570551944241191),(402,67102504287608916336156822),(403,69826370838587),(404,20937876492335541792812127441509515284),(407,17181450397),(408,3763397025106856566790),(412,9445818456958974992544),(421,2515258979633616757054436358225948),(428,151045309478398148029513392132),(431,139103255052384),(432,9408663684156731105303),(434,572025876515356719),(436,1139543209829179545),(437,8117526762517462917254),(438,103915527053364),(439,139100905914420),(441,2029285977041364189188),(442,2535581006341135234067634657280044),(443,33854018585813373099032620),(444,314474553042879642188718202902),(445,21103705443539299784353635982117109780),(449,139100905775156),(451,5111711971772292256281481385705525),(463,549493036447866899),(464,12953575596),(465,4686031508153813434415),(466,688320655740154108318809391110),(469,314473948469262345536983933006),(470,4169432590551519764557),(472,16980385985),(475,547233879785268492816664821893),(479,4538191810746502094868),(485,563017027993190445),(489,69826370822199),(490,314474553005990655443782287404),(491,35737684910105),(492,38388006967746843095203917),(493,25388807397082652425232390),(496,35738289020960),(499,139104395731104),(501,20605326119329653072569700807524859948),(503,468429891147636781),(507,572014334193311791),(508,29017724939481407440912404),(509,15302434957),(512,76170591596807562296205337),(519,9150233644883486449689),(520,9297595909047075643417),(521,38388006967750691788636218),(522,69827377619015),(527,224306412503116),(532,27808430162463454560198676),(533,170161290143531123540902925155333061099524),(536,869299194304897169),(543,41875712499082761351820879333862645907),(544,594278926303732231058777817224),(545,69827377635407),(546,15089828483055858384913),(548,314474553374970580061811040311),(549,4686036001857030864941),(551,1148536115432759443),(553,38386973864499873858363421),(555,314474553042879639991171342361),(556,454899300049502253),(562,37782621459499023270576132),(563,508960089374433305),(564,118761685901462),(566,15436669071),(570,1085494518219399313),(579,468430990793498671),(583,1876092),(584,1085487370991141009),(586,37782769240639186508480532),(587,72845344589573134576918664),(588,7932969247040316113053),(589,633898146196754209955879583897),(596,14351972260597132320786),(598,70126146709437536547643445),(612,1148550409084174493),(614,314474552378742799696000426028),(624,2576175524018721153735848651767828),(627,238718269719232517),(629,572017630178107414),(630,8892371075658247446664),(635,1139500876215558196),(636,1040450275608043655),(639,38386973832958183657906197),(641,70126220505421030774784055),(643,15053052124237509427229),(654,314470925970241356379577516064),(658,12839492374438441811996),(660,37480131907821365579317276),(661,7822284264151601283133),(662,9445818456958840610969),(663,15053106176229332672544),(664,4575346525265165926444),(665,122060489269405),(666,139102919516317),(667,38387453335714109019439118),(669,8523364136589280223366),(670,5903647236803349594244),(674,563017579560869933),(689,972865490979594390),(690,8486515702584237539465),(693,299612623073542241224168251399),(694,140203907670241),(696,1040432131049029768),(700,68725181653069),(712,118757793144980),(714,15053115174631689027616),(721,213861857525859),(723,9297717512285738139702),(725,15503646873),(734,31435797993665150559920133),(735,38388006967722100727685126),(736,4612172460519162650677),(737,972895727750684808),(739,572010484829118496),(740,7674714817361918132360),(741,1121528813937500376),(743,3800475183379724541977),(744,38387195238944507204976679),(750,2072696),(751,1013427027099984005),(756,1315106069726666773),(762,139646366089276),(766,1139528367697559616),(768,562985691106353184),(776,95118292983860),(778,29139474259987),(782,1639378441399312433),(783,37480722248663321169739820),(785,4685981937217938071569),(786,8117414155484079988869),(787,66498779238544706290983045),(788,8191286718313780134033),(789,999917329071923353),(790,144128933447737351),(791,2676394352717953069513766220200195130552393757),(792,572025879400980509),(796,9335043388883103547537),(802,27203708975707365537128454),(804,860240859504279581),(805,77078319199900433626169407),(806,100615448576132),(808,140203907596481),(809,14610384289870383587374),(811,17114603713),(816,4381527874628597679117423983648821),(822,508963937866588197),(828,1139534415010627648),(829,14646994047940528488452),(834,77380661330765482836009150),(845,7969682573057946550336),(848,382841706414252057),(850,118208037281844),(853,508960090381033489),(854,1013428127954239645),(855,131951059804241),(857,534855082268683806469490794558),(861,968358592548855860),(862,1040451374381850710),(864,14905541237437054328885),(865,7896161326732369788982),(866,4648863265240792809516),(876,38388006963242141405921340),(885,3320792278522472734741),(886,106111194366006),(891,30225359338372845508173830),(895,4686036000755103006775),(896,572002786771132454),(901,1085494516071661704),(902,311998673001197845845612339246),(903,68723436593172),(907,47834259382294),(908,572013781216280623),(917,572025879065534511),(918,216055242866692),(919,218254266122244),(921,213858904293420),(922,222652312633348),(923,3318039),(924,224851335888900),(925,468429892288651341),(927,1842040971433844782),(928,3252489),(929,3318025),(930,3350793),(931,3219725),(932,563017030140862524),(933,3318029),(934,3186959),(935,3318031),(937,3252501),(938,16617114724940539780477122406007373845),(940,3186967),(942,3252503),(943,436900846606229533),(944,2576175536109455283082613892792364),(945,3350807),(947,3318043),(948,3350811),(949,4685936918815997894663),(951,3318049),(952,572019281593229374),(954,3219749),(955,3252517),(957,3350821),(958,3186983),(960,3252519),(961,3285287),(963,3350823),(964,216057927548972),(965,14646976032994075500562),(966,217707194990636),(968,222105241501740),(969,224854020571180),(972,3285297),(974,67707778565886061436469312),(975,213861052039244),(976,76170222797034074375888946),(977,220458121805900),(979,37479061866046405432672284),(981,123617240136390028231540764),(984,1085494518219284663),(985,20937876489857849469331680205572841497),(986,972895729965277319),(987,3136266277794537988117),(989,3252549),(990,10268852361),(993,3187015),(995,3252551),(996,3318087),(998,222657145061452),(999,14942268070955837972498),(1000,217709342736460),(1001,14647120165776485146642),(1002,14757800630218742456338),(1003,15052948535398095282194),(1006,3318097),(1008,77077212210542447646490694),(1009,224307217989731),(1010,216060880781411),(1011,563017030140936269),(1012,68725181423645),(1013,86321663098932),(1014,490925348289355796),(1015,8892312542606517280913),(1016,3318109),(1020,76473450434700800018735264),(1021,3318111),(1022,1134992872366907445),(1024,1842018978516606982),(1025,3252585),(1027,18135842856281024290144260),(1029,70122309674080214276644917),(1030,2361467000100808409132),(1035,3173222820734921252885),(1037,1148550409083920537),(1039,1843320),(1043,8855464076159304409142),(1044,125352446664809),(1045,9298240002412830990441),(1057,633898146454972550907230543964),(1060,67102135280663800793243798),(1063,563003285440184340),(1071,88255274473445787856699396),(1089,2072660),(1090,382838957366747165),(1091,38388006891177951707627582),(1092,2039908),(1094,1753212),(1095,85767611654165),(1097,1906761929699564254969570930106372),(1099,46733271146501),(1107,21103725753174213833784206204711616516),(1130,1135023664799326258),(1134,4686036006805437251688),(1147,9445818456959444689053),(1151,279807698175818434919547650064),(1159,4686022496006420889647),(1162,463924093772251215),(1163,8191178622027387027601),(1164,572025328839942191),(1165,2576175538527085489306150692552724),(1166,69827377741886),(1167,51682885672982),(1168,67626139820100),(1169,68726255427661),(1170,69825297276990),(1171,382838957635182617),(1172,382838957366747161),(1174,382835107532316694),(1175,2535581002712844998079120905904132),(1176,3689546993467687747588),(1177,391843406298685460),(1181,309516142871203859368608210966),(1182,117108525670534),(1183,34088551882774),(1185,140202162692249),(1188,10268893316),(1189,314470321470447071964445335577),(1190,37783101318059662709833774),(1191,1013428673683046536),(1193,139104327958615),(1194,35738087759892),(1195,307028474806638644704122732566),(1196,68726724984883),(1197,3542202753600629358668),(1199,15053106167432971141196),(1200,119307280056406),(1202,468430991934496847),(1203,106115690905654),(1204,140200014823577),(1206,4685981960860726591535),(1207,69827377872990),(1208,15101255833),(1209,572017632325853206),(1210,140204444410049),(1211,9297978754047796494389),(1212,69827377872958),(1213,572024226576769071),(1214,33854018585804027250196524),(1215,572025878461554743),(1216,127008022601863),(1218,140202431127709),(1219,689132662241525788),(1221,30240126828564),(1222,2576175541549400078894363406999606),(1223,85772108210197),(1224,15503728823),(1227,77380661380305078804144288),(1228,4058752127208774164559),(1229,3320765255823988736044),(1231,2039860),(1233,37782916828106975730901013),(1234,136905372737689),(1235,12282150975),(1238,31435797993673398306627605),(1239,1744996),(1240,68727664648261),(1241,4686036006804967399511),(1242,572019281996005438),(1243,121510330744989),(1248,86321730322579),(1251,9297843613625530097688),(1252,12953510038),(1253,572019281391788079),(1255,123709488152729),(1256,69825498669118),(1257,563009331411722260),(1258,1819489987813892140),(1259,66497856775238581174181940),(1261,1745020),(1262,270246217769164845),(1263,4685981960860726730799),(1264,38387158331941710465277956),(1265,118207768879236),(1269,563017030140600349),(1271,7969952794534355320966),(1272,117108257235078),(1273,69827377725500),(1274,571992890495352870),(1275,563017031214342189),(1276,707149264137011332),(1277,86321931657350),(1279,414377898989232148),(1281,33854018585810625662386222),(1282,571990141984759834),(1284,32989040255012),(1285,1135023664799686749),(1286,2576118579078961000193125115068422),(1288,571992890495336480),(1289,34088551882790),(1290,2576138397908276654113774499119148),(1291,51682885673030),(1292,69827377856604),(1293,571992890495377446),(1294,436895898602479645),(1295,436895896790343705),(1297,9408852905719825146001),(1298,139104395731097),(1299,8855464076159572877366),(1300,3837386691973973352455),(1302,563003283292266521),(1303,4685909891719534927897),(1304,563017031214440493),(1306,3763527634444456501268),(1308,106115691421853),(1309,166643082891173894),(1311,292764215905853465),(1313,292763115857379348),(1314,508960090515308561),(1315,633901471333153050184327233708),(1317,1298227737636726419469286296985607),(1318,131956697178221),(1320,9371959417022582866041),(1321,15503515702),(1324,34088551882759),(1325,382836208453320729),(1327,563017031214735452),(1328,53332421566486),(1329,869299194304921745),(1330,4612100396326712680473),(1331,32989040254996),(1332,562985691240636436),(1335,68726725247027),(1337,4685909879624235933725),(1338,423386197420032007),(1339,100616858026134),(1341,16711024704),(1342,4612140935321771057205),(1345,8486515701484524347494),(1347,382835108740366361),(1348,4169459613797410512944),(1349,81073589989720068),(1350,968380033025605768),(1351,252558508504491642501588156455),(1353,864776896871931929),(1355,869298094457880736),(1356,123708011634800),(1358,436900846605959197),(1359,436900847075696665),(1360,572010484829167686),(1361,572025879736918108),(1363,563003286044188704),(1364,66498779238544706290983046),(1365,118757793144853),(1366,2576175538527602074710204653879340),(1367,314473646348514927369418973228),(1368,30240126844950),(1369,563003286043729937),(1370,247727118711201797),(1371,314470925711986937148620578848),(1372,118761685434463),(1373,69825095983126),(1375,252558508393802167011315433476),(1377,563000534983155732),(1379,117110270566547),(1380,140203706269883),(1381,7084252354570109820981),(1382,1040437078246555702),(1384,1744948),(1386,118757994471572),(1387,140750441652369),(1389,314462765019847561098163421208),(1390,2039892),(1391,999887088206897294),(1393,4058752127208035393543),(1394,38388006967746843095261249),(1395,831929559901757939104627564577),(1396,77380587593311190034653329),(1399,1040455223477985487),(1400,139091777888277),(1401,106115557081245),(1402,382841706145816605),(1405,37782363340203724858834988),(1407,1144046262788087982),(1409,468430991934283783),(1411,4686035998007666155573),(1414,572025875709927444),(1416,563017031214735420),(1418,4686036000755102965813),(1419,1751930493294796804),(1421,869291495843684413),(1422,33853944789827131569438764),(1423,37479061866046405432614940),(1424,38083524775852071021019158),(1425,1040450275608289415),(1427,1148541614467752086),(1428,14905541237433698803765),(1429,20937105661722705870220209271324483606),(1430,33853944789819433645621292),(1431,1153027618216861757),(1432,3210116310531607797785),(1434,37479061875055253954797596),(1437,116556621946973),(1439,55313890842610679671480414),(1442,53332153114644),(1443,544992186539229222),(1444,14942101406429315383300),(1445,140200686051478),(1446,127006546518169),(1447,139101174472878),(1448,14646994047942407692292),(1449,38385719337267581029810204),(1450,106115154362521),(1456,118209782317222),(1458,127006345191577),(1459,140202229817476),(1460,454892702778236933),(1461,508960090381066257),(1463,3136320334185749331972),(1464,382843355748802580),(1465,1787959290313760772),(1467,1837530776884428881),(1468,1270064574820999191),(1469,69826371133531),(1470,123315119582654135588864081),(1471,4169459613798752854093),(1472,720660063086346256),(1473,7896161326732369723446),(1474,212944427136656475319624056836),(1475,3173083187703512612868),(1476,37480722248671019093557292),(1477,30831298131823994318561284),(1478,688374454119849186072822095878),(1479,34088551653395),(1480,14429986999),(1481,1117010918040862774),(1482,572010485097168925),(1483,572010485097603104),(1486,38387195193890916597440534),(1488,37478951172067865758367772),(1492,34155991781788153232621605),(1493,69822679752751),(1497,14905478154053029724189),(1498,508960089911697440),(1499,8191210153272293859463),(1502,572025879736918076),(1504,19345063877848428137775132),(1505,110621398472192531379150926),(1508,4648867771589467684908),(1509,4648867771589669011500),(1511,122060287959172),(1512,69827176046639),(1513,69825296998447),(1515,572019281995980887),(1516,4132476041012858945552),(1517,436884902009765913),(1518,76471679389622293513953440),(1522,25388807397082652290990086),(1524,1876020),(1526,68725651284027),(1528,468430992672219143),(1534,486445941273698372),(1536,468429892825489444),(1537,787368252881775604444546121774),(1539,69825297129531),(1543,572024229395554336),(1544,572025876515348512),(1545,4501496501875354517541),(1546,1842001386330562566),(1552,572024229395554366),(1558,314465183056012789434441646124),(1564,1824027674583752780),(1565,1783495277937418316),(1566,17114521783),(1567,563003284902903825),(1569,486445941138726917),(1570,3984965149814424215629),(1571,68726725288027),(1573,16174760113),(1574,139096341946471),(1575,98531513050719486512644174),(1578,463906499438460975),(1580,2089231806845254059076751080964100),(1581,468430992672694351),(1582,9799082121),(1587,454914145603756037),(1589,563017030878896181),(1591,123709890928846),(1592,563003286043729945),(1593,8486529200182671515712),(1594,572025879736934494),(1596,69521204589642911155667092),(1597,3689740663647176466457),(1599,8855464081656862548032),(1600,1035946675980648582),(1603,19647295278696244109811718),(1608,4169459615997977272337),(1609,572019281391935567),(1611,132506252222516),(1614,52232909922324),(1615,2072628),(1616,238708374383042582),(1617,436878302859436054),(1620,123709353812121),(1623,463922444504342535),(1624,67625804152854),(1626,51682885181459),(1630,69825297080375),(1631,1787984030600568836),(1632,252570296601189082355875618862),(1635,562985691710398496),(1640,127008492937351),(1642,4686035998007800373303),(1643,292763116192899092),(1644,508960090515251217),(1645,999917328668999815),(1646,869298093988085920),(1647,562980193548083220),(1649,292768064666312729),(1650,1013431976379195590),(1651,572025879736934462),(1653,14429904959),(1655,571992890830938160),(1657,9445746397715736690841),(1659,571992890495352854),(1660,571992890495377430),(1661,4685864843627626668057),(1671,1067415241073754160),(1672,69827377741871),(1673,15503646870),(1674,562980193548083225),(1676,423386197419933718),(1677,972895729965277332),(1680,1837528577726980174),(1682,88859885128367218314625030),(1686,136905372737751),(1689,562985691710398512),(1690,572025878662783005),(1691,563017029805056045),(1692,32946770778245046251143196),(1694,127008962560183),(1695,3689610048812018343940),(1697,563000534513369133),(1698,391858251249369095),(1702,14429905031),(1703,562985691710201881),(1708,572025879535558743),(1711,869298093988085913),(1715,3468379737510098706453),(1716,50583239565331),(1718,279803768650400330518922051588),(1721,1013427027301343385),(1723,1139543210634780829),(1724,66498890031599139232579645),(1727,1837521980522930254),(1728,454892702778163205),(1733,33539064520742),(1735,508942496047505425),(1736,122407281429727605179383836),(1739,175654130839355399),(1741,4649011904371877331020),(1744,563017029335531597),(1745,1819489987679658030),(1748,1824004580007124998),(1749,17114587340),(1751,563009333559263261),(1752,131956697145449),(1754,1080989263283847228),(1755,140203236507823),(1760,53332421533776),(1761,508963937866604583),(1763,2515298598550983041090666382344268),(1764,14757823148216879308818),(1765,563017029805154349),(1766,572017629976780822),(1767,563000534513197081),(1768,382851053470777349),(1769,38386900045993434027507756),(1770,123709689569425),(1771,4686036011203685031965),(1772,53332622811168),(1774,1769943792292634630),(1775,3763342978061292322820),(1776,9371513490831961399325),(1777,130857387729079),(1780,2619698896935045136423),(1785,572013781216305199),(1786,29017651170518961356374044),(1787,30225359338372845508116486),(1788,314474552341826793549437788213),(1789,4686022496006420889679),(1790,562979092895604761),(1793,1783478785128718412),(1795,123314012683421475182051360),(1796,562985691240636452),(1798,391847256133115929),(1799,18610956671574681050394325957069651972),(1802,118209782268057),(1804,972894628239057046),(1807,391843405828792327),(1810,2576175538829833489089161882615852),(1811,15503909047),(1814,572008833883758630),(1815,1013428675696337032),(1818,1842007985816510510),(1820,436884902143983641),(1821,68726725238869),(1822,968378385771577497),(1824,69827377856572),(1825,4686036006804967137335),(1827,118210453495974),(1828,34156176249234388490338350),(1830,2089231806845364757556692634509333),(1831,140203907539137),(1834,68723436593188),(1835,572024229798355023),(1840,1148550411634614487),(1841,122060220711095),(1842,382843355748802585),(1844,118207768879241),(1847,563017030879060045),(1848,68726725271643),(1851,1842020078028251140),(1852,68726724976693),(1853,563000534983155748),(1858,4612122903329531928601),(1859,1459212463857246217),(1860,307043285734533586578026397724),(1862,4612235519711716900941),(1863,88859885128365020432351286),(1864,123709488275639),(1865,1819524072808636460),(1868,4686036000755103023157),(1877,468430992672546863),(1881,436895897461628957),(1883,508963938873499696),(1884,508942496181723153),(1888,123616465476733266517180420),(1891,572025877991931983),(1897,68725584339004),(1899,563017030409134125),(1913,1148541612991111325),(1916,572024230267854903),(1928,454899300049461268),(1936,1044961019443912840),(1941,441397847553171511),(1946,106115154411670),(1957,69825297096763),(1960,1783494178157273166),(1961,139103052759068),(1970,1010193228048634083570570797104),(1973,702614873888530485),(1980,106113677393948),(1986,869299194304921649),(1996,88520953921552),(2001,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711946 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6457864b1d09 0x854028806711a2 0x54c49f40c38466 0x29a432581a3998e) (w 0x30c45a88a111f2 0x8cc028821500ce 0x30e351805c80cf 0x289c43589771b5d)) (q (w 0xf7437842059156 0xbc49f824b0712 0x1abc102858f0a02 0x134408d84f90d3e) (w 0x8040e181bf0d46 0x944088807102e2 0xbe02e84d900a2 0x6fc017862f10e9))) (q (q (w 0x136427c825100e2 0xbe033805100ba 0x102c26a811b0441 0x36dc57941118cb2) (w 0x109408b808f0356 0x26dc4c2808f801a 0x21bc66881e5089e 0x44402e8237145a)) (q (w 0x19c44d885500a2 0x113c0474117805e 0x26dc7bc8cd1130a 0x1a7c47c8d1510ea) (w 0x216c028811100ba 0x19c01781171142 0x30c330885c805f 0x2194430885306a2)))) (q (q (q (w 0x17401784d70d3e 0x72a033c2151136 0x17443f8b67130a 0x10ec511849c811f) (w 0x2bbc29c84b90b2e 0x14402e802f09ae 0x198435188768187 0x30a088c05d10f6)) (q (w 0xd4406c811103ce 0x22bc51f808f14d2 0x135c577869f00ce 0x226c02e802f00a2) (w 0x14438486f080a3 0x46c44d893f0712 0xbe02e802f164e 0x17401786a31b61))) (q (q (w 0x146154858e805f 0x1745688c3d005d 0x19e03688ae805f 0x19e0338651005d) (w 0x382402c80bb14d1 0x8dc44d807d10a6 0x6e42e2869f0956 0x97c130805d1286)) (q (w 0xbc177864f1592 0x2dcc558406d80ce 0xe2c111878d00fb 0x6c0d1824d071e) (w 0xd447048a67040e 0x228447c879d10b6 0x312c12f826100da 0x17fc4a182ef1592))))) (q (q (q (q (w 0x1b5c03385c50c9e 0x174017869f0cca 0x1a8c0624067847a 0x1a8c481406d80ba) (w 0x1a7c48487e10b42 0x17473183fd0776 0x16b43f088ca811f 0x1ad473c801b01b6)) (q (w 0x18043628e550e1e 0xd441e883cd0516 0x70c1dd830b0dae 0x2ec72788ae8177) (w 0x7041fe802f0cca 0x5341dd8e6308da 0x19c7138067011e 0x392036c06d011f))) (q (q (w 0x23c2f5806d0c9e 0x1745688067005e 0x39840d8868480cf 0x19c3828b270672) (w 0xbe2bd805d005e 0x2b2a033c1f5092d 0x3acc440406d86a2 0x238a047c8c111c6)) (q (w 0xe9c71e40218042 0xfdc71a40bb8476 0x290c74983cd079e 0x4d407f80448187) (w 0x28c043800d04be 0x27405e80bf0c4a 0x2342022c2dd06fa 0x163c043c5110a6a)))) (q (q (q (w 0x14d438f8ad68147 0x15fc3548ab7115e 0x36e466802f11a6 0x1abc06d80870b15) (w 0x23345da84250146 0x42466d800c810f 0x4ec13f87bd151a 0x14042a48ab7115e)) (q (w 0x234c5da858f0b1a 0xe8431440a3805e 0x2adc457813b02fe 0x1cc01788d30a92) (w 0x95c02288ae81b7 0x162c280851111a2 0x1abc03981f501b6 0x11343e680a308ee))) (q (q (w 0x23345da80870846 0x11601788d3172e 0x6540cb832b02f1 0x1da416e80bf00ee) (w 0x2ddc457807303d2 0x35a455b883908ee 0x223c54e8b6b0b1e 0x2e5c022886f046a)) (q (w 0x234c4668855176a 0x6ea022c02f1186 0x2adc61d88af16e6 0x1de466802f11a6) (w 0x1dc5228d6d0b19 0x2e5c0af8015006e 0x2334078892d176a 0x1de01788c311a6)))))) (q (q (q (q (q (w 0xe9c0a74045808a 0xf4c31a822e810f 0x93c1b182591b16 0xcc043889b14ce) (w 0x1ef454680d913f6 0x163c280851104fe 0x30ec3c08549030e 0x2adc4578c390f52)) (q (w 0x28e01788d3084e 0x1abc03980890b91 0x22bc0f080a308ee 0x234c4668427156e) (w 0x95c45740a3805e 0x7d43e680bf05ba 0x1abc23c80730112 0x2e5c051858d08ee))) (q (q (w 0x234c466807710aa 0x114213802f1186 0x27c5a78d5e8113 0xb7422080bf0116) (w 0x1cc0f48ab7115e 0x163c46884770d5e 0x8d442a87e9153a 0x234c466807710de)) (q (w 0x108421380891186 0x1162bf802f008a 0xf3a03bc14102cd 0x1f346168e9317a6) (w 0x262c58f8a668113 0x125c05080bc8117 0x1c4c574409f83c6 0xb5c38588ca8143)))) (q (q (q (w 0xa9c06c88490186 0x4ec0f0854900ee 0x368a051c02f11a6 0xe441e783cd1756) (w 0xda445780a31136 0x9fc4688c390f7a 0x165428085110a1e 0xbc46985490b1e)) (q (w 0x1ef407f8142817f 0xe4415540a38146 0x1d74051889b05ce 0x12ec61d8c39083e) (w 0xbc469855310aa 0x30e170809e8147 0x28c24087ef1071 0x2e5c0c088d10a6a))) (q (q (w 0x2fc2c08d6908ee 0x28e01788d310aa 0x15e40fc897b1335 0x234444d86b10082) (w 0x22bc16f83690932 0x78405f85810146 0xbc4698b970aa6 0xd341e840a390aa)) (q (w 0x16346ec80890576 0xb840334089980e 0x11ec212883900e6 0x22bc29a8089089a) (w 0x162c28888d106d2 0x199442a80a30b1a 0x19e01788d3172e 0xfd40d982b5115d))))) (q (q (q (q (w 0x4743dd84b31136 0x1ce461d8c3916de 0x163c2ca850f0e8a 0x28e469855301e2) (w 0x154c05185810851 0x28e49680f111a6 0x11ec29a80c31071 0x163423b86650112)) (q (w 0x1f42044c02f11a6 0x226c0c1837308f6 0x234404488af0366 0x28c5538dd90b1a) (w 0x57c02f8015006e 0x2e5c03380f1125a 0x199401788c311a6 0x287c42a4067808a))) (q (q (w 0x22bc0d98a251136 0x234450e869119ae 0x230c437888f0fd2 0x116022866500ce) (w 0xb8424b8491013d 0xf2468786d480cf 0x8e470a4089867e 0x2344fc8076813f)) (q (w 0x5ec3de408d80e6 0x19d2051ca8d034a 0xa6437340bf9f0a 0x36e04580c3872e) (w 0x396169814d1e69 0x23609d809f0119 0x226c1c8881714cd 0x14042c38089011a)))) (q (q (q (w 0x19c39288cd0976 0x234c58388d10a6a 0x70c0eb883900e6 0x15fc354802f0782) (w 0x1d8c1e48f648113 0x1dc415584b713fe 0xb9c1c889d1102e 0x2246b4808d1136)) (q (w 0x1cc29a8067119a 0x75c583883911a2 0x234c42a81c30976 0x5044e44067805e) (w 0x11403388af10aa 0xdf406c80a28113 0x32f406188d10116 0x70c28085830a22))) (q (q (w 0x22bc01788d3030e 0xe2436f80be811b 0x12dc00e872c813f 0x296415588170eb6) (w 0x2342051cd6905ce 0x27c337837d129a 0x66c1ef409f8dbe 0x1ef44668c4b151a)) (q (w 0x6f40bd809f02fa 0x28c1c48397072a 0x16142a9854d0276 0x234c0e184bb0a92) (w 0x19c04688af005e 0x27ec546409f90aa 0x1cc16e80bd0132 0x2f623b88af0d5e))))))) (q (q (q (q (q (q (w 0xb7c1b4824111a1 0x23404f8589017a 0x19c45780891136 0x70c01788d310aa) (w 0x32f406d4067808a 0x377a044c5830a22 0x4846c583d30c6a 0x23617389570116)) (q (w 0x234414283a10141 0x119204fc8cd1236 0x25ec04f808d14be 0x12c425b8689003a) (w 0x9a410380891ad2 0x126444d892914b6 0x234c457883905ba 0x19c0ea81d301e2))) (q (q (w 0x61c02281c3005e 0x2f7471e40679186 0x2304425896705ba 0x73c0e6891310ce) (w 0x220445687e90392 0x1b9a044c1c3005e 0x21ba046c6e1077e 0x18a4138409f839e)) (q (w 0x2ec1d380871072 0x215445781cd0276 0x27c2a4889b10de 0x21e2043c04500ce) (w 0xb6c43d8b3f0176 0x144c426886d0282 0x269c49240a19416 0x1cc03b80d90962)))) (q (q (q (w 0x21540e688390282 0x21c44d80a110de 0x19c04f80890386 0x2e444354073808a) (w 0x11403981c91526 0x27c022407380ce 0xe24531408780ce 0x2214051884b067e)) (q (w 0x2204010808f039a 0x860e1802f0976 0x2332044c0670469 0x23540e68a2511fe) (w 0xe5c1ca86df10de 0x22bc17385850146 0x1cc04380210112 0x21e25d804500ce))) (q (q (w 0x84043845310dd 0x2154022806700e6 0x840e4886e8043 0x864618067008a) (w 0x27ea022c02f11a5 0x19e19080770472 0x1ac3de89fb1381 0x78409d889b00ce)) (q (w 0x16d409e406790aa 0x128c06586150966 0x57c01b8015170e 0x12ec01081d502b2) (w 0x3c8200ac06701e2 0x3140bb8f3505be 0x17c45783210476 0x17ac0ac815f0236))))) (q (q (q (q (w 0x8ec723406b81e2 0x126203bc17700e7 0x70c457807705be 0x19c00a889b00d6) (w 0x2e4445740158042 0x5600a8f6b1136 0xa541e785830119 0x4b42e283311756)) (q (w 0x2b6c53382690682 0x286c52c80a3102e 0x12ec0228391160e 0x234a033c0150042) (w 0x17c12a82b31422 0x754543815f040e 0x17ac017806701e2 0x19e00a82e70042))) (q (q (w 0x2cbc051406b915e 0x234438f851113e6 0x21546d881f70d3a 0x15fc01784bb0d52) (w 0x27cc58d80a280ef 0x7dc1b488d10a22 0x1ac03b82df10aa 0x5401084bb008a)) (q (w 0x32f44bd87a680d7 0x12cc2c185110d12 0x3c400e8ab5096e 0x24a41738a8704d2) (w 0x17142d28b8a80ef 0x255a043c1771b62 0x3043b9891b162e 0xb9c543826901e2)))) (q (q (q (w 0x22604386651252 0x14d408d84690849 0x22bc46889571aee 0x1dc0438089031a) (w 0x24a454384f111a6 0x19c035815101e2 0x15fc01786a9030e 0x19e00a82e70042)) (q (w 0x123a035caf510dd 0x1de6d8886f0fd2 0x22bc043ca2511a1 0x226035807710aa) (w 0xcfc1c482df07bd 0x28c426886d03d6 0x22417b8d3513e6 0x1dc25d804500d6))) (q (q (w 0x86010801500ce 0x19c0108a1f10dd 0x1e9a00ac8c3002a 0x2cd41804021864e) (w 0x7842e1406785fe 0x1de147897c80d7 0x234446786991675 0x2b7446740898bba)) (q (w 0x233c044804c811f 0x23dc3fc84248113 0x27e388856903ce 0x52438288f70849) (w 0x199453d40a183ce 0x2ee4e388568147 0x6f205ec2b90ce9 0x5140bd81071472)))))) (q (q (q (q (q (w 0x1bc0f740bf83ca 0x1be0f286270106 0x3892060c1e50931 0x39a40b540c58c7a) (w 0x370c29b40cb82e2 0x30206dc3970526 0xd2432940c181ca 0x1ed44f88d1a81cb)) (q (w 0x3840798b8481ff 0x1ef40df40f385ce 0x41e2b1813513c6 0xb9c5c786a118b1) (w 0x44606088a48213 0x222208bc699119d 0x234c2ee88d102ae 0x233c01688cb0976))) (q (q (w 0x25d4457412d919a 0x234434c88c314ca 0x2154044812d0d2a 0x134467412d919e) (w 0x29347d1404d825a 0x1a5c457869511a2 0x13446780d50112 0x3561a78a72809b)) (q (w 0x153461c8b7707b1 0x233c051804c825b 0x1a5420888c2826b 0x136c2e5413d8d32) (w 0x2344532860711ae 0x215409e86990d2a 0x4d402688cf0112 0x3204004816c809b)))) (q (q (q (w 0x1ef434c813b00d6 0x134016828109be 0x34444064009919e 0x2caa026c555123a) (w 0x3162035c12505ce 0x74c3164089873e 0x14e44c280a0826b 0xeec47b81b68143)) (q (w 0x34e4365413d8e0a 0x29da0a1c6b113e6 0x2b1c07a41458476 0x3d6086813903c2) (w 0x27ba0a4c5430c71 0x1ef20a7c9490d36 0x15bc09e41338266 0x14641ae8db4827b))) (q (q (w 0x234443788cf0d2e 0x23120abc8c70bba 0x207c0ab416b8012 0x5c635b87cc82af) (w 0x230a0c0c34b0b15 0x240c6c8c50462 0x4342c84197822e 0x68e381832e8337)) (q (w 0x6961d381e50649 0x7e209bcac7026d 0x31741db41b18a0a 0x9120dbc2dd00de) (w 0x49451784e714c2 0x6e62a88cb505ce 0x6de56381b7026d 0x5ac11f89b3118d))))) (q (q (q (q (w 0x68c46941bd832e 0x233c0ab81bd115e 0x232430284ac82af 0x55c08b88cf1186) (w 0x230a0d1c8c7032e 0x45c0d1860d0b82 0x45e463819702ae 0x14542c18cb50489)) (q (w 0x207c08b88cc82af 0x25cc4a58d18822f 0x28c08b41978aa2 0x16dc46440a3919e) (w 0x3c45b889d3060a 0x5ac047823106a2 0x5ae46786970146 0xb9c17f8be51411))) (q (q (w 0x5ae0b588548347 0x6f62c58ae70b11 0x233c08b86071015 0x23c00488c50462) (w 0x8c20dfc8c70146 0x6fc46380a314fa 0x269400488c5011e 0x2608b88cf02d6)) (q (w 0x362a047c4ff1469 0xd8c3bf8259045e 0x2c5c08e87a50e5a 0x1f2051c26912ae) (w 0x256a03ec78d0662 0x13ec75b896d0c1e 0x1f41d180c31756 0x9a417380a3068e)))) (q (q (q (w 0xb9c14c80da822f 0x14146fd87cc81b7 0x2a8c30687910a2a 0x1d9208ec6b10692) (w 0x153449f817516e6 0x1ae465e8395066a 0x3740748a090036 0x31d20b5c2e705fe)) (q (w 0x3704254412d825a 0x8443b985a30d26 0x18ec2a986e082eb 0x70634f887e837f) (w 0x2d420e6c69f11d9 0x7e46a1878d1792 0x3a2449241e385ce 0x12cc25b83c50792))) (q (q (w 0x7a607881c71cca 0x256a05cc0b91279 0x20344b78bd11d6e 0x184c28688870826) (w 0x3a43188dcf0e1e 0x1cc43541ef8d62 0x1c3c0ff407390f2 0x7fe33c88e083eb)) (q (w 0x8064938d3f0609 0x8162e98de90ba9 0x8120ffc69f03fd 0xca469982b70cd6) (w 0x1a7c48942158d1e 0xc72110c4bb14a2 0x121c4064223874e 0x8de3878ce7161a)))))))) (q (q (q (q (q (q (q (w 0x2aec02681230b7d 0x22da026c6b113ee 0x2c44351887718f6 0x8f603682ff0d16) (w 0xdaa11fc95905fd 0x14e42b783bb176e 0x20c32641fd83fa 0x5fc1c388490107)) (q (w 0x79c1648c5d1baa 0x14d404f42418ade 0x244c01788ec813f 0x3742c381748487) (w 0x299c50489f301da 0x92e02082e70d62 0x1f4c6e4841d1785 0xd6c30c8e40849b))) (q (q (w 0x21e408888b8849f 0x3de419c411191d2 0x9462bf88af0e3a 0x95673c8d3903f1) (w 0x3a4c76b86a311e1 0x3a6413381ad11ae 0x31ac1a889f3086a 0xcc418942718d62)) (q (w 0x3174276427b9796 0xa061a4816a84ff 0x22aa141c2e71c99 0x1fb411f4025804a) (w 0xe4440b428586b6 0xd344ee8cee851f 0x296414783da8527 0x33e40c78a691412)))) (q (q (q (w 0x3cd2147c3510722 0x17a45334147828e 0x2a7c3d342999412 0x2034173829904de) (w 0xb0433b8b7713a2 0x1e4430f8c3919b2 0x1e243cb87930fc6 0x1aaa153c78d0eee)) (q (w 0x23fc373866f1a42 0xaae5c888e68553 0x18cc156c89b1bc6 0x203408882a9055f) (w 0x11fc23387a70532 0x1e343bb82a70832 0x1f3c79542a78f26 0x1e142c187e5096e))) (q (q (w 0x2ad400e80ed0efe 0x284c52c8ddf045e 0xe540b5854d171e 0x54c024416b997a) (w 0x9bc2c582a982aa 0x25461c822d080a 0x1df43e185a316ee 0x1dec242847f0e9a)) (q (w 0x8440ba87730ef2 0xbfc37b801b01ba 0x6fc174892705fa 0xabc08840958d72) (w 0x5ac04a83470042 0x49c33b4095854e 0x2a2447f41278c3e 0x106c3eb86930db6))))) (q (q (q (q (w 0x12dc1988a13024e 0xc000801d0582 0x60c10881c50322 0xa643d380e91316) (w 0x1e4c3f187df05ce 0x1e343bb87890f2e 0x400983a4824f 0xc1417f821105d6)) (q (w 0x344481417581d2 0x1adc60141c591e2 0x19c4160847d1336 0x1eb43cb861f0cde) (w 0x1564373422d8f12 0x34447942998732 0x226c0e28de31212 0x106420d829881a3))) (q (q (w 0x49c0688633045a 0x1e4c3c487ff0f5a 0x12846e44127812a 0x1f943fd86930ab2) (w 0x8bc3bf87850f06 0x116c5c78a1314b2 0xba465e839507a6 0x7fc463422d8d72)) (q (w 0x249c14cc5a703ff 0x8b40688633064e 0x2e2204ac095024e 0x1adc2a9867108fe) (w 0x25ec0618bab01b6 0x4c5c341278c7a 0x378c464422d85d6 0xabe44d88cb054f)))) (q (q (q (w 0x1d043ae84851719 0x198c22687d11b8e 0x57c01b8665055e 0x7246518467172a) (w 0xaaa157c6d701d2 0xab457f889b1a7a 0x199409382af0222 0x25431e82870dae)) (q (w 0x3adc216895a824f 0x18f45d580db0ce2 0xaae09784e681b7 0x2bfc44d8d3d0389) (w 0x1b9c06d80d10cbe 0x49c1d189190d6e 0x199404a82870c7a 0xd6453340958dae))) (q (q (w 0xb9c0748ca316d2 0x19c52c80a281a3 0xb9c4c58a671b02 0x71655f8a12824f) (w 0xab67248b770ced 0xabe6e08c130ced 0x161c2dc868d09f9 0x106c1f982af0cd2)) (q (w 0x1b6c66c82c1055a 0x1e4c3e0863b0dbe 0x2df2157c7890f2e 0x4d45bf88ff1872) (w 0x2ac401c815d055e 0x1d9c5b98a0902e6 0x1e443c6807d0f4e 0x3740e283950f26)))))) (q (q (q (q (q (w 0x34409380f101da 0xd1c17f42af85ce 0x30e428342b585d2 0x119c15a87930f22) (w 0x1aaa15ac0e90392 0xab42dc82c1085e 0x1e5c3c9899b1c92 0xe644e842b98f12)) (q (w 0xbfc34782b90593 0xad43c487a70f5a 0x14406786928573 0x1940978485019a) (w 0x36040ac815f006e 0x334032815a85ab 0xb5e34987d5000a 0x19dc2db85ad096e))) (q (q (w 0x74c2c185850582 0x1d043ae879505aa 0x36043e8879f0f46 0x15c444d42d58602) (w 0xb5a16dc15f00be 0x1ec21c83ed0b5e 0x1e6c3cc87470e86 0x74c2c182c10f2e)) (q (w 0x183c33b82b305b6 0x81c4e882d508fe 0xc0403381111e96 0xba435c8d8105fe) (w 0xad404a82af0572 0xf405940678c76 0x1aac0308135086e 0x2ddc15682c103a6)))) (q (q (q (w 0x1e243cb87931336 0x1e2439a87ad0592 0x220c46840618f22 0x19c059c0f100f7) (w 0xba40df82b880cf 0x19c2088c2ff0d16 0x1a4c35582c10b5a 0x30e406385290f36)) (q (w 0x1ae417e86e10a9a 0x3c45bf806105d2 0x8408880dd01da 0xccc47f4021856a) (w 0x11e43b881bf19b2 0xabc03380210aa6 0x365c5584021812a 0x262c53381170242))) (q (q (w 0x18617380e916d2 0x1a4c05585af0871 0x39243e784830cee 0x2d2033c7911336) (w 0x16e4055c6690cd6 0x13f404083f30d1a 0x1b7c36d80670836 0x1d2c3c987c10c76)) (q (w 0x392464840678f22 0x2bc33840819336 0x31c34940af8cde 0x20604086b70dc2) (w 0x1f3c23085310d25 0x16b4040841d08fa 0x19c02380af0c1e 0xfc01c815d03be))))) (q (q (q (q (w 0x282429281731562 0x1fcc3b3876f16e6 0x1e443c6807d0f4e 0x3740e283950f26) (w 0x18409380f101da 0xdc0af403f85ce 0x1860748ca1008f 0x562033cc130601)) (q (w 0x304c17e4047808e 0x2be34789ac8103 0x1bb2063c1ff11a1 0x860108095007e) (w 0x30ea01fc0f1018d 0xe5c1128d810cf6 0x2f2063c2e70186 0x360403240bd890a))) (q (q (w 0xc3c20f868b0e8a 0x1d8c5c641118ee2 0xa2c33a8b770e8a 0x2e540af80610222) (w 0x31c05e81c91946 0xbfa063c63d16fe 0x1f3434587a906c6 0x9643b8830f13a2)) (q (w 0x1b842c285bc8223 0x45e6c0868b0d1e 0x1d040af804700c9 0x2dda032cc3b0b0a) (w 0x1a2c35b82ff0f56 0x19d408b80650dc2 0x96406381110516 0x19631e80bd16fe)))) (q (q (q (w 0xf6021803d0535 0x57401c80350535 0xd6028861d007a 0x370c33a828d0091) (w 0xd40aa81530b0a 0x204c60a87c7080a 0x1f3420f87d10b72 0x274437386eb0d0e)) (q (w 0x18f45bf8771061e 0x60201ac0e901e2 0x101404086dd0552 0x1f1c3e980af06c6) (w 0x1f4437587a9182a 0x3a407887cd083e 0x19d423c8b7b01ba 0xa4414b828b0ce2))) (q (q (w 0x9645bf8065006a 0x12cc14c40358c7a 0xf6228866f0b6e 0x10e3078c450cdd) (w 0x254180803d12b5 0x1b9c06d8043007e 0x1a2c34386890d6e 0x18f401a83a31232)) (q (w 0x732010c0950042 0xbe469805d005e 0x2ad454540358012 0x8401a403d82be) (w 0x121428e4021915e 0x2e3201ac2bf148a 0xfe0ac815f008e 0x1d0c39b80350166))))))) (q (q (q (q (q (q (w 0xd60ea80e704ae 0x10e1c88a8f1435 0x1f32024c2a71135 0x19dc292848309fa) (w 0x1b6c3498067019e 0xbac06680c90dbe 0xfc09782bf1d72 0x18ec39b874307ae)) (q (w 0x232c024804702b2 0x220c2d340518c66 0xf1c5d4830480cb 0xfe435b86e5078a) (w 0x33c1d687cd0912 0x744024806503d2 0x232c319863b00a2 0x19c23e817080a3))) (q (q (w 0x19c433a885f0c1e 0xafc03182eb019a 0x1cdc3a1803f025e 0x1ddc023815f02b2) (w 0x106422883ea807f 0x19e0328c9d0ab2 0x149c75b83c913fd 0x33c1d68c9d0f9a)) (q (w 0xfc046806700ca 0x1fcc3ff804300a2 0x1e4c3c8878d0fbe 0xfe1eb803512aa) (w 0x192028c3910389 0x37402880f1006a 0x234a01ac03f01da 0xaaa01fc0090466)))) (q (q (q (w 0x3e446940518006 0xfc12140658956 0xeaa01ac009006a 0x19d475b830f1c72) (w 0x277c31e89cb0726 0x8401a802f056e 0x34c49840218012 0x7240688061156a)) (q (w 0x5ac045402f9316 0x652017c02f024e 0x30ec0bc851700f2 0x7240c1803d0eca) (w 0x70c1f388b6806b 0xd40518ab5041a 0xe5c11286b7171e 0xbc12c897b0186))) (q (q (w 0xb9c4c58a670d3a 0x22bc3d8889a805f 0x22cc0d9889e806b 0x3c401788d0807b) (w 0x12ac00a803c805f 0x1ec00488cd005e 0xec4463402f8042 0xfe468803d915e)) (q (w 0x114462402f805e 0xbe004802f00c3 0x2344033c69f0029 0x20646280798012) (w 0x231c4378f53013d 0x231446683d711a2 0x8601780210102 0xbe46280450011))))) (q (q (q (q (w 0x20600486a31051 0x22e004869d1051 0x21bc045809f1199 0xec445783d71ea6) (w 0x8403c88d1118e 0x12ec4464021918a 0x299a010c02100f3 0x22e578898b04d2)) (q (w 0x294c44d826116c1 0x8601088cb0116 0x2342039c07310d9 0x2312010c88d0042) (w 0x220a033c00900ce 0xa0a033c0670462 0xb9c62a834d0682 0x98c1c582828117))) (q (q (w 0x22c1e883cd1412 0xb9c62a81d50436 0xec2b58b468117 0x2662046c00901e2) (w 0x3be450a86e70d0e 0x18fc20340958722 0x1a3c051c2051a4a 0xc000812f09ce)) (q (w 0x1dfc3c887c90e6e 0x175a057c9550f12 0x2ce01d8bf11b2e 0x217c34782eb0e6a) (w 0x1e443998773015e 0x2a2c0ad40af92aa 0xbac10480b3170e 0x74417f83050d1e)))) (q (q (q (w 0x2be0578a43069a 0x1dfc3c887c90145 0x1f1c3fb40a38f12 0x174c22a8c4f0ab2) (w 0x1b8c37386870d6e 0x2492059c6410726 0x1fec25984a10ab2 0x2543c8801f0c7e)) (q (w 0xe441498a5b0212 0x7e35080f10166 0x23404acf110145 0x1a8400f80af0b42) (w 0x12ec059888301e2 0x28e0108067007a 0x2342d089550129 0x3c400f80b3015e))) (q (q (w 0x28c1af8883004e 0x84033803d0012 0x7e0108009189a 0xf0444180650011) (w 0x2344033801f007a 0x5408e89ae803f 0x26dc55440218012 0x260401088cd08ea)) (q (w 0x2c340c181d31072 0x39419f81e5002a 0x2e4444d897b14ce 0x1ac44578a2d10de) (w 0x143ea40218012 0x36043498c4700fa 0x2042fb85a90b66 0x39412d88030042)))))) (q (q (q (q (q (w 0xb9c4c58a6712f6 0x542558b911136 0x1ac446288cb115e 0x160048b0d0e1e) (w 0x7d45b980391561 0x299c072870f00fa 0x19603988728043 0x92a002c005003d)) (q (w 0x1c7c1f2833f177a 0x15fc35f86a90cca 0x32033c0090dae 0x10940378573017e) (w 0x23340348475136e 0xe416e815d00ce 0x4d41c48ab11072 0x7940198a590242))) (q (q (w 0x22bc00a886f00fa 0x10451688c51196 0x24358897b0502 0x3b407880d9003e) (w 0x30444d4005800a 0x19401cc8c5115e 0x7c516800500cb 0x19e38784e0800b)) (q (w 0x1f445de8cbf1ca9 0x6fc02684cd101a 0x3b435887e713ee 0x6a42a8891d00ce) (w 0x10546b385c6809b 0x6c402a40698aa2 0x19c02680691406 0x6a46ac891d0fce)))) (q (q (q (w 0x1ac4002808f0aa2 0x1600f8267003e 0x78a026c00900c2 0x387c53a815d0b06) (w 0x37455882911bbe 0x28d4706812501da 0x5bc469405585ce 0x3052034c8cb115e)) (q (w 0x1a2037c445026a 0x7c002804d00aa 0x1ce02e88e280ab 0xe2c06e80a91c1d) (w 0x3a141a88a35156a 0x36aa03ec1d50c02 0x193c2ff86810876 0x1a8c25c8a4d059e))) (q (q (w 0x1afc46584ef11a6 0x39e406c85010c16 0x1f4362870f03f2 0x18041c4828b0566) (w 0xd440ea8e8517b6 0x68403980550782 0x1aa4002804d0976 0x16004801f0afe)) (q (w 0x13600485f10259 0x24745c780931425 0x2334158838912f2 0x12ac533833f009a) (w 0xa0c12d87930f22 0x2314457801510de 0xb9c38c86b1145a 0x18400482810082))))) (q (q (q (q (w 0xe4437404d8012 0x140268a2d0073 0x99c030404d803e 0x136004801f009a) (w 0x107c072850513e5 0x19c0768c150e5e 0x32d448e87e70372 0x395c0d4855104ce)) (q (w 0x24ca02ac6b10ed6 0x153c2c185150c8a 0x139c53087b303c6 0x2ac4113822905ce) (w 0x1ba03ec055024a 0x74c0d2852f0236 0x26140e588390afa 0x21bc44d8137036e))) (q (q (w 0x1aa427788af11a6 0x1cc25d8a2d0afe 0x1f400481a100aa 0x1be00f8005009a) (w 0x1312046c51512bd 0x23e530858302ae 0x24e2a789650b19 0xc0425e868f1a49)) (q (w 0x1f6424580130b1a 0x1e7c3c384451cee 0x57c28a8505011a 0x25604981590246) (w 0x4c0fd8a6f0601 0x62c54540a380c6 0x594051c0a31cee 0x162c2c7854b097a)))) (q (q (q (w 0x1c3c02a8093012a 0x56408f812302be 0x132443740958012 0x8fc19f80af915e) (w 0x233451680b3963a 0xc0205ec5050a2a 0x1634348847b1476 0x28a05fc54f122a)) (q (w 0x2f42c5858f0a96 0x15404a85ef11a6 0x48c08f80bf00fa 0x256004815f02b2) (w 0x28e46680b311a5 0x1ce4051820d0929 0x2ce2828515011a 0x1dfc2e986430f11))) (q (q (w 0xffc48a8e8f0d1a 0x160c6578cb50166 0x1c3c03e8055145a 0x234a03ec285012a) (w 0x316c1864095815e 0x2ce19f8094815f 0x154516807d1586 0x2454051407d919a)) (q (w 0x2b0c34885150a0a 0x17bc04a833f05fe 0x154516828500fa 0x4d203ec8cd0012) (w 0x28e0768c151cee 0x30fc051808d1c0d 0x1a34514815c8147 0x91460a8ec11cee))))))))) (q (q (q (q (q (q (q (q (w 0x3b428a8505011a 0x1b4205ec09301ba 0x152c5ec842d0166 0x28c05e858b0b1e) (w 0x233402a8a2d0126 0x29c108409380fa 0x39dc65886911276 0x234122877b1d82)) (q (w 0x9b40fd40bf8a2a 0x2fc2c78e7b0da2 0x28c04a833f0122 0x3b44668055145a) (w 0x24c2f7807d01ba 0x2cc37b40918012 0x32bc3488689014e 0x17bc048854f122a))) (q (q (w 0x2402a8a2d0126 0x100c37b4091919a 0x24ec36682f91962 0x912049c095067e) (w 0x24c0b289a30c2e 0x7e406e80ed119a 0x151469b40958012 0x168405780948147)) (q (w 0x23c05180930bde 0x3b4048815314c2 0x2402a8a2d00fa 0x13400f806f119a) (w 0x17bc165406f800a 0x22c0ea80a9017a 0x1b1438781f90012 0x2f6c300808b0516)))) (q (q (q (w 0x1bc1a881d51d0a 0x7c002804d00aa 0x13668a81ee800b 0x1ac4010c97b0041) (w 0x8b46fe4055850a 0xde01b8d1504ea 0xa143588ab50041 0x5640af803700ca)) (q (w 0x860048061003e 0x23cc4748e9111b5 0x113433180491136 0x25bc033895b050e) (w 0x199c309850d12f2 0x34540268e4113e6 0x1b5c3f4835d1bae 0x19940048061050a))) (q (q (w 0x25c0558a18806f 0x372420e84f512de 0x1a4c0ef8a130fa6 0x1d3c3b78781045e) (w 0x400980170fc6 0x1e443c6825b0006 0x25ec02a8d810f26 0xa1435882e71316)) (q (w 0x10fc00640498e1e 0x231446588af19a2 0xe24159886f0d52 0x324c50986730a92) (w 0x8bc06286c70886 0x12dc2598df90f02 0xcfc3c6800f0002 0x25ec02a801d0092))))) (q (q (q (q (w 0xa1435886bf14ce 0x199400480610e1e 0x7c01b8065006e 0x5d2007c021000a) (w 0x203c40a87590ef6 0xd4465401d8c36 0x233468a8035918a 0x117422f896e806f)) (q (w 0x37c6fc8443016a 0x1a4c0ef82c3049a 0x20843f1876f0f2a 0x96c0018013002e) (w 0x1e4c3c8878d0e66 0x262c4bd80551b02 0xa1435882e714ce 0xdc00480610e1e))) (q (q (w 0x8400788cd006a 0x230a001c005003e 0x944461400f935e 0x2ef200bc8c50027) (w 0x3de426b85391af2 0x230c43788c7001e 0x2403088c5115e 0x233400b88c6801f)) (q (w 0x1400f800f002f 0xc06c80f101d2 0x176420a84068007 0x427387c90622) (w 0xb9c38c84651652 0x1d8c0288210801f 0x1f143e583010eea 0xec75584070d1e)))) (q (q (q (w 0x3c11b8067082a 0x23743068ce7050a 0x18400485f10c6a 0x17bc3b0400f8012) (w 0x39042868521003a 0xa141ae8cdf13e6 0x231a00ec0090e1e 0x1c741f240138026)) (q (w 0xe2446388af05be 0x146c0c188870386 0x37c3c6833f0a12 0xa1417387191252) (w 0x231400e80130e1e 0x7401c800f119a 0x3e0048061001e 0xe41738df3114d))) (q (q (w 0x3b4358863513ee 0x1400780dd01d2 0x18400b8003003e 0xc00780f101d2) (w 0xe002801f0012 0x22bc52982231135 0x4e51a800f9196 0x231c4578a991135)) (q (w 0x1b7c0408448802f 0x2470688c313c2 0x4c07680f1001e 0x1de2007c01f0006) (w 0x1b2c10886131b22 0x1a244fb806b1412 0x1c340f18d4509ea 0x49455882911bbe)))))) (q (q (q (q (q (w 0x3c03482e71c1a 0x37407480ed01e2 0x7c00280030026 0x22bc179886e801f) (w 0x233400980e9118e 0x3e0018005001e 0x1041ca84e70111 0x383409285cf1be6)) (q (w 0x612009c6b105ce 0x3aac25e868f09ce 0x1ddc60a8793046e 0x18343e8841f0b7e) (w 0x27dc46e8e8d15c6 0x339c5eb863518ea 0x2416686b10be2 0x185c5fe401d8026))) (q (q (w 0x4c00b40219362 0x1ac5334013803a 0x106412a4017850a 0x1eb43f9839b0a46) (w 0x5c0788ddd182a 0x8a411381e304de 0x173c68a84e71562 0x5e1738e0d024a)) (q (w 0xd8438b8d9b0981 0x373c348850d0a42 0x76469889b04ea 0x234c44d8ef310dd) (w 0x5c463801d115e 0x7c001800f0026 0x18343184003800a 0x12fc0918408801f)))) (q (q (q (w 0x10742aa84a51576 0x3c444b82008027 0x1f243f880130a46 0x1b044fb8c7b0c26) (w 0xd944f98bbd1c82 0x2e200bc3510d62 0x31746ea8241033e 0x79c563853903fa)) (q (w 0x21bc44d8839130a 0xf0435f88cb11a6 0x9c03983511b1e 0x3a411e401d8012) (w 0x9c039801d030e 0x5c46380090782 0x242f88ae4802f 0xa1410a82fe803b))) (q (q (w 0x17c41a889d312aa 0x20c48b40358012 0x31746ea817f05ea 0x15bc4c28ac70a72) (w 0x234c437889b1072 0x231c07480d90d7e 0x87c00e8073006a 0x246c783c1002e)) (q (w 0x1a246a2401786a2 0xb9c08a8ddf13ee 0x18dc027401d871e 0xa0c15e866d04de) (w 0x37400e85f10b9e 0xe3c55884e7125e 0x4945988a690716 0xb9c7048a3f1c1a))))) (q (q (q (q (w 0x5e0048351002e 0x514464821d0c99 0x20e4130824f04fe 0x6b4563822b1d26) (w 0x21bc44d88c31d32 0x33ec00b88cb119a 0xd444f98e41086a 0x148a00ec009004e)) (q (w 0x1e4c3e587f30026 0x9c00e8955050a 0x27cc720843506ca 0x9c2009c00906a2) (w 0x3b1c557401d81e2 0xa1417f8dd30d22 0x1ac474c838d003a 0x27cc720843506ca))) (q (q (w 0xf5c009401d86a2 0x2332009c017003a 0x7646588d30ada 0xc00b8013118e) (w 0x3a4a009c01f000a 0x2aec48e81530c02 0x3a40a181ad0aaa 0x27cc7208435059a)) (q (w 0xd6004802706a2 0x266c2aa8caf100d 0xa141828b2d041a 0x10d4166872b12aa) (w 0xde1a889f31c82 0x5c01b8035118d 0x21bc2b780a0806b 0x1cc07488d3119a)))) (q (q (q (w 0x226a01bc009004e 0x234c466886f027a 0x231c01b8a6907ae 0x1400b8013006a) (w 0x1af2009c01f0006 0x2f3c672853305c6 0x21bc461856909ae 0x4c06c88c51196)) (q (w 0x58200bc0e901e2 0x14e42cc8721091a 0x15a426b86ad03ce 0x1b5c462886f1186) (w 0x7c35f80090d52 0x171407480030782 0x18400980f1002e 0x1446380130012))) (q (q (w 0x16dc1b28200802f 0xa144e98b71060a 0x226a01ac351112e 0x23144618e9114ce) (w 0x5c009803506a2 0x14463801f0006 0x2154004801300c2 0x9f406c89d28007)) (q (w 0x22002c3510c1a 0x25c400140139052 0x7e38e852c802f 0xc0a880f319ad) (w 0xd61c88a5905ce 0x5e46380171189 0x3e45b800f10d9 0x3a6444f838916c9))))))) (q (q (q (q (q (q (w 0xde4748003162a 0x226a01cc1070005 0xee46380031952 0x2e0a024cca91155) (w 0xc25d803b0b56 0x2342026c009002e 0x126a027c69f162a 0x138c45782030e3a)) (q (w 0x7c00140518006 0x231c0278050803f 0x9c46188cd009a 0x1360048017118e) (w 0xd447208ca9144d 0x1243328003118e 0x12600188c70d3e 0x272c23b854919e5))) (q (q (w 0x240c6608a1b1b86 0x1241c88b151056 0x1b5c35483c10e42 0x138c004869f0cca) (w 0x1260018017118e 0x53a027cca90005 0x226410180518bbe 0x13e00184e3009e)) (q (w 0x4346bc4055918e 0x22fc00786610a72 0x138c3328c7f116e 0x14400181ed0012) (w 0x231c271869f03da 0x12402a80490006 0x231c01388c3009a 0x74007c009002e)))) (q (q (q (w 0x209c002401d918e 0x2425d80251146 0x32a403940058cca 0x960048003004e) (w 0x138c1a886611191 0x231c004802700e6 0x299a024c003002e 0xc06c810d0ffa)) (q (w 0x4c02488d0809b 0x138c00e8025000a 0x9c00780730d3e 0x2400b8003118e) (w 0x9c039804f000b 0x5c463800f0012 0x15b400f88c08027 0x76004802700e6))) (q (q (w 0x220200fcdb10011 0x884330835d0336 0x7c27189051222 0x231c004802700e6) (w 0x195c45d40258006 0x4341fd81aa8093 0x1b40c985391ae6 0x22fc330833f06ba)) (q (w 0x195c00184e3116e 0x7400f80250092 0x1cc34f80050026 0x5c4638027001e) (w 0xa002c6a30012 0x4e4a4800f9c32 0x231c01380051185 0x164658009002e))))) (q (q (q (q (w 0x5b2009c5df0025 0x226c00ec1410a76 0x231426c84f913e2 0x27c400e401f8006) (w 0x220200ec4d91646 0x25a418d87fd0c92 0xc34f813901ea 0x1714002889b0476)) (q (w 0x126014889a804b 0x171400280250aa2 0x54406b401f803e 0x2344012c0050006) (w 0x7c25585c50d3e 0xbfa027c00900c2 0xc0a882fd07b6 0x20f4086814880a3))) (q (q (w 0x134202ac0030382 0x154476406589b2 0x1b9c0eb854900ca 0xa1c1448295079e) (w 0x296402883410086 0x46c06a829313ea 0x17140028003127e 0x7c1c882e70956)) (q (w 0xe442e28e99009e 0x2342021c01f009e 0x13c021869f19aa 0x7e00f85c5000a) (w 0xa72021c5f30cc1 0x142027c7530f02 0x224a028c2e70252 0xbf400d800302a2)))) (q (q (q (w 0x7e202ac2e705fe 0x154701839b0a2a 0x14449f8ab10522 0xbfc00d804f0f5e) (w 0xb9c001815105fa 0x22ba027c00504ee 0x5ec0254065803e 0xebc0b384310f7a)) (q (w 0xa1c469886f021a 0x46c094800f04f6 0x9dc17381eb1642 0xd241ad833f000a) (w 0x12ac00f802f009e 0xc03289db0b8a 0x2b344b48898805f 0xc00f802f1182))) (q (q (w 0x13c5a6889a809f 0x1c7a017c003005e 0xcfc1ef83e305be 0x247402a81eb0712) (w 0x1b5c2bf86a904ee 0x13e00180090aa2 0x7c25588af11a2 0x1a7c2e28005005e)) (q (w 0x1c2a034c89b00cf 0xb7c0348d130266 0x21aa034c0650006 0x1a438f8029065e) (w 0x1a7c36b857f0d52 0x1401785510012 0x34d403280670b8a 0x23442e28005005e)))))) (q (q (q (q (q (w 0x25244e040678d3e 0xc08680710f7a 0x1a407e825280d3 0x19416f85ff0006) (w 0x1ae26c80fe80d3 0x7ac034806d90e6 0x1a6001806500ce 0x1b201cc1f70071)) (q (w 0x1aa4034871f065e 0x1714002857f0012 0x1afc033802f0dae 0x144f5800300ca) (w 0xbe01786b10b8a 0xbc00f869f117d 0x1ac03388c4805f 0xbe001802f00cb))) (q (q (w 0x76459801d1131 0x72034cb4d113d 0x7c033802f00ca 0x4ac469401d8006) (w 0x22ca00fc00900ba 0x7c477802f806e 0x742e2800500ba 0x5400e818d0012)) (q (w 0x2400e85c5000a 0x2d145558880803f 0x17447188ef1bc2 0x2435484e90006) (w 0x742e280050afe 0x32f45568a16806f 0x142a88d59009e 0x1ac44bd80410d7e)))) (q (q (q (w 0x158c15085908083 0x1afc0f580410f42 0x13a4001801f05ce 0x142bf80090d52) (w 0x21c01b801d0b8a 0x19600f80030cca 0x1714002802b009d 0x7c004801d00ba)) (q (w 0xcbc3d0402b8d7e 0x1aa435f871f0056 0x15fc00f82e700ba 0x2400e85c5000a) (w 0x740c68065006e 0x742e28005002a 0x174469401f8012 0x227201bc0090057))) (q (q (w 0xa444c8065960e 0x142a8801d003e 0xbc00e80370b8a 0x6342e2801d006e) (w 0x74015402f803a 0x7c024402b8012 0x1714002802b0aa2 0x2d143db891e8057)) (q (w 0x1a201bcaa10aa2 0x7c001802f0056 0x1714002801d002a 0x9445c401d8012) (w 0x23418a401f803a 0x153c2a587930f9a 0x82c02a838b13aa 0x3154181845906a2))))) (q (q (q (q (w 0x9dc173800302a2 0x2344255801f115e 0x3843aa401f8d3e 0x2334021866d1bee) (w 0x165c2cc84770e0a 0xb9c00484ab02a2 0x7b4534835109c6 0x1e42012c56f0006)) (q (w 0x28c5f6886f1692 0x2c0c01285010a72 0x29a400d82e718aa 0x31bc2cc401b9c12) (w 0x6c0bb8705132e 0x22bc46981ed0ade 0xc2718005003a 0x231c34f88d10012))) (q (q (w 0x744654005803e 0x97c0be804a8037 0x46c16382d302ce 0xcfc59083df0862) (w 0x2f2200fc1f70782 0x129c14884c3062e 0x1440d1893f1562 0x5441d7819b003e)) (q (w 0x4341e082e70956 0x21bc40d81771606 0x2400e800311a6 0x19b200dc01b04ee) (w 0xd6c02a8a090b02 0x5dc466801b1a86 0x9dc469886f1036 0xb9c255801d0006)))) (q (q (q (w 0x1434f88d10012 0x80c27180128037 0x1400d8013918e 0x1600480610006) (w 0x226c00dc0f510dd 0x14457800300b2 0x231a00fc0050076 0x7c46840259952)) (q (w 0x1444d401f8d3e 0x2d2c09c8002800b 0x1600f800511a6 0x144578cd51135) (w 0x15540c88df4803f 0x24741e684350aae 0xe441a88e4113e6 0x7c44d88af0956))) (q (q (w 0x7e34f88d1000a 0x4c015c04f1135 0x7c34f80050956 0x4e34f88d10006) (w 0xc45780590035 0x6e0018013004a 0x8e455989f11701 0x3d45aa81eb10de)) (q (w 0x231c2a880030272 0x4c002801b0206 0x231434f88d10006 0x22bc66a8064800b) (w 0x63c1a880508027 0x2e0c457802719f2 0x2144698013118e 0x4e004801d000a)))))))) (q (q (q (q (q (w 0x226c33280530081 0xac24f800702ee 0x1afc00e80090aa2 0x7e07b88c68037) (w 0x234c0c680130036 0x2400e8005010a 0x229458a88b88027 0x962e88e2c8037)) (q (w 0x74002808511a5 0xdc461402b8012 0xac009830b000a 0x23140028009003e) (w 0x4e0048045000b 0x78408681691069 0x395c43580b70276 0x1ac4147801b00b2))) (q (q (w 0x22bc001815109b2 0x1425d8013003a 0x21fc0f08c788037 0xd400184d9009a) (w 0x1467c811b0976 0x22bc34f8013003a 0x5a009c89b0036 0x4e00980050976)) (q (w 0x4c00480150009 0x4e00284bb002e 0x4c002806b0029 0xa00bc0090006) (w 0x1ef200dc0050072 0x15a44a7846d15be 0x23e44e78d1b0276 0xc0f58005003a)))) (q (q (q (w 0xc4b083c1007a 0x46200fc0050976 0x253c236802315be 0x346c07f813b0ad2) (w 0x1400e8875139e 0x6e00d800303d6 0x6c66f80d90195 0x6e00181eb000a)) (q (w 0x7c00d84dd118d 0x4c00b80050006 0x6d431540139136 0x5426c800f00b6) (w 0x4c0a08009003a 0x1592004c0050006 0xc0098141003a 0x24463400f800a))) (q (q (w 0x240078e2e8013 0x22007c0030026 0x3c002800309ba 0x267a002cad10007) (w 0xc5f440098006 0x13ac08d86b2801f 0x4e46586350722 0x115a00ac003192d)) (q (w 0x353a00bc125032e 0x73c082401b8712 0x25e200ec8cd10de 0x234439185111086) (w 0x2fb4209401f8afe 0x8e2888a1912f2 0xb12015c0051185 0x77411780630c6a))))) (q (q (w 0x35fc3c0872f0f36 0x362c6078c3b1872 0x2e841968cbd07a6 0xc13285110a1e) (w 0x2ddc3cd82c4805f 0x10a405688011b52 0xbc2c5858f0aa6 0x287c5d582650242)) (w 0x2e5c16c83cd171e 0xbe0ea83911422 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,213),(3,66527433515093),(4,249),(5,100609676443681),(7,229),(8,19647332212725034982252566),(9,569517707998206087406201348151),(10,16175079617),(11,38388006963239394103189529),(13,860256252666814489),(14,72541304997927395445448759),(15,345768760504175042658707137448604290687038),(16,4612235514763444789325),(17,314474553079750606292028760126),(18,38387195238944507204976695),(19,123703179010133),(20,1040432127760121943),(21,84),(22,2040039),(23,4685909890619687755801),(24,1153027619761135761),(31,8322285632),(35,17593863929863),(43,21104030014089462360109902238228889646),(44,68725986828317),(46,17114497145),(58,72543961761470703555387444),(59,33854018585804027250221100),(60,1015895),(61,1015892),(63,12819292332),(77,2089298657723290842374773225496597),(78,539804727765020336780639010951),(79,9335137992517053243549),(82,12953264180),(88,5476443726140886613743508215889926),(91,4686035998007196393489),(93,9298113859840010592280),(113,423386199433338905),(117,562996687027806233),(125,68913457641441880074362935),(128,84122639949876),(133,86321931657268),(135,103364361756724),(137,117108257234996),(149,7084121750183130882103),(152,314474552415622775944287592494),(159,118209782341785),(163,968380035039068307),(177,118210252169369),(196,38388006895679900590964765),(204,314474552304838721562902642716),(206,4612194982366663966756),(211,68727664771117),(215,572010484829167648),(217,106115153993840),(221,14429986870),(222,831929559901816493596499083329),(236,1026875694917255192),(237,508942495712141344),(249,16711688304),(265,11611185204),(267,9150598488138068787264),(268,11074052148),(280,8322211925),(282,116558702321757),(302,106115556941876),(309,10847144912743133528070),(313,9187050574587093590103),(316,4685981957011966451797),(335,628940642424331268322118254734),(337,563003834994483255),(338,436900846740611104),(349,277325772619590373231521382449),(358,572025879065714767),(360,4685941425715099918383),(370,4686036006805437218917),(376,33539064520726),(388,103365100077108),(407,17181450397),(408,3763397025106856566790),(438,103915527053364),(439,139100905914420),(442,2535581006341135234067634657280044),(443,33854018585813373099032620),(444,314474553042879642188718202902),(445,21103705443539299784353635982117109780),(449,139100905775156),(485,563017027993190445),(490,314474553005990655443782287404),(496,35738289020960),(503,468429891147636781),(508,29017724939481407440912404),(512,76170591596807562296205337),(519,9150233644883486449689),(527,224306412503116),(532,27808430162463454560198676),(533,170161290143531123540902925155333061099524),(549,4686036001857030864941),(614,314474552378742799696000426028),(635,1139500876215558196),(641,70126220505421030774784055),(661,7822284264151601283133),(666,139102919516317),(670,5903647236803349594244),(762,139646366089276),(766,1139528367697559616),(776,95118292983860),(785,4685981937217938071569),(850,118208037281844),(861,968358592548855860),(865,7896161326732369788982),(876,38388006963242141405921340),(895,4686036000755103006775),(896,572002786771132454),(901,1085494516071661704),(917,572025879065534511),(918,216055242866692),(919,218254266122244),(921,213858904293420),(922,222652312633348),(925,468429892288651341),(927,1842040971433844782),(932,563017030140862524),(935,3318031),(943,436900846606229533),(948,3350811),(960,3252519),(965,14646976032994075500562),(966,217707194990636),(968,222105241501740),(1006,3318097),(1011,563017030140936269),(1013,86321663098932),(1024,1842018978516606982),(1043,8855464076159304409142),(1044,125352446664809),(1063,563003285440184340),(1091,38388006891177951707627582),(1134,4686036006805437251688),(1159,4686022496006420889647),(1166,69827377741886),(1168,67626139820100),(1169,68726255427661),(1170,69825297276990),(1193,139104327958615),(1197,3542202753600629358668),(1207,69827377872990),(1208,15101255833),(1212,69827377872958),(1214,33854018585804027250196524),(1215,572025878461554743),(1219,689132662241525788),(1222,2576175541549400078894363406999606),(1223,85772108210197),(1224,15503728823),(1229,3320765255823988736044),(1240,68727664648261),(1241,4686036006804967399511),(1242,572019281996005438),(1248,86321730322579),(1256,69825498669118),(1259,66497856775238581174181940),(1263,4685981960860726730799),(1273,69827377725500),(1274,571992890495352870),(1282,571990141984759834),(1285,1135023664799686749),(1286,2576118579078961000193125115068422),(1288,571992890495336480),(1292,69827377856604),(1295,436895896790343705),(1299,8855464076159572877366),(1304,563017031214440493),(1315,633901471333153050184327233708),(1317,1298227737636726419469286296985607),(1318,131956697178221),(1337,4685909879624235933725),(1345,8486515701484524347494),(1355,869298094457880736),(1361,572025879736918108),(1363,563003286044188704),(1372,118761685434463),(1373,69825095983126),(1386,118757994471572),(1405,37782363340203724858834988),(1449,38385719337267581029810204),(1465,1787959290313760772),(1468,1270064574820999191),(1479,34088551653395),(1480,14429986999),(1481,1117010918040862774),(1486,38387195193890916597440534),(1493,69822679752751),(1497,14905478154053029724189),(1502,572025879736918076),(1504,19345063877848428137775132),(1536,468429892825489444),(1544,572025876515348512),(1552,572024229395554366),(1565,1783495277937418316),(1569,486445941138726917),(1571,68726725288027),(1582,9799082121),(1587,454914145603756037),(1592,563003286043729945),(1593,8486529200182671515712),(1594,572025879736934494),(1603,19647295278696244109811718),(1615,2072628),(1626,51682885181459),(1640,127008492937351),(1642,4686035998007800373303),(1646,869298093988085920),(1649,292768064666312729),(1653,14429904959),(1659,571992890495352854),(1686,136905372737751),(1702,14429905031),(1703,562985691710201881),(1744,563017029335531597),(1752,131956697145449),(1765,563017029805154349),(1766,572017629976780822),(1768,382851053470777349),(1769,38386900045993434027507756),(1770,123709689569425),(1771,4686036011203685031965),(1789,4686022496006420889679),(1821,68726725238869),(1824,69827377856572),(1825,4686036006804967137335),(1847,563017030879060045),(1848,68726725271643),(1859,1459212463857246217),(1865,1819524072808636460),(1897,68725584339004),(1899,563017030409134125),(1916,572024230267854903),(1960,1783494178157273166),(1996,88520953921552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2711946 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xc2201ac0030c21 0xc08040378006 0xee001820e8073 0xe0a01ec003193d) (w 0xc4c340418006 0x116001836c8087 0x1a92024c00306dd 0xc3c5404b8006)) (q (w 0x13e00186ba809b 0x13da028c0031781 0xc5a940538006 0x16e001819880ab) (w 0x622030c00300e9 0xc08540658006 0x1a6001811280cf 0x1faa035c00304b9))) (q (q (w 0xc4eb406d8006 0x1c60018a4a80df 0x862039c0030149 0xc00540758006) (w 0x1f600182128017 0x762040c003021d 0xd541bb40038006 0x1b6448e8979068a)) (q (w 0x1adc27986e48107 0x21e38084b2810b 0x3742044cab91249 0x1fd43ff872d1002) (w 0x174c22a895b0ab2 0x48434386890d6e 0x37343718b8f136a 0x26414f408b8c6a)))) (q (q (q (w 0x1da45bc8cf6811b 0x107c1768345140a 0x24467408f9336 0x52c046809c8123) (w 0x14fc6ea806f001a 0x12c62e85350082 0x215a020c1f10ad2 0x14f2037c8b100e6)) (q (w 0x12c03381e100ea 0x2322029c13b00a6 0x18c0af408d801e 0x2dcc3ca8c87058a) (w 0x443c687330242 0xf345d582650686 0x32008c3911422 0x1cec15d40638102))) (q (q (w 0x1d7c2c783cf0aa6 0x8d40e78a730686 0xe444e884ab10de 0x24e4688053011a) (w 0x1f41238249148d 0x3647cc803702ce 0xdec19f8633016e 0x27cc4bc87231842)) (q (w 0x144402c8dcb0d92 0x1b5c04986bf0d62 0x3c015813b0722 0x16644d8855119a) (w 0x59a049c05310dd 0xdc33f81c3048e 0xcfc319858f01b2 0x11dc610860b06f6))))) (q (q (q (q (w 0x372c36489f312f2 0x1c8c00f86b10a22 0xe4401586d711a2 0x1b8c1f68920803f) (w 0xd0c2a980770576 0x17bc1e7858f06a6 0x144c0e78a730ebe 0x17ac00f8093011a)) (q (w 0x1641c8813b13a2 0x3c02c8db10056 0x7e463889b10aa 0x8c46880530039) (w 0x7c1c889d10cca 0x231c44d88550056 0x231c017889a803b 0x21a00ec02b003a))) (q (q (w 0xd0c39a833107e2 0x22bc00e88ce803f 0x30ec038872e803b 0x27cc49181a700aa) (w 0x8e6338a1f0d62 0x69c0118055171d 0x8e50f86b113e6 0x19c4e0804500c5)) (q (w 0x353442a8141027e 0xcec03e825e805f 0x3401c804f006e 0x282c2fa40398102) (w 0xe419f804911a2 0xbc42a8163027e 0xbe25586d71a9a 0xc7c006803500fd)))) (q (q (q (w 0xe66a6814d0096 0x162c2c785530851 0xcfc01b8a0b01b2 0x1fc1e6807d007a) (w 0x53401c831f0712 0x2c01584ab005e 0x231445788c7003a 0x1ac0f28cdc803b)) (q (w 0x3403a8036805f 0x1260398854808b 0x32022c06d0089 0x353403e8075028e) (w 0x14e024801c809f 0x8c0d380551239 0x8e35885110e92 0x1560078a1f10ed))) (q (q (w 0x52c044884f11a1 0xe2401b800d01b2 0xbc1ef807d006a 0x12c197871f05be) (w 0x13c436b806b03ca 0x8a006c4ab00e6 0x342008055143e 0x14c01e830b0782)) (q (w 0x740dd801d0056 0x3600488c5118e 0x7600780fb116d 0x12ec2fe83910049) (w 0x234434f800d0aa2 0x9666a800c8047 0xe5422583d500b5 0x2474032896f05a2)))))) (q (q (q (q (q (w 0x342a888bd18e6 0x9400785a10b8a 0x8e006801d0046 0x236c1c885ff0a05) (w 0x1a7c00684bb0bfa 0x3411888d10046 0x8e00688d112a6 0x8e011812b0019)) (q (w 0x6f2012c0790019 0x1f9c74983d50fba 0x25bc1c6863f0896 0x15442f785a1123a) (w 0x236a017c08d0d62 0x2c0148551054a 0xbc002889b0aa2 0x6bc46f4029915e))) (q (q (w 0x22f4454800b000a 0x8c00680250052 0xa601e88d08047 0xa92011c0090045) (w 0x6cc44d402f8392 0xbe017887c806b 0x1ac0f282df152d 0x243445488df005e)) (q (w 0x940248017006a 0x8c0068551000a 0x263200bc02303e6 0x17cc6fd8bbd188e) (w 0x8e30686b10aa2 0x72017ccd51161 0x2a9a00ec02f04f2 0x237c454802f8016)))) (q (q (q (w 0xbc4514035917a 0x742a888b711b2 0x8c01a402f801e 0x94002801d005e) (w 0x7600b800d0aa2 0x5c00682730051 0x2ec551401d803a 0x1afc03983c10006)) (q (w 0x38c46c4003801e 0x9e4461402f801e 0x1a017c551005e 0x240446c88a300c2) (w 0xc42074007801e 0x237c454887d154e 0xbc003802318e2 0x19942a886d70e3e))) (q (q (w 0x1401280030d7e 0xe0068017003a 0x1e00789b311f9 0x154413c8c7511b5) (w 0x94001802d000e 0x231c0068017000a 0x1e0e380108007 0x54c3488da107f1)) (q (w 0xa541e789f50632 0xe44001857f1756 0x1ac477c897f08b6 0x462f78020801b) (w 0x5e42a89710005 0x231200ec53f013d 0x744374017802e 0x5c001800711a2))))) (q (q (q (q (w 0xa8c04d842a800f 0x128404285a101de 0x248c047808307f2 0xc2bf8d4f001a) (w 0xf2c4bc891d08b6 0x5c0468b8f0d62 0x25f200ec02b0722 0x221c20e8ed3068a)) (q (w 0x25e4491800d0796 0x23400b80030afe 0x17bc01586b10722 0x1e0468007003a) (w 0xe418f801b10e1 0x3644d8005029a 0x3ac44d803910dd 0x5c0038029001a))) (q (q (w 0x362bf803e800f 0x560018015115d 0x1c2a003c8c5000e 0x5741e7805f0566) (w 0xe24190811b0016 0x233200dc23b063a 0xc69688cf000e 0x7630b8e6e800f)) (q (w 0x1e46680071189 0x7b4271806915a9 0x215400180271186 0xde2010c8cf000e) (w 0x1c0928391173a 0x9644d8023811a 0xae001802700f5 0x134349402d800e)))) (q (q (q (w 0x374c3c684a5196a 0x4439582cd1336 0x1ac476b80230b42 0x232c04680071822) (w 0xb4012800b0036 0x244678021002a 0x135c0094007919a 0x232a008c0070006)) (q (w 0x15fc00888c30116 0x5c00383910006 0x76c1f0801e8023 0x71c6718bb3008e) (w 0x20e4020886f131e 0x5441e080030dae 0x230c00386230722 0x234400885c5000a))) (q (q (w 0x2342f98391171e 0x233c44d8007002e 0x15645268e708023 0x18ec37f873f0ffe) (w 0x390c48e89790c7a 0x1994001857f0722 0x4e0078011000e 0xd5400283751139)) (q (w 0x39046fd863d068a 0x228c4138a2711ba 0x3c35880070cca 0x4646780110026) (w 0x2364075803910ed 0x14aa009c00f000a 0x37ec4ef8afb0072 0x4c3068bbd1546))))))) (q (q (q (q (q (w 0x144148c111462 0x2c00b80070782 0x3c01486b10022 0xd5c01c887c8027) (w 0x4c0058ceb079a 0x231400480110052 0x36001800d0023 0xea009c011115d)) (q (w 0x23200ac7330ee6 0x1c31a85f105ca 0x12c0224017801a 0x15a4668801b80d6) (w 0x14438401f8006 0x1c4658dd7003e 0x3400b8013011a 0x2dcc019826a803f))) (q (q (w 0x21bc34783f10036 0x13343c0844b07de 0x38ec28f8f5112b6 0xc2bf801f003a) (w 0x1243588dfb1432 0x1c2f9860d1c82 0x3400b8013011a 0x22da009c0911136)) (q (w 0x3c00980111722 0xdc036886e802f 0xcfc6a688af009e 0x375c003860d1c82) (w 0x1c0068011002e 0x245c9400d8026 0x34008830b115e 0xac006c8c50026)))) (q (q (q (w 0x1a3c0008a0c8023 0x26c460085b9002a 0xd141aa863d1ba6 0x28647208979123a) (w 0x1ac4006860d0be6 0xe4400880071c86 0x4e44d800f1192 0xc013800511b1)) (q (w 0x215a007c00f001a 0x5e01b80050086 0x3a1c00080190161 0xf0c33b848907e6) (w 0x1f043ef874f123a 0x300439f87910262 0xc013857f033a 0x1ac44878355068a))) (q (q (w 0x17cc00680110c1a 0x310c00a4001800e 0xdc00b80d902be 0xd544878001040e) (w 0x37ec19f8357068a 0x18342f98a191c82 0xc0138007001e 0x2c00886b1001a)) (q (w 0x1403740018026 0x2e0068003004e 0x15c02889b107dd 0xc013857f1bae) (w 0x1834358890f1bf6 0x1c2f9800d0022 0x40928abb05e2 0x44003860d1c82))))) (q (q (w 0x143614013801a 0x2342f9800b0026 0x400684bb000e 0x85c4c88a828017) (w 0x17cc46e8635000a 0x12ec003800f0c1a 0x4400680030d52 0x234c048800b0002)) (w 0x4002805c8003 0x9119e 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2711946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,Z820,Z1784,(R u84 Z2682 84)⟩,⟨⟨(R Z272 u5 5),Z3960,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1111 85),Z2026,Z2908⟩,⟨⟨Z488,Z4145,Z488,Z488⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3296⟩,⟨Z650,Z1544,Z2437,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z934 u81 81),(R u101 Z1889 101),Z2790⟩,⟨⟨(R u79 Z335 79),Z4056,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1158 85),(R u57 Z2070 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z520,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2349,Z3312⟩,⟨Z718,(R u79 Z1582 79),(R u57 Z2490 57),Z3560⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3910,(R u1 Z101 1),(R u1 Z101 1)⟩,Z982,(R u101 Z1935 101),Z2824⟩,⟨⟨Z406,Z4078,Z406,Z406⟩,(R Z1203 u20 20),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3166⟩,⟨Z548,Z1501,Z2373,Z3353⟩,⟨(R u79 Z775 79),Z1606,(R (R Z2567 u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨Z146,Z3936,Z146,Z146⟩,Z1076,(R Z1983 u167 167),(R Z2855 u117 117)⟩,⟨⟨Z465,Z4122,Z465,Z465⟩,(R u84 Z1227 84),Z2261,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z600,Z1521,Z2411,Z3428⟩,⟨(R u79 Z804 79),(R Z1654 u92 92),(R (R Z2641 u113 113) u123 123),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,Z900,(R (R Z1788 u33 33) u36 36),(R Z2694 u100 100)⟩,⟨⟨Z288,Z4039,Z288,Z288⟩,(R u21 Z1130 21),(R Z2033 u36 36),(R u57 Z2924 57)⟩,⟨⟨Z496,Z4152,Z496,Z496⟩,(R (R Z1335 u89 89) u92 92),Z2335,Z3300⟩,⟨Z674,Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3870,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,(R u37 Z1906 37),Z2795⟩,⟨⟨(R Z349 u69 69),Z4062,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),(R Z2086 u33 33),Z3052⟩,⟨Z532,(R u21 Z1452 21),Z2354,Z3317⟩,⟨Z722,Z1586,Z2545,Z3603⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3916,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u84 Z1031 84),(R u101 Z1940 101),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z417 1),(R (R Z4106 u36 36) u100 100),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u84 Z1214 84),Z2203,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z555 79),Z1507,Z2382,Z3375⟩,⟨Z790,Z1620,Z2604,Z3649⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3944,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u21 Z1081 21),(R u101 Z1995 101),Z2862⟩,⟨⟨Z471,Z4126,Z471,Z471⟩,(R u57 Z1242 57),(R Z2270 u100 100),Z3245⟩,⟨Z613,Z1529,(R u79 Z2415 79),Z3449⟩,⟨(R u79 Z808 79),(R Z1658 u92 92),(R (R Z2646 u113 113) u123 123),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z906 u17 17) u20 20),Z1811,Z2766⟩,⟨⟨Z293,Z4043,Z293,Z293⟩,(R u21 Z1140 21),Z2047,(R u57 Z2928 57)⟩,⟨⟨Z500,Z4164,Z500,Z500⟩,Z1358,Z2341,Z3304⟩,⟨Z687,Z1560,Z2467,Z3524⟩⟩,⟨⟨⟨Z87,Z3896,Z87,Z87⟩,(R (R Z960 u17 17) u20 20),(R u37 Z1911 37),(R Z2804 u117 117)⟩,⟨⟨(R Z374 u136 136),Z4068,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1180,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R u79 Z539 79),(R u21 Z1461 21),Z2359,Z3322⟩,⟨(R u79 Z756 79),(R u79 Z1591 79),Z2553,Z3610⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3924,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u84 Z1039 84) u92 92),(R u37 Z1960 37),Z2838⟩,⟨⟨(R u65 Z434 65),(R (R Z4112 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,(R (R Z2219 u105 105) u123 123),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z565,Z1513,Z2388,Z3412⟩,⟨Z794,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2613,Z3665⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3950,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u21 Z1085 21),(R u101 Z1999 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z475,Z4133,Z475,Z475⟩,(R u57 Z1254 57),(R Z2275 u100 100),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z617 u92 92),Z1536,Z2420,Z3475⟩,⟨(R u79 Z812 79),Z1732,Z2652,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z923 84),(R u37 Z1873 37),Z2771⟩,⟨⟨(R u79 Z331 79),Z4050,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1144 21),Z2057,(R u122 (R u121 Z2975 121) 122)⟩,⟨Z510,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2345,Z3308⟩,⟨Z702,(R Z1574 u15 15),Z2484,Z3548⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3906 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u84 Z970 84),(R Z1931 u166 166),Z2813⟩,⟨⟨Z401,Z4072,Z401,Z401⟩,Z1192,(R Z2165 u105 105),(R u57 Z3118 57)⟩,⟨(R u79 Z544 79),(R u85 Z1481 85),Z2368,Z3327⟩,⟨(R u79 Z771 79),Z1597,(R (R Z2562 u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3930,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1050 21),(R u37 Z1971 37),Z2849⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,Z1222,Z2253,Z3225⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1517,(R Z2404 u15 15),Z3422⟩,⟨(R Z798 u15 15),Z1647,(R (R Z2619 u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨Z262,Z3954,Z262,Z262⟩,(R u85 Z1105 85),Z2019,Z2888⟩,⟨⟨Z479,Z4139,Z479,Z479⟩,Z1296,(R u37 Z2287 37),Z3292⟩,⟨(R (R Z644 u5 5) u15 15),Z1540,(R u79 Z2426 79),Z3495⟩,⟨Z816,(R (R Z1760 u97 97) u100 100),Z2675,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,Z822,Z1785,(R u84 Z2686 84)⟩,⟨⟨Z284,Z4034,Z284,Z284⟩,(R u85 Z1112 85),Z2027,Z2910⟩,⟨⟨Z489,Z4146,Z489,Z489⟩,(R (R Z1313 u58 58) u154 154),Z2330,Z3297⟩,⟨(R u79 Z656 79),Z1545,Z2439,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,(R u101 Z1895 101),Z2792⟩,⟨⟨Z336,Z4057,Z336,Z336⟩,(R u85 Z1159 85),(R u57 Z2074 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z521,(R (R Z1393 u89 89) u123 123),Z2351,Z3313⟩,⟨Z719,Z1583,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3561⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3911,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u84 Z1021 84),(R u101 Z1936 101),Z2825⟩,⟨⟨(R u1 Z408 1),(R (R Z4103 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1204 u20 20),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3167⟩,⟨(R u79 Z550 79),Z1503,Z2374,Z3357⟩,⟨Z777,Z1608,(R Z2590 u113 113),Z3642⟩⟩,⟨⟨⟨Z152,Z3937,Z152,Z152⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R Z2856 u117 117)⟩,⟨⟨Z466,Z4123,Z466,Z466⟩,Z1228,Z2262,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z606,Z1524,(R u79 Z2412 79),Z3430⟩,⟨(R u79 Z805 79),(R Z1655 u92 92),(R (R Z2642 u113 113) u123 123),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,Z1808,Z2753⟩,⟨⟨Z289,Z4040,Z289,Z289⟩,(R u21 Z1131 21),(R Z2034 u36 36),(R u57 Z2925 57)⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,Z1341,Z2336,Z3301⟩,⟨Z681,Z1554,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3871,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z957 u17 17) u20 20),(R u37 Z1907 37),Z2799⟩,⟨⟨Z367,Z4063,Z367,Z367⟩,(R u85 Z1169 85),Z2117,(R u122 Z3090 122)⟩,⟨(R Z533 u15 15),(R u21 Z1455 21),Z2355,Z3318⟩,⟨Z723,(R u79 Z1587 79),Z2547,Z3604⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3917,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u84 Z1036 84) u92 92),(R u101 Z1941 101),(R Z2830 u53 53)⟩,⟨⟨(R u1 Z420 1),(R (R Z4107 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u84 Z1215 84),Z2214,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z556 79),Z1510,Z2383,Z3378⟩,⟨Z791,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2606,Z3651⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3945,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u21 Z1082 21),(R u101 Z1996 101),Z2863⟩,⟨⟨Z472,Z4129,Z472,Z472⟩,(R u57 Z1245 57),(R Z2271 u100 100),Z3246⟩,⟨(R Z614 u92 92),Z1530,Z2416,Z3470⟩,⟨(R u79 Z809 79),Z1712,Z2647,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z920 84),(R (R Z1812 u97 97) u100 100),Z2767⟩,⟨⟨(R Z296 u69 69),Z4046,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1141 21),Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z501,Z4167,Z501,Z501⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2342,Z3305⟩,⟨(R Z692 u142 142),Z1562,Z2478,Z3525⟩⟩,⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R u84 Z967 84),(R u37 Z1912 37),Z2806⟩,⟨⟨(R Z375 u136 136),Z4069,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1182,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z541,(R u21 Z1462 21),Z2362,Z3323⟩,⟨(R u79 Z757 79),Z1592,Z2554,Z3611⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3925,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u84 Z1040 84) u92 92),(R u37 Z1961 37),Z2839⟩,⟨⟨(R u65 Z437 65),(R (R Z4113 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u84 Z1219 84),(R (R Z2220 u105 105) u123 123),(R u122 Z3196 122)⟩,⟨Z566,Z1514,Z2390,Z3415⟩,⟨Z795,Z1634,(R (R Z2615 u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3951,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1102 u150 150),(R u101 Z2000 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z476,Z4134,Z476,Z476⟩,(R Z1256 u17 17),(R u37 Z2278 37),(R Z3261 u125 125)⟩,⟨(R (R Z639 u5 5) u15 15),Z1537,(R u79 Z2421 79),Z3488⟩,⟨(R u79 Z813 79),(R (R Z1734 u33 33) u36 36),Z2658,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3822,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z924 84),(R u37 Z1875 37),(R Z2776 u53 53)⟩,⟨⟨Z332,(R (R Z4053 u36 36) u100 100),Z332,Z332⟩,(R Z1154 u151 151),(R Z2058 u100 100),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z512,(R (R Z1388 u89 89) u92 92),Z2346,Z3309⟩,⟨Z703,(R Z1577 u15 15),Z2485,Z3550⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3907,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u84 Z971 84),(R u101 Z1932 101),Z2814⟩,⟨⟨Z403,Z4075,Z403,Z403⟩,Z1196,Z2170,(R u57 Z3124 57)⟩,⟨(R u79 Z545 79),(R u85 Z1487 85),Z2369,Z3328⟩,⟨(R u79 Z772 79),(R u79 Z1598 79),(R (R Z2563 u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3931,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1972 37),Z2850⟩,⟨⟨Z460,Z4117,Z460,Z460⟩,Z1223,Z2255,Z3226⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1518,(R Z2406 u15 15),Z3424⟩,⟨(R Z799 u15 15),Z1648,Z2626,Z3690⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3957,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1106 85),Z2020,Z2894⟩,⟨⟨Z480,Z4140,Z480,Z480⟩,Z1305,(R u37 Z2290 37),Z3293⟩,⟨(R u79 Z645 79),Z1541,(R u79 Z2427 79),Z3496⟩,⟨Z817,(R (R Z1761 u97 97) u100 100),(R u84 Z2677 84),Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,Z823,(R (R Z1786 u33 33) u36 36),(R u84 Z2688 84)⟩,⟨⟨Z285,Z4035,Z285,Z285⟩,Z1128,Z2031,Z2911⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2332,Z3298⟩,⟨(R Z669 u69 69),Z1546,Z2444,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,Z953,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2793⟩,⟨⟨(R u79 Z344 79),Z4058,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1166 85),(R u57 Z2076 57),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z522,Z1447,Z2352,Z3315⟩,⟨Z720,Z1584,Z2541,Z3598⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3914,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u84 Z1025 84),(R u101 Z1938 101),Z2826⟩,⟨⟨(R u1 Z414 1),(R (R Z4104 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1205 u20 20),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3168⟩,⟨(R u79 Z551 79),Z1504,Z2375,Z3359⟩,⟨Z788,Z1609,Z2594,Z3644⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3938,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u21 Z1078 21),(R u101 Z1987 101),Z2859⟩,⟨⟨Z469,Z4124,Z469,Z469⟩,Z1232,Z2265,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z609,Z1525,Z2413,Z3445⟩,⟨(R u79 Z806 79),Z1656,(R Z2643 u113 113),Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3795,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z903,Z1809,Z2764⟩,⟨⟨Z290,Z4041,Z290,Z290⟩,(R u21 Z1132 21),Z2045,(R u57 Z2926 57)⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,Z1352,Z2339,Z3302⟩,⟨Z683,Z1557,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3872,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z958 u17 17) u20 20),(R u37 Z1908 37),(R Z2802 u117 117)⟩,⟨⟨Z372,Z4064,Z372,Z372⟩,(R u85 Z1170 85),Z2135,Z3095⟩,⟨(R Z534 u15 15),(R u21 Z1456 21),Z2356,Z3319⟩,⟨(R u79 Z751 79),Z1588,Z2548,Z3608⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3918,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u84 Z1037 84) u92 92),Z1958,(R Z2832 u53 53)⟩,⟨⟨(R u1 Z421 1),(R (R Z4110 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1216,(R (R Z2217 u105 105) u123 123),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z557 79),Z1511,Z2385,Z3382⟩,⟨Z792,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2607,Z3661⟩⟩,⟨⟨⟨Z178,Z3946,Z178,Z178⟩,(R u21 Z1083 21),(R u101 Z1997 101),Z2875⟩,⟨⟨Z473,Z4131,Z473,Z473⟩,(R u57 Z1248 57),(R Z2273 u100 100),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z615 u92 92),Z1532,(R u79 Z2417 79),Z3471⟩,⟨(R u79 Z810 79),Z1729,Z2648,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z921 84),(R (R Z1813 u97 97) u100 100),Z2768⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4048,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u21 Z1142 21),Z2052,(R u122 (R u121 Z2973 121) 122)⟩,⟨Z502,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2343,Z3306⟩,⟨(R Z693 u142 142),Z1566,Z2482,Z3545⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3902,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u84 Z968 84),(R u37 Z1913 37),Z2811⟩,⟨⟨(R Z376 u136 136),Z4070,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1190,(R (R Z2142 u58 58) u170 170),(R u57 Z3112 57)⟩,⟨Z542,(R Z1470 u157 157),Z2365,Z3325⟩,⟨(R u79 Z760 79),(R u79 Z1595 79),Z2557,Z3612⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3928 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u84 Z1041 84) u92 92),(R u37 Z1969 37),Z2840⟩,⟨⟨(R u65 Z443 65),Z4114,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u84 Z1220 84),(R (R Z2222 u105 105) u123 123),(R Z3208 u125 125)⟩,⟨Z576,Z1515,Z2394,Z3418⟩,⟨Z796,Z1635,(R (R Z2616 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3952,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1103 85),Z2009,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z477,Z4137,Z477,Z477⟩,Z1288,(R u37 Z2281 37),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z640 u5 5) u15 15),Z1538,(R u79 Z2424 79),Z3489⟩,⟨Z814,(R (R Z1735 u33 33) u36 36),(R Z2669 u20 20),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z925 84),(R u37 Z1879 37),(R Z2777 u53 53)⟩,⟨⟨Z333,Z4054,Z333,Z333⟩,(R u85 Z1156 85),(R Z2060 u100 100),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z515,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2347,Z3310⟩,⟨Z705,(R Z1579 u15 15),Z2486,Z3555⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3908,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u84 Z972 84),(R u101 Z1933 101),Z2815⟩,⟨⟨Z404,Z4076,Z404,Z404⟩,Z1197,Z2188,(R Z3129 u53 53)⟩,⟨Z546,(R (R Z1496 u89 89) u125 125),Z2370,Z3351⟩,⟨(R u79 Z773 79),(R u79 Z1599 79),(R (R Z2565 u58 58) u178 178),Z3637⟩⟩,⟨⟨⟨Z139,Z3932,Z139,Z139⟩,(R u85 Z1060 85),(R u37 Z1973 37),Z2852⟩,⟨⟨Z462,Z4120,Z462,Z462⟩,(R u84 Z1225 84),Z2256,Z3227⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1519,(R Z2408 u15 15),Z3425⟩,⟨(R Z800 u15 15),Z1652,Z2630,Z3694⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3958,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1107 85),Z2021,Z2906⟩,⟨⟨Z481,Z4141,Z481,Z481⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3294⟩,⟨(R u79 Z647 79),Z1542,(R u79 Z2428 79),Z3498⟩,⟨Z818,Z1765,Z2678,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3773,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z883,(R (R Z1787 u33 33) u36 36),(R u84 Z2691 84)⟩,⟨⟨Z287,(R (R Z4038 u36 36) u100 100),Z287,Z287⟩,Z1129,(R Z2032 u36 36),(R u57 Z2923 57)⟩,⟨⟨Z492,Z4150,Z492,Z492⟩,Z1331,Z2333,Z3299⟩,⟨Z671,Z1548,Z2450,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,Z1905,Z2794⟩,⟨⟨(R u79 Z346 79),Z4061,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z528,(R u21 Z1449 21),Z2353,Z3316⟩,⟨Z721,(R u79 Z1585 79),Z2544,Z3602⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3915,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u84 Z1027 84),(R u101 Z1939 101),(R Z2827 u53 53)⟩,⟨⟨(R u1 Z415 1),(R (R Z4105 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u84 Z1213 84),Z2201,Z3178⟩,⟨Z554,Z1506,Z2380,Z3373⟩,⟨Z789,Z1614,Z2600,Z3645⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3939,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R u21 Z1080 21),(R u101 Z1988 101),Z2860⟩,⟨⟨Z470,Z4125,Z470,Z470⟩,(R u57 Z1239 57),Z2268,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z612 u92 92),Z1527,Z2414,Z3447⟩,⟨(R u79 Z807 79),(R Z1657 u92 92),(R (R Z2644 u113 113) u123 123),Z3704⟩⟩⟩,⟨⟨⟨⟨Z35,Z3810,Z35,Z35⟩,(R (R Z904 u17 17) u20 20),Z1810,Z2765⟩,⟨⟨Z291,Z4042,Z291,Z291⟩,(R u21 Z1133 21),Z2046,(R u57 Z2927 57)⟩,⟨⟨Z499,Z4163,Z499,Z499⟩,Z1353,Z2340,Z3303⟩,⟨Z684,Z1558,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3895,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z959 u17 17) u20 20),(R u37 Z1910 37),(R Z2803 u117 117)⟩,⟨⟨Z373,(R (R Z4067 u36 36) u100 100),Z373,Z373⟩,(R u85 Z1171 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3103 u92 92) u123 123)⟩,⟨(R Z538 u15 15),(R u21 Z1458 21),Z2358,Z3321⟩,⟨(R u79 Z754 79),(R u79 Z1589 79),Z2551,Z3609⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u84 Z1038 84),(R u37 Z1959 37),Z2837⟩,⟨⟨(R Z429 u137 137),(R (R Z4111 u36 36) u100 100),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1217,(R Z2218 u105 105),(R (R Z3183 u58 58) u190 190)⟩,⟨Z558,Z1512,Z2387,Z3388⟩,⟨Z793,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2610,Z3663⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z3949 u36 36) u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u21 Z1084 21),(R u101 Z1998 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z474,Z4132,Z474,Z474⟩,(R u57 Z1251 57),(R Z2274 u100 100),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z616 u92 92),Z1533,(R u79 Z2418 79),Z3473⟩,⟨(R u79 Z811 79),Z1730,Z2649,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3820,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z922 84),(R (R Z1814 u97 97) u100 100),Z2770⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4049,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1143 21),Z2053,(R u122 (R u121 Z2974 121) 122)⟩,⟨Z503,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2344,Z3307⟩,⟨(R Z697 u142 142),Z1571,Z2483,Z3546⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3903,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u84 Z969 84),(R u37 Z1914 37),Z2812⟩,⟨⟨Z400,Z4071,Z400,Z400⟩,Z1191,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u79 Z543 79),(R u85 Z1475 85),Z2366,Z3326⟩,⟨(R u79 Z761 79),(R u79 Z1596 79),Z2560,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3929,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1044 21),(R u37 Z1970 37),Z2841⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4115,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u84 Z1221 84),Z2250,Z3211⟩,⟨(R (R Z587 u44 44) u140 140),Z1516,Z2399,Z3420⟩,⟨Z797,Z1636,(R (R Z2618 u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨Z247,Z3953,Z247,Z247⟩,(R u85 Z1104 85),Z2011,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z478,Z4138,Z478,Z478⟩,Z1294,(R u37 Z2284 37),Z3291⟩,⟨(R (R Z642 u5 5) u15 15),Z1539,Z2425,Z3491⟩,⟨Z815,Z1756,(R (R Z2670 u20 20) u36 36),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2778 u53 53)⟩,⟨⟨(R u79 Z334 79),Z4055,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1157 85),(R u57 Z2067 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z516,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2348,Z3311⟩,⟨Z714,Z1580,Z2487,Z3557⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3909,(R u1 Z100 1),(R u1 Z100 1)⟩,Z980,(R u101 Z1934 101),Z2823⟩,⟨⟨Z405,Z4077,Z405,Z405⟩,Z1202,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158⟩,⟨Z547,Z1500,Z2371,Z3352⟩,⟨(R u79 Z774 79),Z1601,(R (R Z2566 u58 58) u178 178),Z3639⟩⟩,⟨⟨⟨Z141,Z3933,Z141,Z141⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1974 37),(R Z2854 u117 117)⟩,⟨⟨Z463,Z4121,Z463,Z463⟩,(R u84 Z1226 84),Z2259,Z3231⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1520,Z2409,Z3427⟩,⟨(R Z801 u15 15),(R Z1653 u92 92),Z2639,Z3696⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3959,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1110 85),Z2025,Z2907⟩,⟨⟨Z486,Z4144,Z486,Z486⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3295⟩,⟨(R u79 Z648 79),Z1543,Z2435,Z3500⟩,⟨Z819,Z1782,(R u84 Z2680 84),Z3757⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
