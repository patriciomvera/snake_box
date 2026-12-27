import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2728675 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318524493969) (lf 7584161893) (lf 1835104)) (node (lf 7674638256168252850316) (lf 4094124085) (lf 1024101) (lf 7674638256168252850316)) (node (lf 10268893321) (lf 15906513101) (lf 3457321) (lf 10268893321)) (node (lf 100616656707719) (lf 9224371956933029675162) (lf 3473785) (lf 100616656707719))) (node (node (lf 13221601413) (lf 1387141674136010772) (lf 136905372803241) (lf 13221601413)) (node (lf 29139004497941) (lf 851282596235411612) (lf 139105067180253) (lf 29139004497941)) (node (lf 10551960982613777399830) (lf 13893165199) (lf 3375425) (lf 10551960982613777399830)) (node (lf 6789194545579406164104) (lf 9298167940976811278492) (lf 131951596797976) (lf 6789194545579406164104))) (node (node (lf 13355901063) (lf 1396149973036613654) (lf 1135037413527748780) (lf 13355901063)) (node (lf 1237015) (lf 6778626117) (lf 141304157634784) (lf 1237015)) (node (lf 88521223381137) (lf 1761491) (lf 3244363) (lf 88521223381137)) (node (lf 12684992677) (lf 9445746397716005126304) (lf 98967321215016) (lf 12684992677))) (node (node (lf 92919001391241) (lf 136901614297241) (lf 9445818464107210014928) (lf 92919001391241)) (node (lf 100615582834823) (lf 7047094343) (lf 3457297) (lf 100615582834823)) (node (lf 810742502202318980) (lf 188022797295638) (lf 3359079) (lf 810742502202318980)) (node (lf 11745419407) (lf 1612345848116068390) (lf 125356540198966) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 132503030833321) (lf 66528037642281) (lf 1867876)) (node (lf 1812111379) (lf 4094074909) (lf 25233924200) (lf 1812111379)) (node (lf 120407060603027) (lf 15906480269) (lf 3260715) (lf 120407060603027)) (node (lf 127005875298439) (lf 68725987057741) (lf 3219847) (lf 127005875298439))) (node (node (lf 2617319431) (lf 103916265447589) (lf 62129722466349) (lf 2617319431)) (node (lf 99516071190675) (lf 4228341791) (lf 141304224653501) (lf 99516071190675)) (node (lf 105014032031895) (lf 6510223439) (lf 3506497) (lf 105014032031895)) (node (lf 8560118009301034123400) (lf 53332690001951) (lf 92369446043676) (lf 8560118009301034123400))) (node (node (lf 1677795335) (lf 101717107859607) (lf 132507192058063) (lf 1677795335)) (node (lf 17044108140551) (lf 15369543813) (lf 3187075) (lf 17044108140551)) (node (lf 1351717) (lf 14430134419) (lf 3359063) (lf 1351717)) (node (lf 15906349229) (lf 59930162274341) (lf 126455112319016) (lf 15906349229))) (node (node (lf 112710479126669) (lf 833265998702641304) (lf 9445818464106941382832) (lf 112710479126669)) (node (lf 100615985488007) (lf 1477237857080344584) (lf 3424537) (lf 100615985488007)) (node (lf 1026919682631049348) (lf 999917328870719638) (lf 3309933) (lf 1026919682631049348)) (node (lf 16040452239) (lf 127008828350631) (lf 138550679928886) (lf 16040452239)))) (node (node (node (lf 2483200005) (lf 12282405043) (lf 136904835916005) (lf 138554572243056)) (node (lf 12013723795) (lf 8389107741) (lf 16712016057) (lf 12013723795)) (node (lf 51131384569877) (lf 6375989319) (lf 3391797) (lf 51131384569877)) (node (lf 1384489) (lf 16980353243) (lf 92368640737296) (lf 1384489))) (node (node (lf 4764917767) (lf 846777897163571348) (lf 132507057823917) (lf 4764917767)) (node (lf 99516339658901) (lf 11732412989545260630046) (lf 1153060609606779068) (lf 99516339658901)) (node (lf 8191210140627843104910) (lf 7583965261) (lf 3293509) (lf 8191210140627843104910)) (node (lf 1433773) (lf 1843297) (lf 1277980) (lf 1433773))) (node (node (lf 1677860873) (lf 828762948696850582) (lf 131957436039342) (lf 1677860873)) (node (lf 47832447000599) (lf 6912925767) (lf 3293443) (lf 47832447000599)) (node (lf 99517413531813) (lf 1810629) (lf 3277149) (lf 99517413531813)) (node (lf 4228259887) (lf 1062977070778040516) (lf 1376296) (lf 4228259887))) (node (node (lf 113810124972175) (lf 4228341787) (lf 2056371) (lf 113810124972175)) (node (lf 7895918115861830975622) (lf 1695949) (lf 3522845) (lf 7895918115861830975622)) (node (lf 56628540203047) (lf 2040033) (lf 3441009) (lf 56628540203047)) (node (lf 7583703087) (lf 1044962122311188646) (lf 131955757547606) (lf 7583703087)))) (node (node (node (lf 10000343173) (lf 12282388627) (lf 136904835915945) (lf 10000343173)) (node (lf 1220629) (lf 103915996946589) (lf 16846119099) (lf 1220629)) (node (lf 8117288054694580748428) (lf 14966989007) (lf 3506487) (lf 8117288054694580748428)) (node (lf 10920940892388331913224) (lf 123709890863261) (lf 98966247473176) (lf 10920940892388331913224))) (node (node (lf 13355786375) (lf 1499191) (lf 139104127590573) (lf 13355786375)) (node (lf 99516339626117) (lf 21475344444) (lf 141304224751841) (lf 99516339626117)) (node (lf 88521357631633) (lf 7583965201) (lf 3457353) (lf 88521357631633)) (node (lf 3288703013) (lf 193520556802128) (lf 131951999451166) (lf 3288703013))) (node (node (lf 92918464454791) (lf 101717107974297) (lf 13577312605488510795824) (lf 92918464454791)) (node (lf 47832446984199) (lf 127008023109831) (lf 3514795) (lf 47832446984199)) (node (lf 125906229469349) (lf 120960373522580) (lf 3473761) (lf 125906229469349)) (node (lf 12819243183) (lf 1062977070777794724) (lf 131953475846196) (lf 12819243183))) (node (node (lf 97317584773257) (lf 16845889723) (lf 137454121795762) (lf 97317584773257)) (node (lf 153933305790484) (lf 1679437) (lf 3227943) (lf 153933305790484)) (node (lf 10847144912193109417990) (lf 6376104027) (lf 3252619) (lf 10847144912193109417990)) (node (lf 3288670225) (lf 7047274597) (lf 126458870415456) (lf 3288670225))))) (node (node (node (node (lf 141838207991812) (lf 132503030849705) (lf 62129454227497) (lf 131956697071716)) (node (lf 7674638256168252850312) (lf 4094124061) (lf 1024053) (lf 7674638256168252850312)) (node (lf 87421711769747) (lf 15906480325) (lf 3506473) (lf 87421711769747)) (node (lf 127005875314855) (lf 1810525) (lf 3506553) (lf 127005875314855))) (node (node (lf 11074183301) (lf 103916265447603) (lf 1080992019110461608) (lf 11074183301)) (node (lf 29138736029701) (lf 1135011022429847708) (lf 139105067180221) (lf 29138736029701)) (node (lf 10551960982613777367054) (lf 16040845519) (lf 3408193) (lf 10551960982613777367054)) (node (lf 8560118009301034123428) (lf 1826911) (lf 136349643374616) (lf 8560118009301034123428))) (node (node (lf 13356032135) (lf 101717107957927) (lf 1957999) (lf 13356032135)) (node (lf 17044108140563) (lf 6778560517) (lf 141304157569248) (lf 17044108140563)) (node (lf 123705863938193) (lf 1794259) (lf 3260747) (lf 123705863938193)) (node (lf 11611185293) (lf 15504023779) (lf 117659019165736) (lf 11611185293))) (node (node (lf 684626317392527492) (lf 101716973658265) (lf 9445818464107210014896) (lf 684626317392527492)) (node (lf 100615985488019) (lf 7047094281) (lf 3178773) (lf 100615985488019)) (node (lf 1026919682631073957) (lf 188022327394326) (lf 3457383) (lf 1026919682631073957)) (node (lf 16040452263) (lf 128108608643271) (lf 126456051843126) (lf 16040452263)))) (node (node (node (lf 9798992004) (lf 132503030800529) (lf 7584161833) (lf 131956831289446)) (node (lf 1812127763) (lf 8389107765) (lf 17249018089) (lf 1812127763)) (node (lf 981886983952629915) (lf 1695823) (lf 3309867) (lf 981886983952629915)) (node (lf 819750800968704134) (lf 53332555702301) (lf 3416479) (lf 819750800968704134))) (node (node (lf 4764803079) (lf 101716973625493) (lf 13429788191944442740780) (lf 4764803079)) (node (lf 99516339626131) (lf 4228309039) (lf 141304224522429) (lf 99516339626131)) (node (lf 122606218076311) (lf 7583965263) (lf 3522881) (lf 122606218076311)) (node (lf 8560118009301034107016) (lf 52232909938719) (lf 100066027552796) (lf 8560118009301034107016))) (node (node (lf 22541666164741) (lf 105015642742935) (lf 132507192058031) (lf 22541666164741)) (node (lf 47830836387863) (lf 125358017388676) (lf 3195139) (lf 47830836387863)) (node (lf 29139809902597) (lf 1810643) (lf 3473751) (lf 29139809902597)) (node (lf 15906218125) (lf 125909316706469) (lf 131952670539816) (lf 15906218125))) (node (node (lf 918828892453707908) (lf 1116994424628641944) (lf 9445818463007429755056) (lf 918828892453707908)) (node (lf 118208171532423) (lf 1477237857751449608) (lf 3473689) (lf 118208171532423)) (node (lf 1368103) (lf 1843415) (lf 3162479) (lf 1368103)) (node (lf 8781505959783715618958) (lf 131407143297191) (lf 1490998) (lf 8781505959783715618958)))) (node (node (node (lf 4630683653) (lf 12550840499) (lf 128108608659625) (lf 1966192)) (node (lf 14161207443) (lf 103916399665309) (lf 140754200363192) (lf 14161207443)) (node (lf 51131384569869) (lf 7449862223) (lf 3506485) (lf 51131384569869)) (node (lf 57727649128487) (lf 15101305037) (lf 131951059927056) (lf 57727649128487))) (node (node (lf 4765048839) (lf 828761849185206420) (lf 139104396091597) (lf 4765048839)) (node (lf 10537345173) (lf 105015911309471) (lf 1139548160517701820) (lf 10537345173)) (node (lf 8191210140627843072142) (lf 62128917192781) (lf 3342661) (lf 8191210140627843072142)) (node (lf 1532077) (lf 53332690051153) (lf 98966650126366) (lf 1532077))) (node (node (lf 2751602697) (lf 855785096552431766) (lf 131407076245678) (lf 2751602697)) (node (lf 47830836371475) (lf 5839052807) (lf 3326211) (lf 47830836371475)) (node (lf 95119098552453) (lf 1810581) (lf 3318163) (lf 95119098552453)) (node (lf 7449468967) (lf 1062977070778040484) (lf 100067638165556) (lf 7449468967))) (node (node (lf 927837191354310790) (lf 12819341499) (lf 1859795) (lf 927837191354310790)) (node (lf 1253401) (lf 1794253) (lf 3522847) (lf 1253401)) (node (lf 56628540137479) (lf 1843353) (lf 3457393) (lf 56628540137479)) (node (lf 3288703017) (lf 1071984270166769830) (lf 136353804124246) (lf 3288703017)))) (node (node (node (lf 11074084997) (lf 837769598330101906) (lf 136905372803301) (lf 11074084997)) (node (lf 15944596496403) (lf 139100905971885) (lf 138555311210682) (lf 15944596496403)) (node (lf 8117414157133615939732) (lf 16040730831) (lf 3522871) (lf 8117414157133615939732)) (node (lf 101716705222823) (lf 16980353229) (lf 100065759117336) (lf 101716705222823))) (node (node (lf 11208351879) (lf 34638307581975) (lf 130307497500845) (lf 11208351879)) (node (lf 10537312389) (lf 21475344432) (lf 141304224686305) (lf 10537312389)) (node (lf 123705863954589) (lf 132506252353743) (lf 3490121) (lf 123705863954589)) (node (lf 11879686309) (lf 15101305041) (lf 136350046027806) (lf 11879686309))) (node (node (lf 92919001325703) (lf 136901614297269) (lf 13577312605488242360368) (lf 92919001325703)) (node (lf 87421443301523) (lf 127008023044231) (lf 3547567) (lf 87421443301523)) (node (lf 125905424130181) (lf 1761367) (lf 3490145) (lf 125905424130181)) (node (lf 11879702671) (lf 1892455) (lf 1474612) (lf 11879702671))) (node (node (lf 6493974569610265067656) (lf 12550824091) (lf 1024121) (lf 6493974569610265067656)) (node (lf 153933305790472) (lf 5436448837) (lf 3309863) (lf 153933305790472)) (node (lf 100617059377319) (lf 16846135515) (lf 3375481) (lf 100617059377319)) (node (lf 7583703081) (lf 7584161895) (lf 131956428636256) (lf 7583703081))))) (node (node (node (node (lf 1106053) (lf 132503030849681) (lf 7047258153) (lf 136354743648356)) (node (lf 7674638256168252833928) (lf 8389107771) (lf 827445) (lf 7674638256168252833928)) (node (lf 102815008792731) (lf 13758931085) (lf 3522857) (lf 102815008792731)) (node (lf 127004935774343) (lf 68725987057755) (lf 3539321) (lf 127004935774343))) (node (node (lf 13221798021) (lf 103915996995749) (lf 1117024664621465768) (lf 13221798021)) (node (lf 10182728842672787832836) (lf 1564735) (lf 139105067049149) (lf 10182728842672787832836)) (node (lf 105014166282391) (lf 16040714383) (lf 3440961) (lf 105014166282391)) (node (lf 8560081976655523119240) (lf 53332690034775) (lf 138548666662936) (lf 8560081976655523119240))) (node (node (lf 1122313) (lf 105015777091751) (lf 1648379043718479918) (lf 1122313)) (node (lf 30238247673875) (lf 1459221259950268420) (lf 141303889133792) (lf 30238247673875)) (node (lf 1008894837821505688) (lf 1728659) (lf 3293515) (lf 1008894837821505688)) (node (lf 15906218149) (lf 15436906723) (lf 123156577386536) (lf 15906218149))) (node (node (lf 756688309476966532) (lf 136901614280873) (lf 8892402629997261095088) (lf 756688309476966532)) (node (lf 118208171532435) (lf 1477237857751449668) (lf 3375385) (lf 118208171532435)) (node (lf 1026915284316102788) (lf 1540282755446259734) (lf 3506535) (lf 1026915284316102788)) (node (lf 12819226767) (lf 131407277777063) (lf 131953610063926) (lf 12819226767)))) (node (node (node (lf 1409359877) (lf 1080961229026328744) (lf 8121032745) (lf 1884262)) (node (lf 10134659219) (lf 4094009373) (lf 141303956185273) (lf 10134659219)) (node (lf 981886983952621714) (lf 5436465223) (lf 3326251) (lf 981886983952621714)) (node (lf 1035923583082487942) (lf 68725987057693) (lf 3383707) (lf 1035923583082487942))) (node (node (lf 2617368583) (lf 103915996881045) (lf 139104396091621) (lf 2617368583)) (node (lf 10537312403) (lf 4228309023) (lf 1153060609606910172) (lf 10537312403)) (node (lf 8191075032088930599054) (lf 62128917192783) (lf 3547567) (lf 8191075032088930599054)) (node (lf 385069) (lf 122610245099679) (lf 117658213859356) (lf 385069))) (node (node (lf 1677795333) (lf 855785096552530086) (lf 132507191861423) (lf 1677795333)) (node (lf 30238247673863) (lf 1630279) (lf 3227907) (lf 30238247673863)) (node (lf 55528894308389) (lf 1728709) (lf 3490135) (lf 55528894308389)) (node (lf 1433647) (lf 128108474179749) (lf 136350717116456) (lf 1433647))) (node (node (lf 9961593105863934074886) (lf 1531963) (lf 2056419) (lf 9961593105863934074886)) (node (lf 118209782210711) (lf 1477237857751433224) (lf 3490073) (lf 118209782210711)) (node (lf 56628540153895) (lf 2040023) (lf 3211631) (lf 56628540153895)) (node (lf 1450033) (lf 1071984270166999238) (lf 123159664394326) (lf 1450033)))) (node (node (node (lf 4630814725) (lf 12148170899) (lf 136905372803303) (lf 2031736)) (node (lf 12013756563) (lf 139100906021045) (lf 16980599003) (lf 12013756563)) (node (lf 10478164998020038606868) (lf 7449731087) (lf 3522869) (lf 10478164998020038606868)) (node (lf 10920940888539839889416) (lf 16980386013) (lf 1179664) (lf 10920940888539839889416))) (node (node (lf 10134560903) (lf 846776247694688404) (lf 139104396091565) (lf 10134560903)) (node (lf 99516071190661) (lf 105015642808479) (lf 1153060608667254972) (lf 99516071190661)) (node (lf 8191210140077751713934) (lf 7584096337) (lf 3375433) (lf 8191210140077751713934)) (node (lf 1532079) (lf 193520556818524) (lf 117658348077086) (lf 1532079))) (node (node (lf 2751668233) (lf 855784546461073558) (lf 1974385) (lf 2751668233)) (node (lf 47830836371463) (lf 56630687948871) (lf 3350935) (lf 47830836371463)) (node (lf 125905692598437) (lf 1613973) (lf 3375457) (lf 125905692598437)) (node (lf 7449600047) (lf 1044961022799544484) (lf 117659824472116) (lf 7449600047))) (node (node (lf 10035389090457605734408) (lf 12685107355) (lf 1859763) (lf 10035389090457605734408)) (node (lf 13745439023113) (lf 1794255) (lf 3178789) (lf 13745439023113)) (node (lf 10846928735012546469894) (lf 2039961) (lf 3482023) (lf 10846928735012546469894)) (node (lf 3288702993) (lf 1071983720075411622) (lf 138552827412566) (lf 3288702993)))) (node (node (node (lf 13221568645) (lf 1482805) (lf 132506789388457) (lf 13221568645)) (node (lf 29138736029715) (lf 139100905971869) (lf 2072701) (lf 29138736029715)) (node (lf 8117414155484147122316) (lf 14966972615) (lf 3277119) (lf 8117414155484147122316)) (node (lf 101716168335497) (lf 14832738461) (lf 117657945423896) (lf 101716168335497))) (node (node (lf 13355835527) (lf 170428463505430) (lf 1080994217999302828) (lf 13355835527)) (node (lf 12147990677) (lf 21475328048) (lf 141303956250849) (lf 12147990677)) (node (lf 88521357598865) (lf 132505178595473) (lf 3539273) (lf 88521357598865)) (node (lf 12685025453) (lf 15101304993) (lf 138549069316126) (lf 12685025453))) (node (node (lf 84122371432581) (lf 101717107875993) (lf 13577312604388730732592) (lf 84122371432581)) (node (lf 100615582834835) (lf 117661570228358) (lf 3383707) (lf 100615582834835)) (node (lf 125906229502117) (lf 52232641372183) (lf 3514795) (lf 125906229502117)) (node (lf 16040468655) (lf 61029808136231) (lf 117659958689846) (lf 16040468655))) (node (node (lf 7674566190327676371080) (lf 16845856923) (lf 991333) (lf 7674566190327676371080)) (node (lf 153933305774088) (lf 6241787981) (lf 3326247) (lf 153933305774088)) (node (lf 96218610196615) (lf 16846151899) (lf 3424633) (lf 96218610196615)) (node (lf 62125695639569) (lf 8121032807) (lf 136354475212896) (lf 62125695639569))))) (node (node (node (node (lf 1204357) (lf 97318390276241) (lf 8121098345) (lf 138553766936676)) (node (lf 1543675923) (lf 4094074925) (lf 2039929) (lf 1543675923)) (node (lf 120407194837147) (lf 15906611405) (lf 3244331) (lf 120407194837147)) (node (lf 127005875364007) (lf 53332555816989) (lf 3187075) (lf 127005875364007))) (node (node (lf 7231862348606289805445) (lf 99517816152213) (lf 1941613) (lf 7231862348606289805445)) (node (lf 86321931657363) (lf 4228341815) (lf 141304224653533) (lf 86321931657363)) (node (lf 122606352326807) (lf 1712209) (lf 3473729) (lf 122606352326807)) (node (lf 8560118005452542083208) (lf 53332690001999) (lf 1245208) (lf 8560118005452542083208))) (node (node (lf 22541666164743) (lf 105015777091735) (lf 1648378493358686254) (lf 22541666164743)) (node (lf 47830433718291) (lf 15369609413) (lf 3162371) (lf 47830433718291)) (node (lf 1008894837687255184) (lf 14698602707) (lf 3342667) (lf 1008894837687255184)) (node (lf 12684992653) (lf 1876069) (lf 125355600674856) (lf 12684992653))) (node (node (lf 95118293082253) (lf 136901614280857) (lf 9445818464107209818288) (lf 95118293082253)) (node (lf 118209782145171) (lf 1477224662940811272) (lf 3408153) (lf 118209782145171)) (node (lf 1026919682362613892) (lf 14430036119) (lf 3539303) (lf 1026919682362613892)) (node (lf 16040583343) (lf 128108608413863) (lf 136351656640566) (lf 16040583343)))) (node (node (node (lf 4630585349) (lf 1080961229026328720) (lf 132506789404901) (lf 136355548954736)) (node (lf 10403111059) (lf 8389107757) (lf 17249018041) (lf 10403111059)) (node (lf 1286173) (lf 6376005711) (lf 3375413) (lf 1286173)) (node (lf 1035927981531652230) (lf 12839492372788972978204) (lf 83572547584016) (lf 1035927981531652230))) (node (node (lf 2617434119) (lf 846777897163571364) (lf 132507057823949) (lf 2617434119)) (node (lf 12147925139) (lf 4228243487) (lf 1153060609606910140) (lf 12147925139)) (node (lf 8191210140627843104918) (lf 6510223437) (lf 3178821) (lf 8191210140627843104918)) (node (lf 163831125229612) (lf 122609976598687) (lf 131951865233436) (lf 163831125229612))) (node (node (lf 2751537157) (lf 855785096552530070) (lf 131407143362735) (lf 2751537157)) (node (lf 47830433718279) (lf 5839118407) (lf 3252619) (lf 47830433718279)) (node (lf 10773348927599370608644) (lf 14161584277) (lf 3539287) (lf 10773348927599370608644)) (node (lf 3288719399) (lf 130307497435301) (lf 138549740404776) (lf 3288719399))) (node (node (lf 96217938927759) (lf 4228358203) (lf 2056403) (lf 96217938927759)) (node (lf 118209782145159) (lf 181425459019852) (lf 3522841) (lf 118209782145159)) (node (lf 56627600613383) (lf 1761433) (lf 3285391) (lf 56627600613383)) (node (lf 3288719401) (lf 1071984270166999206) (lf 125358687682646) (lf 3288719401)))) (node (node (node (lf 9463472261) (lf 12550856883) (lf 132506789404841) (lf 2064508)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 16980598971) (lf 7748434236364146507923)) (node (lf 6936696433977169445004) (lf 14027448519) (lf 3359031) (lf 6936696433977169445004)) (node (lf 10920940892388331929608) (lf 15101304989) (lf 92369177608216) (lf 10920940892388331929608))) (node (node (lf 11208302727) (lf 846777897163456660) (lf 139104127590605) (lf 11208302727)) (node (lf 12147957909) (lf 105015844126878) (lf 141304224751857) (lf 12147957909)) (node (lf 88521357631641) (lf 6510223377) (lf 3424585) (lf 88521357631641)) (node (lf 12483674284) (lf 193520556818512) (lf 125354929586206) (lf 12483674284))) (node (node (lf 84122371432583) (lf 101717107974313) (lf 13577312605488510992432) (lf 84122371432583)) (node (lf 47832447049751) (lf 56630687883271) (lf 3482023) (lf 47832447049751)) (node (lf 99517145063557) (lf 14832672917) (lf 3440993) (lf 99517145063557)) (node (lf 11879702695) (lf 1062975421309026468) (lf 123157382692916) (lf 11879702695))) (node (node (lf 97316510998665) (lf 16845873339) (lf 1728691) (lf 97316510998665)) (node (lf 1261021641035644936) (lf 14631420108) (lf 3211559) (lf 1261021641035644936)) (node (lf 10847144907794660253702) (lf 136354475983000) (lf 3539313) (lf 10847144907794660253702)) (node (lf 7583703085) (lf 1908841) (lf 1753174) (lf 7583703085)))) (node (node (node (lf 11074117765) (lf 33538661720085) (lf 136904835899561) (lf 11074117765)) (node (lf 15944596496389) (lf 139100905906333) (lf 141304224768189) (lf 15944596496389)) (node (lf 8117414157133615890572) (lf 16040714439) (lf 3350935) (lf 8117414157133615890572)) (node (lf 101716705222821) (lf 16980353181) (lf 123155503644696) (lf 101716705222821))) (node (node (lf 11208417415) (lf 170427993604118) (lf 1135039063399170220) (lf 11208417415)) (node (lf 12147925125) (lf 1613893) (lf 141304157634800) (lf 12147925125)) (node (lf 123705863954577) (lf 1080987069898670284) (lf 3195211) (lf 123705863954577)) (node (lf 15906250925) (lf 17248821409) (lf 1294366) (lf 15906250925))) (node (node (lf 92919001325701) (lf 136901614297257) (lf 141303419363565) (lf 92919001325701)) (node (lf 100615985504407) (lf 126457663250566) (lf 3293455) (lf 100615985504407)) (node (lf 125906229436549) (lf 188022797295686) (lf 3539297) (lf 125906229436549)) (node (lf 12819226791) (lf 1612349146718330950) (lf 123157516910646) (lf 12819226791))) (node (node (lf 7674638247921714299016) (lf 1548349) (lf 991285) (lf 7674638247921714299016)) (node (lf 10805780631) (lf 6241755205) (lf 3424553) (lf 10805780631)) (node (lf 127005338443943) (lf 16846119067) (lf 3449251) (lf 127005338443943)) (node (lf 7583703057) (lf 7047274537) (lf 138553498501216) (lf 7583703057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155a30cc2d106bd 0x93a30dc4e90afe 0x55c11b461d8422 0x15241b240b98172) (w 0x187e07d84e509ba 0xea41b246218752 0x18962c685488c47 0x152c26b856307c1)) (q (w 0x189e2c6851689af 0x3e2314c47507dd 0x1894272462b81a2 0x35e06b823c8c5b) (w 0x1552311c0cb0c45 0x15d42a5462f8b1a 0x18bc2a445638ac6 0xfc21afc35f0a93))) (q (q (w 0x15742ad462f8306 0x18ce31385208c63 0x4b231ac151036d 0x109c259412d826e) (w 0x10b425a46378706 0x18ee05b85da8c73 0x151231ec0b70bb1 0x6bc177850b0aa6)) (q (w 0x190610a82308c7f 0x2bc0054643815e 0x6bc26a850c8c8b 0x191e14e84b08a1b) (w 0xaea324c497036d 0x6ec0db464b854a 0x193e2c585108c9b 0x8c2328c18307e5)))) (q (q (q (w 0x5ec1294653853a 0x195e13284928cab 0x15f6292857f0af9 0x6ba2b0c58d0ac1) (w 0x6140d4450b8a16 0x196618f84528b1b 0x2a329c2110ca5 0x196e2f580e101ba)) (q (w 0x1912319c6330571 0x11942614645817e 0x7b415e465d8882 0x166412d859a8cbf) (w 0x98413385d28b37 0x15fc29242678b36 0x126423c459b89fe 0x14de2bf85368ba7))) (q (q (w 0xedc2abc2eb0aae 0x198e029858e8cc3 0xd62332c29b036d 0x8cc11b84770956) (w 0x13fe2bf84fe8ccf 0x8c4332c2950cc9 0x19ae31a82328cd3 0x19b626e8517047d)) (q (w 0x6da337c2110465 0xa7c0db46718426 0x13542694673852e 0x135610a809689a7) (w 0x8c415981c1036d 0x19d6108861d0466 0x153233bc21708f1 0x2ac32046798aba))))) (q (q (q (q (w 0x19ee10b81b68c83 0xed233ec335076d 0xcd41dc435f86be 0x11a40df84608cff) (w 0x13642a683628d03 0x20a120c2410a32 0x146411f46838272 0xd942a6c54d09b2)) (q (w 0x1a1e0fd81968d0b 0xbac29d84d90a06 0x15426cc40b066a 0x11a42e185f10d13) (w 0x1a1606886848d17 0x154310c0cb0c41 0x176a2d9c5c10b66 0x62c12d868d8906))) (q (q (w 0x14ea347c46903ae 0x140e281853b8aba 0x15426c868f0c25 0xb342e882dd062e) (w 0xf9c1f5804302d6 0x165434185b08d1f 0x3ec07c80510142 0x145c2df84dd09ca)) (q (w 0x8fc1d48321062e 0x176c068868505ba 0x9940cd819d0bd6 0xb342fb868f0306) (w 0x13ba0cec04302d6 0xdb40ce44dd89b6 0x30407d419d8b4e 0xf9c0ce849289df)))) (q (q (q (w 0x145e19383b8833b 0x133626784cd0005 0x133e2e386890c05 0x174a2e3c40505d1) (w 0x1542e34347868e 0x174e06080f88b8f 0x61c341c67b049d 0x1a3e108822e8d0b)) (q (w 0x146a282c4db0a09 0x854005451b89b6 0x2e611880b90d23 0xbaa349c17f036d) (w 0x15434ac3350816 0x136e26d85148d2f 0x6ba28ac25b0cdd 0x15417445078a0e))) (q (q (w 0x1a6e20286028d33 0x6da2a0c54105dd 0x2e414cc2990526 0x55c34840b984ca) (w 0x19aa348c2370462 0x1652335c47104ee 0x15d42b9469d866e 0x184a34fc5590ae7)) (q (w 0x19da350c617096e 0x66c0db818b092e 0x66e234868103ae 0x139a1c0c1070701) (w 0x8c2288c5110b16 0x704118458b8046 0x14e62ba85388cef 0x25410d468189d6)))))) (q (q (q (q (q (w 0x86e34080fc812b 0x1642351c25b0d1d 0x1a522c8c05500a2 0x187210dc0550436) (w 0x10e41e9469584b6 0x132426380028d4b 0x13262a68362898f 0x15d4280454d81a2)) (q (w 0xd8a353c4eb0a03 0x1aa6068862b0c5a 0x3ea05cc0b90315 0x15fc27446ab819a) (w 0x3e42bfc52509d3 0x17aa357c2bb0d5b 0xb6434546b18a9a 0xb72345c2cd062e))) (q (q (w 0x5ac34586b386da 0x169c1f383eb0086 0x1ad634485d08d17 0x184c35bc16b059a) (w 0xd6c16e831708d2 0x10c0eb817f0d16 0x1a2e1f385a707d6 0x19cc13a81c90541)) (q (w 0x11e41a584b1095a 0xc5c234861284eb 0xf9c021835b05ba 0x13407e42a187d6) (w 0xb3435a82a08d73 0x169a150c5a702d6 0x2842d746bb8d6e 0x1a9424284ce8d7b)))) (q (q (q (w 0x133e10685d90376 0x15431084850b6d 0x11bc13a81350b66 0x133c230819b085a) (w 0x914121824902d6 0xc5c18e85d10316 0xd6c16682dd0642 0x96c2d383e90086)) (q (w 0x124c021868b0316 0x1aec15083eb07ce 0x11a418b82dc826b 0x60c16686b08337) (w 0x4d62d3816b026a 0x4d4121c36d0bed 0xdb42a685f6826b 0x169c0b582cd0bd6))) (q (q (w 0x9140c186b4848b 0x169c0b582cd0d42 0x19a209ac135093a 0x2a122c18b0422) (w 0x11dc10a8359003a 0x5440de82330356 0x2a13ac6450d22 0x8cc23c8157068a)) (q (w 0xe8413a86710c8a 0xb7417882f50172 0x994348866b06da 0xfa41f3818302fe) (w 0x174405cc0430c8a 0x126a13ac1350762 0x10c16e82f5026a 0xc7616483d48543))))) (q (q (q (q (w 0x6741d0c6b70c21 0xc7422084650986 0xa8423c83450016 0xfac1f382230452) (w 0x4d405c85a707d2 0x75c0da81b10762 0x10c16e831705e2 0x2c18e865c8447)) (q (w 0x19141d88233042a 0x124c16e831705e2 0x2c0af865c8543 0xbc423c8345099f) (w 0x89424982dd062e 0x6c40eb82230542 0xfac1f481350762 0x3ea111c04307ce))) (q (q (w 0x126c11142a180aa 0xb7417a81b5026a 0xe82111c36d0086 0xf9c247819d0336) (w 0x169c021813507d6 0x8dc10a84ce8337 0xf9c0cd84930462 0x4d405c864507d6)) (q (w 0x88c0eb81b10762 0xdb416e831705e2 0x15fc07d419b8086 0x7b402a8223857a) (w 0x2c0af844108ca 0x1a5426183450182 0x6dc13b827308f2 0x9fc16e82f1062e)))) (q (q (q (w 0x124c11881c106da 0x62c12d82110a2a 0x191405c82750336 0xfac1f380430762) (w 0x2e609a85a707d2 0x17a20cdc0c106c5 0x40c08d42758906 0x9d609a82748743)) (q (w 0x120c1b6854d0be9 0x4d42d3816b059a 0x15241db427584ea 0x1a0407d43e986ca) (w 0xb3434486a08883 0x60c2e785a702d6 0x9d6241813504ea 0x133e1a2821908f1))) (q (q (w 0x2e605c82750bb5 0x4d405c819d0c2d 0xcd41f440b986ea 0x17602e807c826b) (w 0x11e20cec4b708d1 0xaf213ac27d04f6 0xee42ad855d0a52 0x11a60fc82bc84fb)) (q (w 0x124a2a6c1c10545 0x120c30b455b84b6 0x16de30084b90b67 0xaf22fac4810c2d) (w 0x1a9c07e46698d5a 0x19ae02a840b032e 0x102c338c055032d 0x1a2603780828d03))))))) (q (q (q (q (q (q (w 0x12f620a84bd0925 0x1a2e0d881b3056d 0x1a4620883c307e1 0x1ab6003800501e1) (w 0x162e108858b0d45 0x1ac6020804304a1 0xfba35ac31f08a1 0x30412846b78786)) (q (w 0x9cc2a646bb82d6 0x8da2a6c2330462 0xb341f846bf8162 0xb341f046c182d6) (w 0x1b1621684ae8d87 0xfc2326c1d90c99 0x11d411746c78072 0x1b2e23a82328d93))) (q (q (w 0xfc2269c4d30005 0xbb2366c3c3081e 0x62412846cf80a6 0xade13982b68da3) (w 0x8ca369c1b50545 0x78c12646d582be 0x18740ef82508daf 0x187415b86d98422)) (q (w 0x187633b8232856f 0x19de0fd81f90b25 0xf82295c52d0a55 0x19d415b46db85a2) (w 0xade10882310db2 0xfb201fc03f0499 0x14b427946dd8786 0x12b423683d689e7)))) (q (q (q (w 0x7c0e181648dbf 0x25613d80948dc3 0x1b6a13dc25b0b15 0x1b6433a458b87f2) (w 0x134626880028ceb 0x6ba001c4cb0005 0x14fc17741af8a12 0x14262a182ee8997)) (q (w 0xbba29fc54505dd 0x15d427042ef8a8e 0x13b62ae84ec89c3 0x15aa278c52d09e1) (w 0x1624001452d8b0e 0x132e2c484ca8007 0x6ba27cc57909f1 0x15bc28441af8ade))) (q (q (w 0x137e2a984de8a13 0x1342298c5530a61 0x154c29f44d18aa6 0x13f628f84fc8a7f) (w 0x35a28fc68504a5 0x76410740d7855a 0x150e2be82b8841f 0x8ca2a2c2ad0bd5)) (q (w 0x154e108854782ae 0xd622aec39f0969 0x9fc15e456b857e 0x15d619a82ec8adf) (w 0x12d425881bf0c91 0x109c2218456837f 0x8c0e281648af3 0x12c4238822f0462))))) (q (q (q (q (w 0xccc177457d896a 0x27c07e4587865a 0xee431b845c8b13 0x3ec11d81968c6f) (w 0x19260fd82bc8477 0x8541a480e5012d 0x8ea04bc0ab0206 0x10aa055c50509ba)) (q (w 0x12c211dc53f0ad2 0xc140354349892e 0xc0c01282ca860b 0x15a60b683e08857) (w 0x1172342c09b09a1 0xaf21e4c1990792 0x1b6e24485850a56 0x8dc11a821104d5))) (q (q (w 0x1612372c1490dc7 0x26c1c746e789ba 0x150428484cd0aa2 0x8d423884b08dd3) (w 0x1bb637384888dd7 0xbaa377c34106b1 0x9400546f180aa 0x1bd619b82ec8de7)) (q (w 0x1822355c0470d55 0x440ca46f788fa 0x3f435381988df3 0x1bf629d85828df7) (w 0x1bfe1a080bd06b1 0x3ea380c0ed04a9 0x7cc28547038c36 0x61c1f7470583de)))) (q (q (q (w 0x147415847078896 0xaec2cd81968563 0x155e2ab83b88a3b 0x652384c6f70c29) (w 0x15fc07e470b82d6 0x1c3e24b84b28e1b 0x1c46275853905d9 0x662161c2c305d1)) (q (w 0x78c0db47138a02 0x11b424b83f107da 0x1c5625a84b1086a 0xfca257c497095d) (w 0x1a9c0ca47178896 0x1c261b687088e33 0x1a6a38dc2bf05d1 0x1a5c309469b8816))) (q (q (w 0x1a9e35380fa8e3b 0x5ac27484ef04a1 0x147615d851d0a4a 0x2ae29580ab0575) (w 0x1c7e0fd83b70abe 0xda2390c38d0769 0x1c960608723859a 0x1c9e07e861b076d)) (q (w 0x1a82394c4810c11 0x78c0c5472b8902 0x126a0c5c3f107da 0x13742b3472d86f6) (w 0x2f414c82308acf 0x1cc626e84ee8e5f 0x1c2e12685010e15 0x8d2384c7090bed)))))) (q (q (q (q (q (w 0xc6c228473386ae 0x1bd602886f48e6b 0x1112181c3030595 0x5c04047378ada) (w 0x23c08647398106 0x1cf613c849a8e77 0xeda39fc6310b05 0x5c0354741866e)) (q (w 0x12b2040c0810106 0xdc3634743885a 0xed42a483608d8f 0x1d1631286188a93) (w 0x5923a3c3fd0b91 0x5923a4c025079a 0x17023a5c2330c3a 0x5741e9474d88fe))) (q (q (w 0x101c2e5474f8862 0x1d4e20a84928ea3 0xfb61f680b907dd 0xf4a3aac3a9076d) (w 0x106c24947578786 0x10441e183d08eb3 0x1b5e0f386d68eb7 0x38c3aec0e90015)) (q (w 0x1d860c486908ebf 0xfe108803f0d29 0xfb23b1c4b70eb1 0x124a3b2c4110786) (w 0x158c1ef47678822 0x18941b1476986ca 0x49c09581188ed7 0xe141d28548824f)))) (q (q (q (w 0x1db606883628257 0x1bca3b7c3c308f1 0xd6411b8231042a 0x1dc622187648de7) (w 0xaf23b9c4070911 0xba23bac1f7050e 0xf3c1ac46fd8dfa 0xd8c31680f88eef)) (q (w 0x1dee22584648ef3 0x1db23bec53905d1 0xf4a2b2c5650cf2 0x110c1f9477f885a) (w 0x12be21684ae8f03 0xf520e5c1cb087d 0x72421f47838786 0x1e160fd845a887f))) (q (q (w 0x1e1e235831b08c5 0xed23c4c44d08c5 0x60c0d3478b8752 0x192e32582548f1b) (w 0x124a3c7c4bb0c71 0x60c1284791896e 0x1e5605b82328f27 0x8ca3cbc4150f21)) (q (w 0x8c2054c1590152 0x564337479984ae 0xd541ea479b84ae 0xe6403481188f3b) (w 0x1e7e0ee84508733 0x1e860ac8213045d 0x19cc225820308c5 0x80c0d447a3896a))))) (q (q (q (q (w 0x940b047a582fe 0x1ea61e881c10f4f 0x18e4256846d07a6 0x5d23d5c4b7085a) (w 0xf861ef83e103a6 0x8ca3d6c3c30c5d 0x1ebe108825b017a 0x1c3e0db86730e1d)) (q (w 0x1ec61a280af09a9 0x1ece1fe84070c15 0x189c11ec0d10479 0x1ede13981b68f6b) (w 0x199433986bd0bb1 0x10ee21d83d68d7b 0xd923d6c4130f59 0x158e168858b0ac6))) (q (q (w 0x1ee602a82d10c41 0x154a2a3c0bf0a8d 0x1ada2a9c257016a 0x1bb407c46b7830e) (w 0x1ef60ee86288f77 0xee23dfc33508b5 0x5fc38b47c1871a 0x1f0e18f82dc8e2f)) (q (w 0xb340cd47c587de 0x1f1e1a8875a8337 0x114a344c2010d11 0x114e231846b0636) (w 0xfa0e5c3090395 0x105c3d2403f84b6 0xe660a183988f4b 0x1c5a054c2630151)))) (q (q (q (w 0x105c3d14717882e 0x2a610a80a88f47 0x1a123d5c41b0f55 0x11bc3bb4685813e) (w 0x1f2625884b50dd6 0x1f2e05e829d073e 0x12d4237842b06b1 0x2f414e86470dd6)) (q (w 0x10343a3442b873e 0x198e02a86628c8f 0x11e0b780470329 0x1db2375c25f0925) (w 0x31c1b1462d8c5a 0xb441ef474785a2 0x10d414d84b48f9b 0x16c0c081a68f9f))) (q (q (w 0x1f4e16883628fa3 0x1f561dc876b0aa9 0x53a223c1d3088d 0xb2c1ac47d78372) (w 0x16fc1d485f68fb3 0x1e6610887988fb7 0x46c0f281c70f6d 0x466097812d0232)) (q (w 0x4b606583ab06c1 0x3ea097c47306b1 0xbf41da41e58196 0x14242a842fd876e) (w 0x21c04481208757 0x48606a83608113 0xfba284c62904a1 0x15461e181830826)))))))) (q (q (q (q (q (q (q (w 0x1ede0e281bb08c9 0xae415e82a70e09 0x6a400d81a28fbb 0x12b623884ac8fbf) (w 0xfc2347c2570d1d 0x15023f0c18505b6 0x19ea3f1c3a7074a 0x97c129824f02f6)) (q (w 0x2d412c86d48cf7 0xe601c82dc816b 0x19b23f2c41307a5 0xe5c1e047e781a2) (w 0x1dae168876a8783 0x6623f4c2110499 0x87c15e47eb80aa 0x18ce319823c843f))) (q (q (w 0xf843f6c4d109f5 0x1fbe1c1867e87c3 0xb7a2cdc59b0331 0x14cc162403d807a) (w 0xbfc1dc47f189a6 0xbb23f9c32f05da 0x7ec22e42ed80aa 0x31c06784d28feb)) (q (w 0x160c318867c8fef 0x344014823e8cfb 0x150e2a184888053 0xc3e189830f08b5) (w 0x1fdc26982d706c5 0x134e1bc86e88627 0x6540cc81cf02f1 0x5e60d68178839f)))) (q (q (q (w 0x6b60ca87d7032d 0x17ac05882590ca5 0x6241f840b18b62 0x1be600686f88ca7) (w 0x1f5e00680110331 0x141a058c0b10b4d 0xf42154c2a9055e 0x103c1e847f988da)) (q (w 0x44608882b88ff7 0x8c23fdc3c30ff5 0x1ff62ef821104b2 0x1e0a3ffc2ab0a15) (w 0xa1c28547838826 0xb4c1b142818502 0x1e0e0ac878286c7 0x20061018209036d))) (q (q (w 0x19c082c105036d 0x46e339811f0236 0x1a3a06ac0d506c5 0xacc0db436382b2) (w 0x40c08c42b3856a 0x46610c87928207 0x40a10cc2110f25 0x195433240db81b6)) (q (w 0x107421687f88207 0x38c00546558e86 0x10643e283f08d1f 0x116e34f845a8f8b) (w 0x153611886650a99 0x6dc10480390351 0x18bc0f386b5063e 0x11d412984190c52))))) (q (q (q (q (w 0x124a104c251042e 0x554352469f8832 0x200e22583ee8ff3 0x1d0a26bc4d70ed9) (w 0x10741e948058976 0xa7435f4807885a 0x202621c81b68d7f 0x1e8436486a5036d)) (q (w 0x69c0d581d70cca 0x1aa616886a88d4b 0x1a923d0c52b0aed 0x84c31a46a582b2) (w 0xfa231ac231046e 0xb561d3832d05aa 0xaea3d0c7a10575 0x1c4407d480b83e2))) (q (q (w 0x203629c82ea8e23 0x2a407c76b09c9 0x1074352805f00b6 0xf0c403405b8152) (w 0x8260c182088153 0x19ea352c1830f89 0x1ac4005467b8566 0x20460b5823e8d63)) (q (w 0xaa23bec2d10ef9 0xad412a42a9899a 0x1c3638682b8856b 0x942409c41f0dd5) (w 0x97c34f481581ba 0x1e061668780902f 0x6da40cc57308b9 0x132240dc2070402)))) (q (q (q (w 0x1ffa16bc17305ae 0x20043c444c9854e 0x1e1a14bc2970ce6 0x10b414b84af1002) (w 0x200c0db4297883a 0xacc12a8475042e 0x82612f8208842f 0x1c5638b86730e29)) (q (w 0xb5a38bc0cb01f1 0x109c40c40d981b2 0x62e3e1818a85af 0x1e1e166816b0d21) (w 0x12ca054c1590151 0x1444110443d887a 0x1f0e0fc859a8a23 0x6da3ffc44905ed))) (q (q (w 0x11b43834435886a 0x118a387c4b30e1e 0xfb20f1c1e303ae 0x103c3ab481d8ffe) (w 0x1f40ed820c8eaf 0x13441404085810a 0x202624b880883b7 0x12d240fc4850c11)) (q (w 0x202633984b11012 0x183215ac1870569 0xb34168816b0d22 0x20860fd821b0cd6) (w 0x15d2411c1f10501 0x140e00687d70a06 0x2d2010c0210609 0x95c10c40b58422)))))) (q (q (q (q (q (w 0xc1612e87d08433 0x1c5202dc26300b5 0xa743204715882e 0x1bcc00283028c83) (w 0x12cc23b8359079e 0x8dc1cf823108e2 0x10aa181c29d017a 0xfe43e6442b8f96)) (q (w 0x29e05380da8de7 0x139206dc0550df5 0x15e41f7466d8cda 0x13ac0b583d30ae6) (w 0x36c07e866b0292 0x102c02a84110786 0xffc30540db83f6 0x125c21a45798816))) (q (q (w 0x10d633984b1096a 0xaea258c47104a9 0xaea305c2830e0a 0xb4426b47cb8992) (w 0xa407d47cd82da 0x149431384e90fa3 0x7c428647d78a42 0x199431a482583ee)) (q (w 0x1d462068750904f 0x1d5a414c475049d 0x196a3d4c3c30f52 0x6da2a9c2390aa6) (w 0x176a1a4c6650692 0x20ae304865b890a 0x18522e0c0550b81 0x20be300882d86e2)))) (q (q (q (w 0x7ec02a814d0df5 0x53630986090806 0x100e30783710bf5 0x1f1e21687c70f55) (w 0x7ec10d87870cd5 0x1c6a335c7c70c26 0x36c201471b859a 0x1854415866b0f8e)) (q (w 0xe441cd82f681b7 0x169c06d85d08807 0x116e22d83b681b7 0x13ea30dc61b01f1) (w 0x1bb407e44df89be 0x36c335c055081a 0x1222376c0db0e9a 0x11fc2cc474d881a))) (q (q (w 0x1e1e0c381b68b33 0x36e06d86ed0b31 0xaea2ccc4bb0c01 0xf5a376c2b91046) (w 0x1852411c437058e 0x1043174831902e 0x5a2352c4190d4a 0x20ce0d187df038a)) (q (w 0xa9441981ed0d5d 0x11d41e184b3049a 0x82406086a508da 0x60c1ad841904be) (w 0x6be0d782b09067 0xd44253875b0c11 0x85c26242b19066 0x60c06080cb0b76))))) (q (q (q (q (w 0x1eb43fc82cd0ef2 0xac430283c30826 0x85e06d84851062 0xc7c01c879f0349) (w 0x104c3d68551100e 0x205c24286050786 0x8840a4818306b6 0xac60ec81b68073)) (q (w 0x6f423a824d04e6 0x97c10481a30d4a 0x1f92253c1830832 0x129c24286050786) (w 0x8840a480390952 0x36c1ad821704fe 0xd6c2e982088073 0xe428984ed06ee))) (q (q (w 0x17ac2ed80db06b6 0x185425c88168073 0x129e40684ea842f 0xe410b83710bcd) (w 0x11fc2ed403981b6 0xf0c0ad831c81b7 0xe606d8038842f 0x91c15981530f19)) (q (w 0x54e07480e30016 0x12a6141828d0a15 0xe8201cc0390b4d 0x18ac01c43a1815a) (w 0xb4c17f82e68aa3 0x13e419781770772 0xe941d385070c7e 0x8840dc82bc85cf)))) (q (q (q (w 0xb9c1b04287850e 0x141c27c81770052 0xf6c14382e781a2 0xaac15380d1047e) (w 0x1db22e9c601047a 0x141c27c81770066 0xaac15380d1047e 0x18942948287047a)) (q (w 0x1394276864f0c4e 0x6441ed855109ce 0x41409840338072 0x41618d831903d6) (w 0x532019c0330bb5 0x20840a641318822 0x174c09884930d42 0x139c3278797093a))) (q (q (w 0x14a427585390c4a 0x189c26e855f09da 0x180406880f909ca 0x8e4134861506e2) (w 0x176c06d80330072 0xe619a87f48067 0xbda019c0330b4d 0xb1c1f883ef063e)) (q (w 0x125c24a83590d26 0x4c620983c308de 0xdda0a6c47f0bf9 0x87c0cc417786b6) (w 0x87e16382f683d7 0x7920bbc3b102ed 0xb4c30f431b80aa 0x19f43b942d38092))))))) (q (q (q (q (q (q (w 0x12541a1838089cf 0x143594381873e 0x67409783170596 0x80c4018433085a) (w 0x140429481ea8867 0x102c07d84eb09da 0x10ca27cc1fb00aa 0x10543d1871502fe)) (q (w 0x12dc1cf84350896 0x11fc30a443384d2 0xac18686e88aa3 0x1e2c07d83b705fa) (w 0x16fc0658623025a 0x1e32015c35b0fb6 0x2c0978025003a 0x82407186a501d2))) (q (q (w 0x7aa096c41904be 0xeda0f5c52b0a0a 0x14f42af869706ba 0xcd40fd84f903d6) (w 0x17440f5c40b00aa 0x18041ad812d061b 0x2842d8839f06e2 0x1ab40b444f98132)) (q (w 0x1eb40d4878d040e 0x106412f82090306 0x15402885d10b2a 0x1f1c40f4207808a) (w 0xd6c09684f90c26 0x154405085b1073e 0x3ea096c0330132 0x157c16684dd040e)))) (q (q (q (w 0xd6c3ed83b707d2 0x672103c5bf0196 0x105421a82050896 0xcdc35086130b2a) (w 0x4b41038327066a 0x15441b88601093a 0xcc05085b1073e 0xa94082833e825b)) (q (w 0xa0403d863300d2 0x734100868902fe 0x4e408d806f0362 0x12402884d10b2a) (w 0x1dd41734069808a 0x8f411f82a70556 0x189429c85290abe 0x13ac27684dd0c4e))) (q (q (w 0xf6c03480fb09ca 0x18040c8861301a2 0x184c186839f06e2 0xdc4300809d0146) (w 0x2842d880990aa2 0x1a609685eb0066 0xaa03dc4330f2d 0xae27686790c62)) (q (w 0x16fc015851901ad 0x4b42f5807b00d2 0x28424e86010b62 0x2642a883710146) (w 0x1cfc33f402b8066 0xac2ed40338ee6 0x131c27180a48057 0x1ee09084cc80d3))))) (q (q (q (q (w 0x140a052c1390235 0x169a082c40b0026 0xdcc0a6402b8056 0x37408c411b8056) (w 0xdcc015411984ba 0x83a08dc11b0bae 0xdd408d41218d16 0x103c3d4411b8056)) (q (w 0xcf4233412d885a 0x1ccc1eb414d8b2a 0x35e31380d6833b 0x158a103c2a10b45) (w 0x934127816b0182 0x8f625380fc841f 0x93e2df87b90b4d 0x284173c51101f9))) (q (q (w 0x1104175430d8512 0x195424a821e867f 0xa5e14b84338e86 0xd4410f84950e85) (w 0x10b43b2875b0892 0x110640883f0886b 0x169a253c0510b29 0x1cc429e44e386ea)) (q (w 0xb4413582e90962 0x103c3a4860d0466 0x119c23081d703b2 0xafc10f833b089a) (w 0x11bc1b985a706b2 0x183415f877c83b3 0x3f43ab86df09d6 0x1540ec8099045a)))) (q (q (q (w 0x17442d38349081a 0x125421684ad0f9e 0xe543a183730f1e 0xd9435d858a83b3) (w 0xcee16886250ac2 0x6da256c47f0bad 0x125c3fc88010f12 0x10cc20e842d08da)) (q (w 0x12c60b684d68867 0x11e227cc56507bd 0x662252c231094a 0x1722281c6770cc6) (w 0x14462bc85cb07f6 0x6a228cc7cf0691 0xffc3e645518416 0x1f740e684a88acb))) (q (q (w 0xe1c29f87cf0692 0xed417e83290706 0x12a43ee4349876e 0x174e1c583b88b93) (w 0x7bc15d45d7865e 0x14fc0f7c5c90556 0xd241d383a50bae 0x8b41ac43498b62)) (q (w 0x7e40a645c98dbe 0x113420686db03da 0x176c28c85c9043e 0x1254237842d0ba2) (w 0x11fc31c827f0e86 0x7e606b8554829b 0x119a237c44d0cc9 0x160c0f686310a2e)))))) (q (q (q (q (q (w 0x191a233c4890db6 0x19940eb831707e6 0x119c1fb846308c2 0x10b42ed82f708de) (w 0x9fc1cd83910706 0x18fa230c14d08fe 0xed41dc83a5065e 0x160c14682830c62)) (q (w 0x1134206848908ce 0xc2c0ae81b7039a 0x16c417b85db033a 0x12bc23684710ba2) (w 0xe0c21684610d8a 0x5341cd8391073e 0x6da0a6c6f708fe 0x534300419d840a))) (q (q (w 0xa0e04f86e8829b 0x8ec31f81d508ad 0xc2e1d484e68477 0x1b6a226c14d0c25) (w 0x1744204c1fb0812 0x8ea230c44d04fe 0xee41d383a50666 0x1f2411dc383076a)) (q (w 0x11fc14685db0c76 0x7ec13783c7093a 0x12d4213803888cf 0xe623385b1073e) (w 0x115c31581d5035d 0x12d43e484270132 0x11fc14685db0476 0x9bc26e83c7093a)))) (q (q (q (w 0x102418580390b4e 0x7ec2c2852b0576 0x160c31885810ae6 0x10ac06d40398912) (w 0x1bdc2e880390b62 0x5343a8844d08c2 0x37c15b40398c02 0x1ff20a6c0b704b2)) (q (w 0x7dc26441af816e 0x18da0eac2bd0572 0x75413f84a903e2 0xccc2e9423b8a7e) (w 0xd84069807a84df 0x34e1d5838e80f7 0x1dea15dc04b0b11 0xf0c212430b840a))) (q (q (w 0x109c0a483d707b2 0x1b3c22e8199057e 0x1d5a0fec1fd00a6 0x13c30681cf0292) (w 0x1ec00085d10e8a 0x10b429f854109f6 0x1d541c38329098a 0x121c1d480d70f16)) (q (w 0x18942c285050762 0x160c31885d70af6 0x12543ff40018912 0xb1c3d487b70966) (w 0x1d5c1e8814d0f4e 0x16fc306840f0786 0x17440f787450bd6 0xca4262842d0a7e))))) (q (q (q (q (w 0xed41db8387064e 0x1bdc1d88039090e 0x175c2bd85850a56 0x13e24485830c62) (w 0x7bc2f5814d01b5 0xe942e887db0a7e 0x14ac1ad804f074e 0x160c31885d70b0a)) (q (w 0x182c2a1404f8912 0x17ac06f8133054a 0x14fc038813d03de 0x17443ed82f70b2a) (w 0xcdc19483a3074a 0xe441cd83b9076a 0x175c000804f0706 0x1bdc1d8803906b6))) (q (q (w 0x160c31885850a56 0x19c38740018912 0x2cc0a0840f023e 0x16c42ca860d025a) (w 0x3cc06b85eb0162 0x103c185404f885a 0x165430680b3014a 0x19e21685b10b7e)) (q (w 0x1bdc19b8619009e 0x121c26280010c4a 0xe0c2bd83b10072 0x18c41db8327076a) (w 0x2a027c4890b06 0x1bc39c808300ae 0xcdc2ca80a5040a 0x19a02bc137064e)))) (q (q (q (w 0xb942ca82d1067a 0x1fcc17f82f700a6 0x15c1dc80d305f2 0xe041cf80b3014e) (w 0x17443ed85b1026e 0xe8c1d383a50752 0xd6c24e84c5009e 0x1bdc1d88039090e)) (q (w 0x12242c186310a76 0x121c0bb40018002 0x1742000c001009f 0x1ba2000c001081a) (w 0xe1c2c340538716 0x209a02bc3b7076a 0x1864306406784c6 0x17ac2ed85530432))) (q (q (w 0x15ec000847f0c4a 0x18f4033406f8912 0x4f4344847f0bb2 0x202a033c0610b72) (w 0x14fc0ea84a90556 0x20e02d80da80f7 0x35c04180670b25 0xedc2738327066e)) (q (w 0x160c318857b0002 0x19e03786f70912 0x162c26581d30e6d 0x1842ca406f8de6) (w 0x132430681f50f4a 0x111436d82b90de6 0x132c29f856d0952 0x209c2d881cd0bae))))))))) (q (q (q (q (q (q (q (q (w 0x18ec30482630606 0xe9c00084550bb6 0x16142958067074a 0x160c318857b0ac2) (w 0x752030c47f0912 0x175c29f80838952 0xcd42eb823a814f 0x16c40e680a68163)) (q (w 0x184c1318303104e 0x11fc03085db0c76 0x16142c1852b0c62 0xe941d380010912) (w 0x3c162406180ce 0x176a007c2eb05ca 0x11c4058405b80b6 0x98c35f82330b62))) (q (q (w 0x176c31d861302b2 0x160429586310ae6 0x16c24485850b06 0xe9c000806108fe) (w 0x184a02dc067074a 0x18ec3cd4061866a 0x1bdc2f5847f0bb6 0x110202dc00100b6)) (q (w 0x1ea033c2cd06ba 0x16c02740a784de 0x182202dc3fd009f 0x4306847d0152) (w 0x184a000c0db00b6 0x6000804f080e 0xe2027c3fd0c19 0x1a6201cc0010b32)))) (q (q (q (w 0x76406d405b85a2 0x121c37b80390976 0x2a600084ac8073 0x6ba058c2d10ad1) (w 0x42cf80b10ade 0x15842c2852b03f6 0xdda058c4890af6 0x17ec05480b101e6)) (q (w 0x41ad85f90b8a 0x2a624380390ea2 0x1fc2058c3730b4d 0x664198816f002a) (w 0x15402d86f10d02 0x7ec05882d10e8e 0x161428283c70c26 0x160c29d857b0c4a))) (q (q (w 0x1bdc3a885d10912 0xe630680a90072 0x169a054c47f0c75 0x3a412a40b38c76) (w 0x4b602682c281d3 0x4de07c86850105 0x4f6168874707c1 0x12ec1ca84331009)) (q (w 0x53600086008283 0x1f4a0bbc5a706e6 0x1ae20d7c62501a2 0x13dc27d80030d0a) (w 0xae415281028007 0x17ac1b1825704fe 0x6bc2ed876b0182 0x12242bd85850a56))))) (q (q (q (q (w 0x5dc01c86f708fe 0x1bdc0a681410f66 0x1f4409b40398072 0xe601c860c8207) (w 0x601c80010235 0x27c35584d10fb9 0x17442d880f90136 0x5240fd87ea8237)) (q (w 0x9fc11b86130ba2 0x141426e852b0236 0x46e18184890b0a 0x3042dc82b50d79) (w 0xaf433580fb03f6 0x4de13f831b00aa 0x264058866b0ba1 0x3a60c480e882ef))) (q (q (w 0x76606881030b61 0x7be0c182570fd1 0x11c423b87770965 0x12cc1e78234840b) (w 0x73c33286e48433 0x3040678003056a 0x121c33580fb0136 0x161428284dd07b6)) (q (w 0x84402a840d0912 0x1b8c10282308007 0x81616483d68137 0x103c21681e31005) (w 0x34408d41e38786 0x8e413587510b4e 0x5340008373090e 0x46c25d81e28237)))) (q (q (q (w 0x437b80390cca 0x8e4135809b029a 0x41b98395090e 0x168204dc6f7029a) (w 0x1614295811b8c92 0x1d4424483730ba2 0xe437b814d03c6 0x17ac10881368477)) (q (w 0x13742e8823b026f 0x1d4424485850a56 0x26c01c86f703c6 0x78e000866504fe) (w 0x2c2102c15f0409 0x14ac26e85d1026e 0x12ec3a884890b0a 0xe40a6800103c6))) (q (q (w 0xe843ae41378136 0xacc09f85af04aa 0x17942dc82110006 0x6640ca81fb02d6) (w 0x140c058805503ca 0x161426e85050ba2 0x5240ae815f0912 0x4dc3c786e30ea2)) (q (w 0xdcc1ca84870136 0xe437b814d0002 0x692001c14d02ee 0x6dc363862903ba) (w 0x13740ec409b8d26 0x1dcc2c2852b0a36 0x73414e85a70c26 0x2a09bc6650bd6)))))) (q (q (q (q (q (w 0x26e10a82130136 0x1e6c09881370431 0x5340a08373072a 0x40ac87830136) (w 0xc20982170ff2 0x4c601c86f70786 0x26c1e984a308f1 0xf0c20987f902b2)) (q (w 0x2ce10e80b28137 0x184c3b986e701f1 0x17ac04c80b301a2 0x4c41a7809b06c6) (w 0x104c3c182170282 0x1bdc0a680030002 0x158409e40018072 0x7ac10d40038c4a))) (q (q (w 0xbbc1c3835e8073 0x185204dc09f0fee 0x4c627180b38002 0x5ac07d85670b15) (w 0xacc36c824d0182 0x4de10887cf0a32 0x4dc1a9834b0949 0x17ac127825b0422)) (q (w 0xffc258805501e6 0x180441583c505a2 0x182405981310ba2 0xe9c1d2805281e7) (w 0x5bc3308557020a 0x7ec26c83350436 0x12c42ef85e50b56 0x156c27185d100aa)))) (q (q (q (w 0x3cc28884230166 0xb44415849d0856 0x3cc25b861481e7 0x131407941058002) (w 0x26c07e40f3820a 0xcbc19a84e50b5e 0x198430f833b0652 0x5bc029409b85a2)) (q (w 0x86c26c809f0aae 0xe9430985b1066a 0xb4402a849d074e 0x26c19a860280a7) (w 0x84418180530cc2 0x12c402a85eb04b6 0xdd42d3860105a2 0x41428880f30ba2))) (q (q (w 0x14a403d40539056 0x14e029860c8137 0x26426e84ef056d 0x3ce1db87270abe) (w 0x14e02983710165 0xd22082c1f90ea9 0x13b426e85290abe 0x17ac02a80d101f6)) (q (w 0x156c41784e30ba2 0x10541ba802b0856 0x14c0598001096e 0x7ec1e485748263) (w 0x1a6c3048613066a 0x4de2b985390a02 0x4f606880fb09d6 0x15f209fc5eb00aa))))) (q (q (q (q (w 0xaf433f827f0706 0x7ec09b85270ab2 0x15409f825b0c26 0x2cc2e8802b0b4e) (w 0x4de30080530262 0x4de09b83750165 0x9340c386450489 0xac12d8211007e)) (q (w 0x4f609e85ea8283 0x169a0a6c48f0605 0x50409fc5d1027e 0x17420a0c053054a) (w 0x15428e416f80aa 0x1a6c35085a703f6 0x4fc108825b0ba2 0x14c24e802b0282))) (q (q (w 0x4dc098860106ea 0x2cc1b880538166 0x4c60fd84568167 0x1b7209fc0bf0da9) (w 0x12dc21a41418892 0x766108825082ef 0x14ec07d872505d5 0x7762c2858309ba)) (q (w 0x6a2021c04304a9 0xfd2031c7df00c6 0x1c0a0f1c3c30f0e 0x3e20fcc5d700aa) (w 0x12d2006c0fb001a 0x1b2c18e4217898a 0xe14177421982be 0x916260846a8477)))) (q (q (q (w 0xf520fec33903f9 0x79c28442638822 0x9ae0d881870a3e 0x4d215ac7450aa9) (w 0x234078413585a2 0xe616880388587 0x3f406080990ce9 0x10643c642f981f6)) (q (w 0x17c00542ff84be 0x9740c181a7060a 0x203c07c405f8232 0x1972182c0a104bb) (w 0x8cc25582730c9a 0x18941b285d50462 0x1a2c3ed83b50aaa 0x123c245824d0706))) (q (q (w 0x1cf4267430b8eca 0x91e123849307c6 0x99c3ed85c10c3d 0x4dc123824d04b6) (w 0x24417a80c1059a 0xb7418f87650172 0x205c07182390082 0x304166830b0e12)) (q (w 0x2e4048831706e2 0xc7c3b282cb06b2 0x10416e82f1000e 0x2460718093011a) (w 0xb7a049c42d0ead 0x2ac2bb40b9862e 0x2ae02a81fb0f0a 0x1bea09bc7a10f7d))))))) (q (q (q (q (q (q (w 0xe9c31f424783f6 0x8ea133c389070a 0x188c3c582fd059e 0xdfc17b423b8752) (w 0xb2e1e182d908f2 0x1b8c1ea840f087d 0x1e6c164815f040a 0xd1413a42df8786)) (q (w 0x7ec38942fd8f62 0xc6c307805509d6 0x81a185c3f7081e 0x7ec15e852509d2) (w 0x5e40a742078c1e 0x131c26884f509f6 0xbc00880d1018e 0x19c40cc80fd01f6))) (q (q (w 0x460fd840b00aa 0xbe000847b0b49 0xa1414787050f95 0x3ec27685290fba) (w 0x17ac02a814f81a2 0x5e632b855b0ba2 0xedc0e882a704cd 0x99e15e82b90772)) (q (w 0x133406887e306c1 0x1584037406980d2 0xca419784e5074a 0xcfc07d861f066a) (w 0x1542037c2d107f2 0x120406942858842 0x29c172867f0582 0x6bc29085350aaa)))) (q (q (q (w 0xcd409a82d5074a 0x1442ca82850c26 0x135c0b5806f008a 0x176c13285a701a2) (w 0x18241fc83710c02 0x34e1b685f705a2 0xe02680490005 0x1b20d7c75f0cf5)) (q (w 0x124028817509be 0x5d404487ec80db 0x14e401680f7025a 0x48c18a806d09ba) (w 0x152c15281d309e6 0x83c2b187690a9e 0x16fc3ed80cb0c46 0x34c2f58211035e))) (q (q (w 0x6442d383f905a2 0x180430485db04ca 0xb61b685f706e2 0x1b5c04c872f0a99) (w 0xb3426e83f301ee 0xcdc3a083e90abe 0x244005406d8422 0x1b5c0d483f3006a)) (q (w 0x180413281b71036 0xdb4104841906e2 0x17ac2ed81830422 0xa1403083b68113) (w 0x2c26e80590abe 0x18d404c80af01ee 0x165404481b504e6 0x99420c85f700da))))) (q (q (q (q (w 0x7bc10480c10306 0x6bc1b687db0bb6 0x1861b886010bd6 0xcd41f4878108b5) (w 0x7b410586130802 0x11402881a90b2a 0x60c06087db00c2 0x18042f58209035e)) (q (w 0x10641b685f706e2 0x13aa030c5db04ca 0xd4c07c84b305ae 0x209c14a84970132) (w 0x184c2618401066a 0xa140f6881b0402 0xdc430082650352 0x1b61b685f701a2))) (q (q (w 0x15aa044c8270985 0x100426187110956 0x34430a872b08aa 0x24419a872a8123) (w 0x99434f86010c2a 0x1632048c5f70c2a 0x1cac34f40d380b2 0x242091c61504ca)) (q (w 0x1b43e2804508e6 0x224100817f01a6 0x1824116812308aa 0x169c1b6837102b2) (w 0x185420c82650d3e 0x61403640898b2a 0x224321800b00b2 0x56430481570b2a)))) (q (q (q (w 0x1064132869f0b4e 0x1ef431a40598c2a 0x44c111406d8462 0x13842af80750772) (w 0x3dc2d884eb09ba 0x7b40368099017a 0x1a82036c2650832 0xe941d3838d014e)) (q (w 0x14a42af87410772 0x3dc2d884ed09ba 0xcdc0688099017a 0x1b40d4407580a2) (w 0x2c23a817f0d8e 0x99432182310c6a 0x157c133406d8832 0x1a8427684dd0a52))) (q (q (w 0x88c0ff81f501f6 0x14403a806d04fe 0x1840688059066e 0x17dc016860d0d3e) (w 0x18241b8836d0c02 0x9940ac815702a2 0x18541ba85a70bb6 0x7cc13386a0805b)) (q (w 0x9fc30a82230c92 0x13742af84ed0a52 0x1f7202cc0d101f6 0xcbc350812b0a7e) (w 0x14a402c83350652 0x15406880fb09da 0xdc41b686010bee 0x16613f86150ece)))))) (q (q (q (q (q (w 0xca4197853f029d 0x186068812b00aa 0x17dc036c0530be9 0x1d6304836d06e2) (w 0x185411485d100b2 0x13ac159870a80b3 0x1407d835b01e2 0x10140b28709000e)) (q (w 0x8a40e08149078e 0x3042e88055044a 0x133c00540898b4e 0x6dc2a68277007e) (w 0xf0c3b286d70e5e 0x704044860902be 0x8a411682b7044a 0x18542d380590bd6))) (q (q (w 0x19240fd859a80b3 0x180425e86130816 0x15413f814900b2 0x17442d386150452) (w 0x22612785f680b3 0x864037c06f0c11 0xadc06080890ebe 0xffc16884b10bd6)) (q (w 0xdb424585f700aa 0x169c1b886010ba2 0x8a411680590c1a 0x1b5403740898c2a) (w 0xadc06080550ebe 0xffc16884b10bd6 0x14e438e406f8c1a 0x188c3a5854b0eb2)))) (q (q (q (w 0xadc03785bf0d5a 0xffc16884b10bd6 0x1804044836d0bee 0x89402c860d06e2) (w 0x169c30a8229045a 0x139407b40598ba2 0x16fc3ed80cb0e8a 0x1b4304406f8bee)) (q (w 0x1bc159815d00db 0x190c04c800b007e 0x84412d827b0462 0xffc16884b10bd6) (w 0xdb42fb83710c02 0x18aa037c5d100aa 0x5ac0c485eb0e32 0x2463af82508113))) (q (q (w 0x1db4166869100d9 0x17ac31584e50c4a 0x174402a80890122 0x1d9422f875a80db) (w 0x102c24986090c26 0x2c03683f7080a 0x2fc1aa822b044e 0x17440a48099015e)) (q (w 0xdb42fb83710c02 0x189c0c9823e80db 0x3ec14884e50446 0x17ac25780d10c2e) (w 0x84c118825b091e 0x5743b2844b036e 0x101420586090c26 0xdb42fb83710c02))))) (q (q (q (q (w 0xe9c29f408980aa 0x1c843ee81f90256 0x157c1a486170522 0x3ec27684dd0a52) (w 0x96c24785eb01a2 0x14fa048c10f00aa 0xcfc0fc812b059e 0x17ac03080d1029e)) (q (w 0x8c424982110d42 0x180422a84150122 0x1541b685f706e2 0x157c3f740618ba2) (w 0x3ec15f84dd06b2 0x8442f580d10e22 0xcd402a823108ee 0x1dc409e40918c26))) (q (q (w 0x24412d85eb0156 0x2240308613066a 0xdb42fb83710c02 0x183403685d100aa) (w 0x662030c5a700de 0x7ec06880898d4e 0x102c048825b0bd6 0x17dc1b886010c26)) (q (w 0x187a048c05506da 0xee2055c3a7059e 0x2ac29f832f0712 0x5e426e812b0abe) (w 0x10ac068861701f6 0x180412d848f0bd6 0x34e1b685f706e2 0x14e42af84050fe5)))) (q (q (q (w 0x13ac26e853f0c12 0x3ec055812b02ba 0x112c068814f036e 0x84430b83ed0bd6) (w 0x8c43cb84750426 0x16c4048841501a6 0x18040a4806d00c2 0x1541b685f706e2)) (q (w 0x169c037860d0ba2 0x1c7c07985ea80c3 0x154309840b066a 0x73a036c6010ba2) (w 0x8ec1db84fd05c2 0x189406b85010abe 0xb4c27284eb09ba 0x1e5c30b81e50c42))) (q (q (w 0x18342e8805500da 0x1392036c0cb0c02 0x96c07d85eb01ae 0x16fc3ed80cb00da) (w 0x17dc02a806f00c2 0x5241b8836d0c02 0x502030c5d10b4e 0x714229406d85b2)) (q (w 0x185a037c1b10376 0x15942f540918e52 0xb402c806081a7 0xb630a85db06ea) (w 0x16601283cd02cd 0xc342d8839f0b65 0x35e0f5824680c3 0x2022079c28b05cd)))))))) (q (q (q (q (q (q (q (w 0x3cc2d886170d42 0x1834168830d0436 0x5840d881c50eb6 0x8c1a9835502ce) (w 0x180410e81490132 0x1541b685f706e2 0x1ba011c5d10b4e 0x3cc0f586130836)) (q (w 0xc342d8855d0c2e 0x7040e280550292 0xf44030812e80df 0x5243ad806f0916) (w 0x169c02a836d0bee 0x14ac23440f7838a 0x16c09c853d0b2a 0x16e2d383ff049e))) (q (q (w 0x43e31082cd0ec1 0x2c3b785bf012a 0x1ffc084837f020e 0x130c02d860d07da) (w 0x180410e849d0516 0x35a02dc5a700aa 0x180402d86a10816 0x169c02a830d0b62)) (q (w 0x2c08785be80b7 0x184c3ff8109020e 0x124c079826903d6 0x1574037861707da) (w 0xb1c08f811d00b6 0xd341a880590796 0x7040e180f7057e 0x180410e8161038a)))) (q (q (q (w 0x8c1b685f706e2 0x1540a4830d0b62 0x11a202cc5d10b4e 0xcf403e405b8f86) (w 0x16c2ca813900e2 0x207430683ff049e 0xd0c1e8842f05ee 0x169c02a8359025e)) (q (w 0x184c030841b0592 0x1804079828b03d6 0x169c02a830d0b62 0x184c2bc80d680df) (w 0xe7c01587ab00aa 0x6c00f806f0c2e 0xdc4300821d00b2 0x16c4011836d0bee))) (q (q (w 0x169c02a8149061a 0x4e4086401b8ba2 0xd6408f811d0686 0xa2c02d859500c2) (w 0x6cc0e08007004a 0x58c0b384050c2e 0x6c30486e100a6 0x8740a4830d0b62)) (q (w 0x1541b685f706e2 0x6e01185d10b4e 0x1852011c42f07a1 0x120c350401b8036) (w 0x18541ba801a80a7 0x16620f881e8037 0x185202dc3a90269 0x1aa42fb406186ea))))) (q (q (q (q (w 0xac2d9406f86da 0x18341b685f700e3 0x1be2d3821d00de 0x2562f58813103d) (w 0x1f8c29384291031 0xcd409a81d503ee 0xe9c19483e881af 0x118c21685b281e7)) (q (w 0x3ea07bc6130886 0x1240b981078cda 0x34431680fa8213 0xe2414b8616821b) (w 0xfa43f187d50706 0x3dc27c810d05c6 0x133416884850c12 0x3de30980d10212))) (q (q (w 0x3440b882ab0481 0xfec06b84c8821b 0x43414080f70c66 0xb4408484d1099a) (w 0x1c430640d781a2 0x18040cf85f701ae 0x1641b8849306da 0x27405080a30b62)) (q (w 0x169c10e809500de 0x2a037c5b700b3 0xb2038c0e501d6 0x10a422c4095903e) (w 0x1db403483dd0666 0x189c3128573047e 0x7540fb85210a4e 0x183406c84d10992)))) (q (q (q (w 0x28c30b86a10056 0x884241809d0142 0x1a62d38633043a 0xa426881d500a5) (w 0x3e407d800d013a 0x193c31384ed0a46 0x344034850f0a26 0x1640a482430b4e)) (q (w 0x6bc2f5806100de 0x6c04a815b02aa 0x76a006c615005a 0x974086809d0146) (w 0xa606882d10212 0xdb42fb802b0c1a 0x17ac006828b0c2e 0x2540ad8155035e))) (q (q (w 0x169c00d821d0c2a 0x1832006c02d00c2 0x874065802b00b6 0x180424e86a10b4e) (w 0x180202cc2430972 0x1084309837100b6 0x1514014863280b7 0x183402d86eb0bd6)) (q (w 0xdb42fb80cb0056 0x18542d3821d00b2 0x16cc2df80610036 0x185a006c02d001a) (w 0x56406d401b88f6 0x1034016c5d10053 0x16e006848900b3 0x5642e8866b0019)))))) (q (q (q (q (q (w 0x342d380db0132 0x184a034c00d0152 0x1c8c174406f89ce 0xb204ac341057e) (w 0xdbc2d3809500aa 0x160c02d4095801a 0x11e411280da8153 0x7b4193846b093e)) (q (w 0x9fc36d806f076e 0x11943db819c81af 0x87c191831900de 0x35c2598497092a) (w 0xd0402d85830c62 0xf2c1b58601001a 0x35e1d18351079e 0x7b410587eb0ba1))) (q (q (w 0xedc193824481b3 0x1654300814901b2 0xf3c243806f0746 0x18041d182bf0dea) (w 0x16142c185050c62 0x165404a80d700b6 0x341b785a70dea 0x16415f836b0c02)) (q (w 0x3402d85830a76 0x34216801a812b 0x11940f3865881af 0xee41d1832706d2) (w 0x16c2c18631076a 0x5b40f685eb04aa 0x5240ca87eb02d6 0x15423a83830682)))) (q (q (q (w 0x1fec30680290ba2 0x1bbc02c80d707a2 0x1a41b58601012a 0xa61b785a7001a) (w 0xa4280858100b5 0xa401986128053 0x1a404a86ef0706 0xa61b58601001a)) (q (w 0x3ec00980870fe1 0x154335804705d2 0x10741b485d1059a 0xed419786130746) (w 0x14ec31883b90cfe 0x16142c184dd0a0a 0xf1c1a0814900b6 0x1804006836f0b4e))) (q (q (w 0x1bbc1c183f706d6 0x4e0348029079a 0xcd41d1805503b9 0x184c03785d10ee6) (w 0x11e1fb840f0826 0xa402380130c19 0x341b785a70682 0x2a2009c36b0c02)) (q (w 0x30402a80fb09da 0xb41b785a70026 0x4e00686f7001a 0xa6046808f022d) (w 0x6a016c40d0fd5 0x3400985f70002 0x4e17d82c4801b 0x87a00dc3c304c5))))) (q (q (q (q (w 0x1b041b24047875a 0x16606886250fce 0x4d202dc1e900e5 0x1ad428440698196) (w 0xee2037c36704d6 0x3b41b440738c36 0x16e192805a810f 0x12602680490999)) (q (w 0x150a036c40f00d9 0xb24377408f855a 0x2a60f38450812b 0x35e13981bd0561) (w 0x17542ce80a10b59 0x10340fe85a081b3 0x168a06dc5a30b2e 0xaa2072c59d005e))) (q (q (w 0x3ec0f980c30192 0x161429584dd057a 0x30e206874d0a86 0x844118824909a9) (w 0x3ae0f382548193 0xb7207bc1870d6e 0x95418f810981ce 0x9e400483f107de)) (q (w 0xf0c108834508f2 0x43405780c8821b 0xd1423c827504ee 0x8d2064c2110786) (w 0xf4c0e4810d815e 0xf0c0c381b702ba 0x2a2087c0c90422 0x6dc11583d30862)))) (q (q (q (w 0x23407b825504a2 0xfc418f80c90422 0x44e1e1810f07de 0x5741e981c90469) (w 0x6dc08480f6823b 0xfbc18f8113023a 0x24064810f07e2 0xbda064c2110786)) (q (w 0x11e41a1821f0046 0xb74020825504f2 0x1d3c0db821107d6 0x8e22483c30e0e) (w 0x624084c15f0015 0x44e18e800a821f 0xfc4087c189021e 0x8e1e180c90046))) (q (q (w 0x44e005815f0225 0x3241e1810f07dd 0x10407b86b4821f 0xf0c089818907e2) (w 0x8c08780c90422 0x3240894023821e 0x1bf43a640c98786 0x194a07bc055081a)) (q (w 0xf0c01180c905b6 0x32623d86108047 0xbcc13c84370935 0x36e06d858e821f) (w 0x1ac208ec59101f5 0x84405a8259102a 0x173418585ba823f 0x104c20885f30b46))))))) (q (q (q (q (q (w 0x167407b85f28247 0x104347412b8b86 0x57c0ae82b304aa 0x4064412d8422) (w 0x8c20784110c1e 0x326011840f0be2 0x4be000847b0b9d 0x104c20881fb0b9a)) (q (w 0x21209ac0c90046 0x18940cd413980d6 0x8c1fb84890af6 0x12242c2852b0c96) (w 0x8c1f383f70422 0x8c2088615026a 0x14b42238456826b 0x4c1eb852f084e))) (q (q (w 0x1bc40a480150656 0x14ec2b986810fd6 0x16142c185810a0a 0x4ac0fd82bf0912) (w 0x4d42e1859d0be6 0xfdc1e183db078e 0x47c16684130822 0x56064802307ce)) (q (w 0x8141bd830705ed 0x4b408540c9812a 0x43c1ac83d7073a 0x954165837f058e) (w 0x2c07387b105fa 0xd0432284790192 0xf9c00a82db05b2 0x5601182110786)))) (q (q (q (w 0xb1c1ac839b0935 0x85a064c37f0682 0x42c14f8439073e 0xc8c1d781e30936) (w 0xdfc1b580c905ee 0x39c3d882fd06d2 0x540118411081e 0xf0c108834108f2)) (q (w 0x1284183843e8193 0x2540af8205046a 0x95419180a8812b 0x3bc0c4836907ea) (w 0x25605f809481cf 0x25400580af0191 0xf0c1a0847901ce 0x54011840f0422))) (q (q (w 0x57414d8234812b 0x78c0c380ea8193 0x39e00a8211036e 0xdfc07380c90935) (w 0x2bc10887b105fa 0x472075c3c3099e 0x15fc18d410b89ba 0x173430785bb0c92)) (q (w 0x42c2c284890be6 0xbe017859c821f 0x78a087c10f01c9 0x47e13b81b70dae) (w 0x5410886430c3a 0x4ae1e184cf015e 0x50c1e0832705d9 0xdf41ac82bf06ee))))) (q (q (w 0xa8c24d872d097e 0x14ec13b80af068a 0x208c17b412d8b06 0x174209ec495026b) (w 0x154388412d825a 0xc9c09684890b9a 0xafc1bb81430782 0x1cb425f837d06b2)) (q (w 0x169c09e82a30936 0xfd41a281b7089e 0x2bc08780150492 0x3ac06080dd01c6) (w 0x103c2088413012a 0x133c13b802307ee 0x4b609582290786 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,1022569908321455209466466344969),(6,165),(7,99143871166988698312605766),(8,6004286523258812248754435807059993),(9,1459221260285812740),(10,1040457421360128181),(13,1121523316177797284),(16,108313439338637),(17,1044962122512392373),(20,6936696433976968110220),(21,1139537711398584407),(22,10921017453581997211673),(23,117657945710616),(25,66528037576796),(28,34155954870289454520934425),(30,126457663250575),(31,1121500773102297223),(33,7342659925882862485639),(35,8449613206687204286623),(36,218254735982601),(39,15436030057),(41,141303955193909),(43,15054128493344745832477),(44,1022608598670675382811293573145),(45,131402243891334),(46,62870046267194771252543621),(47,8560329682331811217561),(48,1253496),(49,574459795310133834047684739206),(51,767592950577887046731829927991),(52,34155954870293305093251097),(54,1085494519158989007),(55,594281345077884325831166582950),(56,118208171532420),(57,3579082725447514112020),(58,16711975080),(61,96718234938697844852711453),(64,515044718053547161499015979150),(65,14906410425564174598173),(66,594274089346039146732810502280),(67,8191322758108935544991),(68,31433842382078812268707848),(71,544992733543456799),(72,2064612),(73,1139543212379906212),(74,1040457422433870005),(75,968373436358566035),(77,129359232068292832569778205),(82,76472675441731484377055377),(83,871606505891877943168431743005),(84,131957436039359),(85,3579060206899621445640),(88,1843224),(89,139103523110999),(90,1031424932129742981),(92,126457864577158),(97,36572219837296006511263748),(100,9335083925129450070164),(105,819711762869067801),(106,188022327074823),(107,12819341489),(108,7896017197252722999317),(109,61151141169391593414703981284862066712),(114,136353804386328),(115,69823915529300741966889110),(116,8523251546600273862791),(117,8523427186985942565011),(121,436896997912920086),(123,544974042382540825),(129,53175408071654344298181965372488622102),(130,436896997979906079),(131,247718871904206856),(132,1031423831544316038),(133,1950151007292039190),(134,846776247694688403),(135,41210936177526385989342091898557792278),(136,1441203012210237461),(137,8560320698772861632646),(140,1040432130579177619),(141,11806997154651592531992),(142,1261100264304353302),(143,5091456808033028056969969627709612),(144,1080968925808935056),(145,576949882222642595888683221028),(147,67405731727066671241920652),(149,8523427187535832850579),(150,571997516126712142635012874300),(151,92367097618472),(152,13577312605488510992425),(154,9335083949871146320036),(155,4169459613798484131888),(156,39881059119876561772067644528460365956),(159,1031425481885761669),(166,1157564209166721181),(169,574474000741979680196294533256),(183,11274493961),(187,9335174030110903541857),(197,591805464999363113123472277638),(214,6004316231099598000573751083728900),(223,9445872497403912134830),(229,138554573168781),(236,828762948898177174),(241,71939609694265668510605484),(258,1062975421308903557),(259,74962255937875507501408278),(260,9187518997881305768086),(268,8560320675683117465733),(271,125908712800453),(273,270242367599198216),(286,3837283093786361233416),(289,2039894),(302,463918592052871188),(311,1585329197751574557),(318,436899746759016496),(321,2515249074903823188994761794166790),(323,1441321209106374676),(332,103915996954781),(336,153934379556886),(345,105015642783903),(346,194070715285591),(347,828762948898046100),(349,1261030437598470149),(353,7895918115861831000198),(367,41875712476804072290849526162107039877),(371,2213847999418284015624),(375,224306412503116),(380,84631596599101415626055688),(383,9187518980837935972488),(385,139100570427549),(386,3800421121490753363990),(391,13577312602189103489072),(393,123625283092460842499850244),(397,1261055727171264537),(415,3837283093786361249800),(419,1017933926738911410),(433,1031427681043259561),(460,8301958157414907936913),(480,9445746397715199426717),(502,9187550532977523703905),(513,16980353230),(533,140754468380829),(541,8449626711987856973988),(542,626473226597592430477972045996),(543,1135039063399170237),(595,9663881225),(611,213856219611140),(616,222652312633348),(617,2515254027570674695224633979879428),(619,31435871731111196889497625),(621,3547445),(622,3547417),(625,2039832),(627,66528037576798),(630,3514649),(632,3547421),(639,3449129),(642,3547433),(643,217707194990636),(644,71939646596753318401589398),(645,222105241501740),(646,224854020571180),(650,1121496924677243028),(653,3547447),(661,3547457),(664,3318085),(667,3449161),(668,3481929),(669,3514697),(671,222657145061452),(673,66527433310268),(675,828761849185247365),(676,436900847076171798),(683,3837359667078345834504),(685,1153058409375260853),(686,1153060608666992797),(688,3383655),(690,463918594066292761),(697,3481969),(698,12101573076292473487368),(700,131956831232041),(729,2064437),(739,12101519014403300991001),(747,193520556679197),(762,2064485),(782,828761849185280148),(786,3383639),(787,3383607),(788,1071984270166614182),(789,1261055728110739476),(791,8560329705973257527465),(792,3514721),(794,6936804533563708219540),(800,1139511872942481555),(802,12147925126),(808,8781695141206178586793),(811,1153058409375244457),(813,1474661),(815,21476286524),(818,139100905971886),(819,77682818845547915690410132),(820,270242367599198228),(821,66523205148692),(823,828762948898160788),(825,139100905914525),(831,193521630584924),(833,7010591510958058078358),(834,1823973793681547270),(835,10920981455571303841800),(837,12819210398),(838,1474685),(840,1121523316177813670),(841,1040433780048076967),(842,1121500773102297238),(843,12101573072442370629657),(845,131956697014313),(846,9664471121),(848,141303955292272),(849,1121499673590669476),(850,75264155684703895750516887),(854,963857191877664901),(855,279249566853939220),(856,7342632904285098229892),(858,131957435981998),(865,1612398074985766950),(867,1044962122310688903),(868,1022420481855627428),(869,1022418282630906004),(870,1085494519158849702),(872,8523224525002509566087),(873,1135011021691650204),(874,8449437547608159715461),(875,1076461478293684399),(885,1153058409375260841),(886,1819630178901934133),(887,120960709066900),(892,10920940888539839766533),(895,990910128676315293),(896,7932955736241568268447),(900,1867862),(902,279256163923689480),(907,1261055726500126740),(909,1477290092405784584),(916,1867901),(922,131957436063918),(925,981886983952621719),(929,9445872513900143747292),(931,1540287703248216083),(934,25233924137),(935,8892375604550803300525),(937,1153058409979633848),(939,1085497268072390820),(943,100615985488004),(945,1139547611097505976),(946,1121527164602982497),(951,1126026915805282482),(959,9335137996365948010660),(962,13577312605488242360361),(968,1139547611097530552),(969,8523224525002509721750),(970,828761849185206425),(972,846777347407683732),(974,1044961022799282325),(982,1040457421293019305),(983,1121496924677243037),(985,131956831363177),(986,1860034479021023257),(988,3800466176179530096665),(989,544992731194376212),(992,1585335794821365789),(1003,11843201538727361036295),(1004,8412706204991989383300),(1005,117658348167263),(1006,1819630175345106985),(1007,8560118009301034123397),(1008,8560329705974398263431),(1009,1783478785128718412),(1013,10920940892388331913241),(1017,12987985065750416695304),(1019,1842020078028251140),(1021,1085497268072390852),(1024,132503634845865),(1025,8892375605650314879142),(1039,1867829),(1042,224857711657009),(1043,9334881263145949929620),(1044,1022421581367271574),(1046,1843320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728675,get4 s2728675 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728675 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6f40e3873500fd 0x1c032812d0362 0x4ac12483f500b6 0x43c00480150786) (w 0x3ac06080dd01c6 0x103c2088413012a 0x4e202dc02307ee 0xef41c983970776)) (q (w 0xf340ae835906ee 0x844087805b046a 0x254208840f07ee 0x19407180c1068a) (w 0x2420980eb01ba 0x16e05780070046 0x15cc042811d01b5 0x1ac26e85050a76))) (q (q (w 0xeec2c285830b02 0x12241de8393072e 0x574091835906ee 0x9fc11a8149079a) (w 0x103c1fb821100b6 0x3041a280950822 0x3ac06e806501c6 0x1c01180090826)) (q (w 0xbd42284007815e 0x2c0c483f50936 0x57411a81c9040a 0x8441e181b10366) (w 0x1c00a8023081e 0x13740b780fa8013 0x30424485850b4e 0x8c20983f701ce)))) (q (q (q (w 0x161408580b080b7 0xef41cb84890102 0xf34060835906ee 0x8d412a82f1064a) (w 0x9e410684510e6a 0xfd402d81b504ee 0x103c209841107ee 0x11e404a80150046)) (q (w 0x8d202dc3c30422 0x6240f182770212 0x8c004805b07ca 0x84423c8007002a) (w 0xd62004c2590786 0x113c10f82f70736 0x125c06481e3036e 0x11e400a8009092a))) (q (q (w 0x1852004c3c30422 0x2402dc0230822 0x187408f82308013 0x8441e184790012) (w 0x4ec1e04009802a 0xe64087406b824e 0xc041bb806b0e76 0x12fc21f81cb073a)) (q (w 0x4d413f80c10546 0xd0c10f822907ae 0x1ac006823480d7 0x6dc36b844f04b2) (w 0x8441e181e301ce 0x103c209841107ee 0x2404a80150046 0x423d85bc8013))))) (q (q (q (q (w 0x1a1438b406b8b6a 0x170c2d480d50a16 0x172a042c2bd03f6 0x214058c5f10636) (w 0x150c15e82af0372 0x18942c284dd0a56 0x165a042c4890af6 0x161429580850236)) (q (w 0x8d413f82930912 0xb2042c26d0292 0x4bc2e1402d83f6 0x137428280b1005a) (w 0x21401784890b0a 0x103c20983f70422 0x1ac00480950046 0x9fc103402d812a))) (q (q (w 0x16ec0658149046a 0x17cc2d185cd0246 0x10442078211005a 0xb604a80230826) (w 0x11ec30880110b9d 0x137410e83db078e 0x424485850a0a 0x170c34385f0805f)) (q (w 0x165c34385a080d7 0x9540b5806b005e 0x57c1848027008a 0x161428280950826) (w 0x3a400582050912 0xf0c20780070422 0xbe01183f7058e 0xfd2035c15d0875)))) (q (q (q (w 0x8c207818908a2 0x240da82f1002a 0x2161e182c700d6 0x3ec2cb81310b41) (w 0x160422184dd0ae6 0x92424483f50b0a 0x9c01780450182 0x109c184805b0566)) (q (w 0x57c10286d5005a 0x844042800b016a 0x8c207841307ee 0xb1c0358007002a) (w 0x6d422840278786 0x18543dd85a6805b 0xfd401680e70182 0x2fc05b800b0312))) (q (q (w 0x10441fb80270132 0x1c00a8023081e 0xf0c163806b05e2 0x17440088612802b) (w 0x161428284dd0bee 0xf6c1e386150912 0x103c20983f7043a 0x3940118411012a)) (q (w 0x4604a80230822 0x4412c80e10da1 0xa5400440118422 0x81416f82350872) (w 0x2c05f80b502be 0x8441e180150022 0x1e00380230822 0x3ca004c0bf0431)))))) (q (q (q (q (q (w 0x1540014011859e 0x5602a80c28007 0x1782011c1b10da5 0x12428340278902) (w 0xbac00982e8805b 0xbe1cf86fe8027 0x6a02dc0d10fad 0x5ac0a486910e36)) (q (w 0x14dc27f81970fd6 0xe3413e406b80aa 0x1ac2b840858522 0xcd43b284430f0a) (w 0x1552035c40b03f6 0xdc0c740038006 0xf6190803c812b 0x2c61e1840f0e9d))) (q (q (w 0x2d6364879d046d 0x2de10882590f29 0x2b605d80ad0015 0x94a05dc3af010d) (w 0x1a32061c037006a 0x35630b80cb800e 0x82206dc06b0b85 0x1eb403780dd8d4a)) (q (w 0x10441e1825f0306 0xac2ce85f101b6 0xdd41b6800701aa 0x17ac06a81770bd6) (w 0x17b401584c280df 0x32c1b885fe81ab 0x17b2065c5eb00de 0x32c1ba802b06e2)))) (q (q (q (w 0x17ac037800706da 0x18bc1b380dc800f 0x97c126825308ea 0x4da037c4190306) (w 0xac2f785f10802 0x10f2065c4c301aa 0x209c11783530376 0xdc40f684c30196)) (q (w 0x11b423a836d01ae 0x2a417886b50c5e 0x1bc152844303ce 0x106400386eb04be) (w 0x5a413986348197 0x38c046868b036e 0x68c0d480350016 0x1e4c0c180cb0fbe))) (q (q (w 0x79c35a862f08ea 0x97c20c800700de 0x48400f805c8197 0x40407081a90016) (w 0x17c08c80df01fe 0x18bc23a87930196 0x2a435a8735064a 0x10640c1825f03ce)) (q (w 0x1f4090405d80de 0x40435881a9003e 0x17c08c80df01fe 0x364357401f8306) (w 0xdc4261802b0b3a 0x7b403782a500bf 0x1dc01484190dd6 0x1e640b482ff00f2))))) (q (q (q (q (w 0x3c4090868b011a 0x1bc06b80c10d5a 0x187408b805e8053 0xacc3588019002e) (w 0x38c094812502a6 0x1bac0f680d70052 0xc8400f80c1054a 0x1041b382dd062e)) (q (w 0x5e20c825f00de 0x20432083710985 0x1904261401984be 0x5a400c83bf028a) (w 0x18c00580e30d16 0x7c00b87df0346 0x1bc375818304be 0xb74190831705e2))) (q (q (w 0x18a4020841906ce 0x60c02e86510a12 0x5e20c800704be 0x17aa00cc007004d) (w 0xdb42ee4017802e 0xac24285ee803f 0x1c240598090804f 0xaa00bc017000e)) (q (w 0x1c059837504ca 0x17a400b84150f22 0x9a00cc01f0032 0x10542ad85db000e) (w 0x6400b875304c2 0x1c32d8606803f 0xdb420a855b003e 0x176c2418019002e)))) (q (q (q (w 0x5c20a80190ab6 0x7e363800a8033 0x115435080070e51 0x184a003c0170032) (w 0x185a00bc60100d6 0x43200cc02b0d1a 0x1a6c2ba4027842a 0x180402a8613002e)) (q (w 0x82c2538222802f 0x5ac083402983da 0x1760d581a3008a 0x185c261828b0052) (w 0x169c068821d0056 0x7600e801e80bf 0x69c0d581bd0d25 0x8dc1098215003a))) (q (q (w 0x17c2ed86cb0466 0xdd40068007091e 0x195c00c401d8832 0x174420c8375003a) (w 0x761aa836d0bee 0xdb42fb83750031 0x182403385c68033 0x14e431382bf043e)) (q (w 0x3ec272805909d6 0x7e22480d100aa 0x6dc10984990edd 0x7c17987d90162) (w 0xfb40c5844b000a 0xdd42d381910472 0x10541b685f7000e 0x1fcc29f4005869a))))))) (q (q (q (q (q (q (w 0x182413f84050fba 0x1423a83c3046a 0x14a427585390156 0x3ec26e855f09da) (w 0xdd42d380d100aa 0x1c1b685f7001a 0x141d28360800b 0x13ac3128539002e)) (q (w 0x15406880fb09ca 0x7400c83750b4e 0x18041aa836d0bee 0x161b882bf000e) (w 0x1200bc0b30be9 0x64400b400586a2 0xac2fa40178c12 0x174420c83750cae))) (q (q (w 0x1400d8609002e 0x1d200bc243001a 0x6600680050036 0x6e109880100b9) (w 0x2c01481850345 0x8cc2a3827f015e 0x29a00dc01b045e 0x14a42af867f070e)) (q (w 0x26431584ed09ba 0x130c0a686670b62 0x442ed801b0c26 0x122c006800500be) (w 0xdc43008017091e 0x17dc1ba85a701a2 0x1600c800706da 0x176a003c3350209)))) (q (q (q (w 0xe1c2a44011817a 0x44407c4017874a 0x176a00cc52109ca 0x1a542ed401b84ca) (w 0x7e10a85da803b 0x176a014c0a1050d 0x8bc2ed402b82a2 0x17611985da80b3)) (q (w 0x176a02fc25b0bb5 0x8dc2ed4063846a 0x1ae05785da80cf 0x176a037c0bf0bb5) (w 0x95c2ed407582ae 0x1e610885da80ef 0x176a03ec2130bb5 0x5642ed40818526))) (q (q (w 0x2460ae85da811b 0x176a053c21d02c1 0x1a8c2ed40a9853a 0x2be14c85da8157) (w 0x176a059c5150bb5 0x19942ed40bd8ab6 0x32e15b85da817f 0x176a06ac6cb0bb5)) (q (w 0xfc2ed4097812e 0x36633785da807f 0x176a06dc7af0bb5 0xd8c2ed40dd8856) (w 0x38618185da81bf 0x176a072c2f90bb5 0x44c2ed40098012 0x32606485da81cf))))) (q (q (q (q (w 0x176a074c6450bb5 0x7642ed40eb827e 0xbe01785da81e3 0x176a05bc0b70bb5) (w 0x9c2ed40b5816a 0x2c605885da804f 0x1222079c0d507a9 0x10402140fb87fa)) (q (w 0x10c404883d88083 0x2463f085d08087 0x131a06fc0df0ba1 0xb9a062c0c5019a) (w 0xb0a025c0a30096 0xfc00e800b01c6 0x3360d585d0803b 0x1742046c08d0ba1))) (q (q (w 0x27c00a40e3834e 0x10842e840158cd6 0xae01585d0813f 0x174207fc41f0ba1) (w 0x104c2e84101883a 0x41e20b85d0820b 0x1742084c25f0ba1 0x80c2e8410b8416)) (q (w 0x43e10085d0821b 0x174203ac0750ba1 0x5ec2e8407780ee 0x44e0be85d08223) (w 0x174208bc17f0ba1 0x6042e8411982aa 0x6e00d85d08237 0x174208ec1a30ba1)))) (q (q (q (w 0x6942e8411f8342 0x48e0c8818c8243 0x192053c191014d 0x2341ea40658322) (w 0x40423241258202 0x36604680d8824f 0x472094c09f0f21 0x332095c24d01ae)) (q (w 0x44c01b81b70056 0x41c08b88028057 0x9601280a6806f 0x29e080808d07b1) (w 0xf4a015c02b0239 0x3c2083c4390232 0x3be03b811b01de 0xbba078c2a50dd9))) (q (q (w 0x35c08f4113904a 0x78409141178496 0x1f603e83468233 0x31407a84f50359) (w 0xec08c40c58df2 0x3d61b686148077 0xf4a08cc42d024d 0xacc3414105820a)) (q (w 0x11e1d78046824f 0x11b43bf802507a1 0x12dc20d842d0e86 0x41c0888126804b) (w 0xb2083c82904a6 0x3f40e882710116 0xa408a82bd00e6 0xa614480a10572)))))) (q (q (q (q (q (w 0x21c23b803b04a9 0xee099802d807a 0xa626d84f10051 0x33201dc0ed0075) (w 0x41201ec11d012a 0xad402b408b8786 0x13402487f70fc6 0xc141c580c7047a)) (q (w 0x12616883350142 0x16fa026c0c10111 0x1374014406980d2 0x1a2014c55f0a56) (w 0xa433f40698fb6 0x184c19a83fb0092 0x142d885a70c1a 0x180430a80f50bee))) (q (q (w 0xc3e0402980c2 0x17da001c38d0aae 0x52c025404981ea 0xa641680288097) (w 0x6fa044c0050c19 0x48204ac10f0ce6 0xe7c04a811f0922 0x29404c825c812b)) (q (w 0x31e068839f021e 0x31c08f848d0241 0x1140288595012a 0xcfc2df816b001a) (w 0xb44068800709ae 0x3d42fb808907f6 0x17ac19a86150052 0x46c05680a4800f)))) (q (q (q (w 0x14407185950222 0x3c2028c39f008a 0x14f426881070a56 0x28c04e80c1019e) (w 0x14411e833f05d6 0x34242860901fe 0xb44003810900d2 0x3d42fb808907f6)) (q (w 0x180419a86150052 0x138c30a40078c2e 0x222003c0070053 0x185407a85f70072) (w 0x184c0148601000e 0x1832003c61506e2 0x120c00340298aca 0xe60848492800f))) (q (q (w 0x1dfa028c0890c29 0xe7c40f874308da 0x27c30b800d0b62 0x3441828615000e) (w 0x17ac24180510092 0x1854003809f0072 0x1c22a861500a6 0x157414f80248073)) (q (w 0x10b430a84b7073e 0xc4c2994007800e 0x189429c87470026 0x12c07e84e509d6) (w 0xffc02a80a1090a 0x16ca009c28905a2 0x182400985b1000e 0x121402480510072))))) (q (q (q (q (w 0x1e23f861509c6 0x3dc0b582cd0d99 0x1fec0a482bf032a 0x154206842d0126) (w 0x4e3a685850a0a 0x1832012c2b30e01 0x17da01cc6090eae 0xdbc024c6170002)) (q (w 0x1c03e404b80c2 0xdc092821f036e 0x1c1e180b100da 0x14602585a6806f) (w 0x1dc07780e901b1 0x1861ab806280a7 0x7c01384a30edd 0x1c03084b2804f))) (q (q (w 0xc9c221811880c3 0xda416682e507be 0x11c03885610a76 0x3ec2df857b0b06) (w 0x43401c804f011e 0xb24030827f017e 0x29c2368475057e 0x10b408080370efe)) (q (w 0x1c1a0808d078e 0x9e0038026806f 0x22c013809101cd 0x2341fb87b30786) (w 0x20a013c0070682 0xc440f8800f0a62 0x16c4137807b061e 0x139c262837901ba)))) (q (q (q (w 0x121c1d88033066a 0x18c429d85850a56 0x12242c085730b06 0x1802007c0070c26) (w 0xf1c007803386d6 0x3e30b8037004e 0x3c2f5800700a5 0x630b80010bee)) (q (w 0x75c010807f028d 0x2c0328123012e 0xec01680410172 0xd041648047010e) (w 0x1e401282b301da 0x1b0c05d400f800e 0x5ac00786ef0806 0x1e41a080c9004a))) (q (q (w 0x1034244857b0ac2 0x314150400f800e 0x161428284dd0cd6 0x5b4003840d0912) (w 0x16fa010c3c70c1a 0x4c1d8804b001e 0x14433580990c2e 0x542d8400f8002)) (q (w 0x264031827f0152 0x183403c800f0cd6 0x4c010800d0bd6 0x1c00080510c2e) (w 0xc418884d2801f 0x19ac15084e70cfe 0xbc2d882bb0bae 0x184c34b8575057e)))))))) (q (q (q (q (q (q (w 0x137402a8617001e 0x160c318853b0b0a 0x420680510912 0x18540248033000e) (w 0x26a007c36d0003 0x18ac03984ed0716 0x114071401381a2 0x5626b833f02d6)) (q (w 0x8609383550085 0x96003801b0ec5 0x7405f81df0255 0x23403c80df01b2) (w 0x7600380ff0036 0x9405e80d30c19 0x1c00284b70836 0xfec19a8014804b))) (q (q (w 0x23400d80ff0c26 0xb4401280d10aca 0x742f54015800e 0x1c00d80ff0012) (w 0x14f426e80e4803b 0x17ac2df869700be 0x1ee400380550c26 0x940258015003a)) (q (w 0x17dc30b805105a2 0xdc43008001001e 0x4002860d0002 0x3e30a847b0003) (w 0x1c00f806b00b9 0x38c06b80c2802b 0x1c08d8077023a 0x7e1b6800e803b)))) (q (q (q (w 0x354163843f07a5 0x1c000849d01e6 0x7e00f85f6804b 0xaa013c4e3001d) (w 0x1c0578081021a 0x42c34e80848057 0x16c4011803d03da 0x424e86010056)) (q (w 0x2c1b880b5000a 0x3fc004808d002a 0x26003800f0036 0x13b401e85290cbd) (w 0x26400880f90046 0x12740688009004a 0x9fc00f80050002 0x3fc04680b5004e))) (q (q (w 0xae003800f0036 0xfec19a80030b55 0x2401285e50022 0xac2f185df05a2) (w 0x3fc05a8371004e 0x7c000808d0036 0xe003800f000a 0xc00780050051)) (q (w 0xe2f5801f004e 0x37c00a801d0015 0x17c03c80eb011a 0x82004c007001e) (w 0x2cc06d875f0046 0x1ee400685bf0156 0x2401385f7093a 0x1e4075841b06da))))) (q (q (q (q (w 0x4007800300be 0x3c002860d000e 0x3c07f8008803b 0x32c0a4804c8013) (w 0x1c02f80db0022 0x7ec19a80850b62 0x401380550c26 0x7400280090af2)) (q (w 0x1802000c00f0006 0x6000800f06e2 0x172001c00700b1 0x1c0334009800e) (w 0x46003806a801f 0x1e200ec00700dd 0x1c055401f800e 0x8e00380b28043))) (q (q (w 0xfa012c007017d 0x1c0654027800e 0xb600380b68057 0x6a017c00701c1) (w 0x1c03a401b800e 0x1e00380768063 0x2a019c2a5004d 0x22008c011003a)) (q (w 0x42004c01d0062 0x4a200ec2510236 0x9c00840318036 0x7c00e802a804f) (w 0xae0008608803b 0xac01bc47d0c29 0xae23e802a8073 0x6606887b50031)))) (q (q (q (w 0x14ac28d84dd0205 0xa0a01dc0d10abe 0xa34334803d80b6 0xcb4286811300f6) (w 0xa9c01d83b700ae 0x34400b80190556 0xf400940198716 0x641d983a700f6)) (q (w 0x4e06880170716 0xc0058035022d 0xe003801f002a 0x1e2d383750071) (w 0x734009803b0cfd 0x3c1b680250bee 0xdc4300802f0b62 0x90c01c400b8c2e))) (q (q (w 0x3440098072801f 0xcd40058099001e 0x18042d880310c26 0x6c30b8371005e) (w 0x12042f580070072 0x2e0008609001a 0x240118003004d 0x7c00d800d003a)) (q (w 0xda001c0390016 0x1c3848029000a 0x400185eb0c12 0x44019870c8003) (w 0x84011827f0132 0x169c02a802b0c2a 0x340008003005a 0x0)))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h63 h64 h106 h108 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2728675 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1214,(R u36 Z2659 36),(R (R Z4140 u63 63) u127 127)⟩,⟨Z403,(R u32 Z1501 32),(R u58 (R u57 Z2951 57) 58),Z403⟩,⟨(R u108 Z600 108),(R u101 Z1934 101),Z3512,(R u108 Z600 108)⟩,⟨Z970,Z2325,Z3862,Z970⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1309 u25 25) u28 28),Z2691,(R u65 Z68 65)⟩,⟨Z471,(R Z1547 u96 96),Z3192,Z471⟩,⟨(R Z747 u16 16),(R u101 Z1997 101),Z3614,(R Z747 u16 16)⟩,⟨Z1036,Z2379,Z3936,Z1036⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1366 u28 28) u59 59),(R Z2804 u117 117),(R u65 Z129 65)⟩,⟨Z512,(R u36 Z1724 36),(R (R Z3313 u96 96) u127 127),Z512⟩,⟨Z814,(R u121 (R u106 Z2093 106) 121),Z3665,Z814⟩,⟨(R u85 Z1107 85),Z2485,Z4017,(R u85 Z1107 85)⟩⟩,⟨⟨Z184,Z1430,Z2906,Z184⟩,⟨Z546,(R u36 Z1824 36),Z3395,Z546⟩,⟨(R Z930 u81 81),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3784,(R Z930 u81 81)⟩,⟨(R u85 Z1167 85),(R (R Z2618 u49 49) u59 59),Z4057,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1221,Z2665,(R (R Z4147 u63 63) u127 127)⟩,⟨(R u1 Z411 1),(R u32 Z1512 32),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R u1 Z411 1)⟩,⟨Z651,(R u101 Z1941 101),Z3522,Z651⟩,⟨Z982,Z2343,Z3868,Z982⟩⟩,⟨⟨(R u1 Z91 1),Z1325,Z2769,(R u1 Z91 1)⟩,⟨Z488,(R u32 Z1556 32),Z3199,Z488⟩,⟨Z762,(R u36 Z2016 36),Z3618,Z762⟩,⟨Z1040,Z2389,Z3943,Z1040⟩⟩,⟨⟨(R u36 Z150 36),Z1375,Z2838,(R u36 Z150 36)⟩,⟨Z517,(R u106 Z1758 106),Z3318,Z517⟩,⟨Z883,(R u121 Z2106 121),Z3716,Z883⟩,⟨(R u85 Z1111 85),Z2560,Z4027,(R u85 Z1111 85)⟩⟩,⟨⟨Z288,(R Z1441 u96 96),Z2910,Z288⟩,⟨Z555,(R (R u36 Z1842 36) u44 44),Z3434,Z555⟩,⟨(R Z934 u81 81),(R Z2222 u123 123),Z3816,(R Z934 u81 81)⟩,⟨(R u85 Z1171 85),Z2636,Z4063,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1265 121),Z2675,Z4163⟩,⟨(R u65 Z446 65),(R u32 Z1516 32),(R u108 Z3098 108),(R u65 Z446 65)⟩,⟨Z690,(R u37 Z1969 37),Z3564,Z690⟩,⟨Z989,(R u106 Z2361 106),Z3900,Z989⟩⟩,⟨⟨(R u1 Z103 1),(R Z1337 u122 122),Z2792,(R u1 Z103 1)⟩,⟨Z497,(R Z1579 u63 63),(R Z3207 u122 122),Z497⟩,⟨Z774,(R u36 Z2023 36),Z3639,Z774⟩,⟨(R u85 Z1060 85),Z2435,(R (R Z3960 u63 63) u127 127),(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1391 u123 123),(R (R Z2856 u117 117) u127 127),(R u36 Z159 36)⟩,⟨Z522,(R u36 Z1773 36),Z3325,Z522⟩,⟨Z920,(R u108 (R u106 Z2154 106) 108),Z3746,Z920⟩,⟨(R u21 Z1131 21),(R Z2588 u122 122),(R (R Z4033 u63 63) u127 127),(R u21 Z1131 21)⟩⟩,⟨⟨Z335,(R u21 Z1461 21),(R u121 Z2941 121),Z335⟩,⟨Z560,(R u101 Z1889 101),Z3458,Z560⟩,⟨Z954,(R u108 (R u106 Z2261 106) 108),Z3828,Z954⟩,⟨(R u32 Z1191 32),(R Z2644 u123 123),Z4129,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1277 121),Z2682,(R u65 Z63 65)⟩,⟨Z459,Z1543,(R u121 Z3150 121),Z459⟩,⟨Z719,(R u101 Z1986 101),Z3578,Z719⟩,⟨(R Z1015 u28 28),Z2370,Z3923,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),Z1341,Z2797,(R u65 Z118 65)⟩,⟨Z502,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3302,Z502⟩,⟨Z805,(R u36 Z2030 36),Z3656,Z805⟩,⟨(R u21 Z1077 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3977,(R u21 Z1077 21)⟩⟩,⟨⟨Z173,Z1423,(R Z2883 u64 64),Z173⟩,⟨Z532,Z1808,Z3337,Z532⟩,⟨Z924,(R (R u106 Z2168 106) u122 122),Z3761,Z924⟩,⟨(R u85 Z1157 85),(R Z2593 u122 122),Z4046,(R u85 Z1157 85)⟩⟩,⟨⟨Z396,(R u85 Z1488 85),(R (R (R u121 Z2945 121) u122 122) u123 123),Z396⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1905,Z3501,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R Z962 u17 17),(R u37 Z2278 37),Z3854,(R Z962 u17 17)⟩,⟨(R u32 Z1199 32),(R u36 Z2650 36),Z4134,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1215,Z2660,Z4144⟩,⟨Z404,(R u32 Z1503 32),(R u58 (R u57 Z2953 57) 58),Z404⟩,⟨Z645,(R u101 Z1937 101),Z3514,Z645⟩,⟨Z971,Z2329,Z3863,Z971⟩⟩,⟨⟨(R u65 Z69 65),Z1315,(R Z2696 u100 100),(R u65 Z69 65)⟩,⟨Z473,(R Z1550 u96 96),Z3193,Z473⟩,⟨(R Z749 u16 16),(R u101 Z1998 101),Z3615,(R Z749 u16 16)⟩,⟨Z1037,Z2382,Z3937,Z1037⟩⟩,⟨⟨(R u65 Z130 65),Z1369,Z2806,(R u65 Z130 65)⟩,⟨Z513,(R u36 Z1728 36),(R (R Z3314 u96 96) u127 127),Z513⟩,⟨Z818,(R u121 (R u106 Z2096 106) 121),Z3666,Z818⟩,⟨(R u85 Z1108 85),(R u121 Z2516 121),Z4024,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z189 u100 100),Z1434,Z2907,(R Z189 u100 100)⟩,⟨Z550,(R u36 Z1837 36),Z3412,Z550⟩,⟨(R Z931 u81 81),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3789,(R Z931 u81 81)⟩,⟨(R u85 Z1168 85),Z2623,Z4058,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1227,(R u36 Z2666 36),Z4150⟩,⟨(R u1 Z417 1),(R u32 Z1513 32),(R u108 Z3095 108),(R u1 Z417 1)⟩,⟨(R Z668 u69 69),Z1958,Z3524,(R Z668 u69 69)⟩,⟨(R Z983 u81 81),Z2344,Z3875,(R Z983 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),Z1328,(R Z2778 u53 53),(R u1 Z92 1)⟩,⟨Z491,(R u32 Z1558 32),Z3200,Z491⟩,⟨Z763,(R u36 Z2017 36),Z3619,Z763⟩,⟨Z1041,Z2395,Z3945,Z1041⟩⟩,⟨⟨Z155,Z1384,Z2839,Z155⟩,⟨Z519,(R (R Z1761 u97 97) u100 100),Z3319,Z519⟩,⟨Z897,(R u108 (R u106 Z2144 106) 108),Z3721,Z897⟩,⟨(R u85 Z1112 85),Z2577,Z4030,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1445 u96 96),Z2911,(R Z298 u69 69)⟩,⟨Z556,(R (R u36 Z1843 36) u44 44),Z3436,Z556⟩,⟨Z936,(R u108 (R u106 Z2250 106) 108),Z3818,Z936⟩,⟨Z1180,Z2639,(R (R Z4064 u63 63) u127 127),Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1268 121),Z2677,(R (R Z4164 u63 63) u127 127)⟩,⟨(R u65 Z447 65),Z1532,(R (R Z3100 u122 122) u123 123),(R u65 Z447 65)⟩,⟨Z691,(R u37 Z1972 37),Z3569,Z691⟩,⟨Z996,(R u106 Z2366 106),Z3914,Z996⟩⟩,⟨⟨(R u1 Z104 1),(R Z1338 u122 122),Z2793,(R u1 Z104 1)⟩,⟨(R u106 Z498 106),Z1591,(R Z3209 u122 122),(R u106 Z498 106)⟩,⟨Z775,Z2025,Z3641,Z775⟩,⟨(R u85 Z1062 85),Z2437,Z3964,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1392 u123 123),(R (R Z2858 u117 117) u127 127),(R u36 Z160 36)⟩,⟨Z525,(R u36 Z1774 36),Z3327,Z525⟩,⟨Z921,(R u108 (R u106 Z2156 106) 108),Z3756,Z921⟩,⟨(R u21 Z1142 21),(R Z2589 u122 122),Z4034,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z352 u69 69),(R u85 Z1475 85),(R u121 Z2942 121),(R Z352 u69 69)⟩,⟨Z565,(R u101 Z1891 101),Z3467,Z565⟩,⟨Z956,(R u108 (R u106 Z2262 106) 108),Z3829,Z956⟩,⟨(R u32 Z1193 32),(R Z2645 u123 123),Z4130,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1282 u81 81),Z2684,(R u65 Z64 65)⟩,⟨Z460,Z1544,(R (R Z3155 u117 117) u127 127),Z460⟩,⟨Z720,(R u101 Z1987 101),Z3579,Z720⟩,⟨Z1020,(R u106 Z2372 106),Z3924,Z1020⟩⟩,⟨⟨(R u65 Z126 65),Z1358,Z2798,(R u65 Z126 65)⟩,⟨(R u106 Z503 106),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3304,(R u106 Z503 106)⟩,⟨Z807,Z2045,Z3658,Z807⟩,⟨(R u85 Z1103 85),(R u108 Z2472 108),Z3978,(R u85 Z1103 85)⟩⟩,⟨⟨Z175,Z1424,(R Z2884 u64 64),Z175⟩,⟨Z539,Z1811,Z3339,Z539⟩,⟨Z925,Z2170,Z3762,Z925⟩,⟨(R u85 Z1158 85),Z2594,(R (R Z4049 u63 63) u127 127),(R u85 Z1158 85)⟩⟩,⟨⟨Z400,(R u85 Z1490 85),(R u58 (R u57 Z2947 57) 58),Z400⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1906 37),Z3505,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z967,(R u101 Z2310 101),Z3858,Z967⟩,⟨(R u32 Z1200 32),(R u36 Z2653 36),Z4137,(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1218,(R u36 Z2663 36),Z4145⟩,⟨Z405,(R u32 Z1504 32),(R u58 (R u57 Z2955 57) 58),Z405⟩,⟨Z647,(R u101 Z1938 101),Z3515,Z647⟩,⟨Z972,Z2332,Z3864,Z972⟩⟩,⟨⟨(R u65 Z71 65),Z1319,(R Z2698 u100 100),(R u65 Z71 65)⟩,⟨(R Z481 u42 42),Z1553,Z3194,(R Z481 u42 42)⟩,⟨Z756,(R u101 Z2000 101),Z3616,Z756⟩,⟨Z1038,Z2383,Z3938,Z1038⟩⟩,⟨⟨Z141,Z1372,(R (R Z2830 u53 53) u63 63),Z141⟩,⟨Z515,(R (R Z1737 u33 33) u42 42),(R (R Z3315 u96 96) u127 127),Z515⟩,⟨(R Z826 u96 96),(R u121 (R u106 Z2100 106) 121),Z3668,(R Z826 u96 96)⟩,⟨(R u85 Z1109 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4025,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z191 u100 100),Z1435,Z2908,(R Z191 u100 100)⟩,⟨Z551,(R (R u36 Z1839 36) u44 44),Z3432,Z551⟩,⟨(R Z932 u81 81),(R (R Z2195 u44 44) u59 59),Z3791,(R Z932 u81 81)⟩,⟨(R u85 Z1169 85),Z2627,Z4061,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1230 u96 96),(R u36 Z2667 36),(R (R Z4153 u63 63) u127 127)⟩,⟨(R u65 Z434 65),(R u32 Z1514 32),Z3096,(R u65 Z434 65)⟩,⟨(R Z670 u69 69),(R u37 Z1959 37),Z3525,(R Z670 u69 69)⟩,⟨(R Z985 u81 81),Z2345,Z3881,(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z100 1),Z1331,Z2790,(R u1 Z100 1)⟩,⟨(R u106 Z492 106),(R u32 Z1559 32),(R Z3205 u122 122),(R u106 Z492 106)⟩,⟨Z772,Z2019,Z3620,Z772⟩,⟨(R u21 Z1044 21),Z2421,Z3951,(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1389 u123 123),Z2842,(R u36 Z156 36)⟩,⟨Z520,Z1765,Z3321,Z520⟩,⟨Z898,(R u108 (R u106 Z2145 106) 108),Z3722,Z898⟩,⟨Z1129,Z2583,Z4031,Z1129⟩⟩,⟨⟨(R Z323 u5 5),Z1447,(R u121 Z2939 121),(R Z323 u5 5)⟩,⟨Z557,(R (R u36 Z1844 36) u44 44),Z3437,Z557⟩,⟨Z945,(R u108 (R u106 Z2252 106) 108),Z3820,Z945⟩,⟨Z1182,(R Z2641 u123 123),Z4124,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1271 121),Z2678,(R (R Z4166 u63 63) u127 127)⟩,⟨(R u65 Z449 65),Z1533,(R u121 Z3137 121),(R u65 Z449 65)⟩,⟨(R Z694 u16 16),(R u37 Z1974 37),Z3570,(R Z694 u16 16)⟩,⟨(R Z1013 u28 28),(R u106 Z2367 106),(R (R Z3917 u63 63) u127 127),(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1339 u122 122),Z2794,(R u65 Z116 65)⟩,⟨Z499,Z1596,(R Z3210 u122 122),Z499⟩,⟨Z776,(R u36 Z2028 36),Z3652,Z776⟩,⟨(R u85 Z1066 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3971,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z161 36),(R Z1393 u123 123),Z2859,(R u36 Z161 36)⟩,⟨Z530,Z1782,Z3328,Z530⟩,⟨Z922,(R u108 (R u106 Z2158 106) 108),Z3758,Z922⟩,⟨(R u21 Z1144 21),(R Z2591 u122 122),Z4040,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z379 u16 16),(R u85 Z1481 85),(R u121 Z2943 121),(R Z379 u16 16)⟩,⟨Z567,(R u101 Z1895 101),Z3488,Z567⟩,⟨(R Z957 u17 17),(R u108 (R u106 Z2265 106) 108),Z3830,(R Z957 u17 17)⟩,⟨(R u32 Z1196 32),(R Z2646 u123 123),Z4131,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1288,Z2686,(R u65 Z65 65)⟩,⟨Z462,Z1545,Z3158,Z462⟩,⟨Z722,(R u101 Z1995 101),Z3610,Z722⟩,⟨Z1023,(R u106 Z2373 106),Z3930,Z1023⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2802 u117 117),(R u65 Z127 65)⟩,⟨(R u106 Z504 106),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3307,(R u106 Z504 106)⟩,⟨Z808,Z2047,Z3660,Z808⟩,⟨(R u85 Z1104 85),(R u108 Z2474 108),Z3979,(R u85 Z1104 85)⟩⟩,⟨⟨Z178,Z1428,(R Z2885 u64 64),Z178⟩,⟨Z541,(R (R Z1813 u97 97) u100 100),Z3341,Z541⟩,⟨Z927,Z2188,Z3763,Z927⟩,⟨(R u85 Z1159 85),Z2613,Z4055,(R u85 Z1159 85)⟩⟩,⟨⟨Z401,(R u85 Z1493 85),(R u58 (R u57 Z2948 57) 58),Z401⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 Z1907 37),Z3506,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z968,(R u101 Z2316 101),Z3860,Z968⟩,⟨Z1201,(R u36 Z2655 36),Z4138,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1220,(R u36 Z2664 36),Z4146⟩,⟨(R u1 Z408 1),(R u32 Z1511 32),Z3052,(R u1 Z408 1)⟩,⟨Z648,(R u101 Z1939 101),Z3521,Z648⟩,⟨Z980,Z2333,Z3866,Z980⟩⟩,⟨⟨Z87,Z1322,Z2753,Z87⟩,⟨Z486,(R u32 Z1554 32),Z3198,Z486⟩,⟨Z757,Z2011,Z3617,Z757⟩,⟨Z1039,Z2387,(R (R Z3939 u63 63) u127 127),Z1039⟩⟩,⟨⟨Z149,Z1373,(R (R Z2832 u53 53) u63 63),Z149⟩,⟨Z516,(R u106 Z1755 106),Z3317,Z516⟩,⟨(R Z829 u96 96),(R u121 Z2102 121),Z3670,(R Z829 u96 96)⟩,⟨(R u85 Z1110 85),Z2541,Z4026,(R u85 Z1110 85)⟩⟩,⟨⟨Z287,Z1436,Z2909,Z287⟩,⟨Z554,(R (R u36 Z1840 36) u44 44),Z3433,Z554⟩,⟨(R Z933 u81 81),(R u108 Z2205 108),Z3792,(R Z933 u81 81)⟩,⟨(R u85 Z1170 85),Z2630,Z4062,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1232 u96 96),Z2674,Z4162⟩,⟨(R u65 Z443 65),(R u32 Z1515 32),(R u108 Z3097 108),(R u65 Z443 65)⟩,⟨Z671,(R u37 Z1960 37),Z3563,Z671⟩,⟨(R Z988 u81 81),(R Z2354 u42 42),Z3895,(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1336 u122 122),Z2791,(R u1 Z102 1)⟩,⟨(R u106 Z495 106),(R u32 Z1561 32),(R Z3206 u122 122),(R u106 Z495 106)⟩,⟨Z773,(R u36 Z2022 36),Z3632,Z773⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2426,Z3957,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1390 u123 123),Z2851,(R u36 Z157 36)⟩,⟨Z521,(R u36 Z1770 36),Z3322,Z521⟩,⟨(R Z908 u17 17),(R u106 Z2152 106),Z3724,(R Z908 u17 17)⟩,⟨(R u21 Z1130 21),Z2586,Z4032,(R u21 Z1130 21)⟩⟩,⟨⟨Z334,(R u21 Z1449 21),(R u121 Z2940 121),Z334⟩,⟨Z558,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3439,Z558⟩,⟨Z946,(R u108 (R u106 Z2253 106) 108),Z3823,Z946⟩,⟨(R u32 Z1187 32),(R Z2642 u123 123),Z4125,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1274 121),Z2680,(R (R Z4167 u63 63) u127 127)⟩,⟨Z455,Z1536,(R u121 Z3138 121),Z455⟩,⟨Z718,(R u101 Z1985 101),Z3572,Z718⟩,⟨(R Z1014 u28 28),(R u106 Z2368 106),Z3922,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1340 u122 122),Z2796,(R u65 Z117 65)⟩,⟨(R u106 Z501 106),(R (R Z1603 u96 96) u127 127),Z3301,(R u106 Z501 106)⟩,⟨Z804,(R u36 Z2029 36),Z3654,Z804⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3973,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z172,Z1422,(R Z2881 u64 64),Z172⟩,⟨Z531,Z1785,Z3335,Z531⟩,⟨Z923,(R u106 Z2161 106),Z3760,Z923⟩,⟨(R u85 Z1156 85),(R Z2592 u122 122),Z4041,(R u85 Z1156 85)⟩⟩,⟨⟨Z391,(R u85 Z1482 85),(R u121 Z2944 121),Z391⟩,⟨(R (R Z587 u16 16) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3500,(R (R Z587 u16 16) u44 44)⟩,⟨(R Z959 u17 17),(R u108 (R Z2274 u100 100) 108),Z3832,(R Z959 u17 17)⟩,⟨(R u32 Z1197 32),Z2647,(R (R Z4132 u63 63) u127 127),(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1305,Z2688,(R u65 Z67 65)⟩,⟨Z470,Z1546,Z3188,Z470⟩,⟨Z723,(R u101 Z1996 101),Z3613,Z723⟩,⟨Z1026,(R u106 Z2374 106),Z3931,Z1026⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2803 u117 117),(R u65 Z128 65)⟩,⟨(R u106 Z505 106),Z1712,(R (R Z3312 u96 96) u127 127),(R u106 Z505 106)⟩,⟨Z812,(R Z2058 u100 100),Z3663,Z812⟩,⟨(R u85 Z1106 85),(R u108 Z2480 108),(R (R Z3980 u63 63) u127 127),(R u85 Z1106 85)⟩⟩,⟨⟨Z181,Z1429,Z2887,Z181⟩,⟨Z544,(R (R Z1814 u97 97) u100 100),Z3388,Z544⟩,⟨Z929,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3764,Z929⟩,⟨(R u85 Z1166 85),(R (R Z2615 u49 49) u59 59),Z4056,(R u85 Z1166 85)⟩⟩,⟨⟨Z402,Z1500,(R u58 (R u57 Z2950 57) 58),Z402⟩,⟨(R u108 Z598 108),(R u37 Z1910 37),Z3510,(R u108 Z598 108)⟩,⟨Z969,(R u101 Z2322 101),Z3861,Z969⟩,⟨(R u32 Z1202 32),(R u36 Z2657 36),Z4139,(R u32 Z1202 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
