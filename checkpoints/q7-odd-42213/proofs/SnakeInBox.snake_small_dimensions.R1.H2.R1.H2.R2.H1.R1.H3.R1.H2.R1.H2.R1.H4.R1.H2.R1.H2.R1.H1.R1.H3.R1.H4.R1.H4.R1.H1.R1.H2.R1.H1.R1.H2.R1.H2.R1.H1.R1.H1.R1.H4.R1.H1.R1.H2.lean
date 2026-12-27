import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2742192 : Store4 := (node (node (node (node (node (lf 17314365444) (lf 1466419) (lf 6376104027) (lf 3178801)) (node (lf 12013707411) (lf 35738221977629) (lf 1876069) (lf 15771861020)) (node (lf 55528894275589) (lf 6778560517) (lf 13503584176538181550126) (lf 14362869824)) (node (lf 3288703013) (lf 14027448519) (lf 16846119099) (lf 3288703013))) (node (node (lf 2483200005) (lf 29140413874196) (lf 53332555702301) (lf 3244363)) (node (lf 117110136283269) (lf 103915996946589) (lf 1892455) (lf 1753251)) (node (lf 8412526037914533249156) (lf 1035941177349128326) (lf 62129789829200) (lf 15034122336)) (node (lf 1433647) (lf 5436448785) (lf 141304358985967) (lf 1433647))) (node (node (lf 13355835527) (lf 104465954169010) (lf 8523620447) (lf 3309935)) (node (lf 88521223397517) (lf 140200551866551) (lf 132506789404841) (lf 13087604776)) (node (lf 26940786663433) (lf 1695939) (lf 9445818463007429755056) (lf 139653010145376)) (node (lf 35737416622121) (lf 1728595) (lf 141303419248833) (lf 35737416622121))) (node (node (lf 112711552868493) (lf 4501284810151336230938) (lf 6510329936) (lf 126453501706256)) (node (lf 1335331) (lf 106115557171377) (lf 132507057823949) (lf 126455917625396)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 1728691) (lf 8560118009301034123400)) (node (lf 97318524493969) (lf 9003002018649834406084) (lf 3293461) (lf 97318524493969)))) (node (node (node (lf 1597573) (lf 12550840499) (lf 14967087323) (lf 3277107)) (node (lf 945853788618653843) (lf 4362575901) (lf 59380406698020) (lf 11275624488)) (node (lf 99517413531813) (lf 125907840311429) (lf 140203907735759) (lf 15772155968)) (node (lf 7315234853) (lf 13893165199) (lf 7315628093) (lf 7315234853))) (node (node (lf 10000343173) (lf 99517816152213) (lf 123709890978005) (lf 3227987)) (node (lf 163848) (lf 4362592315) (lf 531485236082262054) (lf 15302156388)) (node (lf 1324083581899038754) (lf 5436399625) (lf 141303419363565) (lf 16107864176)) (node (lf 4228243495) (lf 6510223377) (lf 140204578824415) (lf 4228243495))) (node (node (lf 73733) (lf 106115288719541) (lf 140202833862875) (lf 3219847)) (node (lf 8117414157133615890572) (lf 1144019321196298414) (lf 131957033566376) (lf 125355600674856)) (node (lf 26391030841352) (lf 1925339) (lf 1007667) (lf 139653278580836)) (node (lf 35737416605737) (lf 14295916691) (lf 3162371) (lf 35737416605737))) (node (node (lf 918828892453707908) (lf 12819325083) (lf 123709890961617) (lf 10469269532)) (node (lf 811043) (lf 7121298999747529801888) (lf 1080994218401956012) (lf 12886392896)) (node (lf 1342104577880981538) (lf 13758931085) (lf 16443416757) (lf 1342104577880981538)) (node (lf 132503030849681) (lf 9003002017000365523092) (lf 3227941) (lf 132503030849681)))) (node (node (node (lf 1335443) (lf 12550824083) (lf 14698569883) (lf 3227973)) (node (lf 3556941829) (lf 4094009373) (lf 128108474179749) (lf 1491107)) (node (lf 125906229469349) (lf 1026937276495052932) (lf 8855513644349823500462) (lf 1753283)) (node (lf 15906250925) (lf 8781650092566125265038) (lf 7248511036) (lf 15906250925))) (node (node (lf 13221601413) (lf 6936804533563976614036) (lf 123709890928797) (lf 3318163)) (node (lf 120409073885339) (lf 8523358271) (lf 131407143297191) (lf 1925283)) (node (lf 100616656707719) (lf 5369282568) (lf 141303419347177) (lf 15436791910)) (node (lf 12819243183) (lf 123709085573265) (lf 1153061709118554334) (lf 12819243183))) (node (node (lf 335881) (lf 105565532897448) (lf 140202699612375) (lf 98965710602256)) (node (lf 106113677893777) (lf 4362584124) (lf 2056427) (lf 139649252048936)) (node (lf 128104984289447) (lf 6241787981) (lf 2007267) (lf 16108052592)) (node (lf 35737416572945) (lf 8043744303020015894674) (lf 3252619) (lf 35737416572945))) (node (node (lf 113261375774854) (lf 9224227824150620029082) (lf 9445746397716005126304) (lf 12215091228)) (node (lf 1859747) (lf 9445602264933327044768) (lf 62129856897103) (lf 15033876576)) (node (lf 1925293) (lf 1695823) (lf 2056315) (lf 1925293)) (node (lf 106114751766673) (lf 122060287959250) (lf 3227943) (lf 106114751766673)))) (node (node (node (lf 1409359877) (lf 29140480991253) (lf 6510321755) (lf 3227975)) (node (lf 117110136283283) (lf 103916399665309) (lf 8707908163813707907236) (lf 1597603)) (node (lf 125906229436549) (lf 127008023109831) (lf 62129856946257) (lf 1925315)) (node (lf 12684992653) (lf 62128917192783) (lf 572024230805094462) (lf 12684992653))) (node (node (lf 9597689991) (lf 9002857884217955877012) (lf 69825498701915) (lf 3342701)) (node (lf 1286173) (lf 140200686117051) (lf 1071984270166769830) (lf 17046986878)) (node (lf 127005875364007) (lf 1695949) (lf 9445818464107210014896) (lf 125359358771296)) (node (lf 16040452263) (lf 132505178579089) (lf 1148555359906676926) (lf 16040452263))) (node (node (lf 42333143965709) (lf 4094124059) (lf 1843297) (lf 14228258832)) (node (lf 105563922071696) (lf 141300197744829) (lf 7584194605) (lf 14228553780)) (node (lf 6789194545579406164104) (lf 7315628109) (lf 2056403) (lf 6789194545579406164104)) (node (lf 91880723694654925561987088) (lf 134705007239381) (lf 3350935) (lf 91880723694654925561987088))) (node (node (lf 7674638247921714299016) (lf 4362575931) (lf 6913040483) (lf 14362574876)) (node (lf 29139809902597) (lf 1728707) (lf 69826438291535) (lf 16107618416)) (node (lf 1532067) (lf 5436465167) (lf 8523833435) (lf 1532067)) (node (lf 132504104607913) (lf 123709622509781) (lf 3195179) (lf 132504104607913))))) (node (node (node (node (lf 1106053) (lf 3959857203) (lf 6241869907) (lf 3211569)) (node (lf 14161191059) (lf 4362575925) (lf 59930162520101) (lf 131951865233436)) (node (lf 88253503491431971867082756) (lf 1459221259950268420) (lf 140203907735783) (lf 123158187999296)) (node (lf 4094042157) (lf 14966989007) (lf 1144052309766652090) (lf 4094042157))) (node (node (lf 4630683653) (lf 32988905898004) (lf 6510321693) (lf 3260747)) (node (lf 810733704834072708) (lf 864795044787617948) (lf 61029808365639) (lf 15033172003)) (node (lf 8412526040113556504708) (lf 1035945575395639430) (lf 62129789829168) (lf 15302557796)) (node (lf 3288719399) (lf 62128917192781) (lf 141304358985919) (lf 3288719399))) (node (node (lf 13356032135) (lf 101167352135846) (lf 8523604059) (lf 3342703)) (node (lf 8117288054694580748428) (lf 140200551833775) (lf 132506789388457) (lf 14228455464)) (node (lf 26940786647049) (lf 1794255) (lf 1007735) (lf 126459138850916)) (node (lf 26941189333009) (lf 22683533395) (lf 141304291786976) (lf 26941189333009))) (node (node (lf 95118293049477) (lf 12819341499) (lf 6510313552) (lf 15771762704)) (node (lf 303139) (lf 141300197728441) (lf 132507057823917) (lf 15772057652)) (node (lf 8560118009301034107016) (lf 14027432077) (lf 1126034062429536434) (lf 8560118009301034107016)) (node (lf 132503030849705) (lf 8117540287063797563540) (lf 3326229) (lf 132503030849705)))) (node (node (node (lf 1204359) (lf 12148170899) (lf 16846135515) (lf 3178813)) (node (lf 1220629) (lf 33538661785629) (lf 55531914428452) (lf 12080021539)) (node (lf 95119098552453) (lf 125908377182341) (lf 140203907735727) (lf 131954281152576)) (node (lf 7315365933) (lf 16040845519) (lf 8188166236) (lf 7315365933))) (node (node (lf 11074084997) (lf 103916265447589) (lf 123709890977949) (lf 3277139)) (node (lf 1269787) (lf 69823350956091) (lf 531481387455791142) (lf 15435874339)) (node (lf 1324114368627269666) (lf 5436383241) (lf 132507192107185) (lf 17047388286)) (node (lf 7449468967) (lf 7583965201) (lf 140204578824383) (lf 7449468967))) (node (node (lf 2751602697) (lf 101717107974313) (lf 123710025162959) (lf 9663963152)) (node (lf 516123) (lf 1581121) (lf 1941739) (lf 126455112319016)) (node (lf 26391030824968) (lf 1053962173398220994) (lf 811059) (lf 15772467302)) (node (lf 26941055115281) (lf 14698602707) (lf 3187075) (lf 26941055115281))) (node (node (lf 5301739535) (lf 16845889723) (lf 9445746397716005191888) (lf 10940022812)) (node (lf 1351843) (lf 9445602264933595545776) (lf 1067481769849749676) (lf 1597622)) (node (lf 1433773) (lf 15906611405) (lf 1040503) (lf 1433773)) (node (lf 106114751766697) (lf 9003002018649834291348) (lf 3309861) (lf 106114751766697)))) (node (node (node (lf 1597587) (lf 6863008549520194945170) (lf 16846119067) (lf 3293509)) (node (lf 1243022086335799300) (lf 95507501207548606221221916) (lf 130307497435301) (lf 12885426211)) (node (lf 125905424130181) (lf 1630279) (lf 9372026984762365821102) (lf 15033983072)) (node (lf 12684992677) (lf 1712209) (lf 2089087) (lf 12684992677))) (node (node (lf 11074183301) (lf 9002857885867424759972) (lf 123709890863261) (lf 3228003)) (node (lf 119857237680274) (lf 8523341883) (lf 1071984270166999238) (lf 16107044899)) (node (lf 127005875314855) (lf 5369266184) (lf 141303419314353) (lf 1925334)) (node (lf 16040468655) (lf 132505178595473) (lf 1153061709118554302) (lf 16040468655))) (node (node (lf 92918464454791) (lf 105565532881064) (lf 140202699579599) (lf 12214992912)) (node (lf 123705863938193) (lf 4362584112) (lf 1941613) (lf 12215287860)) (node (lf 128104984289445) (lf 7315529805) (lf 2007251) (lf 17047576702)) (node (lf 62126769446953) (lf 119311307530389) (lf 3260675) (lf 62126769446953))) (node (node (lf 360297316978098184) (lf 1548349) (lf 9445746397715736690848) (lf 105563585773596)) (node (lf 1351717) (lf 9445602263833815416992) (lf 62129856897071) (lf 15302312036)) (node (lf 1433763) (lf 5436465223) (lf 1040507) (lf 1433763)) (node (lf 132504104607917) (lf 118761685926086) (lf 3309863) (lf 132504104607917)))) (node (node (node (lf 2483101701) (lf 33538661720085) (lf 53332555816989) (lf 3342663)) (node (lf 99516339626117) (lf 106115557138605) (lf 9003056068993060733092) (lf 1736739)) (node (lf 6641602578041397330052) (lf 118211393151111) (lf 62129856946225) (lf 16107724912)) (node (lf 15906349229) (lf 53331750412305) (lf 572024230804963390) (lf 15906349229))) (node (node (lf 11208302727) (lf 9002857885867424645268) (lf 6510338139) (lf 3162479)) (node (lf 51131384569877) (lf 106115691372719) (lf 1071983720075411622) (lf 98967321215016)) (node (lf 127005875298439) (lf 1679555) (lf 8892402629997261095088) (lf 126458870415456)) (node (lf 16040583343) (lf 132506252353681) (lf 141304358904033) (lf 16040583343))) (node (node (lf 86321394720901) (lf 8254890043) (lf 53332690051153) (lf 14362476560)) (node (lf 123156108116112) (lf 106115691389105) (lf 7315693645) (lf 14362771508)) (node (lf 8560118009301034123428) (lf 3984911095072614285324) (lf 2056371) (lf 8560118009301034123428)) (node (lf 91882494582086001678942224) (lf 134704738771141) (lf 3178773) (lf 91882494582086001678942224))) (node (node (lf 7674638256168252850316) (lf 4094124085) (lf 1594330349893869602) (lf 123155772080156)) (node (lf 55528894308389) (lf 1859779) (lf 69826438291503) (lf 17047142526)) (node (lf 1925307) (lf 6375989319) (lf 8523833403) (lf 1925307)) (node (lf 132503030800529) (lf 15034163414) (lf 3244331) (lf 132503030800529))))) (node (node (node (node (lf 1204357) (lf 1378133375302656034) (lf 8255152219) (lf 3244337)) (node (lf 12013756563) (lf 35738221912093) (lf 59930162274341) (lf 139648446742556)) (node (lf 88255274378863047984037892) (lf 125908377247941) (lf 132507192058063) (lf 125357211287616)) (node (lf 7315267629) (lf 14966972615) (lf 8255283293) (lf 7315267629))) (node (node (lf 4630814725) (lf 101716973740197) (lf 6241755165) (lf 3293515)) (node (lf 954862087049461892) (lf 851282596235411612) (lf 61029808136231) (lf 15033720928)) (node (lf 1368103) (lf 5436399685) (lf 62129789599792) (lf 15436775526)) (node (lf 4228259887) (lf 53331750395921) (lf 141304358887615) (lf 4228259887))) (node (node (lf 1122313) (lf 104465954168998) (lf 8523604047) (lf 3252619)) (node (lf 8117414157133615939732) (lf 864796144299327662) (lf 128108541542568) (lf 14362673192)) (node (lf 26391030841380) (lf 1925327) (lf 974899) (lf 15772450916)) (node (lf 62125695688745) (lf 14430150867) (lf 141304291655872) (lf 62125695688745))) (node (node (lf 112710479093893) (lf 12685107355) (lf 123710025212121) (lf 131951059927056)) (node (lf 319523) (lf 141300197695665) (lf 132507057627309) (lf 131953475846196)) (node (lf 483373) (lf 14832738501) (lf 16443547861) (lf 483373)) (node (lf 106114751783057) (lf 9003002018649834406036) (lf 3178789) (lf 106114751783057)))) (node (node (node (lf 1335431) (lf 12550856883) (lf 16846151899) (lf 3350935)) (node (lf 1946329093) (lf 4094074925) (lf 59380406452260) (lf 12080930868)) (node (lf 125905692598437) (lf 954875284410613892) (lf 140203773452495) (lf 139650862661696)) (node (lf 11879686309) (lf 14966972559) (lf 8188166204) (lf 11879686309))) (node (node (lf 13221568645) (lf 103916265447573) (lf 121510733455517) (lf 3178845)) (node (lf 102814874558611) (lf 4362592303) (lf 531485236082032678) (lf 15436374118)) (node (lf 100617059377319) (lf 5369282628) (lf 141303419363561) (lf 15034138720)) (node (lf 7449600047) (lf 62128917192721) (lf 140204578693311) (lf 7449600047))) (node (node (lf 139273) (lf 106115288719529) (lf 140202833862871) (lf 10939924496)) (node (lf 778303) (lf 35738356260913) (lf 1958123) (lf 15771959336)) (node (lf 97318121824421) (lf 1679437) (lf 549504032302579762) (lf 131956831289446)) (node (lf 62125695672361) (lf 14430134419) (lf 3195139) (lf 62125695672361))) (node (node (lf 113809185431687) (lf 12550824091) (lf 8302034753247350751392) (lf 92369446043676)) (node (lf 1368227) (lf 9445602264933595545760) (lf 1957999) (lf 1736886)) (node (lf 1417379) (lf 15906480269) (lf 974951) (lf 1417379)) (node (lf 97318390276241) (lf 122610110881991) (lf 3326245) (lf 97318390276241)))) (node (node (node (lf 873787397950718084) (lf 1482805) (lf 9224371956933029675162) (lf 3342661)) (node (lf 99516339626131) (lf 106115557187765) (lf 9003074085041039229124) (lf 12886237248)) (node (lf 125906229502117) (lf 6912860231) (lf 9372022478413690945710) (lf 15302418532)) (node (lf 11611185293) (lf 6510223439) (lf 69826438225983) (lf 11611185293))) (node (node (lf 13221666949) (lf 9002857885867424759956) (lf 121510330736797) (lf 3178861)) (node (lf 119859250954395) (lf 8523341871) (lf 1071984270166999206) (lf 16107462768)) (node (lf 127004935774343) (lf 647245) (lf 132506789224625) (lf 16107880560)) (node (lf 12819226791) (lf 132506252353741) (lf 1153061709118423230) (lf 12819226791))) (node (node (lf 92918464454789) (lf 1531963) (lf 1144037465621479630) (lf 105562780467216)) (node (lf 123708011454621) (lf 4362567728) (lf 7584194661) (lf 105565196386356)) (node (lf 101716168319113) (lf 6241755205) (lf 2007219) (lf 139654083887216)) (node (lf 62125695639569) (lf 117112149942421) (lf 3293443) (lf 62125695639569))) (node (node (lf 6493974569610265067656) (lf 35738222026805) (lf 9445746396616225063072) (lf 13087506460)) (node (lf 29140078370853) (lf 1614019) (lf 69826572574799) (lf 15436529766)) (node (lf 1532079) (lf 6376005711) (lf 1007707) (lf 1532079)) (node (lf 132503030833297) (lf 122060287959238) (lf 3326247) (lf 132503030833297)))) (node (node (node (lf 4630585349) (lf 32988906012708) (lf 6241869853) (lf 3162443)) (node (lf 117108525670533) (lf 106115557138589) (lf 9003074083391570215076) (lf 1736867)) (node (lf 8412526040113757855906) (lf 127008023044231) (lf 62129856716849) (lf 17047249022)) (node (lf 15906218125) (lf 6510223437) (lf 572024230268092478) (lf 15906218125))) (node (node (lf 13355786375) (lf 105015777091751) (lf 69825498701903) (lf 3211631)) (node (lf 414364153013288980) (lf 140200686117047) (lf 132506789404901) (lf 12215189544)) (node (lf 8486285992611741450374) (lf 1794253) (lf 9445818464107209818288) (lf 15772418144)) (node (lf 16040452239) (lf 1080987069898670284) (lf 141304358904001) (lf 16040452239))) (node (node (lf 95118293082253) (lf 4228341811) (lf 53332622934096) (lf 123154966773776)) (node (lf 123158188531868) (lf 106115691323553) (lf 7315693613) (lf 123157382692916)) (node (lf 8560081976655523119240) (lf 14027432133) (lf 1859795) (lf 8560081976655523119240)) (node (lf 91882494649641645491191824) (lf 119311307415701) (lf 3227925) (lf 91882494649641645491191824))) (node (node (lf 7674638256168252850312) (lf 4094124061) (lf 15504023779) (lf 125354795368476)) (node (lf 55528088969221) (lf 1613893) (lf 13503521126143398363182) (lf 13087801408)) (node (lf 1053944579064430754) (lf 7449731143) (lf 17114816731) (lf 1053944579064430754)) (node (lf 132504104607889) (lf 15034163412) (lf 3309867) (lf 132504104607889))))) (node (node (node (node (lf 1335429) (lf 12282405043) (lf 6376087635) (lf 3326257)) (node (lf 14161240211) (lf 4362575917) (lf 59380406698052) (lf 11274616867)) (node (lf 88255274414894044026257412) (lf 117111747289221) (lf 132507192058031) (lf 126456722931776)) (node (lf 4094009381) (lf 16040714439) (lf 8255283261) (lf 4094009381))) (node (node (lf 9463472261) (lf 103915996995749) (lf 12839366271999406604316) (lf 3342667)) (node (lf 172041) (lf 1564735) (lf 531485236082262086) (lf 15301640227)) (node (lf 56628003282983) (lf 4765294601) (lf 62129655382064) (lf 1925332)) (node (lf 7449485359) (lf 7584096337) (lf 141304358756543) (lf 7449485359))) (node (node (lf 2751537157) (lf 104465887019174) (lf 123710025195735) (lf 3187075)) (node (lf 8117414155484147122316) (lf 1144019871287689390) (lf 131957033582760) (lf 123156577386536)) (node (lf 22542538801160) (lf 1794243) (lf 1007715) (lf 131956697071716)) (node (lf 62126769446959) (lf 14698586323) (lf 141303352131776) (lf 62126769446959))) (node (node (lf 112711552835717) (lf 16845873339) (lf 123710025212065) (lf 139647641436176)) (node (lf 417827) (lf 141300197695649) (lf 130307497500845) (lf 139650057355316)) (node (lf 385059) (lf 15906480325) (lf 16443547829) (lf 385059)) (node (lf 132504104607919) (lf 9002984002601856041108) (lf 3195173) (lf 132504104607919)))) (node (node (node (lf 1597575) (lf 12282388627) (lf 14967070875) (lf 3178821)) (node (lf 3557007381) (lf 4094074909) (lf 125909316706469) (lf 1490979)) (node (lf 99517145063557) (lf 1026932878448541828) (lf 140203773452463) (lf 1736899)) (node (lf 12685025453) (lf 16040714383) (lf 8188035132) (lf 12685025453))) (node (node (lf 11074117765) (lf 101716973625493) (lf 123709890928845) (lf 3277149)) (node (lf 120407060603027) (lf 69823350956079) (lf 128108608413863) (lf 1925155)) (node (lf 127005338443943) (lf 4698177544) (lf 132507192074417) (lf 15302574180)) (node (lf 11879702695) (lf 132506252353743) (lf 140203773386943) (lf 11879702695))) (node (node (lf 2751602697) (lf 106115288703145) (lf 140202833862863) (lf 92368640737296)) (node (lf 51681207468046) (lf 35738289143856) (lf 1925347) (lf 131952670539816)) (node (lf 101716168335525) (lf 5436448837) (lf 2056437) (lf 139653412798566)) (node (lf 62126769446957) (lf 14698569875) (lf 3227907) (lf 62126769446957))) (node (node (lf 113811198713999) (lf 16845856923) (lf 9445746397716005191840) (lf 98966515908636)) (node (lf 1466531) (lf 9445602264933595480224) (lf 69826572574823) (lf 1753270)) (node (lf 1532077) (lf 8707854109071898083468) (lf 8523800679) (lf 1532077)) (node (lf 132503030833321) (lf 999917878962176198) (lf 3211559) (lf 132503030833321)))) (node (node (node (lf 1089541) (lf 33538661834773) (lf 1810525) (lf 3211591)) (node (lf 117108525670547) (lf 106115557187741) (lf 9003074085041039229092) (lf 1597475)) (node (lf 125905692565637) (lf 179227241070663) (lf 1974385) (lf 15436636262)) (node (lf 15906218149) (lf 7583965263) (lf 572024230805094494) (lf 15906218149))) (node (node (lf 13221798021) (lf 9002839869819446395028) (lf 1826911) (lf 3309933)) (node (lf 119859250946194) (lf 106115691405495) (lf 1044962122311188646) (lf 17046683683)) (node (lf 100617059360903) (lf 181425459019852) (lf 9445818464107210014928) (lf 17047404670)) (node (lf 11745419407) (lf 123709085556881) (lf 1153061708313116862) (lf 11745419407))) (node (node (lf 92368171745412) (lf 4228358203) (lf 1144036915530088654) (lf 13087408144)) (node (lf 123708011454609) (lf 106115691421873) (lf 7584194637) (lf 13087703092)) (node (lf 128105521160357) (lf 7315497029) (lf 2056419) (lf 128105521160357)) (node (lf 62126769446929) (lf 121510599237829) (lf 3326211) (lf 62126769446929))) (node (node (lf 7674566190327676371080) (lf 35738222026781) (lf 1859683) (lf 14228357148)) (node (lf 55528357437477) (lf 1630403) (lf 69826572574767) (lf 1925302)) (node (lf 1925295) (lf 7449747535) (lf 1007675) (lf 1925295)) (node (lf 106114751733905) (lf 122060220809414) (lf 3162411) (lf 106114751733905)))) (node (node (node (lf 1409392645) (lf 32988906012692) (lf 6510321741) (lf 3195211)) (node (lf 117110136348821) (lf 106115557073053) (lf 9003074085041038983332) (lf 1753123)) (node (lf 8412490009117514285188) (lf 963883583311200390) (lf 62129722499121) (lf 1753300)) (node (lf 8707709976289488437388) (lf 7583965261) (lf 572022031244836926) (lf 8707709976289488437388))) (node (node (lf 11208351879) (lf 855785096552530086) (lf 6510338127) (lf 3285391)) (node (lf 88521223397525) (lf 140200686117039) (lf 128108608659625) (lf 105564391079976)) (node (lf 1384489) (lf 1925325) (lf 9445818464106941382832) (lf 131956428636256)) (node (lf 1450033) (lf 1008921229322190992) (lf 141304358772929) (lf 1450033))) (node (node (lf 112710479126669) (lf 8254906427) (lf 6510329948) (lf 125353990062096)) (node (lf 123158188531856) (lf 141300197744817) (lf 13429734148748914294828) (lf 125356405981236)) (node (lf 8560118005452542083208) (lf 14832771277) (lf 1859763) (lf 8560118005452542083208)) (node (lf 106114751783081) (lf 134705007206597) (lf 3277077) (lf 106114751783081))) (node (node (lf 7674638256168252833928) (lf 35738221977645) (lf 8634112179769926238370) (lf 126454307012636)) (node (lf 55528894341157) (lf 6778626117) (lf 13503584177088541343790) (lf 14228652096)) (node (lf 1417261) (lf 7449862223) (lf 17114816699) (lf 1417261)) (node (lf 8855234388183685070992) (lf 1794139) (lf 3326251) (lf 8855234388183685070992))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c611885550475 0x166a11dc2070481 0xafc0be47578ae6 0x107c22f42b98572) (w 0xda41b280c68eb3 0x12642a8849e8eb7 0x127e2af84b48933 0x16c23aec4ef0b31)) (q (w 0x99405b475f8ab2 0xf8a132c0c30192 0xf921f1c3eb0aa6 0x15cc2c743eb8ab2) (w 0x1d8e23c84a68ec3 0x165a3b2c6490c3d 0x1d140be47678ae6 0x1da607581090222))) (q (q (w 0x5f23b5c56b0b31 0xa9c169476d83d6 0x1dc62b5859a8edf 0xcdc2fe86310c49) (w 0x142c0be477382d2 0x4c41214775899a 0x26410582348eef 0x1dee15382408ef3)) (q (w 0x17fe0b485d90bfd 0x9023bec3c507c9 0x152c245477f841e 0x1e0e21b84608f03) (w 0x9123c2c18d02f9 0xb040be4787825a 0x1e2e23c848a8f13 0x90a3c6c5790b35)))) (q (q (q (w 0x17f40b4478f8ac2 0x1e46277859e8bfb 0x10523c9c3870a29 0xbc23cac3cf015e) (w 0x90c348479783f2 0x163a3ccc0ed01de 0x163a3cdc423051e 0x16042b1479d882e)) (q (w 0x1e86147821c8f3f 0x1d9619b87650c79 0x3cc0a247a389fa 0x1e9e17e832c8f4b) (w 0x173a3d4c2b105a5 0x42fd87ab8c8a 0x126c0cb84e88f5b 0x65c0b147af892a))) (q (q (w 0xfa20b1c4e90322 0x1eac31047b1882e 0x16323d5c3370002 0x151c24447b389a6) (w 0x1ede139858c8f6b 0x1da3dcc2730469 0x3ec245407780be 0x1ef622084608f77)) (q (w 0x2222ebc5d90bad 0x8342b145d98416 0x1f0607d81448f7f 0x162a3e1c20d02f9) (w 0xadc17647c58ae6 0x1bcc26a86f88f8f 0x1f2e1d384628f93 0x14e41c084e50695))))) (q (q (q (q (w 0x14da3e6c2f70a7e 0x5f20c8c53f0322 0xa0c16a47cf8afe 0x1f4e26c858c8fa3) (w 0x118a3eac3ad08c1 0x134c2c547d78726 0x17442e780008fb3 0x6d40d782ea8b9f)) (q (w 0x14fc1b084ea8ba3 0x9cc2c747db8a72 0x1e7e1e5879e8fbb 0x190a3efc051065d) (w 0x134c29d47e18bfe 0x1f961ab858a8fc7 0x9023f3c3930a75 0x1fa607681390f86))) (q (q (w 0x1b8a3f5c2070465 0x4bc0be47ed840e 0x1441d383308fdf 0x1fce0fb807e8fe3) (w 0x118a3d6c7ad02d1 0xbf424d47f58752 0x8442b147f781e6 0xe9c19647f98afe)) (q (w 0x17ee2fd81688ff7 0x121a3fec2a70b71 0x188419b47ff8a8e 0x200614a817c8c43) (w 0x200e150829902f9 0x15a402c0450151 0x64c11a48078056 0x21604282129013)))) (q (q (q (w 0x193a109c05d033d 0x2405c051009a 0x16ca2e4c5cb0b92 0x13443e745cb857a) (w 0x203621b845e8f9f 0x1f82407c20d04e1 0x166c0d684fd0556 0xc2c24d47e18b2e)) (q (w 0x204e26a858a9023 0x51a40ac0910151 0x17403d481781f6 0x206e2a4858e9033) (w 0x22c1f4481d843e 0x83c2b1481f843e 0xf141f848218792 0x9bc13685629047))) (q (q (w 0x1364146858c84df 0x200614d8800904b 0x125a413c4f70b2d 0xf8a414c49b06ce) (w 0xf141f3482b85fa 0x20be14482d4905b 0x20c6110854b0911 0x20ce29f83610a71)) (q (w 0x5220dbc1b700e1 0x794400483580a2 0xae241bc2f105da 0x20e617682f303e2) (w 0x5f241dc4ef0b2d 0x63c0ff483d8a1e 0x6ce17882ed0366 0x31a41fc44b07dd)))))) (q (q (q (q (q (w 0x5bc03380b7053e 0xbc406a82a49083 0xaf422685b49087 0xa5c14f817c908b) (w 0x212617e849c908f 0x90a425c4790951 0xe1c289484d8086 0x13e427d8772909f)) (q (w 0x214e23e84b490a3 0xbc242ac4ef0951 0xaec423485783ce 0x1f1a42cc2f105e6) (w 0x7cc0f3817d108e 0x151c25347c790b2 0x21761d7847290b7 0x217e1d7844b08e5))) (q (q (w 0x2186223842b08dd 0x12ea431c4d50b19 0x13b42d848658626 0x21a620b83e290cf) (w 0xbc2435c3ab0665 0x7cc0be486d835e 0xbb417982b70576 0x21c609c823e90df)) (q (w 0x5f2439c4ed094d 0x15ac3ab4875856e 0x21e615e823e90ef 0x211243dc3f91045) (w 0x15ac3c848458b7e 0x6c60d887848f23 0xcc23c2c03d096d 0x10dc43b487d8626)))) (q (q (q (w 0x2206277876690ff 0x2441c4bb098d 0x12f425b45d78bae 0x13c199488588fa) (w 0x22260f38800910f 0x8fa445c3ab0a4d 0x172a436c2bb10da 0x4ec12145cb8a9e)) (q (w 0xbc415d8800911b 0x98c163488f85e6 0x1e2616187889123 0x224e2b38119046d) (w 0x90a44ac1b9047d 0x225e103823b036a 0x224244cc4d30a79 0x21da448c23b112e))) (q (q (w 0x227621b889b854e 0xfc2404c809046d 0x99c2b1489f889a 0x22863c4823a84cf) (w 0x12aa451c02f0191 0x224411a48a588f2 0xaf411d4891840e 0x22a63e785b2914f)) (q (w 0xa960b581750549 0x12ca455c55b0b65 0x142c3e748ad88fa 0x21ba457c5b70b6a) (w 0xbca437c88f1112 0x1272444c29b03e6 0x65408f488f8aae 0xfc0db48b1805e))))) (q (q (q (q (w 0x6de07588b0807f 0x14522c1c4d10b05 0x13342884515899a 0xc8617b83208a23) (w 0xc7a23fc2fb08fd 0xbe41e8431f85ee 0xc3617a830c87a3 0xc42187c2f5061d)) (q (w 0x3b409e431185ea 0xc8e17b8322827b 0x13a2289c4cd0a25 0x132c27544e98996) (w 0x47e075811e89d7 0x48208dc0eb0235 0x3ac091412181d6 0x476075811c8247))) (q (q (w 0x2123c9c4cd0f25 0x924453408584da 0x6c607581b084db 0x4a2427c4cd109d) (w 0x394095412981ca 0x81607382048257 0x412081c0e30205 0x38c083410581c6)) (q (w 0x20462b28810820f 0x58a3e6c1710f99 0x108c22f41638996 0x210619e8840914f) (w 0x22eac5d50001 0x174c00045cd8b9a 0x174e2fb81688003 0x8120b4c5f902d1)))) (q (q (q (w 0x187419b42058c12 0x17e630f83368bef 0xcda304c623066d 0x189c19b461d8c4a) (w 0x187e31483c2866f 0x11ea1e1c62b0785 0x191c31d447b8c66 0x174e32385d28c47)) (q (w 0x179a2fbc6470bed 0x19242e645e78c92 0x5a632481688b9b 0x17722fcc6490bf1) (w 0x19142f445dd8c8a 0x17c632285f08bd3 0x1862308c6450c21 0x191430f46198c8a))) (q (q (w 0x11ee322847a8c3f 0x1822000c63f0001 0x18c42f046098c7e 0x184e31886128bc3) (w 0x18722eac6310ba9 0x18342f6461d8c62 0x17d630685f48bdb 0x181a2f1c60d0bc5)) (q (w 0x1c6400a46078c1a 0xd061a080148c1b 0x5217cc2f90029 0x1a5c00a42f585ea) (w 0xbde17b80148c4b 0x5217dc2fb0029 0xd1c00a433b8676 0x189e3608014868f))))))) (q (q (q (q (q (q (w 0x52314c7150029 0x1bf400a462b8e1e 0x18ce38e80148c63 0x5231dc71b0029) (w 0x1bac00a463f8e22 0x191e38b80148c8b 0x52324c7130029 0x195c00a46978dae)) (q (w 0x5633a80148caf 0xd2a009c0130695 0x241a546758d32 0x3e007834a8013) (w 0x18321a5c6b10ce9 0x3c423f460d8d62 0x216077808488ff 0xbea312c0e10c49))) (q (q (w 0x3a423d42fb81e2 0x189e344862688f7 0x18aa314c6a90c51 0x1a54318462b8d3a) (w 0x18ce35c86328c63 0x18fa31dc6b50c75 0x1a44322463f8d42 0x191e35686468c8b)) (q (w 0x1a5a324c6a50c91 0x193432b46758d1a 0x5633580148c9b 0x210232bc7e90489) (w 0x3ec4184697800a 0x1b0607d848c8d33 0x1b5e07d87810439 0x3e4375c2030f59)))) (q (q (q (w 0x12da37ec223043e 0xa8c11a470f8266 0xa8e2ad857f1012 0xb42388c7890481) (w 0x135444547138562 0x1c4a38bc1d70e2b 0x140c29c47198502 0xe841ad471b8982)) (q (w 0x136c21282ff00b2 0x1b9427786e080b3 0xe86087823686b7 0x19ba151c54f0545) (w 0x127a38ec2830512 0x121a3f4c5030982 0x4cc25a484185fa 0x52a459c5031163))) (q (q (w 0x22de0ea88b58096 0x21d245cc0fb0439 0xbcc17681e503e2 0x22ee17e83e890eb) (w 0x22f643185491171 0x162a45fc0330465 0xcca460c4890a8e 0xe8c23148c3874e)) (q (w 0x231e21b83f6918b 0x5f23d6c1270f59 0x117a0f8c1f103ca 0x10e43c648c98882) (w 0xe641d183368f1b 0x25604a862a8747 0xe8c21c85790b2d 0x15ec2ff45798a3a))))) (q (q (q (q (w 0x1e3428e83a30b32 0x233604680a89197 0x1ea2467c43b08bd 0x74c16a48d183a6) (w 0x394071814491a7 0x194c068867091ab 0x514092824291af 0x81c12487eb01e6)) (q (w 0x236e21c845e91b3 0x8e246ec2490fd5 0x177a46fc08b01e6 0x106c46d45df8002) (w 0x238604f83e491b7 0x2400780130c61 0x52c242852691c7 0x239602883a70666))) (q (q (w 0x1d4c004800f0c65 0x23a6124824091cf 0x1104475c2b30b35 0x122435348ed8af6) (w 0x1482477c0e301d2 0x97c2ff48f186fe 0x14742bc88cb0b2e 0x97e2b5844108c2)) (q (w 0xbf42bcc08b0f61 0xe9c19980a908c6 0x11042cb47b180a2 0x23ce26a84869197) (w 0x1ef428f88ef04bd 0x218a12fc1cd038a 0x23de39188f58ae6 0x15d412d85ff0745)))) (q (q (q (w 0x96e2c8858b08c6 0x97c376826d0e55 0xe8e21f846084bf 0x97e0e9825f0dfd) (w 0x97e12f88e50e45 0xda4018c031061d 0x27c06483e911f3 0x15a43d848fb8ad2)) (q (w 0x147c23147b1878a 0x1ec412f425b84b6 0x1ec62bb858e84bf 0x158447d48fd84fa) (w 0x34406481b70472 0x19e42b4809f053a 0x96c20b84230e3e 0x7140e6865b0e02))) (q (q (w 0x1a7c09f81d503a6 0x96e12f872f11ca 0x97e0d281a70b31 0x23960d281a70b3d) (w 0x94247fc08b0151 0x24061188239040e 0x18060ee85d30c01 0x240e10382490469)) (q (w 0x22ba482c0230151 0x92415e82eb0536 0x10ec3d549078b7a 0x242630383368f57) (w 0x51a485c0fd028d 0x1642486c0e501c6 0x244626e890f8306 0x1ec2486c0511219)))))) (q (q (q (q (q (w 0x10ec2fc491384f2 0x180c2bb858b09b6 0xdd448881dd0c02 0x3f42e7491588c6) (w 0x10ec3108051028e 0x162a48bc46306ea 0x246626d834f0ffe 0x246448a81a3122d)) (q (w 0x1dca48ac90d08c6 0x24641ba89178876 0x243448dc91308c6 0x245648889150382) (w 0x24522efc5df0125 0x245612d84630752 0x117a48ec0f31201 0x68c4254915922a))) (q (q (w 0x11e4244491f834e 0xdec1bf84a69243 0x249602880a89247 0x1812482c0471209) (w 0x140c29f49278b9e 0x24ae23c84869253 0x1882496c051028d 0xaf4175492f872a)) (q (w 0xd541ac848c9263 0x24d628185b69267 0x33a49bc3c507d1 0x17ec15482d104b2) (w 0x15b445240cf8b9e 0x2296028833084b3 0x10f423083770b2d 0x13740c1858c9273)))) (q (q (q (w 0x24f615582d09277 0x15a41e2809f1175 0x3a434d86690916 0x121419948bb81c6) (w 0x1614241854c927f 0x16163ff858c8907 0x2a23ffc20711d1 0x22ec10a88e98bbe)) (q (w 0x3f40a184170846 0x33c1bc84608287 0x33e2eb8337087e 0x23821bcc03705e9) (w 0x107c0674941878a 0x105c21188bb0832 0x17bc1548168819f 0x11e42c4812b05a2))) (q (q (w 0x24140a3848b091a 0x108c45d80cf008e 0xaa416840cf882e 0x724067494384f2) (w 0x33e48a81430382 0x22ec10a85df1249 0x7742f88604928b 0x68c23c81850256)) (q (w 0x24140a3848b091a 0x1ca0eec945008e 0x17bc2fc839b00d6 0x241424584790256) (w 0x51c05485df003e 0x8540ee804b0386 0xea4199401f9176 0x13743da893a80d7))))) (q (q (q (q (w 0x50c067801e80e7 0x105c20f84190846 0x115200fc25b122a 0x81c12383f70b4a) (w 0x131437985410a76 0xce419e8367024a 0xc5c18781470942 0x177c30c80170042)) (q (w 0xe5418980a90c42 0x144199832f0726 0xf1404f893705fa 0x108c391867d0ad2) (w 0x85422c841f0832 0x1d1c35381bf027e 0x33e20b825b003e 0xe7419789050605))) (q (q (w 0xf141fb831300a2 0x24142eb41438e46 0xc4c30a8051065e 0xf1435383f70286) (w 0x840a341438e46 0x118c21b814283bb 0x3c314414388be 0x50a2d2c0090026)) (q (w 0x162a00fc01f019e 0x61448740cf89be 0x16e428185c68287 0xbf449b46058b6a) (w 0x3f4023814a9177 0x243e2b6884a920b 0x21da474c8d511d1 0x14447449158882)))) (q (q (q (w 0x7c10a8423120a 0x52c045891c91d3 0x27c1f4491d8152 0x3ac1bc493b878a) (w 0x251621b83f486f3 0x238a48ec13f1239 0x10ec31048e38e12 0xcdc26e85fe928f)) (q (w 0x251618989449293 0x1d524a5c5710b71 0x1eaa4a6c66703fa 0x117c1ba890511aa) (w 0x23a400f84631232 0x23562bd85988f57 0x1554474c125048d 0xa9c48e81490de6))) (q (q (w 0xb4c16a827300a2 0x24763d58705003e 0x1bca4a7c26d0de5 0x15a433e829d11b2) (w 0x254621188c891b3 0x18dc26f48d991b2 0x25561a989538c3a 0x253c3a488d90e45)) (q (w 0x253e32184fc91b3 0x7c3d588d91239 0x1eae1a98772803f 0x185c092890b0b99) (w 0x128428183170976 0x15d42c748d98626 0x175c13983370836 0x3cc07e89010bbe)))))))) (q (q (q (q (q (q (q (w 0x236439884790916 0xcbc1998373073a 0xf8c1f282fd0aba 0x1cd409f82150ad2) (w 0xcda20dc08b0d3e 0x23662ef85d711b6 0x151c23c84410fc1 0x3f4482848b0392)) (q (w 0x15ac1b9839d11b2 0xbf439b832f0666 0x22c38f83e30836 0x11641fd80510152) (w 0x1c0434f825b042a 0xfa212dc01f0e5e 0xfee2ae84771082 0x117c0e081c91235))) (q (q (w 0x6a43d289008837 0xa1c33c891b013e 0xb54169882f04e6 0x9e449e441b8836) (w 0x7040e485fc8f4b 0x210615782d28fc3 0x236628381390969 0x117c34f813f0835)) (q (w 0x96c20b85690e02 0x7c38f801f0e5e 0x27c48186ee84b7 0x15a42118679053a) (w 0x9b4377441b8e3e 0x241c0f988ae920b 0x18fa483c5bd057a 0x1ccc0098009001e)))) (q (q (q (w 0x1cdc20d88c89217 0x7e00f825b120a 0xab412dc9130ee5 0x24162ab85b88837) (w 0x167248dc3c507ed 0x22ba2cec59f0a86 0x22a22cfc5bd0572 0x16f40f981e70572)) (q (w 0x2476180832e9153 0x15a414e809f1205 0x255e18983f4927b 0xc3a4acc2a705d5) (w 0x256e1f283e706ca 0x117a4aec0050132 0x3c1bc495f86ea 0xd94004830e92c3))) (q (q (w 0x18724b1c3e507ce 0x18824b2c43d0872 0x239a4b3c43d0872 0x149a473c7530026) (w 0x105c22f496989aa 0xe961d2846292d7 0x25b60f981e702f9 0x1d4a4b7c3a908c1)) (q (w 0x8ca4b8c4d10b62 0x25c24b9c0ef01d6 0x156c11b4971899a 0x25de18983f692eb) (w 0x25e604f80a10029 0xb524bdc09905ed 0x2644bc497d850e 0x25fe267847e92f3))))) (q (q (q (q (w 0x160a45fc8bf0469 0xf3417c49818816 0x261628585b29307 0x8d24c3c5710b1d) (w 0x14ea4c4c09f1006 0x6341ae85630b42 0x47c187847709a6 0x3cc01b848b091a)) (q (w 0x24240ed498b85fa 0xcb4230804d06f6 0x137429d83930666 0x68428581bf09a6) (w 0x9cc40182d50b0a 0x27c17e898b1202 0x1b3435f866d1276 0x145c103824b0d12))) (q (q (w 0x106420f8423082e 0x262e22c83fd078a 0xcb4230837b0ee5 0xb541688393034a) (w 0x134c26e85890a76 0x16e24c6c419083e 0xfb42ad8209058a 0x12d42598239025e)) (q (w 0x263424683fb01e6 0x116406f81fb1286 0xbf404f868f0dd2 0x105c21186711276) (w 0x13403540df8a06 0x129c18a877280d7 0x263416a84ed123e 0x11e424384dd0b12)))) (q (q (q (w 0x37c4a186f50ada 0xf1420c841f11f6 0x24ec17e868f0dd2 0x7ec20b84230ce2) (w 0xcb41bd846081bf 0x180c1c985f907f7 0x134c26e81db0a76 0xb542c281a10a16)) (q (w 0x7ec06f82731006 0x24ec17e806b0ca6 0x1ba434886f70ce2 0x105c28b898b0d7a) (w 0xff420c841f0846 0x92c37940df88b2 0x2504336498b8d92 0x2504376498d8d86))) (q (q (w 0x37c4c6824b0ce2 0x37e4c584170846 0x163c3c4850b1295 0x250613982a11006) (w 0x14ec48785030d95 0xb4c0df81a3034e 0x1a1c21d8773055a 0x230426984dd131b)) (q (w 0x27c4a0890101e6 0x1afc48986cd0d12 0x134c4c6498f886e 0x20bc14489110b22) (w 0x118c1c9845f1226 0x19b44c786c2931b 0xe4c1ca839d131a 0x92c35f846308be)))))) (q (q (q (q (q (w 0x84c0be498d803e 0x25fc2b18209044a 0x142c28185a11006 0x17b408142138a76) (w 0x61c24383370602 0x23042c885470aea 0x247c48b42258b16 0x244c3478671105e)) (q (w 0x237a2d0c56d08be 0x84c24580a90ac2 0x168440183250652 0x1bd42b68479094e) (w 0x14ec276850b0a06 0x7ec11284d309ba 0xea41ca839d0ca6 0x1a4437b84630726))) (q (q (w 0x37c4c686bd0dd2 0x11642e285c7042a 0xfea06fc01f1316 0x6940ed4213872a) (w 0x13742c482d505a2 0x3cc139890087f7 0x181c1fd848d0b0a 0xbf40358213066e)) (q (w 0x1b0c336809f1276 0x105c211841f0832 0x24c05448df8d7e 0x175a48bc3010656) (w 0xcba4c6c6870092 0x185c48b898d062e 0x10ec19b85f90bc6 0x7c1ce8395042a)))) (q (q (q (w 0x237c22f84630172 0x1dca4c6c01f0a2e 0xa24168843b034a 0x13744c6866d105e) (w 0x117c1ca839d044a 0x128446f891308c6 0x92c34386bf098a 0x263628b801f042a)) (q (w 0x247c2a6840704b5 0xa9c16882d30b0e 0x11e4100855b0b72 0x1f722c3c4dd086e) (w 0x161c2b182390ae2 0x1bb42d083c5013e 0xe541ce822509ba 0x1a3c10a846308be))) (q (q (w 0x181c1fd45878ada 0x1ac1098487066e 0x1bb4338893b05fa 0x105c211841f0832) (w 0x25fc37a84790b0e 0x1af437484c102ae 0x171406f852d131a 0x262c22c85c70a2e)) (q (w 0x24444be40df803e 0x161e14382d08a5b 0x121a2d0c91f05a5 0x8923eec2ff09b6) (w 0x245c24349119292 0x188430185dd07f6 0x106420f84230bf2 0x12408149498752))))) (q (q (q (q (w 0x1614246832f050e 0x12cc1fd89170626 0x11dc30185dd0bd2 0x108c4a485f90c42) (w 0x140c1d48419083e 0xd9c187498b8a2e 0x19fc49d8724931b 0x26461ca83a2931f)) (q (w 0x11824c9c3170659 0x257c23149959246 0xddc1b984a692bf 0x1b0a4cac99506e7) (w 0x10ec48881a11312 0x118c22f839d072a 0x1a2410a88df1286 0x1af410386870d9a))) (q (q (w 0x171c06f86c90a2e 0x244246fc01f08b2 0x6942ba84db072a 0x23f42c7859108c6) (w 0x108c144882f05a2 0x1b2446f866d1223 0x237e00f82150d0e 0x7ec169864b0835)) (q (w 0x894269853b037e 0x130448c83930752 0x262220dc43b0a06 0x1bd43a58725040e) (w 0x69c0d18973121e 0xab416882d304e6 0x243a12dc25b0342 0x3940b386ab09fe)))) (q (q (q (w 0x10ec30e864104b6 0x59e22f89190a5a 0x59a12dc2010a99 0x854296845f0836) (w 0xdd42c98517003e 0x22820b3c45f08c6 0x2504450c7eb0212 0x1d14354845f086e)) (q (w 0x262a0b3c1670de6 0x1ee42c249198982 0x245c1fd8207013e 0x178c30386f50e4a) (w 0x8544a4833708f2 0xea420c841f0172 0x4b4161823e87f7 0xfea2f1c2071312))) (q (q (w 0x145c10a83951232 0x181e099824287f7 0x24ec37687b9840e 0x245e250899305fa) (w 0x263c4a0c2fd1325 0x168615685a092e7 0x4a4425498b8ada 0x25cc2b6898b09fe)) (q (w 0x17d43208617122e 0x145c19b861d0bf2 0x118421f80b90b26 0x107c20b801f07f6) (w 0x1bca0b3c1670832 0x1aa43a287230bc6 0x9c03d416782ce 0x140c29d402780fa))))))) (q (q (q (q (q (q (w 0x8fa2f1c4c107f7 0x200c3c48917825a 0x25ce10388a10542 0x24422d1c5a30475) (w 0x158c1e286770d36 0xdd420d897f0b46 0x7c10a852d08be 0x2444338441b840e)) (q (w 0x7c10a841b0d1e 0x15d43d5441b88c6 0x16442318143034a 0xb5416889130b1e) (w 0x1a9c33e828912be 0x11e433f441b8836 0x145c1ca89491232 0x140c3fe452d8846))) (q (q (w 0x158c139847f05a2 0x19c410385a31142 0xf142968461086e 0x19ac340867d0cee) (w 0x7c10a841b0846 0x171406f88df02ce 0x1ba20b3c4590b8e 0x1a5400f86bf12e6)) (q (w 0x168c2b1441b8e12 0xf144bf86e9040e 0x7ec37f84d30bc6 0xea41ca8655044a) (w 0x108c2318393073a 0x1afc10a841b0ce6 0x171c0b38705003e 0x37e06f84590b8a)))) (q (q (q (w 0x16320b3c4c11165 0x15bc44042258506 0x11fe26a85848837 0x1e72296c5031151) (w 0xf419045a384e6 0x19561f883f30896 0x11fa3c2c03b0f09 0xe9c230447f8506)) (q (w 0xfc41c283208f3b 0x13c418a84a68f57 0x222415c82ec9103 0xdc248811e9143) (w 0x237e18984b29167 0x1e72488c38900e1 0x45424b49198882 0x11f424b494989c6))) (q (q (w 0x22560dd889492bf 0x9124b9c3c507e5 0x15bc41d498b824a 0x76648481d89077) (w 0x16dc2da88950f9d 0x110436849098f12 0x1df61fc877c931f 0x6c24cbc04d10d5)) (q (w 0x6bc09e41b1856e 0x6c60d887ea9333 0x50e143814305a9 0xf923b5c5730ed5) (w 0x16da4cdc3e1006a 0xeec238499d8a16 0x268628185b0933f 0x9924d1c39308d9))))) (q (q (q (q (w 0x53425a406580ca 0x269e22785b6934b 0x34403e49a98a12 0x23c147821e9357) (w 0xfc41c283f2935b 0xf941b283e6935f 0x26c60f7883286cb 0x11c24d9c1d105a5)) (q (w 0xc6c1fa49b581aa 0x1140fd815c936f 0x26ee186849a9373 0x11b24dec28905a1) (w 0x13bc3b549bf876a 0x270e02580a89383 0x126a4e2c44d08d5 0xa1c3e949c788fa))) (q (q (w 0x27261d585248fa7 0xfc24e5c19b09d1 0x74c29249cd8796 0x2746141821c939f) (w 0x13124e9c05f00fd 0xa9c12349d5827e 0x27660d584fe93af 0x8da4edc2bd0489)) (q (w 0x16c24eec2070ace 0x17c409549df889a 0x278e0ca811a93c3 0x2be1e780af0111) (w 0xf3e125811113b9 0x260a4f2c28305a1 0x260e1fa83f1063a 0xcda3b6c1df0ed9)))) (q (q (q (w 0x12e24f3c3590802 0xdc08d49e98a06 0x12ac0d5812893d7 0x11f438749ed894e) (w 0x162c1aa832c93df 0x17624f8c4d7073e 0x5624f9c3c90132 0x87a014c0330052)) (q (w 0x15cc3cd46eb8dd6 0x27de146858e93eb 0x27ba4fcc4e70939 0x6242c849ef897e) (w 0x21b24fdc28d043a 0x39c4e8486d8ab6 0x245a4fec68b01c6 0x135447749178576))) (q (q (w 0x280635989ff8d4e 0xe862b480a10741 0xb42501c90d0d0d 0x12c0a34a058ef6) (w 0x282604c869a940f 0x282431283a10d35 0x92c10382430262 0x282626a88c08743)) (q (w 0x19a2505c24b112d 0x200e11889bd1006 0xe8435780e1021e 0x92c11d82a71416) (w 0x5f40848802941b 0x18941e6808904d2 0x282c11d82a7141a 0x1abc070869f0eee)))))) (q (q (q (q (q (w 0x200e1d0824b040e 0x4240be82b70475 0x1abc07088010462 0x200c34983a10496) (w 0x92c4018693122e 0x4e442943a1840e 0x214e2e285409007 0x282e355856d0951)) (q (w 0x18921d0c3a11405 0x2836004800f0026 0xf0a1d0c3a10d1d 0xd9c1864a0f8c12) (w 0x3a407288549423 0x284e192845c90ab 0x222440082b910ad 0xaf43cb48579142))) (q (q (w 0x22261c3831e8f2f 0x13b429048a1896a 0x27f61d089fc942b 0x1abc21a842d1419) (w 0x130425f8a00941b 0xf9c2a884b4942f 0x122c35982fd0a0a 0x3a407186a713fe)) (q (w 0x286e506882a9433 0x88250ec57f0ed9 0xe8434580e301ce 0x28862ac83e8943f) (w 0x872415c08b1055 0x1182511c2ef04e6 0x1db2512c4370726 0x15b442a4a27841a)))) (q (q (q (w 0x28a61dd847290ab 0xf8c2b283b50061 0xfe41f284750192 0x1a7c06a869b0862) (w 0x19a413989fd0d26 0x39c071821d051e 0x23e2018c3a10d16 0xf9406483e30aca)) (q (w 0x1d5c126895891f3 0x1a1c0fc84410d1e 0x9cc4fe8693121a 0xc435180e3043a) (w 0xe84345854d0782 0x15ac073857301d2 0x288a018ca1f0116 0x384073857f12da))) (q (q (w 0xe8434580e30d5e 0x27f4349868f057a 0x282a1e0c0310d6e 0x25662d984ed0a06) (w 0x39434782bd0782 0x1adc4fe869301d2 0x3944ac43c18062 0x256601886b701d2)) (q (w 0x1a1a505c2bd0d1d 0x9cc175824d140e 0x39c072868f043a 0x192c1d0868b01c6) (w 0x25b43d0866901a2 0xf0450589590afe 0x38407380310d6e 0xe8434580e30d5e))))) (q (q (q (q (w 0x8fa018c9fd0d26 0x93409982eb144e 0x9cc15e890d0d0e 0x1aac4fe821d0d26) (w 0x15ac2b6868f0d6e 0x38c35780e101ce 0x1e9a1e0c3a10d16 0xc645068937074e)) (q (w 0x159434f89ef0626 0xbac50e85b28c97 0x215427686b7057a 0x93432586ab0952) (w 0x3a435780e101ca 0x1a1c04786690d36 0x27fc50f808b121a 0x87413989fd0d26))) (q (q (w 0x38c01886b30782 0x1a3c07383a10d16 0x3864fe86928063 0x8741e0c27311f1) (w 0x1a6c06a8431078a 0x287c045808f0cd2 0x1a8c34f80e301ce 0x3841d0868b0062)) (q (w 0x192c1fc869a8c97 0xc634f80310d46 0x56c107802b0c49 0x4cc18e824302c2) (w 0x1a3c34f824d13de 0x1a7c1fc80310b8a 0x10e430f89668c4b 0x117427687e68c97)))) (q (q (q (w 0x134c2c4864b0b2e 0x189435388ef0fba 0x1a8c071821d142e 0x1a6c1fc85c503f2) (w 0x39c2b9854d0d3e 0x1a2c486868701d2 0x1adc2b580310742 0x192c2c48a128c4b)) (q (w 0x38c3ee89210916 0x1f5c29d464b81d2 0x1abe2b9858b09a6 0x1abc20f8419141d) (w 0x13b432586a70986 0x1aac25584a906fa 0x15cc0fc854d0c4a 0x87407480e50b8a))) (q (q (w 0xfe435180e301ce 0xc448686870d36 0x15ac34f83a10d16 0x16f407046258d6e) (w 0xcca312c0310c4a 0x38c0738221014e 0x1acc1d383a10d16 0x105c3e546878d46)) (q (w 0x1a7c34382fd126e 0x38c07382210116 0x1acc4ff85650d46 0x1a1e1d0868b0d36) (w 0x1a7c34d83f90c4a 0x1abe42a86aa8c4b 0x120450c8a1b0915 0xf1431280e901c6))))))))) (q (q (q (q (q (q (q (q (w 0xc6450647a18d3e 0x1a9c2b289ef07ca 0xf1431281330f42 0xc4c4b947a18d3e) (w 0x1e8435584ab0f4f 0x287c334808b0d36 0x3942e086a30f36 0x15ac312803101d2)) (q (w 0x15cc1d0868b0d3e 0x10c42b283e48f37 0x1e6c35985c313fe 0x1a6c1e285930c4a) (w 0x22c04786690d3e 0xe843458031143e 0x87432584aa8c4b 0x130c35586a70a9a))) (q (q (w 0x39422c85c30982 0x1a2c07480e301ce 0x15ac2c980310742 0x170450040e38ae6) (w 0x12fc35740e58062 0x1a8c2e086b301ca 0x1a3c312803101c6 0x16f434340e181c2)) (q (w 0xc44fe86930b7e 0x1e72018c0e10d6e 0xc450140e1886e 0x38e2b4893a8063) (w 0x21ba072c56912b9 0x15a44c440e78492 0xe862de885681d3 0x392039c18100e5)))) (q (q (q (w 0x11e43dd40e58792 0x9ec14686008c4b 0x2342ea464b8062 0x4c4b046698062) (w 0x1a2e08082208d0f 0x76a347c5bb133d 0xc3a349c031124e 0x1a6e1b280370922)) (q (w 0x25ea2d2c7450b49 0xf2c1fb469f8142 0x1a9e0d585008d47 0x1bea355c4230fe9) (w 0x135449046af8ad6 0x1ade38a87508d67 0x1c5626a87b510c5 0x1e6e25d84cd1079))) (q (q (w 0x3c00480130c99 0x11341fb47a18cc6 0xed421984708f6b 0x101e20383c28f77) (w 0xfa23f3c03d07e9 0x214241ec5510aba 0xc437e48518062 0x1eb601887ac8dfb)) (q (w 0x22e4c0310b91 0xc42e640018062 0x175e01885d68b9b 0x17522e7c0310b9d) (w 0xc42fe45d58062 0x17fe01885fe8bfb 0x174a2fdc0310bf5 0xc40b445d38062))))) (q (q (q (q (w 0x1dce018877282d3 0x18023f0c0310fc1 0xc42ef46018062 0xc601886ea8bbf) (w 0x17f2375c3950ee5 0x17cc09448558baa 0x12fc25a45f38baa 0x1b1242bc47d0266)) (q (w 0x31a437c72f01f6 0x14019802f016e 0x65c0c6853a91df 0x17ec2f88128921b) (w 0x24ee1d38524924f 0x4c004800f0c91 0x175c19b49598e7a 0x258606882ee92bb))) (q (q (w 0x1dca4bdc3cd07e1 0x16442bb857509b6 0xac0ad49898b1e 0x15b43a7499f82c2) (w 0x23c33b49fd8ad6 0x1fbe07687ee93ff 0x18b62fb862d084d 0x28064c1832107e9)) (q (w 0x15242b9821f0dcd 0xdd42904a038b1e 0x1faa503c4f50b2e 0xc7425b47eb8496) (w 0x69c27e4a0b826a 0x1c4409687c2941b 0x1e242dc47c3848a 0x285e09984ba9427)))) (q (q (q (w 0x7dc0fc86b70f41 0xaf448a87528d6f 0xcfc1a28959054e 0xb2250cc6f70692) (w 0x286e0bd8177113e 0xaf43a9887f07e1 0xcfc48583c51436 0x28641538349068a)) (q (w 0x215c37b4a198e4e 0x133429384d50e8a 0x7dc3d083ab037e 0x1d4419f8349068a) (w 0x21fc3a94a1b83f2 0xc4c39e879b08e2 0xccc1978393074e 0x159424e82fd07ae))) (q (q (w 0x52c07980fb0e8a 0x5c441a8051024a 0x133c265817b0d62 0x12f425a46b1854e) (w 0x3ec09287450f37 0x133c266814b0292 0x287e07d814a943b 0x7f43d0804f1439)) (q (w 0x1b3439386b10ea2 0xcfc0df8a191436 0xb7c16e8349068a 0x240c1e985628d63) (w 0x15a426784d1040e 0xb5c35886e30dee 0x13340a989a487a7 0x10c2594153899e)))))) (q (q (q (q (q (w 0xde40a988b3096a 0x8d42b0820b07ce 0x133c26681710462 0x213425d41538ad2) (w 0x183437b82070276 0xf4c0a980a10132 0xb5c16d84cf099a 0x18320a9c6b10dc6)) (q (w 0x22fc11a85630106 0x1ada16dc4cf09a2 0xd241a2833f037e 0x183641a86cc87a7) (w 0x2a20a9c1530e4d 0xfe439e46b1809a 0xcfc3ab84411216 0x1d4c3938349068a))) (q (q (w 0x15b415386f7057a 0x1d7235bc1530e96 0xaf437b475d8ae6 0x11cc22089589167) (w 0x1d5c3a884370a6a 0xb7c16e82a70eba 0x15b419f83450692 0x1d4c35b81530e96)) (q (w 0x129419842dd9166 0x1b341c9804b0292 0x7f40fc85370f42 0x15cc3ae85990ea2) (w 0x13340df88b30ea6 0xd2416f82a70996 0x1d2c2b6833f068a 0x21220a9c2dd02a6)))) (q (q (q (w 0x52c19982dd81e6 0xea416fc4cf0996 0x3cc45a4535809e 0x133c26581bf093a) (w 0xd241a281fd0f42 0xfe44b946b7867e 0xcfc19783131216 0x1cf40278349068a)) (q (w 0x1c9c35b82fd0a6a 0x7f43d086cd037e 0x14d619f8349068a 0x1ade092823f0ded) (w 0x14d4424c5650e4d 0x22d642487448a6b 0x3cc24b84a1098d 0x286602886cc934b))) (q (q (w 0x22d450c89a50295 0x14d426784cb037e 0x232a29ac6cd0e8a 0x22d62b684ef0ae6) (w 0x232e26684d10b65 0x52a4d2c4d90ee5 0x287607d8a1b80a2 0x1b8c37b82070d6d)) (q (w 0x28640a5814901f6 0x14d43668153037e 0x3ec12486e28d6f 0x28640a586f71447) (w 0x1adc29a86cd037e 0x118421b85b88a6b 0x232c2df8959075a 0xd241a281f70f42))))) (q (q (q (q (w 0x14d40fc8751067e 0xeb626884cd02a6 0x133c26883c50ac5 0x232e2b482070d6f) (w 0x7dc3d081bf1391 0x13bc19f8349068a 0x1d4c29a81f90ea2 0x1fb411f43ad875a)) (q (w 0x5240a5812501f6 0x1fb606b84748a6b 0x1b3402681f70cc5 0x237c4e4c8a50662) (w 0x20d409284b49433 0x198c0fb8a278d9a 0xe4c29b87510756 0x133c26581bf1392))) (q (q (w 0xc4c26683ad0e96 0xeb43a584cf0966 0x5443064a2b899a 0x212424e4151824a) (w 0xcbc07982fd0c1b 0x212626480510296 0x20d216fc05105bd 0x6fc0a84a2d824a)) (q (w 0x132c0df884882a3 0x133c0a884bb0626 0x1b3426683ad0e96 0x52c51185349093) (w 0x212425e85a500a2 0x1d2c0a981bf0d9a 0xcfc1a28349075a 0x27220a9c6f71456)))) (q (q (q (w 0x7e43d087510756 0x12ec189815303ee 0xd141a48a2b02a2 0x1d2c26784cd067e) (w 0xb741974151875a 0x132c26480510296 0x159443286cd099e 0x132441a81250e4e)) (q (w 0x133c26681bf0d9a 0x5441d6874b0a66 0x12fc1e985a482a3 0xcfc1a2834902a2) (w 0x28620a8c3ad0e96 0x7e43d087510756 0x54426784cd03ee 0xd141a483ad0e96))) (q (q (w 0x13340df8a27067e 0x5441d6874b099e 0x125c4f5849482a3 0xb76218847082a7) (w 0x5dc3a28769092d 0x5de26784cb02f6 0xeb626784cd1161 0x1334268844d0b71)) (q (w 0x14ce010810287a7 0x14d60c3818b0911 0x277a2d2c2070485 0x8fa3b4c4cd09a2) (w 0xac43b547a18aaa 0x21962b284969093 0x10dc458c2b110ed 0x277e14387729393))))))) (q (q (q (q (q (q (w 0x16ca3b7c1bf0edd 0x27ae26684d1054e 0x15a42b182070ded 0xf1416a82830dc6) (w 0x1c240df84cf09a2 0x190a0a8c73302a2 0xc8250cc4ff0bfe 0x5443934a238086)) (q (w 0x13ce279877282a3 0x289e26a80fb1241 0x1aca515c5730b19 0x106442846b381e6) (w 0x5c442182ea945f 0x21a2421c15102f6 0x1b04460808b05fa 0x1b0607d84d50442))) (q (q (w 0x16ca434c0410641 0x13342de84d11166 0x28ce02683309463 0xefc51ac7690e65) (w 0x237219fc345067e 0x1b8c2b485730f6e 0x51c40b80f3090a 0xc4c37b84bb024a)) (q (w 0x14445283330e4e 0x12f426087450d9a 0x1c245188753099e 0x133429e83930a72) (w 0xefe0a884cb0ea2 0x24523dbc7bd0e79 0xe4c3db4a37854e 0x133429e8a310ea6)))) (q (q (q (w 0x1d4438481510996 0x1ccc46587268f6f 0x210c44e83ee9473 0x93439383f9078a) (w 0xf9c019811a9087 0x15941fc83c5093a 0x1c9c26784cb02e2 0xbf43998843098a)) (q (w 0x28e419883330626 0xeec331804d0dee 0x14f41c983bf0f6e 0x54426584cd0a72) (w 0x1d443848a310ea6 0x1ede20c845c877f 0x1ef2421c9670c42 0x54429d889d8726))) (q (q (w 0x21f251cc4cb099a 0x28e43a9487d80a2 0x1c242e0873d1462 0xc042e74a398ea2) (w 0x1242e74a3b8666 0xc544218a3b147b 0x1d4c3a584790fba 0x27b42f88842947f)) (q (w 0x1f7451f84a709f2 0x1d4c2b5874b08f2 0x97430f854c9087 0x21dc2cb862110a2) (w 0x163422d841909ba 0x34417482730ec2 0x210c1ca83a90cc6 0x54437b8a37049a))))) (q (q (q (q (w 0x11e43ee813f0ae6 0x15ac4fa86810e96 0x232c399425d8ea6 0x1b8c30fc7270dee) (w 0x130c3a2825d1087 0x170439e8a310982 0x9ec14687ac84bb 0x46c0a3821d002e)) (q (w 0x1b8c366817101e6 0x106407c895c82e3 0xba41398761043a 0x198c1ce839501a2) (w 0x127417e806b0666 0x904100855502e2 0x1440a884cf0996 0x232e51b86e30d9a))) (q (q (w 0x1c9c35bc5650d6d 0x5c43064a3f8402 0xccc17e8733147e 0x1b3402884cf0996) (w 0x1064428859682e3 0x165a306c57308b6 0x18dc2e9896509f6 0x18342c584df0c6a)) (q (w 0x15cc2b5827b051a 0x31441080b68c1b 0x2a4393808b0aca 0xe743068761082e) (w 0x232c17382e302e2 0x133c1a4817b09a2 0x27d434086cd00a2 0x1cf451887530dc6)))) (q (q (q (w 0x1bdc24087510b82 0x1d4412e84a1098a 0x5ee101821c82e3 0xc5a171c64b0c02) (w 0x24e417f89670c32 0xea4035896f114a 0x52c12f807305c6 0x1d2c25e874501f6)) (q (w 0x15ac2b986e302e2 0x170439e8a310ea6 0x28e412e86cd00a2 0x1ffa0b8c7510e12) (w 0x28c43a986f7146e 0x1cf40b887510e12 0x5c63a887090b82 0x97621e84f90b2d))) (q (q (w 0x117a171c0471029 0x5c41df43498832 0xa0c3fe82d082e3 0x1cca1dfc4cd09a2) (w 0x5dc24082cb01be 0x10dc1df86e30ad2 0x116416585c508c2 0x8c2ef40df8e4e)) (q (w 0x144054833302ef 0x108c1df80df0d9a 0xe4c2308463086e 0x54426584cd0a76) (w 0xb2c22c85c50ea2 0x25bc0ed40df82e2 0xefc2fc84370c06 0x1f744ca89890832)))))) (q (q (q (q (q (w 0x130c3a2847900e6 0xb440d28751027e 0x5c42b6828305aa 0x10f61548854877f) (w 0x13e62eb86150605 0x1440e488150879 0xb440d283bf0d9a 0x210c0b8828305aa)) (q (w 0xb2c22c85c501be 0xeb437b40df82e2 0xe4c43e43ad8982 0x133429d84b3077f) (w 0x10f60a884cf0996 0x8740e4820310a9 0x205c07d82d50346 0x133e0288283102a))) (q (q (w 0x1d14267801f0dc5 0xeb4366843d097a 0x5c43a880df0e96 0x76c0268a3a81bf) (w 0x97c2fd81690c06 0x163426e87a505aa 0xeb62b9856b0506 0x215221ec2830e25)) (q (w 0x10f442144cf80e6 0x1d4439e85bb0ea6 0xabc01088548c1b 0x52c3d280a9050e) (w 0x198c0e882d505a6 0x18d2325c0510776 0x7240a5487d8ba6 0x37c30640f781ee)))) (q (q (q (w 0x27ac16940df82e2 0x192c331875303a2 0x132c266853d0776 0xdec310460d82a2) (w 0x118c2308419083e 0x8c2e7860d0e7a 0x229402883330152 0x132c266853d0726)) (q (w 0xeb4421460d82a2 0xeec19f8753075b 0x1b3426187450726 0x54429c853d0c1a) (w 0xcfe3a884cb099a 0x118421b83ad12e1 0x130c3a2833f0e7a 0x14f41c9860d0d9a))) (q (q (w 0x132c26680df0a72 0x37e0b8875102a2 0xe74199835508c5 0x37c46886cc82e3) (w 0xeb61598772867f 0x229216fc56505bd 0x13d429244cb86f6 0xb7c3a2460d86ea)) (q (w 0xb7e06f84d50a32 0x8405d821b0bbd 0x163402880a90296 0x15cc2cb82df0b16) (w 0x2ee39386cd0ad6 0x52c010808f020d 0x18b42f680510152 0x1dca28cc40113ce))))) (q (q (q (q (w 0x6a441a464b8886 0x14643b082570c96 0x136426b82df0ed6 0x2ec306872709aa) (w 0x1dca26cc0df0d9a 0xd44316827d0522 0x148c293840109ee 0x183426c858b0b1a)) (q (w 0x2ee06f85730176 0x7143b084010759 0x165c3b584d7039a 0x15ac2b980bb0a36) (w 0x192a1d6c0df0d9a 0x7340e283ad04ae 0x1dac2b9859709ae 0x37c2b580bb0a36))) (q (q (w 0x147c2cb84cb0d9a 0x37c2b585730a36 0x1b021d6c6cd0176 0x1ada265c699042e) (w 0x132c3a2847b04b6 0x1074149873307f2 0x182c2fd858b0806 0x15cc2c682570ba6)) (q (w 0x96e36680df0ad6 0xd54149c0510665 0x14742fe825b0c3a 0x21dc41d859704ae) (w 0x162c50381cd038a 0x37c2b585730b1a 0x9f4316425b8d9a 0xd44149447b8ee6)))) (q (q (q (w 0x96c200847b06aa 0xeb4503858b0b1a 0x2ec0e281cd0e4e 0x15ac366833f0ae6) (w 0x52205dc73d01be 0x146c16f41cd8352 0x15cc06f856b0b2e 0x198a12dc7270882)) (q (w 0x1c2445b82ef01a2 0x95c3b98287030e 0x54443b8827054e 0x145c22c85930b86) (w 0x107c20c856b140e 0x108c340858d04e6 0x15cc06f825b0b16 0x2ee36680bb0882))) (q (q (w 0x1d4c15383d30e65 0x28d20a8c73d0176 0x544169425b8b7e 0x1d4c39e825b0e12) (w 0x96c38481d30176 0x1cf405d87530d9a 0x13443fe415181be 0x10dc05d8753099a)) (q (w 0x15d4200858a84b7 0x37c3ce815085bf 0x16e212dc25b02a3 0xb4c384833f9166) (w 0x13440a8843704b6 0x96e05d8753099a 0x16321d6c0f9028d 0xcfa265c57704f6)))))))) (q (q (q (q (q (q (q (w 0x74c3848151086e 0x1b3405d875304b6 0x2ee06f84cd09a2 0x9120a8c1830ee5) (w 0x4cc1588709049a 0x37c05d883b0e96 0xa9c1e987530ae6 0xc8212dc7330e7a)) (q (w 0xb6c2a987b50c0e 0x1b8c12582070eee 0x1c2416882730506 0x134443b8753108a) (w 0x1ccc39e80bb068a 0xb3a12dc6f704b6 0xcfe14382db839e 0x96e06f879d04b5))) (q (q (w 0x14821a2c1c70ee5 0x136626b858b06a2 0x165415a82b30ee6 0x110c222857301be) (w 0x11ec2c5451984b6 0x1d1426a886313e2 0x1d7427b874b10ae 0x111422185190b32)) (q (w 0x2ec26683ef0626 0x15ac06f825b086e 0xf1439e83f90ae6 0x15cc41286f70e4e) (w 0x187c371873301be 0xa9c4f287088177 0x1d4c3b483d30b7e 0x1ccc30f86e30176)))) (q (q (q (w 0x110412d40bb8e7a 0x22cc2e343d38176 0xf4c3a985b10b72 0x10dc28b84cd09a2) (w 0x37c05d845904b6 0xabc15585fc8177 0x96e2aa824081bf 0x12a21e9c3bb0a79)) (q (w 0xddc3b9447b8a8e 0xe9620f83a4899b 0x1532268c18b0a4d 0x13742c64405880a) (w 0x52c0d1812a8a33 0x15dc2c6412b828e 0x183650a85b88c17 0x153228cc2870a31))) (q (q (w 0x27842fd44a38946 0x187e09d84b68a9b 0xadc15d80ed02f9 0x192e05d82410486) (w 0x52a0eec01903b9 0x4aa00cc0190042 0x70c2fd46638bde 0x1a062bd88ea8387)) (q (w 0x22b234cc1850295 0x1e2235bc4bd0a06 0x1b0605d82bd0d2a 0x5ea0e1c1cb0385) (w 0xab42fd417b84f6 0x15242c546cd8552 0xbe01789e28dc7 0x1bde07780ed047d))))) (q (q (q (q (w 0xa2e07a828b0445 0x1e6a384c5030b65 0x16d2393c47d0a06 0x6240a54733857a) (w 0x17ae30985ea8e7b 0x1b923a2c4bd0929 0x1b7c37386e10e4e 0x1d1623e87448e97)) (q (w 0x5f215cc0bb0571 0x2ec32b417d8176 0x1d4605d87da8caf 0x20023a9c0bb0f5d) (w 0x2ec423475d8176 0x1e6e05d88588ed3 0x1e22073c0bb01cd 0x2ec41b47898176))) (q (q (w 0x1c4605d87108f5f 0x21d2004c0bb0011 0x2ec41c47db8176 0x7c605d81f08ffb) (w 0x4a007c0bb001d 0x2ec45440138176 0x209e05d89629003 0x3a22cfc0bb0b3d)) (q (w 0x2ec4b640e98176 0xe8605d83a0906f 0x1f1a296c0bb0a59 0x2ec48447c78176) (w 0x6c605d81b09073 0x1a1a3b6c0bb0ed9 0x2ec50946878176 0x1fbe05d87ee9087)))) (q (q (q (w 0x1ab205dc0bb0f85 0x1aa435c86b50e4e 0x170407346ad81da 0x1f0e4c5814681cf) (w 0x1daa423c0090ce9 0x16320d4c1ab0352 0x35c51448578a92 0x21d626089e890b3)) (q (w 0x211a454c29b0571 0xae2423c013001e 0x22ce17682f303d6 0x22de08684e3092d) (w 0x232e00480130c4d 0x23ae15c876d05e1 0xbcc17682b70ed9 0x1db62a4821c85e7))) (q (q (w 0x17f2484c4bf138d 0x19b24b1c27504fe 0x1db42c749678512 0x3bc075823692db) (w 0x262613c82d092e3 0x22cc14b829f11d5 0x4443f548b38b7e 0x1e2405d48eb8ace)) (q (w 0x262e285853c8177 0x24009800f0029 0x278e1078606938f 0x130428181ef0a71) (w 0x232e00788ca8a73 0x18ca4f5c2b702f9 0x157c38749e393c6 0xaec4f5470f8c0e)))))) (q (q (q (q (q (w 0x584261812293d7 0x60416a49f182b2 0x28a627b85989427 0x4d609a84bf02bd) (w 0x8720afc3510665 0x146c1674a318312 0x163441280df0b32 0xb3a51ac5730506)) (q (w 0x11c2506c599141a 0x17043e34a37875e 0x28e612f82ce8f8f 0x1c3a27bc4f70a45) (w 0xd44196470f8982 0x1e6c0ef876886a3 0x228425b42f385e6 0x28ee42784b49143))) (q (q (w 0x81c404864b1121 0x81c48b875c947f 0x141e28384b49483 0xba242dc4ef10b5) (w 0x1e1409a4a4381a2 0x13b446f832e826b 0x13de12f84f68f0b 0x126c24b80351421)) (q (w 0x269626b89a491bf 0x291621584330025 0x28e2523c04d0ca1 0x213417b42af855e) (w 0x276e12689da909b 0x1b3243ec87d09bd 0xed423a4a398b9e 0x22ce06a88b29493)))) (q (q (q (w 0x7860f681e102f9 0xcc20f6c01b0445 0x14bc4004a4b8752 0x20060dc82448a5f) (w 0x12d2145c28b0df9 0x28ec25b450f8a1e 0x5f43f7850e9477 0x140c28288e68a1f)) (q (w 0x257e25e895e8fdf 0x1b32526c1c712c5 0x13ca4f0c2ad13c2 0x103c05b44f189e2) (w 0x21c20883d0816f 0x21e10687bf04e2 0x1ee2208c4510d45 0x15ac3b344f38496))) (q (q (w 0x6c616b81b08d47 0x290212ec56f04b9 0x3543e342d7849e 0x1e5e2de87968f73) (w 0x6c2179c24d05e5 0x9343cb41b18492 0x1f1e2ad82468f2f 0x29060e781c70bfd)) (q (w 0x1aea527c2b10b39 0x3443cd4a5180a2 0x295601983e294a7 0x295e07780ed0485) (w 0x5f252cc201048d 0x7044204a5b8272 0xb4452682d29083 0x16c04e80c8949b))))) (q (q (q (q (w 0x297e0e780de94bb 0x298623e81131021 0x9de13b82850bf9 0xa161688a5f05a9) (w 0x40434583010f01 0x1e061ae830e8d17 0x87a52fc01d0915 0x25c33a4a638406)) (q (w 0x9fc509822294cb 0x299e189832e9427 0xbd2534c04d0665 0xc141a5800f0026) (w 0x17343314a6b8616 0x29b630783028cc7 0x24ba537c20f0c65 0x24be3ac846111b6))) (q (q (w 0x3ec36b882b0445 0x253e2ff894e9057 0x9c2538c9eb0cad 0x93c17540b38166) (w 0x424119427183f2 0x5bc1644a73849e 0xf1c2b142c982d6 0x29de034807894eb)) (q (w 0xb160b5816f0589 0x14453cc08f0151 0x29f60268a4a94f7 0x122a53fc4491341) (w 0x24c207ec0fd0602 0x22c4924931849a 0xe7421084629503 0x2a0e23c89948843)))) (q (q (q (w 0x41a542c1bf0a79 0x804120401b8036 0x233602388cc950f 0x2a262cb81ad09f9) (w 0x127424c847d098d 0x52c17e84d301e6 0x75402788870a4e 0x17262e4860e910f)) (q (w 0x1672545c1f702b1 0x1e743854a8d856a 0xcb400e8302951f 0x2442eb4a918662) (w 0x20540808a5e9527 0x7b60f680a894bf 0x9da145c08f0515 0xe2403e42778cd2))) (q (q (w 0x2476024891c8cd3 0x203a54ac023065d 0xc2c24e42b7856e 0xe1c288480f8232) (w 0xfdc0dc84b1152f 0x16d42db85590f8e 0x12cc3e6817c9533 0x155c2be857f11b2)) (q (w 0x16f4281852d0b66 0x92c0ad47cd857a 0x2a7605088929537 0x2a7e1e283f907dd) (w 0x26d2456c5051159 0x154c1f749b58b82 0x5360a682ea8aa7 0x2572550c9770661))))))) (q (q (q (q (q (q (w 0x3c42b14aa3902a 0x10c1234aa581de 0x2aa62248732954f 0x1962555c08f0d61) (w 0x68c0a54aad809a 0x205e07d8051102e 0x220a557c56b0e6d 0x296a441c31309da)) (q (w 0x296e23e84bb01da 0xc82558c2b51451 0x12ca559c381001e 0x1c0a55ac50d0632) (w 0x10bc1f04a8f951e 0x1df255cca6b156f 0xfba3bec569013e 0xbe41f74abb8ac2))) (q (q (w 0x38c00a4abd85ee 0x2afe20b84230c56 0x178e26085e310a5 0x562443c3ab110d) (w 0x13c42904ac18216 0x3543b482ec89e3 0xb601681629587 0x58e07680f1096d)) (q (w 0x2b162298451108d 0x3c4076800d1141 0xd461aa83509143 0x147e26a851f1521) (w 0x1642563c3590c59 0x2192564c3e3082e 0x2b22432c0f101d6 0xcb2242c2fd090a)))) (q (q (q (w 0x2a921b9c373062a 0x1c403d4ac98ae2 0x2b361908a9e9597 0x1424567c32107ed) (w 0x2b462da85b70ab2 0x20a2569c3810641 0x1dca414c0f101d6 0x12fc28883711286)) (q (w 0x1a240e781c706b2 0x10044e7893b0a42 0x13b40b987cb0f3a 0x13a2288c6b5074e) (w 0x16da4e7c4971052 0x13b42ca86b90b8e 0x37a2cac2a7086e 0x144443240df92ca))) (q (q (w 0x13542db862b0d52 0xd6406f86b90b8e 0x24ec29081cf09a6 0x116428b82a70b2a) (w 0x1f2c3ce8437074e 0x3400880070596 0x1446478877281bf 0xb444c4841f0b12)) (q (w 0xb4c0e381cf0802 0x37c1d3879d0f96 0x3b4077824681bf 0x1b0448c86b88b2b) (w 0x191406f859502da 0x37e00680070022 0x3c4075816d139d 0x1a344bc823881e3))))) (q (q (q (q (w 0x1b06226887a8b2b 0x9cc14182890b29 0x1656075800d01de 0x3c425f89250c4d) (w 0xf9404588630d52 0xfe4139858f082e 0x4400380df0d4a 0x2a942b88517001a)) (q (w 0x3c634e83c50ad2 0x1aa6223842908dd 0x23c61a184471599 0x5e4478889f0b05) (w 0xf1406f86a507f2 0xf140788aa5001a 0x18aa078c69d0ad2 0x4404582390ad2))) (q (q (w 0x3ac006800701de 0x1a243f5864491e3 0x23c40758569124a 0x44006863f01e2) (w 0x1912078c69d000e 0x3b407782d113ae 0x23c60068011000e 0x24ee07680eb1515)) (q (w 0xd2a3bec4310ef9 0x23c24b2c42f0852 0x3c433a86310506 0x18fc360869c91e3) (w 0x1a940068011000e 0x268c19649cf81be 0xc4c05182fd01aa 0x10a454f83e507c2)))) (q (q (q (w 0x15945528583088e 0x1c00883f9078a 0x9343cc417982f2 0x1c32289250d12) (w 0x1a723ccc011001a 0x1a9407889cf02f2 0x44006863f01be 0x22c3cc4179800e)) (q (w 0x18ac1fc83c511f2 0xa3c20b866b01aa 0x18a4431881304e6 0x37c352857302f2) (w 0x1ae431f80f10cea 0x340088007139e 0x34008800711e2 0x3c654f862a81bf))) (q (q (w 0x5e606f82f7089a 0xbe417b80e107ed 0x5e44ac866b81be 0x37c1a3833b0682) (w 0x191c2768a1682f3 0xbdc17d87910b3a 0xb4c0e9862701be 0x25641fc862a8b3b)) (q (w 0xd1c21b8abd0882 0x18cc06f833b0682 0xac42ce479182f2 0x19140bc86330f22) (w 0xfe42b283e682f3 0x2494045862b0b3b 0x12fc313866b12b2 0xd1c1a082f905ea)))))) (q (q (q (q (q (w 0x144a335c0df0676 0x6e625b84b30372 0x164c0dc866b0991 0xbec06f82f70682) (w 0x191409981b98a2e 0x6e412687868cd7 0xcec1a3817911c6 0x19ac25d8513054e)) (q (w 0xd042c982fb05ee 0x5e6322851701be 0xb5c11f814d0fd5 0x204a0a6c24f040e) (w 0x22d432341b98ae6 0x10dc078466b82f2 0xbdc33586a312b2 0x37c19d83470682))) (q (q (w 0x5e60bc864709de 0x21fa335c56907c1 0x24644ac417982f2 0xd1c3158179153e) (w 0x37c19d834105ee 0x1134070895882f3 0xd041a381790c66 0xbdc1fb80df0676)) (q (w 0x1db20bcc0df05f2 0x3fe412828d01fe 0x1dca3c3c2070ac5 0x107413e829109ee) (w 0x4cc2644791884a 0x242a264c4bb0966 0xd1c19d834102f2 0x111c1f8479981be)))) (q (q (q (w 0x158c209801290ff 0x2a245ac47d0632 0x12f44e5417782ee 0x203c12489010936) (w 0x81c449830b0232 0x9ba478c47d079e 0x29d24d1c9f30792 0xa442c649cf8afa)) (q (w 0x1fb250bc5ff134a 0x16323f6c5c10776 0x72e14881cb0e7a 0x1f14503879110c5) (w 0x22e2148c4d50ae6 0x16843b9473d9036 0xe7420f84628f23 0x22b618c88ac9173))) (q (q (w 0x25b234dc69b07cd 0x295253ac4170506 0x138424a4a55806e 0x7960f287689517) (w 0x2af6325820d02f9 0x111c5358ab711cd 0x2ade2b283c50896 0x4cc0be826b048d)) (q (w 0x2b3646c820f1042 0x44456ac9250da1 0x22c56a4ad78116 0x2b54126877695ab) (w 0x1c3434280970c66 0x1bec0198283051e 0x88c11082010dce 0x2b5c079808b0dce))))) (q (q (q (q (w 0xe145354ad78e56 0xf144c183f30812 0x2b663ce87549307 0x14ec29b894d0b89) (w 0xe2c1fa45378a2e 0xecc29b494d870e 0x251422e4adb8cce 0x1f9c03c4945865a)) (q (w 0x7a40de8a0100d2 0x1454216840902d6 0x1d5429b894d0d0e 0x199c4a28393074e) (w 0xbf41b2845900d6 0x260c34d84170926 0xf141f383e5006e 0x1ae4395856515ae))) (q (q (w 0x1d0455b887a80d3 0x29da034c72b00d2 0x5ac0f481bd008a 0xfdc1898793065e) (w 0x1a6e51e832e83d3 0xfdc1ff83130c42 0x1d5429b81e90fde 0x1f2c10984210726)) (q (w 0x199c342842308c6 0x25720f4c74100d6 0x1241ca839d07fe 0xc64197832d0d0e) (w 0x108617e83f70626 0x1e4c2e281bd1355 0x1d540fd85370a82 0x1441c983a70da2)))) (q (w 0xc4c197832d008a 0xfdc3a0806b0cce 0x124c01b82fd03d2 0xfe43a083050842) (w 0x7a639583c500d2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3284996),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,26391030702085),(13,10773348927599370608649),(15,125356473065513),(19,7674638256168252850309),(20,6789194545579406041221),(22,594282856272002791569641250949),(23,98967322140813),(24,2213848004917117222916),(31,13825794191),(44,55530504822801),(50,544759511306622050728527675525),(52,9371977432520805621886),(53,6510116881),(57,6778396717),(59,62871706505693199774892168),(66,100067639189659),(67,5071206583964293841118646878298295),(74,7822234725107067043972),(87,986386185466314899),(89,619035913110468662295442718866),(91,122608030015634),(93,9408668240540165546146),(103,110016751094943380050378796),(111,1335409),(112,14966202465),(113,8117535783463230546077),(114,1026939476591943827),(115,72846082535909922618753184),(116,64382089111547529435299997),(120,68010268676074399452938372),(123,454899299512557576),(126,55531914207237),(127,62129185398829),(129,10773132750418941878276),(130,10773348923201055662084),(131,10773348927599370608644),(141,810742502202318980),(142,1026919682631073957),(143,1026915284316102788),(144,1026919682362613892),(145,1026919682631049348),(148,161631296618535),(149,1324114368291700744),(154,574474002144125892829205790855),(158,1035923583082487942),(161,6174548013),(166,633899051710410190126558027938),(168,27203708975711765798461486),(169,604186074354943536044875022504),(175,51132458631176),(177,127558852591779),(179,9408924972110828724393),(180,216057927548972),(184,6510190600),(187,37936641048584),(188,968354193227153521),(189,3959857188),(190,102266259734690),(200,9445818464106941382829),(212,8523210791),(216,9002880407713986551985),(217,5192891141994123632034088530215056),(219,125355601207437),(220,69826572492892),(225,1783457341564592145),(229,4501208238510296932360),(230,283753167957860360),(236,1825610005946730834099199482855440),(238,22542538678277),(240,837766848812695697),(242,7121294490099111927953),(244,628943666104119531227860738174),(246,32988905766917),(248,869296994543485073),(258,219906218295347),(265,6510207044),(274,67077457584181),(280,846777897163456660),(285,104465954169013),(300,56631627399206),(301,134702926594231),(302,572024229798355023),(303,572024230804594735),(306,66498963579883003948712076),(307,9003029036947452944562),(310,140200686051509),(311,1099002567986733211),(312,77380144655278989490167977),(315,292767513970974741),(322,1819524076029878332),(325,270245117787709469),(328,572022031446220829),(329,5369266217),(337,77078282130749907755303060),(338,103915929854108),(343,4686022498752313917487),(347,9224241334949502181530),(348,1148524020670759074),(354,105565935550637),(356,139650796011693),(363,7121294493398921978018),(365,508942496182009901),(366,77379554490085665703985309),(367,7248535643),(369,3557105669),(377,77378373722800370482413725),(378,887298196832829572),(379,896305396087570564),(380,950348591616016516),(381,124804368744580),(390,116561924366468),(391,125358017388676),(392,125358554259588),(399,117661570228358),(400,126457663250566),(401,126458200121478),(411,224306412503116),(413,923326993851793540),(415,62126769553453),(416,932334193106534532),(418,279801652587471656092023791660),(419,986377388634980484),(420,6510329947),(421,119860593524899),(424,6241755206),(429,8855473082259450224692),(434,9002984002601856114836),(441,531481387455864900),(444,108312969494662),(464,77077913200372033191690400),(465,6510215247),(466,6510190609),(470,238713322789208069),(479,14027382825),(480,544758907139085330224533110845),(481,26844282963),(487,1031424932129874068),(488,981902380739747986),(489,77380144857966263972266129),(497,990910679573102740),(501,9261364524272049627284),(509,77077913394053208803508400),(514,4353873005292334759986),(515,26844323923),(520,140202431144134),(525,69826572509278),(542,8523358261),(573,554007632735428646),(575,508962287794004021),(577,35667333523754324494532645),(578,65289853238753650522161189),(588,1062977070777794724),(591,1071984270166614182),(593,36876591429803774273183794),(612,72544330867513709645316279),(613,7248240693),(614,33551012273072582468943916),(615,454895451490336772),(616,508950742452011053),(620,67077793497165),(628,131957301805228),(629,130307430383788),(632,279807093676060184251115978796),(633,127005875413161),(635,4686022498755535536175),(636,54980682227716),(643,8892375605650314879142),(647,631419546256495266526410383522),(648,2292179708976433390155883748900908),(649,1144046262788145326),(650,1144045712428351662),(652,67076987822125),(655,11953999126450166874161),(662,9408924972108614082722),(663,9408924973208125710498),(665,10773132750418941878293),(666,55531914371117),(667,5152328798366254016206602819846160),(668,77380661380311127124451497),(678,459399050916364327),(681,1103503968993730758),(700,9002970490152766119957),(705,139654822838458),(706,59380406452284),(707,4362584109),(714,1098995418006036541),(718,69219305176161721517637780),(719,9408924967160811716770),(720,531481387657076783),(721,14832607354),(722,101167352160422),(740,2662404),(741,9445881518350417797303),(742,3219460),(743,3252228),(744,9445602263833815408807),(745,213858904293420),(746,3317764),(747,3350532),(748,945855437886095507),(750,3252501),(751,28589181542404),(752,3318037),(753,596758434082315238355125010601),(755,3219749),(756,3252517),(757,2662693),(758,3350821),(760,3252519),(761,25291452112900),(762,3350823),(763,213861052039244),(764,216060075294796),(765,217707194990636),(766,222105241501740),(767,224854020571180),(768,33852284393686771224117264),(770,77078245412924138787963070),(771,1040432681274720425),(772,220458121805900),(773,7248248891),(774,77078245372373043128402000),(776,3252549),(777,3318085),(780,3252551),(782,222657145061452),(783,8560329705973257527431),(784,217709342736460),(785,3187055),(786,463926291520200745),(787,756685010740740136),(788,1026900988382969956),(789,116558031536260),(790,3542193746400837730332),(792,864771401797632064),(793,1143994578694602878),(797,1080944183911415920),(799,117657543164036),(802,100065357119620),(803,1035908187637710950),(804,1008886589873487968),(805,869295895434641580),(806,657604719426961424),(810,8486515702584238030985),(811,1040435979876753580),(817,459389704396144644),(820,62871780468320326447669384),(821,8117540287063797563573),(826,810728206269186100),(832,69826907979835),(835,981897982156251301),(837,55528894136325),(839,77077913344508114605703313),(841,33851730937318615227170820),(843,66498484113164671900614789),(844,490917101146767368),(845,26642792516),(847,7859209291242790887558),(849,8523726942),(851,13503584176538181550119),(852,77379554476576516559511712),(853,6509797393),(854,734156016010969188),(855,17047142519),(856,163857),(857,90717293437029),(859,1148550411634647238),(864,140202833797333),(870,217707664891948),(875,454900949786730537),(881,7248511027),(885,29319771904421380357472300),(891,104465954168995),(894,2213848004917117394964),(900,9445881521099398504638),(903,8892371083905927143593),(904,9408668240540568223906),(905,8523358268),(906,62129185456164),(907,62129185497105),(908,69823350874141),(909,77380661380311127124476073),(910,98966516015165),(915,1148550411634647206),(921,9445881521098123124919),(926,454914143926263849),(930,9003096605238333579460),(933,54407786769205916978675764),(936,77380144857964065150337196),(937,73753330478608783041462468),(939,69826907979838),(940,6510329933),(941,7564052382712138514580),(942,869298644079460514),(943,1153061708313116883),(944,8523579452),(945,531485236082286662),(946,201766424133708),(947,69826908110942),(948,869298643609600157),(949,8523726910),(950,67623992074276),(951,12819243073),(952,69827176415294),(953,3320765255823988736044),(954,9408924976506190790818),(955,828762948696875143),(956,9002970478057333629075),(957,101167352135743),(958,1013428127954018461),(959,104465954168979),(960,125358352932996),(961,14966071376),(962,8560329705967418114056),(963,9224471039422762508469),(964,1148522920622260386),(965,56631627382820),(966,572022030372397118),(967,116010826260646),(968,2393579379407687608887615991267372),(969,1144045712428294318),(970,9224371956933029240979),(971,9408924951217222000800),(972,80273342496881),(973,633883637574137181230851162269),(974,7584096350),(975,9003029041897000100018),(976,1103486374659940518),(977,33854018585810625662386222),(978,8523358267),(979,118761685950535),(980,8523358256),(981,8486475169637500248198),(982,3800290512154562715652),(983,633883637795502616463772221585),(984,6174507067),(985,15905800252),(986,1148541614467727558),(987,53332622925904),(988,72846082535910472508784797),(989,77380144799411770892746909),(990,8523620432),(991,9224471039422762541239),(992,454892702644117542),(993,7010591510949131485192),(994,8523710556),(995,138001461469350),(996,131956697645165),(997,7584096348),(998,77077913376038257987870882),(999,1148555905367113890),(1000,4362510384),(1001,67077793128493),(1002,62128917299217),(1003,14026547292),(1004,15905800284),(1005,633883637721715641268445642897),(1006,6778798157),(1007,4698177577),(1008,1819489987478298665),(1009,8892402627796626964589),(1010,67076383940677),(1012,9408924972107674493094),(1013,9002857885317668872356),(1014,8892344074404938391697),(1016,62128917102633),(1017,62871263824369476659413128),(1018,6510313489),(1019,9003056068993059692581),(1020,9408938480159858057363),(1021,62128917102660),(1022,633902376256405123706014400657),(1023,106115624263861),(1024,1076464776895717551),(1025,8781695141208258961583),(1026,1122324),(1027,92370050818182),(1028,9002839869819446468756),(1029,11275468809),(1030,14966071388),(1031,73753182891143744342892677),(1032,8560320698775009263749),(1033,67077793423452),(1034,3556835333),(1035,55528894357545),(1036,62870636653085369849487502),(1037,6174507059),(1038,50581561843732),(1039,604181237950603217833564741682),(1040,9224471039422963835027),(1041,122060287959253),(1042,67077793030189),(1043,604183655986736918782690312340),(1044,1099005867796832419),(1045,66498890031566697129222185),(1046,9002984003701568995476),(1047,4362469405),(1048,486444288650280980),(1049,9445818464106941358256),(1050,3221561382),(1051,1085473625552068770),(1052,633902377326298265033976938658),(1053,572024230469492830),(1054,1022438075987951764),(1055,8302007728900404797638),(1056,69823350825001),(1057,77078245444448234050519202),(1058,9408965501208202059959),(1059,981897982156111924),(1060,8523726913),(1061,531485236082286630),(1062,60150848751903525773131908),(1063,1144046262788087982),(1064,38387490413869084560539692),(1065,628946386445513122120251998384),(1066,31888924573700),(1067,7248248883),(1068,77380144799411771631214737),(1069,4686027002355162865734),(1070,77380144799411771631329440),(1071,77380144799408473029337248),(1072,77379554476576516559077533),(1073,67077793423420),(1074,1062977070777933987),(1075,1153061709118423151),(1076,126457663250575),(1077,62126970511368),(1078,77380513590157164810723488),(1079,1026938374059368485),(1080,8523251547150365376687),(1081,1076425189040603206),(1082,9408924972108949561510),(1083,8523595838),(1084,9408708773487305965734),(1085,123709958054101),(1086,33853944789819433645621292),(1087,1013430327178879186),(1088,531486885349703759),(1089,72544146377521985036869703),(1090,1085494519158849702),(1091,73753330465064441470066705),(1092,131406002446470),(1093,62129655119889),(1094,1040432681274720391),(1095,9261364533069014925476),(1096,76775792421429218662326420),(1097,8449437547608159715461),(1098,1076461478293684399),(1099,101167352160431),(1100,9445818464105330507885),(1101,12818833502),(1102,14026793057),(1103,1148541614534877394),(1104,127558852722851),(1105,66497856797758229383905413),(1106,5369282601),(1107,6510329885),(1108,9408708777335999340706),(1109,1153061708312854707),(1110,8892375605650516533455),(1111,77380661380303427791585442),(1112,8523595841),(1113,77077322904561673680732317),(1114,40546139675099903163493854070885802131),(1115,73753367372096930460311721),(1116,794701),(1117,9003002018100078084165),(1118,508962287257034793),(1119,9002857885867424759941),(1120,59380406648868),(1121,62128917086216),(1122,62128917282893),(1123,118211594469471),(1124,8523620444),(1125,981897982156013608),(1126,2751700997),(1127,6510313563),(1128,69826572197929),(1129,62126769537065),(1130,572022031244574779),(1131,869294794445389840),(1132,8892375605650314944687),(1133,69825498669085),(1134,9002880406064719110308),(1135,73753035317191154599231637),(1136,73752592536779443454517405),(1137,981897982156210240),(1138,572022030170726447),(1139,1144034165945630846),(1140,104465887019047),(1141,1031427681043259561),(1142,69826908004411),(1143,66498963705999737574629509),(1144,4949479940808019833877994675536005),(1145,62129185767492),(1146,69826572492860),(1147,1026937271796768828),(1148,544758907139085345617897300116),(1149,564567156693471044646867304605),(1150,6174498845),(1151,1220616),(1152,73751559392992931148497044),(1153,9002880406064719110292),(1154,1148548762098712766),(1155,77077913330981370322133154),(1156,9003051565391419875492),(1157,119861130412236),(1158,8892402627796626940069),(1159,60480052568102),(1160,109413085077638),(1161,6174548027),(1162,8523620414),(1163,7121271975400583848105),(1164,8523751521),(1165,122060220833990),(1166,6778568709),(1167,531481387656945711),(1168,59380540940324),(1169,531481387455995983),(1170,335892),(1171,261234070108045351),(1172,77380661380308928101482672),(1173,59380540940356),(1174,2751774756),(1175,1783495277937410077),(1176,77380661164111953510400169),(1177,55531578957860),(1178,9445881516150925017278),(1179,9003002018100078477460),(1180,572024230804987983),(1181,7121271967702995574920),(1182,959372835784401053),(1183,490947890089598984),(1184,1468281787263877198),(1185,532539),(1187,1783478785128644684),(1188,73753367372096930460377261),(1189,1148548761762906235),(1191,33854018585804027250196524),(1192,8523620381),(1193,33853944789827131569438764),(1194,33853944789827131770781740),(1195,122060287959111),(1196,1008926177124515936),(1197,73752887684684622807072900),(1198,49483258363908),(1199,9003096605238333579428),(1200,77378373754336014173970577),(1201,1819489987679658030),(1202,1013431426489106595),(1203,756690503667785768),(1204,62129185620016),(1205,14831853662),(1206,50581561843748),(1207,6510329873),(1208,1098979476296196244),(1209,118761685950662),(1210,9261364504478491115668),(1211,122060220809287),(1212,959366236432547868),(1213,122060287959187),(1214,4362469421),(1215,15436906723),(1216,139654822863034),(1217,4685803661782650067636854369566852),(1218,9445881521099398168751),(1219,16845078588),(1220,4362584123),(1221,77380661380311125580972207),(1222,130307430326404),(1223,1144006670839177256),(1224,794703),(1225,1468229558985146436),(1226,531481387456012367),(1227,7583858705),(1228,1035925232349929606),(1229,9003002018649834406021),(1230,9445881516150320775343),(1231,8560118009301034123397),(1232,9445881521099398504670),(1233,9003029038596586119315),(1234,4169455102501000265774),(1235,9445881514501254799550),(1236,9445881516150522241214),(1238,3557179421),(1239,118761685926095),(1240,77380144857964063606808745),(1241,35738288988177),(1242,72846082666534654589804701),(1243,999917878962151559),(1244,72846340682231216505757705),(1245,604184865318429938479590047876),(1246,4362584093),(1247,72846082666534655126773920),(1248,69826572509246),(1249,2751627281),(1250,77380661308244735987212496),(1251,981897982155915292),(1252,14966317121),(1253,131957301805245),(1254,122060489294039),(1255,9408938480160462250162),(1256,35737685082148),(1257,62871706577752443885592712),(1258,128108541542441),(1259,100617260679231),(1260,13503584177088541343783),(1261,1148524020133863590),(1262,8449437548707872800916),(1263,27203708975713965023117358),(1264,459402900347912231),(1265,628943362212281995258244399230),(1266,4362584117),(1267,1837528577726980174),(1268,9408924972660920205478),(1269,869299743725289634),(1270,10847216996728672141352),(1271,1040457421293019305),(1272,4888516330822665503396764843049092),(1273,117110136324243),(1274,69825498357789),(1275,67076383744045),(1276,73752924623204367514050724),(1277,50581092057133),(1278,17047535735),(1279,116558701961237),(1280,67103352950438942177542276),(1281,1144013267573112852),(1282,828762948696023100),(1283,4686022498755535536207),(1284,62129185718308),(1285,8560329705974398263431),(1286,60814756975272601977334515503026651196),(1287,49483593924684),(1288,130306356584580),(1289,35737685041172),(1290,131399223705680),(1291,1012671828542308838566980337693),(1292,38085295888475773427105836),(1293,3221561380),(1294,55528894365737),(1295,454892702644117512),(1296,9261364524271848161428),(1297,126457663250599),(1298,14966988897),(1299,508963389520125993),(1300,4686022498755535159343),(1301,8523710524),(1302,11207573545),(1303,314470321470447075264389660716),(1304,490925348289396781),(1305,5369282577),(1306,14905541233588763631669),(1307,77380144799411771899764896),(1308,35738356121604),(1309,76775645027646455489609894),(1310,3252233),(1311,9372044968920882782356),(1312,1842034374364053553),(1313,58337681405931764137042065),(1314,1013431426018943123),(1315,98965710602249),(1316,77380144799410672119685280),(1317,53331011706888),(1318,1819516376227233845),(1319,69826371108929),(1320,98967321214985),(1321,633883637574137181230851137681),(1322,990910679572848773),(1323,12349530275),(1324,104465886920755),(1325,71939609694265668510605484),(1326,66498779238544706290983045),(1327,55531914305541),(1328,8560329707623531487365),(1329,32989308690452),(1330,64381941429492603098791988),(1331,13355221000),(1332,5369266193),(1333,1031444175731146949),(1334,1747451636101980164),(1335,9371770246591545376894),(1336,8523265057949247439010),(1337,73751596286481079238762665),(1338,121500397379620),(1340,3557007368),(1341,3557105693),(1342,6510133265),(1343,77380661420846272550281435),(1344,1220649),(1345,531481387657338959),(1346,9445818464107209818161),(1347,104465954168883),(1348,7423676388583081296061343298338879),(1349,73753367372096930460573892),(1350,69826371108911),(1351,1080987068756901952),(1352,1459221260218761286),(1353,27447959573),(1354,38484316323845),(1355,1080995317645107374),(1356,77380661375799829842084023),(1357,70124449861227770748911780),(1358,8449568153646822473861),(1359,1013431976379195590),(1360,999917328869752840),(1361,405366852517535752),(1362,137455329755299),(1363,896320791733747847),(1364,77380661420837475651690679),(1365,3557007377),(1366,14228258825),(1367,17047404663),(1368,572024230805119023),(1369,1035947775090065607),(1370,9408884439714182652111),(1372,4949474987839121394242693149343949),(1373,999917878962077875),(1374,7121271975400315388066),(1375,532373460936253588940776022109),(1376,55617081735402543207481477),(1377,633893309312767021187264168093),(1378,9408843898519966613556),(1379,4021822604766240948252),(1380,134154512785531),(1381,515045322516465976012119834758),(1382,332155637814299985588430173539112204910739),(1383,8486502191235264528518),(1384,633902378027481726860758859910),(1385,126457864577158),(1386,139649252237438),(1387,1144040210507669630),(1388,1144046255203950686),(1389,5152328798366254016206602752737296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742192,get4 s2742192 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742192 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fc0fd8a1b0da1 0x1f9e1c58ada8843 0x150406280d10b89 0x118421183930d0a) (w 0x1f9c343840f08be 0x199c3a080f30842 0x1ac2498ad9086e 0x17163a0843705fa)) (q (w 0x804113821d0dcd 0x1f9c343840d0ac6 0x10dc2e2827315b2 0xf14079806b03d2) (w 0xfe43a08ad70aca 0x124c182848f05fa 0x7a6034872b07ae 0x1b9c38689030df5))) (q (q (w 0x89e139828f0512 0x68c0c181710ee5 0x123e02881471436 0xdc4231839d12b9) (w 0x44437382210122 0x239c1b8848f0da2 0x15dc1138685085a 0x162c37185910aea)) (q (w 0x24dc20b80f309a6 0x1d040f48ad70aca 0x89e395806907f2 0x13fc32185f513d9) (w 0xc4c25584a70356 0x117c21b892307ee 0x145c20b83c5027e 0x14ec0dd8792891f)))) (q (q (q (w 0x118c21b839307ee 0x6fc37d824708be 0x3cc0a38a1b024a 0x1442af8417078a) (w 0x1d3c4fe848f0da2 0x89c24a84770e8a 0x1d042b281e9126e 0x1cac56b806907f2)) (q (w 0x10dc4bb84a6844f 0xea429b845f09da 0x11dc3a789fd08c6 0xdac1af84950e8a) (w 0x24dc20b83c5044e 0x1d040f48ad70aca 0x89e395806907f2 0x105c11387cb0ea9))) (q (q (w 0x2b5c2b281e9126e 0x1cac03483f90e82 0xcbc01184f883d3 0x1b441898051124a) (w 0x1d5421b84c307ee 0x118c3e5845f073a 0xfe43a08481078a 0x124449b841700d2)) (q (w 0x2b5c395856503d2 0x10d4216800880d3 0x89e21b896a83d3 0x22247c319107d) (w 0x124652a842f0852 0x1d3a249c01f0241 0x124c36844f98f16 0xa3c4b6449380d2))))) (q (q (q (q (w 0xe1447384350d0a 0x105c1f983f10812 0x14de1e280f314aa 0x103c06388a70d09) (w 0xe0c03c440f886e 0x199c2078455071a 0xe3622c843712de 0xea4333891100f1)) (q (w 0xfdc18988a50726 0xe361e283d9071a 0x135413d87f50c01 0x23044b68a1b102e) (w 0xe3449b841714ea 0x5fc0c681930a6e 0x7c373811d02d6 0xc01580370066))) (q (q (w 0x1b443a480f30926 0x4763958069036e 0xf14248844b07e1 0x112c4db438d87f2) (w 0x10a404c88e70c66 0x15a433583e7085e 0xfe41e2838d0242 0x15a456a895a871b)) (q (w 0xfe41c680370242 0x1cac1e2811d0e82 0xf1443f411d80d2 0x1bec0998246871b) (w 0x2d406480d5058e 0xf6631983210112 0x6541ec831d09f1 0xe140b5816f0326)))) (q (q (q (w 0xf7c1f983f10246 0x1d2407985550ad2 0xe341e2803705fa 0x64e01b83c512b6) (w 0xce419e845507e1 0xf140c9830f070b 0x9341634193806e 0x83c163c607048e)) (q (w 0x5ac0b7831d0c66 0x13cc22a812307ee 0xcf437d84f90266 0x64c1fc830f0672) (w 0xbf43a483c501e6 0x4cc1634193806e 0x48c0b5816f0df6 0xc74319869f0102))) (q (q (w 0xdc1e286b907e6 0x3cc27c819307ba 0x1a408e82fd0e92 0x13e43a440378e56) (w 0xf8c20b8a088327 0x28243aa42c78eaa 0xf1407983e1082e 0xb1c045883087b3)) (q (w 0xf642b486e709aa 0x18ca163c0f30eaa 0x1c3404b824d0eee 0xa0c37d82010d0a) (w 0x22c1118221051e 0xf7618e83f287b3 0x8a431987770df5 0xf643738099045e)))))) (q (q (q (q (q (w 0x1cac08e80f30066 0x1d8c0d58a188453 0xc643a784790956 0x154a1ecc3710626) (w 0x1d0447383d9101a 0x1a142188435085a 0x13744b6828f04f6 0x105c2b488c10dce)) (q (w 0x3cc11483e307ce 0xdc1638517078a 0x8a639580690e92 0x214a1ecc42f1491) (w 0x10bc1b5835f031a 0x13cc20488e70246 0xf8401983f1135e 0x48e26083c507ce))) (q (q (w 0x48c2b489d10dcd 0x1d2416380f30e1a 0xf744cf89e28247 0x4cc09181f9049a) (w 0x151435789fd0982 0x1d241e282c70452 0x1cac034811d006e 0x181c18e8a6e8247)) (q (w 0x2744386418d8e1e 0x2b6418e88c68453 0x83c0c6c18d0c66 0xb1e35789fd0c0e) (w 0x934163810b14e1 0x1ae427986e70452 0x27f42a283c501e6 0xb1e1fc87410d5e)))) (q (q (q (w 0x29c4107810b0319 0x1d041e286b90c0e 0x118a0c6c24d07f2 0x17bc20b89ed064a) (w 0x88404585cd126e 0x8042aa82070dce 0x1eda1efc4790602 0x173c1fb8621086e)) (q (w 0x12ac1898325062a 0xf141ef8243024a 0xbfc23c824d027e 0x64c3a480f30602) (w 0x1d04079818d0e9e 0x11820c6c2c707f2 0x12ac31083250876 0xbfc18085f30b9e))) (q (q (w 0x64c23c85a1132a 0x2a820c9c7490e9e 0xbfe19383250f06 0x199c3aa84210bc5) (w 0xcc41c983a9074e 0xa0c11143018e82 0x64c05384f30dce 0xb1c38680f3027e)) (q (w 0x1a408e8037031a 0x1cac09183f90e82 0x4fc0c984d30602 0x63438682ff01e6) (w 0x48c1fc8741058e 0xf14034811d006e 0x152c244848b0e56 0x64c27986e70452))))) (q (q (q (q (w 0x4fc079818d0e1a 0x48c16383f90e82 0x1a408e80370e92 0x61416a40378e56) (w 0xdc37d40698316 0x23c1478222806f 0xde01b8736823b 0x2732091c34f0605)) (q (w 0x2641f2418d888e 0x24a20c9c5690792 0xfe41c642298b76 0xc0602288fe858f) (w 0x10241c1835f108d 0xedc1d88846864b 0xcf42198064864f 0x6f60de807080cb))) (q (q (w 0x211a0d9c1b30b65 0x162a1c1c3af076a 0xacc50b89a5084e 0xcdc304862f056a) (w 0xd9c016438d8ae6 0xb608984970936 0x1d9a089c31d12e5 0x7943ed43df89da)) (q (w 0x33435141e58f36 0x844044440f8ed6 0x159455c88468113 0xfc420685628423) (w 0x260c1f340818102 0x15941e2808107ca 0x1fe4287408188fa 0x123c0c68210881b)))) (q (q (q (w 0x140404421878a 0x109e49286ba8103 0xf9c04580331212 0x20408986750616) (w 0xf9e2b283c50d1a 0xdac24a84bf084d 0x29ac1b283e10116 0x15941e283e7108e)) (q (w 0x3841f7436588fa 0x108436e83650632 0x230a1b2c6e5078a 0x1aec02887f105fe) (w 0xd941fc86dd078a 0x38437242ff8dca 0x2084042841481c3 0xf5c535857d0ac6))) (q (q (w 0x1594206810d0936 0x1b9a042c4bf08fa 0x2121ebc6e51232 0x12fc23e83c5156a) (w 0x1b7434680e107ae 0x282c530867507f2 0xbfc25f847d06ca 0x19d456686d2810b)) (q (w 0x12f445b8a0b14c2 0x1a3423e80850aca 0x11043c286a281c3 0x20402883f90dba) (w 0x138424d884705fa 0x159434681530236 0x21425e88ad08fa 0x54e00280e10d76))))))) (q (q (q (q (q (q (w 0x1a0417fc8e50ee5 0x110410981710296 0x20402883f90dba 0xbf453580f307fe) (w 0x5fc271849512be 0x1594346856b02a6 0x21425e88ad08fa 0xcba040c0e10d76)) (q (w 0xc4c02881470fee 0x1b9c3a586b7024a 0x145c23e84a10902 0xcc1f44153897a) (w 0x138c3e2811b082e 0x15943a2849b09a6 0x1b4a019c4bd08fa 0x19d418e88850276))) (q (q (w 0x2041e280330616 0x21407086bb02a6 0xe3c0de40338aca 0x1b7420b87d68103) (w 0xe041fa86da810b 0x3860428469064a 0x38442384290db1 0x2682042c35f010a)) (q (w 0x11e447940e18b7a 0x2b1443d83bc82a7 0x1b6c28b833d0686 0x110452741bd8db2) (w 0xd9622086dc864b 0xe0620b88c90db9 0x25821c7c56107ed 0x12f445643bd83fa)))) (q (q (q (w 0xf9e544859a87af 0x11ba1c1c38308d5 0x1452042c473010a 0xfbe29d85410b7a) (w 0x1b4a1fac04107ed 0x103622086e713b6 0x276c122889b0dcd 0x103620686d3049a)) (q (w 0x1086026817700d5 0x1e3417f44278d56 0xb4c16881830d02 0xbfe220856b0562) (w 0x15cc35184a3062d 0x8142eb8023065e 0xcdc2b580a90786 0x81631086190c12))) (q (q (w 0x1aec098824d13e1 0x5fc102804500a2 0x21dc15a87730da6 0x15ac34080030dca) (w 0x1b540fe84410832 0xe9c372839505fe 0x25bc328875908be 0x90a1e1c7bd0882)) (q (w 0x24dc36c4455841e 0x42c1bc89eb0f42 0x19d402a802902b2 0xa620b868d08aa) (w 0x42e0fe85c107a5 0xf8c17e8a6707e5 0x10ec3b943d3878a 0x122e04e8a6488d3))))) (q (q (q (q (w 0x1b74225842f108d 0x2942113c409044e 0x91c1e98a230266 0x21dc15386d307e6) (w 0xf942aa84370896 0x12321e9c3c5044e 0x1dcc26e858d030e 0x117c3ac89390832)) (q (w 0x21dc3b381ad0566 0x15cc1e986dd0813 0xf8c2b282fd0dbe 0xf1421b822707ca) (w 0x15cc20442278ad6 0xf8c2b282fd0dbe 0x11042b583c507ca 0x21ea1e9c6dd0702))) (q (q (w 0xe02113c3d3044e 0xf141c24381885e 0x35c3f943858b26 0x102645886d487a7) (w 0x102402683d30ca1 0x2a402280510d76 0x28c0058a01086e 0x1a3401a835d06d2)) (q (w 0xd7605c83390116 0x2494120824d0d75 0xa9c15886d50da6 0x15541f8843710ee) (w 0x89c045835d07c2 0xd761e283850702 0xc9c06989c908d9 0xe0404586b10ca2)))) (q (q (q (w 0xd74337833d070a 0x26fc1ad4327844e 0xd6e43b876b086e 0xe321e9c5c107b1) (w 0x106c40988810802 0x3541ad83d30dca 0xe041a683270daa 0xf74370847908b2)) (q (w 0xe1410885730dbe 0x15ac19e83c50672 0x89c1ae866f0916 0xc9e14487128423) (w 0x89e11383c30915 0x19bc4118437114d 0x112c4234227844e 0x89c36e887b088e))) (q (q (w 0x1ef436e42118422 0x19a2113c21107f2 0x19bc0998a2301a2 0x93449783f70052) (w 0x1240fb86d30b9e 0x2a436a86bb008a 0xf0c17f88c9124a 0xea41ca86510882)) (q (w 0xf141138393073a 0xa610883f90dba 0x89e10883f906c9 0x8441fc88a70db9) (w 0x25dc1974227844e 0x29c113817705ff 0x24da014c3c50052 0x29e17e832b11fe)))))) (q (q (q (q (q (w 0x10643108a3d0409 0xe54464856b0d02 0xa421b87590f7a 0xa610883f90dba) (w 0x28ca102c4230cdd 0x35c32883930626 0x16fc54f808508d6 0xa437383f9089a)) (q (w 0x15941858936810b 0x153c2de85b08423 0xbf41d389370dca 0x188451e832f0662) (w 0xa43738371070e 0x89e18980850dba 0x89c423857d0f29 0xa437383f70916))) (q (q (w 0x3445234227878a 0xa7c03180c90662 0xe9c26a860d0572 0x15f419080e10dca) (w 0xa4373868d0686 0x1b7c18980850dba 0x40a031c48b0422 0x1fc424485270302)) (q (w 0x6ac27f83a709aa 0x15b423c876304b2 0x187437085e50c82 0x211c1b883190bee) (w 0x5c10886df00c6 0xfdc18982270cea 0x1b7401483c50916 0x7c403e4063810a)))) (q (q (q (w 0x2a84328839301a2 0x105402884270162 0x103442386bb0afa 0x10c020831b007a) (w 0xf14346806307ee 0x21436e80290dce 0xe4c068807680c7 0x1442138aa10ca2)) (q (w 0x10401e840d0d76 0x1de1e283f70086 0x1b94053854f01c1 0x1b9c3f888a50fbe) (w 0x29e04286dd0052 0x16f42cf84e50a71 0x1cc1bf81d88207 0x149c290804d034e))) (q (q (w 0xe9c26a879d0662 0x29c35d81030dca 0xb2c01486e70d1a 0xcc36f80850dba) (w 0x40e2de8934814f 0xce418980a70641 0xf14031807707ee 0x992031c0850dba)) (q (w 0xe42458057000a 0x7f43cb807b00fe 0xe4c32880d100be 0x1e74372846112de) (w 0x1b7421b8ac508a2 0x1b4c01486e7010a 0x81420f841900c6 0x18e20b80850dba))))) (q (q (q (q (w 0x6fc3f085e30d75 0xab44ef40778daa 0x2164a182d305aa 0x15444f483ed07c1) (w 0x4cc0b384c106ce 0x1e7437286d300ee 0x2143f086bb0726 0x10dc23083950c3a)) (q (w 0x2b144a18419069a 0x113436e83c5082e 0x18c36a80290dce 0x29e039879080ef) (w 0x1b7c53584e106dd 0x1dc370856d014e 0xe54328805f010a 0x250c230896f0726))) (q (q (w 0x1064337879d0dca 0x114422984370846 0x1b7403186d5069a 0xa43738ac5089a) (w 0x3341684077882e 0x16dc27685210b12 0x1b9403b83a70f3a 0xa437380630daa)) (q (w 0x16240e38510814f 0xb441698989067e 0xe9c3ce80a7054e 0xd3436e85c70832) (w 0x29e03186d50dca 0x29a0ecc3f9113d 0x29e01486e70d82 0x1b9c1fc85bb0705)))) (q (q (q (w 0x7c603b84170052 0xee402f804100f1 0x11432881fb07ee 0x249405486b10d76) (w 0x108c337808b0916 0xf1419e81f10dba 0x7ec35d420580ee 0xf402087df00f2)) (q (w 0x19441e283f70626 0xbfa113c07700d6 0xbf41098621147a 0x10641028213926e) (w 0xf1405381f10dba 0x105c03b833d069a 0x5f40da84b4814f 0x31c272853104d2))) (q (q (w 0x26cc35d40c786de 0x17c1b686510bc6 0xb4c13981bf018e 0x268430282a705a2) (w 0xfdc1ed83210a06 0xa437383c507e2 0x29c2a8854f0672 0x1a3420b80770916)) (q (w 0x18c36a833d03e2 0xee45238aa0818f 0x1dc1e280c70726 0x14842e38866818f) (w 0x16c20dac393076e 0x1b742e383a7142a 0x34c23641f18dca 0x19440da81f107f2)))))))) (q (q (q (q (q (q (q (w 0x31c37284d50e2e 0x105c03b80290dce 0x1b7c2a780630daa 0x1b72063c0a70aca) (w 0xf14337842303b2 0x7c20dac0290dce 0x1e20f8c6e509aa 0x14435d81fb07ea)) (q (w 0xee41138177008a 0x1084328805f03e2 0x31c1f883f90dba 0x159436f81b50172) (w 0x1b9c1e280a70a9e 0x29e03180770052 0x173c063c9910c41 0xfdc189891d02ef))) (q (q (w 0x106420f8077078a 0x122c10941b58dba 0x159420b8077078a 0x2fc45d832c840b) (w 0x2fe03c80750726 0x2fa109c7751085 0x1b4a05fc05d03ea 0x105405880bf0426)) (q (w 0xf402088470afa 0x19441fb83130636 0x1b7c2b282050842 0x1b7420f8419036a) (w 0x1dc05c80a7078a 0x1a3401486e7082e 0x2fc1fc83f0817f 0x21ea05fc077078a)))) (q (q (q (w 0x7c436f41b580ee 0x1e5424581790422 0x18c05f86e5036a 0x105c03b80290dce) (w 0x1e4060807c83e3 0x7840f883f70082 0x13402886510d76 0x1b741d38aa1008a)) (q (w 0x10540de80b1036a 0x1b9401486e7078a 0x1a3420b8077017e 0xe1c2e385b08083) (w 0xa437383c507ee 0x211c03b8063017e 0xf140ec80a70082 0x212020c0290dce))) (q (q (w 0x10643e98943068a 0x211c36e8371083e 0x1042b8857d0d82 0xa437380bf0dca) (w 0x10605380630daa 0x10433784230db9 0xa444f86e68083 0x10403bc3f9078a)) (q (w 0x29e0dd85128083 0x2fe2b6891f10a9 0x91a060c0910b99 0x6d62608133093e) (w 0x28e20dec08f0cf1 0x78616882d50392 0x7c615682a90ba5 0x200c0ddc1bb048d))))) (q (q (q (q (w 0x222425b42058272 0x84e1e6800b08fa 0x81c131823d0469 0x126c5088496844f) (w 0x11f4043823b0456 0xf242ac80050ace 0x84c25a4087879a 0x11f40418087044e)) (q (w 0x8bc46f40878ace 0x9ac2ec80990476 0x11f4043856304de 0x19da043c567040e) (w 0x237a109c6ff0512 0x125c0cd82390132 0x11f409c817d022a 0x21c0088567040e))) (q (q (w 0x125c27180a6844f 0x158c0be822f0b56 0x20c10282470486 0x21c0088567040e) (w 0x89c25a84b7070e 0x66c11c408388fa 0x89e2b38115092e 0x20c113820502f9)) (q (w 0x81c23e8011010e 0x46446f88928107 0xf4413340878ace 0x138c1a1823902fa) (w 0x46424b831f11be 0x1cda115c5670006 0x98e380822f9092 0x213425b813b0c55)))) (q (q (q (w 0x81c12480870106 0x21e131869d08fa 0x237c184822709d1 0x464115849b092e) (w 0x200c076813b05ee 0x81c23e84b50966 0xc32115c0830ace 0x13a43a984970232)) (q (w 0x1f3c2b183d1067a 0x20c2b3820708fa 0x89a131c22b0a06 0x81c23e811511be) (w 0x13b404342678ace 0x81413382630456 0x2522043c69d040e 0x2a2c007422b8ace))) (q (q (w 0x9ac2b183c714d6 0x81c258831f048e 0x2364115817d0ace 0x141404388a108fa) (w 0x464496862684c7 0x4ec092826981e6 0x126c40882f484d7 0x9bc4f7826a84df)) (q (w 0x20c13184b70276 0x21c450847d0ace 0xbdc08c826e84c7 0x11f425a84b30276) (w 0x21c45080830ace 0xbfe3cc863a84d7 0xc2e2b3826f0232 0x45411383d50935)))))) (q (q (q (q (q (w 0x213c2d587890ac6 0x4ec25b8205048e 0x159c103847d0616 0x9ac04388a10106) (w 0x24b2043c26b04c6 0x189c17b8885024a 0xc2c07981110232 0x159c23e808304de)) (q (w 0x1f7c54d8626840b 0x12d4295831305fa 0x1ad443281630936 0x1c07580ed01be) (w 0x159c23e8083040a 0x89e18e861e840b 0x125c004850509d1 0x11f417a83790612))) (q (q (w 0x9a424d42638ace 0x99c0be879f04c6 0x12cc0b181250272 0x159c10384b713de) (w 0x21c11382050106 0x141c274416388fa 0x243cf817d0272 0x46424d84970612)) (q (w 0x159c103826705ee 0x11f411382050106 0x20e04381630632 0x1c07588291375) (w 0x21c11382050106 0x1ad2041c56708fa 0x12f4394408781be 0x19c0cf41638106)))) (q (q (q (w 0x21343ae811509ce 0xaec4f581b108aa 0x19e2b382070492 0x22fc01a89cb0939) (w 0x115442681191126 0x21c2b3820708fa 0xd604184af097a 0x61c08385eb0245)) (q (w 0xb3c50d88a5004a 0x1bfc15381d30fbe 0x85422a8249048e 0x61c51541b1840e) (w 0x188c2f686a7020e 0x48c1cb860f0c2a 0x20d450d88a50a46 0x1f7c17e849d09a6))) (q (q (w 0x11f4250848103a6 0x46400b8567042a 0x8fc0338034840b 0xbdc10286ff0492) (w 0xc740b186c30362 0x21c25f82070902 0x20c2578313097a 0x81c1248242806b)) (q (w 0xd601a871e80cf 0x1b120d8c9250d89 0x12f439a42058fbe 0x61c14242638106) (w 0x148c08381ab0a02 0x184c26986230bda 0x48c24e860f0c2a 0x22940798025072e))))) (q (q (q (q (w 0x74c17e88351436 0x128424086c5040a 0xc4c25f821508fa 0x1c0413185670106) (w 0x19e04184af00ce 0x203c205836b0011 0x2d2083c5670422 0x61e18283e9086a)) (q (w 0x27cc4d188b50826 0x1a7c2b1810705ee 0x19c18e8319078a 0x159c103847d006a) (w 0xd604184bd010e 0x19e20983c5030d 0x19c00984530b05 0x27cc4d183f70826))) (q (q (w 0x81c1e28563006a 0x18ea033c56708fa 0xdac4e5410782f2 0x84408c880f0472) (w 0x16a405341198ace 0xfdc25d82470716 0x28408c41798276 0x41c04c80668233)) (q (w 0xf142b181790232 0x12f42b3820708fa 0x6ea033c0350106 0x81c0be8a5b0272) (w 0xd404184bd010e 0x8e415080b4820f 0x268c2098107022a 0x208404c820713e6)))) (q (q (q (w 0x296a05ac47d0ace 0x202414a875d112a 0x159c10382491206 0xd404184bd010e) (w 0xb540e986c48233 0x3cc11c82730e6a 0xa1c4f041798ace 0x74c46982d3028a)) (q (w 0x12840bc87350d8a 0x20c25e84bf040e 0x5e6033870100ce 0x61e2b3811513f1) (w 0x2ca08cc11902f1 0x15fc3c4823f045a 0x21c10381750a26 0x4ec25d81070276))) (q (q (w 0x464050809f0676 0xd404184bd010e 0x61c19e8339016a 0x2372059c47d060a) (w 0x159c4f5875d022a 0x3c4e780a68233 0x14343b58736814f 0x159c10382a7014e)) (q (w 0x12ec27680b3097a 0x19c01a847d0276 0x13b411740a78106 0x19c01a847d0976) (w 0x92403387010276 0x4ec10380a7047e 0x14344e7800e80cf 0xd409d84bb00ce))))))) (q (q (q (q (q (q (w 0x11f410385670166 0xbfc05088f0806b 0x12f42b380b3006a 0x46201ac0b50106) (w 0x12f4043823b112e 0x58a033c2490106 0x28b412340a7806a 0xa6415081068167)) (q (w 0x1c4444840b58472 0x2d2083c2071012 0x20bc50d867701e6 0x159c10386c303a6) (w 0x20c25f80a7006a 0xd454086c2814f 0x20e0538083097e 0x20c03380350dfd))) (q (q (w 0x15945358494806b 0xdfc20087a280cf 0x1dc42cc81a70a36 0x8941ac856b059e) (w 0x20e14187610ae6 0x29e214842f1195 0x16440d283530ee5 0x50c48982d505a2)) (q (w 0x28341ac8764816b 0x15cc2b587610b1a 0xdfc2b9858f0802 0xae20b1c76b10ee) (w 0x1a320bac2bd0d22 0x27942ca81798ad2 0xa0c0bc418785a2 0x27643b141798b2a)))) (q (q (q (w 0x1a3a0d5c56d04b2 0x61c34e41bb81a6 0x1baa102c695054e 0x1d6422f84610832) (w 0x8be1268916845b 0x15c42a388730b71 0x37e06f86ac84b3 0x122a131c5690ef1)) (q (w 0xa6c5394267813e 0x9ae2be8aa884d3 0x462137c3c50b39 0x1403241198576) (w 0x41e4b8810680cb 0x221a142c89f0645 0x2c415b4295827e 0x29fa058c5810ed2))) (q (q (w 0x2ba15bc5bb0afa 0x1e2445740af841e 0x5d410287888573 0x1f3c0d784b4840b) (w 0x2417f41af8aae 0x15d4200858e859f 0xc6e0c084888617 0x8fa18fc00b159d)) (q (w 0x1a8a190c24913d6 0x1a8a191c37b06fa 0xcba195c37706ea 0x1724091c3310246) (w 0xa9615285d0867f 0x63c0d9886d03fd 0x63e15e82f105da 0x25d20d9c5bd1251))))) (q (q (q (q (w 0x173c4a341ff8a9e 0x1440b8846306ea 0xfdc18987df0046 0x117c21b8925078a) (w 0x25f20b8c6d90082 0xdb427541c98392 0x14d4515419d833a 0xaf436942ed89ba)) (q (w 0x12040ab84c4868b 0x9cc4a982eb033e 0x1842a0858f0b16 0x15f4284884709ca) (w 0x40c2da85b70ae2 0x7f42de843b068a 0x1a34372859f02fe 0x1f2c1ce83a90ca2))) (q (q (w 0xdd401486e7101a 0x18c231839308be 0x18e3e586dc80c3 0x211a081c30707c5) (w 0xe4c0c84157885a 0x1b5438e82d0868b 0x1b6c01486d886b7 0x121a1b2c6e706bb)) (q (w 0xcb619683930fc6 0xdbe26485af07ed 0xc7433a80551581 0x75c32886db06de) (w 0x1a3405d82d3037e 0xa9c107855f0f1e 0x276c36a86e5048a 0x4cc1b282430fd2)))) (q (q (q (w 0x43409a867483af 0x1fa40eb84bf005a 0x2ec2aa855f041e 0x4cc1b2868d0486) (w 0x2ee3e385b8805b 0x1b6402086c100c5 0x55a031c6e506ca 0x1b64133883d086a)) (q (w 0xd6c0f7832d05fa 0x11dc36f82a7040a 0xc4c18e8319036a 0x59c28188750982) (w 0x934099836500c6 0xcc36c402d805a 0x9aa016c6db005a 0x108c23140338b7e))) (q (q (w 0x1efa09ac3a700c7 0x1b720abc17d0f9e 0x1de35d807702e2 0x5c61fb84b10b71) (w 0x1b6c01680770db1 0x1de493884a805b 0x68c0d3847b0b15 0xab42d082d309be)) (q (w 0x15b44a181430ee6 0x1b6a0ebc61d0c6e 0x2d423140298052 0xd6e2118289065b) (w 0xd9622f80410db5 0xe741ca843b03ad 0x1b6c02087cb08c6 0x1b8436c86dd06ca)))))) (q (q (q (q (q (w 0x2a7c36d4041805a 0xbf40a943658626 0x1b9c36086d886df 0x2ea020c04106ba) (w 0x129c25584ed024a 0x10602086da8177 0x107c22e83530b15 0x1b6c03086d886bb)) (q (w 0x12b2030c0410daa 0xd94276855b11d2 0x15b415e85b70e66 0x18436e802d0dc2) (w 0x1b6a016c0410daa 0x16fc0164365889a 0x1b7401486e706ca 0xa602086d500c2))) (q (q (w 0x16fc45981e5031d 0xa601486d8805b 0x1060fc84c10365 0x21a2014c0290da5) (w 0x60c26640618712 0x1e34340875908c2 0xb4c389832511ca 0x113c42e418f8562)) (q (w 0xc962278a368367 0x1f921b2c75d0051 0x113c485437786aa 0x7742ef437b8892) (w 0xe0e1fc86a88703 0x254a1c2c57d0b69 0xbfa1c3c773038e 0x216c41d438987ba)))) (q (q (q (w 0x40e21781028787 0x18c2151c2a30051 0x64e2b481931336 0xf1e04e809705fd) (w 0x11ba1e8c27b0f61 0x1cf21eac0d50862 0x108c40d43db882e 0xa21f6c9ad051e)) (q (w 0x113415c42498492 0x9141528abc87e3 0x1cc2152c9eb0ffe 0xec12243f58ada) (w 0x102648380288077 0xa2205c4410ead 0x159449b440d927a 0x28ac0c482228827))) (q (q (w 0x108c33b4415851a 0x9c429689988843 0x21bc490427185d6 0x107c51744278e5e) (w 0x11b6048895c88bb 0x17fa1c2c4490709 0x3540164487850e 0xf6e1ed882a805b)) (q (w 0x1e3a245c2bb10e1 0x4ee1c487990276 0x2200fc01f0051 0x253a219c4330856) (w 0x2521bec1ad06fa 0x1b5a04ac6770136 0x135c1c344918506 0x73c2c8891309aa))))) (q (q (q (q (w 0x127e28689a68927 0x12ae3fe88a90f5d 0x13542c284850e29 0x12b64b386be890b) (w 0xb3e009800f059d 0x29b2257c3a90cc9 0x28c42c644b18bee 0x202c52544b3851a)) (q (w 0xa7401444bb8c9e 0x131653583e0853b 0xa6c11944c9814e 0xdbc36444cd822a) (w 0x14f42b887d886df 0x7f44e944e98b62 0x10fc4ae44eb81a2 0xf14550804909e7))) (q (q (w 0x100420f86c30d8a 0x163227cc43708b6 0x14f42d984d30ae2 0xef413987690a16) (w 0x16f434484230cda 0x1184367839303fa 0xaf44b7864f0f3a 0xef227cc6bd09f2)) (q (w 0x16f415c864f053e 0x117c36783a9086e 0xaf434487cb08c6 0xa227cc6bd09f2) (w 0x19b41f685018ffe 0x13e635e84f9057a 0x1b42282c8bf0051 0x113436244f989f2)))) (q (q (q (w 0x11d422780a68a1b 0x153c510444f88e6 0x232c224846e88e7 0xf6422783af014e) (w 0x1b1c36086c4889f 0x11be36186d109f2 0x1b3c23789c10d95 0x143e464846e89f3)) (q (w 0x14461d387bd08dd 0x15e03e802700ad 0x144e23789510cd9 0x206403a803d15a5) (w 0x15a02ec06100ba 0x1f202bc06115a6 0x34402b803d113a 0x18425d81fd0a26))) (q (q (w 0xf0a01ec46f0626 0x1b2c01e86cf0882 0xf6237856b0626 0x116c2fc863d07cd) (w 0x106428887bd072a 0x128428783510ae6 0xc4c237856b007a 0x15ac220818e807b)) (q (w 0x2a401185ce80af 0xd443108a3d065e 0xc4c4c8841900eb 0x201c0db8078831f) (w 0x1af42b48901006a 0x684014826700e2 0x6fc13989670506 0x50c04280b50ee6))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c18c831d1226 0xe541ce843b0d8a 0x63c231845f0726 0xf435f83130976) (w 0x118c1ce81d680e3 0x1c436580750f96 0xf435f83131322 0x63c22f403d8876)) (q (w 0x1df4014403d807a 0x1e604f802880e3 0xa204fca3d1029 0x291405240b58416) (w 0x223a052c4310866 0x143423541438a9e 0x202c53c418f8b76 0xeec06c41b78fda))) (q (q (w 0x1b442dd818f089e 0x19b405382cb0e32 0x3640db86be81b3 0x284a06cc0a70cda) (w 0x6043b6418f811e 0x9fc03482d5044a 0xddc1cf833280d3 0x271c14488e28303)) (q (w 0x2f406582d0836f 0xa8401440bd8512 0x42608480288197 0xa20fec2330051) (w 0x8ec014420b846e 0x8d611a80288467 0xa211bc29b0051 0x8c401442398472)))) (q (q (q (w 0x28e10a80a28463 0xa204dc09b0051 0x28401440998132 0x8ee2b480288143) (w 0xa2133c5670051 0x43c014424f849e 0x92e1258028821f 0xa2103c2070051)) (q (w 0xa6401442098412 0x44608880288533 0x94a08ac1150051 0x85408d4253842a) (w 0x48610a81208237 0xa2136c26d0051 0x38c014429b9012 0xa8646e802881c7))) (q (q (w 0xa2199c8fb0051 0x3a401440e581ca 0xe7e4bc802881d3 0xa21d0c3a10051) (w 0x277401443cf879e 0x113e34f80288867 0xa222dc2151405 0x28fc01444bb8fd6)) (q (w 0xb5e16b80288a1b 0xa2287c8eb0051 0x9a401440e781ce 0x144655f802884d3) (w 0xa2289c7870051 0x98c014414d829a 0xbe10a802e84c7 0xa208cc1190051))))) (q (q (q (q (w 0x8ac0144107820e 0x145654e80288457 0xa201ac0350051 0x169401443218642) (w 0x7fe0ff80288a4f 0xa20c9c1930051 0x9c40144095812a 0x12ae255802884e3)) (q (w 0xa2295c8e10051 0x8540524029899a 0x8560ea814a814b 0x133619583230661) (w 0x154409288830931 0x3cc26985250662 0xeac14a814905fa 0x13c43582151116))) (q (q (w 0x85609f851703aa 0xeae3b482e11315 0x14bc50d849910dd 0xbc1d582ef037e) (w 0x1b14350836906da 0x26342e583e8805f 0xeac1e4850b09c2 0xbc06482650ed2)) (q (w 0xed4492808b00ca 0xaf413583251216 0xbcc362871f0862 0x1a843dc85c101aa) (w 0xb8444c8a2a805f 0x115c3dd406584e6 0x170406a8339067a 0x13f4252812284d7)))) (q (q (q (w 0x17fc1b886150c86 0x2c407c80f51216 0x286c0a48a1f04aa 0xbbc0df883703ce) (w 0xa9c0d684ed00ca 0x26d421b88770ece 0xbcc36280510862 0x1cdc55785c101aa)) (q (w 0x1a843dc802f04d6 0x1dca032c7350e3e 0x27dc13d8953102e 0xffc31687c50b1e) (w 0xa4c485832306ee 0x1941c983af114a 0xbc39b857304d6 0x2e406a82f30d8a))) (q (q (w 0x1cd42e086a108b2 0xeec555865a805f 0x42c1ef873680cb 0x11c4269843706f6) (w 0x196c20b858d01ae 0x2aac40e85450a92 0x170403281bd135a 0x6c2032c679051e)) (q (w 0x13b435187370f2e 0x134c238810b086e 0x152432d858d01ae 0x17040de89ad1556) (w 0x10bc1da8679051e 0x1c7c39a802f00ca 0x27ac07987c2805f 0x2494045829b0416)))))) (q (q (q (q (q (w 0x1960268249040e 0x1b1413489eb0299 0x39c06b865b00ca 0x1a84017823b040e) (w 0xbe39a85c10e3e 0x10d416740658dde 0x97c0a840b1885a 0x281c29182df04ae)) (q (w 0x13643b3876b1456 0xe3207cc5730ad6 0x53626c8443088a 0x114c55a855d07ed) (w 0xa6411c41518632 0x159426241b18412 0x11ea12bc3f9078a 0x9e424342698a86))) (q (q (w 0x112421581ba84d7 0xb86193867c8533 0x16c2179c1850635 0x188218dc57d08a2) (w 0xc9604885cf0eb2 0x21da193c035003d 0xbf41f085550ef6 0x1afc1298051065e)) (q (w 0x10bc226870d086e 0x1ba4247844711c6 0xf141fc83f30626 0xcf64eb887684a7) (w 0x1c3421b83e10aaa 0x111c471842f089a 0xdb61e283f9091e 0xc1c17b820f0679)))) (q (q (q (w 0x1ba4129813306da 0x10dc34a83f307ba 0xfe4247844711c6 0x94e226870d078a) (w 0x10bc12983dd0325 0xfe4247844711c6 0x1bfc0c9c87b078a 0xcf62b58ab084a7)) (q (w 0x1b121b6c0f50d31 0x16f4498438d943a 0xa5439a43c983f2 0x8941ac84de852b) (w 0xbaa1eec2830b1e 0x196a1efc5bd03ce 0xc0c035442b92de 0x20541d285d70c2a))) (q (q (w 0x19e222bc4810096 0x16f41de847b87da 0x1a843b4847a890f 0x115c243865a88f7) (w 0x1004279445788f6 0x196c1d4896f08c6 0x109c1ab847914be 0xd5e362872f0c4a)) (q (w 0x6f405481410719 0x1cbc4258357077a 0xfd4280847b08ae 0x16f427685030e62) (w 0x173a0a0c6c5057a 0x12c5514357902a 0x117c32d839b0832 0x19e41de835d08c2))))) (q (q (q (q (w 0x16f4280847b07da 0x10dc2b886c5057a 0x16f40a085b70b66 0xeaa0a0c72d057a) (w 0x289452982730f66 0xaf42de86a1077a 0x10ac21b88a70cf2 0x267421b81e70e5a)) (q (w 0x50428585b30ae2 0xaf439a85bd005e 0x8ba0a0c6ef0e02 0xb5c23d850b1156) (w 0xaf439681410792 0x16f435086ef005e 0x19ea017c7350e02 0x16f44c2414194f2))) (q (q (w 0x4641248244845f 0x36406a83d285af 0x8ec43b82b10d7e 0x1b441fc83c507ca) (w 0x232c05384370d82 0xe3643d844b088e 0x27404b8aa70c4d 0x1af443b80d9054e)) (q (w 0xfe42aa823b12e6 0x112c21b86c10da2 0x1a4a04bc38d10f6 0x1ea438988e50306) (w 0x13440587ed0d7e 0x36628b891d065e 0xbf406c831307e5 0x25c26483e10d92)))) (q (q (q (w 0x10dc2258447014e 0x1b04368856b10f6 0x17f204bc3f9078a 0x17542b98415067a) (w 0xc7422780a90092 0x25cc18983c30d96 0x1b3c1fc86890d02 0x3662b5808b012e)) (q (w 0x36606c843710f5 0x36606c86c10da1 0xa3c06b88f90cd9 0x121432786bf04e6) (w 0xbf4364899708fe 0xf941f1823b0aca 0xfe41e280a701b2 0xdba053c0970d9e))) (q (q (w 0xdbe1f283e30aca 0x13bc0a6c14d0835 0x116423784f90ae6 0x124a1c6c6cb0d9e) (w 0x12b4417858f0aea 0x10c41c6866d0d7e 0x25c367836f082e 0x29c24786cb06e2)) (q (w 0x25e06c83c507f2 0x1b12053c5bb1351 0x45411c4097812e 0x4564f3860a81b3) (w 0x8942c7899113cd 0x6942ff822d0506 0x1b2c05f810486df 0x274410f86050122))))))) (q (q (q (q (q (q (w 0x17a41b785490ae2 0x1b4411685fb086e 0xa0c16a81a5054e 0x1afc363806913ca) (w 0x250c35f40bf88de 0x2fe04b846f017e 0x17fc1b7c2b50815 0x15cc49c841f066e)) (q (w 0x173a1b8c4190ad6 0xdc420a838d8122 0x163c20f84190c42 0x25c36385731272) (w 0xdba1b8c0bf0ad6 0x15cc49c87730ad6 0xa342b580970d8e 0xe6e21c834886df))) (q (q (w 0xdc41cd88b906dd 0xdbe04b86c7017e 0x1b1c05f856b11d9 0x229a05fc36f012e) (w 0xdbe2378593131e 0xdbc336840d0d79 0xdbe05f80970d8e 0x114401ec03d07ed)) (q (w 0x1b141e280970d8e 0x1b1c1e2803c86e3 0xc5a1cdc6c5012e 0x17fc0d181a7121e) (w 0xcdc36480730c32 0x106403a80850c42 0x114c22f875914d6 0x250c4c8839b086e)))) (q (q (q (w 0x2fc36280e306e2 0xdbc35f80570da2 0xf203ac0970d8e 0x10d421688cb08a6) (w 0x1b4436283c500ea 0x1b1c1b786bf00ae 0xdd4453403d812e 0x163c2ba846306b6)) (q (w 0x19b425680758846 0x1b1c1b786bf007a 0xad43b5403d812e 0x111419b409789f6) (w 0x68c13440bf8886 0x75a15ac56f04be 0x1b0a1b7c43b087e 0x15ac148403d807a))) (q (q (w 0xdc63e8870a8523 0x13a21cdc50f0079 0x264423443ab882e 0xa74118422d845a) (w 0x446088803c8787 0x14021e4c3a7095d 0x135439c440b93d6 0x7560ea82151116)) (q (w 0x256210ac4e30a79 0x109e1eb84bd1066 0x114c55a855701c1 0x13041b0895901c3) (w 0x1a94296871b0082 0x10628185bd0636 0x114c18c875f07ed 0x1bc21b0c5bd0a06))))) (q (q (q (q (w 0x122c1b2442b857a 0x502216c24905d6 0x23bc06d4141853e 0x504177819f0242) (w 0xd8c1dc865d009e 0xf4272853d06be 0x55c09c8246809f 0x156c2bf842d009e)) (q (w 0x1bc42a785570ab2 0x256429684270b66 0x16f418d804106c2 0x1cb421586a50a06) (w 0x169c4d882048083 0x140c22881b512b2 0x13e37884c102a2 0x9cc14181090975))) (q (q (w 0x210c48282a705a2 0x155c28186a5009e 0x1c0c37881670aa2 0x812027c72d0082) (w 0x91c45285a7068a 0xc4c027855f007a 0x1c8206dc5030972 0x3cc139823900f2)) (q (w 0x51416a87c10cf6 0x1e406e4121905e 0x122403d883d01f6 0x134c0ce836706d6) (w 0x19741dc853b0e42 0x256409081bf03a2 0x140c0a88451007e 0x157c0208703007a)))) (q (q (q (w 0x11f439c804f08ee 0x36e39680db024a 0x8e425c83bf1219 0x1c840748079047a) (w 0x9cc14182890cf6 0x24140b582a705a2 0x155c2af80db1086 0x13c01e85030d4a)) (q (w 0x253a027c0410e06 0x69401840db86fe 0xa0416a82d1031e 0xddc49540dd811e) (w 0x54c3a7412189b6 0x78209cc7550e92 0x1ba2046c925011a 0x112c1a5414180ae))) (q (q (w 0xe2c4b24151888e 0x170408588590fda 0x19341c98a6882a7 0x18c42e087ed08d6) (w 0x162c515841702f2 0xc341fc886509a6 0x15cc17a82fd02a2 0xc14315415785fe)) (q (w 0x55e319815702cf 0xf141fc8285153d 0x1c9c2268167061a 0x59e17a80ed05fe) (w 0x55a0c7c5650c55 0xc4c54f415782ce 0xbf418281510fbe 0xbd40ab84c3007a)))))) (q (q (q (q (q (w 0x1bda0a8c62b05fe 0x29e434882a70492 0x54026863310ee 0x3543268437089a) (w 0x17041e9815308d6 0x54e21783f905fe 0x1c4a0abc5bb1389 0xbd40a9869502f2)) (q (w 0x10bc0ab8633131a 0x1e0418883f9061e 0x54631f82ff02a2 0xcba0a9c625003d) (w 0x19343ef803d1372 0xbfc25b806b0626 0x3b41bc82fd05f6 0x55e0a8864905ea))) (q (q (w 0x205c248818b0c01 0x1b5c50d848d02f6 0xf400f806b01f6 0x1e6417f81570982) (w 0x544324862905fa 0x24ec18081fe82cf 0x67611d824f154a 0xfb400a80d11595)) (q (w 0xbd40b98379033a 0xda40a88649078a 0x5ce17f81fb0672 0x17e40cec30b0691) (w 0x5e416a81db0c06 0x18c20cfc56d0b42 0xbd43cc819f02e6 0x136c3c581890622)))) (q (q (q (w 0x11e41b987811256 0xbf4035864d061e 0x192431486470ada 0x191c0a9803d02a2) (w 0x54432482fd02ce 0x37a0a9c63f0c52 0x55a06fc56b0ada 0x55e0a982ff097a)) (q (w 0x9cc19b8a930471 0x1f14515841f0832 0x59e045857304ba 0x18c42de81750779) (w 0x5b417f827302f2 0x25720b6c62b05ea 0x16441b9841f0832 0x540b6858d0a8e))) (q (q (w 0x1ac326808f0122 0x191c26981670d72 0x159424080df02ae 0x54432481530c56) (w 0xbd417e837901de 0xf41e7864482cf 0x187434a82d50fc2 0x151c00a8373053a)) (q (w 0x1634211841f0832 0x8e413985910c16 0x159407784d302ce 0x191c045848101be) (w 0x19240a9862b02ae 0xbf41bc82f502a2 0x9444eb818681bf 0x108c00a829d0d2a))))) (q (q (q (q (w 0x54432480ed01de 0x163a0b3c2f50c56 0x8e413981671592 0x159407783790416) (w 0x18ac1e2815305ea 0x15d44fb80ce81df 0x175c31c83370832 0xc541ce80ef0122)) (q (w 0xf43ef82930c7e 0x191c06f88650986 0x1e6417f808b02ae 0x544324862b05fa) (w 0x33e17a81530902 0x130c0fd880502b9 0xde417f8925007a 0xbd4035864d01da))) (q (q (w 0x54432482fd02a6 0xe7c04a40cf819e 0x37e226837a812b 0xa2077c23b0a55) (w 0xee4275402984ce 0x54e15f83de82a3 0x7920abc2bf045d 0x81c190416781a2)) (q (w 0x5ce1e6831e82db 0xfc20c3ca571579 0x33c28841898b76 0x6d60d382b4833f) (w 0xaba0f2c54304b1 0x135c28f41ff8ae6 0x6160c28386845f 0xf2076c0ed04e1)))) (q (q (q (w 0x7bc01e41eb83d6 0x426084803c83df 0xf20efc1df0079 0x7e401e41f783ee) (w 0x8f6261803c83f3 0xf2128c4bf0079 0x93401e42598982 0x93e127803c849b)) (q (w 0xf20fdc1fb0079 0x15401e41e383c6 0x14e029803c80ab 0xf2087c10f0079) (w 0x4b401e424b8496 0x4be097803c825b 0xf2099c1330079 0x53c01e410d821a))) (q (q (w 0x5560aa803c829f 0xf2098c1310079 0x56401e415b82b6 0x5860b0803c82b3) (w 0x4f201ec15d0079 0x4fc08f413d827e 0x46e09f811a823f 0x140209fc13f098d)) (q (w 0x117c4ac415d8232 0x24dc1378437082e 0x33c492808b07ee 0xd1c19d82f905ee) (w 0x18ac11e85650682 0x2941f0427185fe 0x159413783f90146 0xa341b68a2a814b)))))))) (q (q (q (q (q (q (w 0xa1620c88ce84df 0x126a157c5cf0c42 0x117a15ac2670222 0x191c231839d06de) (w 0x1e6446486330d6e 0xafe0cf82f705fe 0x28ac0db80710c55 0xafc32487b50c66)) (q (w 0xcec17c82f70596 0x12542698341068e 0x9c417d80cf04ce 0x4940b68644836f) (w 0x3cc17f822b028e 0x33c17d82670936 0x6dc318805104e2 0x12540cb811a836f))) (q (q (w 0x6dc0c7811b8936 0x63e13880cf05f6 0x191c25b81330c89 0x65e13882f705f6) (w 0x110432480a50c55 0x15cc1a082f90b2e 0xbec0678271056a 0x6de0c781970ada)) (q (w 0x1f144ac828d08b9 0x19c26980a51456 0xcec17c82b30c56 0x9c415a8341068e) (w 0x63c0cb82fb019e 0xbdc0784197836e 0x245443b8649086e 0x7e40b040f1832e)))) (q (q (q (w 0x22c51e80a882c3 0x105c20c862107d2 0x15944c8845f0eb2 0xfcc067845907fa) (w 0x8920cbc2f705f2 0xae431885291296 0x134c27182050b3e 0x1914315843700ce)) (q (w 0xbfc0788633032e 0x9c415a8341068e 0x19e0c782fb019e 0xbdc07887b50c65) (w 0x19e033864905f2 0x3c611e85650935 0x88a0c7c8ab047d 0x207a0cbc96d0af2))) (q (q (w 0x16442c684170a92 0x65c079849d09a6 0x5ec26741978aca 0x14407d8817143e) (w 0x51c3d68646836f 0xa3413d821b097a 0x18a42b281970236 0xbfc0288925036e)) (q (w 0xb8c1e282fb019e 0x934122422b8c56 0xaba15ac13304e3 0x1222080c1011322) (w 0x884111854b0b12 0x31e51e80c6857f 0x118420c84371542 0x22e431583c508c6))))) (q (q (q (q (w 0x106423682be85df 0xbbc1ca88b90202 0x11b434582ae8203 0xe54080845f0876) (w 0x19a080c8b905de 0x40431480f101d6 0xbec06782ff0456 0x1c4c31940eb8c56)) (q (w 0x18ac07586490d82 0x24fc11140f18506 0x19340458393009a 0x9643f683e30a82) (w 0xf6c20b84d303f2 0x18c42e087611456 0x29431482ff01e2 0x33c1e283f9091e))) (q (q (w 0x29631580eb0c92 0x21dc026837d0661 0x10dc32683930ece 0x3541ea87ed08ea) (w 0xa3413d80150862 0x1e642b580a5051e 0xbfc07886310b82 0x3ac32483f90942)) (q (w 0x227c31940a58c56 0x18ac1fc83c5014a 0x2072052c0eb0c92 0xf8c047828f082e) (w 0xfe406780a3002a 0x5631580eb0c92 0xf4c23a8ab307e5 0x5421880d510c2)))) (q (q (q (w 0x3c431885c1014a 0xf14075864907f2 0x18fc00ac2ff0c56 0x2962b2849c8147) (w 0xa9c15885010c61 0x18cc2b585730b36 0x33e0518437089a 0x1914067887b0c55)) (q (w 0xdd4185832c819f 0x7c12540eb88c6 0x5e404a8067046a 0x18ac11d82730512) (w 0x33c3248645040e 0x144c2b8858f0146 0x8ec0cf82fb0c8a 0x192431583c50146))) (q (q (w 0x261c2894067819e 0x18ac1e2823b05f6 0x28c0678649033e 0x3b443c40f18c8a) (w 0x19141038249057a 0x18cc2de80f104e6 0x19240cf82ff1192 0x19c31880a3019e)) (q (w 0x33e075845e80cf 0x19a075c0670c7d 0xae015815508aa 0x8e2033c24d02c1) (w 0x7b406e40ed8476 0x14ea06ec08f0502 0x93c17540f1847a 0x7bc0f1817c8203)))))) (q (q (q (q (w 0x27ac126865682ab 0x18541cb8a9082c3 0x12451e85d70c42 0x1fc01c807a82f3) (w 0x1fe03c83c28073 0x5ec10f80210209 0x179c0b4827b0406 0x5a61588082820b)) (q (w 0x15cc277814d1381 0x67e0988244829b 0x1c1a0f1c27f05b5 0x2b404441ed8326) (w 0x2b63d589728113 0x8ec1f285a30469 0x2b61e280ac8457 0x1c0a122c1110865))) (q (q (w 0x9ec531427f82d2 0xafe1ac887c8503 0x20d216dc5470b19 0x3d425486fd034e) (w 0x904123824d024a 0x87c11182010a96 0x88e15e80410e76 0x10d449b830513a9)) (q (w 0x114c09689591066 0x26742a7857d0f8e 0x1da40f381570a16 0x88c045808f0cf6) (w 0x9cc02086a50e42 0x10439d856d057a 0x61a0f3c6f104da 0xaf4175815303e6)))) (w 0x10d4535893682a7 0x22c07d87210e72 0x197402580a9028e 0xc3c959077a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3284996),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,968354193227153461),(12,26391030702085),(13,10773348927599370608649),(15,125350835552297),(19,7674638256168252850309),(20,8449478081654073696308),(21,64986515060305552884154408),(22,631421963886624947013768462493),(23,140202094755904),(24,2213848004917117222916),(25,1148541614736023735),(26,127008962437172),(27,17047003262),(28,7674638256168252833927),(29,855785096552194183),(30,8560081975006121230376),(31,13825794191),(32,9408924972110694588512),(39,5172618636516688185168632384774240),(41,79723788034088),(42,79723788017704),(43,8523620417),(44,55530504822801),(46,69520577224711166858862737),(48,15436669071),(49,6510215197),(50,123709421002864),(51,72846340790326953545629736),(52,4362510381),(53,6510116881),(56,1013428127953821748),(57,6778396717),(58,53330676514845),(59,292187098531873321813954363432),(60,117108525670452),(63,7859182271294428389428),(64,16040190086),(65,572013232131653685),(66,405366852517634096),(67,1966243),(68,945858736622305427),(70,35738154770461),(74,81922609283100),(75,8523669551),(76,117107988783156),(77,86321663090740),(79,26642653189),(80,117107988668468),(81,80273342496821),(82,8707894651364685938852),(83,1148550411231813822),(86,1035946675981164678),(87,986388934245384339),(88,1080985420899664029),(89,855784546460106793),(90,12013690932),(91,122608030015634),(93,631416522429119523737287016518),(94,50581897191444),(95,224308895670348),(96,26374217749),(99,53332354367497),(101,103915459944500),(103,53332488495164),(108,73752924452052736723288116),(109,33854018585813373099032620),(110,4362510365),(111,140202833862860),(112,77077913376038259464462529),(113,8117535783463230349364),(114,1026939476591665204),(115,72846082535909921343668276),(116,64382089098034530724585524),(117,9798992004),(118,7859159749997756579892),(119,8117540287063797243956),(120,72846562344935913623519272),(123,454899299512557576),(124,69826572566636),(126,55531914207237),(127,62129185398829),(128,77378373754336014173110312),(129,8302007727800557142149),(130,14499591231038590124072),(131,9002875900266068213812),(132,95118829191208),(133,8892402629996791210129),(134,125905692565544),(135,90718635196456),(136,125905154768936),(137,1040450275608535175),(138,15052971057244119990331),(140,8449478085502699847732),(141,604184865318429929678664278057),(142,3557064733),(143,1026915284114505769),(144,67077122334797),(145,1459221259547115524),(148,161631296618535),(149,1324114368291700744),(150,100617059360808),(151,127005338427432),(152,100616522227752),(153,127005875298344),(154,7584096285),(156,9372026979814160187460),(157,4868350298464477935338960794452081),(158,1035923583015108649),(159,131957033582633),(160,105565331120225),(161,1130533264211607716),(166,69826572509280),(167,101716034101288),(168,8892253987565024190600),(169,77380661380287484738863287),(170,1085469776657268776),(171,1148555360107765935),(172,6789194543930004275240),(173,8560118009300832780328),(174,1031430429822173236),(175,51132458631176),(176,8523265057398753345576),(177,4685977453959947206716),(179,77378373727311666691154065),(180,69825834000437),(182,7121267465752837111860),(184,631424986422665533904655990951),(185,1035949974515990675),(186,140200686117036),(187,53332354367492),(188,4169414570104219811849),(189,3959857188),(190,102266259734690),(192,67077793226760),(194,269901155030468521481835331633),(195,1569458038339585058519624477074893369534544236526835146790),(196,77077913344504263832076450),(198,123709756735703),(199,77380661366775036320866470),(200,9445818464106941382829),(201,8523409190181766955072),(203,69219342060641019473920053),(206,6510305340),(207,855785096552177704),(212,8523210791),(213,110621361578704934185582662),(215,631425288912419899384035377314),(216,9002853371271070253108),(217,77380661380305078804144288),(218,69825900978223),(219,55528894308356),(220,69826572492892),(221,77077913344508114605678737),(222,117658213589013),(225,1783457341564592145),(228,4362444841),(229,4501208238510296932360),(230,283753167957860360),(234,1008868445380747281),(235,33853723392869450035855425),(236,1148541614467752146),(238,22542538678277),(239,106114751782952),(240,35738154770436),(241,508942496181952557),(242,9408839381171007447110),(243,633902378027454701413227536480),(244,995412629462950021),(245,106114751766568),(246,8302003224200056979520),(247,132503030833192),(248,213859374194732),(251,106114751537192),(252,132504104607784),(253,132503030603816),(254,9002857885867223318580),(255,572022028224659503),(258,140200551833772),(259,12282388532),(260,12550823988),(261,9002839868169239298100),(264,8449599695888791535749),(265,116561118724157),(266,77380144857962414540718253),(274,67077457584181),(275,8560329705974398378119),(276,77077913376038260135559344),(277,534854480019640028915890602036),(278,436890949189484588),(279,1459228408990449713),(280,846777896022474804),(281,104465954168884),(282,9002857885867223187508),(283,106115557072948),(284,9002857882567748780084),(285,16443416628),(286,132506789388328),(290,8449437548705657290792),(292,106115288719412),(293,101717106917416),(294,106115288719400),(295,106115287646248),(296,128108608659496),(297,1040455223410688064),(299,69219305198682468769243342),(300,132506789404712),(301,134702926594231),(302,572024229798355023),(303,572024230804594735),(305,959370087072161844),(306,66498963579883003948712076),(307,16443547700),(308,67627347927078),(309,224854490456110),(310,140200686051380),(311,571986292754423816),(312,869299193969426472),(315,292767513970974741),(319,8265006105976168513589),(320,3959857172),(322,794715),(325,270245117787709469),(328,69826572492829),(329,5369266217),(330,9003092097789273120785),(332,9408924968811823866001),(333,9002839868169843277876),(334,106115556941876),(336,9002880406064718970932),(337,77078282130749906077515828),(338,77378373727311667362283676),(343,53331549061124),(346,1040437629546848296),(347,1148550411634614491),(348,77380661380303427321823394),(351,33853944789828779494457388),(354,105565935550637),(355,123709756727509),(356,139650796011693),(359,131956026753228),(363,8449478081103512485940),(365,7248568380),(366,77379554490085665703985309),(367,7248535643),(368,1026906485471084609),(369,3557105669),(374,69825767161901),(377,55531914272813),(383,131951194325124),(389,6376087612),(397,1153061708313092311),(401,8523472967),(402,3579091738147884015637),(403,1040432125746511913),(405,8523489359),(406,3579082730948629372988),(409,564567156693471044645457993780),(411,224306412503116),(414,69827176570927),(415,54980279074820),(424,6241755206),(427,26642653192),(429,436898647113211933),(430,67076719624269),(434,869298643609600052),(438,490921499461754888),(440,1080969471201812528),(441,531481387455864900),(443,8187912261),(448,234209723162001429),(449,9445746396066402181280),(450,1153061707440677054),(452,72544072545535535401287812),(454,26642653205),(455,122060220711091),(461,1031427681042202664),(463,959348643239198748),(464,77077913200372031916605492),(465,6510215247),(466,6510190609),(469,633902378027517755658180624560),(470,238713322789208069),(478,77380144655278989489971345),(480,544758907139085330224533110845),(483,1080981019094589574),(484,131951059804241),(488,6174498869),(491,1085494519158989007),(492,77380144799408472895103136),(494,110016751094943378238251052),(497,990910679573102740),(499,906210496653208166023113195598),(501,9261364524272049627284),(502,6509994013),(503,4888645092304779248445423617441966),(506,15436791927),(509,77077913394053208803508400),(514,4353873005292334759986),(515,26844323923),(516,77077913330981370321977396),(517,869295344940498996),(518,959372835784204340),(519,1040494),(520,140202431144134),(521,8449599695888791928980),(522,69822545502228),(525,69826572509278),(528,116558702321757),(542,8523358261),(551,7859209280796557885492),(554,101167352037523),(557,1143964886913949716),(566,405366852517535765),(569,1130524467044843668),(577,35667333523754324494532645),(578,7969952787934600798268),(583,8523409190731657134287),(588,1062977070777794724),(591,9445881510652964102334),(593,36876591429803774273183794),(597,633902376256387097212742672436),(600,3689754181594427990020),(601,67073766473773),(613,7248240693),(614,8523472904),(616,508950742452011053),(632,279807093676060184251115978796),(635,4686022498755535536175),(640,106115624263732),(642,9002857885867223064628),(643,8892375605650314879142),(646,9372044968920882511924),(649,9224471039422762508340),(650,8449568153646620778548),(652,67076987822125),(659,101167352037428),(662,9408924972108614082722),(665,10773132750418941878293),(678,459399050916364327),(681,1103503968993730758),(707,4362584109),(719,9408924967160811716770),(720,531481387657076783),(743,3252228),(746,3317764),(747,3350532),(750,3252501),(751,28589181542404),(752,3318037),(756,3252517),(760,3252519),(764,216060075294796),(765,217707194990636),(766,222105241501740),(767,224854020571180),(770,77078245412924138787963070),(776,3252549),(777,3318085),(780,3252551),(782,222657145061452),(784,217709342736460),(790,3542193746400837730332),(805,869295895434641580),(810,8486515702584238030985),(817,459389704396144644),(832,69826907979835),(843,66498484113164671900614789),(845,26642792516),(849,8523726942),(856,163857),(857,90717293437029),(864,140202833797333),(870,217707664891948),(875,454900949786730537),(900,9445881521099398504638),(905,8523358268),(906,62129185456164),(915,1148550411634647206),(921,9445881521098123124919),(936,77380144857964065150337196),(939,69826907979838),(940,6510329933),(941,7564052382712138514580),(943,1153061708313116883),(944,8523579452),(948,869298643609600157),(949,8523726910),(951,12819243073),(953,3320765255823988736044),(959,104465954168979),(964,1148522920622260386),(965,56631627382820),(973,633883637574137181230851162269),(974,7584096350),(976,1103486374659940518),(977,33854018585810625662386222),(978,8523358267),(979,118761685950535),(980,8523358256),(982,3800290512154562715652),(986,1148541614467727558),(988,72846082535910472508784797),(989,77380144799411770892746909),(990,8523620432),(994,8523710556),(995,138001461469350),(996,131956697645165),(997,7584096348),(998,77077913376038257987870882),(999,1148555905367113890),(1000,4362510384),(1002,62128917299217),(1005,633883637721715641268445642897),(1006,6778798157),(1007,4698177577),(1008,1819489987478298665),(1021,62128917102660),(1024,1076464776895717551),(1040,9224471039422963835027),(1042,67077793030189),(1043,604183655986736918782690312340),(1046,9002984003701568995476),(1047,4362469405),(1049,9445818464106941358256),(1052,633902377326298265033976938658),(1054,1022438075987951764),(1056,69823350825001),(1057,77078245444448234050519202),(1058,9408965501208202059959),(1064,38387490413869084560539692),(1066,31888924573700),(1067,7248248883),(1071,77380144799408473029337248),(1073,67077793423420),(1083,8523595838),(1084,9408708773487305965734),(1085,123709958054101),(1086,33853944789819433645621292),(1094,1040432681274720391),(1101,12818833502),(1105,66497856797758229383905413),(1106,5369282601),(1107,6510329885),(1116,794701),(1118,508962287257034793),(1122,62128917282893),(1124,8523620444),(1126,2751700997),(1128,69826572197929),(1129,62126769537065),(1130,572022031244574779),(1131,869294794445389840),(1132,8892375605650314944687),(1133,69825498669085),(1140,104465887019047),(1146,69826572492860),(1147,1026937271796768828),(1148,544758907139085345617897300116),(1150,6174498845),(1151,1220616),(1154,1148548762098712766),(1159,60480052568102),(1162,8523620414),(1164,8523751521),(1165,122060220833990),(1168,59380540940324),(1170,335892),(1177,55531578957860),(1179,9003002018100078477460),(1180,572024230804987983),(1184,1468281787263877198),(1185,532539),(1192,8523620381),(1193,33853944789827131569438764),(1194,33853944789827131770781740),(1195,122060287959111),(1196,1008926177124515936),(1197,73752887684684622807072900),(1198,49483258363908),(1201,1819489987679658030),(1204,62129185620016),(1207,6510329873),(1209,118761685950662),(1211,122060220809287),(1213,122060287959187),(1215,15436906723),(1216,139654822863034),(1220,4362584123),(1224,794703),(1225,1468229558985146436),(1226,531481387456012367),(1229,9003002018649834406021),(1230,9445881516150320775343),(1232,9445881521099398504670),(1238,3557179421),(1239,118761685926095),(1241,35738288988177),(1246,4362584093),(1248,69826572509246),(1249,2751627281),(1258,128108541542441),(1266,4362584117),(1267,1837528577726980174),(1268,9408924972660920205478),(1269,869299743725289634),(1274,69825498357789),(1275,67076383744045),(1277,50581092057133),(1279,116558701961237),(1282,828762948696023100),(1283,4686022498755535536207),(1287,49483593924684),(1289,35737685041172),(1293,3221561380),(1297,126457663250599),(1299,508963389520125993),(1300,4686022498755535159343),(1301,8523710524),(1306,14905541233588763631669),(1308,35738356121604),(1309,76775645027646455489609894),(1310,3252233),(1312,1842034374364053553),(1313,58337681405931764137042065),(1317,53331011706888),(1318,1819516376227233845),(1324,104465886920755),(1326,66498779238544706290983045),(1327,55531914305541),(1333,1031444175731146949),(1340,3557007368),(1341,3557105693),(1342,6510133265),(1345,531481387657338959),(1346,9445818464107209818161),(1347,104465954168883),(1350,69826371108911),(1351,1080987068756901952),(1352,1459221260218761286),(1353,27447959573),(1354,38484316323845),(1355,1080995317645107374),(1356,77380661375799829842084023),(1360,999917328869752840),(1361,405366852517535752),(1363,896320791733747847),(1365,3557007377),(1366,14228258825),(1367,17047404663),(1370,9408884439714182652111),(1373,999917878962077875),(1377,633893309312767021187264168093),(1379,4021822604766240948252),(1383,8486502191235264528518),(1384,633902378027481726860758859910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742192 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c33d828f0515 0x26742a7857d08a6 0x49409e81a102ae 0x29644d640418082) (w 0x25640f48696827b 0x5f4228845301d6 0x55c399820f041a 0x1a9415e87c7048e)) (q (w 0x12c054808b0e42 0x4f433d83bd0cba 0x9b40a9824d0082 0x9540e14041857a) (w 0x49409b814902fa 0x8340ab817c826f 0xaf409b82470f8e 0x1d6c21a8936826f))) (q (q (w 0x114422980b712b2 0x91c3e385550e66 0x61a005c00b057a 0x3ec22987390aca) (w 0x10c0a3891b0822 0x4dc0b7800b024a 0x2a433d808b0e42 0xb8c2e7804b14f2)) (q (w 0x9b40a9824d057a 0x19ec1de865d0d4a 0x54c126804114f6 0x79c37882bd04da) (w 0xd94096816c8017 0x9340a94041846e 0xaf4126819e8087 0x4de084815a8097)))) (q (q (q (w 0x4f6285812d031d 0x54e3428aab0ccd 0x4be12c812f0a0d 0x8f427181ef0a81) (w 0x8f4088849882af 0x6ba0b6ca6b09c2 0x5be28182290322 0x50a0c3c0d70955)) (q (w 0x45e27381170612 0x50e24f8385059d 0x27520c7c2bd0569 0xebc284853f042a) (w 0x10a422484708323 0x3c00480ea833f 0x3e1d780098026 0x1134281875f0f69))) (q (q (w 0xed4272853c8027 0x4c18c8009035f 0x1c00680a28027 0x28c55387b48387) (w 0x13941f789d5022e 0x15642ad81c30312 0x1134422899d02e6 0xaf40538009076a)) (q (w 0xf6400440a78066 0x45e1fc885f0706 0x56201dc03b02b1 0x29320b9c13100a6) (w 0xd420e1ca390baa 0x4c429341e78626 0xab411641e98496 0x8564f280691286))))) (q (q (q (q (w 0x1c8437f82239172 0xa2e52083368453 0x250c21d82b5810a 0x1ca43ce88b91322) (w 0x1342177c7210dfe 0x100c20242f58306 0x108410980ce85ef 0x10dc4ab8a4a819f)) (q (w 0x41217cc96f009a 0x76c30185f91506 0x1f44034819d034a 0x4162b6828313ca) (w 0x8b414382f305a9 0x250c39184790b42 0x7a41258095048a 0x41437688b90ada))) (q (q (w 0x22e406780b905f2 0x1c941fe82ef0a2e 0x67639086ff0e3e 0x1f402f806d059d) (w 0xec4167406d8072 0x2b3a036c06d076e 0x28e203ec3430796 0xb5405481cf0092)) (q (w 0x24451c41db85a2 0xbbe0ed82cf80d2 0xbce14182d10e52 0x91429987150e45) (w 0x76c366808b0bd2 0x92c16882d5039e 0x1bfc17987290dda 0x1c8c3598230839f)))) (q (q (q (w 0x7a4125839b012a 0x73c13982890dda 0x1c9439486ff05e6 0x13b403b83dc839f) (w 0x16d42db86350ae2 0xb440d282a703e2 0xa0c2b689430fa2 0xb441538ad080ef)) (q (w 0xbee04a8230848b 0x42412282730512 0x5fc03b81e90496 0x16ec28b86ed0312) (w 0x1134392869d039e 0x67637f871f033a 0x2572016c24d0059 0x25ec00a88b9002e))) (q (q (w 0x1e744c884370876 0x1ca4390819d0096 0x1624278401587fa 0x1bb200bc419083e) (w 0xfb433b4015802a 0x934021813d0ed2 0x1bb42de869d057a 0x56390819d002a)) (q (w 0x4242a98abb03f9 0x12ac0ba85a700ba 0x93c14e80d105d2 0x10843e5405d83ee) (w 0x1ca417c865900ba 0x1a7400a83fd0e42 0x104021405d833a 0x17437680438b7a)))))) (q (q (q (q (q (w 0x5634e819d002a 0x1762df82bd1531 0x2b4209ec6ed089a 0x11342df82bd0096) (w 0x67400a813d0dda 0xe641d140158e3e 0x33e06786fe827b 0x290a0bac41f0659)) (q (w 0x15b437a419d83ee 0x7f6543821e839f 0x35417881df1585 0x91620f88c4843f) (w 0x5bc55a83b50011 0x16ec22689a10aae 0x384004416f856e 0x20cc28185bd0636))) (q (q (w 0x7e42de850304b2 0x10fc20f828a81c3 0x118c16a82a90802 0xa2e1d382d10f3a) (w 0x1c8437f82830e52 0x1bb40c7801485d3 0x88c39042e985d2 0xba4070822885f3)) (q (w 0xb42114c71f002a 0x19da174c28305de 0x21e410f8201135a 0x1bfc2df82bd049a) (w 0x5434e813305e6 0x1c7a100c6ed0452 0x8a4100825902de 0x90a0b7c69d002a)))) (q (q (q (w 0x81c12582018266 0x1bb40b780150453 0x1e240aa8136802b 0x92c099823f0582) (w 0x210a09bc259040e 0x5560b582c31002 0x9042dc8a97071d 0x74c3e8415582aa)) (q (w 0x5562ad815482df 0x5c62aa8171048d 0x26e04d88a30471 0x362160c48f0011) (w 0x51206cc2670196 0x8b200dc1490036 0x49400d41459172 0x7c2f28481048e))) (q (q (w 0x81c16982a703e2 0x74c4698283050e 0x1c8437680150e52 0xb8c09e82ae8037) (w 0x1ca439082af848a 0x6c37f826d002a 0x5bc394401b8dda 0xa9c05942ef802a)) (q (w 0x74c177820705a6 0x2ce00a87290dda 0x1bb4059805d0dfd 0x6e38f801b089a) (w 0x162a005c5bd0015 0x36202ec58f0316 0xadc00940b38116 0x11342cf85bb0a06))))) (q (q (q (q (w 0x27940348a388027 0xbbe00a818b85c6 0x28e2179c0191471 0x24a180c0a9008e) (w 0xb6c4ca43098032 0x5d216dc77310fa 0xc2416682db066a 0x15b40f885db0602)) (q (w 0xa14154801f0902 0x33c05c8517055a 0x5400d81c90596 0x2a402385ce82eb) (w 0x24c47481dc808f 0x17ec2f08207008e 0xb4c4c481c10fc2 0x33c05c82ef02ea))) (q (q (w 0x5437681c90596 0x17ec059804682eb 0x26240e0801f040e 0xa9c3c482d313ca) (w 0x1a7406781c902ea 0x1bb439287210596 0xc9c00a4047802a 0x1bb402382f90e42)) (q (w 0x26cc17989c2808f 0x64400440b383a2 0x16ec06982990f76 0x233451c40cf83ea) (w 0x19640678677137a 0xae400a81c90166 0x6c02385bb0d3a 0x33e226871e8167)))) (q (q (q (w 0x6ea059c0470166 0x84c0df83bb0756 0x26cc16882d30cb2 0x16ec16585b7054e) (w 0x11c0598503002a 0x11c06786ed0036 0x264445c895c808f 0x33e17180b3850a)) (q (w 0x1bfc13680150e42 0x29a0bac6ed008e 0x16f4136818903e6 0x6c34e86ed0e3e) (w 0x11c0ba80150dfe 0x14b4009871e802b 0x6c34e8175002a 0x2a3a009c0470dfe))) (q (q (w 0x79c3104015886e 0x246a023c5cf07ee 0x15417f40a78626 0xbd400b405580a6) (w 0x1f2c37a828b1286 0x1ba437886f9074e 0x250c14282b4802f 0x17544b1803082eb)) (q (w 0x62650980a90092 0x22c1cf84230179 0x92c0f488390536 0x4c17482070476) (w 0x1de0348076817b 0x92c03c829b1071 0x1a0c03b82070476 0x1d34142899106b6))))))) (q (q (q (q (q (q (w 0x21c00985c7017a 0xe640ba4077802e 0x21e21b84610eb2 0x8ec1258079020d) (w 0x1d3445381050d06 0x1d6423083a9010e 0x5c0098077086e 0x12450981c280ef)) (q (w 0xe7c08340878152 0x2f611d81db0512 0x7a405e808b020d 0x1cfc174823b0496) (w 0x5e00b801300ee 0xa143108a3d1541 0x4c1e288b9027a 0x1c0c3858077874e))) (q (q (w 0x5600b8015002e 0x1bc200bc28900e9 0x288c1fb40758446 0x44411e803c817b) (w 0x1684039822c807b 0xf2082c9431172 0x29ac03e8053017a 0x79201ec0e3078a)) (q (w 0x161c2c68313054e 0x1bc116826b0722 0x3c4271817d0342 0x6c401e85090766) (w 0x41437981850222 0x38c17e806b0ca6 0x2140eb81bf082e 0xa144a18079066e)))) (q (q (q (w 0x1bd433888b91322 0x5c009823b0a2e 0x29c54a403d839e 0x1ae00980a90bbe) (w 0x1bc403a803d0029 0x1c00680ea807b 0x1b0400a40078022 0xa14023400d8026)) (q (w 0x4f4198801d0f96 0xf1437883a70ff6 0x19c2008c3130026 0xfda00ec6f107da) (w 0x1be400983c50022 0x902008c0130d82 0x934023c00702aa 0x360068011057a))) (q (q (w 0x1be31689fb0ee5 0x6944a180690289 0x1dc385837113ca 0x1cfc174870280d3) (w 0x1140ac406980d2 0xaf41384075837e 0x44006813300d2 0x38a008c0130d82)) (q (w 0x188433886191282 0x1f2c12284170846 0x12841d38285027a 0x3400886f10026) (w 0x4411486c10df2 0x1ba2006c013001a 0x55a008c007007a 0x6ac3798a910726))))) (q (q (q (q (w 0x18f44bb85170b26 0x22e431085f90c22 0xf1437a8991050a 0x167c2de800d0026) (w 0x440058007001a 0x88c3744011801a 0x1bc400680e1007b 0x4bc3e740698022)) (q (w 0x1c2818605120a 0xc7404480ea80ef 0x8d4087814f13d2 0x6840be82090362) (w 0xa9c168827304d6 0x96411d83c500ee 0x1de003807901c2 0x32c076855b0c09))) (q (q (w 0xcdc03b8109058a 0x264414288b900f2 0x38437480170ce2 0x4c008800d00d2) (w 0x11dc25340118de2 0x5944a984ca802f 0x9a42a584b280d3 0x51427f81290952)) (q (w 0x18842f8856d0b26 0x22e44c885f90c7a 0x29c0094077850a 0x5e276801680fb) (w 0x1f3c10688430ac6 0x125a044c00702fa 0x138c086853b002e 0x2a441c9808903de)))) (q (q (q (w 0x1a403b81a100fa 0x264414286210c22 0x15942408517078a 0x22e4006823d0026) (w 0xa7c17540178ada 0x16f42cf82bd049a 0x1c1433e807783f2 0x164c00b807d0356)) (q (w 0x18f41f6800d0a2e 0xa1445c89910bf2 0x1dc33f4017800e 0xfb400b80070e0e) (w 0x5e008800d0446 0xb440d282cf0311 0x1c0c03bc2830fa2 0x3400b800b00fb))) (q (q (w 0x2262b680ba802f 0x1f741428a5f02ed 0xa9c02789e50e0a 0x12d42a88477120a) (w 0x96407081330e4e 0x4400680170a06 0x41c22783f6802f 0x7a4003823b078a)) (q (w 0x4400b84090496 0x764003800d0026 0x1be2006c013078a 0x46378800d055e) (w 0x5c200bc47d032d 0x32027c93708e6 0x5bc39f40a7819e 0x46a05dc0a7001a)))))) (q (q (q (q (q (w 0xe4c17e8477004e 0xb9c45287df0112 0x11c189806105ca 0x4fc1e283f71532) (w 0xaf40098565001a 0x1ce432e80bb0e06 0x1cfc39d8a2703aa 0x9e00880a7001a)) (q (w 0x14417181b7067d 0xf1c058804e808f 0xf141fb8319063a 0x22f400b8738809f) (w 0xbf4027867b051e 0xf141fb83130fbe 0xaf4006873f0026 0x29c00880bb0e06))) (q (q (w 0x62c3814011804e 0x44053800d0016 0x2cc466806a8023 0x5e008800d00a2) (w 0xb5416982ad04d5 0x264419b861d0fc2 0x9e45c82851286 0x1aa027c0170de1)) (q (w 0x186006801100a2 0x34035c2890119 0x9b4381400d80c2 0x5c008804f001a) (w 0x1be2006c0130d82 0x29ac20940118f3a 0x113401e86f0802f 0x44378403d801a)))) (q (q (q (w 0x13e006844d086e 0x264414280451545 0x25bc329801d02a2 0xd3422684370de2) (w 0x3422984510012 0x2a00ec03d009e 0x1c2a005c00d089a 0xd3421b879d042a)) (q (w 0x3422984510012 0x99401f8454807b 0x7dc02f80d100f6 0x25bc23086650726) (w 0x1e7434180b1078e 0x114c2288009086e 0x12c1268013001a 0xf600e83ed007a))) (q (q (w 0x28a01fc25b126d 0xf1c01f40458efe 0x23c0fe403f8162 0xfc33d805f851e) (w 0x12c15e8045060e 0x1cfc1748703049a 0x242268013007a 0x74006845308a2)) (q (w 0x28f419280a8803b 0xf64c882850c42 0x114421b8009069a 0x1f401fc00d08a6) (w 0x2a022c00d089a 0x10dc00e8045007a 0x114c2288009069a 0x8a4027400b801a))))) (q (q (q (q (w 0x34005844d002a 0xf612c83fa803b 0x68c0d3890f0de9 0x1cc1b385fd007a) (w 0x21430e81fb01c6 0x250c32986f30ce2 0x1144004816d069a 0xa14453801308a6)) (q (w 0x117c20b84610726 0x2644374800d086e 0x2c00e843712de 0x16b4119403d801a) (w 0x11609b897f0a26 0x740b6803d0496 0x114c2288009078a 0x4c005823b001a))) (q (q (w 0x8a400a401d800e 0x11200ac00d089a 0x1bc4125801502da 0x8ec22683c5003a) (w 0x114c22880090016 0x560038013001a 0x9b400684370021 0x235a008c0150016)) (q (w 0x118422f83a90846 0x10dc00883a10086 0x2c00a824f001a 0x9b43784011800e) (w 0x34226800b002a 0x105c00b400b8022 0x4c492845f0116 0x342288453086e)))) (q (q (q (w 0x46005803f003e 0x10d400b81b70e71 0xb8c045808f0cf6 0x11440048013124a) (w 0x1134008800b08a6 0x1e2c2a64015801a 0x8439c81c100e6 0x5c17e801903ba)) (q (w 0x2e421a80e30bbe 0x19ea00cc08b0012 0x1c0c4a1801900d6 0x4c49286f104da) (w 0x44005845108a6 0x2e00a800d089a 0x364288a8d0ee5 0x4618b80c10c2d))) (q (q (w 0x561d883b70011 0xc0a00cc31508d9 0x2dc061401d804a 0x34452e805b052e) (w 0x882002c09d000a 0x76181801d0122 0x96223844b04ad 0xf622a81330ca9)) (q (w 0x1ee2016c0070059 0x1e8201fc007049a 0x1c126813313d6 0x1e6c0f589ea8087) (w 0xa342fd4045800e 0x10ec00c404b84f6 0xf1401e8054809f 0x1c1b2403d87f2)))))))) (q (q (q (q (q (q (q (w 0x16e003876880ab 0x3a2030c0070fb5 0x1c4f54073800e 0x21600387b880fb) (w 0x1f32044c00701cd 0x1c0b3408d800e 0x28e0038118813b 0xb5a053c0070549)) (q (w 0x1c20540b1800e 0x2ee003815c816f 0x87a05ec00702c1 0x1c0c340c1800e) (w 0x1e00380408187 0xe403d80810215 0xbc403e81990336 0x17041dd80d700c2))) (q (q (w 0x49c0da81488073 0x35402280c08083 0x942178008808b 0x26bc41340258896) (w 0x28ec0b580bc80c3 0x1ee23e82510266 0x3aa040c54f07d5 0x1ec39740af815e)) (q (w 0x2f638087310dde 0x1a0c04e83c90f79 0x1be412689f50b86 0x30602b89190e16) (w 0x132c29081a70289 0x1d2407f84d512d2 0xe9c37d874f00f6 0x1c32065c0c10eaa)))) (q (q (q (w 0x1d5406580d185d2 0x13c35840cb8182 0x199c3ea83a514fa 0xfb42e18685013a) (w 0x1bec0688755049a 0x13e06580c10eaa 0x27432e804d06ad 0x135427b867b0096)) (q (w 0x170c2b9829111ea 0x15ac03d824d0e72 0x215204ec73f0e82 0x9d40e380c18122) (w 0x1c4c3d4808703c6 0x27438187410562 0x1cec02786f10e7e 0x53439f4087809e))) (q (q (w 0x13e0278741010e 0x13d40084087819e 0x249404ec40f008e 0x3461e888548197) (w 0x3860e281cd1451 0x2292065c0cb0e7d 0x100400c862d0656 0x106c171892501a2)) (q (w 0x60453d80e10196 0x1d042b58573104a 0x13c02880870e7e 0x188404f85d6809f) (w 0x106445c813d066e 0x13c00587350f96 0x13e027800b0e5a 0xe5c19480110151))))) (q (q (q (q (w 0x21e12987068023 0x159451580430f91 0x23e41f28273053e 0xc4c0bc40438862) (w 0x109420e886312e6 0x26b4054845b0a92 0x17ea04fc08f051e 0x32e14080a9147a)) (q (w 0x16c16c812d0f41 0x35421888f907ca 0x1bd433f824d008a 0x1ba071c3c507f2) (w 0x281c004893307fe 0x40c13d82170436 0x3ac47a84d50372 0x1ec08984550cfa))) (q (q (w 0x11643388133049a 0x123c04585730ad6 0x10a037c3f9078a 0x22c071806f01aa) (w 0x15cc19e88250196 0x10e1fc809f078a 0x1d241e383c10909 0x10c437d807b0226)) (q (w 0x10c3a7868501aa 0x10e1e283f9013e 0x10e02182e903d9 0x14e0c6805300d9) (w 0x562036c2d90f41 0x4cc12681f7007a 0xc8c4f386a2807b 0x184c117851b0bfe)))) (q (q (q (w 0x1f443d281ff0ec2 0x20941418a35044a 0xe34065406f8ae6 0x135413d84f70bf6) (w 0x2abc03780bd11ea 0x10c39b8573104a 0x23dc2e7804a8087 0x24439286ed00f6)) (q (w 0x10c043833d0196 0xba42b98825009e 0x1c7c02780430e56 0x1f7a021c04f0086) (w 0x12e1f182fd0f4e 0x10c421782c10cfd 0xfe41e282c70096 0x1bc04e872a80df))) (q (q (w 0x1ee492808b011e 0x173a04ec82510a9 0x27e2fd854d075a 0x1ee021807b009d) (w 0xbf43ef80110525 0x132c07984d3014a 0x1cbc04e847d02f6 0x1cc417181b70e3e)) (q (w 0x2abc39b857301c2 0x46021805100f6 0x2b2021c12d047d 0x1cac01b83f902e6) (w 0x199c37d81f7049a 0xba438684a10d62 0xbf42b2813880f7 0xf1421883e307ca)))))) (q (q (q (q (q (w 0x23c395868507f2 0x1cdc03d809d8116 0x13c2508459029a 0x274492407b8022) (w 0x116403d814d0e6e 0x4600884a1009e 0xba4380818f0ddd 0x249403dc00b0e62)) (q (w 0xc5c1cb8292813b 0x185430d8219003a 0x11c0db8a930cc6 0x50c1a6809100a2) (w 0x1ec37785bf057a 0x2c0278731013a 0xa0c0f0401d8022 0x1ec00e80478e02))) (q (q (w 0x44005809d0122 0xaf402f8678803b 0x1c04377802d049a 0x13c492800b05d2) (w 0xb4377405f8022 0xb600582e90e02 0x14182883d0235 0xcc00a82dd01be)) (q (w 0x34c2b284310b7e 0x159414a865b008e 0x4fc513872f0dde 0x22c04881bd005a) (w 0x2c00e84a100be 0x1602780110036 0x463388aab0ca5 0x5633f8aab0cc1)))) (q (q (q (w 0x1be433280f30079 0x6e555811d0e52 0xf1c4cd806d11f1 0xf1421881130712) (w 0x1ca422a80d507f2 0x1be41268133008a 0x6e3a6801b0d06 0x13c00d843d0e15)) (q (w 0x6e002800b0eaa 0x159413986d70e8d 0xf8c1f288f905fa 0xfe41e2843101aa) (w 0x22c04787290d06 0x1bc394401d924a 0x1c2c06e89250116 0x14027801b003a))) (q (q (w 0x7603b870a8037 0x6e002801b0e69 0xb614780970061 0x1ca41fc80530159) (w 0x35c0fb802d0d06 0x2a4024804d0cca 0x2c3aa84a1082a 0x86417b862c805b)) (q (w 0xd6423c878b06e6 0x15943b08a2b0e8e 0x23e41f282fd04e6 0xf1406a843107c6) (w 0x23c394868307f2 0x15b422c802d0116 0x1cd400e800b0eaa 0x6e00d8005009e))))) (q (q (q (q (w 0x10c404583f90095 0x2494394808f0d06 0x13c002801b0e6a 0x6e0178736800b) (w 0x76377800b0df5 0xac113855f1119 0x7e4126806702b6 0x1cc2015c13304b2)) (q (w 0x198a016c74f0016 0xbe07d805105c6 0x106419581ad0f45 0x1ef41ae86a30eae) (w 0x15cc2b584411192 0xce50784828063 0xf614684dd1455 0x1428b80310de1))) (q (q (w 0x11e28b8030808b 0x1cec396802b04fd 0x11e0028045008e 0x15ac12f81a90291) (w 0x84405740498ae6 0x12f420b8227002e 0x1ce406883d708fa 0x19ec01787210116)) (q (w 0x1cb40548091011e 0x11402480310e76 0x145c023805104de 0x1943804017800a) (w 0x11600285170063 0x4606a80d70021 0x170400881170dd9 0x11c0b486e8808f)))) (q (q (q (w 0x11e00b80050dde 0x93401580390029 0x11404381f9007e 0x10f40238017000a) (w 0x12e028809e802b 0x9ec10182b304c1 0x16c06280ab0096 0x105c23e84bd11b2)) (q (w 0x9bc2b980d10e46 0x1bfc048808b0092 0xbc02880a90e4a 0x1bc4ff86ff01aa) (w 0x114054808b011e 0x540288017000a 0xbc43e4017808e 0x20c3b083590556))) (q (q (w 0x12400b8283044a 0x145c00a805104de 0xf4200ac573000a 0x1c0200bc4cb158e) (w 0x1cda017c70d0016 0xae12c808d0056 0x11e06a81170e55 0xae017802b0039)) (q (w 0x11c3424049819e 0x1243a085c114f6 0xbc00d800b0056 0x5401680050a2e) (w 0x1cb40058740802b 0x5603b80148057 0x110414288b90019 0xa04006c57304ba))))))) (q (q (q (q (q (q (w 0x1a2016c015082a 0x132c1e884190066 0x1a6a019c20302f6 0x106400c86210962) (w 0x24412e803d13ee 0xcc00685731172 0x15cc45c825d0ada 0x145c00a802d001b)) (q (w 0x10540654019800a 0x25c42a402d812e 0xc2c22280168067 0x2a1a00bc27b0d02) (w 0xcc0bf84b300fa 0xb4048808f002e 0x15b400c86f1049a 0x3a00cc573002a))) (q (q (w 0xfc33b400f876a 0x5fc05340478dda 0x4400b824d0066 0x23c023811701aa) (w 0x1142e0802d0122 0x15b4002801908b2 0xf40194011802a 0xf942b280170e0a)) (q (w 0x1c0c1fc83c50862 0x23c00686ff0ce6 0x1c04016808b0122 0x15b400285170022) (w 0x31c054400d802a 0x54a008c2851172 0x443a0803f0072 0xbc0fc801d049a)))) (q (q (q (w 0x4628b801b0016 0x5e2e080d5022d 0x1a1400b80b30e81 0x44048808f0e56) (w 0x34017801b0016 0x3603b80050a2e 0x101c2514011924a 0x4159868111aa)) (q (w 0x62bd82030ada 0xd3c3408a93017d 0x215400088a50fbe 0x14402080910ada) (w 0x166406685968003 0x18542a48123094a 0x24840c18a93043a 0x3d41b68a1b028e))) (q (q (w 0x144048856d0002 0x5c06787408003 0xbc00586850e56 0x404785170036) (w 0x1eb40e081488003 0x5e04880510182 0x400b827503c1 0x215c10e40018122)) (q (w 0x3d41b68a1b0306 0x5400280110002 0x192a000c00d00a2 0x2c3974005841e) (w 0x2c3aa400d8e92 0x2c33c40118e6a 0x4c39540158d0a 0x66018872c802f))))) (q (q (q (q (w 0x6cc1ec819f0011 0x26410540098b76 0x93c03f402d816a 0x7b438040318002) (w 0xb6000802c8067 0x236c3e2805d12a9 0x15cc49c842300c6 0xfe0c98702807b)) (q (w 0xfe443d818d0049 0x18b41bb815e804b 0xd4c1bb8292808b 0x15cc3e2805d12a6) (w 0x1260008380808f 0x12e00085bf0185 0x44437880310281 0xf2018c001003a))) (q (q (w 0xc433884230f96 0x1bc4240801d0ad6 0x8c25287de8063 0x249420780b303ba) (w 0x117c21c8046807b 0xf9a023c051099a 0x1874220803d0c82 0x13342b585731172)) (q (w 0x74023841900a2 0xc400e89190902 0x9437740318de2 0x4c412140318062) (w 0x44401680eb009f 0x92c103851504ce 0x1d405440538002 0x16e000824b105e)))) (q (q (q (w 0x1f7c09584a5081d 0x24c011802103ba 0x1e942fd85dd0be2 0x14449281c91082) (w 0xf438140218002 0x84380870700e2 0x14c20680b9006a 0x9c01540238002)) (q (w 0x14c011840d005e 0x122013c0010062 0x1cdc1028247024a 0x8c492802700e2) (w 0x1e410380d90172 0x8e000803100a6 0x5603580210029 0x9e1248029016d))) (q (q (w 0xa600082070ce6 0x108c02380bb005d 0x1c0a01ec0010902 0x41038025004e) (w 0x23f413e8114804b 0x72c2fd85d70d02 0x35c466865b0b9e 0x1042b984cd0112)) (q (w 0x1cc400d872d0e02 0x145c01e802507ea 0x9e0008051006a 0x1cda01ec1350079) (w 0x196c124804b029a 0x1cd414a872d0e02 0x9c01e80250e62 0x99c01180150052)))))) (q (q (q (q (q (w 0x40188053006a 0x1d8415f8a2a802b 0x421880ee8047 0x108c14e82fa804b) (w 0x82a013c0010842 0x411a40298002 0xd600082488063 0x8e201ec001046d)) (q (w 0x411840478002 0x12e00080788093 0x282029c0010131 0x411d405d8002) (w 0x18e000820680bf 0x9b202ac00100a9 0x415140658002 0x1a6000850080cf))) (q (q (w 0xcca035c0010541 0x4072406d8002 0x7e000801e80df 0x1412039c00100e5) (w 0x428640758002 0x1e6000808880ef 0x98a038c00100e1 0x4051407b8002)) (q (w 0x1fe000810680fb 0xa72041c0010129 0x405840898002 0x23e000824e811b) (w 0x92a048c001021d 0x408440938002 0x25e000839a812b 0x8aa04cc0010201)))) (q (q (q (w 0x4076409d8002 0x28600081e8813f 0x26a003c001000d 0xa1c06d40018002) (w 0x58c43b876b04f2 0x11e07980468137 0xc2051c0150dd9 0x18c50240318112)) (q (w 0x28c049809704e6 0x154096808c814b 0x28c04b80150dfe 0xa24010408d814a) (w 0x210424081c90046 0x5404680170f4a 0x54046801711a2 0x1bfc03e80688047))) (q (q (w 0x5601180a3002a 0x3aa011c1410de1 0x1d602f807b00ea 0x1ee029805d01d5) (w 0x17c02e80910051 0x3ac029807e80fb 0x18c04980a100fa 0x9dc010405380be)) (q (w 0x14c42089250e26 0x8601180570e42 0x1bfc381801f00a5 0x8600a80230042) (w 0x18c050800700e9 0x25bc3294023811e 0x22448a82a7033a 0x8c04786710882))))) (q (q (q (q (w 0x14075405792a2 0x28404780950122 0x1401388c8800b 0x15c04786ed0142) (w 0x12c01840278042 0x8c378403180be 0x9e01080270e42 0x1da02bc015003e)) (q (w 0x1bc401a89250116 0x9c02b872100be 0x1da010c0210b26 0x2a4045872300be) (w 0x35c32f8015009a 0x9e382803500f2 0x54010807105c1 0x9c00a872f0e46))) (q (q (w 0x8437987470b26 0x4843b94027802a 0x97c1bf84430136 0xac43d4876b10ee) (w 0x15cc2b585190f4a 0xb2404c4057804e 0x14c374403d807a 0xc05640538dfe)) (q (w 0x22c3a8895b04b2 0x13420780a909da 0x8c06b803d0ca6 0x17c1e283f9022e) (w 0x7e401085c10b26 0x23fc0244003802a 0x1401c8007155a 0x23c0fc80030dda)))) (q (q (q (w 0x2602001c02100a6 0x22c1f2885504aa 0x158c17680fd0152 0x25fc23c804100c6) (w 0x1ba402f83c507f2 0x164c37f803f0066 0x54028802108b2 0x119c4ab87de800f)) (q (w 0x22c41683e505fa 0xf141fc8117124a 0x2fc44d403380be 0x233402c85d700d2) (w 0x21406b86770cb2 0xcc376803500f2 0x8400180070b82 0x1c02001c02700ae))) (q (q (w 0x62003c00300ae 0x116400180070596 0x8c39440038042 0xf141fc809c800f) (w 0x14405487290116 0x1be40318035000e 0x1cd402b870b0ae6 0x1b2001c0210006)) (q (w 0x65408f40078ac2 0x17c0648001013e 0xc2000c0150096 0x540448431000e) (w 0x1f141aa89928033 0x147428d861b017e 0x21dc3b5826b088a 0x1c4c3d4833d1382))))))))) (q (q (q (q (q (w 0x8e00185730562 0x1bb2013c0150de5 0x9c148867100e2 0x4ea013c0030042) (w 0x1bc04e874300ba 0x1c8c0a683c507f2 0xd4031857308b2 0x9c38280030a2e)) (q (w 0xc600a80210046 0x12201ac0870041 0x24c01a80050106 0x135451582730142) (w 0xa9c03440058006 0x14402282df10ee 0x13d42b9802108b2 0x13bc1488005006a))) (q (q (w 0xc426a87c501f2 0x1601180270006 0x6606a808f0031 0x35400c80070001) (w 0x105c13982910cf2 0x8438f87c51456 0x1cbc26a80230e02 0x600a8003000a)) (q (w 0x19c4104003803a 0xb0c021400581d6 0x12003c09300c6 0x4c402d400580f6) (w 0x22c025807b0d0a 0x24c03180370052 0x1200cc00100be 0x16039804f00be)))) (q (q (q (w 0xb2c03e8019000e 0x24c03184a112fe 0x400b80150006 0x18c03e80048033) (w 0x1bea002c0070126 0x1400940078002 0x54000897f0e9e 0x18c00c82cb0402)) (q (w 0xea009c0030126 0x15409881df0576 0x1f4035802d01d6 0x23c00b803700be) (w 0x1c03180130e1a 0x2c00d40078002 0x24c03182008027 0x25fc03280048033))) (q (q (w 0x1c00b80030032 0xaa002c001002a 0x1400a801f0002 0xfe40c68060800f) (w 0x1cdc00a805f078a 0x1402880a90116 0x4003872b0002 0x168407e88548033)) (q (w 0x3dc39883f508f2 0x540028051001a 0x26f433c400d8002 0x16dc3af82a7004a) (w 0x1dbc29e40158016 0x2041f183670e12 0x2400a846701be 0xadc00785030b76))))) (q (q (q (w 0x196c21881ba8013 0xa9c4de89b30cf2 0x1400585bb0b6e 0xd9c5428148802b) (w 0x1c241238473024a 0x6e002850300c6 0x81416981bf035d 0x37c232801b054e)) (q (w 0xadc0078009002a 0x16ec4a1800d0a06 0x144054808b0016 0x1400380030032) (w 0x1cda004c001002e 0x1400085c10066 0x24003872b0e1a 0x400940078002))) (q (w 0x40088009000e 0x22c1398046800f 0x14449282d50296 0x18c02f81d3000a) (w 0x1c00b8003000a 0x19400c40058002 0x40018005005e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h11 h12 h15 h16 h28 h33 h36 h42 h44 h52 h53 h60 h62 h64 h76 h123 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u15 (R u12 (R u11 Z513 11) 12) 15)
  have u3 := (R u15 (R u12 (R u11 Z517 11) 12) 15)
  have u27 := (R u15 (R u12 (R u11 Z518 11) 12) 15)
  have u43 := (R u15 (R u12 (R u11 Z519 11) 12) 15)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742192 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z1235,(R u37 Z2278 37),Z3545⟩,⟨(R u65 Z440 65),Z1512,Z2541,Z3956⟩,⟨Z903,(R u36 Z1728 36),(R Z2832 u53 53),(R Z4069 u43 43)⟩,⟨(R u21 Z1077 21),(R u101 Z1985 101),(R u121 Z3150 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2344,Z3665⟩,⟨Z505,Z1543,Z2594,(R Z3998 u43 43)⟩,⟨Z933,(R Z1814 u100 100),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4115 u42 42)⟩,⟨Z1129,(R u36 Z2024 36),Z3239,Z1129⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1390 u75 75) u123 123),(R u15 Z2392 15),Z3824⟩,⟨Z699,Z1592,Z2680,Z4021⟩,⟨Z995,(R u101 Z1894 101),Z2911,Z4140⟩,⟨Z1187,Z2064,Z3310,Z1187⟩⟩,⟨⟨Z289,(R Z1470 u157 157),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3911⟩,⟨Z830,Z1643,Z2791,Z4043⟩,⟨Z1040,(R u101 Z1934 101),(R u121 Z2944 121),Z1040⟩,⟨Z1214,Z2164,Z3418,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1268 121),(R u101 Z2304 101),Z3559⟩,⟨(R Z455 u75 75),(R u62 Z1516 62),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3982⟩,⟨Z920,Z1757,Z2840,Z4074⟩,⟨(R u21 Z1083 21),(R u101 Z1997 101),(R u62 Z3178 62),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z63 65),Z1322,Z2356,Z3701⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u15 Z1556 15),(R (R Z2616 u52 52) u179 179),Z4002⟩,⟨(R (R Z957 u3 3) u27 27),(R u36 Z1825 36),Z2887,(R Z4120 u42 42)⟩,⟨(R u21 Z1140 21),(R u36 Z2029 36),Z3251,(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1421,Z2411,Z3868⟩,⟨Z723,(R Z1605 u79 79),(R (R Z2699 u100 100) u124 124),Z4026⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1901 101),(R u57 Z2925 57),Z4147⟩,⟨Z1193,(R u121 Z2100 121),Z3317,Z1193⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1487 85),Z2472,Z3941⟩,⟨(R u21 (R u1 Z849 1) 21),Z1653,(R Z2803 u126 126),(R Z4050 u27 27)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1938 101),(R u121 Z2982 121),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩,⟨Z1218,Z2168,Z3491,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1280 121),(R u101 Z2320 101),Z3635⟩,⟨(R u12 Z473 12),(R u62 Z1520 62),Z2583,(R Z3986 u27 27)⟩,⟨Z924,(R Z1762 u100 100),Z2855,(R Z4084 u43 43)⟩,⟨(R u85 Z1106 85),Z2009,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1335,Z2368,Z3756⟩,⟨Z654,(R u15 Z1563 15),Z2639,Z4008⟩,⟨Z970,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2896,(R Z4126 u43 43)⟩,⟨(R u85 Z1157 85),Z2046,(R Z3258 u123 123),(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z1445 u76 76) u124 124),Z2420,Z3901⟩,⟨Z817,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),Z4033⟩,⟨Z1022,(R u37 Z1907 37),(R u121 Z2932 121),Z4155⟩,⟨Z1199,Z2112,Z3322,Z1199⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1496,Z2485,(R Z3945 u27 27)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1657,Z2812,(R Z4056 u27 27)⟩,⟨(R u85 Z1064 85),Z1958,Z3105,(R u85 Z1064 85)⟩,⟨Z1222,(R (R Z2219 u75 75) u123 123),Z3501,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1296,(R u62 Z2332 62),Z3645⟩,⟨Z495,Z1532,Z2590,Z3992⟩,⟨Z929,Z1808,Z2862,Z4094⟩,⟨(R u85 Z1110 85),Z2019,(R (R Z3233 u64 64) u191 191),(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1339,Z2385,Z3817⟩,⟨Z671,Z1583,(R Z2645 u123 123),Z4016⟩,⟨Z980,(R u101 Z1889 101),Z2907,Z4133⟩,⟨(R u85 Z1168 85),Z2053,(R Z3263 u123 123),(R u85 Z1168 85)⟩⟩,⟨⟨Z262,(R u21 Z1455 21),Z2435,(R Z3907 u42 42)⟩,⟨(R (R Z824 u76 76) u79 79),Z1636,(R u62 Z2768 62),(R Z4039 u42 42)⟩,⟨Z1036,(R u37 Z1913 37),(R u121 Z2940 121),Z1036⟩,⟨Z1203,Z2155,Z3328,Z1203⟩⟩,⟨⟨Z402,(R u62 Z1504 62),(R u57 Z2490 57),(R Z3951 u43 43)⟩,⟨Z897,(R u101 (R u65 Z1703 65) 101),Z2823,(R Z4061 u27 27)⟩,⟨(R u85 Z1069 85),(R u37 Z1962 37),(R u57 Z3117 57),(R u85 Z1069 85)⟩,⟨Z1226,Z2250,Z3519,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1242 57),(R u37 Z2281 37),Z3546⟩,⟨(R u65 Z441 65),(R u62 Z1513 62),Z2548,Z3957⟩,⟨Z904,(R (R Z1737 u33 33) u42 42),Z2837,Z4070⟩,⟨(R u21 Z1078 21),(R u101 Z1986 101),(R Z3155 u126 126),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u62 Z2345 62),Z3666⟩,⟨(R Z506 u76 76),(R Z1550 u126 126),Z2606,Z3999⟩,⟨Z934,(R Z1815 u100 100),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4116 u42 42)⟩,⟨(R u21 Z1130 21),Z2025,Z3241,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1391 u75 75) u123 123),(R u15 Z2398 15),Z3825⟩,⟨Z719,Z1597,Z2686,(R Z4023 u42 42)⟩,⟨Z1001,(R u101 Z1895 101),(R u57 Z2919 57),Z4141⟩,⟨Z1188,(R (R (R (R Z2086 u9 9) u33 33) u42 42) u43 43),(R (R Z3311 u124 124) u126 126),Z1188⟩⟩,⟨⟨Z290,(R u85 Z1475 85),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3913⟩,⟨(R u21 (R u1 Z836 1) 21),Z1645,Z2792,Z4045⟩,⟨Z1041,(R u101 Z1935 101),(R (R u121 Z2945 121) u123 123),Z1041⟩,⟨Z1215,Z2165,Z3420,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1271 121),(R u101 Z2310 101),Z3598⟩,⟨Z459,Z1517,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3983⟩,⟨Z921,Z1758,Z2841,Z4075⟩,⟨(R u21 Z1085 21),(R u101 Z1998 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1325,Z2359,Z3703⟩,⟨Z618,Z1557,(R (R Z2618 u52 52) u179 179),Z4003⟩,⟨(R (R Z962 u3 3) u27 27),(R u36 Z1831 36),Z2889,(R Z4123 u42 42)⟩,⟨(R u21 Z1142 21),(R u36 Z2030 36),Z3252,(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1422,Z2413,Z3898⟩,⟨(R u15 (R u11 Z736 11) 15),Z1606,(R u101 (R u85 Z2736 85) 101),Z4027⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z4149⟩,⟨Z1194,(R u121 Z2102 121),Z3318,Z1194⟩⟩,⟨⟨(R u15 Z309 15),(R u85 Z1488 85),Z2482,Z3942⟩,⟨(R u85 (R u65 Z862 65) 85),Z1654,(R Z2804 u126 126),(R Z4052 u27 27)⟩,⟨(R u85 Z1060 85),(R u101 Z1939 101),(R u60 (R u57 Z3000 57) 60),(R u85 Z1060 85)⟩,⟨Z1219,Z2169,Z3495,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1282,(R u101 Z2322 101),Z3639⟩,⟨(R (R Z484 u9 9) u42 42),Z1521,Z2586,Z3987⟩,⟨Z925,Z1765,Z2856,Z4086⟩,⟨(R u85 Z1107 85),Z2011,Z3211,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1336,Z2370,Z3769⟩,⟨(R (R Z666 u69 69) u79 79),(R u15 Z1569 15),(R Z2641 u123 123),Z4009⟩,⟨Z971,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2903,(R Z4128 u43 43)⟩,⟨(R u85 Z1159 85),Z2047,(R Z3259 u123 123),(R u85 Z1159 85)⟩⟩,⟨⟨Z173,(R (R Z1446 u76 76) u124 124),Z2425,(R Z3902 u27 27)⟩,⟨Z818,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2753,(R Z4034 u27 27)⟩,⟨Z1028,(R u37 Z1908 37),(R u121 Z2933 121),Z4161⟩,⟨Z1200,Z2147,Z3323,Z1200⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z1500,Z2486,Z3946⟩,⟨Z883,Z1658,Z2813,(R Z4057 u27 27)⟩,⟨(R u85 Z1065 85),(R u37 Z1959 37),(R u62 (R u57 Z3106 57) 62),(R u85 Z1065 85)⟩,⟨Z1223,(R (R Z2220 u75 75) u123 123),Z3505,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1305,Z2333,Z3651⟩,⟨Z502,Z1537,Z2591,(R Z3995 u42 42)⟩,⟨Z930,Z1809,Z2863,Z4096⟩,⟨(R u85 Z1111 85),Z2020,(R (R Z3234 u64 64) u191 191),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1340,(R u15 Z2386 15),Z3818⟩,⟨Z690,Z1584,(R Z2646 u123 123),Z4017⟩,⟨Z982,(R u101 Z1890 101),Z2908,Z4134⟩,⟨(R u85 Z1170 85),Z2057,Z3298,(R u85 Z1170 85)⟩⟩,⟨⟨Z284,(R u21 Z1456 21),Z2437,(R Z3908 u43 43)⟩,⟨(R (R Z825 u76 76) u79 79),Z1637,(R u62 Z2770 62),(R Z4040 u43 43)⟩,⟨Z1037,(R Z1931 u166 166),(R u121 Z2941 121),Z1037⟩,⟨Z1205,Z2157,Z3412,Z1205⟩⟩,⟨⟨Z403,(R u62 Z1507 62),(R (R Z2511 u33 33) u53 53),Z3952⟩,⟨Z898,(R u101 (R u65 Z1704 65) 101),Z2824,(R Z4064 u27 27)⟩,⟨(R u85 Z1073 85),(R u37 Z1969 37),(R u57 Z3118 57),(R u85 Z1073 85)⟩,⟨Z1227,(R (R (R Z2274 u76 76) u100 100) u124 124),Z3521,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1256 u9 9) u27 27),(R u37 Z2284 37),Z3547⟩,⟨(R u65 Z449 65),Z1514,Z2560,Z3960⟩,⟨Z906,Z1755,Z2838,Z4071⟩,⟨(R u21 Z1080 21),(R u101 Z1995 101),(R u62 Z3166 62),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1316,(R u62 Z2349 62),Z3668⟩,⟨(R Z509 u76 76),(R Z1551 u126 126),Z2613,Z4000⟩,⟨Z936,(R u36 Z1819 36),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4117 u42 42)⟩,⟨(R u21 Z1131 21),Z2026,Z3246,(R u21 Z1131 21)⟩⟩,⟨⟨Z141,(R (R Z1392 u75 75) u123 123),(R u15 Z2402 15),Z3854⟩,⟨Z720,(R Z1600 u79 79),(R (R Z2697 u100 100) u124 124),(R Z4024 u43 43)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1896 101),(R u57 Z2922 57),Z4143⟩,⟨Z1189,(R u121 Z2093 121),(R (R Z3313 u124 124) u126 126),Z1189⟩⟩,⟨⟨Z291,(R u85 Z1481 85),Z2462,Z3914⟩,⟨(R u21 (R u1 Z842 1) 21),Z1650,Z2795,Z4046⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),(R u121 Z2980 121),(R u21 Z1046 21)⟩,⟨Z1216,Z2166,Z3488,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1274 121),(R u101 Z2316 101),Z3613⟩,⟨(R u12 Z470 12),(R u62 Z1518 62),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3984⟩,⟨Z922,(R Z1760 u100 100),Z2849,Z4078⟩,⟨(R u85 Z1103 85),(R u101 Z1999 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1326,Z2362,Z3742⟩,⟨Z650,(R u15 Z1561 15),(R (R Z2619 u52 52) u179 179),Z4004⟩,⟨Z967,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2890,(R Z4124 u43 43)⟩,⟨(R u21 Z1144 21),Z2031,Z3253,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1425,Z2414,Z3899⟩,⟨(R u15 (R u11 Z743 11) 15),Z1608,(R u101 (R u85 Z2742 85) 101),Z4029⟩,⟨Z1016,Z1905,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4150⟩,⟨Z1195,(R u121 Z2106 121),Z3319,Z1195⟩⟩,⟨⟨Z333,(R u85 Z1490 85),Z2483,Z3943⟩,⟨(R u85 (R u65 Z868 65) 85),Z1655,Z2806,(R (R Z4054 u27 27) u42 42)⟩,⟨(R u85 Z1061 85),(R u101 Z1941 101),(R u60 (R u57 Z3001 57) 60),(R u85 Z1061 85)⟩,⟨Z1220,Z2201,Z3496,Z1220⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1288,Z2325,Z3641⟩,⟨Z491,Z1527,Z2588,Z3988⟩,⟨Z927,(R u36 Z1771 36),Z2858,Z4088⟩,⟨(R u85 Z1108 85),(R u36 Z2016 36),Z3231,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1337,Z2373,Z3810⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1573 15),(R Z2642 u123 123),Z4010⟩,⟨Z972,(R u37 Z1873 37),Z2904,(R Z4129 u43 43)⟩,⟨(R u85 Z1166 85),Z2051,(R Z3260 u123 123),(R u85 Z1166 85)⟩⟩,⟨⟨Z179,Z1447,(R Z2432 u79 79),Z3903⟩,⟨Z819,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u62 Z2764 62),Z4035⟩,⟨Z1029,(R u37 Z1910 37),(R u121 Z2934 121),Z4164⟩,⟨Z1201,Z2152,Z3325,Z1201⟩⟩,⟨⟨Z400,Z1501,Z2487,Z3948⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),Z2814,(R Z4058 u27 27)⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),(R u62 (R u57 Z3111 57) 62),(R u85 Z1066 85)⟩,⟨Z1224,(R (R Z2221 u75 75) u123 123),Z3506,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u62 Z2339 62),Z3661⟩,⟨Z503,Z1538,Z2592,(R Z3996 u42 42)⟩,⟨Z931,Z1811,Z2869,Z4102⟩,⟨(R u85 Z1112 85),(R u36 Z2022 36),(R (R Z3235 u64 64) u191 191),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1372,Z2390,Z3820⟩,⟨(R (R Z694 u16 16) u142 142),Z1586,Z2674,(R Z4018 u27 27)⟩,⟨Z985,(R u101 Z1891 101),Z2909,Z4136⟩,⟨(R u85 Z1171 85),(R Z2058 u100 100),Z3299,(R u85 Z1171 85)⟩⟩,⟨⟨Z287,(R u21 Z1458 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909⟩,⟨(R (R Z826 u76 76) u79 79),Z1640,(R u62 Z2771 62),Z4041⟩,⟨Z1038,(R u101 Z1932 101),(R u121 Z2942 121),Z1038⟩,⟨Z1206,Z2158,Z3415,Z1206⟩⟩,⟨⟨Z404,(R u62 Z1510 62),(R u121 Z2516 121),Z3953⟩,⟨Z899,Z1712,(R Z2829 u53 53),Z4066⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),(R u121 Z3143 121),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1228,(R (R (R Z2275 u76 76) u100 100) u124 124),Z3524,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1265 121),(R u37 Z2287 37),Z3551⟩,⟨(R u65 Z450 65),(R u62 Z1515 62),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3981⟩,⟨Z908,Z1756,Z2839,Z4072⟩,⟨(R u21 Z1081 21),(R u101 Z1996 101),(R u62 Z3167 62),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z62 65),Z1319,(R Z2351 u42 42),Z3670⟩,⟨(R u12 (R u11 Z567 11) 12),Z1553,(R (R Z2615 u52 52) u179 179),Z4001⟩,⟨Z943,(R u36 Z1822 36),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4119 u42 42)⟩,⟨(R u21 Z1133 21),(R u36 Z2028 36),Z3247,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1393 u75 75) u123 123),Z2409,Z3866⟩,⟨Z722,(R Z1603 u79 79),(R (R Z2698 u100 100) u124 124),Z4025⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1898 101),(R u57 Z2923 57),Z4144⟩,⟨Z1191,(R u121 Z2096 121),(R (R Z3316 u124 124) u126 126),Z1191⟩⟩,⟨⟨Z292,(R u85 Z1482 85),Z2465,Z3917⟩,⟨(R u21 (R u1 Z847 1) 21),Z1651,Z2798,Z4049⟩,⟨(R u21 Z1049 21),(R u101 Z1937 101),(R u121 Z2981 121),(R u21 Z1049 21)⟩,⟨Z1217,Z2167,Z3489,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1277 121),(R u101 Z2317 101),Z3632⟩,⟨(R u12 Z471 12),(R u62 Z1519 62),Z2577,(R Z3985 u27 27)⟩,⟨Z923,(R Z1761 u100 100),Z2850,(R Z4082 u42 42)⟩,⟨(R u85 Z1104 85),(R u101 Z2000 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1328,Z2366,Z3746⟩,⟨Z651,Z1562,Z2630,Z4006⟩,⟨Z969,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2892,(R Z4125 u43 43)⟩,⟨(R u85 Z1156 85),Z2045,Z3257,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1431,Z2416,Z3900⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 (R u85 Z2745 85) 101),Z4030⟩,⟨Z1017,(R u37 Z1906 37),(R u121 Z2931 121),Z4153⟩,⟨Z1197,(R u121 Z2109 121),Z3321,Z1197⟩⟩,⟨⟨Z336,(R u85 Z1493 85),Z2484,Z3944⟩,⟨(R u85 (R u65 Z873 65) 85),Z1656,Z2811,(R (R Z4055 u27 27) u43 43)⟩,⟨(R u85 Z1062 85),Z1957,(R u57 Z3010 57),(R u85 Z1062 85)⟩,⟨Z1221,(R Z2217 u123 123),Z3500,Z1221⟩⟩⟩,⟨⟨⟨Z35,Z1294,Z2329,Z3644⟩,⟨Z492,Z1529,Z2589,Z3990⟩,⟨Z928,(R (R (R Z1791 u3 3) u33 33) u43 43),Z2859,Z4090⟩,⟨(R u85 Z1109 85),(R u36 Z2017 36),(R (R Z3232 u64 64) u191 191),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1338,Z2382,Z3816⟩,⟨(R (R Z670 u69 69) u79 79),Z1580,(R Z2644 u123 123),Z4015⟩,⟨Z979,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2906,(R Z4132 u43 43)⟩,⟨(R u85 Z1167 85),Z2052,(R Z3262 u123 123),(R u85 Z1167 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u21 Z1449 21),(R Z2434 u79 79),Z3905⟩,⟨Z823,Z1634,(R u62 Z2767 62),Z4037⟩,⟨Z1030,(R u37 Z1911 37),(R u121 Z2939 121),Z1030⟩,⟨Z1202,Z2154,Z3327,Z1202⟩⟩,⟨⟨Z401,Z1503,Z2488,(R Z3950 u42 42)⟩,⟨Z896,(R u101 (R u65 Z1698 65) 101),Z2815,(R Z4060 u27 27)⟩,⟨(R u85 Z1068 85),(R u37 Z1961 37),(R u62 (R u57 Z3112 57) 62),(R u85 Z1068 85)⟩,⟨Z1225,(R (R Z2222 u75 75) u123 123),Z3517,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u62 Z2343 62),Z3663⟩,⟨Z504,Z1540,Z2593,(R Z3997 u43 43)⟩,⟨Z932,(R Z1813 u100 100),Z2875,(R (R Z4114 u42 42) u43 43)⟩,⟨Z1128,(R u36 Z2023 36),(R (R Z3236 u64 64) u191 191),Z1128⟩⟩,⟨⟨(R u65 Z126 65),(R Z1389 u123 123),(R u15 Z2391 15),Z3823⟩,⟨Z698,Z1588,Z2677,Z4019⟩,⟨Z989,(R u101 Z1892 101),Z2910,Z4137⟩,⟨Z1182,(R Z2059 u100 100),Z3300,Z1182⟩⟩,⟨⟨Z288,(R u21 Z1462 21),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3910⟩,⟨(R (R Z828 u76 76) u79 79),Z1641,(R Z2776 u53 53),Z4042⟩,⟨Z1039,(R u101 Z1933 101),(R u121 Z2943 121),Z1039⟩,⟨Z1213,Z2160,Z3417,Z1213⟩⟩,⟨⟨Z405,Z1511,Z2537,Z3954⟩,⟨Z901,(R u36 Z1724 36),(R Z2830 u53 53),(R Z4068 u42 42)⟩,⟨Z1076,(R u37 Z1972 37),(R u121 Z3144 121),Z1076⟩,⟨Z1231,Z2276,Z3525,Z1231⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
